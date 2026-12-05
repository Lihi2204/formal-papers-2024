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

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2404_10937.PositiveValuation
public import Papers.arxiv_2404_10937.PrimeFilter

/-!
# Positive Multiplicatively Idempotent Valuations and the Universal Property of the Zariski Spectrum

Section 5 ("Positive, Multiplicatively Idempotent Valuations", lines 894–1103) of William
Bernardoni, *"A Universal Property of the Spectrum of a Ring and the Semiring of its Ideals"*
(`arXiv:2404.10937v1`), formalized under standard Lean axioms:

* **Affine zero-locus valuation and Hilbert's Nullstellensatz**: powerset coframe semiring laws on
  `CoframeSemiring (Set (Fin n → k))`, `affineZeroLocusVal k n`, identification with
  `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal`, and `I(N(J)) = √J` for
  `[IsAlgClosed k]`.
* **Multiplicatively idempotent semirings and valuations**: `IsMulIdempotentSemiring`, finite-sum
  closure in positive Baker semirings, `SemiringValuation.IsMulIdempPositive`, and point-free
  coframe characterization (`f (-1) = ⊥` automatic from `f 1 = ⊥` and `f (a * b) = f a ⊔ f b`).
* **Radical lower bound and radical invariance**: radicality of `I(γ)`, `√J ≤ I(N(J))`, and
  `N(√J) = N(J)` across complete, `#R`-complete, and Noetherian tiers.
* **Universal positive multiplicatively idempotent valuation `Γ_R^{id}`**:
  `UniversalMulIdempPosValSemiring R`, `univMulIdempPosVal R`, direct quotient isomorphism,
  universal factoring and initiality in `MulIdempPosValuationSliceCat R`, and Noetherian ideal
  quotient realizations `(Ideal R)ᵒᵈ / ⟨(r)^2 = (r)⟩` and `(Ideal R)ᵒᵈ / ⟨J^2 = J⟩`.
* **Zariski spectrum valuation and universal property**: `ZariskiClosedSemiring R`, `zariskiVal R`,
  radical closure `I(N(J)) = √J` on `ZariskiClosedSemiring R` and
  `UniversalMulIdempPosValSemiring R`, universal initiality across all three completeness tiers
  (`UniversalMulIdempPosValSemiring R ≃+* ZariskiClosedSemiring R`), coframe uniqueness up to
  unique isomorphism, three-column summary theorems, and `R = ℤ` benchmarks.

## Main declarations

* `affineZeroLocusVal`, `ofDual_idealOfVal_valOfIdeal_affineZeroLocusVal`,
  `IsMulIdempotentSemiring`, `SemiringValuation.IsMulIdempPositive`, `coframeValuationEquiv`
* `isRadical_ofDual_idealOfVal`, `radical_le_ofDual_idealOfVal_valOfIdeal`, `valOfIdeal_radical_eq`,
  `cardValOfIdeal_radical_eq`, `noethValOfIdealHom_radical_eq`
* `UniversalMulIdempPosValSemiring`, `univMulIdempPosVal`, `universalMulIdempEquivDirectQuotient`,
  `isInitialUniversalMulIdempPosVal`, `universalMulIdempEquivIdealPrincipalQuotient`,
  `universalMulIdempEquivIdealSqQuotient`
* `ZariskiClosedSemiring`, `zariskiVal`, `ofDual_idealOfVal_valOfIdeal_zariskiVal`,
  `ofDual_idealOfVal_noethValOfIdealHom_univMulIdempPosVal`, `existsUnique_completeHom_zariskiVal`,
  `isInitialZariskiComplete`, `existsUnique_cardCompleteHom_zariskiVal`,
  `univMulIdempPosValEquivZariski`, `existsUnique_ringHom_zariskiVal_of_noetherian`,
  `existsUnique_orderIso_of_isUniversalCoframeValuation`, `universal_valuations_complete_summary`,
  `universal_valuations_noetherian_summary`, `zariskiVal_int_benchmarks`

## Source correspondence

* `template.tex` (§5, lines 894–1103): Ex 5.1 (lines 898–924);
  Def 5.2 (`\label{def:MultIdempVal}`), Rems 5.3–5.4 (lines 928–951); Prop 5.5
  (`\label{thm:Closure contains radical}`, lines 953–962); Def 5.6, Thm 5.7, Rem 5.8 (lines
  968–981); Thm 5.9 (`\label{thm:Closed correspondence is radical}`), Ex 5.10
  (`\label{ex: Spec valuation}`, lines 983–1056); Thm 5.11 (`\label{thm:SpecisUniversal}`),
  Rem 5.12, Cor 5.13, Fig 2 (lines 1059–1102).
-/

@[expose] public section
namespace Papers.arxiv_2404_10937
open scoped BigOperators Pointwise
universe u v

/-! ### 1. Affine zero-locus valuation and Hilbert's Nullstellensatz -/

/-- In `CoframeSemiring (Set (Fin n → k))`, addition is set intersection `∩`. -/
theorem affinePowerset_add {k : Type*} {n : ℕ} (X Y : CoframeSemiring (Set (Fin n → k))) :
    CoframeSemiring.toCoframe (X + Y) =
      CoframeSemiring.toCoframe X ∩ CoframeSemiring.toCoframe Y := rfl
/-- In `CoframeSemiring (Set (Fin n → k))`, multiplication is set union `∪`. -/
theorem affinePowerset_mul {k : Type*} {n : ℕ} (X Y : CoframeSemiring (Set (Fin n → k))) :
    CoframeSemiring.toCoframe (X * Y) =
      CoframeSemiring.toCoframe X ∪ CoframeSemiring.toCoframe Y := rfl
/-- In `CoframeSemiring (Set (Fin n → k))`, the Baker partial order is subset inclusion `⊆`. -/
theorem affinePowerset_le {k : Type*} {n : ℕ} (X Y : Set (Fin n → k)) :
    CoframeSemiring.ofCoframe X ≤ CoframeSemiring.ofCoframe Y ↔ X ⊆ Y := Iff.rfl
/-- In `CoframeSemiring (Set (Fin n → k))`, `0` is the full affine space `Set.univ`. -/
theorem affinePowerset_zero (k : Type*) (n : ℕ) :
    CoframeSemiring.toCoframe (0 : CoframeSemiring (Set (Fin n → k))) = Set.univ := rfl
/-- In `CoframeSemiring (Set (Fin n → k))`, `1` is the empty set `∅`. -/
theorem affinePowerset_one (k : Type*) (n : ℕ) :
    CoframeSemiring.toCoframe (1 : CoframeSemiring (Set (Fin n → k))) = ∅ := rfl
/-- The affine zero-locus generalized valuation on `MvPolynomial (Fin n) k` valued in
`CoframeSemiring (Set (Fin n → k))`, sending `f ↦ {x : Fin n → k | MvPolynomial.eval x f = 0}`. -/
def affineZeroLocusVal (k : Type*) [Field k] (n : ℕ) :
    SemiringValuation (MvPolynomial (Fin n) k) (CoframeSemiring (Set (Fin n → k))) where
  toFun f := CoframeSemiring.ofCoframe {x : Fin n → k | MvPolynomial.eval x f = 0}
  map_zero' := CoframeSemiring.toCoframe.injective <| by ext x; simp
  map_one' := CoframeSemiring.toCoframe.injective <| by ext x; simp
  map_mul' f g := CoframeSemiring.toCoframe.injective <| by ext x; simp [mul_eq_zero]
  map_add_ge' f g := fun x ⟨hfx, hgx⟩ ↦ by
    change MvPolynomial.eval x (f + g) = 0; rw [map_add, hfx, hgx, add_zero]
  map_neg_one' := CoframeSemiring.toCoframe.injective <| by ext x; simp
/-- Definitional expansion of `affineZeroLocusVal k n f`. -/
theorem affineZeroLocusVal_def (k : Type*) [Field k] (n : ℕ) (f : MvPolynomial (Fin n) k) :
    affineZeroLocusVal k n f =
      CoframeSemiring.ofCoframe {x : Fin n → k | MvPolynomial.eval x f = 0} := rfl
/-- Unwrapping `CoframeSemiring.toCoframe` on `affineZeroLocusVal k n f` gives the zero set. -/
@[simp, grind =] theorem toCoframe_affineZeroLocusVal_apply (k : Type*) [Field k] (n : ℕ)
    (f : MvPolynomial (Fin n) k) :
    CoframeSemiring.toCoframe (affineZeroLocusVal k n f) =
      {x : Fin n → k | MvPolynomial.eval x f = 0} := rfl
/-- The affine zero-locus valuation `affineZeroLocusVal k n` is positive. -/
theorem isPositive_affineZeroLocusVal (k : Type*) [Field k] (n : ℕ) :
    (affineZeroLocusVal k n).IsPositive :=
  fun f ↦ CoframeSemiring.one_le (affineZeroLocusVal k n f)
private lemma mvPolynomial_aeval_self_eq_eval {k : Type*} [CommSemiring k] {σ : Type*}
    (x : σ → k) (f : MvPolynomial σ k) : MvPolynomial.aeval x f = MvPolynomial.eval x f := by simp
/-- Under `affineZeroLocusVal k n`, `valOfIdeal` sends `J` to `MvPolynomial.zeroLocus k J`. -/
theorem toCoframe_valOfIdeal_affineZeroLocusVal (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) :
    CoframeSemiring.toCoframe (valOfIdeal (affineZeroLocusVal k n) (OrderDual.toDual J)) =
      MvPolynomial.zeroLocus k J := by
  ext x
  change x ∈ (⨅ f ∈ J, {y : Fin n → k | MvPolynomial.eval y f = 0}) ↔
    x ∈ MvPolynomial.zeroLocus k J
  simp [MvPolynomial.mem_zeroLocus_iff, mvPolynomial_aeval_self_eq_eval]
/-- Under `affineZeroLocusVal k n`, `idealOfVal` sends `X` to `MvPolynomial.vanishingIdeal k X`. -/
theorem ofDual_idealOfVal_affineZeroLocusVal (k : Type*) [Field k] (n : ℕ) (X : Set (Fin n → k)) :
    OrderDual.ofDual (idealOfVal (affineZeroLocusVal k n) (isPositive_affineZeroLocusVal k n)
      (CoframeSemiring.ofCoframe X)) = MvPolynomial.vanishingIdeal k X := by
  ext f; rw [mem_ofDual_idealOfVal_iff, MvPolynomial.mem_vanishingIdeal_iff]
  change X ⊆ {x : Fin n → k | MvPolynomial.eval x f = 0} ↔ _
  simp [Set.subset_def, mvPolynomial_aeval_self_eq_eval]
/-- **Hilbert's Nullstellensatz in valuation-correspondence form**: over an algebraically closed
field `k`, the ideal closure `I(N(J))` induced by `affineZeroLocusVal k n` equals `J.radical`. -/
theorem ofDual_idealOfVal_valOfIdeal_affineZeroLocusVal (k : Type*) [Field k] [IsAlgClosed k]
    (n : ℕ) (J : Ideal (MvPolynomial (Fin n) k)) :
    OrderDual.ofDual (idealOfVal (affineZeroLocusVal k n) (isPositive_affineZeroLocusVal k n)
      (valOfIdeal (affineZeroLocusVal k n) (OrderDual.toDual J))) = J.radical := by
  have h := ofDual_idealOfVal_affineZeroLocusVal k n
    (CoframeSemiring.toCoframe (valOfIdeal (affineZeroLocusVal k n) (OrderDual.toDual J)))
  rw [CoframeSemiring.ofCoframe_toCoframe, toCoframe_valOfIdeal_affineZeroLocusVal] at h
  exact h.trans (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J)

/-! ### 2. Multiplicatively idempotent semirings, valuations, and coframe characterization -/

/-- A (possibly noncommutative) unital semiring `Γ` is multiplicatively idempotent if `γ * γ = γ`
for all `γ : Γ`. -/
class IsMulIdempotentSemiring (Γ : Type*) [Semiring Γ] : Prop where
  mul_idem : ∀ γ : Γ, γ * γ = γ

namespace IsMulIdempotentSemiring
/-- Every element of a multiplicatively idempotent semiring satisfies `γ * γ = γ`. -/
@[grind =] theorem mul_self {Γ : Type*} [Semiring Γ] [IsMulIdempotentSemiring Γ] (γ : Γ) :
    γ * γ = γ := IsMulIdempotentSemiring.mul_idem γ
/-- Every positive power `γ ^ (n + 1)` in a multiplicatively idempotent semiring equals `γ`. -/
@[simp, grind =] theorem pow_succ_eq_self {Γ : Type*} [Semiring Γ] [IsMulIdempotentSemiring Γ]
    (γ : Γ) : ∀ n : ℕ, γ ^ (n + 1) = γ
  | 0 => pow_one γ
  | n + 1 => by rw [pow_succ, pow_succ_eq_self γ n, mul_self]
/-- Every nonzero power `γ ^ n` (`n ≠ 0`) in a multiplicatively idempotent semiring equals `γ`. -/
theorem pow_eq_self {Γ : Type*} [Semiring Γ] [IsMulIdempotentSemiring Γ] (γ : Γ) {n : ℕ}
    (hn : n ≠ 0) : γ ^ n = γ := by
  cases n with | zero => exact False.elim (hn rfl) | succ k => exact pow_succ_eq_self γ k
end IsMulIdempotentSemiring

/-- Every coframe semiring `CoframeSemiring α` is multiplicatively idempotent (`a ⊔ a = a`). -/
instance instIsMulIdempotentCoframeSemiring {α : Type*} [Order.Coframe α] :
    IsMulIdempotentSemiring (CoframeSemiring α) := ⟨CoframeSemiring.mul_self⟩
/-- `BoolSemiring` is multiplicatively idempotent (`a && a = a`). -/
instance instIsMulIdempotentBoolSemiring : IsMulIdempotentSemiring BoolSemiring :=
  ⟨fun a ↦ BoolSemiring.ext (Bool.and_self a.val)⟩
/-- `WithBakerOrder S` inherits multiplicative idempotence from `S`. -/
instance instIsMulIdempotentWithBakerOrder {S : Type*} [Semiring S] [IsMulIdempotentSemiring S] :
    IsMulIdempotentSemiring (WithBakerOrder S) :=
  ⟨fun a ↦ IsMulIdempotentSemiring.mul_self (WithBakerOrder.ofBaker a)⟩
/-- `Sᵒᵈ` inherits multiplicative idempotence from `S`. -/
instance instIsMulIdempotentOrderDual {S : Type*} [Semiring S] [IsMulIdempotentSemiring S] :
    IsMulIdempotentSemiring Sᵒᵈ :=
  ⟨fun a ↦ OrderDual.rec (fun x ↦ congrArg OrderDual.toDual (IsMulIdempotentSemiring.mul_self x)) a⟩
/-- Any congruence quotient `c.Quotient` of a multiplicatively idempotent semiring is
multiplicatively idempotent. -/
instance instIsMulIdempotentRingConQuotient {S : Type*} [Semiring S] [IsMulIdempotentSemiring S]
    (c : RingCon S) : IsMulIdempotentSemiring c.Quotient :=
  ⟨fun q ↦ by
    obtain ⟨x, rfl⟩ := c.mk'_surjective q
    change c.mk' (x * x) = c.mk' x; rw [IsMulIdempotentSemiring.mul_self]⟩
/-- In a Baker semiring where `∀ x, 1 ≤ x`, the sum of two multiplicatively idempotent elements is
multiplicatively idempotent. -/
theorem add_mul_self_of_one_le {S : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    (hpos : ∀ x : S, 1 ≤ x) {a b : S} (ha : a * a = a) (hb : b * b = b) :
    (a + b) * (a + b) = a + b := by
  have hab : a + a * b = a := IsBakerSemiring.add_eq_left_of_le
    (by simpa using IsBakerSemiring.mul_le_mul_left' (hpos b) a)
  have hba : b * a + b = b := add_comm (b * a) b ▸ IsBakerSemiring.add_eq_left_of_le
    (by simpa using IsBakerSemiring.mul_le_mul_left' (hpos a) b)
  calc (a + b) * (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [add_mul, mul_add, mul_add, add_assoc]
    _ = (a + a * b) + (b * a + b) := by rw [ha, hb]
    _ = a + b := by rw [hab, hba]
/-- In a Baker semiring where `∀ x, 1 ≤ x`, any finite sum of multiplicatively idempotent elements
is multiplicatively idempotent. -/
theorem finset_sum_mul_self_of_one_le {S ι : Type*} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] (hpos : ∀ x : S, 1 ≤ x) (s : Finset ι) (f : ι → S)
    (hf : ∀ i ∈ s, f i * f i = f i) : (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mul_self_of_one_le hpos (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace SemiringValuation
/-- A generalized valuation `ν : SemiringValuation R Γ` is positive and multiplicatively idempotent
if `ν.IsPositive` and `IsMulIdempotentSemiring Γ`. -/
def IsMulIdempPositive {R : Type u} [Ring R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] (ν : SemiringValuation R Γ) : Prop :=
  ν.IsPositive ∧ IsMulIdempotentSemiring Γ
/-- Definitional expansion of `SemiringValuation.IsMulIdempPositive`. -/
theorem isMulIdempPositive_def {R : Type u} [Ring R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] (ν : SemiringValuation R Γ) :
    ν.IsMulIdempPositive = (ν.IsPositive ∧ IsMulIdempotentSemiring Γ) := rfl
/-- Characterization of `SemiringValuation.IsMulIdempPositive`. -/
@[grind =] theorem isMulIdempPositive_iff {R : Type u} [Ring R] {Γ : Type v} [Semiring Γ]
    [PartialOrder Γ] [IsBakerSemiring Γ] {ν : SemiringValuation R Γ} :
    ν.IsMulIdempPositive ↔ ν.IsPositive ∧ IsMulIdempotentSemiring Γ := Iff.rfl
/-- Every valuation into a multiplicatively idempotent Baker semiring satisfies
`ν (r ^ (n + 1)) = ν r`. -/
theorem map_pow_succ {R : Type*} [Ring R] {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] [IsMulIdempotentSemiring Γ] (ν : SemiringValuation R Γ) (r : R) (n : ℕ) :
    ν (r ^ (n + 1)) = ν r := by rw [map_pow, IsMulIdempotentSemiring.pow_succ_eq_self]
end SemiringValuation

/-- `affineZeroLocusVal k n` is positive and multiplicatively idempotent. -/
theorem isMulIdempPositive_affineZeroLocusVal (k : Type*) [Field k] (n : ℕ) :
    (affineZeroLocusVal k n).IsMulIdempPositive :=
  ⟨isPositive_affineZeroLocusVal k n, inferInstance⟩
/-- For any map `f : R → α` into a join-semilattice with `⊥`, the axioms `f 1 = ⊥` and
`f (a * b) = f a ⊔ f b` automatically force `f (-1) = ⊥` via `(-1) * (-1) = 1`. -/
theorem map_neg_one_eq_bot_of_coframe_axioms {R : Type*} [Ring R] {α : Type*} [SemilatticeSup α]
    [OrderBot α] {f : R → α} (h1 : f 1 = ⊥) (hmul : ∀ a b : R, f (a * b) = f a ⊔ f b) :
    f (-1) = ⊥ := by
  have hsq : (-1 : R) * (-1) = 1 := by norm_num
  calc f (-1) = f (-1) ⊔ f (-1) := (sup_idem (f (-1))).symm
    _ = f ((-1 : R) * (-1)) := (hmul (-1) (-1)).symm
    _ = f 1 := by rw [hsq]
    _ = ⊥ := h1
/-- Construct a valuation `R → CoframeSemiring α` from the four point-free zero-locus axioms
`f 0 = ⊤`, `f 1 = ⊥`, `f a ⊓ f b ≤ f (a + b)`, and `f (a * b) = f a ⊔ f b`. -/
def SemiringValuation.ofCoframeMap {R : Type*} [Ring R] {α : Type*} [Order.Coframe α] (f : R → α)
    (h0 : f 0 = ⊤) (h1 : f 1 = ⊥) (hadd : ∀ a b : R, f a ⊓ f b ≤ f (a + b))
    (hmul : ∀ a b : R, f (a * b) = f a ⊔ f b) : SemiringValuation R (CoframeSemiring α) where
  toFun r := CoframeSemiring.ofCoframe (f r)
  map_zero' := CoframeSemiring.toCoframe.injective h0
  map_one' := CoframeSemiring.toCoframe.injective h1
  map_mul' a b := CoframeSemiring.toCoframe.injective (hmul a b)
  map_add_ge' a b := hadd a b
  map_neg_one' := CoframeSemiring.toCoframe.injective (map_neg_one_eq_bot_of_coframe_axioms h1 hmul)
/-- Unwrapping `CoframeSemiring.toCoframe` on `SemiringValuation.ofCoframeMap` recovers `f r`. -/
@[simp, grind =] theorem toCoframe_ofCoframeMap_apply {R : Type*} [Ring R] {α : Type*}
    [Order.Coframe α] (f : R → α) (h0 : f 0 = ⊤) (h1 : f 1 = ⊥)
    (hadd : ∀ a b : R, f a ⊓ f b ≤ f (a + b)) (hmul : ∀ a b : R, f (a * b) = f a ⊔ f b) (r : R) :
    CoframeSemiring.toCoframe (SemiringValuation.ofCoframeMap f h0 h1 hadd hmul r) = f r := rfl
/-- Every valuation into `CoframeSemiring α` is positive and multiplicatively idempotent. -/
theorem isMulIdempPositive_coframeSemiring {R : Type*} [Ring R] {α : Type*} [Order.Coframe α]
    (ν : SemiringValuation R (CoframeSemiring α)) : ν.IsMulIdempPositive :=
  ⟨fun r ↦ CoframeSemiring.one_le (ν r), inferInstance⟩
/-- Point-free coframe characterization of positive multiplicatively idempotent valuations into
`CoframeSemiring α` via the four zero-locus axioms on `f : R → α`. -/
def coframeValuationEquiv (R : Type*) [Ring R] (α : Type*) [Order.Coframe α] :
    {ν : SemiringValuation R (CoframeSemiring α) // ν.IsMulIdempPositive} ≃
      {f : R → α // f 0 = ⊤ ∧ f 1 = ⊥ ∧ (∀ a b : R, f a ⊓ f b ≤ f (a + b)) ∧
        ∀ a b : R, f (a * b) = f a ⊔ f b} where
  toFun ν := ⟨fun r ↦ CoframeSemiring.toCoframe (ν.1 r),
    congrArg CoframeSemiring.toCoframe ν.1.map_zero,
    congrArg CoframeSemiring.toCoframe ν.1.map_one, fun a b ↦ ν.1.map_add_ge a b,
    fun a b ↦ congrArg CoframeSemiring.toCoframe (ν.1.map_mul a b)⟩
  invFun f := ⟨SemiringValuation.ofCoframeMap f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2,
    isMulIdempPositive_coframeSemiring _⟩
  left_inv _ := Subtype.ext (SemiringValuation.ext fun _ ↦ rfl); right_inv _ := Subtype.ext rfl

/-! ### 3. Radical lower bound on valuation closures and radical invariance -/

/-- For any positive multiplicatively idempotent valuation `ν : SemiringValuation R Γ` on a
commutative ring `R`, every level-set ideal `OrderDual.ofDual (idealOfVal ν hν γ)` is radical. -/
theorem isRadical_ofDual_idealOfVal {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ]
    [PartialOrder Γ] [IsBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
    (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (γ : Γ) :
    (OrderDual.ofDual (idealOfVal ν hν γ)).IsRadical := by
  rintro r ⟨n, hn⟩; rw [mem_ofDual_idealOfVal_iff] at hn ⊢
  cases n with
  | zero => rw [pow_zero, ν.map_one] at hn; exact hn.trans (hν r)
  | succ k => rwa [ν.map_pow_succ r k] at hn
/-- **Radical lower bound (complete tier)**: `J.radical ≤ I(N(J))` for any positive valuation `ν`
into a complete multiplicatively idempotent Baker semiring `Γ`. -/
theorem radical_le_ofDual_idealOfVal_valOfIdeal {R : Type u} [CommRing R] {Γ : Type v}
    [Semiring Γ] [CompleteLattice Γ] [IsCompleteBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
    (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : Ideal R) :
    J.radical ≤ OrderDual.ofDual (idealOfVal ν hν (valOfIdeal ν (OrderDual.toDual J))) :=
  fun _ ⟨n, hn⟩ ↦ isRadical_ofDual_idealOfVal ν hν _
    ⟨n, idealOfVal_valOfIdeal_le ν hν (OrderDual.toDual J) hn⟩
/-- **Radical invariance of `valOfIdeal` (complete tier)**: `N(J.radical) = N(J)`. -/
theorem valOfIdeal_radical_eq {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ]
    [CompleteLattice Γ] [IsCompleteBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
    (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : Ideal R) :
    valOfIdeal ν (OrderDual.toDual J.radical) = valOfIdeal ν (OrderDual.toDual J) :=
  le_antisymm (valOfIdeal_monotone ν (OrderDual.toDual_le_toDual.mpr Ideal.le_radical))
    ((galoisConnection_idealOfVal_valOfIdeal ν hν (valOfIdeal ν (OrderDual.toDual J))
      (OrderDual.toDual J.radical)).mp (radical_le_ofDual_idealOfVal_valOfIdeal ν hν J))
/-- **Radical lower bound (`#R`-complete tier)**: `J.radical ≤ I(N(J))` for any positive valuation
`ν` into an `#R`-complete multiplicatively idempotent Baker semiring `Γ`. -/
theorem radical_le_ofDual_idealOfVal_cardValOfIdeal {R : Type u} [CommRing R] {Γ : Type v}
    [Semiring Γ] [PartialOrder Γ] [IsCardCompleteBakerSemiring (Cardinal.mk R) Γ]
    [IsMulIdempotentSemiring Γ] (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : Ideal R) :
    J.radical ≤ OrderDual.ofDual (idealOfVal ν hν (cardValOfIdeal ν (OrderDual.toDual J))) :=
  fun _ ⟨n, hn⟩ ↦ isRadical_ofDual_idealOfVal ν hν _
    ⟨n, (galoisConnection_idealOfVal_cardValOfIdeal ν hν).l_u_le (OrderDual.toDual J) hn⟩
/-- **Radical invariance of `cardValOfIdeal` (`#R`-complete tier)**: `N(J.radical) = N(J)`. -/
theorem cardValOfIdeal_radical_eq {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ]
    [PartialOrder Γ] [IsCardCompleteBakerSemiring (Cardinal.mk R) Γ] [IsMulIdempotentSemiring Γ]
    (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : Ideal R) :
    cardValOfIdeal ν (OrderDual.toDual J.radical) = cardValOfIdeal ν (OrderDual.toDual J) := by
  have gc := galoisConnection_idealOfVal_cardValOfIdeal ν hν
  exact le_antisymm (gc.monotone_u (OrderDual.toDual_le_toDual.mpr Ideal.le_radical))
    ((gc (cardValOfIdeal ν (OrderDual.toDual J)) (OrderDual.toDual J.radical)).mp
      (radical_le_ofDual_idealOfVal_cardValOfIdeal ν hν J))
/-- Monotone Galois connection `idealOfVal ν hν ⊣ noethValOfIdealHom ν hν` over Noetherian `R`. -/
theorem galoisConnection_idealOfVal_noethValOfIdealHom {R : Type u} [CommRing R]
    [IsNoetherianRing R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    GaloisConnection (idealOfVal ν hν) (noethValOfIdealHom ν hν) := by
  intro γ J; obtain ⟨s, hs⟩ := IsNoetherian.noetherian (OrderDual.ofDual J)
  have hJ : J = OrderDual.toDual (Ideal.span (s : Set R)) := OrderDual.ofDual.injective hs.symm
  rw [hJ, noethValOfIdealHom_span ν hν s, le_finset_sum_iff]
  change Ideal.span (s : Set R) ≤ OrderDual.ofDual (idealOfVal ν hν γ) ↔ ∀ a ∈ s, γ ≤ ν a
  rw [Ideal.span_le]; rfl
/-- **Radical lower bound (Noetherian tier)**: `J.radical ≤ I(N(J))` over Noetherian `R` for any
positive valuation `ν` into an arbitrary multiplicatively idempotent Baker semiring `Γ`. -/
theorem radical_le_ofDual_idealOfVal_noethValOfIdealHom {R : Type u} [CommRing R]
    [IsNoetherianRing R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    [IsMulIdempotentSemiring Γ] (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : Ideal R) :
    J.radical ≤ OrderDual.ofDual
      (idealOfVal ν hν (noethValOfIdealHom ν hν (OrderDual.toDual J))) :=
  fun _ ⟨n, hn⟩ ↦ isRadical_ofDual_idealOfVal ν hν _
    ⟨n, (galoisConnection_idealOfVal_noethValOfIdealHom ν hν).l_u_le (OrderDual.toDual J) hn⟩
/-- **Radical invariance of `noethValOfIdealHom` (Noetherian tier)**: `N(J.radical) = N(J)`. -/
theorem noethValOfIdealHom_radical_eq {R : Type u} [CommRing R] [IsNoetherianRing R] {Γ : Type v}
    [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
    (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : Ideal R) :
    noethValOfIdealHom ν hν (OrderDual.toDual J.radical) =
      noethValOfIdealHom ν hν (OrderDual.toDual J) := by
  have gc := galoisConnection_idealOfVal_noethValOfIdealHom ν hν
  exact le_antisymm (gc.monotone_u (OrderDual.toDual_le_toDual.mpr Ideal.le_radical))
    ((gc (noethValOfIdealHom ν hν (OrderDual.toDual J)) (OrderDual.toDual J.radical)).mp
      (radical_le_ofDual_idealOfVal_noethValOfIdealHom ν hν J))

/-! ### 4. Universal positive multiplicatively idempotent valuation semiring `Γ_R^{id}` -/

/-- Generating multiplicative-idempotence relation on `UniversalPosValSemiring R`. -/
inductive UniversalMulIdempRel (R : Type u) [Ring R] :
    UniversalPosValSemiring R → UniversalPosValSemiring R → Prop
  /-- Generator square relation `x_r^2 ∼ x_r` for each `r : R`. -/
  | sq_eq (r : R) : UniversalMulIdempRel R (univPosVal R r * univPosVal R r) (univPosVal R r)
/-- Semiring congruence on `UniversalPosValSemiring R` generated by `UniversalMulIdempRel R`. -/
def universalMulIdempCongruence (R : Type u) [Ring R] : RingCon (UniversalPosValSemiring R) :=
  ringConGen (UniversalMulIdempRel R)
/-- The universal positive multiplicatively idempotent valuation Baker semiring
`Γ_R^{id} = Γ_R^+ / ⟨x_r^2 = x_r⟩` of a (possibly noncommutative) unital ring `R`. -/
def UniversalMulIdempPosValSemiring (R : Type u) [Ring R] : Type u :=
  WithBakerOrder (universalMulIdempCongruence R).Quotient

namespace UniversalMulIdempPosValSemiring
section Ring
variable {R : Type u} [Ring R]
/-- Unital semiring structure on `UniversalMulIdempPosValSemiring R`. -/
instance instSemiring : Semiring (UniversalMulIdempPosValSemiring R) :=
  inferInstanceAs (Semiring (WithBakerOrder (universalMulIdempCongruence R).Quotient))
/-- Additive idempotence (`x + x = x`) on `UniversalMulIdempPosValSemiring R`. -/
instance instIsAddIdempotentSemiring :
    IsAddIdempotentSemiring (UniversalMulIdempPosValSemiring R) :=
  inferInstanceAs
    (IsAddIdempotentSemiring (WithBakerOrder (universalMulIdempCongruence R).Quotient))
/-- Meet-semilattice structure (`a ⊓ b = a + b`) on `UniversalMulIdempPosValSemiring R`. -/
instance instSemilatticeInf : SemilatticeInf (UniversalMulIdempPosValSemiring R) :=
  inferInstanceAs (SemilatticeInf (WithBakerOrder (universalMulIdempCongruence R).Quotient))
/-- Top element (`⊤ = 0`) on `UniversalMulIdempPosValSemiring R` for the Baker partial order. -/
instance instOrderTop : OrderTop (UniversalMulIdempPosValSemiring R) :=
  inferInstanceAs (OrderTop (WithBakerOrder (universalMulIdempCongruence R).Quotient))
/-- Absorptive Baker semiring compatibility on `UniversalMulIdempPosValSemiring R`. -/
instance instIsBakerSemiring : IsBakerSemiring (UniversalMulIdempPosValSemiring R) :=
  inferInstanceAs (IsBakerSemiring (WithBakerOrder (universalMulIdempCongruence R).Quotient))
/-- Canonical quotient homomorphism
`UniversalPosValSemiring R →+* UniversalMulIdempPosValSemiring R`. -/
def mkHom : UniversalPosValSemiring R →+* UniversalMulIdempPosValSemiring R :=
  (WithBakerOrder.toBakerRingEquiv (universalMulIdempCongruence R).Quotient).toRingHom.comp
    (universalMulIdempCongruence R).mk'
private theorem mkHom_univPosVal_sq (r : R) :
    mkHom (univPosVal R r * univPosVal R r) = mkHom (univPosVal R r) :=
  congrArg WithBakerOrder.toBaker
    ((universalMulIdempCongruence R).eq.mpr (RingCon.le_ringConGen _ _ (.sq_eq r)))
end Ring
end UniversalMulIdempPosValSemiring

/-- Canonical universal positive multiplicatively idempotent valuation
`R → UniversalMulIdempPosValSemiring R`. -/
def univMulIdempPosVal (R : Type u) [Ring R] :
    SemiringValuation R (UniversalMulIdempPosValSemiring R) :=
  (univPosVal R).comp UniversalMulIdempPosValSemiring.mkHom
/-- Definitional expansion of `univMulIdempPosVal R r`. -/
theorem univMulIdempPosVal_def (R : Type u) [Ring R] (r : R) :
    univMulIdempPosVal R r = UniversalMulIdempPosValSemiring.mkHom (univPosVal R r) := rfl
/-- `univMulIdempPosVal R` is positive on `R`. -/
theorem isPositive_univMulIdempPosVal (R : Type u) [Ring R] :
    (univMulIdempPosVal R).IsPositive :=
  (isPositive_univPosVal R).comp UniversalMulIdempPosValSemiring.mkHom
/-- Every element of `UniversalMulIdempPosValSemiring R` is a finite sum of generators
`univMulIdempPosVal R a`. -/
theorem exists_finset_sum_univMulIdempPosVal {R : Type u} [Ring R]
    (x : UniversalMulIdempPosValSemiring R) :
    ∃ s : Finset R, x = ∑ a ∈ s, univMulIdempPosVal R a := by
  obtain ⟨q, rfl⟩ := (WithBakerOrder.toBakerRingEquiv _).surjective x
  obtain ⟨y, rfl⟩ := (universalMulIdempCongruence R).mk'_surjective q
  obtain ⟨s, hs⟩ := exists_finset_sum_univPosVal y
  refine ⟨s, ?_⟩; change UniversalMulIdempPosValSemiring.mkHom y = ∑ a ∈ s, univMulIdempPosVal R a
  rw [hs, map_sum]; rfl
/-- Every element of `UniversalMulIdempPosValSemiring R` is bounded below by `1`. -/
theorem one_le_universalMulIdempPosVal {R : Type u} [Ring R]
    (x : UniversalMulIdempPosValSemiring R) : 1 ≤ x := by
  obtain ⟨s, rfl⟩ := exists_finset_sum_univMulIdempPosVal x
  exact (le_finset_sum_iff s (univMulIdempPosVal R)).mpr fun a _ ↦ isPositive_univMulIdempPosVal R a

namespace UniversalMulIdempPosValSemiring
/-- Bottom element (`⊥ = 1`) on `UniversalMulIdempPosValSemiring R` for the Baker partial order. -/
instance instOrderBot {R : Type u} [Ring R] : OrderBot (UniversalMulIdempPosValSemiring R) where
  bot := 1; bot_le := one_le_universalMulIdempPosVal
/-- `UniversalMulIdempPosValSemiring R` is multiplicatively idempotent (`x * x = x`). -/
instance instIsMulIdempotentSemiring {R : Type u} [Ring R] :
    IsMulIdempotentSemiring (UniversalMulIdempPosValSemiring R) where
  mul_idem x := by
    obtain ⟨s, rfl⟩ := exists_finset_sum_univMulIdempPosVal x
    exact finset_sum_mul_self_of_one_le one_le_universalMulIdempPosVal s (univMulIdempPosVal R)
      fun r _ ↦ by rw [univMulIdempPosVal_def, ← map_mul]; exact mkHom_univPosVal_sq r
/-- When `R` is commutative, `UniversalMulIdempPosValSemiring R` is a commutative semiring. -/
instance instCommSemiring {R : Type u} [CommRing R] :
    CommSemiring (UniversalMulIdempPosValSemiring R) where
  __ := instSemiring
  mul_comm x y := by
    obtain ⟨s, rfl⟩ := exists_finset_sum_univMulIdempPosVal x
    obtain ⟨t, rfl⟩ := exists_finset_sum_univMulIdempPosVal y
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (univMulIdempPosVal R).map_mul, ← (univMulIdempPosVal R).map_mul, mul_comm]
/-- When `R` is commutative, `UniversalMulIdempPosValSemiring R` is a bounded distributive lattice
with `a ⊓ b = a + b` and `a ⊔ b = a * b`. -/
instance instDistribLattice {R : Type u} [CommRing R] :
    DistribLattice (UniversalMulIdempPosValSemiring R) where
  __ := instSemilatticeInf; sup a b := a * b
  le_sup_left a b := by
    simpa using IsBakerSemiring.mul_le_mul_left' (one_le_universalMulIdempPosVal b) a
  le_sup_right a b := by
    simpa using IsBakerSemiring.mul_le_mul_right' (one_le_universalMulIdempPosVal a) b
  sup_le _ _ _ hac hbc :=
    (IsBakerSemiring.mul_mono hac hbc).trans_eq (IsMulIdempotentSemiring.mul_self _)
  le_sup_inf x y z := (left_distrib x y z).symm.le

section UniversalProperty
variable {R : Type u} [Ring R]
/-- Semiring homomorphisms out of `UniversalMulIdempPosValSemiring R` are determined on
`univMulIdempPosVal R r`. -/
theorem hom_ext {T : Type v} [Semiring T] {φ₁ φ₂ : UniversalMulIdempPosValSemiring R →+* T}
    (h : ∀ r : R, φ₁ (univMulIdempPosVal R r) = φ₂ (univMulIdempPosVal R r)) : φ₁ = φ₂ := by
  ext x; obtain ⟨s, rfl⟩ := exists_finset_sum_univMulIdempPosVal x; simp only [map_sum, h]

variable {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
/-- Universal factoring semiring homomorphism `UniversalMulIdempPosValSemiring R →+* Γ`. -/
def lift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    UniversalMulIdempPosValSemiring R →+* Γ :=
  ((universalMulIdempCongruence R).lift (UniversalPosValSemiring.lift ν hν) <| by
    dsimp only [universalMulIdempCongruence]; rw [RingCon.ringConGen_le]; rintro _ _ ⟨r⟩
    change UniversalPosValSemiring.lift ν hν (univPosVal R r * univPosVal R r) =
      UniversalPosValSemiring.lift ν hν (univPosVal R r)
    rw [map_mul, UniversalPosValSemiring.lift_univPosVal]
    exact IsMulIdempotentSemiring.mul_self (ν r)).comp
    (WithBakerOrder.toBakerRingEquiv (universalMulIdempCongruence R).Quotient).symm.toRingHom
/-- Evaluating `lift ν hν` at `univMulIdempPosVal R r` recovers `ν r`. -/
@[simp, grind =] theorem lift_univMulIdempPosVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (r : R) : lift ν hν (univMulIdempPosVal R r) = ν r := rfl
/-- Pushing `univMulIdempPosVal R` forward along `lift ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_lift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (univMulIdempPosVal R).comp (lift ν hν) = ν := SemiringValuation.ext fun _ ↦ rfl
/-- Any semiring homomorphism `φ` factoring a positive valuation `ν` into `Γ` equals `lift ν hν`. -/
theorem ringHom_eq_lift {φ : UniversalMulIdempPosValSemiring R →+* Γ}
    {ν : SemiringValuation R Γ} (hν : ν.IsPositive)
    (h : (univMulIdempPosVal R).comp φ = ν) : φ = lift ν hν :=
  hom_ext fun r ↦ by rw [lift_univMulIdempPosVal, ← h]; rfl
/-- Every positive valuation `ν` into a multiplicatively idempotent Baker semiring `Γ` factors
uniquely through `univMulIdempPosVal R`. -/
theorem existsUnique_ringHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ∃! φ : UniversalMulIdempPosValSemiring R →+* Γ, (univMulIdempPosVal R).comp φ = ν :=
  ⟨lift ν hν, comp_lift ν hν, fun _ hφ ↦ ringHom_eq_lift hν hφ⟩
variable (R Γ) in
/-- Bijection `(UniversalMulIdempPosValSemiring R →+* Γ) ≃ {ν // ν.IsMulIdempPositive}`. -/
def ringHomEquivMulIdempPosValuation :
    (UniversalMulIdempPosValSemiring R →+* Γ) ≃
      {ν : SemiringValuation R Γ // ν.IsMulIdempPositive} where
  toFun φ := ⟨(univMulIdempPosVal R).comp φ, (isPositive_univMulIdempPosVal R).comp φ,
    inferInstance⟩
  invFun ν := lift ν.1 ν.2.1; left_inv _ := (ringHom_eq_lift _ rfl).symm
  right_inv ν := Subtype.ext (comp_lift ν.1 ν.2.1)
end UniversalProperty
end UniversalMulIdempPosValSemiring

/-- `univMulIdempPosVal R` is positive and multiplicatively idempotent. -/
theorem isMulIdempPositive_univMulIdempPosVal (R : Type u) [Ring R] :
    (univMulIdempPosVal R).IsMulIdempPositive :=
  ⟨isPositive_univMulIdempPosVal R, inferInstance⟩
/-- Direct quotient isomorphism `Γ_R^+ / ⟨x_r^2 = x_r⟩ ≃+* Γ_R / ⟨x_r + 1 = 1, x_r^2 = x_r⟩`. -/
def universalMulIdempEquivDirectQuotient (R : Type u) [Ring R] :
    UniversalMulIdempPosValSemiring R ≃+*
      WithBakerOrder (ringConGen (fun a b : UniversalValSemiring R ↦
        (∃ r : R, a = univVal R r + 1 ∧ b = 1) ∨
        (∃ r : R, a = univVal R r * univVal R r ∧ b = univVal R r))).Quotient := by
  let c : RingCon (UniversalValSemiring R) := ringConGen fun a b ↦
    (∃ r : R, a = univVal R r + 1 ∧ b = 1) ∨
      (∃ r : R, a = univVal R r * univVal R r ∧ b = univVal R r)
  let qHom := (WithBakerOrder.toBakerRingEquiv c.Quotient).toRingHom.comp c.mk'
  have hpos_q : universalPosValCongruence R ≤ RingCon.ker qHom := by
    change ringConGen (UniversalPosValRel R) ≤ RingCon.ker qHom
    rw [RingCon.ringConGen_le]; rintro _ _ ⟨r⟩
    exact congrArg WithBakerOrder.toBaker
      (c.eq.mpr (RingCon.le_ringConGen _ _ (.inl ⟨r, rfl, rfl⟩)))
  let posLift : UniversalPosValSemiring R →+* WithBakerOrder c.Quotient :=
    ((universalPosValCongruence R).lift qHom hpos_q).comp
      (WithBakerOrder.toBakerRingEquiv (universalPosValCongruence R).Quotient).symm.toRingHom
  have hidem_q : universalMulIdempCongruence R ≤ RingCon.ker posLift := by
    dsimp only [universalMulIdempCongruence]; rw [RingCon.ringConGen_le]; rintro _ _ ⟨r⟩
    change qHom (univVal R r * univVal R r) = qHom (univVal R r)
    exact congrArg WithBakerOrder.toBaker
      (c.eq.mpr (RingCon.le_ringConGen _ _ (.inr ⟨r, rfl, rfl⟩)))
  let fwd : UniversalMulIdempPosValSemiring R →+* WithBakerOrder c.Quotient :=
    ((universalMulIdempCongruence R).lift posLift hidem_q).comp
      (WithBakerOrder.toBakerRingEquiv (universalMulIdempCongruence R).Quotient).symm.toRingHom
  let g0 := UniversalMulIdempPosValSemiring.mkHom.comp (UniversalPosValSemiring.mkHom (R := R))
  have hc_le : c ≤ RingCon.ker g0 := by
    rw [RingCon.ringConGen_le]; rintro _ _ (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
    · change UniversalMulIdempPosValSemiring.mkHom (univPosVal R r + 1) = 1
      rw [map_add, map_one, ← univMulIdempPosVal_def, add_comm]
      exact IsBakerSemiring.add_eq_left_of_le (isPositive_univMulIdempPosVal R r)
    · exact IsMulIdempotentSemiring.mul_self (univMulIdempPosVal R r)
  let bwd := (c.lift g0 hc_le).comp (WithBakerOrder.toBakerRingEquiv c.Quotient).symm.toRingHom
  refine RingEquiv.ofRingHom fwd bwd ?_ (UniversalMulIdempPosValSemiring.hom_ext fun _ ↦ rfl)
  ext q; obtain ⟨z, rfl⟩ := (WithBakerOrder.toBakerRingEquiv c.Quotient).surjective q
  obtain ⟨x, rfl⟩ := c.mk'_surjective z; obtain ⟨s, rfl⟩ := exists_finset_sum_univVal x
  change fwd (bwd (qHom (∑ a ∈ s, univVal R a))) = qHom (∑ a ∈ s, univVal R a)
  simp only [map_sum]; rfl
/-- Object of the slice category of positive multiplicatively idempotent valuations out of `R`. -/
structure MulIdempPosValuationSliceCat (R : Type u) [Ring R] : Type (u + 1) where
  /-- Codomain Baker semiring `Γ`. -/
  carrier : Type u
  /-- Unital semiring structure on `carrier`. -/
  [semiring : Semiring carrier]
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Absorptive Baker semiring compatibility on `carrier`. -/
  [isBaker : IsBakerSemiring carrier]
  /-- Multiplicative idempotence on `carrier`. -/
  [isMulIdemp : IsMulIdempotentSemiring carrier]
  /-- Generalized semiring valuation `R → carrier`. -/
  val : SemiringValuation R carrier
  /-- Positivity of `val`. -/
  isPos : val.IsPositive
attribute [local instance] MulIdempPosValuationSliceCat.semiring
  MulIdempPosValuationSliceCat.partialOrder MulIdempPosValuationSliceCat.isBaker
  MulIdempPosValuationSliceCat.isMulIdemp
/-- Morphism type in `MulIdempPosValuationSliceCat R`. -/
abbrev MulIdempPosValuationSliceCat.Hom {R : Type u} [Ring R]
    (X Y : MulIdempPosValuationSliceCat R) : Type u :=
  {φ : X.carrier →+* Y.carrier // X.val.comp φ = Y.val}
/-- Category structure on `MulIdempPosValuationSliceCat R`. -/
instance instCategoryMulIdempPosValuationSliceCat (R : Type u) [Ring R] :
    CategoryTheory.Category.{u} (MulIdempPosValuationSliceCat R) where
  Hom := MulIdempPosValuationSliceCat.Hom
  id X := ⟨RingHom.id X.carrier, SemiringValuation.ext fun _ ↦ rfl⟩
  comp f g := ⟨g.1.comp f.1, SemiringValuation.ext fun r ↦
    (congrArg g.1 (DFunLike.congr_fun f.2 r)).trans (DFunLike.congr_fun g.2 r)⟩
  id_comp _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)
  comp_id _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)
/-- Canonical initial object `(UniversalMulIdempPosValSemiring R, univMulIdempPosVal R)`. -/
def mulIdempPosInitialObj (R : Type u) [Ring R] : MulIdempPosValuationSliceCat R where
  carrier := UniversalMulIdempPosValSemiring R; val := univMulIdempPosVal R
  isPos := isPositive_univMulIdempPosVal R
/-- `(UniversalMulIdempPosValSemiring R, univMulIdempPosVal R)` is initial. -/
def isInitialUniversalMulIdempPosVal (R : Type u) [Ring R] :
    CategoryTheory.Limits.IsInitial (mulIdempPosInitialObj R) :=
  CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun Y ↦ (⟨UniversalMulIdempPosValSemiring.lift Y.val Y.isPos,
      UniversalMulIdempPosValSemiring.comp_lift Y.val Y.isPos⟩ :
        MulIdempPosValuationSliceCat.Hom _ Y))
    (fun Y m ↦ Subtype.ext (UniversalMulIdempPosValSemiring.ringHom_eq_lift Y.isPos m.2))
/-- `MulIdempPosValuationSliceCat R` has an initial object. -/
instance instHasInitialMulIdempPosValuationSliceCat (R : Type u) [Ring R] :
    CategoryTheory.Limits.HasInitial (MulIdempPosValuationSliceCat R) :=
  CategoryTheory.Limits.IsInitial.hasInitial (isInitialUniversalMulIdempPosVal R)

section NoetherianIdealQuotient
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
/-- Over Noetherian `R`, `UniversalMulIdempPosValSemiring R ≃+* (Ideal R)ᵒᵈ / ⟨(r) * (r) = (r)⟩`. -/
noncomputable def universalMulIdempEquivIdealPrincipalQuotient :
    UniversalMulIdempPosValSemiring R ≃+*
      WithBakerOrder (ringConGen (fun a b : (Ideal R)ᵒᵈ ↦
        ∃ r : R, a = principalIdealVal R r * principalIdealVal R r ∧
          b = principalIdealVal R r)).Quotient := by
  let c : RingCon (Ideal R)ᵒᵈ := ringConGen fun a b ↦
    ∃ r : R, a = principalIdealVal R r * principalIdealVal R r ∧ b = principalIdealVal R r
  let qHom := (WithBakerOrder.toBakerRingEquiv c.Quotient).toRingHom.comp c.mk'
  let posToQ := qHom.comp (idealDualEquivUniversalPosVal R).symm.toRingHom
  have hidem : universalMulIdempCongruence R ≤ RingCon.ker posToQ := by
    dsimp only [universalMulIdempCongruence]; rw [RingCon.ringConGen_le]; rintro _ _ ⟨r⟩
    exact congrArg WithBakerOrder.toBaker (c.eq.mpr (RingCon.le_ringConGen _ _ ⟨r, rfl, rfl⟩))
  let fwd := ((universalMulIdempCongruence R).lift posToQ hidem).comp
    (WithBakerOrder.toBakerRingEquiv (universalMulIdempCongruence R).Quotient).symm.toRingHom
  let idealToUniv := noethValOfIdealHom (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R)
  have hc_le : c ≤ RingCon.ker idealToUniv := by
    rw [RingCon.ringConGen_le]; rintro _ _ ⟨r, rfl, rfl⟩
    change idealToUniv (principalIdealVal R r * principalIdealVal R r) =
      idealToUniv (principalIdealVal R r)
    rw [map_mul, noethValOfIdealHom_principalIdealVal]; exact IsMulIdempotentSemiring.mul_self _
  let bwd := (c.lift idealToUniv hc_le).comp
    (WithBakerOrder.toBakerRingEquiv c.Quotient).symm.toRingHom
  refine RingEquiv.ofRingHom fwd bwd ?_ (UniversalMulIdempPosValSemiring.hom_ext fun r ↦ by
    change bwd (posToQ (univPosVal R r)) = univMulIdempPosVal R r
    simp [posToQ, bwd, qHom, idealToUniv])
  ext q; obtain ⟨z, rfl⟩ := (WithBakerOrder.toBakerRingEquiv c.Quotient).surjective q
  obtain ⟨J, rfl⟩ := c.mk'_surjective z
  have hcomp : fwd.comp idealToUniv = qHom :=
    (existsUnique_ringHom_principalIdealVal_of_noetherian
      ((principalIdealVal R).comp qHom) ((isPositive_principalIdealVal R).comp qHom)).unique
      (SemiringValuation.ext fun r ↦ by
        change fwd (idealToUniv (principalIdealVal R r)) = qHom (principalIdealVal R r)
        rw [noethValOfIdealHom_principalIdealVal]
        change posToQ (univPosVal R r) = qHom (principalIdealVal R r); simp [posToQ]) rfl
  exact DFunLike.congr_fun hcomp J
/-- Over Noetherian `R`, `UniversalMulIdempPosValSemiring R ≃+* (Ideal R)ᵒᵈ / ⟨J * J = J⟩`. -/
noncomputable def universalMulIdempEquivIdealSqQuotient :
    UniversalMulIdempPosValSemiring R ≃+*
      WithBakerOrder (ringConGen (fun a b : (Ideal R)ᵒᵈ ↦ a = b * b)).Quotient := by
  have hcon_eq : ringConGen (fun a b : (Ideal R)ᵒᵈ ↦
      ∃ r : R, a = principalIdealVal R r * principalIdealVal R r ∧ b = principalIdealVal R r) =
      ringConGen (fun a b : (Ideal R)ᵒᵈ ↦ a = b * b) := by
    refine le_antisymm ?_ ?_
    · rw [RingCon.ringConGen_le]; rintro _ _ ⟨r, rfl, rfl⟩; exact RingCon.le_ringConGen _ _ rfl
    · rw [RingCon.ringConGen_le]; rintro a b rfl
      let e := universalMulIdempEquivIdealPrincipalQuotient R
      let c₁ := ringConGen (fun x y : (Ideal R)ᵒᵈ ↦
        ∃ r : R, x = principalIdealVal R r * principalIdealVal R r ∧ y = principalIdealVal R r)
      obtain ⟨u, hu⟩ := e.surjective (WithBakerOrder.toBaker (c₁.mk' b))
      refine c₁.eq.mp ((WithBakerOrder.toBakerRingEquiv c₁.Quotient).injective ?_)
      change WithBakerOrder.toBaker (c₁.mk' b) * WithBakerOrder.toBaker (c₁.mk' b) =
        WithBakerOrder.toBaker (c₁.mk' b)
      rw [← hu, ← map_mul, IsMulIdempotentSemiring.mul_self]
  exact (universalMulIdempEquivIdealPrincipalQuotient R).trans (hcon_eq ▸ RingEquiv.refl _)
end NoetherianIdealQuotient

/-! ### 5. Zariski spectrum valuation, radical closure theorem, and universal property -/

/-- The complete, commutative, multiplicatively idempotent Baker semiring of Zariski-closed subsets
of `PrimeSpectrum R`, with `+ = ∩`, `* = ∪`, `0 = Set.univ`, `1 = ∅`, and `A ≤ B ↔ A ⊆ B`. -/
abbrev ZariskiClosedSemiring (R : Type u) [CommRing R] : Type u :=
  ClosedTopologySemiring (PrimeSpectrum R)

section ZariskiSpectrumLaws
variable {R : Type u} [CommRing R]
/-- In `ZariskiClosedSemiring R`, addition is intersection `∩` of Zariski-closed subsets. -/
theorem zariskiClosedSemiring_add_coe (A B : ZariskiClosedSemiring R) :
    ((CoframeSemiring.toCoframe (A + B) : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) =
      ((CoframeSemiring.toCoframe A : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) ∩
      ((CoframeSemiring.toCoframe B : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) := rfl
/-- In `ZariskiClosedSemiring R`, multiplication is union `∪` of Zariski-closed subsets. -/
theorem zariskiClosedSemiring_mul_coe (A B : ZariskiClosedSemiring R) :
    ((CoframeSemiring.toCoframe (A * B) : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) =
      ((CoframeSemiring.toCoframe A : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) ∪
      ((CoframeSemiring.toCoframe B : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) := rfl
/-- In `ZariskiClosedSemiring R`, the Baker order is subset inclusion `⊆`. -/
theorem zariskiClosedSemiring_le_iff (A B : ZariskiClosedSemiring R) :
    A ≤ B ↔
      ((CoframeSemiring.toCoframe A : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) ⊆
      ((CoframeSemiring.toCoframe B : TopologicalSpace.Closeds (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) := Iff.rfl
end ZariskiSpectrumLaws
/-- In `ZariskiClosedSemiring R`, `0` is `Set.univ`. -/
theorem zariskiClosedSemiring_zero_coe (R : Type u) [CommRing R] :
    ((CoframeSemiring.toCoframe (0 : ZariskiClosedSemiring R) :
        TopologicalSpace.Closeds (PrimeSpectrum R)) : Set (PrimeSpectrum R)) = Set.univ := rfl
/-- In `ZariskiClosedSemiring R`, `1` is `∅`. -/
theorem zariskiClosedSemiring_one_coe (R : Type u) [CommRing R] :
    ((CoframeSemiring.toCoframe (1 : ZariskiClosedSemiring R) :
        TopologicalSpace.Closeds (PrimeSpectrum R)) : Set (PrimeSpectrum R)) = ∅ := rfl

/-- The distinguished Zariski-closed valuation `τ : R → ZariskiClosedSemiring R` sending `f` to
`D_f = {P ∈ PrimeSpectrum R | f ∈ P.asIdeal}` (`PrimeSpectrum.zeroLocus {f}`). -/
def zariskiVal (R : Type u) [CommRing R] : SemiringValuation R (ZariskiClosedSemiring R) :=
  SemiringValuation.ofCoframeMap
    (fun f ↦ ⟨PrimeSpectrum.zeroLocus {f}, PrimeSpectrum.isClosed_zeroLocus {f}⟩)
    (TopologicalSpace.Closeds.ext PrimeSpectrum.zeroLocus_singleton_zero)
    (TopologicalSpace.Closeds.ext PrimeSpectrum.zeroLocus_singleton_one)
    (fun a b P ⟨ha, hb⟩ ↦ by
      simp only [TopologicalSpace.Closeds.coe_mk, TopologicalSpace.Closeds.mem_mk,
        PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe] at ha hb ⊢
      exact P.asIdeal.add_mem ha hb)
    (fun a b ↦ TopologicalSpace.Closeds.ext (PrimeSpectrum.zeroLocus_singleton_mul a b))
/-- Definitional expansion of `zariskiVal R f`. -/
theorem zariskiVal_def (R : Type u) [CommRing R] (f : R) :
    zariskiVal R f = CoframeSemiring.ofCoframe
      ⟨PrimeSpectrum.zeroLocus {f}, PrimeSpectrum.isClosed_zeroLocus {f}⟩ := rfl
/-- Underlying subset of `zariskiVal R f` is `PrimeSpectrum.zeroLocus {f}`. -/
@[simp, grind =] theorem coe_toCoframe_zariskiVal (R : Type u) [CommRing R] (f : R) :
    ((CoframeSemiring.toCoframe (zariskiVal R f) :
        TopologicalSpace.Closeds (PrimeSpectrum R)) : Set (PrimeSpectrum R)) =
      PrimeSpectrum.zeroLocus {f} := rfl
/-- Membership in `zariskiVal R f`: `P ∈ D_f ↔ f ∈ P.asIdeal`. -/
@[simp, grind =] theorem mem_toCoframe_zariskiVal_iff {R : Type u} [CommRing R] {f : R}
    {P : PrimeSpectrum R} :
    P ∈ (CoframeSemiring.toCoframe (zariskiVal R f) :
      TopologicalSpace.Closeds (PrimeSpectrum R)) ↔ f ∈ P.asIdeal := by
  change P ∈ PrimeSpectrum.zeroLocus {f} ↔ f ∈ P.asIdeal; simp
/-- `zariskiVal R` is positive. -/
theorem isPositive_zariskiVal (R : Type u) [CommRing R] : (zariskiVal R).IsPositive :=
  fun r ↦ CoframeSemiring.one_le (zariskiVal R r)
/-- `zariskiVal R` is positive and multiplicatively idempotent. -/
theorem isMulIdempPositive_zariskiVal (R : Type u) [CommRing R] :
    (zariskiVal R).IsMulIdempPositive := ⟨isPositive_zariskiVal R, inferInstance⟩
/-- Under `zariskiVal R`, `valOfIdeal` sends `J` to `PrimeSpectrum.zeroLocus (J : Set R)`. -/
theorem coe_toCoframe_valOfIdeal_zariskiVal (R : Type u) [CommRing R] (J : Ideal R) :
    ((CoframeSemiring.toCoframe (valOfIdeal (zariskiVal R) (OrderDual.toDual J)) :
        TopologicalSpace.Closeds (PrimeSpectrum R)) : Set (PrimeSpectrum R)) =
      PrimeSpectrum.zeroLocus (J : Set R) := by
  ext P
  change P ∈ (⨅ j ∈ J, (CoframeSemiring.toCoframe (zariskiVal R j) :
      TopologicalSpace.Closeds (PrimeSpectrum R))) ↔ P ∈ PrimeSpectrum.zeroLocus (J : Set R)
  simp [PrimeSpectrum.mem_zeroLocus, Set.subset_def]
/-- Under `zariskiVal R`, `idealOfVal` sends `X` to `PrimeSpectrum.vanishingIdeal X`. -/
theorem ofDual_idealOfVal_zariskiVal (R : Type u) [CommRing R] (X : ZariskiClosedSemiring R) :
    OrderDual.ofDual (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X) =
      PrimeSpectrum.vanishingIdeal
        ((CoframeSemiring.toCoframe X : TopologicalSpace.Closeds (PrimeSpectrum R)) :
          Set (PrimeSpectrum R)) := by
  ext f; rw [mem_ofDual_idealOfVal_iff, PrimeSpectrum.mem_vanishingIdeal]
  change ((CoframeSemiring.toCoframe X : TopologicalSpace.Closeds (PrimeSpectrum R)) :
      Set (PrimeSpectrum R)) ⊆ PrimeSpectrum.zeroLocus {f} ↔ _
  simp [Set.subset_def]
/-- **Radical closure on `PrimeSpectrum R`**: `I(N(J)) = J.radical` under `zariskiVal R`. -/
theorem ofDual_idealOfVal_valOfIdeal_zariskiVal (R : Type u) [CommRing R] (J : Ideal R) :
    OrderDual.ofDual (idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
      (valOfIdeal (zariskiVal R) (OrderDual.toDual J))) = J.radical := by
  rw [ofDual_idealOfVal_zariskiVal, coe_toCoframe_valOfIdeal_zariskiVal,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
/-- An ideal `J : Ideal R` of an arbitrary commutative ring `R` is closed under the Galois
correspondence of `zariskiVal R` (`I(N(J)) = J`) if and only if `J` is radical. -/
theorem idealOfVal_valOfIdeal_zariskiVal_eq_iff_isRadical (R : Type u) [CommRing R] (J : Ideal R) :
    idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
      (valOfIdeal (zariskiVal R) (OrderDual.toDual J)) = OrderDual.toDual J ↔ J.IsRadical := by
  rw [← OrderDual.ofDual_inj, ofDual_idealOfVal_valOfIdeal_zariskiVal, OrderDual.ofDual_toDual]
  exact ⟨fun h ↦ h ▸ J.radical_isRadical, Ideal.IsRadical.radical⟩
/-- Every Zariski-closed subset `X` satisfies `N(I(X)) = X`. -/
@[simp, grind =] theorem valOfIdeal_idealOfVal_zariskiVal (R : Type u) [CommRing R]
    (X : ZariskiClosedSemiring R) :
    valOfIdeal (zariskiVal R) (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X) = X := by
  apply CoframeSemiring.toCoframe.injective; apply TopologicalSpace.Closeds.ext
  have h := coe_toCoframe_valOfIdeal_zariskiVal R
    (OrderDual.ofDual (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X))
  rw [OrderDual.toDual_ofDual] at h
  rw [h, ofDual_idealOfVal_zariskiVal, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  exact (CoframeSemiring.toCoframe X).isClosed.closure_eq
/-- `valOfIdeal (zariskiVal R) : (Ideal R)ᵒᵈ → ZariskiClosedSemiring R` is surjective. -/
theorem valOfIdeal_zariskiVal_surjective (R : Type u) [CommRing R] :
    Function.Surjective (valOfIdeal (zariskiVal R)) :=
  fun X ↦ ⟨idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X,
    valOfIdeal_idealOfVal_zariskiVal R X⟩
/-- **Radical closure theorem for `Γ_R^{id}` (Noetherian case)**: over a Noetherian commutative ring
`R`, `I(N(J)) = J.radical` under `(UniversalMulIdempPosValSemiring R, univMulIdempPosVal R)`. -/
theorem ofDual_idealOfVal_noethValOfIdealHom_univMulIdempPosVal (R : Type u) [CommRing R]
    [IsNoetherianRing R] (J : Ideal R) :
    OrderDual.ofDual (idealOfVal (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R)
      (noethValOfIdealHom (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R)
        (OrderDual.toDual J))) = J.radical := by
  let ν := univMulIdempPosVal R; let hν := isPositive_univMulIdempPosVal R
  let τ := zariskiVal R; let hτ := isPositive_zariskiVal R
  let f := UniversalMulIdempPosValSemiring.lift τ hτ
  have hI_le : ∀ x : UniversalMulIdempPosValSemiring R,
      OrderDual.ofDual (idealOfVal ν hν x) ≤ OrderDual.ofDual (idealOfVal τ hτ (f x)) :=
    fun x r hr ↦ (ringHom_monotone f hr).trans_eq
      (UniversalMulIdempPosValSemiring.lift_univMulIdempPosVal τ hτ r)
  have hN_comp : f.comp (noethValOfIdealHom ν hν) = (valOfIdealHom τ hτ).toRingHom := by
    refine (existsUnique_ringHom_principalIdealVal_of_noetherian τ hτ).unique ?_
      (comp_valOfIdealHom τ hτ)
    refine SemiringValuation.ext fun r ↦ ?_
    change f (noethValOfIdealHom ν hν (principalIdealVal R r)) = τ r
    rw [noethValOfIdealHom_principalIdealVal]
    exact UniversalMulIdempPosValSemiring.lift_univMulIdempPosVal τ hτ r
  have hupper : OrderDual.ofDual (idealOfVal ν hν
      (noethValOfIdealHom ν hν (OrderDual.toDual J))) ≤ J.radical := by
    refine (hI_le (noethValOfIdealHom ν hν (OrderDual.toDual J))).trans ?_
    have hfN : f (noethValOfIdealHom ν hν (OrderDual.toDual J)) =
        valOfIdeal τ (OrderDual.toDual J) := DFunLike.congr_fun hN_comp (OrderDual.toDual J)
    rw [hfN, ofDual_idealOfVal_valOfIdeal_zariskiVal]
  exact le_antisymm hupper (radical_le_ofDual_idealOfVal_noethValOfIdealHom ν hν J)
/-- Over Noetherian `R`, `J : Ideal R` is closed under the correspondence between `(Ideal R)ᵒᵈ` and
`UniversalMulIdempPosValSemiring R` if and only if `J` is radical. -/
theorem idealOfVal_noethValOfIdealHom_univMulIdempPosVal_eq_iff_isRadical (R : Type u) [CommRing R]
    [IsNoetherianRing R] (J : Ideal R) :
    idealOfVal (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R)
      (noethValOfIdealHom (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R)
        (OrderDual.toDual J)) = OrderDual.toDual J ↔ J.IsRadical := by
  rw [← OrderDual.ofDual_inj, ofDual_idealOfVal_noethValOfIdealHom_univMulIdempPosVal,
    OrderDual.ofDual_toDual]
  exact ⟨fun h ↦ h ▸ J.radical_isRadical, Ideal.IsRadical.radical⟩

/-! ### 6. Universal property of the Zariski spectrum across all completeness tiers -/

section CompleteTierUniversal
variable {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ] [CompleteLattice Γ]
  [IsCompleteBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
private lemma valOfIdeal_idealOfVal_zariski_valOfIdeal (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) (J : (Ideal R)ᵒᵈ) :
    valOfIdeal ν (idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
      (valOfIdeal (zariskiVal R) J)) = valOfIdeal ν J := by
  induction J using OrderDual.rec with | toDual K =>
    have hrad : idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
        (valOfIdeal (zariskiVal R) (OrderDual.toDual K)) = OrderDual.toDual K.radical :=
      OrderDual.ofDual.injective (ofDual_idealOfVal_valOfIdeal_zariskiVal R K)
    rw [hrad, valOfIdeal_radical_eq ν hν K]

/-- Universal complete Baker semiring homomorphism `ZariskiClosedSemiring R → Γ` factoring any
positive valuation `ν` into a complete multiplicatively idempotent Baker semiring `Γ`. -/
noncomputable def zariskiCompleteLift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    CompleteBakerSemiringHom (ZariskiClosedSemiring R) Γ where
  toFun X := valOfIdeal ν (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X)
  map_zero' := by
    have h0 : (0 : ZariskiClosedSemiring R) = valOfIdeal (zariskiVal R) 0 :=
      (valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_zero.symm
    rw [h0, valOfIdeal_idealOfVal_zariski_valOfIdeal ν hν 0]; exact (valOfIdealHom ν hν).map_zero
  map_one' := by
    have h1 : (1 : ZariskiClosedSemiring R) = valOfIdeal (zariskiVal R) 1 :=
      (valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_one.symm
    rw [h1, valOfIdeal_idealOfVal_zariski_valOfIdeal ν hν 1]; exact (valOfIdealHom ν hν).map_one
  map_add' X Y := by
    let Iτ := idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
    have hXY : X + Y = valOfIdeal (zariskiVal R) (Iτ X + Iτ Y) := by
      conv_lhs => rw [← valOfIdeal_idealOfVal_zariskiVal R X,
        ← valOfIdeal_idealOfVal_zariskiVal R Y]
      exact ((valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_add _ _).symm
    rw [hXY, valOfIdeal_idealOfVal_zariski_valOfIdeal ν hν]
    exact (valOfIdealHom ν hν).map_add (Iτ X) (Iτ Y)
  map_mul' X Y := by
    let Iτ := idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
    have hXY : X * Y = valOfIdeal (zariskiVal R) (Iτ X * Iτ Y) := by
      conv_lhs => rw [← valOfIdeal_idealOfVal_zariskiVal R X,
        ← valOfIdeal_idealOfVal_zariskiVal R Y]
      exact ((valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_mul _ _).symm
    rw [hXY, valOfIdeal_idealOfVal_zariski_valOfIdeal ν hν]
    exact (valOfIdealHom ν hν).map_mul (Iτ X) (Iτ Y)
  map_sInf' s := by
    let Iτ := idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
    have hs : sInf s = valOfIdeal (zariskiVal R) (⨅ x : ↥s, Iτ x.1) := by
      have hm := (valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_iInf fun x : ↥s ↦
        Iτ x.1
      rw [valOfIdealHom_apply] at hm; rw [hm, sInf_eq_iInf']
      exact iInf_congr fun x ↦ (valOfIdeal_idealOfVal_zariskiVal R x.1).symm
    rw [hs, valOfIdeal_idealOfVal_zariski_valOfIdeal ν hν]
    have hmν := (valOfIdealHom ν hν).map_iInf fun x : ↥s ↦ Iτ x.1
    rw [valOfIdealHom_apply] at hmν; exact hmν.trans iInf_subtype
/-- Explicit formula for `zariskiCompleteLift ν hν X`. -/
@[simp, grind =] theorem zariskiCompleteLift_apply (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (X : ZariskiClosedSemiring R) :
    zariskiCompleteLift ν hν X =
      valOfIdeal ν (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X) := rfl
/-- `zariskiCompleteLift ν hν` maps `valOfIdeal (zariskiVal R) J` to `valOfIdeal ν J`. -/
theorem zariskiCompleteLift_valOfIdeal_zariskiVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (J : (Ideal R)ᵒᵈ) :
    zariskiCompleteLift ν hν (valOfIdeal (zariskiVal R) J) = valOfIdeal ν J :=
  valOfIdeal_idealOfVal_zariski_valOfIdeal ν hν J
/-- Evaluating `zariskiCompleteLift ν hν` at `zariskiVal R r` recovers `ν r`. -/
@[grind =] theorem zariskiCompleteLift_zariskiVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (r : R) : zariskiCompleteLift ν hν (zariskiVal R r) = ν r := by
  rw [← valOfIdeal_principalIdealVal (zariskiVal R) (isPositive_zariskiVal R) r,
    zariskiCompleteLift_valOfIdeal_zariskiVal, valOfIdeal_principalIdealVal ν hν r]
/-- Pushing `zariskiVal R` forward along `zariskiCompleteLift ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_zariskiCompleteLift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (zariskiVal R).comp (zariskiCompleteLift ν hν).toRingHom = ν :=
  SemiringValuation.ext (zariskiCompleteLift_zariskiVal ν hν)
/-- **Universal property of the Zariski spectrum (complete tier)**: every positive valuation `ν`
into a complete multiplicatively idempotent Baker semiring `Γ` factors uniquely. -/
theorem existsUnique_completeHom_zariskiVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ∃! φ : CompleteBakerSemiringHom (ZariskiClosedSemiring R) Γ,
      (zariskiVal R).comp φ.toRingHom = ν := by
  refine ⟨zariskiCompleteLift ν hν, comp_zariskiCompleteLift ν hν, fun φ hφ ↦ ?_⟩
  let Nτ := valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)
  have hcomp : φ.comp Nτ = valOfIdealHom ν hν :=
    (existsUnique_completeHom_principalIdealVal ν hν).unique
      (SemiringValuation.ext fun r ↦ by
        change φ (valOfIdeal (zariskiVal R) (principalIdealVal R r)) = ν r
        rw [valOfIdeal_principalIdealVal (zariskiVal R) (isPositive_zariskiVal R) r]
        exact DFunLike.congr_fun hφ r)
      (comp_valOfIdealHom ν hν)
  ext X; conv_lhs => rw [← valOfIdeal_idealOfVal_zariskiVal R X]
  exact DFunLike.congr_fun hcomp (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X)
variable (R Γ) in
/-- Bijection between `CompleteBakerSemiringHom (ZariskiClosedSemiring R) Γ` and valuations. -/
noncomputable def completeHomEquivMulIdempPosValuation :
    CompleteBakerSemiringHom (ZariskiClosedSemiring R) Γ ≃
      {ν : SemiringValuation R Γ // ν.IsMulIdempPositive} where
  toFun φ := ⟨(zariskiVal R).comp φ.toRingHom,
    (isPositive_zariskiVal R).comp φ.toRingHom, inferInstance⟩
  invFun ν := zariskiCompleteLift ν.1 ν.2.1
  left_inv φ := (existsUnique_completeHom_zariskiVal ((zariskiVal R).comp φ.toRingHom)
    ((isPositive_zariskiVal R).comp φ.toRingHom)).unique (comp_zariskiCompleteLift _ _) rfl
  right_inv ν := Subtype.ext (comp_zariskiCompleteLift ν.1 ν.2.1)
end CompleteTierUniversal

/-- Slice category object of complete positive multiplicatively idempotent valuations of `R`. -/
structure CompleteMulIdempPosValuationSliceCat (R : Type u) [CommRing R] : Type (u + 1) where
  /-- Codomain complete Baker semiring `Γ`. -/
  carrier : Type u
  /-- Unital semiring structure on `carrier`. -/
  [semiring : Semiring carrier]
  /-- Complete lattice structure on `carrier`. -/
  [completeLattice : CompleteLattice carrier]
  /-- Complete Baker semiring compatibility on `carrier`. -/
  [isCompleteBaker : IsCompleteBakerSemiring carrier]
  /-- Multiplicative idempotence on `carrier`. -/
  [isMulIdemp : IsMulIdempotentSemiring carrier]
  /-- Generalized semiring valuation `R → carrier`. -/
  val : SemiringValuation R carrier
  /-- Positivity of `val`. -/
  isPos : val.IsPositive
attribute [local instance] CompleteMulIdempPosValuationSliceCat.semiring
  CompleteMulIdempPosValuationSliceCat.completeLattice
  CompleteMulIdempPosValuationSliceCat.isCompleteBaker
  CompleteMulIdempPosValuationSliceCat.isMulIdemp
/-- Morphism type in `CompleteMulIdempPosValuationSliceCat R`. -/
abbrev CompleteMulIdempPosValuationSliceCat.Hom {R : Type u} [CommRing R]
    (X Y : CompleteMulIdempPosValuationSliceCat R) : Type u :=
  {φ : CompleteBakerSemiringHom X.carrier Y.carrier // X.val.comp φ.toRingHom = Y.val}
/-- Category structure on `CompleteMulIdempPosValuationSliceCat R`. -/
instance instCategoryCompleteMulIdempPosValuationSliceCat (R : Type u) [CommRing R] :
    CategoryTheory.Category.{u} (CompleteMulIdempPosValuationSliceCat R) where
  Hom := CompleteMulIdempPosValuationSliceCat.Hom
  id X := ⟨CompleteBakerSemiringHom.id X.carrier, SemiringValuation.ext fun _ ↦ rfl⟩
  comp f g := ⟨g.1.comp f.1, SemiringValuation.ext fun r ↦
    (congrArg g.1 (DFunLike.congr_fun f.2 r)).trans (DFunLike.congr_fun g.2 r)⟩
  id_comp _ := Subtype.ext (CompleteBakerSemiringHom.ext fun _ ↦ rfl)
  comp_id _ := Subtype.ext (CompleteBakerSemiringHom.ext fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (CompleteBakerSemiringHom.ext fun _ ↦ rfl)
/-- Canonical initial object `(ZariskiClosedSemiring R, zariskiVal R)`. -/
def zariskiCompleteInitialObj (R : Type u) [CommRing R] :
    CompleteMulIdempPosValuationSliceCat R where
  carrier := ZariskiClosedSemiring R; val := zariskiVal R; isPos := isPositive_zariskiVal R
/-- `(ZariskiClosedSemiring R, zariskiVal R)` is initial in
`CompleteMulIdempPosValuationSliceCat R`. -/
noncomputable def isInitialZariskiComplete (R : Type u) [CommRing R] :
    CategoryTheory.Limits.IsInitial (zariskiCompleteInitialObj R) :=
  CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun Y ↦ (⟨zariskiCompleteLift Y.val Y.isPos, comp_zariskiCompleteLift Y.val Y.isPos⟩ :
      CompleteMulIdempPosValuationSliceCat.Hom _ Y))
    (fun Y m ↦ Subtype.ext <| (existsUnique_completeHom_zariskiVal Y.val Y.isPos).unique m.2
      (comp_zariskiCompleteLift Y.val Y.isPos))
/-- `CompleteMulIdempPosValuationSliceCat R` has an initial object. -/
instance instHasInitialCompleteMulIdempPosValuationSliceCat (R : Type u) [CommRing R] :
    CategoryTheory.Limits.HasInitial (CompleteMulIdempPosValuationSliceCat R) :=
  CategoryTheory.Limits.IsInitial.hasInitial (isInitialZariskiComplete R)

section CardCompleteTierUniversal
variable {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ]
  [IsCardCompleteBakerSemiring (Cardinal.mk R) Γ] [IsMulIdempotentSemiring Γ]
private lemma cardValOfIdeal_zariskiVal_eq_valOfIdeal (J : (Ideal R)ᵒᵈ) :
    cardValOfIdeal (zariskiVal R) J = valOfIdeal (zariskiVal R) J := by
  have gc₁ := galoisConnection_idealOfVal_cardValOfIdeal (zariskiVal R) (isPositive_zariskiVal R)
  have gc₂ := galoisConnection_idealOfVal_valOfIdeal (zariskiVal R) (isPositive_zariskiVal R)
  exact le_antisymm ((gc₂ _ J).mp ((gc₁ _ J).mpr le_rfl)) ((gc₁ _ J).mp ((gc₂ _ J).mpr le_rfl))
private lemma cardValOfIdeal_idealOfVal_zariskiVal (X : ZariskiClosedSemiring R) :
    cardValOfIdeal (zariskiVal R) (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X) = X :=
  (cardValOfIdeal_zariskiVal_eq_valOfIdeal _).trans (valOfIdeal_idealOfVal_zariskiVal R X)
private lemma cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) (J : (Ideal R)ᵒᵈ) :
    cardValOfIdeal ν (idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
      (cardValOfIdeal (zariskiVal R) J)) = cardValOfIdeal ν J := by
  rw [cardValOfIdeal_zariskiVal_eq_valOfIdeal]
  induction J using OrderDual.rec with | toDual K =>
    have hrad : idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
        (valOfIdeal (zariskiVal R) (OrderDual.toDual K)) = OrderDual.toDual K.radical :=
      OrderDual.ofDual.injective (ofDual_idealOfVal_valOfIdeal_zariskiVal R K)
    rw [hrad, cardValOfIdeal_radical_eq ν hν K]

/-- Universal `#R`-complete Baker semiring homomorphism `ZariskiClosedSemiring R → Γ` factoring any
positive valuation `ν` into an `#R`-complete multiplicatively idempotent Baker semiring `Γ`. -/
noncomputable def zariskiCardCompleteLift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    CardCompleteBakerSemiringHom (Cardinal.mk R) (ZariskiClosedSemiring R) Γ where
  toFun X := cardValOfIdeal ν (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X)
  map_zero' := by
    have h0 : (0 : ZariskiClosedSemiring R) = cardValOfIdeal (zariskiVal R) 0 :=
      (cardValOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_zero.symm
    rw [h0, cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal ν hν 0]
    exact (cardValOfIdealHom ν hν).map_zero
  map_one' := by
    have h1 : (1 : ZariskiClosedSemiring R) = cardValOfIdeal (zariskiVal R) 1 :=
      (cardValOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_one.symm
    rw [h1, cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal ν hν 1]
    exact (cardValOfIdealHom ν hν).map_one
  map_add' X Y := by
    let Iτ := idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
    have hXY : X + Y = cardValOfIdeal (zariskiVal R) (Iτ X + Iτ Y) := by
      conv_lhs => rw [← cardValOfIdeal_idealOfVal_zariskiVal X,
        ← cardValOfIdeal_idealOfVal_zariskiVal Y]
      exact ((cardValOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_add _ _).symm
    rw [hXY, cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal ν hν]
    exact (cardValOfIdealHom ν hν).map_add (Iτ X) (Iτ Y)
  map_mul' X Y := by
    let Iτ := idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
    have hXY : X * Y = cardValOfIdeal (zariskiVal R) (Iτ X * Iτ Y) := by
      conv_lhs => rw [← cardValOfIdeal_idealOfVal_zariskiVal X,
        ← cardValOfIdeal_idealOfVal_zariskiVal Y]
      exact ((cardValOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_mul _ _).symm
    rw [hXY, cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal ν hν]
    exact (cardValOfIdealHom ν hν).map_mul (Iτ X) (Iτ Y)
  map_csum' {ι} hι f := by
    let Iτ := idealOfVal (zariskiVal R) (isPositive_zariskiVal R)
    have hs : csum hι f = cardValOfIdeal (zariskiVal R) (csum hι fun i ↦ Iτ (f i)) := by
      have hm := (cardValOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)).map_csum hι
        fun i ↦ Iτ (f i)
      rw [cardValOfIdealHom_apply] at hm; rw [hm]
      exact congrArg (csum hι) (funext fun i ↦ (cardValOfIdeal_idealOfVal_zariskiVal (f i)).symm)
    rw [hs, cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal ν hν]
    have hmν := (cardValOfIdealHom ν hν).map_csum hι fun i ↦ Iτ (f i)
    rwa [cardValOfIdealHom_apply] at hmν
/-- Explicit formula for `zariskiCardCompleteLift ν hν X`. -/
@[simp, grind =] theorem zariskiCardCompleteLift_apply (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) (X : ZariskiClosedSemiring R) :
    zariskiCardCompleteLift ν hν X =
      cardValOfIdeal ν (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X) := rfl
/-- Pushing `zariskiVal R` forward along `zariskiCardCompleteLift ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_zariskiCardCompleteLift (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) : (zariskiVal R).comp (zariskiCardCompleteLift ν hν).toRingHom = ν :=
  SemiringValuation.ext fun r ↦ by
    change zariskiCardCompleteLift ν hν (zariskiVal R r) = ν r
    rw [zariskiCardCompleteLift_apply,
      ← cardValOfIdeal_principalIdealVal (zariskiVal R) (isPositive_zariskiVal R) r,
      cardValOfIdeal_idealOfVal_zariski_cardValOfIdeal ν hν,
      cardValOfIdeal_principalIdealVal ν hν r]
/-- **Universal property of the Zariski spectrum (`#R`-complete tier)**: every positive valuation
`ν` into an `#R`-complete multiplicatively idempotent Baker semiring `Γ` factors uniquely. -/
theorem existsUnique_cardCompleteHom_zariskiVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ∃! φ : CardCompleteBakerSemiringHom (Cardinal.mk R) (ZariskiClosedSemiring R) Γ,
      (zariskiVal R).comp φ.toRingHom = ν := by
  refine ⟨zariskiCardCompleteLift ν hν, comp_zariskiCardCompleteLift ν hν, fun φ hφ ↦ ?_⟩
  let Nτ := cardValOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)
  have hcomp : φ.comp Nτ = cardValOfIdealHom ν hν :=
    (existsUnique_cardCompleteHom_principalIdealVal ν hν).unique
      (SemiringValuation.ext fun r ↦ by
        change φ (cardValOfIdeal (zariskiVal R) (principalIdealVal R r)) = ν r
        rw [cardValOfIdeal_principalIdealVal (zariskiVal R) (isPositive_zariskiVal R) r]
        exact DFunLike.congr_fun hφ r)
      (comp_cardValOfIdealHom ν hν)
  ext X; conv_lhs => rw [← cardValOfIdeal_idealOfVal_zariskiVal X]
  exact DFunLike.congr_fun hcomp (idealOfVal (zariskiVal R) (isPositive_zariskiVal R) X)
end CardCompleteTierUniversal

section NoetherianTierUniversal
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
private lemma toDual_pow_ideal {S : Type*} [CommRing S] (I : Ideal S) :
    ∀ n : ℕ, (OrderDual.toDual I) ^ n = OrderDual.toDual (I ^ n)
  | 0 => rfl
  | n + 1 => by rw [pow_succ, pow_succ, toDual_pow_ideal I n]; rfl
/-- Over Noetherian `R`, every ideal `J` is congruent to `J.radical` in `(Ideal R)ᵒᵈ` modulo
`ringConGen (fun a b ↦ a = b * b)`. -/
theorem ideal_radical_rel_self_of_noetherian (J : Ideal R) :
    ringConGen (fun a b : (Ideal R)ᵒᵈ ↦ a = b * b)
      (OrderDual.toDual J.radical) (OrderDual.toDual J) := by
  let c := ringConGen (fun a b : (Ideal R)ᵒᵈ ↦ a = b * b)
  let _ : IsMulIdempotentSemiring c.Quotient := ⟨fun q ↦ by
    obtain ⟨x, rfl⟩ := c.mk'_surjective q; exact c.eq.mpr (RingCon.le_ringConGen _ _ rfl)⟩
  obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg J (IsNoetherian.noetherian J.radical)
  let qHom := (WithBakerOrder.toBakerRingEquiv c.Quotient).toRingHom.comp c.mk'
  have hpow_eq : c.mk' (OrderDual.toDual (J.radical ^ (n + 1))) =
      c.mk' (OrderDual.toDual J.radical) := by
    rw [← toDual_pow_ideal, map_pow]
    exact IsMulIdempotentSemiring.pow_succ_eq_self (c.mk' (OrderDual.toDual J.radical)) n
  have hmn : J.radical ^ (n + 1) ≤ J := (pow_succ J.radical n).le.trans (Ideal.mul_le_left.trans hn)
  have hle₁ := ringHom_monotone qHom (OrderDual.toDual_le_toDual.mpr (Ideal.le_radical (I := J)))
  have hle₂ : qHom (OrderDual.toDual J) ≤ qHom (OrderDual.toDual J.radical) := by
    have hp : qHom (OrderDual.toDual (J.radical ^ (n + 1))) = qHom (OrderDual.toDual J.radical) :=
      congrArg WithBakerOrder.toBaker hpow_eq
    exact (ringHom_monotone qHom (OrderDual.toDual_le_toDual.mpr hmn)).trans_eq hp
  exact c.eq.mp (WithBakerOrder.toBaker.injective (le_antisymm hle₁ hle₂))
variable (R) in
/-- **Noetherian Zariski spectrum isomorphism**: `UniversalMulIdempPosValSemiring R ≃+*
ZariskiClosedSemiring R` for Noetherian `R`. -/
noncomputable def univMulIdempPosValEquivZariski :
    UniversalMulIdempPosValSemiring R ≃+* ZariskiClosedSemiring R := by
  let Φ := UniversalMulIdempPosValSemiring.lift (zariskiVal R) (isPositive_zariskiVal R)
  let NΓ := noethValOfIdealHom (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R)
  let Nτ := valOfIdealHom (zariskiVal R) (isPositive_zariskiVal R)
  have hcomp : Φ.comp NΓ = Nτ.toRingHom :=
    (existsUnique_ringHom_principalIdealVal_of_noetherian
      (zariskiVal R) (isPositive_zariskiVal R)).unique
      (SemiringValuation.ext fun r ↦ by simp [NΓ, Φ]) (comp_valOfIdealHom _ _)
  refine RingEquiv.ofBijective Φ ⟨fun x y hxy ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := exists_finset_sum_univMulIdempPosVal x
    obtain ⟨t, rfl⟩ := exists_finset_sum_univMulIdempPosVal y
    let J₁ := Ideal.span (s : Set R); let J₂ := Ideal.span (t : Set R)
    have hx := (noethValOfIdealHom_span (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R) s)
    have hy := (noethValOfIdealHom_span (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R) t)
    have hτ_eq : valOfIdeal (zariskiVal R) (OrderDual.toDual J₁) =
        valOfIdeal (zariskiVal R) (OrderDual.toDual J₂) := by
      calc valOfIdeal (zariskiVal R) (OrderDual.toDual J₁)
        _ = Φ (NΓ (OrderDual.toDual J₁)) := (DFunLike.congr_fun hcomp (OrderDual.toDual J₁)).symm
        _ = Φ (NΓ (OrderDual.toDual J₂)) := by rw [hx, hy, hxy]
        _ = valOfIdeal (zariskiVal R) (OrderDual.toDual J₂) :=
          DFunLike.congr_fun hcomp (OrderDual.toDual J₂)
    have hrad : J₁.radical = J₂.radical := by
      rw [← ofDual_idealOfVal_valOfIdeal_zariskiVal R J₁, hτ_eq,
        ofDual_idealOfVal_valOfIdeal_zariskiVal R J₂]
    rw [← hx, ← hy, ← noethValOfIdealHom_radical_eq _ _ J₁, hrad,
      noethValOfIdealHom_radical_eq _ _ J₂]
  · obtain ⟨J, hJ⟩ := valOfIdeal_zariskiVal_surjective R X
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (OrderDual.ofDual J)
    have hJeq : J = OrderDual.toDual (Ideal.span (s : Set R)) := OrderDual.ofDual.injective hs.symm
    refine ⟨∑ a ∈ s, univMulIdempPosVal R a, ?_⟩
    rw [← noethValOfIdealHom_span (univMulIdempPosVal R) (isPositive_univMulIdempPosVal R) s]
    exact (DFunLike.congr_fun hcomp (OrderDual.toDual (Ideal.span (s : Set R)))).trans (hJeq ▸ hJ)
/-- `univMulIdempPosValEquivZariski R` sends `univMulIdempPosVal R r` to `zariskiVal R r`. -/
@[simp, grind =] theorem univMulIdempPosValEquivZariski_apply_val (r : R) :
    univMulIdempPosValEquivZariski R (univMulIdempPosVal R r) = zariskiVal R r := rfl

section ArbitraryCodomain
variable {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ] [IsMulIdempotentSemiring Γ]
/-- Universal semiring homomorphism `ZariskiClosedSemiring R →+* Γ` over Noetherian `R` into an
arbitrary multiplicatively idempotent Baker semiring `Γ`. -/
noncomputable def zariskiNoethLift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ZariskiClosedSemiring R →+* Γ :=
  (UniversalMulIdempPosValSemiring.lift ν hν).comp (univMulIdempPosValEquivZariski R).symm.toRingHom
/-- Pushing `zariskiVal R` forward along `zariskiNoethLift ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_zariskiNoethLift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (zariskiVal R).comp (zariskiNoethLift ν hν) = ν :=
  SemiringValuation.ext fun r ↦ by
    have hsymm : (univMulIdempPosValEquivZariski R).symm (zariskiVal R r) =
        univMulIdempPosVal R r :=
      (univMulIdempPosValEquivZariski R).symm_apply_apply (univMulIdempPosVal R r)
    change UniversalMulIdempPosValSemiring.lift ν hν
        ((univMulIdempPosValEquivZariski R).symm (zariskiVal R r)) = ν r
    rw [hsymm, UniversalMulIdempPosValSemiring.lift_univMulIdempPosVal]
/-- **Universal property of the Zariski spectrum (Noetherian tier)**: `(ZariskiClosedSemiring R,
zariskiVal R)` is initial among all positive multiplicatively idempotent valuations on `R`. -/
theorem existsUnique_ringHom_zariskiVal_of_noetherian (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) : ∃! φ : ZariskiClosedSemiring R →+* Γ, (zariskiVal R).comp φ = ν := by
  refine ⟨zariskiNoethLift ν hν, comp_zariskiNoethLift ν hν, fun φ hφ ↦ ?_⟩
  have heq := UniversalMulIdempPosValSemiring.ringHom_eq_lift (φ := φ.comp
    (univMulIdempPosValEquivZariski R).toRingHom) hν
    (SemiringValuation.ext fun r ↦ DFunLike.congr_fun hφ r)
  ext X; conv_lhs => rw [← (univMulIdempPosValEquivZariski R).apply_symm_apply X]
  exact DFunLike.congr_fun heq ((univMulIdempPosValEquivZariski R).symm X)
end ArbitraryCodomain
end NoetherianTierUniversal

/-! ### 7. Frame-theoretic coframe uniqueness, prime elements, summary, and `ℤ` benchmarks -/

/-- Frame-theoretic spectrum universal property for `D : R → CoframeSemiring C`. -/
def IsUniversalCoframeValuation {R : Type u} [CommRing R] {C : Type u} [Order.Coframe C]
    (D : SemiringValuation R (CoframeSemiring C)) : Prop :=
  ∀ (Γ : Type u) [Semiring Γ] [CompleteLattice Γ] [IsCompleteBakerSemiring Γ]
    [IsMulIdempotentSemiring Γ] (ν : SemiringValuation R Γ), ν.IsPositive →
    ∃! φ : CompleteBakerSemiringHom (CoframeSemiring C) Γ, D.comp φ.toRingHom = ν
/-- Definitional expansion of `IsUniversalCoframeValuation`. -/
theorem isUniversalCoframeValuation_def {R : Type u} [CommRing R] {C : Type u} [Order.Coframe C]
    (D : SemiringValuation R (CoframeSemiring C)) :
    IsUniversalCoframeValuation D ↔
      ∀ (Γ : Type u) [Semiring Γ] [CompleteLattice Γ] [IsCompleteBakerSemiring Γ]
        [IsMulIdempotentSemiring Γ] (ν : SemiringValuation R Γ), ν.IsPositive →
        ∃! φ : CompleteBakerSemiringHom (CoframeSemiring C) Γ, D.comp φ.toRingHom = ν := Iff.rfl
/-- `zariskiVal R` satisfies `IsUniversalCoframeValuation`. -/
theorem isUniversalCoframeValuation_zariskiVal (R : Type u) [CommRing R] :
    IsUniversalCoframeValuation (zariskiVal R) :=
  fun _ _ _ _ _ ν hν ↦ existsUnique_completeHom_zariskiVal ν hν
private def completeHomOfRingEquiv {S S' : Type*} [Semiring S] [CompleteLattice S]
    [IsBakerSemiring S] [Semiring S'] [CompleteLattice S'] [IsBakerSemiring S']
    (e : S ≃+* S') : CompleteBakerSemiringHom S S' where
  toRingHom := e.toRingHom; map_sInf' s := (ringEquivOrderIso e).map_sInf s
/-- **Coframe uniqueness up to unique semiring isomorphism**: any `D` satisfying
`IsUniversalCoframeValuation D` admits a unique `ZariskiClosedSemiring R ≃+* CoframeSemiring C`
commuting with `zariskiVal R` and `D`. -/
theorem existsUnique_ringEquiv_of_isUniversalCoframeValuation {R : Type u} [CommRing R]
    {C : Type u} [Order.Coframe C] (D : SemiringValuation R (CoframeSemiring C))
    (hD : IsUniversalCoframeValuation D) :
    ∃! e : ZariskiClosedSemiring R ≃+* CoframeSemiring C,
      (zariskiVal R).comp e.toRingHom = D := by
  have hDpos : D.IsPositive := fun r ↦ CoframeSemiring.one_le (D r)
  obtain ⟨φ, hφ, hφ_uniq⟩ := existsUnique_completeHom_zariskiVal D hDpos
  obtain ⟨ψ, hψ, -⟩ := hD (ZariskiClosedSemiring R) (zariskiVal R) (isPositive_zariskiVal R)
  have hψφ : ψ.comp φ = CompleteBakerSemiringHom.id (ZariskiClosedSemiring R) :=
    (existsUnique_completeHom_zariskiVal (zariskiVal R) (isPositive_zariskiVal R)).unique
      (SemiringValuation.ext fun r ↦ by
        have h1 : φ (zariskiVal R r) = D r := DFunLike.congr_fun hφ r
        have h2 : ψ (D r) = zariskiVal R r := DFunLike.congr_fun hψ r
        change ψ (φ (zariskiVal R r)) = zariskiVal R r; rw [h1, h2])
      (SemiringValuation.ext fun _ ↦ rfl)
  have hφψ : φ.comp ψ = CompleteBakerSemiringHom.id (CoframeSemiring C) :=
    (hD (CoframeSemiring C) D hDpos).unique
      (SemiringValuation.ext fun r ↦ by
        have h1 : ψ (D r) = zariskiVal R r := DFunLike.congr_fun hψ r
        have h2 : φ (zariskiVal R r) = D r := DFunLike.congr_fun hφ r
        change φ (ψ (D r)) = D r; rw [h1, h2])
      (SemiringValuation.ext fun _ ↦ rfl)
  refine ⟨RingEquiv.ofRingHom φ.toRingHom ψ.toRingHom
    (RingHom.ext fun x ↦ DFunLike.congr_fun hφψ x) (RingHom.ext fun x ↦ DFunLike.congr_fun hψφ x),
    hφ, fun e' he' ↦ ?_⟩
  have he'_hom := hφ_uniq (completeHomOfRingEquiv e') he'
  ext x; exact DFunLike.congr_fun he'_hom x
private def coframeToOrderIso (α : Type*) [Order.Coframe α] : CoframeSemiring α ≃o α where
  toEquiv := CoframeSemiring.toCoframe; map_rel_iff' := Iff.rfl
/-- **Coframe uniqueness up to unique order isomorphism**: any `D` satisfying
`IsUniversalCoframeValuation D` admits a unique `TopologicalSpace.Closeds (PrimeSpectrum R) ≃o C`
commuting with `zariskiVal R` and `D`. -/
theorem existsUnique_orderIso_of_isUniversalCoframeValuation {R : Type u} [CommRing R]
    {C : Type u} [Order.Coframe C] (D : SemiringValuation R (CoframeSemiring C))
    (hD : IsUniversalCoframeValuation D) :
    ∃! θ : TopologicalSpace.Closeds (PrimeSpectrum R) ≃o C,
      ∀ r : R,
        θ (CoframeSemiring.toCoframe (zariskiVal R r)) = CoframeSemiring.toCoframe (D r) := by
  obtain ⟨e, he, he_uniq⟩ := existsUnique_ringEquiv_of_isUniversalCoframeValuation D hD
  let toO : (ZariskiClosedSemiring R ≃+* CoframeSemiring C) →
      (TopologicalSpace.Closeds (PrimeSpectrum R) ≃o C) := fun f ↦
    ((coframeToOrderIso _).symm.trans (ringEquivOrderIso f)).trans (coframeToOrderIso C)
  let ofO : (TopologicalSpace.Closeds (PrimeSpectrum R) ≃o C) →
      (ZariskiClosedSemiring R ≃+* CoframeSemiring C) := fun θ ↦
    { toEquiv := CoframeSemiring.toCoframe.trans (θ.toEquiv.trans CoframeSemiring.ofCoframe)
      map_mul' := fun _ _ ↦ CoframeSemiring.toCoframe.injective (θ.map_sup _ _)
      map_add' := fun _ _ ↦ CoframeSemiring.toCoframe.injective (θ.map_inf _ _) }
  refine ⟨toO e, fun r ↦ ?_, fun θ hθ ↦ ?_⟩
  · have her : e (zariskiVal R r) = D r := DFunLike.congr_fun he r
    change CoframeSemiring.toCoframe (e (zariskiVal R r)) = CoframeSemiring.toCoframe (D r)
    rw [her]
  · have hof := he_uniq (ofO θ) (SemiringValuation.ext fun r ↦
      CoframeSemiring.toCoframe.injective (hθ r))
    ext X; exact congrArg CoframeSemiring.toCoframe
      (DFunLike.congr_fun hof (CoframeSemiring.ofCoframe X) :
        ofO θ (CoframeSemiring.ofCoframe X) = e (CoframeSemiring.ofCoframe X))
/-- Semiring prime elements of `ZariskiClosedSemiring R` are the irreducible closed subsets of
`PrimeSpectrum R`. -/
theorem isSemiringPrimeElem_zariskiClosedSemiring_iff {R : Type u} [CommRing R]
    (X : ZariskiClosedSemiring R) :
    IsSemiringPrimeElem X ↔ IsIrreducible ((CoframeSemiring.toCoframe X :
      TopologicalSpace.Closeds (PrimeSpectrum R)) : Set (PrimeSpectrum R)) := by
  let S : TopologicalSpace.Closeds (PrimeSpectrum R) := CoframeSemiring.toCoframe X
  rw [isSemiringPrimeElem_coframeSemiring_iff, SupPrime, IsIrreducible]
  refine and_congr (by rw [isMin_iff_eq_bot, TopologicalSpace.Closeds.coe_nonempty]) ?_
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  exact ⟨fun h z₁ z₂ hz₁ hz₂ hsub ↦ @h ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hsub,
    fun h a b hab ↦ h a b a.isClosed b.isClosed hab⟩
/-- **Three-tier complete universal valuation summary** across `(Submodule ℤ R)ᵒᵈ`, `(Ideal R)ᵒᵈ`,
and `ZariskiClosedSemiring R`. -/
theorem universal_valuations_complete_summary (R : Type u) [CommRing R] (Γ : Type v)
    [Semiring Γ] [CompleteLattice Γ] [IsCompleteBakerSemiring Γ] :
    (∀ ν : SemiringValuation R Γ, ∃! φ : CompleteBakerSemiringHom (Submodule ℤ R)ᵒᵈ Γ,
      (zSubmoduleVal R).comp φ.toRingHom = ν) ∧
    (∀ ν : SemiringValuation R Γ, ν.IsPositive → ∃! φ : CompleteBakerSemiringHom (Ideal R)ᵒᵈ Γ,
      (principalIdealVal R).comp φ.toRingHom = ν) ∧
    (∀ [IsMulIdempotentSemiring Γ] (ν : SemiringValuation R Γ), ν.IsPositive →
      ∃! φ : CompleteBakerSemiringHom (ZariskiClosedSemiring R) Γ,
        (zariskiVal R).comp φ.toRingHom = ν) :=
  ⟨fun ν ↦ existsUnique_completeHom_zSubmoduleVal ν,
   fun ν hν ↦ existsUnique_completeHom_principalIdealVal ν hν,
   fun ν hν ↦ existsUnique_completeHom_zariskiVal ν hν⟩
/-- **Three-tier Noetherian universal valuation summary**: `Γ_R ≃+* (FGZSubmodule R)ᵒᵈ`,
`Γ_R^+ ≃+* (Ideal R)ᵒᵈ`, and `Γ_R^{id} ≃+* ZariskiClosedSemiring R`. -/
theorem universal_valuations_noetherian_summary (R : Type u) [CommRing R] [IsNoetherianRing R] :
    Nonempty (UniversalValSemiring R ≃+* (FGZSubmodule R)ᵒᵈ) ∧
    Nonempty (UniversalPosValSemiring R ≃+* (Ideal R)ᵒᵈ) ∧
    Nonempty (UniversalMulIdempPosValSemiring R ≃+* ZariskiClosedSemiring R) :=
  ⟨⟨univValSemiringEquivFGZSubmodule R⟩, ⟨(idealDualEquivUniversalPosVal R).symm⟩,
   ⟨univMulIdempPosValEquivZariski R⟩⟩
private lemma isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime := by
  rw [Ideal.isPrime_iff]; refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _); omega
  · simp only [Ideal.mem_span_singleton, Int.dvd_iff_emod_eq_zero] at hxy ⊢
    rw [Int.mul_emod] at hxy
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
      rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy | hy <;>
      (rw [hx, hy] at hxy ⊢; omega)
private lemma isPrime_span_three_int : (Ideal.span {(3 : ℤ)}).IsPrime := by
  rw [Ideal.isPrime_iff]; refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _); omega
  · simp only [Ideal.mem_span_singleton, Int.dvd_iff_emod_eq_zero] at hxy ⊢
    rw [Int.mul_emod] at hxy
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hx | hx | hx <;>
      rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with hy | hy | hy <;>
      (rw [hx, hy] at hxy ⊢; omega)

/-- Concrete non-degeneracy and radical-collapse checks on `R = ℤ` (`ZariskiClosedSemiring ℤ`):
`zariskiVal ℤ 2 ≠ zariskiVal ℤ 6`, `zariskiVal ℤ 6 = zariskiVal ℤ 12` (`(6)` and `(12)` share
radical `(6)` whereas `principalIdealVal ℤ 6 ≠ principalIdealVal ℤ 12`), and
`zariskiVal ℤ 2 * zariskiVal ℤ 3 = zariskiVal ℤ 6`. -/
theorem zariskiVal_int_benchmarks :
    zariskiVal ℤ 2 ≠ zariskiVal ℤ 6 ∧
    zariskiVal ℤ 6 = zariskiVal ℤ 12 ∧
    (Ideal.span {(12 : ℤ)}).radical = Ideal.span {(6 : ℤ)} ∧
    principalIdealVal ℤ 6 ≠ principalIdealVal ℤ 12 ∧
    zariskiVal ℤ 2 * zariskiVal ℤ 3 = zariskiVal ℤ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h26
    let P3 : PrimeSpectrum ℤ := ⟨Ideal.span {(3 : ℤ)}, isPrime_span_three_int⟩
    have hmem6 : P3 ∈ CoframeSemiring.toCoframe (zariskiVal ℤ 6) := by
      rw [mem_toCoframe_zariskiVal_iff]; exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
    have hmem2 : P3 ∈ CoframeSemiring.toCoframe (zariskiVal ℤ 2) := h26 ▸ hmem6
    rw [mem_toCoframe_zariskiVal_iff, Ideal.mem_span_singleton] at hmem2
    obtain ⟨c, hc⟩ := hmem2; omega
  · refine le_antisymm ?_ ?_
    · rw [show (12 : ℤ) = 2 * 6 by norm_num]; exact (isPositive_zariskiVal ℤ).le_mul_left 2 6
    · calc zariskiVal ℤ 12 ≤ zariskiVal ℤ (3 * 12) := (isPositive_zariskiVal ℤ).le_mul_left 3 12
        _ = zariskiVal ℤ (6 * 6) := by norm_num
        _ = zariskiVal ℤ 6 * zariskiVal ℤ 6 := (zariskiVal ℤ).map_mul 6 6
        _ = zariskiVal ℤ 6 := IsMulIdempotentSemiring.mul_self _
  · have hrad6 : (Ideal.span {(6 : ℤ)}).IsRadical := by
      rintro x ⟨n, hn⟩; obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hn
      have h2n : x ^ n ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton.mpr ⟨3 * k, by omega⟩
      have h3n : x ^ n ∈ Ideal.span {(3 : ℤ)} := Ideal.mem_span_singleton.mpr ⟨2 * k, by omega⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (isPrime_span_two_int.isRadical ⟨n, h2n⟩)
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (isPrime_span_three_int.isRadical ⟨n, h3n⟩)
      exact Ideal.mem_span_singleton.mpr ⟨a - b, by omega⟩
    have h12_le : Ideal.span {(12 : ℤ)} ≤ Ideal.span {(6 : ℤ)} :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩)
    exact le_antisymm (fun x ⟨n, hn⟩ ↦ hrad6 ⟨n, h12_le hn⟩)
      ((Ideal.span_singleton_le_iff_mem _).mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩⟩)
  · intro hp
    have hspan : Ideal.span {(6 : ℤ)} = Ideal.span {(12 : ℤ)} := congrArg OrderDual.ofDual hp
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span rfl); omega
  · rw [← (zariskiVal ℤ).map_mul]; norm_num

end Papers.arxiv_2404_10937
