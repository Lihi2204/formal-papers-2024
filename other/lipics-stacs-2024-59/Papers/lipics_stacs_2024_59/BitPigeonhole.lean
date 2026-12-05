module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.ERNormalization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower Bound for the Bit Pigeonhole Principle (`BPHP_n`)

Formalizes Section 3 of the paper:
* The bit pigeonhole principle `BPHP k` (`n = 2^k` holes, `n + 1` pigeons, variables
  `Fin (n + 1) × Fin k`), for `k ≥ 1`.
* Pigeon-width of literal sets and clauses, `L(x)` restriction to pigeon `x`.
* Lemma 16 ([2, Lemma 5.2]): full self-contained proof that every resolution proof of
  `BPHP_n|_ρ` (for a partial matching `ρ` of `m` pigeons) contains a clause of pigeon-width
  at least `n - m`.
* Lemma 17: every SBC (without new variables) with respect to `BPHP_n` has pigeon-width `n + 1`.
* Theorem 18 / Theorem 1: `BPHP_n` requires `SBC⁻` proofs of size `≥ 2^(n/64)` (proved via a
  deterministic counting argument over sequential partial matchings, matching the paper's
  probabilistic method).

## Main definitions

* `BPHPVar`, `BPHP`, `pigeonLits`, `restrictPigeon`, `pigeonWidth`: variables, clauses, and
  pigeon-width for `BPHP_n`.
* `PartialMatching`: partial matching of pigeons to holes as an injective partial map.

## Main results

* `res_pigeonWidth_ge_of_partialMatching`: Lemma 16.
* `sbc_pigeonWidth_bphp`: Lemma 17.
* `bphp_sbcMinus_lower_bound`: Theorem 18 / Theorem 1 (`size_{SBC⁻}(BPHP_n) ≥ 2^(n/64)`).
-/

public section

namespace Papers.lipics_stacs_2024_59

open Cslib.Logic.PL

/-! ### Bit Pigeonhole Principle (`BPHP k`, `n = 2^k`) -/

/-- Variables `p_ℓ^x` of `BPHP k`: pigeon `x : Fin (2^k + 1)` and bit position `ℓ : Fin k`. -/
abbrev BPHPVar (k : ℕ) : Type := Fin (2 ^ k + 1) × Fin k

/-- The ℓ-th bit of hole `h : Fin (2^k)` (`false` = 0, `true` = 1). -/
@[expose] def holeBit {k : ℕ} (h : Fin (2 ^ k)) (ℓ : Fin k) : Bool :=
  Nat.testBit h.val ℓ.val

/-- The literal `p_ℓ^x ≠ b` (i.e., `p_ℓ^x` if `b = false`, and `¬ p_ℓ^x` if `b = true`). -/
@[expose] def bitNeqLit {k : ℕ} (x : Fin (2 ^ k + 1)) (ℓ : Fin k) (b : Bool) :
    Literal (BPHPVar k) :=
  ((x, ℓ), !b)

/-- The set of literals asserting pigeon `x` does NOT sit in hole `h`: `⋁_ℓ (p_ℓ^x ≠ h_ℓ)`. -/
@[expose] def notInHoleLits (k : ℕ) (x : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) :
    Finset (Literal (BPHPVar k)) :=
  Finset.univ.image fun ℓ => bitNeqLit x ℓ (holeBit h ℓ)

/-- Single BPHP axiom clause asserting distinct pigeons `x ≠ y` are not both in hole `h`. -/
@[expose] def bphpClause (k : ℕ) (x y : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) :
    Finset (Literal (BPHPVar k)) :=
  notInHoleLits k x h ∪ notInHoleLits k y h

/-- The Bit Pigeonhole Principle `BPHP_{2^k}`. -/
@[expose] def BPHP (k : ℕ) : ClauseSet (BPHPVar k) :=
  (Finset.univ.filter fun p : Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k) =>
      p.1 ≠ p.2.1).image fun p => bphpClause k p.1 p.2.1 p.2.2

/-- `P_x`: all positive and negative literals concerning pigeon `x`. -/
@[expose] def pigeonLits (k : ℕ) (x : Fin (2 ^ k + 1)) : Finset (Literal (BPHPVar k)) :=
  (Finset.univ.product Finset.univ).image fun p : Fin k × Bool => ((x, p.1), p.2)

/-- `L(x) = L ∩ P_x`: literals in `L` mentioning pigeon `x`. -/
@[expose] def restrictPigeon (k : ℕ) (L : Finset (Literal (BPHPVar k)))
    (x : Fin (2 ^ k + 1)) : Finset (Literal (BPHPVar k)) :=
  L.filter fun l => l.1.1 = x

/-- Set of distinct pigeons mentioned in literal set `L`. -/
@[expose] def pigeonsOf {k : ℕ} (L : Finset (Literal (BPHPVar k))) :
    Finset (Fin (2 ^ k + 1)) :=
  L.image fun l => l.1.1

/-- Pigeon-width of `L`: number of distinct pigeons mentioned in `L`. -/
@[expose] def pigeonWidth {k : ℕ} (L : Finset (Literal (BPHPVar k))) : ℕ :=
  (pigeonsOf L).card

/-- Maximum pigeon-width of any clause in a proof list `added` over base formula `Γ`. -/
@[expose] def maxPigeonWidth {k : ℕ} (Γ : ClauseSet (BPHPVar k))
    (added : List (Finset (Literal (BPHPVar k)))) : ℕ :=
  max (Γ.sup pigeonWidth) (added.foldr (fun C m => max (pigeonWidth C) m) 0)

@[simp] theorem mem_pigeonLits {k : ℕ} {x : Fin (2 ^ k + 1)} {l : Literal (BPHPVar k)} :
    l ∈ pigeonLits k x ↔ l.1.1 = x := by
  simp only [pigeonLits, Finset.mem_image]
  constructor
  · rintro ⟨⟨ℓ, b⟩, _, rfl⟩; rfl
  · intro hx
    rcases l with ⟨⟨y, ℓ⟩, b⟩
    simp only at hx
    subst hx
    exact ⟨(ℓ, b), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩

theorem restrictPigeon_eq_inter {k : ℕ} (L : Finset (Literal (BPHPVar k)))
    (x : Fin (2 ^ k + 1)) : restrictPigeon k L x = L ∩ pigeonLits k x := by
  ext l; simp [restrictPigeon]

@[simp] theorem mem_restrictPigeon {k : ℕ} {L : Finset (Literal (BPHPVar k))}
    {x : Fin (2 ^ k + 1)} {l : Literal (BPHPVar k)} :
    l ∈ restrictPigeon k L x ↔ l ∈ L ∧ l.1.1 = x :=
  Finset.mem_filter

@[simp] theorem mem_pigeonsOf {k : ℕ} {L : Finset (Literal (BPHPVar k))}
    {x : Fin (2 ^ k + 1)} : x ∈ pigeonsOf L ↔ ∃ l ∈ L, l.1.1 = x :=
  Finset.mem_image

theorem restrictPigeon_nonempty_iff {k : ℕ} {L : Finset (Literal (BPHPVar k))}
    {x : Fin (2 ^ k + 1)} : (restrictPigeon k L x).Nonempty ↔ x ∈ pigeonsOf L := by
  simp [Finset.Nonempty, mem_restrictPigeon, mem_pigeonsOf]

theorem pigeonWidth_mono {k : ℕ} {L₁ L₂ : Finset (Literal (BPHPVar k))} (h : L₁ ⊆ L₂) :
    pigeonWidth L₁ ≤ pigeonWidth L₂ :=
  Finset.card_le_card (Finset.image_subset_image h)

theorem pigeonWidth_le_card {k : ℕ} (L : Finset (Literal (BPHPVar k))) :
    pigeonWidth L ≤ 2 ^ k + 1 :=
  (Finset.card_le_univ _).trans (by simp)

theorem le_maxPigeonWidth_base {k : ℕ} {Γ : ClauseSet (BPHPVar k)}
    {added : List (Finset (Literal (BPHPVar k)))} {C : Finset (Literal (BPHPVar k))}
    (hC : C ∈ Γ) : pigeonWidth C ≤ maxPigeonWidth Γ added :=
  (Finset.le_sup (f := pigeonWidth) hC).trans (le_max_left _ _)

theorem le_maxPigeonWidth_added {k : ℕ} {Γ : ClauseSet (BPHPVar k)}
    {added : List (Finset (Literal (BPHPVar k)))} {C : Finset (Literal (BPHPVar k))}
    (hC : C ∈ added) : pigeonWidth C ≤ maxPigeonWidth Γ added := by
  refine le_trans ?_ (le_max_right _ _)
  induction added with
  | nil => simp at hC
  | cons D rest ih =>
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_max_left _ _
    · exact (ih hC).trans (le_max_right _ _)

theorem mem_notInHoleLits {k : ℕ} {x : Fin (2 ^ k + 1)} {h : Fin (2 ^ k)}
    {l : Literal (BPHPVar k)} :
    l ∈ notInHoleLits k x h ↔ ∃ ℓ : Fin k, l = ((x, ℓ), !(holeBit h ℓ)) := by
  simp [notInHoleLits, bitNeqLit, eq_comm]

theorem isClause_notInHoleLits (k : ℕ) (x : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) :
    IsClause (notInHoleLits k x h) := by
  rintro ⟨l, hl, hnl⟩
  rcases mem_notInHoleLits.1 hl with ⟨ℓ₁, rfl⟩
  rcases mem_notInHoleLits.1 hnl with ⟨ℓ₂, heq⟩
  simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at heq
  rcases heq with ⟨⟨_, hℓ⟩, hb⟩
  subst hℓ
  cases holeBit h ℓ₁ <;> simp at hb

theorem isClause_bphpClause {k : ℕ} {x y : Fin (2 ^ k + 1)} (hxy : x ≠ y) (h : Fin (2 ^ k)) :
    IsClause (bphpClause k x y h) := by
  rintro ⟨l, hl, hnl⟩
  rcases Finset.mem_union.1 hl with h1 | h1 <;>
  rcases Finset.mem_union.1 hnl with h2 | h2
  · exact isClause_notInHoleLits k x h ⟨l, h1, h2⟩
  · rcases mem_notInHoleLits.1 h1 with ⟨_, rfl⟩
    rcases mem_notInHoleLits.1 h2 with ⟨_, heq⟩
    simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at heq
    exact hxy heq.1.1
  · rcases mem_notInHoleLits.1 h1 with ⟨_, rfl⟩
    rcases mem_notInHoleLits.1 h2 with ⟨_, heq⟩
    simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at heq
    exact hxy heq.1.1.symm
  · exact isClause_notInHoleLits k y h ⟨l, h1, h2⟩

theorem isFormula_BPHP (k : ℕ) : IsFormula (BPHP k) := by
  intro C hC
  simp only [BPHP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hC
  rcases hC with ⟨⟨x, y, h⟩, hxy, rfl⟩
  exact isClause_bphpClause hxy h

theorem holeBit_eq {k : ℕ} (h : Fin (2 ^ k)) (ℓ : Fin k) :
    holeBit h ℓ = Nat.testBit h.val ℓ.val := rfl

theorem bitNeqLit_eq {k : ℕ} (x : Fin (2 ^ k + 1)) (ℓ : Fin k) (b : Bool) :
    bitNeqLit x ℓ b = ((x, ℓ), !b) := rfl

theorem bphpClause_eq {k : ℕ} (x y : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) :
    bphpClause k x y h = notInHoleLits k x h ∪ notInHoleLits k y h := rfl

theorem mem_BPHP_iff {k : ℕ} {C : Finset (Literal (BPHPVar k))} :
    C ∈ BPHP k ↔ ∃ x y : Fin (2 ^ k + 1), x ≠ y ∧ ∃ h : Fin (2 ^ k),
      C = bphpClause k x y h := by
  simp only [BPHP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, y, h⟩, hxy, rfl⟩; exact ⟨x, y, hxy, h, rfl⟩
  · rintro ⟨x, y, hxy, h, rfl⟩; exact ⟨(x, y, h), hxy, rfl⟩

/-! ### Binary encoding and decoding of holes -/

/-- Decode a Boolean vector `f : Fin k → Bool` into a natural number `< 2 ^ k`. -/
@[expose] def bitsToNat : ∀ k : ℕ, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat k (fun i => f i.succ)

theorem bitsToNat_lt (k : ℕ) (f : Fin k → Bool) : bitsToNat k f < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    simp only [bitsToNat, pow_succ']
    have := ih (fun i => f i.succ)
    cases f 0 <;> simp <;> omega

theorem testBit_bitsToNat (k : ℕ) (f : Fin k → Bool) (ℓ : Fin k) :
    Nat.testBit (bitsToNat k f) ℓ.val = f ℓ := by
  induction k with
  | zero => exact Fin.elim0 ℓ
  | succ k ih =>
    refine Fin.cases ?_ ?_ ℓ
    · simp only [bitsToNat, Fin.val_zero]
      cases f 0 <;> simp [Nat.testBit_zero]
    · intro j
      simp only [bitsToNat, Fin.val_succ]
      rw [Nat.testBit_succ]
      cases h0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.mul_div_cancel_left _ (by omega)]
        exact ih (fun i => f i.succ) j
      · simp only [↓reduceIte]
        have hdiv :
            (1 + 2 * bitsToNat k fun i => f i.succ) / 2 = bitsToNat k fun i => f i.succ := by
          omega
        rw [hdiv]
        exact ih (fun i => f i.succ) j

/-- Decode a Boolean vector `f : Fin k → Bool` into a hole index `h : Fin (2 ^ k)`. -/
@[expose] def holeOfBits {k : ℕ} (f : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨bitsToNat k f, bitsToNat_lt k f⟩

@[simp] theorem holeBit_holeOfBits {k : ℕ} (f : Fin k → Bool) (ℓ : Fin k) :
    holeBit (holeOfBits f) ℓ = f ℓ := by
  simp only [holeBit, holeOfBits]
  exact testBit_bitsToNat k f ℓ

theorem holeBit_injective {k : ℕ} {h₁ h₂ : Fin (2 ^ k)}
    (hb : ∀ ℓ : Fin k, holeBit h₁ ℓ = holeBit h₂ ℓ) : h₁ = h₂ := by
  ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact hb ⟨i, hi⟩
  · have hk : k ≤ i := Nat.le_of_not_lt hi
    have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.testBit_lt_two_pow (h₁.isLt.trans_le hp), Nat.testBit_lt_two_pow (h₂.isLt.trans_le hp)]

theorem holeOfBits_holeBit {k : ℕ} (h : Fin (2 ^ k)) :
    holeOfBits (holeBit h) = h :=
  holeBit_injective fun ℓ => holeBit_holeOfBits (holeBit h) ℓ

theorem exists_hole_avoiding_clause {k : ℕ} {x : Fin (2 ^ k + 1)}
    {L : Finset (Literal (BPHPVar k))} (hL : IsClause L) (hx : L ⊆ pigeonLits k x) :
    ∃ h : Fin (2 ^ k), L ⊆ notInHoleLits k x h := by
  let f : Fin k → Bool := fun ℓ => ! decide (((x, ℓ), true) ∈ L)
  refine ⟨holeOfBits f, fun l hl => ?_⟩
  have hlx : l.1.1 = x := mem_pigeonLits.1 (hx hl)
  rcases l with ⟨⟨y, ℓ⟩, b⟩
  simp only at hlx
  subst hlx
  rw [mem_notInHoleLits]
  refine ⟨ℓ, ?_⟩
  simp only [holeBit_holeOfBits, f]
  cases b
  · have hnt : ((y, ℓ), true) ∉ L := fun ht =>
      hL ⟨((y, ℓ), false), hl, by simpa [Std.Sat.Literal.negate] using ht⟩
    simp [hnt]
  · simp [hl]

theorem exists_bphp_clause_containing {k : ℕ} (hk : 1 ≤ k) {x y : Fin (2 ^ k + 1)} (hxy : x ≠ y)
    {L : Finset (Literal (BPHPVar k))} (hL : IsClause L) (hx : L ⊆ pigeonLits k x) :
    ∃ D ∈ BPHP k, L ⊆ D ∧ pigeonsOf D = {x, y} := by
  obtain ⟨h, hsub⟩ := exists_hole_avoiding_clause hL hx
  refine ⟨bphpClause k x y h, mem_BPHP_iff.2 ⟨x, y, hxy, h, rfl⟩,
    hsub.trans Finset.subset_union_left, ?_⟩
  ext z
  simp only [pigeonsOf, bphpClause, Finset.mem_image, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨l, hl | hl, rfl⟩ <;> rcases mem_notInHoleLits.1 hl with ⟨_, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · let ℓ0 : Fin k := ⟨0, hk⟩
      exact ⟨((z, ℓ0), !(holeBit h ℓ0)), Or.inl (mem_notInHoleLits.2 ⟨ℓ0, rfl⟩), rfl⟩
    · let ℓ0 : Fin k := ⟨0, hk⟩
      exact ⟨((z, ℓ0), !(holeBit h ℓ0)), Or.inr (mem_notInHoleLits.2 ⟨ℓ0, rfl⟩), rfl⟩

/-! ### Unsatisfiability of `BPHP k` -/

/-- Total hole assigned to pigeon `x` by total Boolean assignment `σ`. -/
@[expose] def pigeonHoleOfTotal {k : ℕ} (σ : BPHPVar k → Bool) (x : Fin (2 ^ k + 1)) :
    Fin (2 ^ k) :=
  holeOfBits fun ℓ => σ (x, ℓ)

theorem not_satisfiable_BPHP (k : ℕ) : ¬ Satisfiable (BPHP k) := by
  intro ⟨σ, hσ⟩
  let g : Fin (2 ^ k + 1) → Fin (2 ^ k) := pigeonHoleOfTotal σ
  have hcard : Fintype.card (Fin (2 ^ k)) < Fintype.card (Fin (2 ^ k + 1)) := by simp
  obtain ⟨x, y, hxy, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt (α := Fin (2 ^ k + 1))
    (β := Fin (2 ^ k)) g hcard
  let h := g x
  have hc := hσ (bphpClause k x y h) (mem_BPHP_iff.2 ⟨x, y, hxy, h, rfl⟩)
  rcases hc with ⟨l, hl, hsat⟩
  rcases Finset.mem_union.1 hl with h1 | h2
  · rcases mem_notInHoleLits.1 h1 with ⟨ℓ, rfl⟩
    have hb : σ (x, ℓ) = holeBit h ℓ := by
      simp only [h, g, pigeonHoleOfTotal, holeBit_holeOfBits]
    simp only [hb] at hsat
    cases holeBit h ℓ <;> simp at hsat
  · rcases mem_notInHoleLits.1 h2 with ⟨ℓ, rfl⟩
    have hb : σ (y, ℓ) = holeBit h ℓ := by
      have : h = g y := hge
      simp only [this, g, pigeonHoleOfTotal, holeBit_holeOfBits]
    simp only [hb] at hsat
    cases holeBit h ℓ <;> simp at hsat

/-! ### Partial matchings of pigeons to holes -/

/-- Partial matching of pigeons to holes: a partial function
`map : Fin (2^k + 1) → Option (Fin (2^k))` injective on its defined domain. -/
structure PartialMatching (k : ℕ) where
  /-- Partial map assigning matched pigeons to holes. -/
  map : Fin (2 ^ k + 1) → Option (Fin (2 ^ k))
  inj : ∀ x y h, map x = some h → map y = some h → x = y

namespace PartialMatching

/-- Empty partial matching. -/
@[expose] def empty (k : ℕ) : PartialMatching k where
  map _ := none
  inj _ _ _ h := by simp at h

/-- Domain of matched pigeons in `ρ`. -/
@[expose] def dom {k : ℕ} (ρ : PartialMatching k) : Finset (Fin (2 ^ k + 1)) :=
  Finset.univ.filter fun x => (ρ.map x).isSome

/-- Number of matched pigeons in `ρ`. -/
@[expose] def size {k : ℕ} (ρ : PartialMatching k) : ℕ :=
  ρ.dom.card

/-- Holes used by `ρ`. -/
@[expose] def holes {k : ℕ} (ρ : PartialMatching k) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun h => ∃ x, ρ.map x = some h

/-- Corresponding `PartialAssign (BPHPVar k)`: sets `p_ℓ^x = holeBit h ℓ` for every `x`
with `ρ.map x = some h`. -/
@[expose] def toAssign {k : ℕ} (ρ : PartialMatching k) : PartialAssign (BPHPVar k) :=
  fun v => (ρ.map v.1).map fun h => holeBit h v.2

@[simp] theorem mem_dom {k : ℕ} {ρ : PartialMatching k} {x : Fin (2 ^ k + 1)} :
    x ∈ ρ.dom ↔ (ρ.map x).isSome := Finset.mem_filter.trans (by simp)

@[simp] theorem mem_holes {k : ℕ} {ρ : PartialMatching k} {h : Fin (2 ^ k)} :
    h ∈ ρ.holes ↔ ∃ x, ρ.map x = some h := Finset.mem_filter.trans (by simp)

theorem card_holes_eq_size {k : ℕ} (ρ : PartialMatching k) : ρ.holes.card = ρ.size := by
  symm
  refine Finset.card_bij (fun x hx => (ρ.map x).get (mem_dom.1 hx))
    (fun x hx => mem_holes.2 ⟨x, (Option.some_get (mem_dom.1 hx)).symm⟩)
    (fun x hx y hy heq => ?_) (fun h hh => ?_)
  · have h1 : ρ.map x = some ((ρ.map x).get (mem_dom.1 hx)) :=
      (Option.some_get (mem_dom.1 hx)).symm
    have h2 : ρ.map y = some ((ρ.map x).get (mem_dom.1 hx)) := by
      rw [heq]; exact (Option.some_get (mem_dom.1 hy)).symm
    exact ρ.inj x y _ h1 h2
  · rcases mem_holes.1 hh with ⟨x, hx⟩
    exact ⟨x, mem_dom.2 (by simp [hx]), by simp [hx]⟩

theorem size_le_holes {k : ℕ} (ρ : PartialMatching k) : ρ.size ≤ 2 ^ k := by
  rw [← card_holes_eq_size]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Extend partial matching `ρ` by matching an unmatched pigeon `x` to an unused hole `h`. -/
@[expose] def extend {k : ℕ} (ρ : PartialMatching k) (x : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (_ : ρ.map x = none) (hh : ∀ y, ρ.map y ≠ some h) : PartialMatching k where
  map y := if y = x then some h else ρ.map y
  inj a b c ha hb := by
    by_cases hax : a = x <;> by_cases hbx : b = x
    · exact hax.trans hbx.symm
    · simp only [hax, ↓reduceIte, Option.some.injEq] at ha
      simp only [hbx, ↓reduceIte] at hb
      subst ha
      exact absurd hb (hh b)
    · simp only [hax, ↓reduceIte] at ha
      simp only [hbx, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      exact absurd ha (hh a)
    · simp only [hax, hbx, ↓reduceIte] at ha hb
      exact ρ.inj a b c ha hb

@[simp] theorem extend_self {k : ℕ} (ρ : PartialMatching k) (x : Fin (2 ^ k + 1))
    (h : Fin (2 ^ k)) (hx : ρ.map x = none) (hh : ∀ y, ρ.map y ≠ some h) :
    (ρ.extend x h hx hh).map x = some h := by
  simp [PartialMatching.extend]

theorem extend_ne {k : ℕ} (ρ : PartialMatching k) {x y : Fin (2 ^ k + 1)} (hyx : y ≠ x)
    (h : Fin (2 ^ k)) (hx : ρ.map x = none) (hh : ∀ z, ρ.map z ≠ some h) :
    (ρ.extend x h hx hh).map y = ρ.map y := by
  simp [PartialMatching.extend, hyx]

theorem dom_extend {k : ℕ} (ρ : PartialMatching k) (x : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (hx : ρ.map x = none) (hh : ∀ z, ρ.map z ≠ some h) :
    (ρ.extend x h hx hh).dom = insert x ρ.dom := by
  ext y
  simp only [mem_dom, Finset.mem_insert, PartialMatching.extend]
  split_ifs with hyx
  · subst hyx; simp
  · simp [hyx]

theorem size_extend {k : ℕ} (ρ : PartialMatching k) (x : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (hx : ρ.map x = none) (hh : ∀ z, ρ.map z ≠ some h) :
    (ρ.extend x h hx hh).size = ρ.size + 1 := by
  have hxdom : x ∉ ρ.dom := by simp [mem_dom, hx]
  unfold PartialMatching.size
  rw [dom_extend, Finset.card_insert_of_notMem hxdom]

theorem toAssign_sat_notInHoleLits_iff {k : ℕ} (ρ : PartialMatching k)
    {x : Fin (2 ^ k + 1)} {hx h : Fin (2 ^ k)} (hmap : ρ.map x = some hx) :
    ρ.toAssign.satClause (notInHoleLits k x h) ↔ hx ≠ h := by
  constructor
  · rintro ⟨l, hl, hsat⟩ heq
    subst heq
    rcases mem_notInHoleLits.1 hl with ⟨ℓ, rfl⟩
    simp only [PartialAssign.satLit_iff, toAssign, hmap, Option.map_some, Option.some.injEq] at hsat
    cases holeBit hx ℓ <;> simp at hsat
  · intro hne
    have hex : ∃ ℓ : Fin k, holeBit hx ℓ ≠ holeBit h ℓ := by
      by_contra hall
      push Not at hall
      exact hne (holeBit_injective hall)
    rcases hex with ⟨ℓ, hℓ⟩
    refine ⟨bitNeqLit x ℓ (holeBit h ℓ), mem_notInHoleLits.2 ⟨ℓ, rfl⟩, ?_⟩
    simp only [PartialAssign.satLit_iff, toAssign, hmap, Option.map_some, bitNeqLit,
      Option.some.injEq]
    cases h1 : holeBit hx ℓ <;> cases h2 : holeBit h ℓ <;> simp_all

theorem toAssign_sat_bphpClause_of_both_matched {k : ℕ} (ρ : PartialMatching k)
    {x y : Fin (2 ^ k + 1)} (hxy : x ≠ y) {hx hy : Fin (2 ^ k)}
    (h1 : ρ.map x = some hx) (h2 : ρ.map y = some hy) (h : Fin (2 ^ k)) :
    ρ.toAssign.satClause (bphpClause k x y h) := by
  have hne : hx ≠ hy := fun heq => hxy (ρ.inj x y hx h1 (heq ▸ h2))
  by_cases hxh : hx ≠ h
  · rcases (ρ.toAssign_sat_notInHoleLits_iff h1).2 hxh with ⟨l, hl, hsat⟩
    exact ⟨l, Finset.mem_union_left _ hl, hsat⟩
  · have hyh : hy ≠ h := fun heq => hne (by simp_all)
    rcases (ρ.toAssign_sat_notInHoleLits_iff h2).2 hyh with ⟨l, hl, hsat⟩
    exact ⟨l, Finset.mem_union_right _ hl, hsat⟩

theorem exists_unused_hole {k : ℕ} {ρ : PartialMatching k} (hsize : ρ.size < 2 ^ k) :
    ∃ h : Fin (2 ^ k), ∀ y, ρ.map y ≠ some h := by
  have hcard : ρ.holes.card < (Finset.univ : Finset (Fin (2 ^ k))).card := by
    rw [card_holes_eq_size]
    simpa using hsize
  obtain ⟨h, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨h, fun y hy => hh (mem_holes.2 ⟨y, hy⟩)⟩

theorem exists_free_pigeon {k : ℕ} {ρ : PartialMatching k} (hsize : ρ.size ≤ 2 ^ k) :
    ∃ x : Fin (2 ^ k + 1), ρ.map x = none := by
  have hcard : ρ.dom.card < (Finset.univ : Finset (Fin (2 ^ k + 1))).card := by
    have hs : ρ.dom.card = ρ.size := rfl
    rw [Finset.card_univ, Fintype.card_fin, hs]
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨x, Option.not_isSome_iff_eq_none.1 (by simpa [mem_dom] using hx)⟩

theorem toAssign_sat_restrict_bphp {k : ℕ} (hk : 1 ≤ k)
    {ρ τ : PartialMatching k} (hext : ∀ x h, ρ.map x = some h → τ.map x = some h)
    {C : Finset (Literal (BPHPVar k))} (hC : C ∈ ρ.toAssign.restrictFormula (BPHP k))
    (hsub : pigeonsOf C ⊆ τ.dom) :
    τ.toAssign.satClause C := by
  rcases PartialAssign.mem_restrictFormula.1 hC with ⟨B, hB, hns, rfl⟩
  rcases mem_BPHP_iff.1 hB with ⟨x, y, hxy, h, rfl⟩
  have hneL : ∀ z, (notInHoleLits k z h).Nonempty := fun z =>
    ⟨((z, ⟨0, hk⟩), !(holeBit h ⟨0, hk⟩)), mem_notInHoleLits.2 ⟨⟨0, hk⟩, rfl⟩⟩
  have hsub_of_none : ∀ z, ρ.map z = none → (z = x ∨ z = y) → z ∈ τ.dom := by
    intro z hnone hxy'
    rcases hneL z with ⟨l, hl⟩
    have hlz : l.1.1 = z := by rcases mem_notInHoleLits.1 hl with ⟨_, rfl⟩; rfl
    have hlB : l ∈ bphpClause k x y h := by
      rcases hxy' with rfl | rfl
      · exact Finset.mem_union_left _ hl
      · exact Finset.mem_union_right _ hl
    have hlR : l ∈ ρ.toAssign.restrictClause (bphpClause k x y h) := by
      rw [PartialAssign.mem_restrictClause]
      refine ⟨hlB, ?_⟩
      rcases mem_notInHoleLits.1 hl with ⟨ℓ, rfl⟩
      simp [PartialAssign.falsifiesLit_iff, toAssign, hnone]
    exact hsub (mem_pigeonsOf.2 ⟨l, hlR, hlz⟩)
  have hxdom : x ∈ τ.dom := by
    cases hx : ρ.map x with
    | none => exact hsub_of_none x hx (Or.inl rfl)
    | some hx' => exact mem_dom.2 (by simp [hext x hx' hx])
  have hydom : y ∈ τ.dom := by
    cases hy : ρ.map y with
    | none => exact hsub_of_none y hy (Or.inr rfl)
    | some hy' => exact mem_dom.2 (by simp [hext y hy' hy])
  rcases Option.isSome_iff_exists.1 (mem_dom.1 hxdom) with ⟨hx', htx⟩
  rcases Option.isSome_iff_exists.1 (mem_dom.1 hydom) with ⟨hy', hty⟩
  rcases τ.toAssign_sat_bphpClause_of_both_matched hxy htx hty h with ⟨l, hlB, hsatl⟩
  refine ⟨l, PartialAssign.mem_restrictClause.2 ⟨hlB, fun hfals => absurd ?_ hns⟩, hsatl⟩
  have hρsat : ρ.toAssign.satLit l := by
    have hρl : ∃ b, ρ.toAssign l.1 = some b ∧ b = !l.2 := by
      simpa [PartialAssign.falsifiesLit_iff] using hfals
    rcases hρl with ⟨b, hρl, hb⟩
    have hsome : ∃ h', ρ.map l.1.1 = some h' := by
      simp only [toAssign, Option.map_eq_some_iff] at hρl
      rcases hρl with ⟨h', hh', _⟩
      exact ⟨h', hh'⟩
    rcases hsome with ⟨h', hh'⟩
    have hτmap := hext l.1.1 h' hh'
    simp only [toAssign, hh', Option.map_some, Option.some.injEq] at hρl
    have hτl : τ.toAssign l.1 = some b := by simp [toAssign, hτmap, hρl]
    have hτsat : τ.toAssign l.1 = some l.2 := hsatl
    rw [hτl, Option.some.injEq] at hτsat
    cases l.2 <;> simp_all
  exact ⟨l, hlB, hρsat⟩

end PartialMatching

/-! ### Lemma 16: Resolution pigeon-width lower bound for `BPHP_n|_ρ` (`k ≥ 1`) -/

/-- Restrict a partial matching `τ` to a subset of pigeons `D`. -/
@[expose] def PartialMatching.restrictDom {k : ℕ} (τ : PartialMatching k)
    (D : Finset (Fin (2 ^ k + 1))) : PartialMatching k where
  map x := if x ∈ D then τ.map x else none
  inj a b h ha hb := by
    by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D
    · simp only [haD, ↓reduceIte] at ha
      simp only [hbD, ↓reduceIte] at hb
      exact τ.inj a b h ha hb
    · simp [hbD] at hb
    · simp [haD] at ha
    · simp [haD] at ha

@[simp] theorem PartialMatching.dom_restrictDom {k : ℕ} (τ : PartialMatching k)
    (D : Finset (Fin (2 ^ k + 1))) :
    (τ.restrictDom D).dom = τ.dom ∩ D := by
  ext x
  simp only [PartialMatching.mem_dom, PartialMatching.restrictDom, Finset.mem_inter]
  split_ifs with hx <;> simp [hx]

theorem PartialMatching.restrictDom_extends {k : ℕ} {ρ τ : PartialMatching k}
    (hext : ∀ x h, ρ.map x = some h → τ.map x = some h)
    {D : Finset (Fin (2 ^ k + 1))} (hρ : ρ.dom ⊆ D) :
    ∀ x h, ρ.map x = some h → (τ.restrictDom D).map x = some h := by
  intro x h hx
  have hxD : x ∈ D := hρ (PartialMatching.mem_dom.2 (by simp [hx]))
  simp [PartialMatching.restrictDom, hxD, hext x h hx]

theorem PartialMatching.restrictDom_map_le {k : ℕ} (τ : PartialMatching k)
    (D : Finset (Fin (2 ^ k + 1))) :
    ∀ x h, (τ.restrictDom D).map x = some h → τ.map x = some h := by
  intro x h hx
  dsimp only [PartialMatching.restrictDom] at hx
  split_ifs at hx with hxD
  exact hx

theorem PartialMatching.toAssign_satClause_mono {k : ℕ} {τ₁ τ₂ : PartialMatching k}
    (hext : ∀ x h, τ₁.map x = some h → τ₂.map x = some h)
    {C : Finset (Literal (BPHPVar k))} (hs : τ₁.toAssign.satClause C) :
    τ₂.toAssign.satClause C := by
  rcases hs with ⟨l, hl, hsat⟩
  have h1 : τ₁.toAssign l.1 = some l.2 := hsat
  simp only [PartialMatching.toAssign, Option.map_eq_some_iff] at h1
  rcases h1 with ⟨h, hh, hbit⟩
  refine ⟨l, hl, ?_⟩
  change τ₂.toAssign l.1 = some l.2
  simp [PartialMatching.toAssign, hext l.1.1 h hh, hbit]

theorem PartialMatching.restrictDom_satClause_iff {k : ℕ} {τ : PartialMatching k}
    {D : Finset (Fin (2 ^ k + 1))} {C : Finset (Literal (BPHPVar k))} (hsub : pigeonsOf C ⊆ D) :
    (τ.restrictDom D).toAssign.satClause C ↔ τ.toAssign.satClause C := by
  constructor
  · exact PartialMatching.toAssign_satClause_mono (τ.restrictDom_map_le D)
  · rintro ⟨l, hl, h1⟩
    have hlD : l.1.1 ∈ D := hsub (mem_pigeonsOf.2 ⟨l, hl, rfl⟩)
    have h1' : τ.toAssign l.1 = some l.2 := h1
    refine ⟨l, hl, ?_⟩
    change (τ.restrictDom D).toAssign l.1 = some l.2
    simpa [PartialMatching.toAssign, PartialMatching.restrictDom, hlD] using h1'

/-- Invariant property for Lemma 16: `C` is satisfied by every partial matching `τ ⊇ ρ`
whose domain is `ρ.dom ∪ pigeonsOf C`. -/
private def CoversSat {k : ℕ} (ρ : PartialMatching k) (C : Finset (Literal (BPHPVar k))) : Prop :=
  ∀ τ : PartialMatching k, (∀ x h, ρ.map x = some h → τ.map x = some h) →
    τ.dom = ρ.dom ∪ pigeonsOf C → τ.toAssign.satClause C

private theorem res_narrow_invariant {k : ℕ} (hk : 1 ≤ k) (ρ : PartialMatching k) :
    ∀ (Φ : ClauseSet (BPHPVar k)) (added : List (Finset (Literal (BPHPVar k)))),
      (∀ C ∈ Φ, CoversSat ρ C) →
      IsResProof Φ added →
      (∀ C ∈ added, pigeonWidth C < 2 ^ k - ρ.size) →
      False := by
  have _ := hk
  intro Φ added
  induction added generalizing Φ with
  | nil =>
    intro hinv hbot _
    have hρself := hinv ∅ hbot ρ (fun _ _ h => h) (by simp [pigeonsOf])
    exact PartialAssign.not_satClause_empty _ hρself
  | cons C rest ih =>
    intro hinv hp hnarrow
    have hCwidth : pigeonWidth C < 2 ^ k - ρ.size := hnarrow C List.mem_cons_self
    have hCinv : CoversSat ρ C := by
      intro τ hext hdom
      rcases hp.1 with ⟨_, C₁, h₁, C₂, h₂, ⟨x, ℓ⟩, hv₁, hv₂, hCeq⟩ | ⟨_, C₀, h₀, hC₀sub⟩
      · have hC1_sub : C₁.erase ((x, ℓ), true) ⊆ C := by
          rw [hCeq]; exact Finset.subset_union_left
        have hC2_sub : C₂.erase ((x, ℓ), false) ⊆ C := by
          rw [hCeq]; exact Finset.subset_union_right
        have hpig1 : pigeonsOf C₁ ⊆ insert x (pigeonsOf C) := by
          intro z hz
          rcases mem_pigeonsOf.1 hz with ⟨l, hl, rfl⟩
          by_cases hl' : l = ((x, ℓ), true)
          · subst hl'; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (mem_pigeonsOf.2 ⟨l, hC1_sub (Finset.mem_erase.2 ⟨hl', hl⟩), rfl⟩)
        have hpig2 : pigeonsOf C₂ ⊆ insert x (pigeonsOf C) := by
          intro z hz
          rcases mem_pigeonsOf.1 hz with ⟨l, hl, rfl⟩
          by_cases hl' : l = ((x, ℓ), false)
          · subst hl'; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (mem_pigeonsOf.2 ⟨l, hC2_sub (Finset.mem_erase.2 ⟨hl', hl⟩), rfl⟩)
        have hτsize : τ.size < 2 ^ k := by
          unfold PartialMatching.size at hCwidth ⊢
          unfold pigeonWidth at hCwidth
          have hcard : τ.dom.card ≤ ρ.dom.card + (pigeonsOf C).card := by
            rw [hdom]; exact Finset.card_union_le _ _
          omega
        have hexτ' : ∃ τ' : PartialMatching k,
            (∀ z h, τ.map z = some h → τ'.map z = some h) ∧
            x ∈ τ'.dom ∧
            ∀ l ∈ C, τ'.toAssign.satLit l → τ.toAssign.satLit l := by
          by_cases hxτ : x ∈ τ.dom
          · exact ⟨τ, fun _ _ h => h, hxτ, fun _ _ h => h⟩
          · have hxnone : τ.map x = none :=
              Option.not_isSome_iff_eq_none.1 (by simpa [PartialMatching.mem_dom] using hxτ)
            obtain ⟨h, hh⟩ := PartialMatching.exists_unused_hole hτsize
            refine ⟨τ.extend x h hxnone hh, fun z hz hzm => ?_, ?_, fun l hl hsat => ?_⟩
            · have hzx : z ≠ x := fun heq => by subst heq; simp [hxnone] at hzm
              rw [τ.extend_ne hzx h hxnone hh]; exact hzm
            · simp [PartialMatching.mem_dom]
            · have hlx : l.1.1 ≠ x := fun heq =>
                hxτ (hdom ▸ Finset.mem_union_right _ (mem_pigeonsOf.2 ⟨l, hl, heq⟩))
              have hsat' : (τ.extend x h hxnone hh).toAssign l.1 = some l.2 := hsat
              change τ.toAssign l.1 = some l.2
              simpa [PartialMatching.toAssign, τ.extend_ne hlx h hxnone hh] using hsat'
        rcases hexτ' with ⟨τ', hτ'ext, hxτ', hback⟩
        have hρext' : ∀ z h, ρ.map z = some h → τ'.map z = some h := fun z h hz =>
          hτ'ext z h (hext z h hz)
        have hdom_sub : ∀ {D : Finset (Literal (BPHPVar k))},
            pigeonsOf D ⊆ insert x (pigeonsOf C) → ρ.dom ∪ pigeonsOf D ⊆ τ'.dom := by
          intro D hDp z hz
          rcases Finset.mem_union.1 hz with hzρ | hzD
          · exact PartialMatching.mem_dom.2 (by
              rcases Option.isSome_iff_exists.1 (PartialMatching.mem_dom.1 hzρ) with ⟨h, hh⟩
              simp [hρext' z h hh])
          · rcases Finset.mem_insert.1 (hDp hzD) with rfl | hzC
            · exact hxτ'
            · have hzτ : z ∈ τ.dom := hdom ▸ Finset.mem_union_right _ hzC
              rcases Option.isSome_iff_exists.1 (PartialMatching.mem_dom.1 hzτ) with ⟨h, hh⟩
              exact PartialMatching.mem_dom.2 (by simp [hτ'ext z h hh])
        let τ₁ := τ'.restrictDom (ρ.dom ∪ pigeonsOf C₁)
        let τ₂ := τ'.restrictDom (ρ.dom ∪ pigeonsOf C₂)
        have hsat1 : τ'.toAssign.satClause C₁ := by
          refine PartialMatching.toAssign_satClause_mono
            (τ'.restrictDom_map_le (ρ.dom ∪ pigeonsOf C₁)) (hinv C₁ h₁ τ₁
            (PartialMatching.restrictDom_extends hρext' Finset.subset_union_left) ?_)
          rw [τ'.dom_restrictDom, Finset.inter_eq_right.2 (hdom_sub hpig1)]
        have hsat2 : τ'.toAssign.satClause C₂ := by
          refine PartialMatching.toAssign_satClause_mono
            (τ'.restrictDom_map_le (ρ.dom ∪ pigeonsOf C₂)) (hinv C₂ h₂ τ₂
            (PartialMatching.restrictDom_extends hρext' Finset.subset_union_left) ?_)
          rw [τ'.dom_restrictDom, Finset.inter_eq_right.2 (hdom_sub hpig2)]
        rcases Option.isSome_iff_exists.1 (PartialMatching.mem_dom.1 hxτ') with ⟨hxval, htx'⟩
        cases hbit : holeBit hxval ℓ
        · rcases hsat1 with ⟨l, hl₁, hsatl⟩
          have hne : l ≠ ((x, ℓ), true) := by
            rintro rfl
            have hsatl' : τ'.toAssign (x, ℓ) = some true := hsatl
            simp [PartialMatching.toAssign, htx', hbit] at hsatl'
          have hlC : l ∈ C := hC1_sub (Finset.mem_erase.2 ⟨hne, hl₁⟩)
          exact ⟨l, hlC, hback l hlC hsatl⟩
        · rcases hsat2 with ⟨l, hl₂, hsatl⟩
          have hne : l ≠ ((x, ℓ), false) := by
            rintro rfl
            have hsatl' : τ'.toAssign (x, ℓ) = some false := hsatl
            simp [PartialMatching.toAssign, htx', hbit] at hsatl'
          have hlC : l ∈ C := hC2_sub (Finset.mem_erase.2 ⟨hne, hl₂⟩)
          exact ⟨l, hlC, hback l hlC hsatl⟩
      · have hsub0 : pigeonsOf C₀ ⊆ ρ.dom ∪ pigeonsOf C :=
          (Finset.image_subset_image hC₀sub).trans Finset.subset_union_right
        let τ₀ := τ.restrictDom (ρ.dom ∪ pigeonsOf C₀)
        have hdom0 : τ₀.dom = ρ.dom ∪ pigeonsOf C₀ := by
          rw [τ.dom_restrictDom, Finset.inter_eq_right.2]
          rw [hdom]
          exact Finset.union_subset Finset.subset_union_left hsub0
        have hsat0 := hinv C₀ h₀ τ₀
          (PartialMatching.restrictDom_extends hext Finset.subset_union_left) hdom0
        obtain ⟨l, hl₀, hsatl⟩ := PartialMatching.toAssign_satClause_mono
          (τ.restrictDom_map_le (ρ.dom ∪ pigeonsOf C₀)) hsat0
        exact ⟨l, hC₀sub hl₀, hsatl⟩
    refine ih (insert C Φ) (fun D hD => ?_) hp.2
      fun D hD => hnarrow D (List.mem_cons_of_mem C hD)
    rcases Finset.mem_insert.1 hD with rfl | hDΦ
    · exact hCinv
    · exact hinv D hDΦ

/-- Lemma 16 ([2, Lemma 5.2]): For any `k ≥ 1` and any partial matching `ρ` of `m = ρ.size`
pigeons to holes, every resolution proof of `BPHP_n|_ρ` has pigeon-width at least `2^k - m`. -/
theorem res_pigeonWidth_ge_of_partialMatching {k : ℕ} (hk : 1 ≤ k) (ρ : PartialMatching k)
    {added : List (Finset (Literal (BPHPVar k)))}
    (hp : IsResProof (ρ.toAssign.restrictFormula (BPHP k)) added) :
    2 ^ k - ρ.size ≤ maxPigeonWidth (ρ.toAssign.restrictFormula (BPHP k)) added := by
  by_contra hlt
  push Not at hlt
  refine res_narrow_invariant hk ρ (ρ.toAssign.restrictFormula (BPHP k)) added ?_ hp ?_
  · intro C hC τ hext hdom
    refine PartialMatching.toAssign_sat_restrict_bphp hk hext hC ?_
    rw [hdom]; exact Finset.subset_union_right
  · intro C hC
    exact (le_maxPigeonWidth_added hC).trans_lt hlt

/-! ### Lemma 17: SBCs with respect to `BPHP k` have pigeon-width `n + 1` -/

theorem sbc_pigeonWidth_bphp {k : ℕ} (hk : 1 ≤ k) {C : Finset (Literal (BPHPVar k))}
    (hsbc : IsSBC (BPHP k) C) : pigeonWidth C = 2 ^ k + 1 := by
  rcases hsbc with ⟨L, hCc, ⟨p, hpL⟩, hLC, hblk⟩
  have hall : ∀ y : Fin (2 ^ k + 1), y ∈ pigeonsOf C := by
    intro y
    let x := p.1.1
    by_cases hyx : y = x
    · subst hyx
      exact mem_pigeonsOf.2 ⟨p, hLC hpL, rfl⟩
    · let C' := C \ L
      let Lx := restrictPigeon k L x
      let Cx := restrictPigeon k C' x
      let T := negateLitSet Lx ∪ Cx
      have hTLx : IsTautological (negateLitSet Lx) → False := by
        exact isClause_negateLitSet (isClause_subset hCc (Finset.filter_subset _ _ |>.trans hLC))
      have hTCx : IsTautological Cx → False :=
        isClause_subset hCc (Finset.filter_subset _ _ |>.trans Finset.sdiff_subset)
      have hTc : IsClause T := by
        rintro ⟨l, hl, hnl⟩
        rcases Finset.mem_union.1 hl with h1 | h1 <;>
        rcases Finset.mem_union.1 hnl with h2 | h2
        · exact hTLx ⟨l, h1, h2⟩
        · rw [mem_negateLitSet] at h1
          have h1L : l.negate ∈ L := (mem_restrictPigeon.1 h1).1
          have h2notL : l.negate ∉ L := (Finset.mem_sdiff.1 (mem_restrictPigeon.1 h2).1).2
          exact h2notL h1L
        · rw [mem_negateLitSet] at h2
          rw [negate_negate] at h2
          have h1notL : l ∉ L := (Finset.mem_sdiff.1 (mem_restrictPigeon.1 h1).1).2
          have h2L : l ∈ L := (mem_restrictPigeon.1 h2).1
          exact h1notL h2L
        · exact hTCx ⟨l, h1, h2⟩
      have hTx : T ⊆ pigeonLits k x := by
        intro l hl
        rw [mem_pigeonLits]
        rcases Finset.mem_union.1 hl with h1 | h2
        · rw [mem_negateLitSet, mem_restrictPigeon] at h1
          simpa [Std.Sat.Literal.negate] using h1.2
        · exact (mem_restrictPigeon.1 h2).2
      obtain ⟨D, hD, hTD, hDpigs⟩ := exists_bphp_clause_containing hk (Ne.symm hyx) hTc hTx
      have hpnegD : p.negate ∈ D := hTD (Finset.mem_union_left _
        (by rw [mem_negateLitSet, negate_negate]; exact mem_restrictPigeon.2 ⟨hpL, rfl⟩))
      have hneg : ¬ Disjoint D (negateLitSet L) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨p.negate, hpnegD, mem_negateLitSet.2 (by simpa using hpL)⟩
      by_cases hDL : Disjoint D L
      · have htaut := hblk D hD hneg hDL
        rcases htaut with ⟨q, hq1, hq2⟩
        have hqC' : ∀ r ∈ (C \ L) ∪ (D \ negateLitSet L),
            r.negate ∈ (C \ L) ∪ (D \ negateLitSet L) → r.1.1 = x → False := by
          intro r hr1 hr2 hrx
          have hCin : ∀ a, a ∈ C \ L → a.1.1 = x → a ∈ T := fun a ha hax =>
            Finset.mem_union_right _ (mem_restrictPigeon.2 ⟨ha, hax⟩)
          have hDin : ∀ a, a ∈ D \ negateLitSet L → a ∈ D := fun _ ha => Finset.mem_sdiff.1 ha |>.1
          rcases Finset.mem_union.1 hr1 with hrC | hrD <;>
          rcases Finset.mem_union.1 hr2 with hnrC | hnrD
          · exact hCc ⟨r, Finset.sdiff_subset hrC, Finset.sdiff_subset hnrC⟩
          · exact (isFormula_BPHP k D hD) ⟨r, hTD (hCin r hrC hrx), hDin _ hnrD⟩
          · have hnrx : r.negate.1.1 = x := by simpa [Std.Sat.Literal.negate] using hrx
            exact (isFormula_BPHP k D hD) ⟨r, hDin _ hrD, hTD (hCin r.negate hnrC hnrx)⟩
          · exact (isFormula_BPHP k D hD) ⟨r, hDin _ hrD, hDin _ hnrD⟩
        have hqx : q.1.1 ≠ x := fun h => hqC' q hq1 hq2 h
        have hq_not_C : ¬ (q ∈ C \ L ∧ q.negate ∈ C \ L) := fun ⟨h1, h2⟩ =>
          hCc ⟨q, Finset.sdiff_subset h1, Finset.sdiff_subset h2⟩
        have hq_not_D : ¬ (q ∈ D \ negateLitSet L ∧ q.negate ∈ D \ negateLitSet L) :=
          fun ⟨h1, h2⟩ =>
            (isFormula_BPHP k D hD) ⟨q, Finset.sdiff_subset h1, Finset.sdiff_subset h2⟩
        have hy_mem_D : ∀ r ∈ D \ negateLitSet L, r.1.1 ≠ x → r.1.1 = y := by
          intro r hr hrx
          have hrp : r.1.1 ∈ pigeonsOf D := mem_pigeonsOf.2 ⟨r, Finset.sdiff_subset hr, rfl⟩
          rw [hDpigs, Finset.mem_insert, Finset.mem_singleton] at hrp
          exact hrp.elim (fun h => absurd h hrx) id
        rcases Finset.mem_union.1 hq1 with h1C | h1D <;>
        rcases Finset.mem_union.1 hq2 with h2C | h2D
        · exact absurd ⟨h1C, h2C⟩ hq_not_C
        · have hqy : q.negate.1.1 = y := hy_mem_D q.negate h2D (by
            simpa [Std.Sat.Literal.negate] using hqx)
          have hqy' : q.1.1 = y := by simpa [Std.Sat.Literal.negate] using hqy
          exact hqy' ▸ mem_pigeonsOf.2 ⟨q, Finset.sdiff_subset h1C, rfl⟩
        · have hqy : q.1.1 = y := hy_mem_D q h1D hqx
          exact hqy ▸ mem_pigeonsOf.2 ⟨q.negate, Finset.sdiff_subset h2C, by
            simp [Std.Sat.Literal.negate]⟩
        · exact absurd ⟨h1D, h2D⟩ hq_not_D
      · rw [Finset.not_disjoint_iff] at hDL
        rcases hDL with ⟨q, hqD, hqL⟩
        have hqx : q.1.1 ≠ x := by
          intro hqe
          have hnqT : q.negate ∈ T := Finset.mem_union_left _ (by
            rw [mem_negateLitSet, negate_negate]
            exact mem_restrictPigeon.2 ⟨hqL, hqe⟩)
          exact (isFormula_BPHP k D hD) ⟨q, hqD, hTD hnqT⟩
        have hqp : q.1.1 ∈ pigeonsOf D := mem_pigeonsOf.2 ⟨q, hqD, rfl⟩
        rw [hDpigs, Finset.mem_insert, Finset.mem_singleton] at hqp
        have hqy : q.1.1 = y := hqp.elim (fun h => absurd h hqx) id
        exact hqy ▸ mem_pigeonsOf.2 ⟨q, hLC hqL, rfl⟩
  have hEq : pigeonsOf C = Finset.univ := Finset.eq_univ_iff_forall.2 hall
  unfold pigeonWidth
  rw [hEq, Finset.card_univ, Fintype.card_fin]

/-! ### Theorem 18 / Theorem 1: Exponential `SBC⁻` lower bound for `BPHP k` -/

private theorem bitNeqLit_hole_count {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin k) (b : Bool) :
    (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = b).card = 2 ^ (k - 1) := by
  have hkpos : 0 < k := hk
  let flip : Fin (2 ^ k) → Fin (2 ^ k) := fun h =>
    holeOfBits fun i => if i = ℓ then !(holeBit h i) else holeBit h i
  have hflip_inv : ∀ h, flip (flip h) = h := fun h => by
    apply holeBit_injective
    intro i
    by_cases hi : i = ℓ <;> simp [flip, hi]
  have hflip_bij : Finset.card (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = b) =
      Finset.card (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = !b) := by
    refine Finset.card_bij (fun h _ => flip h) (fun h hh => ?_) (fun h₁ _ h₂ _ heq => ?_)
      (fun h hh => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      simp [flip, hh]
    · have := congrArg flip heq
      simpa [hflip_inv] using this
    · refine ⟨flip h, ?_, hflip_inv h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      simp [flip, hh]
  have hsum :
      (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = b).card +
      (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = !b).card = 2 ^ k := by
    have hdisj : Disjoint
        (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = b)
        (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = !b) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases b <;> simp_all
    have hunion :
        (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = b) ∪
        (Finset.univ.filter fun h : Fin (2 ^ k) => holeBit h ℓ = !b) = Finset.univ := by
      ext h
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hbit : holeBit h ℓ <;> cases b <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    simp [pow_succ']
  omega

/-- Free (unmatched) pigeons of partial matching `ρ`. -/
private def PartialMatching.freePigeons {k : ℕ} (ρ : PartialMatching k) :
    Finset (Fin (2 ^ k + 1)) :=
  Finset.univ.filter fun x => ρ.map x = none

/-- Free (unused) holes of partial matching `ρ`. -/
private def PartialMatching.freeHoles {k : ℕ} (ρ : PartialMatching k) :
    Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun h => ∀ y, ρ.map y ≠ some h

@[simp] private theorem PartialMatching.mem_freePigeons {k : ℕ} {ρ : PartialMatching k}
    {x : Fin (2 ^ k + 1)} : x ∈ ρ.freePigeons ↔ ρ.map x = none :=
  Finset.mem_filter.trans (by simp)

@[simp] private theorem PartialMatching.mem_freeHoles {k : ℕ} {ρ : PartialMatching k}
    {h : Fin (2 ^ k)} : h ∈ ρ.freeHoles ↔ ∀ y, ρ.map y ≠ some h :=
  Finset.mem_filter.trans (by simp)

private theorem PartialMatching.card_freePigeons {k : ℕ} (ρ : PartialMatching k) :
    ρ.freePigeons.card = 2 ^ k + 1 - ρ.size := by
  have hdisj : Disjoint ρ.dom ρ.freePigeons := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [PartialMatching.mem_dom, PartialMatching.mem_freePigeons] at hx1 hx2
    simp [hx2] at hx1
  have hunion : ρ.dom ∪ ρ.freePigeons = Finset.univ := by
    ext x
    simp only [Finset.mem_union, PartialMatching.mem_dom, PartialMatching.mem_freePigeons,
      Finset.mem_univ, iff_true]
    cases hx : ρ.map x <;> simp
  have hsum : ρ.size + ρ.freePigeons.card = 2 ^ k + 1 := by
    change ρ.dom.card + ρ.freePigeons.card = 2 ^ k + 1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private theorem PartialMatching.card_freeHoles {k : ℕ} (ρ : PartialMatching k) :
    ρ.freeHoles.card = 2 ^ k - ρ.size := by
  have hdisj : Disjoint ρ.holes ρ.freeHoles := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [PartialMatching.mem_holes, PartialMatching.mem_freeHoles] at h1 h2
    rcases h1 with ⟨y, hy⟩
    exact h2 y hy
  have hunion : ρ.holes ∪ ρ.freeHoles = Finset.univ := by
    ext h
    simp only [Finset.mem_union, PartialMatching.mem_holes, PartialMatching.mem_freeHoles,
      Finset.mem_univ, iff_true]
    by_cases hex : ∃ x, ρ.map x = some h
    · exact Or.inl hex
    · right
      intro y hy
      exact hex ⟨y, hy⟩
  have hsum : ρ.holes.card + ρ.freeHoles.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [ρ.card_holes_eq_size] at hsum
  omega

private def seqCount (k m : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (2 ^ k + 1 - m) * (2 ^ k - m) * seqCount k (m + 1) r

private def badSeqSum {k : ℕ} (Δ : Finset (Finset (Literal (BPHPVar k))))
    (ρ : PartialMatching k) : ℕ → ℕ
  | 0 => (Δ.filter fun C => ¬ ρ.toAssign.satClause C).card
  | r + 1 =>
    ∑ x ∈ ρ.freePigeons.attach, ∑ h ∈ ρ.freeHoles.attach,
      badSeqSum Δ
        (ρ.extend x.1 h.1 (PartialMatching.mem_freePigeons.1 x.2)
          (PartialMatching.mem_freeHoles.1 h.2)) r

private theorem badSeqSum_union {k : ℕ} (Δ₁ Δ₂ : Finset (Finset (Literal (BPHPVar k))))
    (hdisj : Disjoint Δ₁ Δ₂) (ρ : PartialMatching k) (r : ℕ) :
    badSeqSum (Δ₁ ∪ Δ₂) ρ r = badSeqSum Δ₁ ρ r + badSeqSum Δ₂ ρ r := by
  induction r generalizing ρ with
  | zero =>
    simp only [badSeqSum]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hdisj
  | succ r ih =>
    simp only [badSeqSum, ih, Finset.sum_add_distrib]

private theorem badSeqSum_eq_sum {k : ℕ} (Δ : Finset (Finset (Literal (BPHPVar k))))
    (ρ : PartialMatching k) (r : ℕ) :
    badSeqSum Δ ρ r = ∑ C ∈ Δ, badSeqSum {C} ρ r := by
  induction Δ using Finset.induction_on generalizing r with
  | empty =>
    induction r generalizing ρ with
    | zero => simp [badSeqSum]
    | succ r ih => simp [badSeqSum, ih]
  | @insert C Δ' hC ih =>
    rw [Finset.insert_eq, badSeqSum_union {C} Δ' (Finset.disjoint_singleton_left.2 hC),
      ih r, ← Finset.insert_eq, Finset.sum_insert hC]

private theorem badSeqSum_singleton_zero_of_sat {k : ℕ} (C : Finset (Literal (BPHPVar k)))
    {ρ : PartialMatching k} (hsat : ρ.toAssign.satClause C) (r : ℕ) :
    badSeqSum {C} ρ r = 0 := by
  induction r generalizing ρ with
  | zero => simp [badSeqSum, hsat]
  | succ r ih =>
    simp only [badSeqSum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun h _ => ih ?_
    refine PartialMatching.toAssign_satClause_mono (fun z hz hzm => ?_) hsat
    have hzx : z ≠ x.1 := fun heq => by
      subst heq
      have hnone := PartialMatching.mem_freePigeons.1 x.2
      simp [hnone] at hzm
    rw [ρ.extend_ne hzx]; exact hzm

private theorem exists_matching_of_badSeqSum_lt {k : ℕ}
    (Δ : Finset (Finset (Literal (BPHPVar k)))) (r : ℕ) :
    ∀ ρ : PartialMatching k, ρ.size + r ≤ 2 ^ k →
      badSeqSum Δ ρ r < seqCount k ρ.size r →
      ∃ τ : PartialMatching k, τ.size = ρ.size + r ∧ ∀ C ∈ Δ, τ.toAssign.satClause C := by
  induction r with
  | zero =>
    intro ρ _ hlt
    simp only [badSeqSum, seqCount, Nat.lt_one_iff, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, not_not] at hlt
    exact ⟨ρ, by omega, hlt⟩
  | succ r ih =>
    intro ρ hle hlt
    have hsum_eq :
        (∑ _x ∈ ρ.freePigeons.attach, ∑ _h ∈ ρ.freeHoles.attach, seqCount k (ρ.size + 1) r) =
        seqCount k ρ.size (r + 1) := by
      simp only [Finset.sum_const, smul_eq_mul,
        Finset.card_attach, ρ.card_freePigeons, ρ.card_freeHoles, seqCount]
      ac_rfl
    rw [badSeqSum, ← hsum_eq] at hlt
    obtain ⟨x, _, hlt_x⟩ := Finset.exists_lt_of_sum_lt hlt
    obtain ⟨h, _, hlt_xh⟩ := Finset.exists_lt_of_sum_lt hlt_x
    let ρ' := ρ.extend x.1 h.1 (PartialMatching.mem_freePigeons.1 x.2)
      (PartialMatching.mem_freeHoles.1 h.2)
    have hρ'size : ρ'.size = ρ.size + 1 := ρ.size_extend _ _ _ _
    obtain ⟨τ, hτsize, hτsat⟩ := ih ρ' (by rw [hρ'size]; omega)
      (by simpa [ρ', hρ'size] using hlt_xh)
    exact ⟨τ, by rw [hτsize, hρ'size]; omega, hτsat⟩

private theorem badSeqSum_singleton_wide_bound {k : ℕ} (hk : 2 ≤ k)
    (C : Finset (Literal (BPHPVar k))) (hwide : 2 ^ (k - 1) ≤ pigeonWidth C) (r : ℕ) :
    ∀ ρ : PartialMatching k, ρ.size + r ≤ 2 ^ (k - 2) →
      16 ^ r * badSeqSum {C} ρ r ≤ 15 ^ r * seqCount k ρ.size r := by
  have hk1 : 1 ≤ k := by omega
  have hk2_4 : 4 * 2 ^ (k - 2) = 2 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Nat.add_comm m 2, pow_add]
    norm_num
  have hk1_2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel, Nat.add_comm m 1, pow_add]
    norm_num
  induction r with
  | zero =>
    intro ρ _
    simp only [pow_zero, one_mul, badSeqSum, seqCount]
    exact Finset.card_le_one.2 (by simp)
  | succ r ih =>
    intro ρ hle
    by_cases hsat : ρ.toAssign.satClause C
    · rw [badSeqSum_singleton_zero_of_sat C hsat (r + 1)]
      simp
    · have hρlt : ρ.size < 2 ^ (k - 2) := by omega
      have hfree_pigs_sub : (pigeonsOf C ∩ ρ.freePigeons).card + ρ.size ≥ 2 ^ (k - 1) := by
        have hsub : pigeonsOf C ⊆ ρ.dom ∪ (pigeonsOf C ∩ ρ.freePigeons) := by
          intro x hx
          by_cases hdom : x ∈ ρ.dom
          · exact Finset.mem_union_left _ hdom
          · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx,
              PartialMatching.mem_freePigeons.2 (Option.not_isSome_iff_eq_none.1
                (by simpa [PartialMatching.mem_dom] using hdom))⟩)
        have hle1 : (pigeonsOf C).card ≤ (ρ.dom ∪ (pigeonsOf C ∩ ρ.freePigeons)).card :=
          Finset.card_le_card hsub
        have hle2 : (ρ.dom ∪ (pigeonsOf C ∩ ρ.freePigeons)).card ≤
            ρ.dom.card + (pigeonsOf C ∩ ρ.freePigeons).card := Finset.card_union_le _ _
        have hpc : 2 ^ (k - 1) ≤ (pigeonsOf C).card := hwide
        have hps : ρ.dom.card = ρ.size := rfl
        omega
      let Sx : Finset (Fin (2 ^ k + 1)) := pigeonsOf C ∩ ρ.freePigeons
      let Pairs := ρ.freePigeons.attach ×ˢ ρ.freeHoles.attach
      let BadPairs := Pairs.filter fun p =>
        ¬ (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
          (PartialMatching.mem_freeHoles.1 p.2.2)).toAssign.satClause C
      let GoodPairs := Pairs.filter fun p =>
        (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
          (PartialMatching.mem_freeHoles.1 p.2.2)).toAssign.satClause C
      have hgood_card : (2 ^ (k - 1) - ρ.size) * (2 ^ (k - 1) - ρ.size) ≤ GoodPairs.card := by
        have hx_sat : ∀ x ∈ Sx, ∃ Hx : Finset (Fin (2 ^ k)),
            Hx ⊆ ρ.freeHoles ∧ 2 ^ (k - 1) - ρ.size ≤ Hx.card ∧
            ∀ h ∈ Hx, ∀ hh_none : ρ.map x = none, ∀ hh_free : ∀ y, ρ.map y ≠ some h,
              (ρ.extend x h hh_none hh_free).toAssign.satClause C := by
          intro x hxSx
          rcases mem_pigeonsOf.1 (Finset.mem_inter.1 hxSx).1 with ⟨l, hlC, rfl⟩
          let Hℓ : Finset (Fin (2 ^ k)) := Finset.univ.filter fun h => holeBit h l.1.2 = l.2
          refine ⟨Hℓ ∩ ρ.freeHoles, Finset.inter_subset_right, ?_, ?_⟩
          · have hcardHℓ : Hℓ.card = 2 ^ (k - 1) := bitNeqLit_hole_count hk1 l.1.2 l.2
            have hunion : Hℓ ⊆ (Hℓ ∩ ρ.freeHoles) ∪ ρ.holes := by
              intro h hh
              by_cases hhf : h ∈ ρ.freeHoles
              · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hh, hhf⟩)
              · simp only [PartialMatching.mem_freeHoles, not_forall, not_not] at hhf
                exact Finset.mem_union_right _ (PartialMatching.mem_holes.2 hhf)
            have h1 := Finset.card_le_card hunion
            have h2 := Finset.card_union_le (Hℓ ∩ ρ.freeHoles) ρ.holes
            rw [hcardHℓ] at h1
            rw [ρ.card_holes_eq_size] at h2
            omega
          · intro h hh _ _
            have hhℓ : holeBit h l.1.2 = l.2 :=
              (Finset.mem_filter.1 (Finset.mem_inter.1 hh).1).2
            exact ⟨l, hlC, by simp [PartialAssign.satLit_iff, PartialMatching.toAssign, hhℓ]⟩
        choose Hx hHx_sub hHx_card hHx_sat using fun x (hx : x ∈ Sx) => hx_sat x hx
        have hle_sum : (2 ^ (k - 1) - ρ.size) * (2 ^ (k - 1) - ρ.size) ≤
            ∑ x ∈ Sx.attach, (Hx x.1 x.2).card := by
          have h1 := Finset.sum_le_sum (s := Sx.attach)
            (f := fun _ => 2 ^ (k - 1) - ρ.size) (g := fun x => (Hx x.1 x.2).card)
            fun x _ => hHx_card x.1 x.2
          simp only [Finset.sum_const, smul_eq_mul, Finset.card_attach] at h1
          have h2 : 2 ^ (k - 1) - ρ.size ≤ Sx.card := by
            exact Nat.sub_le_iff_le_add.2 hfree_pigs_sub
          exact (Nat.mul_le_mul_right _ h2).trans h1
        refine hle_sum.trans ?_
        let SigmaSet := Sx.attach.sigma fun x => (Hx x.1 x.2).attach
        have hSigma_card : SigmaSet.card = ∑ x ∈ Sx.attach, (Hx x.1 x.2).card := by
          simp [SigmaSet]
        rw [← hSigma_card]
        refine Finset.card_le_card_of_injOn
          (fun p => (⟨p.1.1, (Finset.mem_inter.1 p.1.2).2⟩,
            ⟨p.2.1, hHx_sub p.1.1 p.1.2 p.2.2⟩)) ?_ ?_
        · intro p _
          refine Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
          exact hHx_sat p.1.1 p.1.2 p.2.1 p.2.2 _ _
        · intro p₁ _ p₂ _ heq
          rcases p₁ with ⟨⟨x₁, hx₁⟩, ⟨h₁, hh₁⟩⟩
          rcases p₂ with ⟨⟨x₂, hx₂⟩, ⟨h₂, hh₂⟩⟩
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
          rcases heq with ⟨hx12, hh12⟩
          subst hx12; subst hh12; rfl
      have hPairs_card : Pairs.card = (2 ^ k + 1 - ρ.size) * (2 ^ k - ρ.size) := by
        simp [Pairs, Finset.card_product, Finset.card_attach,
          ρ.card_freePigeons, ρ.card_freeHoles]
      have hsplit : GoodPairs.card + BadPairs.card = Pairs.card := by
        have hdisj : Disjoint GoodPairs BadPairs := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [GoodPairs, BadPairs, Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
        have hunion : GoodPairs ∪ BadPairs = Pairs := by
          ext p
          simp only [GoodPairs, BadPairs, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h16_good : Pairs.card ≤ 16 * GoodPairs.card := by
        have hm1 : 2 ^ k + 1 - ρ.size ≤ 4 * (2 ^ (k - 1) - ρ.size) := by omega
        have hm2 : 2 ^ k - ρ.size ≤ 4 * (2 ^ (k - 1) - ρ.size) := by omega
        have hmul : Pairs.card ≤ (4 * (2 ^ (k - 1) - ρ.size)) * (4 * (2 ^ (k - 1) - ρ.size)) := by
          rw [hPairs_card]; exact Nat.mul_le_mul hm1 hm2
        calc Pairs.card ≤ 16 * ((2 ^ (k - 1) - ρ.size) * (2 ^ (k - 1) - ρ.size)) := by
              nlinarith
          _ ≤ 16 * GoodPairs.card := Nat.mul_le_mul_left 16 hgood_card
      have h16_bad : 16 * BadPairs.card ≤ 15 * Pairs.card := by omega
      have hsum_bad :
          badSeqSum {C} ρ (r + 1) =
          ∑ p ∈ BadPairs, badSeqSum {C}
            (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
              (PartialMatching.mem_freeHoles.1 p.2.2)) r := by
        calc badSeqSum {C} ρ (r + 1)
            = ∑ p ∈ Pairs, badSeqSum {C}
                (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
                  (PartialMatching.mem_freeHoles.1 p.2.2)) r := by
              rw [badSeqSum]
              exact (Finset.sum_product' ρ.freePigeons.attach ρ.freeHoles.attach fun x h =>
                badSeqSum {C} (ρ.extend x.1 h.1 (PartialMatching.mem_freePigeons.1 x.2)
                  (PartialMatching.mem_freeHoles.1 h.2)) r).symm
          _ = ∑ p ∈ GoodPairs, badSeqSum {C}
                (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
                  (PartialMatching.mem_freeHoles.1 p.2.2)) r +
              ∑ p ∈ BadPairs, badSeqSum {C}
                (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
                  (PartialMatching.mem_freeHoles.1 p.2.2)) r := by
              have hdisj : Disjoint GoodPairs BadPairs := by
                rw [Finset.disjoint_left]; intro p h1 h2
                simp only [GoodPairs, BadPairs, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
              have hunion : GoodPairs ∪ BadPairs = Pairs := by
                ext p; simp only [GoodPairs, BadPairs, Finset.mem_union, Finset.mem_filter]; tauto
              rw [← hunion, Finset.sum_union hdisj]
          _ = ∑ p ∈ BadPairs, badSeqSum {C}
                (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
                  (PartialMatching.mem_freeHoles.1 p.2.2)) r := by
              have hzero : (∑ p ∈ GoodPairs, badSeqSum {C}
                  (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
                    (PartialMatching.mem_freeHoles.1 p.2.2)) r) = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                exact badSeqSum_singleton_zero_of_sat C (Finset.mem_filter.1 hp).2 r
              rw [hzero, zero_add]
      calc 16 ^ (r + 1) * badSeqSum {C} ρ (r + 1)
          = 16 * (∑ p ∈ BadPairs, 16 ^ r * badSeqSum {C}
              (ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
                (PartialMatching.mem_freeHoles.1 p.2.2)) r) := by
            rw [hsum_bad, pow_succ', Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 16 * (∑ _p ∈ BadPairs, 15 ^ r * seqCount k (ρ.size + 1) r) := by
            refine Nat.mul_le_mul_left 16 (Finset.sum_le_sum fun p _ => ?_)
            let ρ' := ρ.extend p.1.1 p.2.1 (PartialMatching.mem_freePigeons.1 p.1.2)
              (PartialMatching.mem_freeHoles.1 p.2.2)
            have hρ' : ρ'.size = ρ.size + 1 := ρ.size_extend _ _ _ _
            simpa [ρ', hρ'] using ih ρ' (by rw [hρ']; omega)
        _ = (16 * BadPairs.card) * (15 ^ r * seqCount k (ρ.size + 1) r) := by
            rw [Finset.sum_const, smul_eq_mul]; ac_rfl
        _ ≤ (15 * Pairs.card) * (15 ^ r * seqCount k (ρ.size + 1) r) :=
            Nat.mul_le_mul_right _ h16_bad
        _ = 15 ^ (r + 1) * seqCount k ρ.size (r + 1) := by
            rw [hPairs_card, seqCount, pow_succ']; ac_rfl

/-- Exponential union bound inequality: `15^16 * 2 ≤ 16^16`. -/
private theorem fifteen_pow_16_mul_two : 15 ^ 16 * 2 ≤ 16 ^ 16 := by norm_num

private theorem fifteen_pow_mul_two_pow_le {q : ℕ} :
    2 ^ q * 15 ^ (16 * q) ≤ 16 ^ (16 * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_succ', pow_add, pow_add]
    calc (2 * 2 ^ q) * (15 ^ (16 * q) * 15 ^ 16)
        = (2 ^ q * 15 ^ (16 * q)) * (15 ^ 16 * 2) := by ring
      _ ≤ 16 ^ (16 * q) * 16 ^ 16 := Nat.mul_le_mul ih fifteen_pow_16_mul_two

/-- Theorem 18 / Theorem 1: `BPHP k` (`n = 2^k`) requires `SBC⁻` proofs of size
`≥ 2 ^ (2 ^ k / 64)`. For `k < 6` (`2^k / 64 = 0`), `2 ^ 0 = 1 ≤ proofSize added` holds for
every proof; for `k ≥ 6`, combining Lemma 15 (reordering SBC additions before resolution),
Lemma 17 (SBC width = `n + 1`), the deterministic pigeon-by-pigeon counting bound, Lemma 5
(`sizeRes` closed under restrictions), and Lemma 16 yields the `2 ^ (2 ^ k / 64)` lower bound. -/
theorem bphp_sbcMinus_lower_bound (k : ℕ) :
    ((2 ^ (2 ^ k / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (BPHP k) := by
  refine le_minProofSize_of_forall fun added hp => ?_
  by_cases hk6 : k < 6
  · have hq : 2 ^ k / 64 = 0 := Nat.div_eq_of_lt (by
      have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    rw [hq, pow_zero]
    exact_mod_cast (show 1 ≤ proofSize added by simp [proofSize_eq])
  · have hk6' : 6 ≤ k := Nat.le_of_not_lt hk6
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    obtain ⟨sbcSeq, resSeq, hsbc, hres, hlen, hresvars⟩ := sbcMinus_reorder hp
    by_contra hlt
    push Not at hlt
    have hlt_nat : proofSize added < 2 ^ (2 ^ k / 64) := by exact_mod_cast hlt
    let q := 2 ^ k / 64
    let r := 16 * q
    have hq1 : 1 ≤ q := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk6'
      have hpow6 : 2 ^ (m + 6) = 2 ^ m * 64 := by rw [pow_add]; norm_num
      have hge : 64 ≤ 2 ^ (m + 6) := by
        rw [hpow6]
        exact Nat.le_mul_of_pos_left 64 (pow_pos (by omega) m)
      exact Nat.div_pos hge (by norm_num)
    have h64 : 2 ^ k = 64 * q := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk6'
      have hpow : 2 ^ (m + 6) = 2 ^ m * 64 := by rw [pow_add]; norm_num
      have hqeq : q = 2 ^ m := by simp [q, hpow]
      rw [hpow, hqeq, Nat.mul_comm]
    have hqr : 2 ^ (k - 2) = r := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk6'
      have hpow6 : 2 ^ (m + 6) = 2 ^ m * 64 := by rw [pow_add]; norm_num
      have hpow2 : 2 ^ (m + 6 - 2) = 2 ^ m * 16 := by
        rw [show m + 6 - 2 = m + 4 by omega, pow_add]; norm_num
      simp only [q, r, hpow6, Nat.mul_div_cancel _ (by norm_num : 0 < 64), hpow2]
      ring
    have hqr2 : 2 ^ (k - 1) = 2 * r := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk6'
      have hpow6 : 2 ^ (m + 6) = 2 ^ m * 64 := by rw [pow_add]; norm_num
      have hpow1 : 2 ^ (m + 6 - 1) = 2 ^ m * 32 := by
        rw [show m + 6 - 1 = m + 5 by omega, pow_add]; norm_num
      simp only [q, r, hpow6, Nat.mul_div_cancel _ (by norm_num : 0 < 64), hpow1]
      ring
    let Δ : Finset (Finset (Literal (BPHPVar k))) :=
      (sbcSeq.toFinset ∪ resSeq.toFinset).filter fun C => 2 ^ (k - 1) ≤ pigeonWidth C
    have hΔ_card : Δ.card ≤ added.length := by
      have hsub : Δ ⊆ sbcSeq.toFinset ∪ resSeq.toFinset := Finset.filter_subset _ _
      calc Δ.card ≤ (sbcSeq.toFinset ∪ resSeq.toFinset).card := Finset.card_le_card hsub
        _ ≤ sbcSeq.toFinset.card + resSeq.toFinset.card := Finset.card_union_le _ _
        _ ≤ sbcSeq.length + resSeq.length :=
            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
        _ ≤ added.length := hlen
    have hbad_lt : badSeqSum Δ (PartialMatching.empty k) r <
        seqCount k (PartialMatching.empty k).size r := by
      have hpos : 0 < 16 ^ r := pow_pos (by omega) r
      suffices h : 16 ^ r * badSeqSum Δ (PartialMatching.empty k) r <
          16 ^ r * seqCount k (PartialMatching.empty k).size r from
        Nat.lt_of_mul_lt_mul_left h
      calc 16 ^ r * badSeqSum Δ (PartialMatching.empty k) r
          = ∑ C ∈ Δ, 16 ^ r * badSeqSum {C} (PartialMatching.empty k) r := by
            rw [badSeqSum_eq_sum, Finset.mul_sum]
        _ ≤ ∑ _C ∈ Δ, 15 ^ r * seqCount k (PartialMatching.empty k).size r := by
            refine Finset.sum_le_sum fun C hC => ?_
            refine badSeqSum_singleton_wide_bound hk2 C (Finset.mem_filter.1 hC).2 r
              (PartialMatching.empty k) ?_
            simp [PartialMatching.empty, PartialMatching.size, PartialMatching.dom, hqr]
        _ = Δ.card * (15 ^ r * seqCount k (PartialMatching.empty k).size r) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 ^ q - 1) * (15 ^ r * seqCount k (PartialMatching.empty k).size r) := by
            refine Nat.mul_le_mul_right _ ?_
            have hadd_lt : added.length + 1 < 2 ^ q := hlt_nat
            omega
        _ < 2 ^ q * (15 ^ r * seqCount k (PartialMatching.empty k).size r) := by
            have hseq_pos : 0 < 15 ^ r * seqCount k (PartialMatching.empty k).size r := by
              refine Nat.mul_pos (pow_pos (by omega) r) ?_
              clear Δ hΔ_card hlt_nat hresvars
              have hsc : ∀ r₀ m₀, m₀ + r₀ ≤ 2 ^ k → 0 < seqCount k m₀ r₀ := by
                intro r₀
                induction r₀ with
                | zero => intro _ _; simp [seqCount]
                | succ r₀ ih =>
                  intro m₀ hm₀
                  simp only [seqCount]
                  refine Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (ih (m₀ + 1) (by omega))
              have hemp : (PartialMatching.empty k).size = 0 := by
                simp [PartialMatching.empty, PartialMatching.size, PartialMatching.dom]
              rw [hemp]
              exact hsc r 0 (by rw [h64]; omega)
            have h2q : 0 < 2 ^ q := pow_pos (by omega) q
            have : 2 ^ q - 1 < 2 ^ q := Nat.sub_lt h2q Nat.one_pos
            exact Nat.mul_lt_mul_of_pos_right this hseq_pos
        _ = (2 ^ q * 15 ^ (16 * q)) * seqCount k (PartialMatching.empty k).size r := by
            simp only [r]; ac_rfl
        _ ≤ 16 ^ r * seqCount k (PartialMatching.empty k).size r := by
            rw [show 16 ^ r = 16 ^ (16 * q) by rfl]
            exact Nat.mul_le_mul_right _ fifteen_pow_mul_two_pow_le
    obtain ⟨ρ, hρsize, hρsat⟩ := exists_matching_of_badSeqSum_lt Δ r (PartialMatching.empty k)
      (by
        have hdom_e : (PartialMatching.empty k).size = 0 := by
          simp [PartialMatching.empty, PartialMatching.size, PartialMatching.dom]
        rw [hdom_e, h64]
        omega)
      hbad_lt
    have hρsize_eq : ρ.size = r := by
      simpa [PartialMatching.empty, PartialMatching.size, PartialMatching.dom] using hρsize
    have hsbc_sat : ∀ C ∈ sbcSeq, ρ.toAssign.satClause C := by
      have hsbc_bphp : ∀ (Φ : ClauseSet (BPHPVar k)) (S : List (Finset (Literal (BPHPVar k)))),
          BPHP k ⊆ Φ → IsSBCSeq Φ S → ∀ C ∈ S, IsSBC (BPHP k) C := by
        clear ρ hρsize hρsat hρsize_eq hbad_lt hΔ_card Δ hres hresvars hlen hp hsbc
        intro Φ S
        induction S generalizing Φ with
        | nil => intro _ _ C hC; simp at hC
        | cons D r ih =>
          intro hsub hS C hC
          rcases List.mem_cons.1 hC with rfl | hC
          · exact isSBC_anti_mono hsub hS.1
          · exact ih (insert D Φ) (hsub.trans (Finset.subset_insert D Φ)) hS.2.2 C hC
      intro C hC
      have hC_sbc := hsbc_bphp (BPHP k) sbcSeq Finset.Subset.rfl hsbc C hC
      have hCw : pigeonWidth C = 2 ^ k + 1 := sbc_pigeonWidth_bphp hk1 hC_sbc
      have hC_in_Δ : C ∈ Δ := Finset.mem_filter.2
        ⟨Finset.mem_union_left _ (List.mem_toFinset.2 hC), by omega⟩
      exact hρsat C hC_in_Δ
    obtain ⟨res', hres', _, hres'_mem⟩ := isResProof_restrict ρ.toAssign hres
    have hrestrict_eq : ρ.toAssign.restrictFormula (BPHP k ∪ sbcSeq.toFinset) =
        ρ.toAssign.restrictFormula (BPHP k) := by
      ext D
      simp only [PartialAssign.mem_restrictFormula, Finset.mem_union]
      constructor
      · rintro ⟨C, hC | hC, hns, rfl⟩
        · exact ⟨C, hC, hns, rfl⟩
        · exact absurd (hsbc_sat C (List.mem_toFinset.1 hC)) hns
      · rintro ⟨C, hC, hns, rfl⟩
        exact ⟨C, Or.inl hC, hns, rfl⟩
    rw [hrestrict_eq] at hres'
    have hlb := res_pigeonWidth_ge_of_partialMatching hk1 ρ hres'
    have hle_max : maxPigeonWidth (ρ.toAssign.restrictFormula (BPHP k)) res' < 2 ^ k - ρ.size := by
      rw [maxPigeonWidth, max_lt_iff]
      have hr_ge : 4 ≤ 2 ^ k - ρ.size := by rw [hρsize_eq, h64]; omega
      constructor
      · rw [Finset.sup_lt_iff (show (⊥ : ℕ) < 2 ^ k - ρ.size by change 0 < _; omega)]
        intro D hD
        rcases PartialAssign.mem_restrictFormula.1 hD with ⟨B, hB, _, rfl⟩
        rcases mem_BPHP_iff.1 hB with ⟨x, y, _, h, rfl⟩
        have hBpigs : pigeonsOf (bphpClause k x y h) ⊆ {x, y} := by
          intro z hz
          rcases mem_pigeonsOf.1 hz with ⟨l, hl, rfl⟩
          rcases Finset.mem_union.1 hl with h1 | h1 <;>
          · rcases mem_notInHoleLits.1 h1 with ⟨_, rfl⟩; simp
        have hDw : pigeonWidth (ρ.toAssign.restrictClause (bphpClause k x y h)) ≤ 2 :=
          (pigeonWidth_mono (PartialAssign.restrictClause_subset _ _)).trans
            ((Finset.card_le_card hBpigs).trans (Finset.card_le_two))
        omega
      · suffices hfold : ∀ rs : List (Finset (Literal (BPHPVar k))),
            (∀ D ∈ rs, pigeonWidth D < 2 ^ k - ρ.size) →
            rs.foldr (fun C m => max (pigeonWidth C) m) 0 < 2 ^ k - ρ.size from
          hfold res' fun D hD => by
            rcases hres'_mem D hD with ⟨C, hC, hnsC, rfl⟩
            by_contra hwide
            push Not at hwide
            have hCwide : 2 ^ (k - 1) ≤ pigeonWidth C := by
              have hmono := pigeonWidth_mono (PartialAssign.restrictClause_subset ρ.toAssign C)
              have hhalf : 2 ^ (k - 1) ≤ 2 ^ k - ρ.size := by rw [hρsize_eq, hqr2, h64]; omega
              omega
            exact hnsC (hρsat C (Finset.mem_filter.2
              ⟨Finset.mem_union_right _ (List.mem_toFinset.2 hC), hCwide⟩))
        intro rs
        induction rs with
        | nil => intro _; simp only [List.foldr_nil]; omega
        | cons D r' ih =>
          intro h
          simp only [List.foldr_cons, max_lt_iff]
          exact ⟨h D List.mem_cons_self, ih fun E hE => h E (List.mem_cons_of_mem D hE)⟩
    omega

end Papers.lipics_stacs_2024_59

end
