module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Almost abelian numbers", arXiv:2408.08427, https://arxiv.org/abs/2408.08427. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorInverse
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.ULift

/-!
# Definitions of $\mathcal{P}$-Numbers, Nilpotent Factorization, and Almost $\mathcal{P}$-Numbers

This module defines $\mathcal{P}$-numbers, nilpotent factorizations, almost $\mathcal{P}$-numbers,
two-group orders, and the prime-factorization scenarios `(sit1)`, `(sit2)`, literal `(sit2')`, and
repaired `(sit2')` from Iulia Cătălina Pleşca and Marius Tărnăuceanu, "Almost abelian numbers"
(`arXiv:2408.08427`), reusing `Nat.Cubefree` for cube-free integers, together with unfolding,
equivalence, and universe-invariance APIs under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_08427.IsPNumber`, `IsNilpotentNumber`, `IsAbelianNumber`, `IsCyclicNumber`:
  $\mathcal{P}$-numbers and their specializations to nilpotent, abelian, and cyclic groups.
- `Papers.arxiv_2408_08427.HasNilpotentFactorization`,
  `cubefree_iff_pos_and_factorization_le_two`: nilpotent factorization predicate and
  prime-factorization characterization of `Nat.Cubefree`.
- `Papers.arxiv_2408_08427.IsAlmostPNumber`, `IsAlmostNilpotentNumber`,
  `IsAlmostAbelianNumber`, `IsAlmostCyclicNumber`, `HasTwoGroupsOfOrder`: almost
  $\mathcal{P}$-numbers, their specializations, and integers having two isomorphism classes of
  groups.
- `Papers.arxiv_2408_08427.Sit1Factorization`, `Sit2Factorization`,
  `Sit2PrimeLiteralFactorization`, `Sit2PrimeFactorization`, `AbelianOneSquareFactorization`:
  prime-factorization conditions from the paper and their repaired variants.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427`):
  - `\label{def:P}` (L88-90): `IsPNumber`, `IsNilpotentNumber`, `IsAbelianNumber`, `IsCyclicNumber`.
  - Definition (L92-94): `HasNilpotentFactorization`.
  - Definition (L117-119): `IsAlmostPNumber`, `IsAlmostNilpotentNumber`, `IsAlmostAbelianNumber`,
    `IsAlmostCyclicNumber`.
  - Theorem (L121-137) and L138: `HasTwoGroupsOfOrder`,
    `hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber`.
  - Equations `\label{sit1}`, `\label{sit2'}` (L123-136, L148-155):
    `Sit1Factorization`, `Sit2Factorization`, `Sit2PrimeLiteralFactorization`,
    `Sit2PrimeFactorization`, `AbelianOneSquareFactorization`.

## Formalization Notes

- Equation `\label{sit2'}` in `\label{theorem}` (L148-155) omits $p_i \nmid p_j - 1$, which the
  proof derives at L197 and uses at L242 and L263; `Sit2PrimeLiteralFactorization` records the
  printed condition and `Sit2PrimeFactorization` records the repaired condition.
- The surveyed result (L121-137) and `\label{cor}` (L139-141) omit abelian almost-cyclic numbers
  with a unique squared prime factor (`AbelianOneSquareFactorization`, e.g. $n = 4$ and $n = 45$)
  while including `Sit2Factorization` (false at $n = 147$).
-/

public section

namespace Papers.arxiv_2408_08427

universe u v

/-! ### 1. $\mathcal{P}$-numbers and specializations -/

/-- A positive integer `n` is a `P`-number (`IsPNumber P n`) if every group `G : Type u` of
cardinality `n` satisfies `P G`. -/
def IsPNumber (P : ∀ (G : Type u) [Group G], Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∀ (G : Type u) [Group G], Nat.card G = n → P G

/-- Definitional expansion of `IsPNumber`. -/
theorem isPNumber_def (P : ∀ (G : Type u) [Group G], Prop) (n : ℕ) :
    IsPNumber P n = (0 < n ∧ ∀ (G : Type u) [Group G], Nat.card G = n → P G) := by rfl

/-- Characterization of `IsPNumber`. -/
@[simp, grind =]
theorem isPNumber_iff {P : ∀ (G : Type u) [Group G], Prop} {n : ℕ} :
    IsPNumber P n ↔ 0 < n ∧ ∀ (G : Type u) [Group G], Nat.card G = n → P G := by rfl

/-- Positive integer `n` is a nilpotent number if all groups of order `n` are nilpotent. -/
def IsNilpotentNumber (n : ℕ) : Prop :=
  IsPNumber.{u} (fun G _ ↦ Group.IsNilpotent G) n

/-- Definitional expansion of `IsNilpotentNumber`. -/
theorem isNilpotentNumber_def (n : ℕ) :
    IsNilpotentNumber.{u} n = IsPNumber.{u} (fun G _ ↦ Group.IsNilpotent G) n := by rfl

/-- Characterization of `IsNilpotentNumber`. -/
@[simp, grind =]
theorem isNilpotentNumber_iff {n : ℕ} :
    IsNilpotentNumber.{u} n ↔ 0 < n ∧ ∀ (G : Type u) [Group G], Nat.card G = n →
      Group.IsNilpotent G := by rfl

/-- Positive integer `n` is an abelian number if all groups of order `n` are commutative. -/
def IsAbelianNumber (n : ℕ) : Prop :=
  IsPNumber.{u} (fun G _ ↦ IsMulCommutative G) n

/-- Definitional expansion of `IsAbelianNumber`. -/
theorem isAbelianNumber_def (n : ℕ) :
    IsAbelianNumber.{u} n = IsPNumber.{u} (fun G _ ↦ IsMulCommutative G) n := by rfl

/-- Characterization of `IsAbelianNumber`. -/
@[simp, grind =]
theorem isAbelianNumber_iff {n : ℕ} :
    IsAbelianNumber.{u} n ↔ 0 < n ∧ ∀ (G : Type u) [Group G], Nat.card G = n →
      IsMulCommutative G := by rfl

/-- Positive integer `n` is a cyclic number if all groups of order `n` are cyclic. -/
def IsCyclicNumber (n : ℕ) : Prop :=
  IsPNumber.{u} (fun G _ ↦ IsCyclic G) n

/-- Definitional expansion of `IsCyclicNumber`. -/
theorem isCyclicNumber_def (n : ℕ) :
    IsCyclicNumber.{u} n = IsPNumber.{u} (fun G _ ↦ IsCyclic G) n := by rfl

/-- Characterization of `IsCyclicNumber`. -/
@[simp, grind =]
theorem isCyclicNumber_iff {n : ℕ} :
    IsCyclicNumber.{u} n ↔ 0 < n ∧ ∀ (G : Type u) [Group G], Nat.card G = n →
      IsCyclic G := by rfl

/-- Every cyclic number is an abelian number. -/
theorem isAbelianNumber_of_isCyclicNumber {n : ℕ} (h : IsCyclicNumber.{u} n) :
    IsAbelianNumber.{u} n := by
  rw [isCyclicNumber_iff] at h
  rw [isAbelianNumber_iff]
  exact ⟨h.1, fun G _ hcard ↦ let _ := h.2 G hcard; inferInstance⟩

/-- Every abelian number is a nilpotent number. -/
theorem isNilpotentNumber_of_isAbelianNumber {n : ℕ} (h : IsAbelianNumber.{u} n) :
    IsNilpotentNumber.{u} n := by
  rw [isAbelianNumber_iff] at h
  rw [isNilpotentNumber_iff]
  exact ⟨h.1, fun G _ hcard ↦ let _ := h.2 G hcard; CommGroup.isNilpotent⟩

/-! ### 2. Nilpotent factorization and cube-freeness -/

/-- A positive integer `n` has nilpotent factorization if for every pair of prime factors `p, q`
of `n` and every `1 ≤ l ≤ n.factorization p`, we have `¬ (p ^ l ≡ 1 [MOD q])`. -/
def HasNilpotentFactorization (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
    ∀ l : ℕ, 1 ≤ l → l ≤ n.factorization p → ¬ (p ^ l ≡ 1 [MOD q])

/-- Definitional expansion of `HasNilpotentFactorization`. -/
theorem hasNilpotentFactorization_def (n : ℕ) :
    HasNilpotentFactorization n =
      (0 < n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
        ∀ l : ℕ, 1 ≤ l → l ≤ n.factorization p → ¬ (p ^ l ≡ 1 [MOD q])) := by rfl

/-- Characterization of `HasNilpotentFactorization`. -/
@[simp, grind =]
theorem hasNilpotentFactorization_iff {n : ℕ} :
    HasNilpotentFactorization n ↔
      0 < n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
        ∀ l : ℕ, 1 ≤ l → l ≤ n.factorization p → ¬ (p ^ l ≡ 1 [MOD q]) := by rfl

private lemma modEq_one_iff_dvd_sub_one {a q : ℕ} (ha : 1 ≤ a) :
    a ≡ 1 [MOD q] ↔ q ∣ a - 1 := by
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' ha]

/-- Equivalent divisibility formulation of `HasNilpotentFactorization`. -/
theorem hasNilpotentFactorization_iff_not_dvd {n : ℕ} :
    HasNilpotentFactorization n ↔
      0 < n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
        ∀ l : ℕ, 1 ≤ l → l ≤ n.factorization p → ¬ (q ∣ p ^ l - 1) := by
  rw [hasNilpotentFactorization_iff]
  refine and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun p hp ↦ forall₂_congr fun q _ ↦ ?_
  refine forall₃_congr fun l _ _ ↦ ?_
  have hp1 : 1 ≤ p ^ l := Nat.one_le_pow l p (Nat.prime_of_mem_primeFactors hp).pos
  exact not_congr (modEq_one_iff_dvd_sub_one hp1)

/-- Equivalent distinct-prime formulation of `HasNilpotentFactorization`. -/
theorem hasNilpotentFactorization_iff_ne {n : ℕ} :
    HasNilpotentFactorization n ↔
      0 < n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        ∀ l : ℕ, 1 ≤ l → l ≤ n.factorization p → ¬ (q ∣ p ^ l - 1) := by
  rw [hasNilpotentFactorization_iff_not_dvd]
  refine and_congr_right fun _ ↦ ⟨fun h p hp q hq _ l hl1 hle ↦ h p hp q hq l hl1 hle, ?_⟩
  intro h p hp q hq l hl1 hle hdvd
  by_cases hpq : p = q
  · subst hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ p ^ l := dvd_pow_self p (by omega)
    have hp1 : 1 ≤ p ^ l := Nat.one_le_pow l p hp'.pos
    have hdvd1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpdvd hdvd
      rwa [Nat.sub_sub_self hp1] at hsub
    exact hp'.not_dvd_one hdvd1
  · exact h p hp q hq hpq l hl1 hle hdvd

/-- `HasNilpotentFactorization` passes to positive divisors `d ∣ n`. -/
theorem HasNilpotentFactorization.of_dvd {d n : ℕ} (hn : HasNilpotentFactorization n)
    (hd : d ∣ n) (hdpos : 0 < d) : HasNilpotentFactorization d := by
  rw [hasNilpotentFactorization_iff] at hn ⊢
  refine ⟨hdpos, fun p hp q hq l hl1 hld ↦ ?_⟩
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn.1.ne'
  have hle : d.factorization p ≤ n.factorization p :=
    Nat.factorization_le_iff_dvd hdpos.ne' hn.1.ne' |>.mpr hd p
  exact hn.2 p (hsub hp) q (hsub hq) l hl1 (hld.trans hle)

/-- `n.Cubefree` holds if and only if `0 < n` and `n.factorization p ≤ 2` for every prime factor
`p ∈ n.primeFactors`. -/
theorem cubefree_iff_pos_and_factorization_le_two {n : ℕ} :
    n.Cubefree ↔ 0 < n ∧ ∀ p ∈ n.primeFactors, n.factorization p ≤ 2 := by
  constructor
  · intro hcf
    have hn0 : n ≠ 0 := hcf.ne_zero
    exact ⟨Nat.pos_of_ne_zero hn0, fun p _ ↦
      (Nat.cubefree_iff_factorization_le_two hn0).mp hcf p⟩
  · rintro ⟨hn, hle⟩
    rw [Nat.cubefree_iff_factorization_le_two hn.ne']
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact hle p hp
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      omega

/-- `Nat.Cubefree` passes to positive divisors `d ∣ n`. -/
theorem cubefree_of_dvd {d n : ℕ} (hn : n.Cubefree) (hd : d ∣ n) :
    d.Cubefree := by
  rw [Nat.cubefree_iff] at hn ⊢
  exact fun p hp hp3 ↦ hn p hp (hp3.trans hd)

/-- For `0 < n`, `Squarefree n` holds iff `n.factorization p = 1` for all `p ∈ n.primeFactors`. -/
theorem squarefree_iff_forall_factorization_eq_one {n : ℕ} (hn : 0 < n) :
    Squarefree n ↔ ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
  constructor
  · intro hsq p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := hp'.factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have hdvd : p * p ∣ n := by
        rw [← sq]
        exact (hp'.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
      exact hp'.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hx1
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
    have hp2 : p ^ 2 ∣ n := by
      rw [sq]
      exact (mul_dvd_mul hpx hpx).trans hx
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2, hn.ne'⟩
    have hfac : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hp2
    have heq := h p hmem
    omega

/-! ### 3. Almost $\mathcal{P}$-numbers, two-group orders, and scenarios -/

/-- A positive integer `n` is an almost `P`-number (`IsAlmostPNumber P n`) if all groups
`G : Type u` of order `n` except a single isomorphism class satisfy `P G`. -/
def IsAlmostPNumber (P : ∀ (G : Type u) [Group G], Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∃ (G₀ : Type u) (_ : Group G₀), Nat.card G₀ = n ∧ ¬ P G₀ ∧
    ∀ (G : Type u) [Group G], Nat.card G = n → ¬ P G → Nonempty (G ≃* G₀)

/-- Definitional expansion of `IsAlmostPNumber`. -/
theorem isAlmostPNumber_def (P : ∀ (G : Type u) [Group G], Prop) (n : ℕ) :
    IsAlmostPNumber P n =
      (0 < n ∧ ∃ (G₀ : Type u) (_ : Group G₀), Nat.card G₀ = n ∧ ¬ P G₀ ∧
        ∀ (G : Type u) [Group G], Nat.card G = n → ¬ P G → Nonempty (G ≃* G₀)) := by rfl

/-- Characterization of `IsAlmostPNumber`. -/
@[simp, grind =]
theorem isAlmostPNumber_iff {P : ∀ (G : Type u) [Group G], Prop} {n : ℕ} :
    IsAlmostPNumber P n ↔
      0 < n ∧ ∃ (G₀ : Type u) (_ : Group G₀), Nat.card G₀ = n ∧ ¬ P G₀ ∧
        ∀ (G : Type u) [Group G], Nat.card G = n → ¬ P G → Nonempty (G ≃* G₀) := by rfl

/-- An almost `P`-number is never a `P`-number. -/
theorem not_isPNumber_of_isAlmostPNumber {P : ∀ (G : Type u) [Group G], Prop} {n : ℕ}
    (h : IsAlmostPNumber P n) : ¬ IsPNumber P n := by
  rw [isAlmostPNumber_iff] at h
  rw [isPNumber_iff]
  obtain ⟨_, G₀, hG₀, hcard, hnP, _⟩ := h
  intro hp
  exact hnP (@hp.2 G₀ hG₀ hcard)

/-- Monotonicity transfer: if `P` implies `Q` and `Q` is invariant under isomorphism, then every
almost `P`-number is either a `Q`-number or an almost `Q`-number. -/
theorem isPNumber_or_isAlmostPNumber_of_imp
    {P Q : ∀ (G : Type u) [Group G], Prop} {n : ℕ}
    (himp : ∀ (G : Type u) [Group G], P G → Q G)
    (hcongr : ∀ (G₁ G₂ : Type u) [Group G₁] [Group G₂], (G₁ ≃* G₂) → (Q G₁ ↔ Q G₂))
    (h : IsAlmostPNumber P n) :
    IsPNumber Q n ∨ IsAlmostPNumber Q n := by
  rw [isAlmostPNumber_iff] at h
  obtain ⟨hn, G₀, instG₀, hcard₀, hnP₀, hall⟩ := h
  let _ : Group G₀ := instG₀
  by_cases hQ₀ : Q G₀
  · left
    rw [isPNumber_iff]
    refine ⟨hn, fun G _ hcard ↦ ?_⟩
    by_cases hPG : P G
    · exact himp G hPG
    · obtain ⟨e⟩ := hall G hcard hPG
      exact (hcongr G G₀ e).mpr hQ₀
  · right
    rw [isAlmostPNumber_iff]
    refine ⟨hn, G₀, instG₀, hcard₀, hQ₀, fun G _ hcard hnQG ↦ ?_⟩
    exact hall G hcard (fun hPG ↦ hnQG (himp G hPG))

/-- Positive integer `n` is an almost nilpotent number if there is a unique isomorphism class
of non-nilpotent groups of order `n`. -/
def IsAlmostNilpotentNumber (n : ℕ) : Prop :=
  IsAlmostPNumber.{u} (fun G _ ↦ Group.IsNilpotent G) n

/-- Definitional expansion of `IsAlmostNilpotentNumber`. -/
theorem isAlmostNilpotentNumber_def (n : ℕ) :
    IsAlmostNilpotentNumber.{u} n =
      IsAlmostPNumber.{u} (fun G _ ↦ Group.IsNilpotent G) n := by rfl

/-- Characterization of `IsAlmostNilpotentNumber`. -/
@[simp, grind =]
theorem isAlmostNilpotentNumber_iff {n : ℕ} :
    IsAlmostNilpotentNumber.{u} n ↔
      0 < n ∧ ∃ (G₀ : Type u) (_ : Group G₀), Nat.card G₀ = n ∧ ¬ Group.IsNilpotent G₀ ∧
        ∀ (G : Type u) [Group G], Nat.card G = n → ¬ Group.IsNilpotent G →
          Nonempty (G ≃* G₀) := by rfl

/-- Positive integer `n` is an almost abelian number if there is a unique isomorphism class of
non-abelian groups of order `n`. -/
def IsAlmostAbelianNumber (n : ℕ) : Prop :=
  IsAlmostPNumber.{u} (fun G _ ↦ IsMulCommutative G) n

/-- Definitional expansion of `IsAlmostAbelianNumber`. -/
theorem isAlmostAbelianNumber_def (n : ℕ) :
    IsAlmostAbelianNumber.{u} n =
      IsAlmostPNumber.{u} (fun G _ ↦ IsMulCommutative G) n := by rfl

/-- Characterization of `IsAlmostAbelianNumber`. -/
@[simp, grind =]
theorem isAlmostAbelianNumber_iff {n : ℕ} :
    IsAlmostAbelianNumber.{u} n ↔
      0 < n ∧ ∃ (G₀ : Type u) (_ : Group G₀), Nat.card G₀ = n ∧ ¬ IsMulCommutative G₀ ∧
        ∀ (G : Type u) [Group G], Nat.card G = n → ¬ IsMulCommutative G →
          Nonempty (G ≃* G₀) := by rfl

/-- Positive integer `n` is an almost cyclic number if there is a unique isomorphism class of
non-cyclic groups of order `n`. -/
def IsAlmostCyclicNumber (n : ℕ) : Prop :=
  IsAlmostPNumber.{u} (fun G _ ↦ IsCyclic G) n

/-- Definitional expansion of `IsAlmostCyclicNumber`. -/
theorem isAlmostCyclicNumber_def (n : ℕ) :
    IsAlmostCyclicNumber.{u} n = IsAlmostPNumber.{u} (fun G _ ↦ IsCyclic G) n := by rfl

/-- Characterization of `IsAlmostCyclicNumber`. -/
@[simp, grind =]
theorem isAlmostCyclicNumber_iff {n : ℕ} :
    IsAlmostCyclicNumber.{u} n ↔
      0 < n ∧ ∃ (G₀ : Type u) (_ : Group G₀), Nat.card G₀ = n ∧ ¬ IsCyclic G₀ ∧
        ∀ (G : Type u) [Group G], Nat.card G = n → ¬ IsCyclic G → Nonempty (G ≃* G₀) := by rfl

/-- Positive integer `n` has two groups of order `n` up to isomorphism (`HasTwoGroupsOfOrder n`)
if there exist two non-isomorphic groups of order `n` and every group of order `n` is isomorphic
to one of them. -/
def HasTwoGroupsOfOrder (n : ℕ) : Prop :=
  0 < n ∧ ∃ (G₁ G₂ : Type u) (_ : Group G₁) (_ : Group G₂),
    Nat.card G₁ = n ∧ Nat.card G₂ = n ∧ ¬ Nonempty (G₁ ≃* G₂) ∧
      ∀ (G : Type u) [Group G], Nat.card G = n → Nonempty (G ≃* G₁) ∨ Nonempty (G ≃* G₂)

/-- Definitional expansion of `HasTwoGroupsOfOrder`. -/
theorem hasTwoGroupsOfOrder_def (n : ℕ) :
    HasTwoGroupsOfOrder.{u} n =
      (0 < n ∧ ∃ (G₁ G₂ : Type u) (_ : Group G₁) (_ : Group G₂),
        Nat.card G₁ = n ∧ Nat.card G₂ = n ∧ ¬ Nonempty (G₁ ≃* G₂) ∧
          ∀ (G : Type u) [Group G], Nat.card G = n →
            Nonempty (G ≃* G₁) ∨ Nonempty (G ≃* G₂)) := by rfl

/-- Characterization of `HasTwoGroupsOfOrder`. -/
@[simp, grind =]
theorem hasTwoGroupsOfOrder_iff {n : ℕ} :
    HasTwoGroupsOfOrder.{u} n ↔
      0 < n ∧ ∃ (G₁ G₂ : Type u) (_ : Group G₁) (_ : Group G₂),
        Nat.card G₁ = n ∧ Nat.card G₂ = n ∧ ¬ Nonempty (G₁ ≃* G₂) ∧
          ∀ (G : Type u) [Group G], Nat.card G = n →
            Nonempty (G ≃* G₁) ∨ Nonempty (G ≃* G₂) := by rfl

/-- Scenario `(sit1)`: `n` is positive and square-free with a unique pair `(p, q)` of prime
factors satisfying `p ∣ q - 1`. -/
def Sit1Factorization (n : ℕ) : Prop :=
  0 < n ∧ (∀ l ∈ n.primeFactors, n.factorization l = 1) ∧
    ∃! pq : ℕ × ℕ, pq.1 ∈ n.primeFactors ∧ pq.2 ∈ n.primeFactors ∧ pq.1 ∣ pq.2 - 1

/-- Definitional expansion of `Sit1Factorization`. -/
theorem sit1Factorization_def (n : ℕ) :
    Sit1Factorization n = (0 < n ∧ (∀ l ∈ n.primeFactors, n.factorization l = 1) ∧
      ∃! pq : ℕ × ℕ, pq.1 ∈ n.primeFactors ∧ pq.2 ∈ n.primeFactors ∧ pq.1 ∣ pq.2 - 1) := by rfl

/-- Characterization of `Sit1Factorization`. -/
@[simp, grind =]
theorem sit1Factorization_iff {n : ℕ} :
    Sit1Factorization n ↔
      0 < n ∧ (∀ l ∈ n.primeFactors, n.factorization l = 1) ∧
        ∃! pq : ℕ × ℕ, pq.1 ∈ n.primeFactors ∧ pq.2 ∈ n.primeFactors ∧ pq.1 ∣ pq.2 - 1 := by
  rfl

/-- Scenario `(sit2)` (printed in Section 1 from Binjedaen): `n` has a unique squared prime
factor `j`, all other prime factors square-free, and a unique `i ≠ j` with `i ∣ j - 1`,
`¬ (i ∣ j + 1)`, and `¬ (α ∣ β - 1)` for all other pairs `(α, β) ≠ (i, j)`. -/
def Sit2Factorization (n : ℕ) : Prop :=
  0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
    (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
    ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j - 1 ∧ ¬ (i ∣ j + 1) ∧
      (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j - 1 → ¬ (i' ∣ j + 1) → i' = i) ∧
      (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1))

/-- Definitional expansion of `Sit2Factorization`. -/
theorem sit2Factorization_def (n : ℕ) :
    Sit2Factorization n =
      (0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j - 1 ∧ ¬ (i ∣ j + 1) ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j - 1 → ¬ (i' ∣ j + 1) → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1))) := by
  rfl

/-- Characterization of `Sit2Factorization`. -/
@[simp, grind =]
theorem sit2Factorization_iff {n : ℕ} :
    Sit2Factorization n ↔
      0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j - 1 ∧ ¬ (i ∣ j + 1) ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j - 1 → ¬ (i' ∣ j + 1) → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1)) := by
  rfl

/-- Scenario `(sit2')` as literally printed in Section 2 (omitting `¬ (i ∣ j - 1)`). -/
def Sit2PrimeLiteralFactorization (n : ℕ) : Prop :=
  0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
    (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
    ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧
      (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
      (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1))

/-- Definitional expansion of `Sit2PrimeLiteralFactorization`. -/
theorem sit2PrimeLiteralFactorization_def (n : ℕ) :
    Sit2PrimeLiteralFactorization n =
      (0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1))) := by
  rfl

/-- Characterization of `Sit2PrimeLiteralFactorization`. -/
@[simp, grind =]
theorem sit2PrimeLiteralFactorization_iff {n : ℕ} :
    Sit2PrimeLiteralFactorization n ↔
      0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1)) := by
  rfl

/-- Repaired scenario `(sit2')` including `¬ (i ∣ j - 1)` (derived in the paper's proof):
`n` has a unique squared prime factor `j`, all other prime factors square-free, a unique `i ≠ j`
with `i ∣ j + 1`, and `¬ (α ∣ β - 1)` for all pairs `(α, β)` of prime factors of `n`. -/
def Sit2PrimeFactorization (n : ℕ) : Prop :=
  0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
    (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
    ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧ ¬ (i ∣ j - 1) ∧
      (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
      (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1))

/-- Definitional expansion of `Sit2PrimeFactorization`. -/
theorem sit2PrimeFactorization_def (n : ℕ) :
    Sit2PrimeFactorization n =
      (0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧ ¬ (i ∣ j - 1) ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1))) := by
  rfl

/-- Characterization of `Sit2PrimeFactorization`. -/
@[simp, grind =]
theorem sit2PrimeFactorization_iff {n : ℕ} :
    Sit2PrimeFactorization n ↔
      0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧ ¬ (i ∣ j - 1) ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1)) := by
  rfl

/-- Simplified characterization of `Sit2PrimeFactorization` combining `¬ (i ∣ j - 1)` with the
exclusion of `α ∣ β - 1` for `(α, β) ≠ (i, j)`. -/
theorem sit2PrimeFactorization_iff_all_not_dvd {n : ℕ} :
    Sit2PrimeFactorization n ↔
      0 < n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) ∧
        ∃ i ∈ n.primeFactors, i ≠ j ∧ i ∣ j + 1 ∧
          (∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) ∧
          (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, ¬ (α ∣ β - 1)) := by
  rw [sit2PrimeFactorization_iff]
  constructor
  · rintro ⟨hn, j, hj, hj2, hrest, i, hi, hij, hidvd, hindvd, huniq, hall⟩
    refine ⟨hn, j, hj, hj2, hrest, i, hi, hij, hidvd, huniq, fun α hα β hβ hdvd ↦ ?_⟩
    by_cases hpair : (α, β) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact hindvd hdvd
    · exact hall α hα β hβ hpair hdvd
  · rintro ⟨hn, j, hj, hj2, hrest, i, hi, hij, hidvd, huniq, hall⟩
    exact ⟨hn, j, hj, hj2, hrest, i, hi, hij, hidvd, hall i hi j hj, huniq,
      fun α hα β hβ _ ↦ hall α hα β hβ⟩

/-- Abelian numbers with a unique squared prime factor and all other prime factors square-free
(the abelian branch of almost cyclic numbers). -/
def AbelianOneSquareFactorization (n : ℕ) : Prop :=
  HasNilpotentFactorization n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
    ∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1

/-- Definitional expansion of `AbelianOneSquareFactorization`. -/
theorem abelianOneSquareFactorization_def (n : ℕ) :
    AbelianOneSquareFactorization n =
      (HasNilpotentFactorization n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        ∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) := by rfl

/-- Characterization of `AbelianOneSquareFactorization`. -/
@[simp, grind =]
theorem abelianOneSquareFactorization_iff {n : ℕ} :
    AbelianOneSquareFactorization n ↔
      HasNilpotentFactorization n ∧ ∃ j ∈ n.primeFactors, n.factorization j = 2 ∧
        ∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1 := by rfl

/-! ### 4. Equivalence of `HasTwoGroupsOfOrder` with `IsAlmostCyclicNumber` & universe transfer -/

/-- A positive integer `n` has two groups of order `n` up to isomorphism if and only if `n` is
an almost cyclic number. -/
theorem hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber {n : ℕ} :
    HasTwoGroupsOfOrder.{u} n ↔ IsAlmostCyclicNumber.{u} n := by
  rw [hasTwoGroupsOfOrder_iff, isAlmostCyclicNumber_iff]
  refine and_congr_right fun hn ↦ ⟨?_, ?_⟩
  · rintro ⟨G₁, G₂, i₁, i₂, hc₁, hc₂, hne, hall⟩
    let _ : Group G₁ := i₁
    let _ : Group G₂ := i₂
    have : NeZero n := ⟨hn.ne'⟩
    let C : Type u := ULift.{u} (Multiplicative (ZMod n))
    have hcardC : Nat.card C = n := by
      rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hcycC : IsCyclic C :=
      isCyclic_of_surjective MulEquiv.ulift.symm MulEquiv.ulift.symm.surjective
    rcases hall C hcardC with hC₁ | hC₂
    · obtain ⟨eC₁⟩ := hC₁
      have hcyc₁ : IsCyclic G₁ := isCyclic_of_surjective eC₁ eC₁.surjective
      have hncyc₂ : ¬ IsCyclic G₂ := fun hcyc₂ ↦
        hne ⟨mulEquivOfCyclicCardEq (hc₁.trans hc₂.symm)⟩
      refine ⟨G₂, i₂, hc₂, hncyc₂, fun G _ hcG hncycG ↦ ?_⟩
      rcases hall G hcG with hG₁ | hG₂
      · obtain ⟨eG₁⟩ := hG₁
        exact absurd (isCyclic_of_surjective eG₁.symm eG₁.symm.surjective) hncycG
      · exact hG₂
    · obtain ⟨eC₂⟩ := hC₂
      have hcyc₂ : IsCyclic G₂ := isCyclic_of_surjective eC₂ eC₂.surjective
      have hncyc₁ : ¬ IsCyclic G₁ := fun hcyc₁ ↦
        hne ⟨mulEquivOfCyclicCardEq (hc₁.trans hc₂.symm)⟩
      refine ⟨G₁, i₁, hc₁, hncyc₁, fun G _ hcG hncycG ↦ ?_⟩
      rcases hall G hcG with hG₁ | hG₂
      · exact hG₁
      · obtain ⟨eG₂⟩ := hG₂
        exact absurd (isCyclic_of_surjective eG₂.symm eG₂.symm.surjective) hncycG
  · rintro ⟨G₀, i₀, hc₀, hncyc₀, hall⟩
    let _ : Group G₀ := i₀
    have : NeZero n := ⟨hn.ne'⟩
    let C : Type u := ULift.{u} (Multiplicative (ZMod n))
    have hcardC : Nat.card C = n := by
      rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hcycC : IsCyclic C :=
      isCyclic_of_surjective MulEquiv.ulift.symm MulEquiv.ulift.symm.surjective
    have hne : ¬ Nonempty (C ≃* G₀) := by
      rintro ⟨e⟩
      exact hncyc₀ (isCyclic_of_surjective e e.surjective)
    refine ⟨C, G₀, inferInstance, i₀, hcardC, hc₀, hne, fun G _ hcG ↦ ?_⟩
    by_cases hcycG : IsCyclic G
    · exact Or.inl ⟨mulEquivOfCyclicCardEq (hcG.trans hcardC.symm)⟩
    · exact Or.inr (hall G hcG hcycG)

private structure UnivCarrier (n : ℕ) : Type v where
  val : ULift.{v} (Fin n)

private def univCarrierEquivFin (n : ℕ) : UnivCarrier.{v} n ≃ Fin n where
  toFun x := x.val.down
  invFun y := ⟨ULift.up y⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Every finite group `G : Type u` is isomorphic to a group living in any universe `Type v`. -/
theorem exists_group_mulEquiv_in_universe (G : Type u) [Group G] [Finite G] :
    ∃ (G' : Type v) (_ : Group G'),
      Nat.card G' = Nat.card G ∧ Nonempty (G ≃* G') := by
  let e : UnivCarrier.{v} (Nat.card G) ≃ G :=
    (univCarrierEquivFin.{v} (Nat.card G)).trans (Finite.equivFin G).symm
  let instG' : Group (UnivCarrier.{v} (Nat.card G)) := e.group
  refine ⟨UnivCarrier.{v} (Nat.card G), instG', Nat.card_congr e, ?_⟩
  exact ⟨(@Equiv.mulEquiv _ _ e _).symm⟩

/-- Universe invariance of `IsPNumber` for isomorphism-invariant group properties. -/
theorem isPNumber_congr_universe
    {P₁ : ∀ (G : Type u) [Group G], Prop}
    {P₂ : ∀ (G : Type v) [Group G], Prop}
    (hcongr : ∀ (G₁ : Type u) (G₂ : Type v) [Group G₁] [Group G₂],
      (G₁ ≃* G₂) → (P₁ G₁ ↔ P₂ G₂))
    {n : ℕ} :
    IsPNumber P₁ n ↔ IsPNumber P₂ n := by
  rw [isPNumber_iff, isPNumber_iff]
  refine and_congr_right fun hn ↦ ⟨fun h G₂ _ hc₂ ↦ ?_, fun h G₁ _ hc₁ ↦ ?_⟩
  · have : Finite G₂ := Nat.finite_of_card_ne_zero (hc₂ ▸ hn.ne')
    obtain ⟨G₁, inst₁, hc₁, ⟨e⟩⟩ := exists_group_mulEquiv_in_universe.{v, u} G₂
    let _ : Group G₁ := inst₁
    exact (hcongr G₁ G₂ e.symm).mp (h G₁ (hc₁.trans hc₂))
  · have : Finite G₁ := Nat.finite_of_card_ne_zero (hc₁ ▸ hn.ne')
    obtain ⟨G₂, inst₂, hc₂, ⟨e⟩⟩ := exists_group_mulEquiv_in_universe.{u, v} G₁
    let _ : Group G₂ := inst₂
    exact (hcongr G₁ G₂ e).mpr (h G₂ (hc₂.trans hc₁))

/-- Universe invariance of `IsAlmostPNumber` for isomorphism-invariant group properties. -/
theorem isAlmostPNumber_congr_universe
    {P₁ : ∀ (G : Type u) [Group G], Prop}
    {P₂ : ∀ (G : Type v) [Group G], Prop}
    (hcongr : ∀ (G₁ : Type u) (G₂ : Type v) [Group G₁] [Group G₂],
      (G₁ ≃* G₂) → (P₁ G₁ ↔ P₂ G₂))
    {n : ℕ} :
    IsAlmostPNumber P₁ n ↔ IsAlmostPNumber P₂ n := by
  rw [isAlmostPNumber_iff, isAlmostPNumber_iff]
  refine and_congr_right fun hn ↦ ⟨?_, ?_⟩
  · rintro ⟨G₀, i₀, hc₀, hnP₀, hall⟩
    let _ : Group G₀ := i₀
    have : Finite G₀ := Nat.finite_of_card_ne_zero (hc₀ ▸ hn.ne')
    obtain ⟨H₀, j₀, hcH₀, ⟨e₀⟩⟩ := exists_group_mulEquiv_in_universe.{u, v} G₀
    let _ : Group H₀ := j₀
    refine ⟨H₀, j₀, hcH₀.trans hc₀, fun hP ↦ hnP₀ ((hcongr G₀ H₀ e₀).mpr hP),
      fun G₂ _ hc₂ hnP₂ ↦ ?_⟩
    have : Finite G₂ := Nat.finite_of_card_ne_zero (hc₂ ▸ hn.ne')
    obtain ⟨G₁, i₁, hc₁, ⟨e₁⟩⟩ := exists_group_mulEquiv_in_universe.{v, u} G₂
    let _ : Group G₁ := i₁
    have hnP₁ : ¬ P₁ G₁ := fun hP₁ ↦ hnP₂ ((hcongr G₁ G₂ e₁.symm).mp hP₁)
    obtain ⟨eG₁⟩ := hall G₁ (hc₁.trans hc₂) hnP₁
    exact ⟨e₁.trans (eG₁.trans e₀)⟩
  · rintro ⟨H₀, j₀, hcH₀, hnP₀, hall⟩
    let _ : Group H₀ := j₀
    have : Finite H₀ := Nat.finite_of_card_ne_zero (hcH₀ ▸ hn.ne')
    obtain ⟨G₀, i₀, hc₀, ⟨e₀⟩⟩ := exists_group_mulEquiv_in_universe.{v, u} H₀
    let _ : Group G₀ := i₀
    refine ⟨G₀, i₀, hc₀.trans hcH₀, fun hP ↦ hnP₀ ((hcongr G₀ H₀ e₀.symm).mp hP),
      fun G₁ _ hc₁ hnP₁ ↦ ?_⟩
    have : Finite G₁ := Nat.finite_of_card_ne_zero (hc₁ ▸ hn.ne')
    obtain ⟨G₂, i₂, hc₂, ⟨e₂⟩⟩ := exists_group_mulEquiv_in_universe.{u, v} G₁
    let _ : Group G₂ := i₂
    have hnP₂ : ¬ P₂ G₂ := fun hP₂ ↦ hnP₁ ((hcongr G₁ G₂ e₂).mpr hP₂)
    obtain ⟨eG₂⟩ := hall G₂ (hc₂.trans hc₁) hnP₂
    exact ⟨e₂.trans (eG₂.trans e₀)⟩

private lemma isNilpotent_congr_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : Group.IsNilpotent G₁ ↔ Group.IsNilpotent G₂ :=
  ⟨fun _ ↦ Group.nilpotent_of_mulEquiv e, fun _ ↦ Group.nilpotent_of_mulEquiv e.symm⟩

private lemma isMulCommutative_congr_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : IsMulCommutative G₁ ↔ IsMulCommutative G₂ := by
  constructor
  · intro _
    refine ⟨⟨fun a b ↦ e.symm.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm']
  · intro _
    refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm']

private lemma isCyclic_congr_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : IsCyclic G₁ ↔ IsCyclic G₂ :=
  ⟨fun _ ↦ isCyclic_of_surjective e e.surjective,
   fun _ ↦ isCyclic_of_surjective e.symm e.symm.surjective⟩

/-- `IsNilpotentNumber` is independent of the universe parameter. -/
theorem isNilpotentNumber_iff_zero {n : ℕ} :
    IsNilpotentNumber.{u} n ↔ IsNilpotentNumber.{0} n :=
  isPNumber_congr_universe fun _ _ _ _ ↦ isNilpotent_congr_mulEquiv

/-- `IsAbelianNumber` is independent of the universe parameter. -/
theorem isAbelianNumber_iff_zero {n : ℕ} :
    IsAbelianNumber.{u} n ↔ IsAbelianNumber.{0} n :=
  isPNumber_congr_universe fun _ _ _ _ ↦ isMulCommutative_congr_mulEquiv

/-- `IsCyclicNumber` is independent of the universe parameter. -/
theorem isCyclicNumber_iff_zero {n : ℕ} :
    IsCyclicNumber.{u} n ↔ IsCyclicNumber.{0} n :=
  isPNumber_congr_universe fun _ _ _ _ ↦ isCyclic_congr_mulEquiv

/-- `IsAlmostNilpotentNumber` is independent of the universe parameter. -/
theorem isAlmostNilpotentNumber_iff_zero {n : ℕ} :
    IsAlmostNilpotentNumber.{u} n ↔ IsAlmostNilpotentNumber.{0} n :=
  isAlmostPNumber_congr_universe fun _ _ _ _ ↦ isNilpotent_congr_mulEquiv

/-- `IsAlmostAbelianNumber` is independent of the universe parameter. -/
theorem isAlmostAbelianNumber_iff_zero {n : ℕ} :
    IsAlmostAbelianNumber.{u} n ↔ IsAlmostAbelianNumber.{0} n :=
  isAlmostPNumber_congr_universe fun _ _ _ _ ↦ isMulCommutative_congr_mulEquiv

/-- `IsAlmostCyclicNumber` is independent of the universe parameter. -/
theorem isAlmostCyclicNumber_iff_zero {n : ℕ} :
    IsAlmostCyclicNumber.{u} n ↔ IsAlmostCyclicNumber.{0} n :=
  isAlmostPNumber_congr_universe fun _ _ _ _ ↦ isCyclic_congr_mulEquiv

/-- `HasTwoGroupsOfOrder` is independent of the universe parameter. -/
theorem hasTwoGroupsOfOrder_iff_zero {n : ℕ} :
    HasTwoGroupsOfOrder.{u} n ↔ HasTwoGroupsOfOrder.{0} n := by
  rw [hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber, hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber]
  exact isAlmostCyclicNumber_iff_zero

end Papers.arxiv_2408_08427

end
