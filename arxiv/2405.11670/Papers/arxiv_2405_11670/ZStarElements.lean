module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Themba Dube, Amartya Goswami, "On z-elements of multiplicative lattices", arXiv:2405.11670v1,
https://arxiv.org/abs/2405.11670. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_11670.ZClosure

import Mathlib.Order.OrderIsoNat

/-!
# Section 5: Distinguished Classes of $z$-$\star$ Elements

This module formalizes Section 5 of Themba Dube and Amartya Goswami,
*On $z$-elements of multiplicative lattices* (`arXiv:2405.11670v1`), introducing and analyzing the
five distinguished subclasses of $z$-elements:

- $z$-strongly irreducible (`IsZStronglyIrreducible`) and $z$-irreducible (`IsZIrreducible`)
  elements:
  - Lemma 5.1: every prime element is strongly irreducible, and every $z$-strongly irreducible
    element is $z$-irreducible.
  - Proposition 5.2: $s$ is $z$-strongly irreducible (resp. $z$-irreducible) iff
    $s$ is a $z$-element and strongly irreducible (resp. irreducible).
  - Proposition 5.3: every proper $z$-element lies below a minimal $z$-strongly irreducible
    element.
  - Proposition 5.4: if every $z$-element is $z$-strongly irreducible, then $\mathcal{Z}(L)$ is
    totally ordered.
  - Theorem 5.5: in a $z$-Noetherian multiplicative lattice, every $z$-element
    is a meet of finitely many $z$-irreducible elements.
- $z$-prime elements (`IsZPrime`):
  - Proposition 5.6: in an $szi$-multiplicative lattice, $p$ is $z$-prime iff
    $p \in \mathcal{Z}(L)$ and $p \in \mathcal{P}(L)$.
  - Proposition 5.7: every nontrivial multiplicative lattice (with $\top$
    compact) contains a minimal $z$-prime element.
  - Proposition 5.8: in a $z$-Noetherian multiplicative lattice, the set of
    minimal $z$-prime elements is finite.
- $z$-semiprime elements (`IsZSemiprime`):
  - Proposition 5.9: in an $szi$-multiplicative lattice, $q$ is $z$-semiprime iff
    $q \in \mathcal{Z}(L)$ and $q$ is semiprime.
  - Proposition 5.10: in an $szi$-multiplicative lattice, a $z$-element is
    $z$-prime iff it is $z$-semiprime and $z$-strongly irreducible.
- $z$-primary elements (`IsZPrimary`):
  - Proposition 5.11: in an $szi$-multiplicative lattice, $r$ is $z$-primary iff
    $r \in \mathcal{Z}(L)$ and $r$ is primary.

## Main declarations

- `Papers.arxiv_2405_11670.IsZStronglyIrreducible`, `Papers.arxiv_2405_11670.IsZIrreducible`,
  `Papers.arxiv_2405_11670.IsZNoetherian`, `Papers.arxiv_2405_11670.IsZPrime`,
  `Papers.arxiv_2405_11670.IsMinimalZPrime`, `Papers.arxiv_2405_11670.IsZSemiprime`,
  `Papers.arxiv_2405_11670.IsZPrimary`.
- `Papers.arxiv_2405_11670.IsZStronglyIrreducible.isZIrreducible`,
  `Papers.arxiv_2405_11670.isZStronglyIrreducible_iff_and`,
  `Papers.arxiv_2405_11670.isZIrreducible_iff_and`,
  `Papers.arxiv_2405_11670.exists_minimal_isZStronglyIrreducible_ge`,
  `Papers.arxiv_2405_11670.total_of_forall_isZStronglyIrreducible`,
  `Papers.arxiv_2405_11670.exists_finset_inf_isZIrreducible_of_isZNoetherian`.
- `Papers.arxiv_2405_11670.isZPrime_iff_and_of_isSZI`,
  `Papers.arxiv_2405_11670.exists_isMinimalZPrime`,
  `Papers.arxiv_2405_11670.finite_isMinimalZPrime_of_isZNoetherian`.
- `Papers.arxiv_2405_11670.isZSemiprime_iff_and_of_isSZI`,
  `Papers.arxiv_2405_11670.isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible`,
  `Papers.arxiv_2405_11670.isZPrimary_iff_and_of_isSZI`.

## Source correspondence

All references are to `main.tex` (`arXiv:2405.11670v1`):
- Lemma 5.1: `IsPrime.isStronglyIrreducible`, `IsZStronglyIrreducible.isZIrreducible`.
- Proposition 5.2: `isZStronglyIrreducible_iff_and`, `isZIrreducible_iff_and`.
- Proposition 5.3: `exists_minimal_isZStronglyIrreducible_ge`.
- Proposition 5.4: `total_of_forall_isZStronglyIrreducible`.
- Theorem 5.5: `exists_finset_inf_isZIrreducible_of_isZNoetherian`.
- Proposition 5.6: `isZPrime_iff_and_of_isSZI`.
- Proposition 5.7: `exists_isMinimalZPrime`.
- Proposition 5.8: `finite_isMinimalZPrime_of_isZNoetherian`.
- Proposition 5.9: `isZSemiprime_iff_and_of_isSZI`.
- Proposition 5.10: `isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible`.
- Proposition 5.11: `isZPrimary_iff_and_of_isSZI`.

## Formalization Notes

None for the theorem statements of Section 5. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11670

open MultiplicativeLattice

section ZStarDefs

variable {L : Type*} [CompleteLattice L]

/-- An element $s \in L$ is *strongly irreducible* (meet-prime) if $a \wedge b \le s$ implies
$a \le s$ or $b \le s$ for all $a, b \in L$. -/
@[expose] def IsStronglyIrreducible (s : L) : Prop :=
  ∀ ⦃a b : L⦄, a ⊓ b ≤ s → a ≤ s ∨ b ≤ s

/-- Characterization of strongly irreducible elements. -/
@[grind =]
theorem isStronglyIrreducible_iff {s : L} :
    IsStronglyIrreducible s ↔ ∀ ⦃a b : L⦄, a ⊓ b ≤ s → a ≤ s ∨ b ≤ s := Iff.rfl

/-- An element $s \in L$ is *irreducible* (meet-irreducible) if $a \wedge b = s$ implies
$a = s$ or $b = s$ for all $a, b \in L$. -/
@[expose] def IsIrreducible (s : L) : Prop :=
  ∀ ⦃a b : L⦄, a ⊓ b = s → a = s ∨ b = s

/-- Characterization of irreducible elements. -/
@[grind =]
theorem isIrreducible_iff {s : L} :
    IsIrreducible s ↔ ∀ ⦃a b : L⦄, a ⊓ b = s → a = s ∨ b = s := Iff.rfl

/-- Every strongly irreducible element is irreducible. -/
theorem IsStronglyIrreducible.isIrreducible {s : L} (hs : IsStronglyIrreducible s) :
    IsIrreducible s := fun _ _ hab ↦
  (hs hab.le).imp (fun ha ↦ le_antisymm ha (hab ▸ inf_le_left))
    (fun hb ↦ le_antisymm hb (hab ▸ inf_le_right))

/-- An element $s \in L$ is *$z$-strongly irreducible* if $s \in \mathcal{Z}(L)$ and for all
$a, b \in \mathcal{Z}(L)$, $a \wedge b \le s$ implies $a \le s$ or $b \le s$. -/
@[expose] def IsZStronglyIrreducible (s : L) : Prop :=
  IsZElement s ∧ ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a ⊓ b ≤ s → a ≤ s ∨ b ≤ s

/-- Characterization of `IsZStronglyIrreducible`. -/
@[grind =]
theorem isZStronglyIrreducible_iff {s : L} :
    IsZStronglyIrreducible s ↔
      IsZElement s ∧ ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a ⊓ b ≤ s → a ≤ s ∨ b ≤ s :=
  Iff.rfl

/-- An element $s \in L$ is *$z$-irreducible* if $s \in \mathcal{Z}(L)$ and for all
$a, b \in \mathcal{Z}(L)$, $a \wedge b = s$ implies $a = s$ or $b = s$. -/
@[expose] def IsZIrreducible (s : L) : Prop :=
  IsZElement s ∧ ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a ⊓ b = s → a = s ∨ b = s

/-- Characterization of `IsZIrreducible`. -/
@[grind =]
theorem isZIrreducible_iff {s : L} :
    IsZIrreducible s ↔
      IsZElement s ∧ ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a ⊓ b = s → a = s ∨ b = s :=
  Iff.rfl

/-- **Lemma 5.1 (part 2)**: every $z$-strongly irreducible element is $z$-irreducible. -/
theorem IsZStronglyIrreducible.isZIrreducible {s : L} (hs : IsZStronglyIrreducible s) :
    IsZIrreducible s :=
  ⟨hs.1, fun _ _ ha hb hab ↦
    (hs.2 ha hb hab.le).imp (fun h ↦ le_antisymm h (hab ▸ inf_le_left))
      (fun h ↦ le_antisymm h (hab ▸ inf_le_right))⟩

/-- **Proposition 5.4**: if every $z$-element of $L$ is $z$-strongly irreducible, then
$\mathcal{Z}(L)$ is totally ordered. -/
theorem total_of_forall_isZStronglyIrreducible
    (hall : ∀ x : L, IsZElement x → IsZStronglyIrreducible x) :
    ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a ≤ b ∨ b ≤ a := by
  intro a b ha hb
  have hab : IsZStronglyIrreducible (a ⊓ b) := hall (a ⊓ b) (ha.inf hb)
  rcases hab.2 ha hb le_rfl with h | h
  · exact Or.inl (h.trans inf_le_right)
  · exact Or.inr (h.trans inf_le_left)

variable (L) in
/-- A complete lattice $L$ is *$z$-Noetherian* if every ascending chain of $z$-elements in $L$ is
eventually stationary (equivalently, `WellFoundedGT {x : L // IsZElement x}`). -/
@[expose] def IsZNoetherian : Prop :=
  ∀ f : ℕ → L, Monotone f → (∀ n, IsZElement (f n)) → ∃ N, ∀ n ≥ N, f n = f N

/-- Characterization of `IsZNoetherian` via `WellFoundedGT` on the subtype of $z$-elements. -/
theorem isZNoetherian_iff_wellFoundedGT :
    IsZNoetherian L ↔ WellFoundedGT {x : L // IsZElement x} := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h f
    obtain ⟨N, hN⟩ := h (fun n ↦ (f n).1) (fun _ _ hmn ↦ f.monotone hmn) fun n ↦ (f n).2
    exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn).symm⟩
  · intro h f hmono hz
    let g : ℕ →o {x : L // IsZElement x} := ⟨fun n ↦ ⟨f n, hz n⟩, fun _ _ hmn ↦ hmono hmn⟩
    obtain ⟨N, hN⟩ := h g
    exact ⟨N, fun n hn ↦ (congrArg Subtype.val (hN n hn)).symm⟩

/-- In a $z$-Noetherian lattice, every nonempty set of $z$-elements has a maximal element. -/
theorem IsZNoetherian.exists_maximal (hnoeth : IsZNoetherian L) {S : Set L}
    (hSne : S.Nonempty) (hSz : ∀ x ∈ S, IsZElement x) : ∃ m : L, Maximal (· ∈ S) m := by
  have hwf : WellFoundedGT {x : L // IsZElement x} := isZNoetherian_iff_wellFoundedGT.mp hnoeth
  let S' : Set {x : L // IsZElement x} := {x | x.1 ∈ S}
  obtain ⟨x₀, hx₀⟩ := hSne
  have hS'ne : S'.Nonempty := ⟨⟨x₀, hSz x₀ hx₀⟩, hx₀⟩
  obtain ⟨m, hm⟩ := hwf.exists_maximal S' hS'ne
  exact ⟨m.1, hm.prop, fun y hyS hmy ↦ hm.2 (y := ⟨y, hSz y hyS⟩) hyS hmy⟩

/-- **Theorem 5.5**: in a $z$-Noetherian lattice, every $z$-element can be
represented as a finite meet of $z$-irreducible elements. -/
theorem exists_finset_inf_isZIrreducible_of_isZNoetherian (hnoeth : IsZNoetherian L)
    {x : L} (hx : IsZElement x) :
    ∃ s : Finset L, s.Nonempty ∧ (∀ q ∈ s, IsZIrreducible q) ∧ x = s.inf id := by
  classical
  let F : Set L :=
    {b : L | IsZElement b ∧
      ¬ ∃ s : Finset L, s.Nonempty ∧ (∀ q ∈ s, IsZIrreducible q) ∧ b = s.inf id}
  by_contra hnot
  have hFne : F.Nonempty := ⟨x, hx, hnot⟩
  obtain ⟨a, ⟨haz, haF⟩, hmax⟩ := hnoeth.exists_maximal hFne fun _ hb ↦ hb.1
  have hnot_irr : ¬ IsZIrreducible a := fun hirr ↦
    haF ⟨{a}, Finset.singleton_nonempty a, by simpa using hirr, by simp⟩
  rw [isZIrreducible_iff] at hnot_irr
  push Not at hnot_irr
  obtain ⟨b, c, hb, hc, hbc, hba, hca⟩ := hnot_irr haz
  have hlt_b : a < b := lt_of_le_of_ne (hbc ▸ inf_le_left) (Ne.symm hba)
  have hlt_c : a < c := lt_of_le_of_ne (hbc ▸ inf_le_right) (Ne.symm hca)
  have hb_notF : b ∉ F := fun hbF ↦ hlt_b.not_ge (hmax hbF hlt_b.le)
  have hc_notF : c ∉ F := fun hcF ↦ hlt_c.not_ge (hmax hcF hlt_c.le)
  have hb_ex : ∃ s : Finset L, s.Nonempty ∧ (∀ q ∈ s, IsZIrreducible q) ∧ b = s.inf id := by
    by_contra h; exact hb_notF ⟨hb, h⟩
  have hc_ex : ∃ t : Finset L, t.Nonempty ∧ (∀ q ∈ t, IsZIrreducible q) ∧ c = t.inf id := by
    by_contra h; exact hc_notF ⟨hc, h⟩
  obtain ⟨s, hsne, hs_irr, rfl⟩ := hb_ex
  obtain ⟨t, _, ht_irr, rfl⟩ := hc_ex
  refine haF ⟨s ∪ t, hsne.mono Finset.subset_union_left, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hqs | hqt
    · exact hs_irr q hqs
    · exact ht_irr q hqt
  · rw [Finset.inf_union, ← hbc]

end ZStarDefs

section ZStarMultiplicative

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- **Lemma 5.1 (part 1)**: every prime element of a multiplicative lattice is strongly
irreducible. -/
theorem IsPrime.isStronglyIrreducible {p : L} (hp : IsPrime p) : IsStronglyIrreducible p :=
  fun a b h ↦ hp.2 a b ((mul_le_inf a b).trans h)

/-- **Proposition 5.2 (strongly irreducible part)**: an element $s$ of a
multiplicative lattice $L$ is $z$-strongly irreducible if and only if $s$ is strongly irreducible
and a $z$-element of $L$. -/
theorem isZStronglyIrreducible_iff_and {s : L} :
    IsZStronglyIrreducible s ↔ IsStronglyIrreducible s ∧ IsZElement s := by
  constructor
  · intro hs
    refine ⟨fun b b' hbb' ↦ ?_, hs.1⟩
    have hcl : zClosure b ⊓ zClosure b' ≤ s := by
      rw [← zClosure_inf_eq_inf]
      exact zClosure_le_of_isZElement hs.1 hbb'
    rcases hs.2 (isZElement_zClosure b) (isZElement_zClosure b') hcl with hb | hb'
    · exact Or.inl ((le_zClosure b).trans hb)
    · exact Or.inr ((le_zClosure b').trans hb')
  · rintro ⟨hsi, hsz⟩
    exact ⟨hsz, fun _ _ _ _ h ↦ hsi h⟩

/-- **Proposition 5.2 (irreducible part)**: an element $s$ of a multiplicative
lattice $L$ is $z$-irreducible if and only if $s$ is irreducible and a $z$-element of $L$. -/
theorem isZIrreducible_iff_and {s : L} :
    IsZIrreducible s ↔ IsIrreducible s ∧ IsZElement s := by
  constructor
  · intro hs
    refine ⟨fun b b' hbb' ↦ ?_, hs.1⟩
    have hcl : zClosure b ⊓ zClosure b' = s := by
      rw [← zClosure_inf_eq_inf, hbb', zClosure_eq_self_iff.mpr hs.1]
    rcases hs.2 (isZElement_zClosure b) (isZElement_zClosure b') hcl with hb | hb'
    · exact Or.inl (le_antisymm ((le_zClosure b).trans_eq hb) (hbb' ▸ inf_le_left))
    · exact Or.inr (le_antisymm ((le_zClosure b').trans_eq hb') (hbb' ▸ inf_le_right))
  · rintro ⟨hirr, hsz⟩
    exact ⟨hsz, fun _ _ _ _ h ↦ hirr h⟩

/-- **Proposition 5.3**: if $\top$ is compact, every proper $z$-element of $L$ lies below a
minimal $z$-strongly irreducible element above it. -/
theorem exists_minimal_isZStronglyIrreducible_ge (htop : IsCompactElement (⊤ : L))
    {a : L} (ha : a ≠ ⊤) :
    ∃ s : L, Minimal (fun b : L ↦ a ≤ b ∧ IsZStronglyIrreducible b) s := by
  let E : Set L := {b : L | a ≤ b ∧ IsZStronglyIrreducible b}
  obtain ⟨m, hm, ham⟩ := exists_isMaximal_le htop (lt_top_iff_ne_top.mpr ha)
  have hmE : m ∈ E :=
    ⟨ham, isZStronglyIrreducible_iff_and.mpr
      ⟨IsPrime.isStronglyIrreducible hm.isPrime, isZElement_of_isMaximal hm⟩⟩
  have hchain : ∀ c ⊆ E, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ lb ∈ E, ∀ z ∈ c, lb ≤ z := by
    intro c hcE hch _ _
    refine ⟨sInf c, ⟨le_sInf fun z hz ↦ (hcE hz).1, ?_⟩, fun z hz ↦ sInf_le hz⟩
    rw [isZStronglyIrreducible_iff_and]
    refine ⟨fun u v huv ↦ ?_, isZElement_sInf fun z hz ↦ (hcE hz).2.1⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hu, hv⟩ := hnot
    have hex_u : ∃ z₁ ∈ c, ¬ u ≤ z₁ := by
      by_contra h; push Not at h; exact hu (le_sInf h)
    have hex_v : ∃ z₂ ∈ c, ¬ v ≤ z₂ := by
      by_contra h; push Not at h; exact hv (le_sInf h)
    obtain ⟨z₁, hz₁, hnu⟩ := hex_u
    obtain ⟨z₂, hz₂, hnv⟩ := hex_v
    have hcomp : z₁ ≤ z₂ ∨ z₂ ≤ z₁ := by
      rcases hch.total hz₁ hz₂ with h | h
      · exact Or.inr h
      · exact Or.inl h
    rcases hcomp with h12 | h21
    · have hsi := (isZStronglyIrreducible_iff_and.mp (hcE hz₁).2).1
      rcases hsi (huv.trans (sInf_le hz₁)) with h1 | h2
      · exact hnu h1
      · exact hnv (h2.trans h12)
    · have hsi := (isZStronglyIrreducible_iff_and.mp (hcE hz₂).2).1
      rcases hsi (huv.trans (sInf_le hz₂)) with h1 | h2
      · exact hnu (h1.trans h21)
      · exact hnv h2
  obtain ⟨s, _, hmin⟩ := zorn_ge_nonempty₀ E hchain m hmE
  exact ⟨s, hmin⟩

end ZStarMultiplicative

section ZStarMonoidDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element $r \in L$ is *primary* if $x y \le r$ implies $x \le r$ or $y^n \le r$ for some
$n \ge 1$. -/
@[expose] def IsPrimary (r : L) : Prop :=
  ∀ ⦃x y : L⦄, x * y ≤ r → x ≤ r ∨ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ r

/-- Characterization of primary elements. -/
@[grind =]
theorem isPrimary_iff {r : L} :
    IsPrimary r ↔ ∀ ⦃x y : L⦄, x * y ≤ r → x ≤ r ∨ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ r := Iff.rfl

/-- Every prime element is primary. -/
theorem IsPrime.isPrimary {p : L} (hp : IsPrime p) : IsPrimary p :=
  fun x y h ↦ (hp.2 x y h).imp id fun hy ↦ ⟨1, Nat.one_pos, by simpa using hy⟩

/-- A proper $z$-element $p \in L$ is *$z$-prime* if for all $a, b \in \mathcal{Z}(L)$,
$a b \le p$ implies $a \le p$ or $b \le p$. -/
@[expose] def IsZPrime (p : L) : Prop :=
  p ≠ ⊤ ∧ IsZElement p ∧ ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a * b ≤ p → a ≤ p ∨ b ≤ p

/-- Characterization of `IsZPrime`. -/
@[grind =]
theorem isZPrime_iff {p : L} :
    IsZPrime p ↔
      p ≠ ⊤ ∧ IsZElement p ∧
        ∀ ⦃a b : L⦄, IsZElement a → IsZElement b → a * b ≤ p → a ≤ p ∨ b ≤ p := Iff.rfl

/-- Every prime $z$-element is $z$-prime. -/
theorem IsZPrime.of_isPrime_of_isZElement {p : L} (hp : IsPrime p) (hpz : IsZElement p) :
    IsZPrime p :=
  ⟨hp.1.ne, hpz, fun _ _ _ _ h ↦ hp.2 _ _ h⟩

/-- A $z$-prime element $p$ is a *minimal $z$-prime* if no $z$-prime element lies strictly
below $p$. -/
@[expose] def IsMinimalZPrime (p : L) : Prop := Minimal IsZPrime p

/-- Characterization of minimal $z$-prime elements. -/
theorem isMinimalZPrime_iff {p : L} :
    IsMinimalZPrime p ↔ IsZPrime p ∧ ∀ ⦃q : L⦄, IsZPrime q → q ≤ p → p ≤ q := Iff.rfl

/-- A proper $z$-element $q \in L$ is *$z$-semiprime* if for all $a \in \mathcal{Z}(L)$,
$a^2 \le q$ implies $a \le q$. -/
@[expose] def IsZSemiprime (q : L) : Prop :=
  q ≠ ⊤ ∧ IsZElement q ∧ ∀ ⦃a : L⦄, IsZElement a → a ^ 2 ≤ q → a ≤ q

/-- Characterization of `IsZSemiprime`. -/
@[grind =]
theorem isZSemiprime_iff {q : L} :
    IsZSemiprime q ↔ q ≠ ⊤ ∧ IsZElement q ∧ ∀ ⦃a : L⦄, IsZElement a → a ^ 2 ≤ q → a ≤ q :=
  Iff.rfl

/-- An element $r \in L$ is *$z$-primary* if $r \in \mathcal{Z}(L)$ and for all
$x, y \in \mathcal{Z}(L)$, $x y \le r$ implies $x \le r$ or $y^n \le r$ for some $n \ge 1$. -/
@[expose] def IsZPrimary (r : L) : Prop :=
  IsZElement r ∧
    ∀ ⦃x y : L⦄, IsZElement x → IsZElement y → x * y ≤ r →
      x ≤ r ∨ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ r

/-- Characterization of `IsZPrimary`. -/
@[grind =]
theorem isZPrimary_iff {r : L} :
    IsZPrimary r ↔
      IsZElement r ∧
        ∀ ⦃x y : L⦄, IsZElement x → IsZElement y → x * y ≤ r →
          x ≤ r ∨ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ r := Iff.rfl

end ZStarMonoidDefs

section ZStarPrimeAndPrimary

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Every $z$-prime element is $z$-strongly irreducible. -/
theorem IsZPrime.isZStronglyIrreducible {p : L} (hp : IsZPrime p) : IsZStronglyIrreducible p :=
  ⟨hp.2.1, fun _ _ ha hb h ↦ hp.2.2 ha hb ((mul_le_inf _ _).trans h)⟩

/-- Every maximal element is $z$-prime. -/
theorem isZPrime_of_isMaximal {m : L} (hm : IsMaximal m) : IsZPrime m :=
  IsZPrime.of_isPrime_of_isZElement hm.isPrime (isZElement_of_isMaximal hm)

/-- **Proposition 5.6**: in an $szi$-multiplicative lattice, an element $p$ is
$z$-prime if and only if $p \in \mathcal{Z}(L)$ and $p \in \mathcal{P}(L)$. -/
theorem isZPrime_iff_and_of_isSZI (hszi : IsSZI L) {p : L} :
    IsZPrime p ↔ IsZElement p ∧ IsPrime p := by
  constructor
  · intro hp
    refine ⟨hp.2.1, lt_top_iff_ne_top.mpr hp.1, fun x y hxy ↦ ?_⟩
    have hcl : zClosure x * zClosure y ≤ p := by
      rw [← zClosure_mul_eq_mul_of_isSZI hszi]
      exact zClosure_le_of_isZElement hp.2.1 hxy
    rcases hp.2.2 (isZElement_zClosure x) (isZElement_zClosure y) hcl with hx | hy
    · exact Or.inl ((le_zClosure x).trans hx)
    · exact Or.inr ((le_zClosure y).trans hy)
  · rintro ⟨hpz, hp⟩
    exact IsZPrime.of_isPrime_of_isZElement hp hpz

/-- **Proposition 5.7**: every nontrivial multiplicative lattice with compact
$\top$ contains a minimal $z$-prime element. -/
theorem exists_isMinimalZPrime [Nontrivial L] (htop : IsCompactElement (⊤ : L)) :
    ∃ p : L, IsMinimalZPrime p := by
  obtain ⟨m, hm, _⟩ := exists_isMaximal_le htop (lt_top_iff_ne_top.mpr bot_ne_top)
  let Ω : Set L := {p : L | IsZPrime p}
  have hmΩ : m ∈ Ω := isZPrime_of_isMaximal hm
  have hchain : ∀ c ⊆ Ω, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ lb ∈ Ω, ∀ z ∈ c, lb ≤ z := by
    intro c hcΩ hch y hy
    refine ⟨sInf c, ⟨?_, isZElement_sInf fun z hz ↦ (hcΩ hz).2.1, ?_⟩, fun z hz ↦ sInf_le hz⟩
    · intro htop_eq
      exact (hcΩ hy).1 (top_unique (htop_eq ▸ sInf_le hy))
    · intro a b ha hb hab
      by_contra hnot
      push Not at hnot
      obtain ⟨ha_le, hb_le⟩ := hnot
      have hex_a : ∃ z₁ ∈ c, ¬ a ≤ z₁ := by
        by_contra h; push Not at h; exact ha_le (le_sInf h)
      have hex_b : ∃ z₂ ∈ c, ¬ b ≤ z₂ := by
        by_contra h; push Not at h; exact hb_le (le_sInf h)
      obtain ⟨z₁, hz₁, hna⟩ := hex_a
      obtain ⟨z₂, hz₂, hnb⟩ := hex_b
      have hcomp : z₁ ≤ z₂ ∨ z₂ ≤ z₁ := by
        rcases hch.total hz₁ hz₂ with h | h
        · exact Or.inr h
        · exact Or.inl h
      rcases hcomp with h12 | h21
      · rcases (hcΩ hz₁).2.2 ha hb (hab.trans (sInf_le hz₁)) with h1 | h2
        · exact hna h1
        · exact hnb (h2.trans h12)
      · rcases (hcΩ hz₂).2.2 ha hb (hab.trans (sInf_le hz₂)) with h1 | h2
        · exact hna (h1.trans h21)
        · exact hnb h2
  obtain ⟨p, _, hmin⟩ := zorn_ge_nonempty₀ Ω hchain m hmΩ
  exact ⟨p, hmin⟩

omit [IsQuantale L] [IsIntegral L] in
/-- **Proposition 5.8**: in a $z$-Noetherian multiplicative lattice, the set
of minimal $z$-prime elements is finite. -/
theorem finite_isMinimalZPrime_of_isZNoetherian (hnoeth : IsZNoetherian L) :
    {p : L | IsMinimalZPrime p}.Finite := by
  have hgen :
      ∀ a : L, IsZElement a → {p : L | Minimal (fun q : L ↦ IsZPrime q ∧ a ≤ q) p}.Finite := by
    by_contra hnot
    push Not at hnot
    let F : Set L :=
      {a : L | IsZElement a ∧ ¬ {p : L | Minimal (fun q : L ↦ IsZPrime q ∧ a ≤ q) p}.Finite}
    have hFne : F.Nonempty := hnot
    obtain ⟨a, ⟨haz, haF⟩, hmax⟩ := hnoeth.exists_maximal hFne fun _ hb ↦ hb.1
    by_cases hap : a = ⊤
    · subst hap
      apply haF
      refine Set.Finite.subset Set.finite_empty fun p hp ↦ ?_
      exact False.elim (hp.1.1.1 (top_unique hp.1.2))
    · by_cases hzp : IsZPrime a
      · apply haF
        refine Set.Finite.subset (Set.finite_singleton a) fun p hp ↦ ?_
        have hpa : p ≤ a := hp.2 ⟨hzp, le_rfl⟩ hp.1.2
        exact Set.mem_singleton_iff.mpr (le_antisymm hpa hp.1.2)
      · rw [isZPrime_iff] at hzp
        push Not at hzp
        obtain ⟨b, c, hb, hc, hbc, hba, hca⟩ := hzp hap haz
        let a₁ : L := zClosure (a ⊔ b)
        let a₂ : L := zClosure (a ⊔ c)
        have hlt₁ : a < a₁ := lt_of_le_of_ne (le_sup_left.trans (le_zClosure _)) fun h ↦
          hba (le_sup_right.trans ((le_zClosure _).trans_eq h.symm))
        have hlt₂ : a < a₂ := lt_of_le_of_ne (le_sup_left.trans (le_zClosure _)) fun h ↦
          hca (le_sup_right.trans ((le_zClosure _).trans_eq h.symm))
        have hfin₁ : {p : L | Minimal (fun q : L ↦ IsZPrime q ∧ a₁ ≤ q) p}.Finite := by
          by_contra hinf
          exact hlt₁.not_ge (hmax ⟨isZElement_zClosure _, hinf⟩ hlt₁.le)
        have hfin₂ : {p : L | Minimal (fun q : L ↦ IsZPrime q ∧ a₂ ≤ q) p}.Finite := by
          by_contra hinf
          exact hlt₂.not_ge (hmax ⟨isZElement_zClosure _, hinf⟩ hlt₂.le)
        apply haF
        refine (hfin₁.union hfin₂).subset fun p hp ↦ ?_
        rcases hp.1.1.2.2 hb hc (hbc.trans hp.1.2) with hbp | hcp
        · left
          have ha₁p : a₁ ≤ p := zClosure_le_of_isZElement hp.1.1.2.1 (sup_le hp.1.2 hbp)
          exact ⟨⟨hp.1.1, ha₁p⟩, fun q ⟨hq, ha₁q⟩ hqp ↦
            hp.2 ⟨hq, hlt₁.le.trans ha₁q⟩ hqp⟩
        · right
          have ha₂p : a₂ ≤ p := zClosure_le_of_isZElement hp.1.1.2.1 (sup_le hp.1.2 hcp)
          exact ⟨⟨hp.1.1, ha₂p⟩, fun q ⟨hq, ha₂q⟩ hqp ↦
            hp.2 ⟨hq, hlt₂.le.trans ha₂q⟩ hqp⟩
  have hbot_eq : {p : L | IsMinimalZPrime p} =
      {p : L | Minimal (fun q : L ↦ IsZPrime q ∧ zClosure ⊥ ≤ q) p} := by
    ext p
    have hiff : ∀ q : L, (IsZPrime q ∧ zClosure ⊥ ≤ q) ↔ IsZPrime q := fun q ↦
      ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, zClosure_le_of_isZElement hq.2.1 bot_le⟩⟩
    simp only [Set.mem_ofPred_eq, IsMinimalZPrime, hiff]
  rw [hbot_eq]
  exact hgen (zClosure ⊥) (isZElement_zClosure ⊥)

/-- **Proposition 5.9**: in an $szi$-multiplicative lattice, an element $q$ is
$z$-semiprime if and only if $q \in \mathcal{Z}(L)$ and $q$ is a proper semiprime element of $L$. -/
theorem isZSemiprime_iff_and_of_isSZI (hszi : IsSZI L) {q : L} :
    IsZSemiprime q ↔ IsZElement q ∧ IsProper q ∧ IsSemiprime q := by
  constructor
  · intro hq
    refine ⟨hq.2.1, lt_top_iff_ne_top.mpr hq.1, fun a ha2 ↦ ?_⟩
    have hcl : (zClosure a) ^ 2 ≤ q := by
      rw [sq, ← zClosure_mul_eq_mul_of_isSZI hszi, ← sq]
      exact zClosure_le_of_isZElement hq.2.1 ha2
    exact (le_zClosure a).trans (hq.2.2 (isZElement_zClosure a) hcl)
  · rintro ⟨hqz, hprop, hq⟩
    exact ⟨hprop.ne, hqz, fun _ _ ha2 ↦ hq _ ha2⟩

/-- **Proposition 5.10**: in an $szi$-multiplicative lattice, a $z$-element is
$z$-prime if and only if it is $z$-semiprime and $z$-strongly irreducible. -/
theorem isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible (hszi : IsSZI L) {p : L} :
    IsZPrime p ↔ IsZSemiprime p ∧ IsZStronglyIrreducible p := by
  constructor
  · intro hp
    have ⟨hpz, hprime⟩ := (isZPrime_iff_and_of_isSZI hszi).mp hp
    exact ⟨(isZSemiprime_iff_and_of_isSZI hszi).mpr ⟨hpz, hprime.1, hprime.isSemiprime⟩,
      hp.isZStronglyIrreducible⟩
  · rintro ⟨hsp, hsi⟩
    refine ⟨hsp.1, hsp.2.1, fun a b ha hb hab ↦ ?_⟩
    have hsq : (a ⊓ b) ^ 2 ≤ p := by
      rw [sq]
      exact (mul_le_mul inf_le_left inf_le_right).trans hab
    exact hsi.2 ha hb (hsp.2.2 (ha.inf hb) hsq)

/-- **Proposition 5.11**: in an $szi$-multiplicative lattice, an element $r$ is
$z$-primary if and only if $r \in \mathcal{Z}(L)$ and $r$ is primary. -/
theorem isZPrimary_iff_and_of_isSZI (hszi : IsSZI L) {r : L} :
    IsZPrimary r ↔ IsZElement r ∧ IsPrimary r := by
  constructor
  · intro hr
    refine ⟨hr.1, fun x y hxy ↦ ?_⟩
    have hcl : zClosure x * zClosure y ≤ r := by
      rw [← zClosure_mul_eq_mul_of_isSZI hszi]
      exact zClosure_le_of_isZElement hr.1 hxy
    rcases hr.2 (isZElement_zClosure x) (isZElement_zClosure y) hcl with hx | ⟨n, hn, hyn⟩
    · exact Or.inl ((le_zClosure x).trans hx)
    · exact Or.inr ⟨n, hn, (pow_mono (le_zClosure y) n).trans hyn⟩
  · rintro ⟨hrz, hr⟩
    exact ⟨hrz, fun _ _ _ _ h ↦ hr h⟩

end ZStarPrimeAndPrimary

end Papers.arxiv_2405_11670
