module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Themba Dube, Amartya Goswami, "On z-elements of multiplicative lattices", arXiv:2405.11670v1,
https://arxiv.org/abs/2405.11670. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.MultiplicativeLattice.Basic
public import PaperLib.Order.MultiplicativeLattice.QuanticNucleus
public import PaperLib.Order.MultiplicativeLattice.Regular
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Section 2 and Section 3: Background and $z$-Elements of Multiplicative Lattices

This module formalizes Sections 2 and 3 of Themba Dube and Amartya Goswami,
*On $z$-elements of multiplicative lattices* (`arXiv:2405.11670v1`), covering:

- Lemma 2.1: basic properties of multiplication in a multiplicative lattice.
- Lemma 2.2: maximal elements are prime, and every proper element lies below a
  maximal element when $\top$ is compact.
- The maximal-element set $\mathcal{M}_a = \{m \in \mathcal{M}(L) \mid a \le m\}$, the basic
  $z$-element $\mathsf{m}_a = \bigwedge \mathcal{M}_a$, and $z$-elements (`IsZElement`).
- Lemma 3.2: elementary properties of $z$-elements, including closure under
  arbitrary meets, the characterization $x \in \mathcal{Z}(L) \iff \mathsf{m}_x = x$,
  maximality, unique-maximal non-$z$-elements, the Jacobson radical, minimal primes over
  $z$-elements, and $\bot \in \mathcal{Z}(L)$ in semisimple lattices.
- Proposition 3.4, Corollary 3.5, and Corollary 3.6: residuals
  and annihilators of $z$-elements.
- Proposition 3.7: in a quasi-local $pz$-multiplicative lattice, every prime element is maximal.
- Theorem 3.8: in a semisimple multiplicative lattice, for any prime $p$, either $p$ is a
  $z$-element or every maximal $z$-element below $p$ is a prime $z$-element.
- Theorem 3.9 and Corollary 3.10: characterization of $szi$-multiplicative
  lattices as those in which $z$-elements are closed under binary (hence finite) products.
- Proposition 3.11 and Proposition 3.12: preimages and kernels of multiplicative lattice
  homomorphisms (repaired formulations; see `README.md#formalization-notes`).
- Theorem 3.13: every element of a regular multiplicative lattice is a strong
  $z$-element.

## Main declarations

- `Papers.arxiv_2405_11670.maxAbove`, `Papers.arxiv_2405_11670.basicZ`,
  `Papers.arxiv_2405_11670.IsZElement`, `Papers.arxiv_2405_11670.IsStrongZElement`,
  `Papers.arxiv_2405_11670.IsCompactZElement`, `Papers.arxiv_2405_11670.IsQuasiLocal`,
  `Papers.arxiv_2405_11670.IsPZ`, `Papers.arxiv_2405_11670.IsSZI`.
- `Papers.arxiv_2405_11670.isZElement_iff_maxAbove_subset`,
  `Papers.arxiv_2405_11670.isZElement_iff_basicZ_le`,
  `Papers.arxiv_2405_11670.isZElement_iff_basicZ_eq`,
  `Papers.arxiv_2405_11670.isCompactZElement_of_isMinimalPrimeOver`.
- `Papers.arxiv_2405_11670.IsZElement.residual`,
  `Papers.arxiv_2405_11670.IsZElement.residual_compounds`,
  `Papers.arxiv_2405_11670.isZElement_ann_of_isSemisimple`,
  `Papers.arxiv_2405_11670.isMaximal_of_isPrime_of_isQuasiLocal_isPZ`,
  `Papers.arxiv_2405_11670.isZElement_or_maximal_z_below_isPrime`,
  `Papers.arxiv_2405_11670.mul_isZElement_iff_isSZI`,
  `Papers.arxiv_2405_11670.finset_prod_isZElement_of_isSZI`,
  `Papers.arxiv_2405_11670.rightAdjoint_isZElement_iff`,
  `Papers.arxiv_2405_11670.kernel_subset_isZElement_of_iInf_eq_bot`,
  `Papers.arxiv_2405_11670.isStrongZElement_of_isRegular`.

## Source correspondence

All references are to `main.tex` (`arXiv:2405.11670v1`):
- Lemma 2.1: `MultiplicativeLattice.mul_le_left`,
  `MultiplicativeLattice.mul_le_inf`, `Quantale.mul_bot`, `MultiplicativeLattice.mul_le_mul_left'`,
  `MultiplicativeLattice.mul_le_mul_right'`.
- Lemma 2.2: `MultiplicativeLattice.IsMaximal.isPrime`,
  `MultiplicativeLattice.exists_isMaximal_le`.
- Remark 3.1 & Definition of $\mathcal{M}_a$, $\mathsf{m}_a$, $\mathcal{Z}(L)$:
  `maxAbove`, `basicZ`, `IsZElement`, `isZElement_iff_maxAbove_subset`,
  `isZElement_iff_basicZ_le`.
- Lemma 3.2: `isZElement_sInf`, `isZElement_iff_basicZ_eq`,
  `isZElement_of_isMaximal`, `not_isZElement_of_lt_unique_isMaximal`,
  `isZElement_jacobsonRadical`, `isCompactZElement_of_isMinimalPrimeOver`,
  `isZElement_bot_of_isSemisimple`.
- Proposition 3.4: `IsZElement.residual`.
- Corollary 3.5: `IsZElement.residual_compounds`.
- Corollary 3.6: `isZElement_ann_of_isSemisimple`.
- Proposition 3.7: `isMaximal_of_isPrime_of_isQuasiLocal_isPZ`.
- Theorem 3.8: `isZElement_or_maximal_z_below_isPrime`.
- Theorem 3.9: `mul_isZElement_iff_isSZI`.
- Corollary 3.10: `finset_prod_isZElement_of_isSZI`.
- Proposition 3.11 & 3.12 (repaired): `rightAdjoint_isZElement_iff`,
  `kernel_subset_isZElement_of_iInf_eq_bot`.
- Theorem 3.13: `isStrongZElement_of_isRegular`.

## Formalization Notes

See `README.md#formalization-notes` for Lemma 3.2(6), Theorem 3.8, Proposition 3.11, and
Proposition 3.12 (including the precise statement analysis and counterexamples in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2405_11670

open MultiplicativeLattice

section ZElementDefs

variable {L : Type*} [CompleteLattice L]

private theorem isMaximal_eq_or_eq_top {m x : L} (hm : IsMaximal m) (hmx : m ≤ x) :
    x = m ∨ x = ⊤ := by
  by_cases htop : x = ⊤
  · exact Or.inr htop
  · exact Or.inl (hm.2 x hmx (lt_top_iff_ne_top.mpr htop)).symm

/-- The set $\mathcal{M}_a^L = \{m \in \mathcal{M}(L) \mid a \le m\}$ of maximal elements above
$a$. -/
@[expose] def maxAbove (a : L) : Set L := {m : L | IsMaximal m ∧ a ≤ m}

/-- Definitional unfolding of `maxAbove`. -/
theorem maxAbove_def (a : L) : maxAbove a = {m : L | IsMaximal m ∧ a ≤ m} := rfl

/-- Membership characterization for `maxAbove`. -/
@[simp, grind =]
theorem mem_maxAbove_iff {a m : L} : m ∈ maxAbove a ↔ IsMaximal m ∧ a ≤ m := Iff.rfl

/-- `maxAbove` is antitone: $a \le b \implies \mathcal{M}_b \subseteq \mathcal{M}_a$. -/
theorem maxAbove_anti {a b : L} (hab : a ≤ b) : maxAbove b ⊆ maxAbove a :=
  fun _ ⟨hm, hbm⟩ ↦ ⟨hm, hab.trans hbm⟩

/-- $\mathcal{M}_{a \vee b} = \mathcal{M}_a \cap \mathcal{M}_b$. -/
theorem maxAbove_sup (a b : L) : maxAbove (a ⊔ b) = maxAbove a ∩ maxAbove b := by
  ext m
  simp only [mem_maxAbove_iff, Set.mem_inter_iff, sup_le_iff]
  tauto

/-- $\mathcal{M}_\top = \emptyset$. -/
@[simp]
theorem maxAbove_top : maxAbove (⊤ : L) = ∅ := by
  ext m
  simp only [mem_maxAbove_iff, top_le_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hm ↦ hm.1.ne

/-- $\mathcal{M}_\bot = \mathcal{M}(L)$. -/
@[simp]
theorem maxAbove_bot : maxAbove (⊥ : L) = {m : L | IsMaximal m} := by
  ext m
  simp

/-- The basic $z$-element $\mathsf{m}_a = \bigwedge \mathcal{M}_a$ associated to $a \in L$. -/
@[expose] def basicZ (a : L) : L := sInf (maxAbove a)

/-- Definitional unfolding of `basicZ`. -/
theorem basicZ_def (a : L) : basicZ a = sInf (maxAbove a) := rfl

/-- $a \le \mathsf{m}_a$ for every $a \in L$. -/
theorem le_basicZ (a : L) : a ≤ basicZ a :=
  le_sInf fun _ ⟨_, ham⟩ ↦ ham

/-- `basicZ` is monotone: $a \le b \implies \mathsf{m}_a \le \mathsf{m}_b$. -/
theorem basicZ_mono : Monotone (basicZ : L → L) :=
  fun _ _ hab ↦ sInf_le_sInf (maxAbove_anti hab)

/-- If $\mathcal{M}_b \subseteq \mathcal{M}_a$, then $\mathsf{m}_a \le \mathsf{m}_b$. -/
theorem basicZ_le_basicZ_of_maxAbove_subset {a b : L} (h : maxAbove b ⊆ maxAbove a) :
    basicZ a ≤ basicZ b := sInf_le_sInf h

/-- $\mathcal{M}_{\mathsf{m}_a} = \mathcal{M}_a$. -/
@[simp]
theorem maxAbove_basicZ (a : L) : maxAbove (basicZ a) = maxAbove a := by
  apply Set.Subset.antisymm (maxAbove_anti (le_basicZ a))
  intro m hm
  exact ⟨hm.1, sInf_le hm⟩

/-- `basicZ` is idempotent: $\mathsf{m}_{\mathsf{m}_a} = \mathsf{m}_a$. -/
@[simp, grind =]
theorem basicZ_basicZ (a : L) : basicZ (basicZ a) = basicZ a := by
  rw [basicZ_def, maxAbove_basicZ, ← basicZ_def]

/-- $\mathsf{m}_\top = \top$. -/
@[simp]
theorem basicZ_top : basicZ (⊤ : L) = ⊤ := top_unique (le_basicZ ⊤)

/-- $\mathsf{m}_\bot = \mathsf{j}_L$. -/
@[simp]
theorem basicZ_bot : basicZ (⊥ : L) = jacobsonRadical L := by
  rw [basicZ_def, maxAbove_bot, jacobsonRadical_def]

/-- For a maximal element $m$, $\mathsf{m}_m = m$. -/
theorem basicZ_of_isMaximal {m : L} (hm : IsMaximal m) : basicZ m = m :=
  le_antisymm (sInf_le ⟨hm, le_rfl⟩) (le_basicZ m)

variable (L) in
/-- Following Dube--Goswami (`arXiv:2405.11670v1`, Section 3), a multiplicative lattice $L$ is
*quasi-local* if it has finitely many maximal elements. -/
@[expose] def IsQuasiLocal : Prop :=
  {m : L | IsMaximal m}.Finite

/-- Definitional unfolding of `IsQuasiLocal`. -/
@[simp, grind =]
theorem isQuasiLocal_iff : IsQuasiLocal L ↔ {m : L | IsMaximal m}.Finite := Iff.rfl

/-- An element $x \in L$ is a *$z$-element* if for all $a, b \in L$,
$\mathcal{M}_a = \mathcal{M}_b$ and $b \le x$ imply $a \le x$. -/
@[expose] def IsZElement (x : L) : Prop :=
  ∀ ⦃a b : L⦄, maxAbove a = maxAbove b → b ≤ x → a ≤ x

/-- Definitional unfolding of `IsZElement`. -/
theorem isZElement_def (x : L) :
    IsZElement x = (∀ ⦃a b : L⦄, maxAbove a = maxAbove b → b ≤ x → a ≤ x) := rfl

/-- Characterization of `IsZElement`. -/
@[grind =]
theorem isZElement_iff {x : L} :
    IsZElement x ↔ ∀ ⦃a b : L⦄, maxAbove a = maxAbove b → b ≤ x → a ≤ x := Iff.rfl

/-- An element $x \in L$ is a *strong $z$-element* if $x$ is the meet of a set of maximal
elements. -/
@[expose] def IsStrongZElement (x : L) : Prop :=
  ∃ S : Set L, (∀ m ∈ S, IsMaximal m) ∧ x = sInf S

/-- Characterization of strong $z$-elements. -/
theorem isStrongZElement_iff {x : L} :
    IsStrongZElement x ↔ ∃ S : Set L, (∀ m ∈ S, IsMaximal m) ∧ x = sInf S := Iff.rfl

/-- **Remark 3.1 / Manjarekar–Chavan Lemma 2.10**: an element $x \in L$ is a $z$-element iff
$\mathcal{M}_b \subseteq \mathcal{M}_a$ and $b \le x$ imply $a \le x$. -/
theorem isZElement_iff_maxAbove_subset {x : L} :
    IsZElement x ↔ ∀ ⦃a b : L⦄, maxAbove b ⊆ maxAbove a → b ≤ x → a ≤ x := by
  constructor
  · intro hx a b hsub hbx
    have heq : maxAbove (a ⊔ b) = maxAbove b := by
      rw [maxAbove_sup]
      exact Set.inter_eq_right.mpr hsub
    exact le_sup_left.trans (hx heq hbx)
  · intro hx a b heq hbx
    exact hx heq.symm.subset hbx

/-- **Manjarekar–Chavan Lemma 2.10**: $x \in \mathcal{Z}(L)$ iff $\mathsf{m}_b \le x$ for all
$b \le x$. -/
theorem isZElement_iff_basicZ_le {x : L} :
    IsZElement x ↔ ∀ ⦃b : L⦄, b ≤ x → basicZ b ≤ x := by
  constructor
  · intro hx b hbx
    exact hx (maxAbove_basicZ b) hbx
  · intro hx a b heq hbx
    have h1 : a ≤ basicZ a := le_basicZ a
    have h2 : basicZ a = basicZ b := by rw [basicZ_def, basicZ_def, heq]
    exact h1.trans (h2 ▸ hx hbx)

/-- **Lemma 3.2(2)**: $x \in \mathcal{Z}(L)$ if and only if
$\mathsf{m}_x = x$. -/
theorem isZElement_iff_basicZ_eq {x : L} : IsZElement x ↔ basicZ x = x := by
  rw [isZElement_iff_basicZ_le]
  constructor
  · intro hx
    exact le_antisymm (hx le_rfl) (le_basicZ x)
  · intro hx b hbx
    exact (basicZ_mono hbx).trans_eq hx

/-- Strong $z$-elements coincide with $z$-elements. -/
theorem isStrongZElement_iff_isZElement {x : L} : IsStrongZElement x ↔ IsZElement x := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [isZElement_iff_basicZ_eq]
    apply le_antisymm _ (le_basicZ _)
    refine le_sInf fun m hmS ↦ sInf_le ⟨hS m hmS, sInf_le hmS⟩
  · intro hx
    exact ⟨maxAbove x, fun _ hm ↦ hm.1, (isZElement_iff_basicZ_eq.mp hx).symm⟩

/-- **Lemma 3.2(1)**: an arbitrary meet of $z$-elements is a $z$-element. -/
theorem isZElement_sInf {S : Set L} (hS : ∀ x ∈ S, IsZElement x) : IsZElement (sInf S) := by
  rw [isZElement_iff_maxAbove_subset]
  intro a b hsub hle
  refine le_sInf fun x hx ↦ ?_
  exact isZElement_iff_maxAbove_subset.mp (hS x hx) hsub (hle.trans (sInf_le hx))

/-- Indexed meet of $z$-elements is a $z$-element. -/
theorem isZElement_iInf {ι : Sort*} {f : ι → L} (hf : ∀ i, IsZElement (f i)) :
    IsZElement (⨅ i, f i) := by
  rw [iInf]
  exact isZElement_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Binary meet of $z$-elements is a $z$-element. -/
theorem IsZElement.inf {x y : L} (hx : IsZElement x) (hy : IsZElement y) :
    IsZElement (x ⊓ y) := by
  rw [← sInf_pair]
  exact isZElement_sInf (by rintro z (rfl | rfl) <;> assumption)

/-- The top element $\top$ is a $z$-element. -/
@[simp]
theorem isZElement_top : IsZElement (⊤ : L) :=
  isZElement_iff_basicZ_eq.mpr basicZ_top

/-- Every basic $z$-element $\mathsf{m}_a$ is a $z$-element. -/
@[simp]
theorem isZElement_basicZ (a : L) : IsZElement (basicZ a) :=
  isZElement_iff_basicZ_eq.mpr (basicZ_basicZ a)

/-- **Lemma 3.2(3)**: every maximal element is a $z$-element. -/
theorem isZElement_of_isMaximal {m : L} (hm : IsMaximal m) : IsZElement m :=
  isZElement_iff_basicZ_eq.mpr (basicZ_of_isMaximal hm)

/-- **Lemma 3.2(4)**: if $L$ has a unique maximal element $m$, then no element $a < m$ is a
$z$-element. -/
theorem not_isZElement_of_lt_unique_isMaximal {m : L} (hm : IsMaximal m)
    (huniq : ∀ m' : L, IsMaximal m' → m' = m) {a : L} (ham : a < m) : ¬ IsZElement a := by
  intro ha
  have hmeq : maxAbove a = {m} := by
    ext m'
    simp only [mem_maxAbove_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hm', _⟩ ↦ huniq m' hm', fun h ↦ h ▸ ⟨hm, ham.le⟩⟩
  have hba : basicZ a = m := by rw [basicZ_def, hmeq, sInf_singleton]
  exact ham.ne ((isZElement_iff_basicZ_eq.mp ha).symm.trans hba)

/-- **Lemma 3.2(5)**: the Jacobson radical $\mathsf{j}_L$ is a $z$-element. -/
@[simp]
theorem isZElement_jacobsonRadical : IsZElement (jacobsonRadical L) := by
  rw [← basicZ_bot]
  exact isZElement_basicZ ⊥

/-- **Lemma 3.2(7)**: if $L$ is semisimple ($\mathsf{j}_L = \bot$), then $\bot$
is a $z$-element. -/
theorem isZElement_bot_of_isSemisimple (hss : IsSemisimple L) : IsZElement (⊥ : L) := by
  rw [← isSemisimple_iff.mp hss]
  exact isZElement_jacobsonRadical

/-- **Compact-$z$-element (classical Mason / Manjarekar–Chavan definition)**: an element $x \in L$
is a *compact $z$-element* if whenever $a, b \in L$ are compact elements with
$\mathcal{M}_a = \mathcal{M}_b$ and $b \le x$, then $a \le x$. -/
@[expose] def IsCompactZElement (x : L) : Prop :=
  ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b →
    maxAbove a = maxAbove b → b ≤ x → a ≤ x

/-- Characterization of `IsCompactZElement`. -/
@[grind =]
theorem isCompactZElement_iff {x : L} :
    IsCompactZElement x ↔
      ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b →
        maxAbove a = maxAbove b → b ≤ x → a ≤ x := Iff.rfl

/-- Every $z$-element is a compact $z$-element. -/
theorem IsZElement.isCompactZElement {x : L} (hx : IsZElement x) : IsCompactZElement x :=
  fun _ _ _ _ h hle ↦ hx h hle

/-- In a compactly generated complete lattice, an element $x$ is a compact $z$-element iff
$\mathsf{m}_b \le x$ for every compact element $b \le x$. -/
theorem isCompactZElement_iff_forall_compact_basicZ_le [IsCompactlyGenerated L] {x : L} :
    IsCompactZElement x ↔ ∀ ⦃b : L⦄, IsCompactElement b → b ≤ x → basicZ b ≤ x := by
  constructor
  · intro hx b hb hbx
    rw [le_iff_forall_isCompactElement]
    intro a ha hab
    have hsub : maxAbove b ⊆ maxAbove a := by
      intro m hm
      exact ⟨hm.1, hab.trans (sInf_le hm)⟩
    have heq : maxAbove (a ⊔ b) = maxAbove b := by
      rw [maxAbove_sup]
      exact Set.inter_eq_right.mpr hsub
    exact le_sup_left.trans (hx (ha.sup hb) hb heq hbx)
  · intro hx a b ha hb heq hbx
    have h1 : a ≤ basicZ a := le_basicZ a
    have h2 : basicZ a = basicZ b := by rw [basicZ_def, basicZ_def, heq]
    exact h1.trans (h2 ▸ hx hb hbx)

/-- **Manjarekar–Chavan / Mason**: the join of any directed family (in particular, any nonempty
chain) of compact $z$-elements is a compact $z$-element. -/
theorem isCompactZElement_sSup_directed {S : Set L} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) (hSz : ∀ x ∈ S, IsCompactZElement x) :
    IsCompactZElement (sSup S) := by
  intro a b ha hb heq hle
  obtain ⟨x, hxS, hbx⟩ := (isCompactElement_iff_le_of_directed_sSup_le b).mp hb S hSne hSdir hle
  exact (hSz x hxS ha hb heq hbx).trans (le_sSup hxS)

/-- Arbitrary meets of compact $z$-elements are compact $z$-elements. -/
theorem isCompactZElement_sInf {S : Set L} (hS : ∀ x ∈ S, IsCompactZElement x) :
    IsCompactZElement (sInf S) := by
  intro a b ha hb heq hle
  refine le_sInf fun x hx ↦ ?_
  exact hS x hx ha hb heq (hle.trans (sInf_le hx))

/-- **Proposition 3.12 (preimage-subset variant)**: if $\bigwedge_{i \in I} a_i = \bot$ in $L'$
(with $I$ nonempty) and $\{x \in L \mid \phi(x) \le a_i\} \subseteq \mathcal{Z}(L)$ for all
$i \in I$, then $\phi^{-1}(\bot) \subseteq \mathcal{Z}(L)$. -/
theorem kernel_subset_isZElement_of_iInf_eq_bot {L' ι : Type*} [CompleteLattice L']
    [Nonempty ι] (φ : L → L') {a : ι → L'} (ha : ⨅ i, a i = ⊥)
    (hsub : ∀ i, ∀ x : L, φ x ≤ a i → IsZElement x) :
    ∀ x : L, φ x = ⊥ → IsZElement x := by
  intro x hx
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hsub i x (hx ▸ ha ▸ iInf_le a i)

end ZElementDefs

section MonoidZElements

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

variable (L) in
/-- A multiplicative lattice $L$ is a *$pz$-multiplicative lattice* if every prime element of $L$
is a $z$-element. -/
@[expose] def IsPZ : Prop :=
  ∀ p : L, IsPrime p → IsZElement p

/-- Characterization of `IsPZ`. -/
@[simp, grind =]
theorem isPZ_iff : IsPZ L ↔ ∀ p : L, IsPrime p → IsZElement p := Iff.rfl

variable (L) in
/-- A multiplicative lattice $L$ is *semi-$z$-idempotent* ($szi$-multiplicative lattice) if every
basic $z$-element $\mathsf{m}_a$ is idempotent: $(\mathsf{m}_a)^2 = \mathsf{m}_a$. -/
@[expose] def IsSZI : Prop :=
  ∀ a : L, basicZ a * basicZ a = basicZ a

/-- Characterization of `IsSZI`. -/
@[simp, grind =]
theorem isSZI_iff : IsSZI L ↔ ∀ a : L, basicZ a * basicZ a = basicZ a := Iff.rfl

end MonoidZElements

section MultiplicativeZElements

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

private theorem isPrime_exists_le_of_finset_inf_le {ι : Type*} {p : L} (hp : IsPrime p)
    {s : Finset ι} {f : ι → L} (h : s.inf f ≤ p) : ∃ i ∈ s, f i ≤ p := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.inf_empty] at h
    exact absurd (top_unique h) hp.1.ne
  | insert a t ha ih =>
    rw [Finset.inf_insert] at h
    have hmul : f a * t.inf f ≤ p := (mul_le_inf _ _).trans h
    rcases hp.2 _ _ hmul with hfa | ht
    · exact ⟨a, Finset.mem_insert_self a t, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- In a multiplicative lattice, $\mathcal{M}_{a b} = \mathcal{M}_a \cup \mathcal{M}_b$. -/
theorem maxAbove_mul (a b : L) : maxAbove (a * b) = maxAbove a ∪ maxAbove b := by
  ext m
  simp only [mem_maxAbove_iff, Set.mem_union]
  constructor
  · rintro ⟨hm, hmul⟩
    rcases hm.isPrime.2 a b hmul with ha | hb
    · exact Or.inl ⟨hm, ha⟩
    · exact Or.inr ⟨hm, hb⟩
  · rintro (⟨hm, ha⟩ | ⟨hm, hb⟩)
    · exact ⟨hm, (mul_le_left a b).trans ha⟩
    · exact ⟨hm, (mul_le_right a b).trans hb⟩

/-- In a multiplicative lattice, $\mathcal{M}_{a \wedge b} = \mathcal{M}_a \cup \mathcal{M}_b$. -/
theorem maxAbove_inf (a b : L) : maxAbove (a ⊓ b) = maxAbove a ∪ maxAbove b := by
  ext m
  simp only [mem_maxAbove_iff, Set.mem_union]
  constructor
  · rintro ⟨hm, hinf⟩
    rcases hm.isPrime.2 a b ((mul_le_inf a b).trans hinf) with ha | hb
    · exact Or.inl ⟨hm, ha⟩
    · exact Or.inr ⟨hm, hb⟩
  · rintro (⟨hm, ha⟩ | ⟨hm, hb⟩)
    · exact ⟨hm, inf_le_left.trans ha⟩
    · exact ⟨hm, inf_le_right.trans hb⟩

/-- **Manjarekar–Chavan Lemma 2.6(2)**: if $\mathcal{M}_y \subseteq \mathcal{M}_x$, then
$\mathcal{M}_{y b} \subseteq \mathcal{M}_{x b}$. -/
theorem maxAbove_mul_mono_left {x y : L} (h : maxAbove y ⊆ maxAbove x) (b : L) :
    maxAbove (y * b) ⊆ maxAbove (x * b) := by
  rw [maxAbove_mul, maxAbove_mul]
  exact Set.union_subset_union_left _ h

/-- For every $a \in L$ and $n \ge 1$, $\mathcal{M}_{a^n} = \mathcal{M}_a$. -/
theorem maxAbove_pow (a : L) {n : ℕ} (hn : 0 < n) : maxAbove (a ^ n) = maxAbove a := by
  have hsucc : ∀ k : ℕ, maxAbove (a ^ (k + 1)) = maxAbove a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, maxAbove_mul, ih, Set.union_self]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact hsucc k

/-- For every $a \in L$ and $n \ge 1$, $\mathsf{m}_{a^n} = \mathsf{m}_a$. -/
theorem basicZ_pow (a : L) {n : ℕ} (hn : 0 < n) : basicZ (a ^ n) = basicZ a := by
  rw [basicZ_def, basicZ_def, maxAbove_pow a hn]

/-- For all $a, b \in L$, $\mathsf{m}_{a b} = \mathsf{m}_a \wedge \mathsf{m}_b$. -/
theorem basicZ_mul_eq_inf (a b : L) : basicZ (a * b) = basicZ a ⊓ basicZ b := by
  rw [basicZ_def, maxAbove_mul, sInf_union, ← basicZ_def, ← basicZ_def]

/-- For all $a, b \in L$, $\mathsf{m}_{a \wedge b} = \mathsf{m}_a \wedge \mathsf{m}_b$. -/
theorem basicZ_inf_eq_inf (a b : L) : basicZ (a ⊓ b) = basicZ a ⊓ basicZ b := by
  rw [basicZ_def, maxAbove_inf, sInf_union, ← basicZ_def, ← basicZ_def]

/-- **Proposition 3.4**: if $a \in \mathcal{Z}(L)$ and $b \in L$, then
$(a : b) \in \mathcal{Z}(L)$. -/
theorem IsZElement.residual {a : L} (ha : IsZElement a) (b : L) :
    IsZElement (MultiplicativeLattice.residual a b) := by
  rw [isZElement_iff_maxAbove_subset] at ha ⊢
  intro x y hsub hy
  have hyb : y * b ≤ a := le_residual_iff.mp hy
  exact le_residual_iff.mpr (ha (maxAbove_mul_mono_left hsub b) hyb)

/-- **Corollary 3.5**: iterated residuals and meets/joins inside residuals of $z$-elements are
$z$-elements. -/
theorem IsZElement.residual_compounds {ι κ : Type*} {a : L} {aFam : κ → L} {b c : L}
    {bFam : ι → L} (ha : IsZElement a) (haFam : ∀ j, IsZElement (aFam j)) :
    IsZElement (MultiplicativeLattice.residual (MultiplicativeLattice.residual a b) c) ∧
    IsZElement (MultiplicativeLattice.residual a (b * c)) ∧
    IsZElement (MultiplicativeLattice.residual (MultiplicativeLattice.residual a c) b) ∧
    IsZElement (MultiplicativeLattice.residual (⨅ j, aFam j) b) ∧
    IsZElement (⨅ j, MultiplicativeLattice.residual (aFam j) b) ∧
    IsZElement (MultiplicativeLattice.residual a (⨆ i, bFam i)) ∧
    IsZElement (⨅ i, MultiplicativeLattice.residual a (bFam i)) :=
  ⟨(ha.residual b).residual c, ha.residual (b * c), (ha.residual c).residual b,
    (isZElement_iInf haFam).residual b, isZElement_iInf fun j ↦ (haFam j).residual b,
    ha.residual (⨆ i, bFam i), isZElement_iInf fun i ↦ ha.residual (bFam i)⟩

/-- **Corollary 3.6**: in a semisimple multiplicative lattice, the annihilator
$\mathsf{a}(b)$ of every element $b \in L$ is a $z$-element. -/
theorem isZElement_ann_of_isSemisimple (hss : IsSemisimple L) (b : L) :
    IsZElement (ann b) :=
  (isZElement_bot_of_isSemisimple hss).residual b

/-- **Proposition 3.7**: in a quasi-local $pz$-multiplicative lattice, every prime element is
maximal. -/
theorem isMaximal_of_isPrime_of_isQuasiLocal_isPZ (hql : IsQuasiLocal L) (hpz : IsPZ L)
    {p : L} (hp : IsPrime p) : IsMaximal p := by
  have hpz_p : IsZElement p := hpz p hp
  have hj_le : jacobsonRadical L ≤ p := by
    calc
      jacobsonRadical L = basicZ ⊥ := basicZ_bot.symm
      _ ≤ basicZ p := basicZ_mono bot_le
      _ = p := isZElement_iff_basicZ_eq.mp hpz_p
  have hfin : {m : L | IsMaximal m}.Finite := isQuasiLocal_iff.mp hql
  have hs_inf : hfin.toFinset.inf id = jacobsonRadical L := by
    rw [jacobsonRadical_def, Finset.inf_id_eq_sInf, hfin.coe_toFinset]
  rw [← hs_inf] at hj_le
  obtain ⟨m, hms, hmp⟩ := isPrime_exists_le_of_finset_inf_le hp hj_le
  have hm : IsMaximal m := hfin.mem_toFinset.mp hms
  rcases isMaximal_eq_or_eq_top hm hmp with rfl | htop
  · exact hm
  · exact absurd htop hp.1.ne

/-- **Theorem 3.8**: in a multiplicative lattice, for every prime element $p$, either
$p \in \mathcal{Z}(L)$ or every maximal $z$-element below $p$ is a prime $z$-element. (In fact,
every maximal $z$-element below a prime element $p$ is prime even without assuming
semisimplicity; see `isCompactZElement_or_maximal_below_isPrime` for the existence of a maximal
compact $z$-element below $p$ under semisimplicity.) -/
theorem isZElement_or_maximal_z_below_isPrime {p : L} (hp : IsPrime p) :
    IsZElement p ∨
      ∀ m : L, Maximal (fun x : L ↦ IsZElement x ∧ x ≤ p) m → IsPrime m ∧ IsZElement m := by
  by_cases hpz : IsZElement p
  · exact Or.inl hpz
  · right
    intro m hm
    refine ⟨⟨lt_top_iff_ne_top.mpr fun htop ↦ hp.1.ne (top_unique (htop ▸ hm.prop.2)),
      fun a b hab ↦ ?_⟩, hm.prop.1⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨ham, hbm⟩ := hnot
    let S₁ : Set L := {u : L | u ∈ maxAbove m ∧ a ≤ u}
    let S₂ : Set L := {u : L | u ∈ maxAbove m ∧ b ≤ u}
    let z₁ : L := sInf S₁
    let z₂ : L := sInf S₂
    have hz₁ : IsZElement z₁ := isZElement_sInf fun u hu ↦ isZElement_of_isMaximal hu.1.1
    have hz₂ : IsZElement z₂ := isZElement_sInf fun u hu ↦ isZElement_of_isMaximal hu.1.1
    have hmz₁ : m ≤ z₁ := le_sInf fun u hu ↦ hu.1.2
    have hmz₂ : m ≤ z₂ := le_sInf fun u hu ↦ hu.1.2
    have hinf_eq : z₁ ⊓ z₂ = m := by
      apply le_antisymm _ (le_inf hmz₁ hmz₂)
      rw [← isZElement_iff_basicZ_eq.mp hm.prop.1, basicZ_def]
      refine le_sInf fun u hu ↦ ?_
      rcases hu.1.isPrime.2 a b (hab.trans hu.2) with hau | hbu
      · exact inf_le_left.trans (sInf_le ⟨hu, hau⟩)
      · exact inf_le_right.trans (sInf_le ⟨hu, hbu⟩)
    have hmul_p : z₁ * z₂ ≤ p := (mul_le_inf z₁ z₂).trans (hinf_eq.le.trans hm.prop.2)
    have ha_le : a ≤ z₁ := le_sInf fun _ hu ↦ hu.2
    have hb_le : b ≤ z₂ := le_sInf fun _ hu ↦ hu.2
    rcases hp.2 z₁ z₂ hmul_p with hz₁p | hz₂p
    · have heq : m = z₁ := hm.eq_of_le ⟨hz₁, hz₁p⟩ hmz₁
      exact ham (ha_le.trans_eq heq.symm)
    · have heq : m = z₂ := hm.eq_of_le ⟨hz₂, hz₂p⟩ hmz₂
      exact hbm (hb_le.trans_eq heq.symm)

/-- Every frame viewed as a multiplicative lattice is an $szi$-multiplicative lattice. -/
theorem isSZI_ofFrame (F : Type*) [Order.Frame F] : IsSZI (OfFrame F) := by
  intro a
  exact inf_idem (basicZ a)

/-- **Theorem 3.9**: the product of any two $z$-elements of a multiplicative
lattice $L$ is a $z$-element if and only if $L$ is an $szi$-multiplicative lattice. -/
theorem mul_isZElement_iff_isSZI :
    (∀ ⦃a b : L⦄, IsZElement a → IsZElement b → IsZElement (a * b)) ↔ IsSZI L := by
  constructor
  · intro hmul a
    have hsq : IsZElement (basicZ a * basicZ a) := hmul (isZElement_basicZ a) (isZElement_basicZ a)
    have ha2 : a * a ≤ basicZ a * basicZ a := mul_le_mul (le_basicZ a) (le_basicZ a)
    have hba2 : basicZ (a * a) = basicZ a := by
      rw [← sq]
      exact basicZ_pow a (by decide)
    apply le_antisymm (mul_le_left _ _)
    exact hba2 ▸ isZElement_iff_basicZ_le.mp hsq ha2
  · intro hszi a b ha hb
    rw [isZElement_iff_basicZ_le] at ha hb ⊢
    intro x hx
    have hxa : basicZ x ≤ a := ha (hx.trans (mul_le_left a b))
    have hxb : basicZ x ≤ b := hb (hx.trans (mul_le_right a b))
    calc
      basicZ x = basicZ x * basicZ x := (hszi x).symm
      _ ≤ a * b := mul_le_mul hxa hxb

/-- **Corollary 3.10**: in an $szi$-multiplicative lattice, $z$-elements are closed under finite
products. -/
theorem finset_prod_isZElement_of_isSZI (hszi : IsSZI L) {ι : Type*} (s : Finset ι)
    {f : ι → L} (hf : ∀ i ∈ s, IsZElement (f i)) : IsZElement (s.prod f) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, one_eq_top]
    exact isZElement_top
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_isZElement_iff_isSZI.mpr hszi (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Proposition 3.11 (repaired via right adjoint $\phi_*$)**: for a multiplicative lattice
homomorphism $\phi : L \to L'$, the right adjoint
$\phi_*(j) = \bigvee \{x \in L \mid \phi(x) \le j\}$ is a $z$-element for every
$j \in \mathcal{Z}(L')$ if and only if $\phi_*(m)$ is a $z$-element for every maximal element
$m \in \mathcal{M}(L')$. (See `README.md#formalization-notes` for why the unquantified
set-preimage formulation in the paper fails.) -/
theorem rightAdjoint_isZElement_iff {L' : Type*}
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']
    (φ : QuantaleHom L L') :
    (∀ j : L', IsZElement j → IsZElement (φ.rightAdjoint j)) ↔
      (∀ m : L', IsMaximal m → IsZElement (φ.rightAdjoint m)) := by
  constructor
  · intro h m hm
    exact h m (isZElement_of_isMaximal hm)
  · intro h j hj
    have hj_eq : j = sInf (maxAbove j) := (isZElement_iff_basicZ_eq.mp hj).symm
    have hinf : φ.rightAdjoint j = sInf (φ.rightAdjoint '' maxAbove j) := by
      conv_lhs => rw [hj_eq]
      exact φ.galoisConnection_rightAdjoint.u_sInf_eq_sInf_image
    rw [hinf]
    refine isZElement_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    exact h m hm.1

/-- **Proposition 3.12 (repaired)**: for a multiplicative lattice homomorphism $\phi : L \to L'$
and any family $\{a_i\}_{i \in I} \subseteq L'$ with $\bigwedge_{i \in I} a_i = \bot$, if
$\phi_*(a_i) \in \mathcal{Z}(L)$ for every $i \in I$, then $\phi_*(\bot) \in \mathcal{Z}(L)$
(equivalently, the largest element of the kernel $\phi^{-1}(\bot)$ is a $z$-element). -/
theorem rightAdjoint_bot_isZElement_of_iInf_eq_bot {L' ι : Type*}
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']
    (φ : QuantaleHom L L') {a : ι → L'} (ha : ⨅ i, a i = ⊥)
    (hz : ∀ i, IsZElement (φ.rightAdjoint (a i))) :
    IsZElement (φ.rightAdjoint ⊥) := by
  rw [← ha, φ.galoisConnection_rightAdjoint.u_iInf]
  exact isZElement_iInf hz

end MultiplicativeZElements

section CompactlyGeneratedZElements

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [IsCompactlyGeneratedMul L]

omit [IsCompactlyGeneratedMul L] in
private theorem exists_isPrime_ge_and_disjoint_of_mul_closed
    {a : L} {S : Set L} (hSne : S.Nonempty) (hSc : ∀ s ∈ S, IsCompactElement s)
    (hSmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (hSa : ∀ s ∈ S, ¬ s ≤ a) :
    ∃ p : L, IsPrime p ∧ a ≤ p ∧ ∀ s ∈ S, ¬ s ≤ p := by
  let Ω : Set L := {x : L | a ≤ x ∧ ∀ s ∈ S, ¬ s ≤ x}
  have hchain : ∀ c ⊆ Ω, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ Ω, ∀ z ∈ c, z ≤ ub := by
    intro c hcΩ hch y hy
    refine ⟨sSup c, ⟨(hcΩ hy).1.trans (le_sSup hy), ?_⟩, fun z hz ↦ le_sSup hz⟩
    intro s hs hle
    obtain ⟨x, hx, hsx⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le s).mp (hSc s hs) c ⟨y, hy⟩ hch.directedOn hle
    exact (hcΩ hx).2 s hs hsx
  obtain ⟨p, hap, hmax⟩ := zorn_le_nonempty₀ Ω hchain a ⟨le_rfl, hSa⟩
  refine ⟨p, ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun x y hxy ↦ ?_⟩, hap, hmax.prop.2⟩
  · obtain ⟨s, hs⟩ := hSne
    exact hmax.prop.2 s hs (htop ▸ le_top)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hxp, hyp⟩ := hnot
    have hx_ex : ∃ s ∈ S, s ≤ p ⊔ x := by
      by_contra h; push Not at h
      exact hxp (le_sup_right.trans
        (hmax.eq_of_le ⟨hap.trans le_sup_left, h⟩ le_sup_left).symm.le)
    have hy_ex : ∃ t ∈ S, t ≤ p ⊔ y := by
      by_contra h; push Not at h
      exact hyp (le_sup_right.trans
        (hmax.eq_of_le ⟨hap.trans le_sup_left, h⟩ le_sup_left).symm.le)
    obtain ⟨s, hsS, hsle⟩ := hx_ex
    obtain ⟨t, htS, htle⟩ := hy_ex
    have hst : s * t ≤ p := by
      calc
        s * t ≤ (p ⊔ x) * (p ⊔ y) := mul_le_mul hsle htle
        _ = (p ⊔ x) * p ⊔ (p ⊔ x) * y := Quantale.mul_sup_distrib
        _ = (p * p ⊔ x * p) ⊔ (p * y ⊔ x * y) := by
          rw [Quantale.sup_mul_distrib, Quantale.sup_mul_distrib]
        _ ≤ p := sup_le (sup_le (mul_le_left p p) (mul_le_right x p))
          (sup_le (mul_le_left p y) hxy)
    exact hmax.prop.2 (s * t) (hSmul s hsS t htS) hst

/-- **Lemma 3.2(6) / Manjarekar–Chavan Lemma 3.4 (for compact $z$-elements)**:
if $p$ is a minimal prime element above a compact $z$-element $x$, then $p$ is a compact
$z$-element (i.e. $b \le p$ compact $\implies \mathsf{m}_b \le p$). Note: under the paper's
stronger $z$-element definition $\mathsf{m}_x = x$, a minimal prime over a $z$-element need not
satisfy $\mathsf{m}_p = p$ (counterexample in `Errata.lean` using `Ideal ConvRatSeq`). -/
theorem isCompactZElement_of_isMinimalPrimeOver {x p : L} (hx : IsCompactZElement x)
    (hp : IsMinimalPrimeOver x p) : IsCompactZElement p := by
  rw [isCompactZElement_iff_forall_compact_basicZ_le] at hx ⊢
  intro b hb hbp
  rw [le_iff_forall_isCompactElement]
  intro a ha hab
  by_contra hap
  let T : Set L := {t : L | IsCompactElement t ∧ ¬ t ≤ p}
  have htop_T : (⊤ : L) ∈ T := ⟨IsCompactlyGeneratedMul.isCompactElement_top, fun h ↦
    hp.1.1.ne (top_unique h)⟩
  have hTmul : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ * t₂ ∈ T := by
    rintro t₁ ⟨hc₁, hn₁⟩ t₂ ⟨hc₂, hn₂⟩
    exact ⟨IsCompactlyGeneratedMul.isCompactElement_mul hc₁ hc₂, fun h ↦
      (hp.1.2 t₁ t₂ h).elim hn₁ hn₂⟩
  let S : Set L := {u : L | ∃ t ∈ T, ∃ n : ℕ, u = t * b ^ n}
  have hSne : S.Nonempty := ⟨⊤, ⊤, htop_T, 0, by simp⟩
  have hSc : ∀ u ∈ S, IsCompactElement u := by
    rintro _ ⟨t, ⟨hct, _⟩, n, rfl⟩
    exact IsCompactlyGeneratedMul.isCompactElement_mul hct (isCompactElement_pow hb n)
  have hSmul : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ * u₂ ∈ S := by
    rintro _ ⟨t₁, ht₁, m, rfl⟩ _ ⟨t₂, ht₂, n, rfl⟩
    refine ⟨t₁ * t₂, hTmul t₁ ht₁ t₂ ht₂, m + n, ?_⟩
    rw [pow_add]
    ac_rfl
  have hex : ∃ u ∈ S, u ≤ x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨q, hq, hxq, hdisj⟩ := exists_isPrime_ge_and_disjoint_of_mul_closed hSne hSc hSmul hnot
    have hqp : q ≤ p := by
      rw [le_iff_forall_isCompactElement]
      intro t hct htq
      by_contra htp
      exact hdisj t ⟨t, ⟨hct, htp⟩, 0, by simp⟩ htq
    have hqp_eq : q = p := hp.2.2 q hq hxq hqp
    exact hdisj b ⟨⊤, htop_T, 1, by simp⟩ (hqp_eq ▸ hbp)
  obtain ⟨_, ⟨t, ⟨hct, htp⟩, n, rfl⟩, htbx⟩ := hex
  have htb_compact : IsCompactElement (t * b ^ n) :=
    IsCompactlyGeneratedMul.isCompactElement_mul hct (isCompactElement_pow hb n)
  have hta_le_basic : t * a ≤ basicZ (t * b ^ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, one_eq_top, mul_top] at htbx ⊢
      exact (mul_le_left t a).trans (le_basicZ t)
    · rw [basicZ_mul_eq_inf, basicZ_pow b hn]
      exact le_inf ((mul_le_left t a).trans (le_basicZ t)) ((mul_le_right t a).trans hab)
  have hta_le_p : t * a ≤ p :=
    (hta_le_basic.trans (hx htb_compact htbx)).trans hp.2.1
  exact (hp.1.2 t a hta_le_p).elim htp hap

/-- **Theorem 3.8 (repaired for compact $z$-elements)**: in a semisimple multiplicative lattice,
if $p$ is prime, then either $p$ is a compact $z$-element or there exists a maximal compact
$z$-element below $p$, and every maximal compact $z$-element below $p$ is a prime compact
$z$-element. (Under the paper's stronger $z$-element definition $\mathsf{m}_x = x$, the
Zorn-lemma existence step of Theorem 3.8 fails on `Ideal ConvRatSeq`; see
`README.md#formalization-notes` and `Errata.lean`.) -/
theorem isCompactZElement_or_maximal_below_isPrime (hss : IsSemisimple L) {p : L} (hp : IsPrime p) :
    IsCompactZElement p ∨
      ((∃ m : L, Maximal (fun x : L ↦ IsCompactZElement x ∧ x ≤ p) m) ∧
        ∀ m : L, Maximal (fun x : L ↦ IsCompactZElement x ∧ x ≤ p) m →
          IsPrime m ∧ IsCompactZElement m) := by
  by_cases hpz : IsCompactZElement p
  · exact Or.inl hpz
  · right
    have hmax_isPrime : ∀ m : L, Maximal (fun x : L ↦ IsCompactZElement x ∧ x ≤ p) m →
        IsPrime m ∧ IsCompactZElement m := by
      intro m hm
      obtain ⟨q, hqmin, hqp⟩ := exists_isMinimalPrimeOver_le hp hm.prop.2
      have hqz : IsCompactZElement q := isCompactZElement_of_isMinimalPrimeOver hm.prop.1 hqmin
      have hmq : m = q := hm.eq_of_le ⟨hqz, hqp⟩ hqmin.2.1
      exact ⟨hmq ▸ hqmin.1, hm.prop.1⟩
    refine ⟨?_, hmax_isPrime⟩
    let S : Set L := {x : L | IsCompactZElement x ∧ x ≤ p}
    have hbot : (⊥ : L) ∈ S := ⟨(isZElement_bot_of_isSemisimple hss).isCompactZElement, bot_le⟩
    have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
      intro c hcS hch y hy
      refine ⟨sSup c, ⟨isCompactZElement_sSup_directed ⟨y, hy⟩ hch.directedOn
        fun z hz ↦ (hcS hz).1, sSup_le fun z hz ↦ (hcS hz).2⟩, fun z hz ↦ le_sSup hz⟩
    obtain ⟨m, _, hmax⟩ := zorn_le_nonempty₀ S hchain ⊥ hbot
    exact ⟨m, hmax⟩

/-- **Theorem 3.13**: every element of a regular multiplicative lattice is a
strong $z$-element. -/
theorem isStrongZElement_of_isRegular (hreg : IsRegular L) (a : L) : IsStrongZElement a :=
  ⟨maxAbove a, fun _ hm ↦ hm.1, eq_sInf_isMaximal_of_isRegular hreg a⟩

end CompactlyGeneratedZElements

end Papers.arxiv_2405_11670
