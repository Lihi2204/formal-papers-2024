module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On $z$-ideals and
   $z$-closure operations of semirings, I", arXiv:2410.09052, https://arxiv.org/abs/2410.09052.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.ZIdeal
public import Papers.arxiv_2410_09052.Preliminaries

import Mathlib.Topology.NoetherianSpace

/-!
# $z$-Irreducible, $z$-Strongly Irreducible Ideals, and $z$-Noetherian Semirings

This module formalizes the second part of Section `\label{sczi}` of Amartya Goswami's
*"On $z$-ideals and $z$-closure operations of semirings, I"* (`arXiv:2410.09052`), developing:

1. **Irreducible, strongly irreducible, $z$-irreducible, and $z$-strongly irreducible ideals**:
   defines `IsIrreducible`, `IsStronglyIrreducible`, `IsZIrreducible`, and
   `IsZStronglyIrreducible` (including the improper ideal `⊤`, together with the proper-ideal
   bridge `isZStronglyIrreducible_iff_idealIsZStronglyIrreducible_of_ne_top`), proves basic
   implications from prime and $z$-prime ideals, establishes the $z$-closure equivalences, and
   proves the repaired elementwise characterization via $z$-closures of principal ideals.
2. **Intersection decompositions, $z$-prime equivalence, and minimal $z$-strongly irreducible
   ideals**: proves Krull-type separation by $z$-irreducible ideals
   (`exists_le_isZIrreducible_notMem`), intersection representation of proper $z$-ideals
   (`sInf_isZIrreducible_eq`), the unconditional equivalence between $z$-prime ideals and
   $z$-semiprime $z$-strongly irreducible ideals
   (`isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible`), existence of minimal $z$-strongly
   irreducible ideals above proper $z$-ideals (`exists_minimal_isZStronglyIrreducible_le`), and the
   total-ordering criterion on $\mathrm{Id}_z(S)$
   (`forall_isZIdeal_isZStronglyIrreducible_iff_linear`).
3. **Arithmetical semirings and $z$-ideals**: proves equivalence of $z$-irreducibility and
   $z$-strong irreducibility in arithmetical semirings, the repaired converse criterion for
   arithmeticality, intersection representation of all $z$-ideals by $z$-strongly irreducible
   ideals in arithmetical semirings, and the criterion for every ideal of an arithmetical
   semiring to be a $z$-ideal.
4. **$z$-Noetherian semirings**: defines `IsZNoetherian` via well-foundedness of strict reverse
   inclusion on $z$-ideals (with ascending-chain stabilization equivalence), and proves finite
   $z$-irreducible intersection decomposition (`exists_finset_isZIrreducible_inf_of_isZNoetherian`)
   and finiteness of minimal $z$-prime ideals (`finite_minimal_isZPrime_of_isZNoetherian`).

## Main declarations

- `IsIrreducible`, `isIrreducible_def`, `isIrreducible_iff`, `isIrreducible_top`.
- `IsStronglyIrreducible`, `isStronglyIrreducible_def`, `isStronglyIrreducible_iff`,
  `isStronglyIrreducible_isIrreducible`, `isPrime_isStronglyIrreducible`,
  `isStronglyIrreducible_top`.
- `IsZIrreducible`, `isZIrreducible_def`, `isZIrreducible_iff`, `IsZIrreducible.isZIdeal`,
  `isZIrreducible_top`.
- `IsZStronglyIrreducible`, `isZStronglyIrreducible_def`, `isZStronglyIrreducible_iff`,
  `IsZStronglyIrreducible.isZIdeal`, `isZStronglyIrreducible_isZIrreducible`,
  `isZPrime_isZStronglyIrreducible`, `isZStronglyIrreducible_top`,
  `isZStronglyIrreducible_iff_idealIsZStronglyIrreducible_of_ne_top`.
- `isZIrreducible_iff_isIrreducible_and_isZIdeal`,
  `isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal`.
- `isZStronglyIrreducible_iff_zClosure_span_inf`,
  `isZStronglyIrreducible_iff_isZIdeal_and_zClosure_span_inf`.
- `exists_le_isZIrreducible_notMem`, `sInf_isZIrreducible_eq`.
- `isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible`,
  `isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible_of_isBZISemiring`.
- `exists_minimal_isZStronglyIrreducible_le`, `forall_isZIdeal_isZStronglyIrreducible_iff_linear`.
- `isZIrreducible_iff_isZStronglyIrreducible_of_isArithmetical`,
  `isArithmetical_of_forall_isZIrreducible_isZStronglyIrreducible`,
  `sInf_isZStronglyIrreducible_eq_of_isArithmetical`,
  `forall_isStronglyIrreducible_isZIdeal_iff_forall_isZIdeal`.
- `IsZNoetherian`, `isZNoetherian_def`, `isZNoetherian_iff`,
  `isZNoetherian_iff_monotone_stabilizes`, `exists_finset_isZIrreducible_inf_of_isZNoetherian`,
  `finite_minimal_isZPrime_of_isZNoetherian`.

## Source correspondence

- Section `\label{sczi}` (Part 2) of Amartya Goswami, *"On $z$-ideals and $z$-closure operations
  of semirings, I"*, `arXiv:2410.09052`:
  - Definition `\label{isirr}`: `IsIrreducible`, `IsStronglyIrreducible`, `IsZIrreducible`,
    `IsZStronglyIrreducible`, `isZStronglyIrreducible_isZIrreducible`,
    `isZPrime_isZStronglyIrreducible`.
  - Proposition `\label{eqsi}`: `isZIrreducible_iff_isIrreducible_and_isZIdeal`,
    `isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal`.
  - Proposition `\label{abi}` (repaired): `isZStronglyIrreducible_iff_zClosure_span_inf`,
    `isZStronglyIrreducible_iff_isZIdeal_and_zClosure_span_inf`.
  - Lemma `\label{lir}`: `exists_le_isZIrreducible_notMem`.
  - Proposition `\label{rpir}`: `sInf_isZIrreducible_eq`.
  - Proposition `\label{vpss}`: `isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible`,
    `isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible_of_isBZISemiring`.
  - Minimal $z$-strongly irreducible containment: `exists_minimal_isZStronglyIrreducible_le`.
  - Linear order characterization of $\mathrm{Id}_z(S)$:
    `forall_isZIdeal_isZStronglyIrreducible_iff_linear`.
  - Theorem `\label{pcas}` (forward and repaired converse):
    `isZIrreducible_iff_isZStronglyIrreducible_of_isArithmetical`,
    `isArithmetical_of_forall_isZIrreducible_isZStronglyIrreducible`.
  - Intersection representation in arithmetical semirings:
    `sInf_isZStronglyIrreducible_eq_of_isArithmetical`.
  - Characterization of when all ideals of an arithmetical semiring are $z$-ideals:
    `forall_isStronglyIrreducible_isZIdeal_iff_forall_isZIdeal`.
  - Definition `\label{znsr}`: `IsZNoetherian`, `isZNoetherian_def`, `isZNoetherian_iff`,
    `isZNoetherian_iff_monotone_stabilizes`.
  - Proposition `\label{nssi}`: `exists_finset_isZIrreducible_inf_of_isZNoetherian`.
  - Proposition `\label{wnknp}`: `finite_minimal_isZPrime_of_isZNoetherian`.

## Formalization Notes

1. **Proposition `\label{abi}` (`arXiv:2410.09052v1`)**: The source states that an arbitrary ideal
   $\mathfrak{a}$ of $S$ is $z$-strongly irreducible if and only if
   $\mathrm{c}\ell_z(\langle x \rangle) \cap \mathrm{c}\ell_z(\langle y \rangle) \subseteq
   \mathfrak{a}$ implies $x \in \mathfrak{a}$ or $y \in \mathfrak{a}$ for all $x, y \in S$.
   Without assuming that $\mathfrak{a}$ is a $z$-ideal, the converse fails: in $S = \mathbb{Z}$,
   the ideal $\mathfrak{a} = 4\mathbb{Z}$ satisfies the elementwise condition (since
   $\mathrm{c}\ell_z(\langle x \rangle)$ is radical for every $x$, so any nonzero $x = 2^a u$ and
   $y = 2^b v$ with $u, v$ odd satisfy
   $2uv \in \mathrm{c}\ell_z(\langle x \rangle) \cap \mathrm{c}\ell_z(\langle y \rangle)
   \setminus 4\mathbb{Z}$), yet $4\mathbb{Z}$ is not a $z$-ideal and therefore not $z$-strongly
   irreducible (`not_isZStronglyIrreducible_span_four_int`). We formalize the repaired statements
   assuming or conjoining `I.IsZIdeal` (`isZStronglyIrreducible_iff_zClosure_span_inf` and
   `isZStronglyIrreducible_iff_isZIdeal_and_zClosure_span_inf`).
2. **Theorem `\label{pcas}` converse (`arXiv:2410.09052v1`)**: The converse asserts that if
   (every) $z$-irreducible ideal of $S$ is $z$-strongly irreducible, then $S$ is arithmetical.
   This fails even when every $z$-ideal of $S$ is $z$-strongly irreducible: in the local
   commutative ring $S = \mathbb{Q}[X, Y]/(X^2, XY, Y^2)$ (constructed directly on
   $\mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}$ in
   `exists_not_isArithmetical_forall_isZIrreducible_isZStronglyIrreducible`), the unique maximal
   ideal $\mathfrak{m} = (X, Y)$ and $S$ itself are the only $z$-ideals of $S$, so every $z$-ideal
   (hence every $z$-irreducible ideal) is $z$-strongly irreducible, yet
   $(X + Y) \cap ((X) + (Y)) = (X + Y) \neq 0 = ((X + Y) \cap (X)) + ((X + Y) \cap (Y))$, so
   $S$ is not arithmetical. We formalize the repaired converse assuming in addition that every
   irreducible ideal of $S$ is a $z$-ideal
   (`isArithmetical_of_forall_isZIrreducible_isZStronglyIrreducible`).
-/

@[expose] public section

namespace Papers.arxiv_2410_09052

/-! ### 1. Irreducible and Strongly Irreducible $z$-Ideals -/

section Definitions

variable {S : Type*} [CommSemiring S]

/-- An ideal $I$ of a commutative semiring $S$ is *irreducible* if $A \cap B = I$ implies
$A = I$ or $B = I$ for all ideals $A, B \in \mathrm{Id}(S)$. -/
def IsIrreducible (I : Ideal S) : Prop :=
  ∀ A B : Ideal S, A ⊓ B = I → A = I ∨ B = I

/-- Definitional unfolding of `IsIrreducible`. -/
theorem isIrreducible_def (I : Ideal S) :
    IsIrreducible I = ∀ A B : Ideal S, A ⊓ B = I → A = I ∨ B = I :=
  rfl

/-- Characterization of `IsIrreducible I` via binary ideal intersections. -/
@[simp, grind =]
theorem isIrreducible_iff {I : Ideal S} :
    IsIrreducible I ↔ ∀ A B : Ideal S, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- The improper ideal `⊤` is irreducible. -/
theorem isIrreducible_top : IsIrreducible (⊤ : Ideal S) := by
  intro A B hAB
  rw [inf_eq_top_iff] at hAB
  exact Or.inl hAB.1

/-- An ideal $I$ of a commutative semiring $S$ is *strongly irreducible* if
$A \cap B \subseteq I$ implies $A \subseteq I$ or $B \subseteq I$ for all ideals
$A, B \in \mathrm{Id}(S)$. -/
def IsStronglyIrreducible (I : Ideal S) : Prop :=
  ∀ A B : Ideal S, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I

/-- Definitional unfolding of `IsStronglyIrreducible`. -/
theorem isStronglyIrreducible_def (I : Ideal S) :
    IsStronglyIrreducible I = ∀ A B : Ideal S, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  rfl

/-- Characterization of `IsStronglyIrreducible I` via binary ideal intersections. -/
@[simp, grind =]
theorem isStronglyIrreducible_iff {I : Ideal S} :
    IsStronglyIrreducible I ↔ ∀ A B : Ideal S, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Every strongly irreducible ideal of a commutative semiring is irreducible. -/
theorem isStronglyIrreducible_isIrreducible {I : Ideal S} (hI : IsStronglyIrreducible I) :
    IsIrreducible I := by
  intro A B hAB
  rcases hI A B hAB.le with hAI | hBI
  · exact Or.inl (le_antisymm hAI (hAB ▸ inf_le_left))
  · exact Or.inr (le_antisymm hBI (hAB ▸ inf_le_right))

/-- Every prime ideal of a commutative semiring is strongly irreducible. -/
theorem isPrime_isStronglyIrreducible {P : Ideal S} (hP : P.IsPrime) :
    IsStronglyIrreducible P :=
  fun _ _ hAB ↦ hP.inf_le.mp hAB

/-- The improper ideal `⊤` is strongly irreducible. -/
theorem isStronglyIrreducible_top : IsStronglyIrreducible (⊤ : Ideal S) :=
  fun _ _ _ ↦ Or.inl le_top

/-- A $z$-ideal $I$ of a commutative semiring $S$ is *$z$-irreducible* if $A \cap B = I$ implies
$A = I$ or $B = I$ for all $z$-ideals $A, B \in \mathrm{Id}_z(S)$. -/
def IsZIrreducible (I : Ideal S) : Prop :=
  I.IsZIdeal ∧ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ⊓ B = I → A = I ∨ B = I

/-- Definitional unfolding of `IsZIrreducible`. -/
theorem isZIrreducible_def (I : Ideal S) :
    IsZIrreducible I =
      (I.IsZIdeal ∧ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ⊓ B = I → A = I ∨ B = I) :=
  rfl

/-- Characterization of `IsZIrreducible I`. -/
@[simp, grind =]
theorem isZIrreducible_iff {I : Ideal S} :
    IsZIrreducible I ↔
      I.IsZIdeal ∧ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Every $z$-irreducible ideal is a $z$-ideal. -/
theorem IsZIrreducible.isZIdeal {I : Ideal S} (hI : IsZIrreducible I) : I.IsZIdeal :=
  hI.1

/-- The improper ideal `⊤` is $z$-irreducible. -/
theorem isZIrreducible_top : IsZIrreducible (⊤ : Ideal S) :=
  ⟨Ideal.IsZIdeal.top, fun _ _ _ _ hAB ↦ Or.inl (inf_eq_top_iff.mp hAB).1⟩

/-- A $z$-ideal $I$ of a commutative semiring $S$ is *$z$-strongly irreducible* if
$A \cap B \subseteq I$ implies $A \subseteq I$ or $B \subseteq I$ for all $z$-ideals
$A, B \in \mathrm{Id}_z(S)$. -/
def IsZStronglyIrreducible (I : Ideal S) : Prop :=
  I.IsZIdeal ∧ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I

/-- Definitional unfolding of `IsZStronglyIrreducible`. -/
theorem isZStronglyIrreducible_def (I : Ideal S) :
    IsZStronglyIrreducible I =
      (I.IsZIdeal ∧ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I) :=
  rfl

/-- Characterization of `IsZStronglyIrreducible I`. -/
@[simp, grind =]
theorem isZStronglyIrreducible_iff {I : Ideal S} :
    IsZStronglyIrreducible I ↔
      I.IsZIdeal ∧ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Every $z$-strongly irreducible ideal is a $z$-ideal. -/
theorem IsZStronglyIrreducible.isZIdeal {I : Ideal S} (hI : IsZStronglyIrreducible I) :
    I.IsZIdeal :=
  hI.1

/-- Every $z$-strongly irreducible ideal is $z$-irreducible. -/
theorem isZStronglyIrreducible_isZIrreducible {I : Ideal S} (hI : IsZStronglyIrreducible I) :
    IsZIrreducible I := by
  refine ⟨hI.1, fun A B hA hB hAB ↦ ?_⟩
  rcases hI.2 A B hA hB hAB.le with hAI | hBI
  · exact Or.inl (le_antisymm hAI (hAB ▸ inf_le_left))
  · exact Or.inr (le_antisymm hBI (hAB ▸ inf_le_right))

/-- Every $z$-prime ideal is $z$-strongly irreducible. -/
theorem isZPrime_isZStronglyIrreducible {P : Ideal S} (hP : P.IsZPrime) :
    IsZStronglyIrreducible P :=
  ⟨hP.isZIdeal, fun _ _ hA hB hAB ↦ hP.mul_le hA hB (Ideal.mul_le_inf.trans hAB)⟩

/-- The improper ideal `⊤` is $z$-strongly irreducible. -/
theorem isZStronglyIrreducible_top : IsZStronglyIrreducible (⊤ : Ideal S) :=
  ⟨Ideal.IsZIdeal.top, fun _ _ _ _ _ ↦ Or.inl le_top⟩

/-- For a proper ideal `I ≠ ⊤`, `IsZStronglyIrreducible I` coincides with
`Ideal.IsZStronglyIrreducible I`. -/
theorem isZStronglyIrreducible_iff_idealIsZStronglyIrreducible_of_ne_top {I : Ideal S}
    (hI : I ≠ ⊤) :
    IsZStronglyIrreducible I ↔ I.IsZStronglyIrreducible := by
  rw [isZStronglyIrreducible_iff, Ideal.isZStronglyIrreducible_iff]
  exact ⟨fun ⟨hZ, h⟩ ↦ ⟨hZ, hI, fun _ _ hA hB hAB ↦ h _ _ hA hB hAB⟩,
    fun ⟨hZ, _, h⟩ ↦ ⟨hZ, fun _ _ hA hB hAB ↦ h hA hB hAB⟩⟩

end Definitions

/-! ### 2. Closure Equivalences and Elementwise Characterization -/

section ClosureEquivalences

variable {S : Type*} [CommSemiring S]

/-- An ideal $I$ of a commutative semiring $S$ is $z$-irreducible if and only if $I$ is
irreducible and a $z$-ideal of $S$. -/
theorem isZIrreducible_iff_isIrreducible_and_isZIdeal {I : Ideal S} :
    IsZIrreducible I ↔ IsIrreducible I ∧ I.IsZIdeal := by
  refine ⟨fun ⟨hZ, h⟩ ↦ ⟨fun A B hAB ↦ ?_, hZ⟩,
    fun ⟨hIrr, hZ⟩ ↦ ⟨hZ, fun A B _ _ hAB ↦ hIrr A B hAB⟩⟩
  have hcl : A.zClosure ⊓ B.zClosure = I := by
    rw [← Ideal.zClosure_inf, hAB, hZ.zClosure_eq]
  rcases h A.zClosure B.zClosure (Ideal.zClosure_isZIdeal A) (Ideal.zClosure_isZIdeal B) hcl with
    hA | hB
  · exact Or.inl (le_antisymm ((Ideal.le_zClosure A).trans hA.le) (hAB ▸ inf_le_left))
  · exact Or.inr (le_antisymm ((Ideal.le_zClosure B).trans hB.le) (hAB ▸ inf_le_right))

/-- An ideal $I$ of a commutative semiring $S$ is $z$-strongly irreducible if and only if $I$ is
strongly irreducible and a $z$-ideal of $S$. -/
theorem isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal {I : Ideal S} :
    IsZStronglyIrreducible I ↔ IsStronglyIrreducible I ∧ I.IsZIdeal := by
  refine ⟨fun ⟨hZ, h⟩ ↦ ⟨fun A B hAB ↦ ?_, hZ⟩,
    fun ⟨hSI, hZ⟩ ↦ ⟨hZ, fun A B _ _ hAB ↦ hSI A B hAB⟩⟩
  have hcl : A.zClosure ⊓ B.zClosure ≤ I := by
    rw [← Ideal.zClosure_inf]
    exact (Ideal.zClosure_le_iff hZ).mpr hAB
  rcases h A.zClosure B.zClosure (Ideal.zClosure_isZIdeal A) (Ideal.zClosure_isZIdeal B) hcl with
    hA | hB
  · exact Or.inl ((Ideal.le_zClosure A).trans hA)
  · exact Or.inr ((Ideal.le_zClosure B).trans hB)

/-- Elementwise characterization of $z$-strong irreducibility for a $z$-ideal $I$: $I$ is
$z$-strongly irreducible if and only if $\mathrm{c}\ell_z(\langle x \rangle) \cap
\mathrm{c}\ell_z(\langle y \rangle) \subseteq I$ implies $x \in I$ or $y \in I$ for all
$x, y \in S$. -/
theorem isZStronglyIrreducible_iff_zClosure_span_inf {I : Ideal S} (hI : I.IsZIdeal) :
    IsZStronglyIrreducible I ↔
      ∀ x y : S, (Ideal.span {x}).zClosure ⊓ (Ideal.span {y}).zClosure ≤ I → x ∈ I ∨ y ∈ I := by
  refine ⟨fun hSI x y hxy ↦ ?_, fun h ↦ ⟨hI, fun A B hA hB hAB ↦ ?_⟩⟩
  · rcases hSI.2 _ _ (Ideal.zClosure_isZIdeal _) (Ideal.zClosure_isZIdeal _) hxy with hx | hy
    · exact Or.inl (hx (Ideal.le_zClosure _ (Ideal.subset_span rfl)))
    · exact Or.inr (hy (Ideal.le_zClosure _ (Ideal.subset_span rfl)))
  · by_contra! hnot
    rw [IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨⟨x, hxA, hxI⟩, ⟨y, hyB, hyI⟩⟩
    have hxcl : (Ideal.span {x}).zClosure ≤ A :=
      (Ideal.zClosure_le_iff hA).mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxA))
    have hycl : (Ideal.span {y}).zClosure ≤ B :=
      (Ideal.zClosure_le_iff hB).mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyB))
    rcases h x y ((inf_le_inf hxcl hycl).trans hAB) with hx | hy
    · exact hxI hx
    · exact hyI hy

/-- Unconditional elementwise characterization of $z$-strong irreducibility: an ideal $I$ of a
commutative semiring $S$ is $z$-strongly irreducible if and only if $I$ is a $z$-ideal and
$\mathrm{c}\ell_z(\langle x \rangle) \cap \mathrm{c}\ell_z(\langle y \rangle) \subseteq I$
implies $x \in I$ or $y \in I$ for all $x, y \in S$. -/
theorem isZStronglyIrreducible_iff_isZIdeal_and_zClosure_span_inf {I : Ideal S} :
    IsZStronglyIrreducible I ↔
      I.IsZIdeal ∧
        ∀ x y : S, (Ideal.span {x}).zClosure ⊓ (Ideal.span {y}).zClosure ≤ I → x ∈ I ∨ y ∈ I :=
  ⟨fun h ↦ ⟨h.isZIdeal, (isZStronglyIrreducible_iff_zClosure_span_inf h.isZIdeal).mp h⟩,
    fun ⟨hI, h⟩ ↦ (isZStronglyIrreducible_iff_zClosure_span_inf hI).mpr h⟩

private lemma exists_two_pow_mul_odd {n : ℕ} (hn : n ≠ 0) :
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | hodd
    · have hr0 : r ≠ 0 := by omega
      have hrlt : r < n := by omega
      obtain ⟨k, m, hm, hreq⟩ := ih r hrlt hr0
      refine ⟨k + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← hreq]
      omega
    · exact ⟨0, n, hodd, by simp⟩

/-- Counterexample showing that the $z$-ideal hypothesis is essential in the elementwise
characterization of $z$-strong irreducibility: in $\mathbb{Z}$, the ideal $\langle 4 \rangle$
satisfies the principal $z$-closure intersection condition yet is not $z$-strongly irreducible. -/
theorem not_isZStronglyIrreducible_span_four_int :
    (∀ x y : ℤ,
      (Ideal.span {x}).zClosure ⊓ (Ideal.span {y}).zClosure ≤ Ideal.span {(4 : ℤ)} →
      x ∈ Ideal.span {(4 : ℤ)} ∨ y ∈ Ideal.span {(4 : ℤ)}) ∧
    ¬ IsZStronglyIrreducible (Ideal.span {(4 : ℤ)}) := by
  refine ⟨fun x y hxy ↦ ?_, fun h ↦ Int.not_isZIdeal_span_four h.isZIdeal⟩
  by_cases hx0 : x = 0
  · subst hx0
    exact Or.inl (Ideal.zero_mem _)
  by_cases hy0 : y = 0
  · subst hy0
    exact Or.inr (Ideal.zero_mem _)
  exfalso
  obtain ⟨a, u, hu, hxa⟩ := exists_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hx0)
  obtain ⟨b, v, hv, hyb⟩ := exists_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hy0)
  set z : ℤ := 2 * (u : ℤ) * (v : ℤ)
  have hzx : z ∈ (Ideal.span {x}).zClosure := by
    have hdvd : x ∣ z ^ (a + 1) := by
      refine dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) ?_
      rw [hxa]
      refine ⟨2 * (u : ℤ) ^ a * (v : ℤ) ^ (a + 1), ?_⟩
      push_cast
      ring
    exact (Ideal.zClosure_isZIdeal _).isRadical
      ⟨a + 1, Ideal.le_zClosure _ (Ideal.mem_span_singleton.mpr hdvd)⟩
  have hzy : z ∈ (Ideal.span {y}).zClosure := by
    have hdvd : y ∣ z ^ (b + 1) := by
      refine dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) ?_
      rw [hyb]
      refine ⟨2 * (u : ℤ) ^ (b + 1) * (v : ℤ) ^ b, ?_⟩
      push_cast
      ring
    exact (Ideal.zClosure_isZIdeal _).isRadical
      ⟨b + 1, Ideal.le_zClosure _ (Ideal.mem_span_singleton.mpr hdvd)⟩
  have hz4 : (4 : ℤ) ∣ z := Ideal.mem_span_singleton.mp (hxy ⟨hzx, hzy⟩)
  have hz4_nat : 4 ∣ 2 * u * v := by
    have hz4' : ((4 : ℕ) : ℤ) ∣ ((2 * u * v : ℕ) : ℤ) := by
      simpa [z, mul_assoc] using hz4
    exact Int.ofNat_dvd.mp hz4'
  rcases hz4_nat with ⟨k, hk⟩
  have huv_even : u * v = 2 * k := by linarith
  obtain ⟨m, hm⟩ := hu.mul hv
  omega

end ClosureEquivalences

/-! ### 3. Intersection Decompositions, $z$-Primes, and Minimal $z$-Strongly Irreducible Ideals -/

section DecompositionsAndMinimal

variable {S : Type*} [CommSemiring S]

/-- For any proper $z$-ideal $A$ of a commutative semiring $S$ and any element $x \notin A$, there
exists a $z$-irreducible ideal $B$ of $S$ containing $A$ with $x \notin B$. -/
theorem exists_le_isZIrreducible_notMem {A : Ideal S} {x : S}
    (hA : A.IsZIdeal) (hAne : A ≠ ⊤) (hx : x ∉ A) :
    ∃ B : Ideal S, IsZIrreducible B ∧ A ≤ B ∧ x ∉ B := by
  let ℱ : Set (Ideal S) := { B : Ideal S | B.IsZIdeal ∧ A ≤ B ∧ B ≠ ⊤ ∧ x ∉ B }
  have hchain : ∀ C ⊆ ℱ, IsChain (· ≤ ·) C → ∀ J ∈ C, ∃ ub ∈ ℱ, ∀ K ∈ C, K ≤ ub := by
    intro C hCF hC J₀ hJ₀
    have hxSup : x ∉ sSup C := fun hxS ↦ by
      obtain ⟨J, hJC, hxJ⟩ :=
        (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp hxS
      exact (hCF hJC).2.2.2 hxJ
    refine ⟨sSup C, ⟨?_, (hCF hJ₀).2.1.trans (le_sSup hJ₀),
      fun htop ↦ hxSup (htop ▸ Submodule.mem_top), hxSup⟩, fun _ hK ↦ le_sSup hK⟩
    rw [Ideal.isZIdeal_iff]
    intro a b ha hmax
    obtain ⟨J, hJC, haJ⟩ :=
      (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp ha
    exact le_sSup hJC ((hCF hJC).1 haJ hmax)
  obtain ⟨B, hAB, hBmax⟩ := zorn_le_nonempty₀ ℱ hchain A ⟨hA, le_rfl, hAne, hx⟩
  refine ⟨B, ⟨hBmax.prop.1, fun U V hU hV hUV ↦ ?_⟩, hAB, hBmax.prop.2.2.2⟩
  by_contra! hne
  have hxU : x ∈ U := by
    by_contra hxU
    have hBU : B ≤ U := hUV ▸ inf_le_left
    have hUne : U ≠ ⊤ := fun htop ↦ hxU (htop ▸ Submodule.mem_top)
    exact hne.1 (hBmax.eq_of_le ⟨hU, hAB.trans hBU, hUne, hxU⟩ hBU).symm
  have hxV : x ∈ V := by
    by_contra hxV
    have hBV : B ≤ V := hUV ▸ inf_le_right
    have hVne : V ≠ ⊤ := fun htop ↦ hxV (htop ▸ Submodule.mem_top)
    exact hne.2 (hBmax.eq_of_le ⟨hV, hAB.trans hBV, hVne, hxV⟩ hBV).symm
  exact hBmax.prop.2.2.2 (hUV ▸ ⟨hxU, hxV⟩)

/-- Every proper $z$-ideal $A$ of a commutative semiring $S$ equals the intersection of all
$z$-irreducible ideals of $S$ containing $A$. -/
theorem sInf_isZIrreducible_eq {A : Ideal S} (hA : A.IsZIdeal) (hAne : A ≠ ⊤) :
    sInf { B : Ideal S | IsZIrreducible B ∧ A ≤ B } = A := by
  refine le_antisymm (fun x hx ↦ ?_) (le_sInf fun _ hB ↦ hB.2)
  by_contra hxA
  obtain ⟨B, hBirr, hAB, hxB⟩ := exists_le_isZIrreducible_notMem hA hAne hxA
  exact hxB (Submodule.mem_sInf.mp hx B ⟨hBirr, hAB⟩)

/-- In any commutative semiring $S$, an ideal $P$ is $z$-prime if and only if $P$ is $z$-semiprime
and $z$-strongly irreducible. -/
theorem isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible {P : Ideal S} :
    P.IsZPrime ↔ P.IsZSemiprime ∧ IsZStronglyIrreducible P := by
  refine ⟨fun hP ↦ ⟨hP.isZSemiprime, isZPrime_isZStronglyIrreducible hP⟩, fun ⟨hsp, hsi⟩ ↦ ?_⟩
  refine ⟨hsp.isZIdeal, hsp.ne_top, fun A B hA hB hAB ↦ ?_⟩
  have hsq : (A ⊓ B) ^ 2 ≤ P := by
    rw [pow_two]
    exact (Ideal.mul_mono inf_le_left inf_le_right).trans hAB
  exact hsi.2 A B hA hB (hsp.le_of_sq_le (hA.inf hB) hsq)

end DecompositionsAndMinimal

section ZPrimeBZI

/-- In a bzi-semiring $S$, an ideal $P$ is $z$-prime if and only if $P$ is $z$-semiprime and
$z$-strongly irreducible. -/
theorem isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible_of_isBZISemiring
    (S : Type*) [CommSemiring S] [Ring.IsBZISemiring S] {P : Ideal S} :
    P.IsZPrime ↔ P.IsZSemiprime ∧ IsZStronglyIrreducible P := by
  refine ⟨fun hP ↦ ⟨hP.isZSemiprime, isZPrime_isZStronglyIrreducible hP⟩, fun ⟨hsp, hsi⟩ ↦ ?_⟩
  refine ⟨hsp.isZIdeal, hsp.ne_top, fun A B hA hB hAB ↦ ?_⟩
  rw [Ring.IsBZISemiring.mul_eq_inf_of_isZIdeal hA hB] at hAB
  exact hsi.2 A B hA hB hAB

end ZPrimeBZI

section DecompositionsAndMinimalCont

variable {S : Type*} [CommSemiring S]

/-- Every proper $z$-ideal $A$ of a commutative semiring $S$ is contained in a minimal
$z$-strongly irreducible ideal of $S$. -/
theorem exists_minimal_isZStronglyIrreducible_le {A : Ideal S}
    (hA : A.IsZIdeal) (hAne : A ≠ ⊤) :
    ∃ M : Ideal S, Minimal (fun J : Ideal S ↦ IsZStronglyIrreducible J ∧ A ≤ J) M := by
  let ℰ : Set (Ideal S) := { J : Ideal S | IsZStronglyIrreducible J ∧ A ≤ J }
  have hchain : ∀ C ⊆ ℰ, IsChain (· ≥ ·) C → ∀ J ∈ C, ∃ lb ∈ ℰ, ∀ K ∈ C, lb ≤ K := by
    intro C hCE hC J₀ hJ₀
    have hsInf_z : (sInf C).IsZIdeal := Ideal.IsZIdeal.sInf fun K hK ↦ (hCE hK).1.isZIdeal
    refine ⟨sInf C, ⟨⟨hsInf_z, fun U V hU hV hUV ↦ ?_⟩, le_sInf fun K hK ↦ (hCE hK).2⟩,
      fun _ hK ↦ sInf_le hK⟩
    by_contra! hnot
    rw [IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨⟨u, huU, huInf⟩, ⟨v, hvV, hvInf⟩⟩
    obtain ⟨J₁, hJ₁C, huJ₁⟩ : ∃ J₁ ∈ C, u ∉ J₁ := by
      by_contra! hall
      exact huInf (Submodule.mem_sInf.mpr hall)
    obtain ⟨J₂, hJ₂C, hvJ₂⟩ : ∃ J₂ ∈ C, v ∉ J₂ := by
      by_contra! hall
      exact hvInf (Submodule.mem_sInf.mpr hall)
    have hJ : ∃ J ∈ C, u ∉ J ∧ v ∉ J := by
      rcases hC.total hJ₁C hJ₂C with h12 | h21
      · exact ⟨J₂, hJ₂C, fun hu ↦ huJ₁ (h12 hu), hvJ₂⟩
      · exact ⟨J₁, hJ₁C, huJ₁, fun hv ↦ hvJ₂ (h21 hv)⟩
    obtain ⟨J, hJC, huJ, hvJ⟩ := hJ
    have hUVJ : U ⊓ V ≤ J := hUV.trans (sInf_le hJC)
    rcases (hCE hJC).1.2 U V hU hV hUVJ with hUJ | hVJ
    · exact huJ (hUJ huU)
    · exact hvJ (hVJ hvV)
  have hdisj : Disjoint (A : Set S) (⊥ : Submonoid S) := by
    rw [Set.disjoint_left]
    rintro x hxA rfl
    exact hAne (Ideal.eq_top_of_isUnit_mem A hxA isUnit_one)
  obtain ⟨M, hMA, hMprime, hMZ, _⟩ := Ideal.exists_isPrime_isZIdeal_le_disjoint hA hdisj
  have hMmem : M ∈ ℰ :=
    ⟨isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal.mpr
      ⟨isPrime_isStronglyIrreducible hMprime, hMZ⟩, hMA⟩
  obtain ⟨K, _, hKmin⟩ := zorn_ge_nonempty₀ ℰ hchain M hMmem
  exact ⟨K, hKmin.prop, fun J hJE hJK ↦ (hKmin.eq_of_le hJE hJK).ge⟩

/-- Every $z$-ideal of a commutative semiring $S$ is $z$-strongly irreducible if and only if
the collection $\mathrm{Id}_z(S)$ of $z$-ideals of $S$ is totally ordered under inclusion. -/
theorem forall_isZIdeal_isZStronglyIrreducible_iff_linear :
    (∀ I : Ideal S, I.IsZIdeal → IsZStronglyIrreducible I) ↔
      ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → A ≤ B ∨ B ≤ A := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h I hI ↦ ⟨hI, fun A B hA hB hAB ↦ ?_⟩⟩
  · rcases (h (A ⊓ B) (hA.inf hB)).2 A B hA hB le_rfl with h1 | h2
    · exact Or.inl (h1.trans inf_le_right)
    · exact Or.inr (h2.trans inf_le_left)
  · rcases h A B hA hB with hAB' | hBA'
    · exact Or.inl ((le_inf le_rfl hAB').trans hAB)
    · exact Or.inr ((le_inf hBA' le_rfl).trans hAB)

end DecompositionsAndMinimalCont

/-! ### 4. Arithmetical Semirings and $z$-Ideals -/

section Arithmetical

variable {S : Type*} [CommSemiring S]

private lemma isStronglyIrreducible_of_isIrreducible_of_isArithmetical (hS : IsArithmetical S)
    {I : Ideal S} (hI : IsIrreducible I) : IsStronglyIrreducible I := by
  intro A B hAB
  have hsup : (I ⊔ A) ⊓ (I ⊔ B) = I := by
    rw [← (isArithmetical_iff_sup_inf.mp hS) I A B, sup_eq_left.mpr hAB]
  rcases hI (I ⊔ A) (I ⊔ B) hsup with hIA | hIB
  · exact Or.inl (hIA ▸ le_sup_right)
  · exact Or.inr (hIB ▸ le_sup_right)

/-- In an arithmetical commutative semiring $S$, a $z$-ideal $I$ is $z$-irreducible if and only
if $I$ is $z$-strongly irreducible. -/
theorem isZIrreducible_iff_isZStronglyIrreducible_of_isArithmetical (hS : IsArithmetical S) :
    ∀ I : Ideal S, I.IsZIdeal → (IsZIrreducible I ↔ IsZStronglyIrreducible I) := by
  intro I hI
  rw [isZIrreducible_iff_isIrreducible_and_isZIdeal,
    isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal]
  exact ⟨fun ⟨hIrr, _⟩ ↦ ⟨isStronglyIrreducible_of_isIrreducible_of_isArithmetical hS hIrr, hI⟩,
    fun ⟨hSI, _⟩ ↦ ⟨isStronglyIrreducible_isIrreducible hSI, hI⟩⟩

/-- If every irreducible ideal of a commutative semiring $S$ is a $z$-ideal and every
$z$-irreducible ideal of $S$ is $z$-strongly irreducible, then $S$ is arithmetical. -/
theorem isArithmetical_of_forall_isIrreducible_isZIdeal_isZIrreducible
    (hz : ∀ I : Ideal S, IsIrreducible I → I.IsZIdeal)
    (h : ∀ I : Ideal S, IsZIrreducible I → IsZStronglyIrreducible I) :
    IsArithmetical S := by
  refine isArithmetical_of_forall_irreducible_stronglyIrreducible fun Q hQ ↦ ?_
  have hQz : Q.IsZIdeal := hz Q hQ
  have hQzirr : IsZIrreducible Q := isZIrreducible_iff_isIrreducible_and_isZIdeal.mpr ⟨hQ, hQz⟩
  exact (isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal.mp (h Q hQzirr)).1

/-- If every irreducible ideal of a commutative semiring $S$ is a $z$-ideal and is $z$-strongly
irreducible, then $S$ is arithmetical. -/
theorem isArithmetical_of_forall_isZIrreducible_isZStronglyIrreducible
    (hz : ∀ I : Ideal S, IsIrreducible I → I.IsZIdeal)
    (h : ∀ I : Ideal S, IsIrreducible I → IsZStronglyIrreducible I) :
    IsArithmetical S :=
  isArithmetical_of_forall_isIrreducible_isZIdeal_isZIrreducible hz
    fun I hI ↦ h I (isZIrreducible_iff_isIrreducible_and_isZIdeal.mp hI).1

/-- In an arithmetical commutative semiring $S$, every $z$-ideal $A$ equals the intersection of
all $z$-strongly irreducible ideals of $S$ containing $A$. -/
theorem sInf_isZStronglyIrreducible_eq_of_isArithmetical (hS : IsArithmetical S)
    {A : Ideal S} (hA : A.IsZIdeal) :
    sInf { B : Ideal S | IsZStronglyIrreducible B ∧ A ≤ B } = A := by
  by_cases hAne : A = ⊤
  · subst hAne
    refine le_antisymm (sInf_le ⟨isZStronglyIrreducible_top, le_rfl⟩)
      (le_sInf fun _ hB ↦ hB.2)
  · have hset :
        { B : Ideal S | IsZStronglyIrreducible B ∧ A ≤ B } =
          { B : Ideal S | IsZIrreducible B ∧ A ≤ B } := by
      ext B
      exact and_congr_left fun _ ↦
        ⟨fun hB ↦ (isZIrreducible_iff_isZStronglyIrreducible_of_isArithmetical
            hS B hB.isZIdeal).mpr hB,
          fun hB ↦ (isZIrreducible_iff_isZStronglyIrreducible_of_isArithmetical
            hS B hB.isZIdeal).mp hB⟩
    rw [hset]
    exact sInf_isZIrreducible_eq hA hAne

/-- In an arithmetical commutative semiring $S$, every strongly irreducible ideal of $S$ is a
$z$-ideal if and only if every ideal of $S$ is a $z$-ideal. -/
theorem forall_isStronglyIrreducible_isZIdeal_iff_forall_isZIdeal (hS : IsArithmetical S) :
    (∀ I : Ideal S, IsStronglyIrreducible I → I.IsZIdeal) ↔ ∀ I : Ideal S, I.IsZIdeal := by
  refine ⟨fun hSI A ↦ ?_, fun h I _ ↦ h I⟩
  rw [Ideal.isZIdeal_iff]
  intro y x hyA hmax
  by_contra hxA
  let ℰ : Set (Ideal S) := { B : Ideal S | A ≤ B ∧ x ∉ B }
  have hchain : ∀ C ⊆ ℰ, IsChain (· ≤ ·) C → ∀ J ∈ C, ∃ ub ∈ ℰ, ∀ K ∈ C, K ≤ ub := by
    intro C hCE hC J₀ hJ₀
    refine ⟨sSup C, ⟨(hCE hJ₀).1.trans (le_sSup hJ₀), fun hxSup ↦ ?_⟩, fun _ hK ↦ le_sSup hK⟩
    obtain ⟨J, hJC, hxJ⟩ :=
      (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp hxSup
    exact (hCE hJC).2 hxJ
  obtain ⟨P, hAP, hPmax⟩ := zorn_le_nonempty₀ ℰ hchain A ⟨le_rfl, hxA⟩
  have hPsi : IsStronglyIrreducible P := by
    intro R T hRT
    by_contra! hnot
    have hxPR : x ∈ P ⊔ R := by
      by_contra hxPR
      have hle : P ≤ P ⊔ R := le_sup_left
      exact hnot.1 ((hPmax.eq_of_le ⟨hAP.trans hle, hxPR⟩ hle) ▸ le_sup_right)
    have hxPT : x ∈ P ⊔ T := by
      by_contra hxPT
      have hle : P ≤ P ⊔ T := le_sup_left
      exact hnot.2 ((hPmax.eq_of_le ⟨hAP.trans hle, hxPT⟩ hle) ▸ le_sup_right)
    have hxInf : x ∈ (P ⊔ R) ⊓ (P ⊔ T) := ⟨hxPR, hxPT⟩
    rw [← (isArithmetical_iff_sup_inf.mp hS) P R T, sup_eq_left.mpr hRT] at hxInf
    exact hPmax.prop.2 hxInf
  exact hPmax.prop.2 ((hSI P hPsi) (hAP hyA) hmax)

end Arithmetical

section ArithmeticalCounterexample

private structure DualPlane where
  c : ℚ
  x : ℚ
  y : ℚ
  deriving DecidableEq

private instance : Zero DualPlane := ⟨⟨0, 0, 0⟩⟩
private instance : One DualPlane := ⟨⟨1, 0, 0⟩⟩
private instance : Add DualPlane := ⟨fun a b ↦ ⟨a.c + b.c, a.x + b.x, a.y + b.y⟩⟩
private instance : Neg DualPlane := ⟨fun a ↦ ⟨-a.c, -a.x, -a.y⟩⟩
private instance : Sub DualPlane := ⟨fun a b ↦ ⟨a.c - b.c, a.x - b.x, a.y - b.y⟩⟩
private instance : Mul DualPlane :=
  ⟨fun a b ↦ ⟨a.c * b.c, a.c * b.x + a.x * b.c, a.c * b.y + a.y * b.c⟩⟩

@[ext]
private lemma dualPlane_ext {a b : DualPlane} (hc : a.c = b.c) (hx : a.x = b.x)
    (hy : a.y = b.y) : a = b := by
  cases a; cases b; simp only at hc hx hy; subst hc hx hy; rfl

@[simp] private lemma dualPlane_zero_c : (0 : DualPlane).c = 0 := rfl
@[simp] private lemma dualPlane_zero_x : (0 : DualPlane).x = 0 := rfl
@[simp] private lemma dualPlane_zero_y : (0 : DualPlane).y = 0 := rfl
@[simp] private lemma dualPlane_one_c : (1 : DualPlane).c = 1 := rfl
@[simp] private lemma dualPlane_one_x : (1 : DualPlane).x = 0 := rfl
@[simp] private lemma dualPlane_one_y : (1 : DualPlane).y = 0 := rfl
@[simp] private lemma dualPlane_add_c (a b : DualPlane) : (a + b).c = a.c + b.c := rfl
@[simp] private lemma dualPlane_add_x (a b : DualPlane) : (a + b).x = a.x + b.x := rfl
@[simp] private lemma dualPlane_add_y (a b : DualPlane) : (a + b).y = a.y + b.y := rfl
@[simp] private lemma dualPlane_neg_c (a : DualPlane) : (-a).c = -a.c := rfl
@[simp] private lemma dualPlane_neg_x (a : DualPlane) : (-a).x = -a.x := rfl
@[simp] private lemma dualPlane_neg_y (a : DualPlane) : (-a).y = -a.y := rfl
@[simp] private lemma dualPlane_sub_c (a b : DualPlane) : (a - b).c = a.c - b.c := rfl
@[simp] private lemma dualPlane_sub_x (a b : DualPlane) : (a - b).x = a.x - b.x := rfl
@[simp] private lemma dualPlane_sub_y (a b : DualPlane) : (a - b).y = a.y - b.y := rfl
@[simp] private lemma dualPlane_mul_c (a b : DualPlane) : (a * b).c = a.c * b.c := rfl
@[simp] private lemma dualPlane_mul_x (a b : DualPlane) :
    (a * b).x = a.c * b.x + a.x * b.c := rfl
@[simp] private lemma dualPlane_mul_y (a b : DualPlane) :
    (a * b).y = a.c * b.y + a.y * b.c := rfl

private instance : CommRing DualPlane where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp [mul_comm, add_comm]

private def dualPlaneMax : Ideal DualPlane where
  carrier := { a : DualPlane | a.c = 0 }
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' r a ha := by change r.c * a.c = 0; rw [ha, mul_zero]

private lemma dualPlane_exists_inv {a : DualPlane} (ha : a.c ≠ 0) :
    ∃ b : DualPlane, a * b = 1 := by
  refine ⟨⟨a.c⁻¹, -a.x * (a.c⁻¹) ^ 2, -a.y * (a.c⁻¹) ^ 2⟩, ?_⟩
  ext
  · simp [mul_inv_cancel₀ ha]
  · simp; field_simp; ring
  · simp; field_simp; ring

private lemma dualPlaneMax_isMaximal : dualPlaneMax.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ one_ne_zero (h1 : (1 : DualPlane).c = 0), ?_⟩
  intro J a hmaxJ haMax haJ
  obtain ⟨b, hab⟩ := dualPlane_exists_inv haMax
  exact hab ▸ J.mul_mem_right b haJ

private lemma eq_dualPlaneMax_of_isMaximal {M : Ideal DualPlane} (hM : M.IsMaximal) :
    M = dualPlaneMax := by
  have hle : M ≤ dualPlaneMax := by
    intro a haM
    by_contra hac
    obtain ⟨b, hab⟩ := dualPlane_exists_inv hac
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M haM ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, rfl⟩)
  exact hM.eq_of_le dualPlaneMax_isMaximal.ne_top hle

/-- Counterexample to the unrestricted converse of the arithmetical characterization:
there exists a commutative ring $S$ (specifically $\mathbb{Q}[X, Y]/(X^2, XY, Y^2)$) in which
every $z$-ideal (and hence every $z$-irreducible ideal) is $z$-strongly irreducible, yet $S$ is not
arithmetical. -/
theorem exists_not_isArithmetical_forall_isZIrreducible_isZStronglyIrreducible :
    ∃ (S : Type) (_ : CommRing S),
      (∀ I : Ideal S, IsZIrreducible I → IsZStronglyIrreducible I) ∧ ¬ IsArithmetical S := by
  refine ⟨DualPlane, inferInstance, fun I hI ↦ ?_, fun hArith ↦ ?_⟩
  · by_cases hItop : I = ⊤
    · subst hItop
      exact isZStronglyIrreducible_top
    · obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hItop
      have hM : M = dualPlaneMax := eq_dualPlaneMax_of_isMaximal hMmax
      have hIeq : I = dualPlaneMax := by
        refine le_antisymm (hM ▸ hIM) fun a ha ↦ ?_
        refine hI.isZIdeal (I.zero_mem) fun N hN _ ↦ ?_
        rw [eq_dualPlaneMax_of_isMaximal hN]
        exact ha
      subst hIeq
      exact isZStronglyIrreducible_iff_isStronglyIrreducible_and_isZIdeal.mpr
        ⟨isPrime_isStronglyIrreducible dualPlaneMax_isMaximal.isPrime,
          dualPlaneMax_isMaximal.isZIdeal⟩
  · let e₁ : DualPlane := ⟨0, 1, 0⟩
    let e₂ : DualPlane := ⟨0, 0, 1⟩
    let e₁₂ : DualPlane := ⟨0, 1, 1⟩
    let A : Ideal DualPlane := Ideal.span {e₁₂}
    let B : Ideal DualPlane := Ideal.span {e₁}
    let C : Ideal DualPlane := Ideal.span {e₂}
    have he₁₂_mem : e₁₂ ∈ A ⊓ (B ⊔ C) := by
      refine ⟨Ideal.subset_span rfl, ?_⟩
      have hsum : e₁ + e₂ = e₁₂ := by ext <;> simp [e₁, e₂, e₁₂]
      rw [← hsum]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
    have hAB : A ⊓ B = ⊥ := by
      rw [eq_bot_iff]
      intro p ⟨hpA, hpB⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hpA
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hpB
      have hpy : p.y = 0 := by
        have h1 := congrArg DualPlane.y hs
        simpa [e₁] using h1
      have hrc : r.c = 0 := by
        have h1 := congrArg DualPlane.y hr
        simp [e₁₂, hpy] at h1
        exact h1.symm
      ext
      · have h1 := congrArg DualPlane.c hr
        simpa [e₁₂] using h1
      · have h1 := congrArg DualPlane.x hr
        simpa [e₁₂, hrc] using h1
      · exact hpy
    have hAC : A ⊓ C = ⊥ := by
      rw [eq_bot_iff]
      intro p ⟨hpA, hpC⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hpA
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hpC
      have hpx : p.x = 0 := by
        have h1 := congrArg DualPlane.x hs
        simpa [e₂] using h1
      have hrc : r.c = 0 := by
        have h1 := congrArg DualPlane.x hr
        simp [e₁₂, hpx] at h1
        exact h1.symm
      ext
      · have h1 := congrArg DualPlane.c hr
        simpa [e₁₂] using h1
      · exact hpx
      · have h1 := congrArg DualPlane.y hr
        simpa [e₁₂, hrc] using h1
    have hdist := hArith A B C
    rw [hAB, hAC, bot_sup_eq] at hdist
    have he₁₂_zero : e₁₂ = 0 := Ideal.mem_bot.mp (hdist ▸ he₁₂_mem)
    have h10 : (1 : ℚ) = 0 := congrArg DualPlane.x he₁₂_zero
    exact one_ne_zero h10

end ArithmeticalCounterexample

/-! ### 5. $z$-Noetherian Semirings -/

section ZNoetherian

/-- A commutative semiring $S$ is *$z$-Noetherian* if every ascending chain of $z$-ideals in $S$
eventually stabilizes, i.e., strict reverse inclusion on $\{ I : \mathrm{Ideal}\, S \mid
I.\mathrm{IsZIdeal} \}$ is well-founded. -/
def IsZNoetherian (S : Type*) [CommSemiring S] : Prop :=
  WellFounded (fun A B : { I : Ideal S // I.IsZIdeal } ↦ B < A)

/-- Definitional unfolding of `IsZNoetherian`. -/
theorem isZNoetherian_def (S : Type*) [CommSemiring S] :
    IsZNoetherian S = WellFounded (fun A B : { I : Ideal S // I.IsZIdeal } ↦ B < A) :=
  rfl

/-- Characterization of `IsZNoetherian S`. -/
@[simp, grind =]
theorem isZNoetherian_iff {S : Type*} [CommSemiring S] :
    IsZNoetherian S ↔ WellFounded (fun A B : { I : Ideal S // I.IsZIdeal } ↦ B < A) :=
  Iff.rfl

private def ZPrimeSpec (S : Type*) [CommSemiring S] : Type _ :=
  { P : Ideal S // P.IsZPrime }

variable {S : Type*} [CommSemiring S]

/-- Ascending-chain stabilization characterization of `IsZNoetherian S`. -/
theorem isZNoetherian_iff_monotone_stabilizes :
    IsZNoetherian S ↔
      ∀ f : ℕ → Ideal S, (∀ n, (f n).IsZIdeal) → Monotone f →
        ∃ n : ℕ, ∀ m : ℕ, n ≤ m → f n = f m := by
  rw [isZNoetherian_iff]
  change WellFoundedGT { I : Ideal S // I.IsZIdeal } ↔ _
  rw [wellFoundedGT_iff_monotone_chain_condition]
  refine ⟨fun h f hfZ hfMono ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h ⟨fun n ↦ ⟨f n, hfZ n⟩, fun _ _ hab ↦ hfMono hab⟩
    exact ⟨n, fun m hnm ↦ congrArg Subtype.val (hn m hnm)⟩
  · obtain ⟨n, hn⟩ := h (fun n ↦ (f n).1) (fun n ↦ (f n).2) (fun _ _ hab ↦ f.monotone hab)
    exact ⟨n, fun m hnm ↦ Subtype.ext (hn m hnm)⟩

/-- In a $z$-Noetherian commutative semiring $S$, every $z$-ideal $A$ can be represented as the
intersection of finitely many $z$-irreducible ideals of $S$. -/
theorem exists_finset_isZIrreducible_inf_of_isZNoetherian (hS : IsZNoetherian S)
    {A : Ideal S} (hA : A.IsZIdeal) :
    ∃ s : Finset (Ideal S), (∀ Q ∈ s, IsZIrreducible Q) ∧ s.inf id = A := by
  let P : { I : Ideal S // I.IsZIdeal } → Prop := fun x ↦
    ∃ s : Finset (Ideal S), (∀ Q ∈ s, IsZIrreducible Q) ∧ s.inf id = x.1
  change P ⟨A, hA⟩
  refine hS.induction ⟨A, hA⟩ fun x ih ↦ ?_
  by_cases hx : IsZIrreducible x.1
  · exact ⟨{x.1}, fun Q hQ ↦ (Finset.mem_singleton.mp hQ) ▸ hx, Finset.inf_singleton⟩
  · have hnot :
        ¬ ∀ U V : Ideal S, U.IsZIdeal → V.IsZIdeal → U ⊓ V = x.1 → U = x.1 ∨ V = x.1 :=
      fun h ↦ hx ⟨x.2, h⟩
    push Not at hnot
    obtain ⟨U, V, hU, hV, hUV, hUne, hVne⟩ := hnot
    have hxU : (x : { I : Ideal S // I.IsZIdeal }) < ⟨U, hU⟩ :=
      Subtype.mk_lt_mk.mpr (lt_of_le_of_ne (hUV ▸ inf_le_left) (Ne.symm hUne))
    have hxV : (x : { I : Ideal S // I.IsZIdeal }) < ⟨V, hV⟩ :=
      Subtype.mk_lt_mk.mpr (lt_of_le_of_ne (hUV ▸ inf_le_right) (Ne.symm hVne))
    obtain ⟨s₁, hs₁, hinf₁⟩ := ih ⟨U, hU⟩ hxU
    obtain ⟨s₂, hs₂, hinf₂⟩ := ih ⟨V, hV⟩ hxV
    refine ⟨s₁ ∪ s₂, fun Q hQ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hQ with hQ₁ | hQ₂
      · exact hs₁ Q hQ₁
      · exact hs₂ Q hQ₂
    · rw [Finset.inf_union, hinf₁, hinf₂, hUV]

private def zPrimeLocus (A : Ideal S) : Set (ZPrimeSpec S) :=
  { P : ZPrimeSpec S | A ≤ P.1 }

@[simp]
private lemma mem_zPrimeLocus {A : Ideal S} {P : ZPrimeSpec S} :
    P ∈ zPrimeLocus A ↔ A ≤ P.1 :=
  Iff.rfl

private lemma zPrimeLocus_top : zPrimeLocus (⊤ : Ideal S) = ∅ := by
  ext P
  exact ⟨fun h ↦ P.2.ne_top (top_unique h), False.elim⟩

private lemma zPrimeLocus_inf {A B : Ideal S} (hA : A.IsZIdeal) (hB : B.IsZIdeal) :
    zPrimeLocus (A ⊓ B) = zPrimeLocus A ∪ zPrimeLocus B := by
  ext P
  simp only [Set.mem_union, mem_zPrimeLocus]
  exact ⟨fun h ↦ (isZPrime_isZStronglyIrreducible P.2).2 A B hA hB h,
    fun h ↦ h.elim (fun hA' ↦ inf_le_left.trans hA') (fun hB' ↦ inf_le_right.trans hB')⟩

private instance instTopologicalSpaceZPrimeSpec : TopologicalSpace (ZPrimeSpec S) :=
  TopologicalSpace.ofClosed
    { F : Set (ZPrimeSpec S) | ∃ A : Ideal S, A.IsZIdeal ∧ F = zPrimeLocus A }
    ⟨⊤, Ideal.IsZIdeal.top, zPrimeLocus_top.symm⟩
    (fun 𝒜 h𝒜 ↦ by
      choose A hAZ hFA using fun F : 𝒜 ↦ h𝒜 F.2
      refine ⟨(⨆ F : 𝒜, A F).zClosure, Ideal.zClosure_isZIdeal _, ?_⟩
      ext P
      simp only [Set.mem_sInter, mem_zPrimeLocus]
      rw [Ideal.zClosure_le_iff P.2.isZIdeal, iSup_le_iff]
      refine ⟨fun h F ↦ ?_, fun h F hF ↦ ?_⟩
      · have hPF : P ∈ (F : Set (ZPrimeSpec S)) := h F.1 F.2
        rwa [hFA F, mem_zPrimeLocus] at hPF
      · have hPF : P ∈ zPrimeLocus (A ⟨F, hF⟩) := mem_zPrimeLocus.mpr (h ⟨F, hF⟩)
        rwa [← hFA ⟨F, hF⟩] at hPF)
    (fun F₁ ⟨A₁, hA₁, hF₁⟩ F₂ ⟨A₂, hA₂, hF₂⟩ ↦
      ⟨A₁ ⊓ A₂, hA₁.inf hA₂, by rw [hF₁, hF₂, zPrimeLocus_inf hA₁ hA₂]⟩)

private lemma isClosed_zPrimeSpec_iff {F : Set (ZPrimeSpec S)} :
    IsClosed F ↔ ∃ A : Ideal S, A.IsZIdeal ∧ F = zPrimeLocus A := by
  rw [← isOpen_compl_iff]
  change Fᶜᶜ ∈ { G : Set (ZPrimeSpec S) | ∃ A : Ideal S, A.IsZIdeal ∧ G = zPrimeLocus A } ↔ _
  rw [compl_compl]
  rfl

private lemma noetherianSpace_zPrimeSpec (hS : IsZNoetherian S) :
    TopologicalSpace.NoetherianSpace (ZPrimeSpec S) := by
  refine ((TopologicalSpace.noetherianSpace_tfae (ZPrimeSpec S)).out 2 1).mp ?_
  have hdual :
      WellFoundedLT (TopologicalSpace.Closeds (ZPrimeSpec S)) ↔
        WellFoundedGT (TopologicalSpace.Closeds (ZPrimeSpec S))ᵒᵈ :=
    ⟨fun _ ↦ inferInstance, fun _ ↦
      StrictAnti.wellFoundedLT
        (f := (OrderDual.toDual : TopologicalSpace.Closeds (ZPrimeSpec S) → _)) fun _ _ h ↦ h⟩
  rw [hdual, wellFoundedGT_iff_monotone_chain_condition]
  intro f
  let g : ℕ → TopologicalSpace.Closeds (ZPrimeSpec S) := OrderDual.ofDual ∘ f
  have hgAnti : Antitone g := fun _ _ hab ↦ f.monotone hab
  choose A hAZ hgA using fun n ↦ isClosed_zPrimeSpec_iff.mp (g n).isClosed
  let B : ℕ → Ideal S := fun n ↦ (⨆ k ≤ n, A k).zClosure
  have hBZ : ∀ n, (B n).IsZIdeal := fun _ ↦ Ideal.zClosure_isZIdeal _
  have hBmono : Monotone B := fun m n hmn ↦
    Ideal.zClosure_mono (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans hmn) le_rfl)
  obtain ⟨n, hn⟩ := isZNoetherian_iff_monotone_stabilizes.mp hS B hBZ hBmono
  refine ⟨n, fun m hnm ↦ ?_⟩
  have hgnm : g n = g m := by
    ext P
    have hmem : ∀ r : ℕ, P ∈ g r ↔ B r ≤ P.1 := fun r ↦ by
      rw [Ideal.zClosure_le_iff P.2.isZIdeal]
      simp only [iSup_le_iff]
      refine ⟨fun hPr k hkr ↦ ?_, fun h ↦ ?_⟩
      · have hPk : P ∈ g k := hgAnti hkr hPr
        change P ∈ (g k : Set (ZPrimeSpec S)) at hPk
        rw [hgA k, mem_zPrimeLocus] at hPk
        exact hPk
      · change P ∈ (g r : Set (ZPrimeSpec S))
        rw [hgA r, mem_zPrimeLocus]
        exact h r le_rfl
    change P ∈ g n ↔ P ∈ g m
    rw [hmem n, hmem m, hn m hnm]
  exact congrArg OrderDual.toDual hgnm

private lemma exists_isZPrime_eq_zPrimeLocus_of_isClosed_isIrreducible
    {F : Set (ZPrimeSpec S)} (hFc : IsClosed F) (hFi : _root_.IsIrreducible F) :
    ∃ I : Ideal S, I.IsZPrime ∧ F = zPrimeLocus I := by
  let I : Ideal S := sInf (Subtype.val '' F)
  have hIZ : I.IsZIdeal := Ideal.IsZIdeal.sInf fun _ ⟨P, _, hP⟩ ↦ hP ▸ P.2.isZIdeal
  obtain ⟨P₀, hP₀⟩ := hFi.nonempty
  have hIne : I ≠ ⊤ := fun htop ↦
    P₀.2.ne_top (top_unique (htop ▸ sInf_le ⟨P₀, hP₀, rfl⟩))
  have hIsp : I.IsZSemiprime := by
    refine ⟨hIZ, hIne, fun A hA hsq ↦ le_sInf fun _ ⟨P, hPF, hP⟩ ↦ hP ▸ ?_⟩
    have hAA : A * A ≤ P.1 := by
      rw [← pow_two]
      exact hsq.trans (sInf_le ⟨P, hPF, rfl⟩)
    exact (P.2.mul_le hA hA hAA).elim id id
  have hIsi : IsZStronglyIrreducible I := by
    refine ⟨hIZ, fun U V hU hV hUV ↦ ?_⟩
    have hFsub : F ⊆ zPrimeLocus U ∪ zPrimeLocus V := by
      intro P hPF
      rw [← zPrimeLocus_inf hU hV, mem_zPrimeLocus]
      exact hUV.trans (sInf_le ⟨P, hPF, rfl⟩)
    have hUc : IsClosed (zPrimeLocus U) := isClosed_zPrimeSpec_iff.mpr ⟨U, hU, rfl⟩
    have hVc : IsClosed (zPrimeLocus V) := isClosed_zPrimeSpec_iff.mpr ⟨V, hV, rfl⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFi.isPreirreducible
      (zPrimeLocus U) (zPrimeLocus V) hUc hVc hFsub with hFU | hFV
    · exact Or.inl (le_sInf fun _ ⟨P, hPF, hP⟩ ↦ hP ▸ mem_zPrimeLocus.mp (hFU hPF))
    · exact Or.inr (le_sInf fun _ ⟨P, hPF, hP⟩ ↦ hP ▸ mem_zPrimeLocus.mp (hFV hPF))
  have hIprime : I.IsZPrime :=
    isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible.mpr ⟨hIsp, hIsi⟩
  refine ⟨I, hIprime, Set.Subset.antisymm ?_ ?_⟩
  · intro P hPF
    exact mem_zPrimeLocus.mpr (sInf_le ⟨P, hPF, rfl⟩)
  · obtain ⟨A, _, rfl⟩ := isClosed_zPrimeSpec_iff.mp hFc
    have hAI : A ≤ I := le_sInf fun _ ⟨P, hPF, hP⟩ ↦ hP ▸ mem_zPrimeLocus.mp hPF
    intro P hPI
    exact mem_zPrimeLocus.mpr (hAI.trans (mem_zPrimeLocus.mp hPI))

private lemma isIrreducible_zPrimeLocus_of_isZPrime {P : Ideal S} (hP : P.IsZPrime) :
    _root_.IsIrreducible (zPrimeLocus P) := by
  refine ⟨⟨⟨P, hP⟩, mem_zPrimeLocus.mpr le_rfl⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun U V hUc hVc hsub ↦ ?_⟩
  obtain ⟨A, _, rfl⟩ := isClosed_zPrimeSpec_iff.mp hUc
  obtain ⟨B, _, rfl⟩ := isClosed_zPrimeSpec_iff.mp hVc
  rcases hsub (mem_zPrimeLocus.mpr (le_refl P) : (⟨P, hP⟩ : ZPrimeSpec S) ∈ zPrimeLocus P) with
    hAP | hBP
  · exact Or.inl fun _ hPQ ↦ mem_zPrimeLocus.mpr ((mem_zPrimeLocus.mp hAP).trans hPQ)
  · exact Or.inr fun _ hPQ ↦ mem_zPrimeLocus.mpr ((mem_zPrimeLocus.mp hBP).trans hPQ)

/-- In a $z$-Noetherian commutative semiring $S$, the set of minimal $z$-prime ideals of $S$ is
finite. -/
theorem finite_minimal_isZPrime_of_isZNoetherian (hS : IsZNoetherian S) :
    { P : Ideal S | Minimal Ideal.IsZPrime P }.Finite := by
  have : TopologicalSpace.NoetherianSpace (ZPrimeSpec S) := noetherianSpace_zPrimeSpec hS
  obtain ⟨𝒮, h𝒮fin, h𝒮closed, h𝒮irr, h𝒮univ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      (isClosed_univ (X := ZPrimeSpec S))
  lift 𝒮 to Finset (Set (ZPrimeSpec S)) using h𝒮fin
  let ℳ : Set (Ideal S) := { P : Ideal S | Minimal Ideal.IsZPrime P }
  have himg : zPrimeLocus '' ℳ ⊆ (𝒮 : Set (Set (ZPrimeSpec S))) := by
    rintro _ ⟨P, hP, rfl⟩
    have hloc : _root_.IsIrreducible (zPrimeLocus P) :=
      isIrreducible_zPrimeLocus_of_isZPrime hP.prop
    obtain ⟨F, hF𝒮, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp hloc 𝒮 h𝒮closed
      (h𝒮univ ▸ Set.subset_univ _)
    obtain ⟨I, hIZ, rfl⟩ :=
      exists_isZPrime_eq_zPrimeLocus_of_isClosed_isIrreducible (h𝒮closed F hF𝒮) (h𝒮irr F hF𝒮)
    have hIP : I ≤ P :=
      mem_zPrimeLocus.mp (hsub (mem_zPrimeLocus.mpr (le_refl P) :
        (⟨P, hP.prop⟩ : ZPrimeSpec S) ∈ zPrimeLocus P))
    have hPI : P ≤ I := hP.le_of_le hIZ hIP
    rw [← le_antisymm hIP hPI]
    exact hF𝒮
  refine (𝒮.finite_toSet.subset himg).of_finite_image fun P₁ hP₁ P₂ hP₂ heq ↦ ?_
  have h21 : P₂ ≤ P₁ :=
    mem_zPrimeLocus.mp ((Set.ext_iff.mp heq ⟨P₁, hP₁.prop⟩).mp (mem_zPrimeLocus.mpr le_rfl))
  have h12 : P₁ ≤ P₂ :=
    mem_zPrimeLocus.mp ((Set.ext_iff.mp heq ⟨P₂, hP₂.prop⟩).mpr (mem_zPrimeLocus.mpr le_rfl))
  exact le_antisymm h12 h21

end ZNoetherian

end Papers.arxiv_2410_09052
