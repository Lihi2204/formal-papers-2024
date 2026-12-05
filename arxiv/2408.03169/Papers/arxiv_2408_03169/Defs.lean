module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge İzci, Murad Özkoç, "On $a$-locally
   closed sets", arXiv:2408.03169, https://arxiv.org/abs/2408.03169. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.AOpen

/-!
# Definitions for $a$-Locally Closed Sets

This module defines the locally closed set generalizations, density and submaximality notions,
$a$-spaces and $e$-spaces, and $a$-separated sets introduced in Bilge İzci and Murad Özkoç,
"On $a$-locally Closed Sets" (`arXiv:2408.03169`).

## Main declarations

- `Papers.arxiv_2408_03169.IsAlphaLocallyClosed`,
  `Papers.arxiv_2408_03169.IsBLocallyClosed`,
  `Papers.arxiv_2408_03169.IsELocallyClosed`,
  `Papers.arxiv_2408_03169.IsFeeblyLocallyClosed`: $\alpha$-, $b$-, $e$-, and feebly locally
  closed subsets of a topological space (complementing Mathlib's `IsLocallyClosed`).
- `Papers.arxiv_2408_03169.IsSubmaximal`,
  `Papers.arxiv_2408_03169.IsEDense`, `Papers.arxiv_2408_03169.IsESubmaximal`,
  `Papers.arxiv_2408_03169.IsADense`, `Papers.arxiv_2408_03169.IsASubmaximal`:
  submaximal, $e$-submaximal, and $a$-submaximal topological spaces.
- `Papers.arxiv_2408_03169.IsALocallyClosed`, `Papers.arxiv_2408_03169.IsALocallyOpen`:
  $a$-locally closed and $a$-locally open subsets.
- `Papers.arxiv_2408_03169.IsASpace`, `Papers.arxiv_2408_03169.IsESpace`:
  $a$-spaces ($\tau = \tau^a$) and $e$-spaces ($\tau = \tau^e$).
- `Papers.arxiv_2408_03169.IsASeparated`: $a$-separated pairs of subsets.

## Source correspondence

- Source preprint: `arXiv:2408.03169`, `main.tex`
- Section 2, Definition (`main.tex`, lines 98–111):
  `IsLocallyClosed` (Mathlib), `IsAlphaLocallyClosed`, `IsBLocallyClosed`, `IsELocallyClosed`,
  `IsFeeblyLocallyClosed`.
- Section 2, Definitions (`main.tex`, lines 135–141):
  `Dense` (Mathlib), `IsSubmaximal`, `IsEDense`, `IsESubmaximal`.
- Section 3, Definition (`main.tex`, lines 146–148):
  `IsALocallyClosed`, `IsALocallyOpen`.
- Section 3, Definition (`main.tex`, lines 439–441): `IsASpace`.
- Section 3, Definition (`main.tex`, lines 546–548): `IsADense`, `IsASubmaximal`.
- Section 3, Definition (`main.tex`, lines 583–585): `IsESpace`.
- Section 3, Definition (`main.tex`, lines 650–652): `IsASeparated`.

## Formalization Notes

- In Section 2 (`main.tex`, line 140), the first sentence reads "A subset $A$ of a space $X$ is
  called dense if $e\text{-}cl(A)=X$", omitting the "$e$-" prefix before "dense" that is used in
  the immediately following sentence ("every $e$-dense subset of $X$ is $e$-open in $X$"). We
  formalize this notion as `IsEDense`.
-/

@[expose] public section

namespace Papers.arxiv_2408_03169

open Set TopologicalSpace

section LocallyClosedVariants

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **$\alpha$-locally closed** if $s = U \cap V$ for some
$\alpha$-open set $U$ and $\alpha$-closed set $V$. -/
def IsAlphaLocallyClosed (s : Set X) : Prop :=
  ∃ U V : Set X, IsAlphaOpen U ∧ IsAlphaClosed V ∧ s = U ∩ V

/-- Explicit equational unfolding of `IsAlphaLocallyClosed`. -/
lemma isAlphaLocallyClosed_def (s : Set X) :
    IsAlphaLocallyClosed s = (∃ U V : Set X, IsAlphaOpen U ∧ IsAlphaClosed V ∧ s = U ∩ V) :=
  rfl

/-- Unfolding characterization of `IsAlphaLocallyClosed`. -/
@[simp]
lemma isAlphaLocallyClosed_iff {s : Set X} :
    IsAlphaLocallyClosed s ↔ ∃ U V : Set X, IsAlphaOpen U ∧ IsAlphaClosed V ∧ s = U ∩ V :=
  Iff.rfl

/-- A subset $s \subseteq X$ is **$b$-locally closed** if $s = U \cap V$ for some $b$-open set
$U$ and $b$-closed set $V$. -/
def IsBLocallyClosed (s : Set X) : Prop :=
  ∃ U V : Set X, IsBOpen U ∧ IsBClosed V ∧ s = U ∩ V

/-- Explicit equational unfolding of `IsBLocallyClosed`. -/
lemma isBLocallyClosed_def (s : Set X) :
    IsBLocallyClosed s = (∃ U V : Set X, IsBOpen U ∧ IsBClosed V ∧ s = U ∩ V) :=
  rfl

/-- Unfolding characterization of `IsBLocallyClosed`. -/
@[simp]
lemma isBLocallyClosed_iff {s : Set X} :
    IsBLocallyClosed s ↔ ∃ U V : Set X, IsBOpen U ∧ IsBClosed V ∧ s = U ∩ V :=
  Iff.rfl

/-- A subset $s \subseteq X$ is **$e$-locally closed** if $s = U \cap V$ for some $e$-open set
$U$ and $e$-closed set $V$. -/
def IsELocallyClosed (s : Set X) : Prop :=
  ∃ U V : Set X, IsEOpen U ∧ IsEClosed V ∧ s = U ∩ V

/-- Explicit equational unfolding of `IsELocallyClosed`. -/
lemma isELocallyClosed_def (s : Set X) :
    IsELocallyClosed s = (∃ U V : Set X, IsEOpen U ∧ IsEClosed V ∧ s = U ∩ V) :=
  rfl

/-- Unfolding characterization of `IsELocallyClosed`. -/
@[simp]
lemma isELocallyClosed_iff {s : Set X} :
    IsELocallyClosed s ↔ ∃ U V : Set X, IsEOpen U ∧ IsEClosed V ∧ s = U ∩ V :=
  Iff.rfl

/-- A subset $s \subseteq X$ is **feebly locally closed** if $s = U \cap V$ for some feebly open
set $U$ and feebly closed set $V$. -/
def IsFeeblyLocallyClosed (s : Set X) : Prop :=
  ∃ U V : Set X, IsFeeblyOpen U ∧ IsFeeblyClosed V ∧ s = U ∩ V

/-- Explicit equational unfolding of `IsFeeblyLocallyClosed`. -/
lemma isFeeblyLocallyClosed_def (s : Set X) :
    IsFeeblyLocallyClosed s = (∃ U V : Set X, IsFeeblyOpen U ∧ IsFeeblyClosed V ∧ s = U ∩ V) :=
  rfl

/-- Unfolding characterization of `IsFeeblyLocallyClosed`. -/
@[simp]
lemma isFeeblyLocallyClosed_iff {s : Set X} :
    IsFeeblyLocallyClosed s ↔ ∃ U V : Set X, IsFeeblyOpen U ∧ IsFeeblyClosed V ∧ s = U ∩ V :=
  Iff.rfl

/-- A subset $s \subseteq X$ is **$a$-locally closed** if $s = U \cap V$ for some $a$-open set
$U$ and $a$-closed set $V$. -/
def IsALocallyClosed (s : Set X) : Prop :=
  ∃ U V : Set X, IsAOpen U ∧ IsAClosed V ∧ s = U ∩ V

/-- Explicit equational unfolding of `IsALocallyClosed`. -/
lemma isALocallyClosed_def (s : Set X) :
    IsALocallyClosed s = (∃ U V : Set X, IsAOpen U ∧ IsAClosed V ∧ s = U ∩ V) :=
  rfl

/-- Unfolding characterization of `IsALocallyClosed`. -/
@[simp]
lemma isALocallyClosed_iff {s : Set X} :
    IsALocallyClosed s ↔ ∃ U V : Set X, IsAOpen U ∧ IsAClosed V ∧ s = U ∩ V :=
  Iff.rfl

/-- A subset $s \subseteq X$ is **$a$-locally open** if its complement $s^c$ is $a$-locally
closed. -/
def IsALocallyOpen (s : Set X) : Prop :=
  IsALocallyClosed sᶜ

/-- Explicit equational unfolding of `IsALocallyOpen`. -/
lemma isALocallyOpen_def (s : Set X) : IsALocallyOpen s = IsALocallyClosed sᶜ :=
  rfl

/-- Unfolding characterization of `IsALocallyOpen`. -/
@[simp]
lemma isALocallyOpen_iff {s : Set X} : IsALocallyOpen s ↔ IsALocallyClosed sᶜ :=
  Iff.rfl

end LocallyClosedVariants

section DensityAndSubmaximality

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$e$-dense** if $e\text{-}\mathrm{cl}(A) = X$. -/
def IsEDense (A : Set X) : Prop :=
  eClosure A = Set.univ

/-- Explicit equational unfolding of `IsEDense`. -/
lemma isEDense_def (A : Set X) : IsEDense A = (eClosure A = Set.univ) :=
  rfl

/-- Unfolding characterization of `IsEDense`. -/
@[simp]
lemma isEDense_iff {A : Set X} : IsEDense A ↔ eClosure A = Set.univ :=
  Iff.rfl

/-- A subset $A \subseteq X$ is **$a$-dense** if $a\text{-}\mathrm{cl}(A) = X$. -/
def IsADense (A : Set X) : Prop :=
  aClosure A = Set.univ

/-- Explicit equational unfolding of `IsADense`. -/
lemma isADense_def (A : Set X) : IsADense A = (aClosure A = Set.univ) :=
  rfl

/-- Unfolding characterization of `IsADense`. -/
@[simp]
lemma isADense_iff {A : Set X} : IsADense A ↔ aClosure A = Set.univ :=
  Iff.rfl

/-- Two subsets $A, B \subseteq X$ are **$a$-separated** if
$A \cap a\text{-}\mathrm{cl}(B) = \emptyset$ and $B \cap a\text{-}\mathrm{cl}(A) = \emptyset$. -/
def IsASeparated (A B : Set X) : Prop :=
  Disjoint A (aClosure B) ∧ Disjoint B (aClosure A)

/-- Explicit equational unfolding of `IsASeparated`. -/
lemma isASeparated_def (A B : Set X) :
    IsASeparated A B = (Disjoint A (aClosure B) ∧ Disjoint B (aClosure A)) :=
  rfl

/-- Unfolding characterization of `IsASeparated`. -/
@[simp]
lemma isASeparated_iff {A B : Set X} :
    IsASeparated A B ↔ Disjoint A (aClosure B) ∧ Disjoint B (aClosure A) :=
  Iff.rfl

end DensityAndSubmaximality

section SpaceProperties

/-- A topological space $X$ is **submaximal** if every dense subset of $X$ is open. -/
def IsSubmaximal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, Dense A → IsOpen A

/-- Explicit equational unfolding of `IsSubmaximal`. -/
lemma isSubmaximal_def (X : Type*) [TopologicalSpace X] :
    IsSubmaximal X = (∀ A : Set X, Dense A → IsOpen A) :=
  rfl

/-- Unfolding characterization of `IsSubmaximal`. -/
@[simp]
lemma isSubmaximal_iff (X : Type*) [TopologicalSpace X] :
    IsSubmaximal X ↔ ∀ A : Set X, Dense A → IsOpen A :=
  Iff.rfl

/-- A topological space $X$ is **$e$-submaximal** if every $e$-dense subset of $X$ is $e$-open. -/
def IsESubmaximal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsEDense A → IsEOpen A

/-- Explicit equational unfolding of `IsESubmaximal`. -/
lemma isESubmaximal_def (X : Type*) [TopologicalSpace X] :
    IsESubmaximal X = (∀ A : Set X, IsEDense A → IsEOpen A) :=
  rfl

/-- Unfolding characterization of `IsESubmaximal`. -/
@[simp]
lemma isESubmaximal_iff (X : Type*) [TopologicalSpace X] :
    IsESubmaximal X ↔ ∀ A : Set X, IsEDense A → IsEOpen A :=
  Iff.rfl

/-- A topological space $X$ is **$a$-submaximal** if every $a$-dense subset of $X$ is $a$-open. -/
def IsASubmaximal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsADense A → IsAOpen A

/-- Explicit equational unfolding of `IsASubmaximal`. -/
lemma isASubmaximal_def (X : Type*) [TopologicalSpace X] :
    IsASubmaximal X = (∀ A : Set X, IsADense A → IsAOpen A) :=
  rfl

/-- Unfolding characterization of `IsASubmaximal`. -/
@[simp]
lemma isASubmaximal_iff (X : Type*) [TopologicalSpace X] :
    IsASubmaximal X ↔ ∀ A : Set X, IsADense A → IsAOpen A :=
  Iff.rfl

/-- A topological space $X$ is an **$a$-space** if every $a$-open subset is open
(so $\tau = \tau^a$). -/
def IsASpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsAOpen U ↔ IsOpen U

/-- Explicit equational unfolding of `IsASpace`. -/
lemma isASpace_def (X : Type*) [TopologicalSpace X] :
    IsASpace X = (∀ U : Set X, IsAOpen U ↔ IsOpen U) :=
  rfl

/-- Unfolding characterization of `IsASpace`. -/
@[simp]
lemma isASpace_iff (X : Type*) [TopologicalSpace X] :
    IsASpace X ↔ ∀ U : Set X, IsAOpen U ↔ IsOpen U :=
  Iff.rfl

/-- A topological space $X$ is an **$e$-space** if every $e$-open subset is open
(so $\tau = \tau^e$). -/
def IsESpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsEOpen U ↔ IsOpen U

/-- Explicit equational unfolding of `IsESpace`. -/
lemma isESpace_def (X : Type*) [TopologicalSpace X] :
    IsESpace X = (∀ U : Set X, IsEOpen U ↔ IsOpen U) :=
  rfl

/-- Unfolding characterization of `IsESpace`. -/
@[simp]
lemma isESpace_iff (X : Type*) [TopologicalSpace X] :
    IsESpace X ↔ ∀ U : Set X, IsEOpen U ↔ IsOpen U :=
  Iff.rfl

end SpaceProperties

end Papers.arxiv_2408_03169
