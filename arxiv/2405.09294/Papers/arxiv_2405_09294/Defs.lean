module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Ayhan, "Strong Forms of Weakly
   e-continuous Functions", arXiv:2405.09294, https://arxiv.org/abs/2405.09294. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09294.Preliminaries

/-!
# Generalized Continuity, Separation, Graph, and Compactness Definitions

This module formalizes Definition 2.1 (`\label{2}`, `sample-BSPM.tex:72-86`) and the core
definitions of Sections 3 and 4 of B. S. Ayhan, *Strong Forms of Weakly $e$-continuous Functions*
(`arXiv:2405.09294v1`).

## Main Definitions

- Definition 2.1 (`\label{2}`, `sample-BSPM.tex:72-86`): all twelve generalized continuity classes
  (`IsEContinuous`, `IsStronglyThetaContinuous`, `IsStronglyThetaSemiContinuous`,
  `IsStronglyThetaPrecontinuous`, `IsStronglyThetaBContinuous`, `IsStronglyThetaEContinuous`,
  `IsWeaklyClopen`, `IsWeaklyBContinuous`, `IsWeaklyAContinuous`, `IsWeaklyEContinuous`,
  `IsWeaklyBRContinuous`, `IsBRContinuous`).
- Definition 3.1 (`\label{1}`, `sample-BSPM.tex:91-93`): `IsWeaklyERContinuousAt` and
  `IsWeaklyERContinuous`.
- Definition 3.2 (`\label{11}`, `sample-BSPM.tex:95-98`): `IsERContinuous`.
- Definition 3.3 (`sample-BSPM.tex:345-347`): `IsContraEThetaContinuous`.
- Definition 4.1 (`sample-BSPM.tex:557-559`): `IsEConnectedSpace`.
- Definition 4.2 (`sample-BSPM.tex:601-607`): `IsUrysohnSpace` (with
  `isUrysohnSpace_iff_t25Space`), `IsClopenT2Space`, `IsERT1Space`, `IsERT2Space`.
- Definition 4.3 (`\label{9}`, `sample-BSPM.tex:812-814`): `functionGraph`, `graphFunction`,
  `HasERGraph`.
- Definition 4.4 (`sample-BSPM.tex:883-885`): `IsERCompactRelativeTo`, `IsERCompactSpace`.
-/

public section

namespace Papers.arxiv_2405_09294

open Set TopologicalSpace

section ContinuityDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Section 2: Definition 2.1 (`\label{2}`, `sample-BSPM.tex:72-86`) -/

/-- **Definition 2.1(a)** (`\label{2}`, `sample-BSPM.tex:74`):
A function $f : X \to Y$ is **$e$-continuous** if the inverse image of every open set is
$e$-open. -/
def IsEContinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsEOpen (f ⁻¹' V)

lemma isEContinuous_def (f : X → Y) :
    IsEContinuous f = (∀ V : Set Y, IsOpen V → IsEOpen (f ⁻¹' V)) := by
  rfl

@[simp]
lemma isEContinuous_iff {f : X → Y} :
    IsEContinuous f ↔ ∀ V : Set Y, IsOpen V → IsEOpen (f ⁻¹' V) := by
  rfl

/-- **Definition 2.1(b)** (`\label{2}`, `sample-BSPM.tex:75`):
A function $f : X \to Y$ is **strongly $\theta$-continuous** if for all $x \in X$ and every open
set $V$ of $Y$ containing $f(x)$, there exists $U \in O(X, x)$ such that
$f[\mathrm{cl}(U)] \subseteq V$. -/
def IsStronglyThetaContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ f '' closure U ⊆ V

lemma isStronglyThetaContinuous_def (f : X → Y) :
    IsStronglyThetaContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ f '' closure U ⊆ V) := by
  rfl

@[simp]
lemma isStronglyThetaContinuous_iff {f : X → Y} :
    IsStronglyThetaContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ f '' closure U ⊆ V := by
  rfl

/-- **Definition 2.1(c)** (`\label{2}`, `sample-BSPM.tex:76`):
A function $f : X \to Y$ is **strongly $\theta$-semicontinuous** if for all $x \in X$ and every
open set $V$ of $Y$ containing $f(x)$, there exists $U \in SO(X, x)$ such that
$f[\mathrm{scl}(U)] \subseteq V$. -/
def IsStronglyThetaSemiContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsSemiOpen U ∧ x ∈ U ∧ f '' semiClosure U ⊆ V

lemma isStronglyThetaSemiContinuous_def (f : X → Y) :
    IsStronglyThetaSemiContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsSemiOpen U ∧ x ∈ U ∧ f '' semiClosure U ⊆ V) := by
  rfl

@[simp]
lemma isStronglyThetaSemiContinuous_iff {f : X → Y} :
    IsStronglyThetaSemiContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsSemiOpen U ∧ x ∈ U ∧ f '' semiClosure U ⊆ V := by
  rfl

/-- **Definition 2.1(d)** (`\label{2}`, `sample-BSPM.tex:77`):
A function $f : X \to Y$ is **strongly $\theta$-precontinuous** if for all $x \in X$ and every open
set $V$ of $Y$ containing $f(x)$, there exists $U \in PO(X, x)$ such that
$f[\mathrm{pcl}(U)] \subseteq V$. -/
def IsStronglyThetaPrecontinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsPreopen U ∧ x ∈ U ∧ f '' preClosure U ⊆ V

lemma isStronglyThetaPrecontinuous_def (f : X → Y) :
    IsStronglyThetaPrecontinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsPreopen U ∧ x ∈ U ∧ f '' preClosure U ⊆ V) := by
  rfl

@[simp]
lemma isStronglyThetaPrecontinuous_iff {f : X → Y} :
    IsStronglyThetaPrecontinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsPreopen U ∧ x ∈ U ∧ f '' preClosure U ⊆ V := by
  rfl

/-- **Definition 2.1(e)** (`\label{2}`, `sample-BSPM.tex:78`):
A function $f : X \to Y$ is **strongly $\theta$-$b$-continuous** if for all $x \in X$ and every
open set $V$ of $Y$ containing $f(x)$, there exists $U \in BO(X, x)$ such that
$f[\mathrm{bcl}(U)] \subseteq V$. -/
def IsStronglyThetaBContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsBOpen U ∧ x ∈ U ∧ f '' bClosure U ⊆ V

lemma isStronglyThetaBContinuous_def (f : X → Y) :
    IsStronglyThetaBContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsBOpen U ∧ x ∈ U ∧ f '' bClosure U ⊆ V) := by
  rfl

@[simp]
lemma isStronglyThetaBContinuous_iff {f : X → Y} :
    IsStronglyThetaBContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsBOpen U ∧ x ∈ U ∧ f '' bClosure U ⊆ V := by
  rfl

/-- **Definition 2.1(f)** (`\label{2}`, `sample-BSPM.tex:79`):
A function $f : X \to Y$ is **strongly $\theta$-$e$-continuous** if for all $x \in X$ and every
open set $V$ of $Y$ containing $f(x)$, there exists $U \in eO(X, x)$ such that
$f[e\text{-}\mathrm{cl}(U)] \subseteq V$. -/
def IsStronglyThetaEContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ f '' eClosure U ⊆ V

lemma isStronglyThetaEContinuous_def (f : X → Y) :
    IsStronglyThetaEContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ f '' eClosure U ⊆ V) := by
  rfl

@[simp]
lemma isStronglyThetaEContinuous_iff {f : X → Y} :
    IsStronglyThetaEContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ f '' eClosure U ⊆ V := by
  rfl

/-- **Definition 2.1(g)** (`\label{2}`, `sample-BSPM.tex:80`):
A function $f : X \to Y$ is **weakly clopen** if for all $x \in X$ and every open set $V$ of $Y$
containing $f(x)$, there exists $U \in CO(X, x)$ such that $f[U] \subseteq \mathrm{cl}(V)$. -/
def IsWeaklyClopen (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ f '' U ⊆ closure V

lemma isWeaklyClopen_def (f : X → Y) :
    IsWeaklyClopen f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ f '' U ⊆ closure V) := by
  rfl

@[simp]
lemma isWeaklyClopen_iff {f : X → Y} :
    IsWeaklyClopen f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  rfl

/-- **Definition 2.1(h)** (`\label{2}`, `sample-BSPM.tex:81`):
A function $f : X \to Y$ is **weakly $b$-continuous** if for all $x \in X$ and every open set $V$
of $Y$ containing $f(x)$, there exists $U \in BO(X, x)$ such that
$f[U] \subseteq \mathrm{cl}(V)$. -/
def IsWeaklyBContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsBOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V

lemma isWeaklyBContinuous_def (f : X → Y) :
    IsWeaklyBContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsBOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V) := by
  rfl

@[simp]
lemma isWeaklyBContinuous_iff {f : X → Y} :
    IsWeaklyBContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsBOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  rfl

/-- **Definition 2.1(i)** (`\label{2}`, `sample-BSPM.tex:82`):
A function $f : X \to Y$ is **weakly $a$-continuous** if for all $x \in X$ and every open set $V$
of $Y$ containing $f(x)$, there exists $U \in aO(X, x)$ such that
$f[U] \subseteq \mathrm{cl}(V)$. -/
def IsWeaklyAContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsAOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V

lemma isWeaklyAContinuous_def (f : X → Y) :
    IsWeaklyAContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsAOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V) := by
  rfl

@[simp]
lemma isWeaklyAContinuous_iff {f : X → Y} :
    IsWeaklyAContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsAOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  rfl

/-- **Definition 2.1(j)** (`\label{2}`, `sample-BSPM.tex:83`):
A function $f : X \to Y$ is **weakly $e$-continuous** if for all $x \in X$ and every open set $V$
of $Y$ containing $f(x)$, there exists $U \in eO(X, x)$ such that
$f[U] \subseteq \mathrm{cl}(V)$. -/
def IsWeaklyEContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V

lemma isWeaklyEContinuous_def (f : X → Y) :
    IsWeaklyEContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V) := by
  rfl

@[simp]
lemma isWeaklyEContinuous_iff {f : X → Y} :
    IsWeaklyEContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  rfl

/-- **Definition 2.1(k)** (`\label{2}`, `sample-BSPM.tex:84`):
A function $f : X \to Y$ is **weakly $BR$-continuous** if for all $x \in X$ and every open set $V$
of $Y$ containing $f(x)$, there exists $U \in BR(X, x)$ such that
$f[U] \subseteq \mathrm{cl}(V)$. -/
def IsWeaklyBRContinuous (f : X → Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsBRegular U ∧ x ∈ U ∧ f '' U ⊆ closure V

lemma isWeaklyBRContinuous_def (f : X → Y) :
    IsWeaklyBRContinuous f = (∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsBRegular U ∧ x ∈ U ∧ f '' U ⊆ closure V) := by
  rfl

@[simp]
lemma isWeaklyBRContinuous_iff {f : X → Y} :
    IsWeaklyBRContinuous f ↔ ∀ x : X, ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsBRegular U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  rfl

/-- **Definition 2.1(l)** (`\label{2}`, `sample-BSPM.tex:85`):
A function $f : X \to Y$ is **$BR$-continuous** if $f^{-1}[V]$ is $b$-regular in $X$ for every open
set $V$ of $Y$. -/
def IsBRContinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsBRegular (f ⁻¹' V)

lemma isBRContinuous_def (f : X → Y) :
    IsBRContinuous f = (∀ V : Set Y, IsOpen V → IsBRegular (f ⁻¹' V)) := by
  rfl

@[simp]
lemma isBRContinuous_iff {f : X → Y} :
    IsBRContinuous f ↔ ∀ V : Set Y, IsOpen V → IsBRegular (f ⁻¹' V) := by
  rfl

/-! ### Section 3: Core Definitions (Definitions 3.1, 3.2, 3.3) -/

/-- **Definition 3.1** (`\label{1}`, `sample-BSPM.tex:91-93`):
A function $f : X \to Y$ is **weakly $eR$-continuous at $x \in X$** if for each open set $V$
containing $f(x)$, there exists an $e$-regular set $U$ in $X$ containing $x$ such that
$f[U] \subseteq \mathrm{cl}(V)$. -/
def IsWeaklyERContinuousAt (f : X → Y) (x : X) : Prop :=
  ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ U : Set X, IsERegular U ∧ x ∈ U ∧ f '' U ⊆ closure V

lemma isWeaklyERContinuousAt_def (f : X → Y) (x : X) :
    IsWeaklyERContinuousAt f x = (∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsERegular U ∧ x ∈ U ∧ f '' U ⊆ closure V) := by
  rfl

@[simp]
lemma isWeaklyERContinuousAt_iff {f : X → Y} {x : X} :
    IsWeaklyERContinuousAt f x ↔ ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsERegular U ∧ x ∈ U ∧ f '' U ⊆ closure V := by
  rfl

/-- **Definition 3.1** (`\label{1}`, `sample-BSPM.tex:91-93`):
A function $f : X \to Y$ is **weakly $eR$-continuous** if it is weakly $eR$-continuous at every
$x \in X$. -/
def IsWeaklyERContinuous (f : X → Y) : Prop :=
  ∀ x : X, IsWeaklyERContinuousAt f x

lemma isWeaklyERContinuous_def (f : X → Y) :
    IsWeaklyERContinuous f = (∀ x : X, IsWeaklyERContinuousAt f x) := by
  rfl

@[simp]
lemma isWeaklyERContinuous_iff {f : X → Y} :
    IsWeaklyERContinuous f ↔ ∀ x : X, IsWeaklyERContinuousAt f x := by
  rfl

/-- **Definition 3.2** (`\label{11}`, `sample-BSPM.tex:95-98`):
A function $f : X \to Y$ is **$eR$-continuous** if $f^{-1}(V)$ is $e$-regular in $X$ for every open
set $V$ of $Y$. -/
def IsERContinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsERegular (f ⁻¹' V)

lemma isERContinuous_def (f : X → Y) :
    IsERContinuous f = (∀ V : Set Y, IsOpen V → IsERegular (f ⁻¹' V)) := by
  rfl

@[simp]
lemma isERContinuous_iff {f : X → Y} :
    IsERContinuous f ↔ ∀ V : Set Y, IsOpen V → IsERegular (f ⁻¹' V) := by
  rfl

/-- **Definition 3.3** (`sample-BSPM.tex:345-347`):
A function $f : X \to Y$ is **contra $e\theta$-continuous** if $f^{-1}[V]$ is $e$-$\theta$-closed in
$X$ for every open set $V$ of $Y$. -/
def IsContraEThetaContinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsEThetaClosed (f ⁻¹' V)

lemma isContraEThetaContinuous_def (f : X → Y) :
    IsContraEThetaContinuous f = (∀ V : Set Y, IsOpen V → IsEThetaClosed (f ⁻¹' V)) := by
  rfl

@[simp]
lemma isContraEThetaContinuous_iff {f : X → Y} :
    IsContraEThetaContinuous f ↔ ∀ V : Set Y, IsOpen V → IsEThetaClosed (f ⁻¹' V) := by
  rfl

end ContinuityDefs

/-! ### Section 4: Core Definitions (Definitions 4.1, 4.2, 4.3, 4.4) -/

section SpaceAndGraphDefs

/-- **Definition 4.1** (`sample-BSPM.tex:557-559`):
A space $X$ is **$e$-connected** if $X$ is not the union of two disjoint nonempty $e$-open sets. -/
def IsEConnectedSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ¬ ∃ U V : Set X, IsEOpen U ∧ IsEOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
    Disjoint U V ∧ U ∪ V = Set.univ

lemma isEConnectedSpace_def (X : Type*) [TopologicalSpace X] :
    IsEConnectedSpace X = (¬ ∃ U V : Set X, IsEOpen U ∧ IsEOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = Set.univ) := by
  rfl

@[simp]
lemma isEConnectedSpace_iff {X : Type*} [TopologicalSpace X] :
    IsEConnectedSpace X ↔ ¬ ∃ U V : Set X, IsEOpen U ∧ IsEOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = Set.univ := by
  rfl

/-- **Definition 4.2(1)** (`sample-BSPM.tex:603`):
A space $X$ is **Urysohn** if for all distinct points $x, y \in X$, there exist open sets $U, V$
such that $x \in U$, $y \in V$, and $\mathrm{cl}(U) \cap \mathrm{cl}(V) = \emptyset$. This
coincides with Mathlib's canonical `T25Space X`. -/
def IsUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
    Disjoint (closure U) (closure V)

lemma isUrysohnSpace_def (X : Type*) [TopologicalSpace X] :
    IsUrysohnSpace X = (∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint (closure U) (closure V)) := by
  rfl

@[simp]
lemma isUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    IsUrysohnSpace X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint (closure U) (closure V) := by
  rfl

/-- Equivalence between `IsUrysohnSpace X` (Definition 4.2(1)) and Mathlib's canonical
`T25Space X`. -/
theorem isUrysohnSpace_iff_t25Space {X : Type*} [TopologicalSpace X] :
    IsUrysohnSpace X ↔ T25Space X := by
  rw [isUrysohnSpace_iff]
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_⟩
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := h hxy
    rw [((nhds_basis_opens x).lift'_closure.disjoint_iff (nhds_basis_opens y).lift'_closure)]
    exact ⟨U, ⟨hxU, hU⟩, V, ⟨hyV, hV⟩, hdisj⟩
  · intro _ x y hxy
    obtain ⟨U, hxU, hU, V, hyV, hV, hUV⟩ := exists_open_nhds_disjoint_closure hxy
    exact ⟨U, V, hU, hV, hxU, hyV, hUV⟩

/-- **Definition 4.2(2)** (`sample-BSPM.tex:604`):
A space $X$ is **clopen $T_2$** if for all distinct points $x, y \in X$, there exist disjoint clopen
sets $U, V$ of $X$ such that $x \in U$ and $y \in V$. -/
def IsClopenT2Space (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsClopen U ∧ IsClopen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

lemma isClopenT2Space_def (X : Type*) [TopologicalSpace X] :
    IsClopenT2Space X = (∀ ⦃x y : X⦄, x ≠ y →
      ∃ U V : Set X, IsClopen U ∧ IsClopen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) := by
  rfl

@[simp]
lemma isClopenT2Space_iff {X : Type*} [TopologicalSpace X] :
    IsClopenT2Space X ↔ ∀ ⦃x y : X⦄, x ≠ y →
      ∃ U V : Set X, IsClopen U ∧ IsClopen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  rfl

/-- **Definition 4.2(3)** (`sample-BSPM.tex:605`):
A space $X$ is **$eR$-$T_1$** if for all distinct points $x, y \in X$, there exist $e$-regular sets
$U, V$ of $X$ containing $x$ and $y$, respectively, such that $y \notin U$ and $x \notin V$. -/
def IsERT1Space (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsERegular U ∧ IsERegular V ∧
    x ∈ U ∧ y ∈ V ∧ y ∉ U ∧ x ∉ V

lemma isERT1Space_def (X : Type*) [TopologicalSpace X] :
    IsERT1Space X = (∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsERegular U ∧ IsERegular V ∧
      x ∈ U ∧ y ∈ V ∧ y ∉ U ∧ x ∉ V) := by
  rfl

@[simp]
lemma isERT1Space_iff {X : Type*} [TopologicalSpace X] :
    IsERT1Space X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsERegular U ∧ IsERegular V ∧
      x ∈ U ∧ y ∈ V ∧ y ∉ U ∧ x ∉ V := by
  rfl

/-- **Definition 4.2(4)** (`sample-BSPM.tex:606`):
A space $X$ is **$eR$-$T_2$** if for all distinct points $x, y \in X$, there exist disjoint
$e$-regular sets $U, V$ of $X$ such that $x \in U$ and $y \in V$. -/
def IsERT2Space (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U V : Set X, IsERegular U ∧ IsERegular V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

lemma isERT2Space_def (X : Type*) [TopologicalSpace X] :
    IsERT2Space X = (∀ ⦃x y : X⦄, x ≠ y →
      ∃ U V : Set X, IsERegular U ∧ IsERegular V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) := by
  rfl

@[simp]
lemma isERT2Space_iff {X : Type*} [TopologicalSpace X] :
    IsERT2Space X ↔ ∀ ⦃x y : X⦄, x ≠ y →
      ∃ U V : Set X, IsERegular U ∧ IsERegular V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  rfl

/-- The **graph** $G(f) = \{(x, f(x)) \mid x \in X\} \subseteq X \times Y$ of a function
$f : X \to Y$ (`sample-BSPM.tex:789`). -/
def functionGraph {X Y : Type*} (f : X → Y) : Set (X × Y) :=
  {p : X × Y | p.2 = f p.1}

lemma functionGraph_def {X Y : Type*} (f : X → Y) :
    functionGraph f = {p : X × Y | p.2 = f p.1} := by
  rfl

@[simp]
lemma mem_functionGraph_iff {X Y : Type*} {f : X → Y} {p : X × Y} :
    p ∈ functionGraph f ↔ p.2 = f p.1 := by
  rfl

/-- The **graph function** $g : X \to X \times Y$, $x \mapsto (x, f(x))$ (`sample-BSPM.tex:791`). -/
def graphFunction {X Y : Type*} (f : X → Y) (x : X) : X × Y :=
  (x, f x)

lemma graphFunction_def {X Y : Type*} (f : X → Y) :
    graphFunction f = fun x ↦ (x, f x) := by
  rfl

@[simp]
lemma graphFunction_apply {X Y : Type*} (f : X → Y) (x : X) :
    graphFunction f x = (x, f x) := by
  rfl

/-- **Definition 4.3** (`\label{9}`, `sample-BSPM.tex:812-814`):
A function $f : X \to Y$ **has an $er$-graph** if for all $(x, y) \notin G(f)$, there exist
$U \in eR(X, x)$ and $V \in O(Y, y)$ such that $(U \times \mathrm{cl}(V)) \cap G(f) = \emptyset$. -/
def HasERGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, ∀ y : Y, (x, y) ∉ functionGraph f →
    ∃ U : Set X, ∃ V : Set Y, IsERegular U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      (U ×ˢ closure V) ∩ functionGraph f = ∅

lemma hasERGraph_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    HasERGraph f = (∀ x : X, ∀ y : Y, (x, y) ∉ functionGraph f →
      ∃ U : Set X, ∃ V : Set Y, IsERegular U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
        (U ×ˢ closure V) ∩ functionGraph f = ∅) := by
  rfl

@[simp]
lemma hasERGraph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    HasERGraph f ↔ ∀ x : X, ∀ y : Y, (x, y) ∉ functionGraph f →
      ∃ U : Set X, ∃ V : Set Y, IsERegular U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
        (U ×ˢ closure V) ∩ functionGraph f = ∅ := by
  rfl

/-- **Definition 4.4** (`sample-BSPM.tex:883-885`):
A subset $K \subseteq X$ is **$eR$-compact relative to $X$** (`sample-BSPM.tex:888`) if every cover
of $K$ by $e$-regular sets of $X$ has a finite subcover. -/
def IsERCompactRelativeTo {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsERegular U) → K ⊆ ⋃₀ 𝒰 →
    ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒰 ∧ K ⊆ ⋃ U ∈ ℱ, U

lemma isERCompactRelativeTo_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsERCompactRelativeTo K = (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsERegular U) → K ⊆ ⋃₀ 𝒰 →
      ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒰 ∧ K ⊆ ⋃ U ∈ ℱ, U) := by
  rfl

@[simp]
lemma isERCompactRelativeTo_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsERCompactRelativeTo K ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsERegular U) → K ⊆ ⋃₀ 𝒰 →
      ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒰 ∧ K ⊆ ⋃ U ∈ ℱ, U := by
  rfl

/-- Indexed cover elimination for an $eR$-compact subset $K \subseteq X$. -/
theorem IsERCompactRelativeTo.elim_finite_subfamily {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsERCompactRelativeTo K) {ι : Type*} (U : ι → Set X) (hreg : ∀ i, IsERegular (U i))
    (hcov : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i := by
  have hcov' : K ⊆ ⋃₀ Set.range U := by simpa [sUnion_range] using hcov
  obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := isERCompactRelativeTo_iff.mp hK (Set.range U)
    (by rintro _ ⟨i, rfl⟩; exact hreg i) hcov'
  classical
  have hchoose : ∀ V ∈ ℱ, ∃ i : ι, U i = V := fun V hV ↦ hℱ_sub hV
  choose idx hidx using hchoose
  refine ⟨ℱ.attach.image (fun V ↦ idx V.1 V.2), fun x hx ↦ ?_⟩
  rcases mem_iUnion₂.mp (hℱ_cov hx) with ⟨V, hV, hxV⟩
  refine mem_iUnion₂.mpr ⟨idx V hV, Finset.mem_image.mpr ⟨⟨V, hV⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  rwa [hidx V hV]

/-- **Definition 4.4** (`sample-BSPM.tex:883-885`):
A space $X$ is **$eR$-compact** if every cover of $X$ by $e$-regular sets has a finite subcover. -/
def IsERCompactSpace (X : Type*) [TopologicalSpace X] : Prop :=
  IsERCompactRelativeTo (Set.univ : Set X)

lemma isERCompactSpace_def (X : Type*) [TopologicalSpace X] :
    IsERCompactSpace X = IsERCompactRelativeTo (Set.univ : Set X) := by
  rfl

@[simp]
lemma isERCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    IsERCompactSpace X ↔ IsERCompactRelativeTo (Set.univ : Set X) := by
  rfl

end SpaceAndGraphDefs

end Papers.arxiv_2405_09294
