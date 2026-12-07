module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Saravanakumar, M. Arun, "Towards a
   Unified Framework for Bioperations on $e^\star$-Open Sets in Topological Spaces",
   arXiv:2412.12554, https://arxiv.org/abs/2412.12554. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.EStarOpen

/-!
# Bioperations on $e^\star$-Open Sets: Core Definitions and Openness Properties

This module formalizes the foundational definitions and openness theorems of Sections 2 and 3 of
Saravanakumar and Arun, *Towards a Unified Framework for Bioperations on $e^\star$-Open Sets in
Topological Spaces* (`arXiv:2412.12554`), built directly upon the canonical `TopologicalSpace` and
`TopologicalSpace.IsEStarOpen` carriers.

## Main declarations

- `Papers.arxiv_2412_12554.EStarOperation`: operations
  $\gamma : e^\star O(X, \tau) \to \mathcal{P}(X)$ satisfying $U \subseteq U^\gamma$ for every
  $e^\star$-open subset $U \subseteq X$, together with `idOp`, `univOp`, and `closureOp`.
- `Papers.arxiv_2412_12554.IsEStarOpOpen`, `Papers.arxiv_2412_12554.IsEStarOpClosed`,
  `Papers.arxiv_2412_12554.eStarOpClosure`, `Papers.arxiv_2412_12554.eStarOpPreClosure`:
  single-operation $e^\star_\gamma$-open and $e^\star_\gamma$-closed subsets and closures.
- `Papers.arxiv_2412_12554.IsEStarRegularOp`, `Papers.arxiv_2412_12554.IsEStarOpenOp`:
  $e^\star$-regular and $e^\star$-open operations.
- `Papers.arxiv_2412_12554.IsEStarBiopen`, `Papers.arxiv_2412_12554.eStarBiopenTopology`:
  $e^\star_{[\gamma,\gamma']}$-open subsets, arbitrary union stability, finite intersection
  stability under $e^\star$-regular operations, and the induced topology on $X$.
- `Papers.arxiv_2412_12554.IsEStarOpRegularSpace`,
  `Papers.arxiv_2412_12554.IsEStarBiRegularSpace`: $e^\star_\gamma$-regular and
  $e^\star_{[\gamma,\gamma']}$-regular spaces and their characterizations.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2412.12554`, Sections 2–3).
- Section 2 Preliminaries: `EStarOperation`, `IsEStarOpOpen`, `IsEStarOpClosed`, `eStarOpClosure`,
  `eStarOpPreClosure`, `IsBiopen`.
- Section 3 Definitions 3.1–3.2: `IsEStarBiopen`, `IsEStarRegularOp`.
- Proposition 3.1: `IsEStarBiopen.sUnion`, `IsEStarBiopen.iUnion`,
  `IsEStarBiopen.union`.
- Proposition 3.2 and Remark 3.1: `IsEStarRegularOp.inter_isEStarBiopen`,
  `eStarBiopenTopology`.
- Proposition 3.3 (local neighborhood characterization): `isEStarBiopen_iff_forall_exists`.
- Proposition 3.4 ($e^\star_{[\gamma,\gamma']}$-open implies $e^\star$-open under binary
  intersection closure): `IsEStarBiopen.isEStarOpen_of_inter_closed`.
- Remarks 3.2–3.3: `IsEStarOpen.isEStarBiopen_idOp`,
  `isEStarBiopen_idOp_iff_of_inter_closed`, `isEStarOpOpen_idOp_iff`.
- Proposition 3.5 ($[\gamma,\gamma']$-open implies $e^\star_{[\gamma,\gamma']}$-open):
  `IsBiopen.isEStarBiopen`.
- Propositions 3.6–3.7: `IsEStarOpOpen.inter_isEStarBiopen`,
  `IsEStarOpOpen.isEStarBiopen`.
- Proposition 3.8 ($e^\star_\gamma$-open iff $e^\star_{[\gamma, X]}$-open):
  `isEStarBiopen_univOp_iff`.
- Definitions 3.3–3.4, Propositions 3.9–3.11, and Remark 3.5 on $e^\star_\gamma$-regularity and
  $e^\star_{[\gamma,\gamma']}$-regularity: `IsEStarOpRegularSpace`,
  `isEStarOpRegularSpace_iff_eq`, `IsEStarOpRegularSpace.isEStarOpOpen_of_isOpen`,
  `IsEStarBiRegularSpace`, `isEStarBiRegularSpace_iff_subset`,
  `isEStarBiRegularSpace_iff_eq_of_inter_closed`, `isEStarBiRegularSpace_univOp_iff`,
  `IsEStarOpRegularSpace.isEStarBiRegularSpace`.

## Formalization Notes

- In Section 3, the paper asserts
  $e^\star O(X, \tau)_{[\gamma,\gamma']} \subseteq e^\star O(X, \tau)$ (Proposition 3.4)
  and deduces $e^\star O(X, \tau)_{[\mathrm{id},\mathrm{id}']} = e^\star O(X, \tau)$
  (Remarks 3.2–3.3)
  and $e^\star O(X, \tau) = e^\star O(X, \tau)_{[\gamma,\gamma']}$ under
  $e^\star_{[\gamma,\gamma']}$-regularity (Proposition 3.10). Because binary intersections of
  $e^\star$-open sets need not be $e^\star$-open, only the inclusion
  $e^\star O(X, \tau) \subseteq e^\star O(X, \tau)_{[\gamma,\gamma']}$ holds in general; the
  equality holds whenever binary intersections of $e^\star$-open sets are $e^\star$-open
  (`isEStarBiRegularSpace_iff_subset`, `isEStarBiRegularSpace_iff_eq_of_inter_closed`). See
  `README.md#formalization-notes` and `Papers/arxiv_2412_12554/Examples.lean`.
-/

public section

namespace Papers.arxiv_2412_12554

open Set TopologicalSpace

section Operations

/-- An **operation** $\gamma$ on the family $e^\star O(X, \tau)$ of $e^\star$-open subsets of a
topological space $(X, \tau)$ is a mapping $U \mapsto U^\gamma$ satisfying $U \subseteq U^\gamma$
for every $e^\star$-open subset $U \subseteq X$. -/
@[ext]
structure EStarOperation (X : Type*) [TopologicalSpace X] where
  /-- The underlying set mapping $U \mapsto U^\gamma$. -/
  toFun : Set X → Set X
  /-- Extensivity on $e^\star$-open subsets: $U \subseteq U^\gamma$ for every
  $U \in e^\star O(X, \tau)$. -/
  subset_apply : ∀ ⦃U : Set X⦄, IsEStarOpen U → U ⊆ toFun U

variable {X : Type*} [TopologicalSpace X]

/-- Coercion of an `EStarOperation` to its underlying function `Set X → Set X`. -/
scoped instance instCoeFunEStarOperation :
    CoeFun (EStarOperation X) (fun _ ↦ Set X → Set X) where
  coe := EStarOperation.toFun

/-- Simplification of applying an explicitly constructed `EStarOperation`. -/
@[simp]
theorem EStarOperation.coe_mk (f : Set X → Set X)
    (hf : ∀ ⦃U : Set X⦄, IsEStarOpen U → U ⊆ f U) (U : Set X) :
    (EStarOperation.mk f hf) U = f U :=
  rfl

/-- The **identity operation** $\mathrm{id}$ on $e^\star O(X, \tau)$, defined by
$U^{\mathrm{id}} = U$. -/
@[expose]
def EStarOperation.idOp : EStarOperation X where
  toFun := id
  subset_apply _ _ := Subset.rfl

/-- Evaluation of the identity operation `EStarOperation.idOp`. -/
@[simp]
theorem EStarOperation.idOp_apply (U : Set X) : (EStarOperation.idOp : EStarOperation X) U = U :=
  rfl

/-- The **whole-space operation** $X$ on $e^\star O(X, \tau)$, defined by $U^X = X$. -/
@[expose]
def EStarOperation.univOp : EStarOperation X where
  toFun _ := Set.univ
  subset_apply _ _ := subset_univ _

/-- Evaluation of the whole-space operation `EStarOperation.univOp`. -/
@[simp]
theorem EStarOperation.univOp_apply (U : Set X) :
    (EStarOperation.univOp : EStarOperation X) U = Set.univ :=
  rfl

/-- The **closure operation** on $e^\star O(X, \tau)$, defined by $U^\gamma = \overline{U}$. -/
@[expose]
def EStarOperation.closureOp : EStarOperation X where
  toFun := closure
  subset_apply _ _ := subset_closure

/-- Evaluation of the closure operation `EStarOperation.closureOp`. -/
@[simp]
theorem EStarOperation.closureOp_apply (U : Set X) :
    (EStarOperation.closureOp : EStarOperation X) U = closure U :=
  rfl

end Operations

section SingleOperation

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$e^\star_\gamma$-open** if for every $x \in A$, there exists an
$e^\star$-open subset $U \subseteq X$ such that $x \in U$ and $U^\gamma \subseteq A$. -/
@[expose]
def IsEStarOpOpen (γ : EStarOperation X) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ γ U ⊆ A

/-- Explicit equational unfolding of `IsEStarOpOpen`. -/
lemma isEStarOpOpen_def (γ : EStarOperation X) (A : Set X) :
    IsEStarOpOpen γ A = (∀ x ∈ A, ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ γ U ⊆ A) :=
  rfl

/-- Unfolding characterization of `IsEStarOpOpen`. -/
@[simp, grind =]
lemma isEStarOpOpen_iff {γ : EStarOperation X} {A : Set X} :
    IsEStarOpOpen γ A ↔ ∀ x ∈ A, ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ γ U ⊆ A :=
  Iff.rfl

/-- The empty subset is $e^\star_\gamma$-open for every operation $\gamma$. -/
theorem isEStarOpOpen_empty (γ : EStarOperation X) : IsEStarOpOpen γ (∅ : Set X) :=
  fun _ hx ↦ False.elim hx

/-- The whole space `Set.univ` is $e^\star_\gamma$-open for every operation $\gamma$. -/
theorem isEStarOpOpen_univ (γ : EStarOperation X) : IsEStarOpOpen γ (Set.univ : Set X) :=
  fun _ _ ↦ ⟨Set.univ, isEStarOpen_univ, mem_univ _, subset_univ _⟩

/-- Every $e^\star_\gamma$-open subset is $e^\star$-open. -/
theorem IsEStarOpOpen.isEStarOpen {γ : EStarOperation X} {A : Set X} (hA : IsEStarOpOpen γ A) :
    IsEStarOpen A := by
  have hEq : A = ⋃₀ {U : Set X | IsEStarOpen U ∧ U ⊆ A} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hU ↦ hU.2)
    obtain ⟨U, hU, hxU, hγU⟩ := hA x hx
    exact ⟨U, ⟨hU, (γ.subset_apply hU).trans hγU⟩, hxU⟩
  rw [hEq]
  exact IsEStarOpen.sUnion fun _ hU ↦ hU.1

/-- A subset is $e^\star_{\mathrm{id}}$-open if and only if it is $e^\star$-open. -/
theorem isEStarOpOpen_idOp_iff {A : Set X} :
    IsEStarOpOpen (EStarOperation.idOp : EStarOperation X) A ↔ IsEStarOpen A :=
  ⟨IsEStarOpOpen.isEStarOpen, fun hA _ hx ↦ ⟨A, hA, hx, Subset.rfl⟩⟩

/-- A subset $F \subseteq X$ is **$e^\star_\gamma$-closed** if its complement $F^c$ is
$e^\star_\gamma$-open. -/
@[expose]
def IsEStarOpClosed (γ : EStarOperation X) (F : Set X) : Prop :=
  IsEStarOpOpen γ Fᶜ

/-- Explicit equational unfolding of `IsEStarOpClosed`. -/
lemma isEStarOpClosed_def (γ : EStarOperation X) (F : Set X) :
    IsEStarOpClosed γ F = IsEStarOpOpen γ Fᶜ :=
  rfl

/-- Unfolding characterization of `IsEStarOpClosed`. -/
@[simp, grind =]
lemma isEStarOpClosed_iff {γ : EStarOperation X} {F : Set X} :
    IsEStarOpClosed γ F ↔ IsEStarOpOpen γ Fᶜ :=
  Iff.rfl

/-- The **$e^\star_\gamma$-closure** $e^\star_\gamma\text{-}\mathrm{Cl}(A)$ of $A \subseteq X$ is
the intersection of all $e^\star_\gamma$-closed subsets containing $A$. -/
@[expose]
def eStarOpClosure (γ : EStarOperation X) (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsEStarOpClosed γ F ∧ A ⊆ F}

/-- Explicit equational unfolding of `eStarOpClosure`. -/
lemma eStarOpClosure_def (γ : EStarOperation X) (A : Set X) :
    eStarOpClosure γ A = ⋂₀ {F : Set X | IsEStarOpClosed γ F ∧ A ⊆ F} :=
  rfl

/-- The operator $e^\star\mathrm{Cl}_\gamma(A)$ consists of all points $x \in X$ such that
$U^\gamma \cap A \neq \emptyset$ for every $e^\star$-open set $U$ containing $x$. -/
@[expose]
def eStarOpPreClosure (γ : EStarOperation X) (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsEStarOpen U → x ∈ U → (γ U ∩ A).Nonempty}

/-- Explicit equational unfolding of `eStarOpPreClosure`. -/
lemma eStarOpPreClosure_def (γ : EStarOperation X) (A : Set X) :
    eStarOpPreClosure γ A = {x : X | ∀ U : Set X, IsEStarOpen U → x ∈ U → (γ U ∩ A).Nonempty} :=
  rfl

/-- Membership characterization of `eStarOpPreClosure`. -/
@[simp, grind =]
lemma mem_eStarOpPreClosure_iff {γ : EStarOperation X} {A : Set X} {x : X} :
    x ∈ eStarOpPreClosure γ A ↔ ∀ U : Set X, IsEStarOpen U → x ∈ U → (γ U ∩ A).Nonempty :=
  Iff.rfl

/-- An operation $\gamma$ on $e^\star O(X, \tau)$ is **$e^\star$-regular** if for every
$x \in X$ and every pair of $e^\star$-open sets $U, V$ containing $x$, there exists an
$e^\star$-open set $W$ containing $x$ such that $W^\gamma \subseteq U^\gamma \cap V^\gamma$. -/
@[expose]
def IsEStarRegularOp (γ : EStarOperation X) : Prop :=
  ∀ (x : X) (U V : Set X), IsEStarOpen U → IsEStarOpen V → x ∈ U → x ∈ V →
    ∃ W : Set X, IsEStarOpen W ∧ x ∈ W ∧ γ W ⊆ γ U ∩ γ V

/-- Explicit equational unfolding of `IsEStarRegularOp`. -/
lemma isEStarRegularOp_def (γ : EStarOperation X) :
    IsEStarRegularOp γ =
      (∀ (x : X) (U V : Set X), IsEStarOpen U → IsEStarOpen V → x ∈ U → x ∈ V →
        ∃ W : Set X, IsEStarOpen W ∧ x ∈ W ∧ γ W ⊆ γ U ∩ γ V) :=
  rfl

/-- An operation $\gamma$ on $e^\star O(X, \tau)$ is **$e^\star$-open** if for every $x \in X$
and every $e^\star$-open set $U$ containing $x$, there exists an $e^\star_\gamma$-open set $V$
such that $x \in V$ and $V \subseteq U^\gamma$. -/
@[expose]
def IsEStarOpenOp (γ : EStarOperation X) : Prop :=
  ∀ (x : X) (U : Set X), IsEStarOpen U → x ∈ U →
    ∃ V : Set X, IsEStarOpOpen γ V ∧ x ∈ V ∧ V ⊆ γ U

/-- Explicit equational unfolding of `IsEStarOpenOp`. -/
lemma isEStarOpenOp_def (γ : EStarOperation X) :
    IsEStarOpenOp γ =
      (∀ (x : X) (U : Set X), IsEStarOpen U → x ∈ U →
        ∃ V : Set X, IsEStarOpOpen γ V ∧ x ∈ V ∧ V ⊆ γ U) :=
  rfl

/-- The identity operation `EStarOperation.idOp` is $e^\star$-open. -/
theorem isEStarOpenOp_idOp : IsEStarOpenOp (EStarOperation.idOp : EStarOperation X) :=
  fun _ U hU hxU ↦ ⟨U, isEStarOpOpen_idOp_iff.mpr hU, hxU, Subset.rfl⟩

/-- The whole-space operation `EStarOperation.univOp` is $e^\star$-open. -/
theorem isEStarOpenOp_univOp : IsEStarOpenOp (EStarOperation.univOp : EStarOperation X) :=
  fun x _ _ _ ↦ ⟨Set.univ, isEStarOpOpen_univ _, mem_univ x, subset_univ _⟩

/-- A topological space $(X, \tau)$ is **$e^\star_\gamma$-regular** if for every $x \in X$ and
every $e^\star$-open set $V$ containing $x$, there exists an $e^\star$-open set $U$ containing $x$
such that $U^\gamma \subseteq V$. -/
@[expose]
def IsEStarOpRegularSpace (γ : EStarOperation X) : Prop :=
  ∀ (x : X) (V : Set X), IsEStarOpen V → x ∈ V →
    ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ γ U ⊆ V

/-- Explicit equational unfolding of `IsEStarOpRegularSpace`. -/
lemma isEStarOpRegularSpace_def (γ : EStarOperation X) :
    IsEStarOpRegularSpace γ =
      (∀ (x : X) (V : Set X), IsEStarOpen V → x ∈ V →
        ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ γ U ⊆ V) :=
  rfl

/-- A space $(X, \tau)$ is $e^\star_\gamma$-regular if and only if
$e^\star O(X, \tau) = e^\star O(X, \tau)_\gamma$. -/
theorem isEStarOpRegularSpace_iff_eq {γ : EStarOperation X} :
    IsEStarOpRegularSpace γ ↔ {A : Set X | IsEStarOpen A} = {A : Set X | IsEStarOpOpen γ A} := by
  refine ⟨fun hreg ↦ Subset.antisymm (fun A hA x hx ↦ hreg x A hA hx) ?_, ?_⟩
  · exact fun A hA ↦ hA.isEStarOpen
  · intro heq x V hV hxV
    have hV' : V ∈ {A : Set X | IsEStarOpOpen γ A} := heq ▸ hV
    exact hV' x hxV

/-- If $(X, \tau)$ is $e^\star_\gamma$-regular, then every open subset of $X$ is
$e^\star_\gamma$-open. -/
theorem IsEStarOpRegularSpace.isEStarOpOpen_of_isOpen {γ : EStarOperation X}
    (hreg : IsEStarOpRegularSpace γ) {U : Set X} (hU : IsOpen U) : IsEStarOpOpen γ U :=
  fun x hx ↦ hreg x U hU.isEStarOpen hx

end SingleOperation

section Biopen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$e^\star_{[\gamma,\gamma']}$-open** if for every $x \in A$, there
exist $e^\star$-open subsets $U, V \subseteq X$ containing $x$ such that
$U^\gamma \cap V^{\gamma'} \subseteq A$. In particular, $\emptyset$ is vacuously
$e^\star_{[\gamma,\gamma']}$-open. -/
@[expose]
def IsEStarBiopen (γ γ' : EStarOperation X) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ x ∈ U ∧ x ∈ V ∧ γ U ∩ γ' V ⊆ A

/-- Explicit equational unfolding of `IsEStarBiopen`. -/
lemma isEStarBiopen_def (γ γ' : EStarOperation X) (A : Set X) :
    IsEStarBiopen γ γ' A =
      (∀ x ∈ A, ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ x ∈ U ∧ x ∈ V ∧ γ U ∩ γ' V ⊆ A) :=
  rfl

/-- Unfolding characterization of `IsEStarBiopen`. -/
@[simp, grind =]
lemma isEStarBiopen_iff {γ γ' : EStarOperation X} {A : Set X} :
    IsEStarBiopen γ γ' A ↔
      ∀ x ∈ A, ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ x ∈ U ∧ x ∈ V ∧ γ U ∩ γ' V ⊆ A :=
  Iff.rfl

/-- The empty set is $e^\star_{[\gamma,\gamma']}$-open for any operations $\gamma, \gamma'$. -/
theorem isEStarBiopen_empty (γ γ' : EStarOperation X) : IsEStarBiopen γ γ' (∅ : Set X) :=
  fun _ hx ↦ False.elim hx

/-- The whole space `Set.univ` is $e^\star_{[\gamma,\gamma']}$-open for any operations
$\gamma, \gamma'$. -/
theorem isEStarBiopen_univ (γ γ' : EStarOperation X) : IsEStarBiopen γ γ' (Set.univ : Set X) :=
  fun x _ ↦ ⟨Set.univ, Set.univ, isEStarOpen_univ, isEStarOpen_univ,
    mem_univ x, mem_univ x, subset_univ _⟩

/-- Proposition 3.1: An arbitrary union of $e^\star_{[\gamma,\gamma']}$-open
subsets is $e^\star_{[\gamma,\gamma']}$-open. -/
theorem IsEStarBiopen.sUnion {γ γ' : EStarOperation X} {S : Set (Set X)}
    (hS : ∀ A ∈ S, IsEStarBiopen γ γ' A) : IsEStarBiopen γ γ' (⋃₀ S) := by
  rintro x ⟨A, hAS, hxA⟩
  obtain ⟨U, V, hU, hV, hxU, hxV, hsub⟩ := hS A hAS x hxA
  exact ⟨U, V, hU, hV, hxU, hxV, hsub.trans (subset_sUnion_of_mem hAS)⟩

/-- Proposition 3.1 (indexed form): An indexed union of
$e^\star_{[\gamma,\gamma']}$-open subsets is $e^\star_{[\gamma,\gamma']}$-open. -/
theorem IsEStarBiopen.iUnion {γ γ' : EStarOperation X} {ι : Sort*} {A : ι → Set X}
    (hA : ∀ i, IsEStarBiopen γ γ' (A i)) : IsEStarBiopen γ γ' (⋃ i, A i) :=
  sUnion_range A ▸ IsEStarBiopen.sUnion (forall_mem_range.2 hA)

/-- The binary union of two $e^\star_{[\gamma,\gamma']}$-open subsets is
$e^\star_{[\gamma,\gamma']}$-open. -/
theorem IsEStarBiopen.union {γ γ' : EStarOperation X} {A B : Set X}
    (hA : IsEStarBiopen γ γ' A) (hB : IsEStarBiopen γ γ' B) : IsEStarBiopen γ γ' (A ∪ B) := by
  rw [union_eq_iUnion]
  exact IsEStarBiopen.iUnion (Bool.forall_bool.2 ⟨hB, hA⟩)

/-- Proposition 3.2: If $\gamma$ and $\gamma'$ are $e^\star$-regular operations,
then the intersection of two $e^\star_{[\gamma,\gamma']}$-open subsets is
$e^\star_{[\gamma,\gamma']}$-open. -/
theorem IsEStarRegularOp.inter_isEStarBiopen {γ γ' : EStarOperation X}
    (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ') {A B : Set X}
    (hA : IsEStarBiopen γ γ' A) (hB : IsEStarBiopen γ γ' B) : IsEStarBiopen γ γ' (A ∩ B) := by
  rintro x ⟨hxA, hxB⟩
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := hA x hxA
  obtain ⟨W, S, hW, hS, hxW, hxS, hWS⟩ := hB x hxB
  obtain ⟨K, hK, hxK, hKsub⟩ := hγ x U W hU hW hxU hxW
  obtain ⟨L, hL, hxL, hLsub⟩ := hγ' x V S hV hS hxV hxS
  refine ⟨K, L, hK, hL, hxK, hxL, fun y ⟨hyK, hyL⟩ ↦ ?_⟩
  have h1 := hKsub hyK
  have h2 := hLsub hyL
  exact ⟨hUV ⟨h1.1, h2.1⟩, hWS ⟨h1.2, h2.2⟩⟩

/-- Remark 3.1 (following Proposition 3.2): When $\gamma$ and $\gamma'$ are $e^\star$-regular
operations, the family $e^\star O(X, \tau)_{[\gamma,\gamma']}$ forms a topology on $X$. -/
@[expose, instance_reducible]
def eStarBiopenTopology {γ γ' : EStarOperation X}
    (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ') : TopologicalSpace X where
  IsOpen := IsEStarBiopen γ γ'
  isOpen_univ := isEStarBiopen_univ γ γ'
  isOpen_inter _ _ hA hB := hγ.inter_isEStarBiopen hγ' hA hB
  isOpen_sUnion _ hS := IsEStarBiopen.sUnion hS

/-- Open subsets in `eStarBiopenTopology hγ hγ'` are precisely the
$e^\star_{[\gamma,\gamma']}$-open subsets. -/
@[simp]
lemma isOpen_eStarBiopenTopology_iff {γ γ' : EStarOperation X}
    (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ') (A : Set X) :
    @IsOpen X (eStarBiopenTopology hγ hγ') A ↔ IsEStarBiopen γ γ' A :=
  Iff.rfl

/-- A subset $A \subseteq X$ is $e^\star_{[\gamma,\gamma']}$-open if and only if every point
$x \in A$ has an $e^\star_{[\gamma,\gamma']}$-open neighborhood $B \subseteq A$. -/
theorem isEStarBiopen_iff_forall_exists {γ γ' : EStarOperation X} {A : Set X} :
    IsEStarBiopen γ γ' A ↔ ∀ x ∈ A, ∃ B : Set X, IsEStarBiopen γ γ' B ∧ x ∈ B ∧ B ⊆ A := by
  refine ⟨fun hA x hx ↦ ⟨A, hA, hx, Subset.rfl⟩, fun h ↦ ?_⟩
  have hEq : A = ⋃₀ {B : Set X | IsEStarBiopen γ γ' B ∧ B ⊆ A} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hB ↦ hB.2)
    obtain ⟨B, hB, hxB, hBA⟩ := h x hx
    exact ⟨B, ⟨hB, hBA⟩, hxB⟩
  rw [hEq]
  exact IsEStarBiopen.sUnion fun _ hB ↦ hB.1

/-- Proposition 3.4 (Section 3, line 140): When binary intersections of $e^\star$-open subsets are
$e^\star$-open, every $e^\star_{[\gamma,\gamma']}$-open subset is $e^\star$-open. -/
theorem IsEStarBiopen.isEStarOpen_of_inter_closed
    (hinter : ∀ U V : Set X, IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V))
    {γ γ' : EStarOperation X} {A : Set X} (hA : IsEStarBiopen γ γ' A) :
    IsEStarOpen A := by
  have hEq : A = ⋃₀ {W : Set X | IsEStarOpen W ∧ W ⊆ A} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hW ↦ hW.2)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := hA x hx
    exact ⟨U ∩ V,
      ⟨hinter U V hU hV, (inter_subset_inter (γ.subset_apply hU) (γ'.subset_apply hV)).trans hUV⟩,
      ⟨hxU, hxV⟩⟩
  rw [hEq]
  exact IsEStarOpen.sUnion fun _ hW ↦ hW.1

/-- Every $e^\star$-open subset is $e^\star_{[\mathrm{id},\mathrm{id}]}$-open
(Remark 3.2, Section 3, line 146). -/
theorem IsEStarOpen.isEStarBiopen_idOp {A : Set X} (hA : IsEStarOpen A) :
    IsEStarBiopen EStarOperation.idOp EStarOperation.idOp A := by
  refine fun _ hx ↦ ⟨A, A, hA, hA, hx, hx, ?_⟩
  simp only [EStarOperation.idOp_apply, inter_self, Subset.rfl]

/-- When binary intersections of $e^\star$-open subsets are $e^\star$-open, a subset is
$e^\star_{[\mathrm{id},\mathrm{id}]}$-open if and only if it is $e^\star$-open
(Remarks 3.2–3.3, Section 3, lines 146–148). -/
theorem isEStarBiopen_idOp_iff_of_inter_closed
    (hinter : ∀ U V : Set X, IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V)) {A : Set X} :
    IsEStarBiopen EStarOperation.idOp EStarOperation.idOp A ↔ IsEStarOpen A :=
  ⟨fun hA ↦ hA.isEStarOpen_of_inter_closed hinter, IsEStarOpen.isEStarBiopen_idOp⟩

/-- Classical Umehara–Maki–Noiri **$[\gamma,\gamma']$-openness**: $A \subseteq X$ is
$[\gamma,\gamma']$-open if for every $x \in A$, there exist open subsets $U, V \subseteq X$
containing $x$ such that $U^\gamma \cap V^{\gamma'} \subseteq A$. -/
@[expose]
def IsBiopen (γ γ' : EStarOperation X) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ x ∈ V ∧ γ U ∩ γ' V ⊆ A

/-- Explicit equational unfolding of `IsBiopen`. -/
lemma isBiopen_def (γ γ' : EStarOperation X) (A : Set X) :
    IsBiopen γ γ' A =
      (∀ x ∈ A, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ x ∈ V ∧ γ U ∩ γ' V ⊆ A) :=
  rfl

/-- Unfolding characterization of `IsBiopen`. -/
@[simp, grind =]
lemma isBiopen_iff {γ γ' : EStarOperation X} {A : Set X} :
    IsBiopen γ γ' A ↔
      ∀ x ∈ A, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ x ∈ V ∧ γ U ∩ γ' V ⊆ A :=
  Iff.rfl

/-- Proposition 3.5: Every $[\gamma,\gamma']$-open subset is $e^\star_{[\gamma,\gamma']}$-open. -/
theorem IsBiopen.isEStarBiopen {γ γ' : EStarOperation X} {A : Set X} (hA : IsBiopen γ γ' A) :
    IsEStarBiopen γ γ' A := by
  intro x hx
  obtain ⟨U, V, hU, hV, hxU, hxV, hsub⟩ := hA x hx
  exact ⟨U, V, hU.isEStarOpen, hV.isEStarOpen, hxU, hxV, hsub⟩

/-- Proposition 3.6: If $A$ is $e^\star_\gamma$-open and $B$ is
$e^\star_{\gamma'}$-open, then $A \cap B$ is $e^\star_{[\gamma,\gamma']}$-open. -/
theorem IsEStarOpOpen.inter_isEStarBiopen {γ γ' : EStarOperation X} {A B : Set X}
    (hA : IsEStarOpOpen γ A) (hB : IsEStarOpOpen γ' B) : IsEStarBiopen γ γ' (A ∩ B) := by
  rintro x ⟨hxA, hxB⟩
  obtain ⟨U, hU, hxU, hγU⟩ := hA x hxA
  obtain ⟨V, hV, hxV, hγV⟩ := hB x hxB
  exact ⟨U, V, hU, hV, hxU, hxV, inter_subset_inter hγU hγV⟩

/-- Proposition 3.7: If $A$ is $e^\star_\gamma$-open, then $A$ is
$e^\star_{[\gamma,\gamma']}$-open for any operation $\gamma'$. -/
theorem IsEStarOpOpen.isEStarBiopen {γ : EStarOperation X} {A : Set X}
    (hA : IsEStarOpOpen γ A) (γ' : EStarOperation X) : IsEStarBiopen γ γ' A := by
  simpa only [inter_univ] using hA.inter_isEStarBiopen (isEStarOpOpen_univ γ')

/-- Proposition 3.8: A subset $A \subseteq X$ is $e^\star_{[\gamma, X]}$-open if and only if $A$
is $e^\star_\gamma$-open. -/
theorem isEStarBiopen_univOp_iff {γ : EStarOperation X} {A : Set X} :
    IsEStarBiopen γ EStarOperation.univOp A ↔ IsEStarOpOpen γ A := by
  refine ⟨fun hA x hx ↦ ?_, fun hA ↦ hA.isEStarBiopen EStarOperation.univOp⟩
  obtain ⟨U, _, hU, _, hxU, _, hsub⟩ := hA x hx
  refine ⟨U, hU, hxU, ?_⟩
  simpa only [EStarOperation.univOp_apply, inter_univ] using hsub

/-- A topological space $(X, \tau)$ is **$e^\star_{[\gamma,\gamma']}$-regular** if for every
point $x \in X$ and every $e^\star$-open set $U$ containing $x$, there exist $e^\star$-open sets
$W$ and $S$ containing $x$ such that $W^\gamma \cap S^{\gamma'} \subseteq U$. -/
@[expose]
def IsEStarBiRegularSpace (γ γ' : EStarOperation X) : Prop :=
  ∀ (x : X) (U : Set X), IsEStarOpen U → x ∈ U →
    ∃ W S : Set X, IsEStarOpen W ∧ IsEStarOpen S ∧ x ∈ W ∧ x ∈ S ∧ γ W ∩ γ' S ⊆ U

/-- Explicit equational unfolding of `IsEStarBiRegularSpace`. -/
lemma isEStarBiRegularSpace_def (γ γ' : EStarOperation X) :
    IsEStarBiRegularSpace γ γ' =
      (∀ (x : X) (U : Set X), IsEStarOpen U → x ∈ U →
        ∃ W S : Set X, IsEStarOpen W ∧ IsEStarOpen S ∧ x ∈ W ∧ x ∈ S ∧ γ W ∩ γ' S ⊆ U) :=
  rfl

/-- Proposition 3.10 (sharp form): A space $(X, \tau)$ is
$e^\star_{[\gamma,\gamma']}$-regular if and only if
$e^\star O(X, \tau) \subseteq e^\star O(X, \tau)_{[\gamma,\gamma']}$. -/
theorem isEStarBiRegularSpace_iff_subset {γ γ' : EStarOperation X} :
    IsEStarBiRegularSpace γ γ' ↔
      {A : Set X | IsEStarOpen A} ⊆ {A : Set X | IsEStarBiopen γ γ' A} :=
  ⟨fun hreg _ hA x hx ↦ hreg x _ hA hx, fun hsub x _ hU hxU ↦ hsub hU x hxU⟩

/-- Proposition 3.10 (equality form): When binary intersections of $e^\star$-open
sets are $e^\star$-open, $(X, \tau)$ is $e^\star_{[\gamma,\gamma']}$-regular if and only if
$e^\star O(X, \tau) = e^\star O(X, \tau)_{[\gamma,\gamma']}$. -/
theorem isEStarBiRegularSpace_iff_eq_of_inter_closed {γ γ' : EStarOperation X}
    (hinter : ∀ U V : Set X, IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V)) :
    IsEStarBiRegularSpace γ γ' ↔
      {A : Set X | IsEStarOpen A} = {A : Set X | IsEStarBiopen γ γ' A} := by
  rw [isEStarBiRegularSpace_iff_subset]
  exact ⟨fun hsub ↦ Subset.antisymm hsub fun _ hA ↦ hA.isEStarOpen_of_inter_closed hinter,
    fun heq ↦ heq.subset⟩

/-- $(X, \tau)$ is $e^\star_{[\gamma, X]}$-regular if and only if it is
$e^\star_\gamma$-regular. -/
theorem isEStarBiRegularSpace_univOp_iff {γ : EStarOperation X} :
    IsEStarBiRegularSpace γ EStarOperation.univOp ↔ IsEStarOpRegularSpace γ := by
  refine ⟨fun hreg x V hV hxV ↦ ?_, fun hreg x U hU hxU ↦ ?_⟩
  · obtain ⟨W, _, hW, _, hxW, _, hsub⟩ := hreg x V hV hxV
    refine ⟨W, hW, hxW, ?_⟩
    simpa only [EStarOperation.univOp_apply, inter_univ] using hsub
  · obtain ⟨W, hW, hxW, hsub⟩ := hreg x U hU hxU
    refine ⟨W, Set.univ, hW, isEStarOpen_univ, hxW, mem_univ x, ?_⟩
    simpa only [EStarOperation.univOp_apply, inter_univ] using hsub

/-- If $(X, \tau)$ is both $e^\star_\gamma$-regular and $e^\star_{\gamma'}$-regular, then it is
$e^\star_{[\gamma,\gamma']}$-regular. -/
theorem IsEStarOpRegularSpace.isEStarBiRegularSpace {γ γ' : EStarOperation X}
    (hγ : IsEStarOpRegularSpace γ) (hγ' : IsEStarOpRegularSpace γ') :
    IsEStarBiRegularSpace γ γ' := by
  intro x U hU hxU
  obtain ⟨W, hW, hxW, hWsub⟩ := hγ x U hU hxU
  obtain ⟨S, hS, hxS, hSsub⟩ := hγ' x U hU hxU
  exact ⟨W, S, hW, hS, hxW, hxS,
    (inter_subset_inter hWsub hSsub).trans (inter_self U).subset⟩

end Biopen

end Papers.arxiv_2412_12554
