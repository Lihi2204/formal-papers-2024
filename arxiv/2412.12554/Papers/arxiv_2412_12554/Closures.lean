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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2412_12554.Defs

/-!
# Bioperations on $e^\star$-Open Sets: Closed Sets, Closures, and Interiors

This module formalizes the theory of $e^\star_{[\gamma,\gamma']}$-closed subsets, the two
closure operators $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}$ and
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}$, and the interior operator
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$ from Section 3 of Saravanakumar and Arun,
*Towards a Unified Framework for Bioperations on $e^\star$-Open Sets in Topological Spaces*
(`arXiv:2412.12554`).

## Main declarations

- `Papers.arxiv_2412_12554.IsEStarBiclosed`: $e^\star_{[\gamma,\gamma']}$-closed subsets
  (complements of $e^\star_{[\gamma,\gamma']}$-open subsets), intersection stability, and union
  stability under $e^\star$-regular operations.
- `Papers.arxiv_2412_12554.eStarBiclosure`: the hull closure operator
  $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$, neighborhood characterization, and Kuratowski
  closure properties.
- `Papers.arxiv_2412_12554.eStarBiPreClosure`: the preclosure operator
  $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$, order comparisons, characterizations of
  $e^\star_{[\gamma,\gamma']}$-openness and $e^\star_{[\gamma,\gamma']}$-regularity, and idempotence
  for $e^\star$-open operations.
- `Papers.arxiv_2412_12554.eStarBiInterior`: the interior operator
  $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A)$ and De Morgan complement dualities.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2412.12554`, Section 3).
- Definition 3.5: `IsEStarBiclosed`.
- Definition 3.6: `eStarBiclosure`.
- Proposition 3.12: `mem_eStarBiclosure_iff`.
- Proposition 3.13: `subset_eStarBiclosure`, `eStarBiclosure_mono`,
  `eStarBiclosure_eq_self_iff`, `isEStarBiclosed_eStarBiclosure`, `eStarBiclosure_inter_subset`,
  `IsEStarRegularOp.eStarBiclosure_union`.
- Definition 3.7: `eStarBiPreClosure`.
- Remark 3.6 ($\gamma' = X$): `eStarBiclosure_univOp`, `isEStarBiclosed_univOp_iff`,
  `eStarBiPreClosure_univOp`.
- Proposition 3.14: `eStarBiPreClosure_idOp_subset`,
  `eStarClosure_subset_eStarBiPreClosure_of_inter_closed`,
  `eStarBiPreClosure_subset_eStarBiclosure`.
- Theorem 3.1: `isEStarBiopen_tfae`.
- Theorem 3.2: `IsEStarBiRegularSpace.eStarBiclosure_subset_eStarClosure`,
  `IsEStarBiRegularSpace.eStarClosure_eq_of_inter_closed`,
  `isEStarClosed_eStarBiPreClosure_of_inter_closed`.
- Theorem 3.3: `IsEStarOpenOp.eStarBiPreClosure_eq_eStarBiclosure`,
  `IsEStarOpenOp.eStarBiPreClosure_idem`.
- Theorem 3.4: `subset_eStarBiPreClosure`, `eStarBiPreClosure_empty`,
  `eStarBiPreClosure_univ`, `eStarBiPreClosure_eq_self_iff`, `eStarBiPreClosure_mono`,
  `eStarBiPreClosure_union_subset`, `IsEStarRegularOp.eStarBiPreClosure_union`,
  `eStarBiPreClosure_inter_subset`.
- Definition 3.8 and Propositions 3.15–3.16 on $e^\star_{[\gamma,\gamma']}$-interior:
  `eStarBiInterior`, `isEStarBiopen_eStarBiInterior`, `eStarBiInterior_eq_self_iff`,
  `eStarBiInterior_idem`, `eStarBiInterior_subset`, `eStarBiInterior_mono`,
  `union_eStarBiInterior_subset`, `eStarBiInterior_inter_subset`, `compl_eStarBiInterior`,
  `compl_eStarBiclosure`, `eStarBiInterior_compl`, `eStarBiclosure_compl`.

## Formalization Notes

- In Proposition 3.14 and Theorem 3.2, the paper asserts unconditionally that
  $e^\star\mathrm{Cl}(A) \subseteq e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ and that
  $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ is $e^\star$-closed. Because binary intersections of
  $e^\star$-open sets need not be $e^\star$-open, the chain
  $A \subseteq e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(A) \subseteq
  e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) \subseteq
  e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$ holds unconditionally, while the comparison
  with $e^\star\mathrm{Cl}(A)$ and $e^\star$-closedness hold whenever binary intersections of
  $e^\star$-open sets are $e^\star$-open
  (`eStarClosure_subset_eStarBiPreClosure_of_inter_closed`,
  `IsEStarBiRegularSpace.eStarClosure_eq_of_inter_closed`,
  `isEStarClosed_eStarBiPreClosure_of_inter_closed`). See `README.md#formalization-notes` and
  `Papers/arxiv_2412_12554/Examples.lean`.
-/

public section

namespace Papers.arxiv_2412_12554

open Set TopologicalSpace
open scoped _root_.Papers.arxiv_2412_12554

section Biclosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $F \subseteq X$ is **$e^\star_{[\gamma,\gamma']}$-closed** (Definition 3.5) if its
complement $X \setminus F$ is $e^\star_{[\gamma,\gamma']}$-open. -/
@[expose]
def IsEStarBiclosed (γ γ' : EStarOperation X) (F : Set X) : Prop :=
  IsEStarBiopen γ γ' Fᶜ

/-- Explicit equational unfolding of `IsEStarBiclosed`. -/
lemma isEStarBiclosed_def (γ γ' : EStarOperation X) (F : Set X) :
    IsEStarBiclosed γ γ' F = IsEStarBiopen γ γ' Fᶜ :=
  rfl

/-- Unfolding characterization of `IsEStarBiclosed`. -/
@[simp, grind =]
lemma isEStarBiclosed_iff {γ γ' : EStarOperation X} {F : Set X} :
    IsEStarBiclosed γ γ' F ↔ IsEStarBiopen γ γ' Fᶜ :=
  Iff.rfl

/-- A subset is $e^\star_{[\gamma,\gamma']}$-open if and only if its complement is
$e^\star_{[\gamma,\gamma']}$-closed. -/
theorem isEStarBiopen_compl_iff {γ γ' : EStarOperation X} {A : Set X} :
    IsEStarBiopen γ γ' Aᶜ ↔ IsEStarBiclosed γ γ' A :=
  Iff.rfl

/-- A subset is $e^\star_{[\gamma,\gamma']}$-closed if and only if its complement is
$e^\star_{[\gamma,\gamma']}$-open. -/
theorem isEStarBiclosed_compl_iff {γ γ' : EStarOperation X} {F : Set X} :
    IsEStarBiclosed γ γ' Fᶜ ↔ IsEStarBiopen γ γ' F := by
  rw [isEStarBiclosed_iff, compl_compl]

/-- The empty subset is $e^\star_{[\gamma,\gamma']}$-closed for any operations $\gamma, \gamma'$. -/
theorem isEStarBiclosed_empty (γ γ' : EStarOperation X) : IsEStarBiclosed γ γ' (∅ : Set X) := by
  rw [isEStarBiclosed_iff, compl_empty]
  exact isEStarBiopen_univ γ γ'

/-- The whole space `Set.univ` is $e^\star_{[\gamma,\gamma']}$-closed for any operations
$\gamma, \gamma'$. -/
theorem isEStarBiclosed_univ (γ γ' : EStarOperation X) :
    IsEStarBiclosed γ γ' (Set.univ : Set X) := by
  rw [isEStarBiclosed_iff, compl_univ]
  exact isEStarBiopen_empty γ γ'

/-- An arbitrary intersection of $e^\star_{[\gamma,\gamma']}$-closed subsets is
$e^\star_{[\gamma,\gamma']}$-closed. -/
theorem IsEStarBiclosed.sInter {γ γ' : EStarOperation X} {S : Set (Set X)}
    (hS : ∀ F ∈ S, IsEStarBiclosed γ γ' F) : IsEStarBiclosed γ γ' (⋂₀ S) := by
  rw [isEStarBiclosed_iff, compl_sInter]
  exact IsEStarBiopen.sUnion fun _ ⟨F, hFS, hF⟩ ↦ hF ▸ hS F hFS

/-- An indexed intersection of $e^\star_{[\gamma,\gamma']}$-closed subsets is
$e^\star_{[\gamma,\gamma']}$-closed. -/
theorem IsEStarBiclosed.iInter {γ γ' : EStarOperation X} {ι : Sort*} {F : ι → Set X}
    (hF : ∀ i, IsEStarBiclosed γ γ' (F i)) : IsEStarBiclosed γ γ' (⋂ i, F i) := by
  rw [isEStarBiclosed_iff, compl_iInter]
  exact IsEStarBiopen.iUnion fun i ↦ hF i

/-- The binary intersection of two $e^\star_{[\gamma,\gamma']}$-closed subsets is
$e^\star_{[\gamma,\gamma']}$-closed. -/
theorem IsEStarBiclosed.inter {γ γ' : EStarOperation X} {A B : Set X}
    (hA : IsEStarBiclosed γ γ' A) (hB : IsEStarBiclosed γ γ' B) : IsEStarBiclosed γ γ' (A ∩ B) := by
  rw [isEStarBiclosed_iff, compl_inter]
  exact hA.union hB

/-- If $\gamma$ and $\gamma'$ are $e^\star$-regular operations, then the union of two
$e^\star_{[\gamma,\gamma']}$-closed subsets is $e^\star_{[\gamma,\gamma']}$-closed. -/
theorem IsEStarRegularOp.union_isEStarBiclosed {γ γ' : EStarOperation X}
    (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ') {A B : Set X}
    (hA : IsEStarBiclosed γ γ' A) (hB : IsEStarBiclosed γ γ' B) : IsEStarBiclosed γ γ' (A ∪ B) := by
  rw [isEStarBiclosed_iff, compl_union]
  exact hγ.inter_isEStarBiopen hγ' hA hB

/-- Remark 3.6 (2): A subset $F \subseteq X$ is $e^\star_{[\gamma, X]}$-closed if and only if $F$
is $e^\star_\gamma$-closed. -/
theorem isEStarBiclosed_univOp_iff {γ : EStarOperation X} {F : Set X} :
    IsEStarBiclosed γ EStarOperation.univOp F ↔ IsEStarOpClosed γ F :=
  isEStarBiopen_univOp_iff

end Biclosed

section Biclosure

variable {X : Type*} [TopologicalSpace X]

/-- The **$e^\star_{[\gamma,\gamma']}$-closure** $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$
of $A \subseteq X$ (Definition 3.6) is the intersection of all
$e^\star_{[\gamma,\gamma']}$-closed subsets of $X$ containing $A$. -/
@[expose]
def eStarBiclosure (γ γ' : EStarOperation X) (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsEStarBiclosed γ γ' F ∧ A ⊆ F}

/-- Explicit equational unfolding of `eStarBiclosure`. -/
lemma eStarBiclosure_def (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiclosure γ γ' A = ⋂₀ {F : Set X | IsEStarBiclosed γ γ' F ∧ A ⊆ F} :=
  rfl

/-- Proposition 3.12: A point $x \in X$ belongs to
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$ if and only if $V \cap A \neq \emptyset$ for
every $e^\star_{[\gamma,\gamma']}$-open subset $V \subseteq X$ containing $x$. -/
theorem mem_eStarBiclosure_iff {γ γ' : EStarOperation X} {x : X} {A : Set X} :
    x ∈ eStarBiclosure γ γ' A ↔ ∀ V : Set X, IsEStarBiopen γ γ' V → x ∈ V → (V ∩ A).Nonempty := by
  rw [eStarBiclosure_def, mem_sInter]
  constructor
  · intro hx V hV hxV
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hsub : A ⊆ Vᶜ :=
      subset_compl_iff_disjoint_left.mpr (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
    have hVc : IsEStarBiclosed γ γ' Vᶜ := isEStarBiclosed_compl_iff.mpr hV
    exact hx Vᶜ ⟨hVc, hsub⟩ hxV
  · intro h F ⟨hF, hAF⟩
    by_contra hxF
    obtain ⟨y, hyFc, hyA⟩ := h Fᶜ hF hxF
    exact hyFc (hAF hyA)

/-- Proposition 3.13 (1): Every subset $A \subseteq X$ is contained in
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$. -/
theorem subset_eStarBiclosure {γ γ' : EStarOperation X} {A : Set X} :
    A ⊆ eStarBiclosure γ γ' A :=
  subset_sInter fun _ ↦ And.right

/-- Proposition 3.13 (2): Monotonicity of
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}$. -/
@[mono, gcongr]
theorem eStarBiclosure_mono {γ γ' : EStarOperation X} {A B : Set X} (h : A ⊆ B) :
    eStarBiclosure γ γ' A ⊆ eStarBiclosure γ γ' B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- Proposition 3.13 (4): For every $A \subseteq X$,
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$ is $e^\star_{[\gamma,\gamma']}$-closed. -/
theorem isEStarBiclosed_eStarBiclosure {γ γ' : EStarOperation X} {A : Set X} :
    IsEStarBiclosed γ γ' (eStarBiclosure γ γ' A) :=
  IsEStarBiclosed.sInter fun _ hF ↦ hF.1

/-- If $A$ is $e^\star_{[\gamma,\gamma']}$-closed, then
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) = A$. -/
theorem IsEStarBiclosed.eStarBiclosure_eq {γ γ' : EStarOperation X} {A : Set X}
    (hA : IsEStarBiclosed γ γ' A) : eStarBiclosure γ γ' A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_eStarBiclosure

/-- Proposition 3.13 (3): A subset $A \subseteq X$ is
$e^\star_{[\gamma,\gamma']}$-closed if and only if
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) = A$. -/
theorem eStarBiclosure_eq_self_iff {γ γ' : EStarOperation X} {A : Set X} :
    eStarBiclosure γ γ' A = A ↔ IsEStarBiclosed γ γ' A :=
  ⟨fun h ↦ h ▸ isEStarBiclosed_eStarBiclosure, IsEStarBiclosed.eStarBiclosure_eq⟩

/-- Idempotence of $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}$. -/
theorem eStarBiclosure_idem {γ γ' : EStarOperation X} {A : Set X} :
    eStarBiclosure γ γ' (eStarBiclosure γ γ' A) = eStarBiclosure γ γ' A :=
  isEStarBiclosed_eStarBiclosure.eStarBiclosure_eq

/-- $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$ is the smallest
$e^\star_{[\gamma,\gamma']}$-closed subset containing $A$. -/
theorem eStarBiclosure_minimal {γ γ' : EStarOperation X} {A F : Set X}
    (hAF : A ⊆ F) (hF : IsEStarBiclosed γ γ' F) : eStarBiclosure γ γ' A ⊆ F :=
  (eStarBiclosure_mono hAF).trans hF.eStarBiclosure_eq.subset

/-- The $e^\star_{[\gamma,\gamma']}$-closure of the empty set is empty. -/
@[simp, grind =]
theorem eStarBiclosure_empty (γ γ' : EStarOperation X) :
    eStarBiclosure γ γ' (∅ : Set X) = ∅ :=
  (isEStarBiclosed_empty γ γ').eStarBiclosure_eq

/-- The $e^\star_{[\gamma,\gamma']}$-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem eStarBiclosure_univ (γ γ' : EStarOperation X) :
    eStarBiclosure γ γ' (Set.univ : Set X) = Set.univ :=
  (isEStarBiclosed_univ γ γ').eStarBiclosure_eq

/-- Proposition 3.13 (5):
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A \cap B) \subseteq
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) \cap
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(B)$. -/
theorem eStarBiclosure_inter_subset {γ γ' : EStarOperation X} {A B : Set X} :
    eStarBiclosure γ γ' (A ∩ B) ⊆ eStarBiclosure γ γ' A ∩ eStarBiclosure γ γ' B :=
  subset_inter (eStarBiclosure_mono inter_subset_left) (eStarBiclosure_mono inter_subset_right)

/-- Proposition 3.13 (6): If $\gamma$ and $\gamma'$ are $e^\star$-regular
operations, then $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A \cup B) =
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) \cup
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(B)$. -/
theorem IsEStarRegularOp.eStarBiclosure_union {γ γ' : EStarOperation X}
    (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ') (A B : Set X) :
    eStarBiclosure γ γ' (A ∪ B) = eStarBiclosure γ γ' A ∪ eStarBiclosure γ γ' B := by
  refine Subset.antisymm ?_
    (union_subset (eStarBiclosure_mono subset_union_left) (eStarBiclosure_mono subset_union_right))
  refine eStarBiclosure_minimal
    (union_subset_union subset_eStarBiclosure subset_eStarBiclosure) ?_
  exact hγ.union_isEStarBiclosed hγ' isEStarBiclosed_eStarBiclosure isEStarBiclosed_eStarBiclosure

/-- Remark 3.6 (1):
$e^\star_{[\gamma, X]}\text{-}\mathrm{Cl}(A) = e^\star_\gamma\text{-}\mathrm{Cl}(A)$. -/
theorem eStarBiclosure_univOp (γ : EStarOperation X) (A : Set X) :
    eStarBiclosure γ EStarOperation.univOp A = eStarOpClosure γ A := by
  simp only [eStarBiclosure_def, eStarOpClosure_def, isEStarBiclosed_univOp_iff]

end Biclosure

section BiPreClosure

variable {X : Type*} [TopologicalSpace X]

/-- The operator $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ (Definition 3.7)
consists of all points $x \in X$ such that $(U^\gamma \cap W^{\gamma'}) \cap A \neq \emptyset$ for
every pair of $e^\star$-open subsets $U, W \subseteq X$ containing $x$. -/
@[expose]
def eStarBiPreClosure (γ γ' : EStarOperation X) (A : Set X) : Set X :=
  {x : X | ∀ U W : Set X, IsEStarOpen U → IsEStarOpen W → x ∈ U → x ∈ W →
    (γ U ∩ γ' W ∩ A).Nonempty}

/-- Explicit equational unfolding of `eStarBiPreClosure`. -/
lemma eStarBiPreClosure_def (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiPreClosure γ γ' A =
      {x : X | ∀ U W : Set X, IsEStarOpen U → IsEStarOpen W → x ∈ U → x ∈ W →
        (γ U ∩ γ' W ∩ A).Nonempty} :=
  rfl

/-- Membership characterization of `eStarBiPreClosure`. -/
@[simp, grind =]
lemma mem_eStarBiPreClosure_iff {γ γ' : EStarOperation X} {A : Set X} {x : X} :
    x ∈ eStarBiPreClosure γ γ' A ↔
      ∀ U W : Set X, IsEStarOpen U → IsEStarOpen W → x ∈ U → x ∈ W → (γ U ∩ γ' W ∩ A).Nonempty :=
  Iff.rfl

/-- Remark 3.6 (3): $e^\star\mathrm{Cl}_{[\gamma, X]}(A) = e^\star\mathrm{Cl}_\gamma(A)$. -/
theorem eStarBiPreClosure_univOp (γ : EStarOperation X) (A : Set X) :
    eStarBiPreClosure γ EStarOperation.univOp A = eStarOpPreClosure γ A := by
  ext x
  simp only [mem_eStarBiPreClosure_iff, mem_eStarOpPreClosure_iff,
    EStarOperation.univOp_apply, inter_univ]
  exact ⟨fun h U hU hxU ↦ h U Set.univ hU isEStarOpen_univ hxU (mem_univ x),
    fun h U _ hU _ hxU _ ↦ h U hU hxU⟩

/-- Theorem 3.4 (1): Every subset $A \subseteq X$ is contained in
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$. -/
theorem subset_eStarBiPreClosure (γ γ' : EStarOperation X) (A : Set X) :
    A ⊆ eStarBiPreClosure γ γ' A := by
  intro x hxA U W hU hW hxU hxW
  exact ⟨x, ⟨γ.subset_apply hU hxU, γ'.subset_apply hW hxW⟩, hxA⟩

/-- Theorem 3.4 (2a):
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(\emptyset) = \emptyset$. -/
@[simp, grind =]
theorem eStarBiPreClosure_empty (γ γ' : EStarOperation X) :
    eStarBiPreClosure γ γ' (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_eStarBiPreClosure_iff, inter_empty, Set.not_nonempty_empty, mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨Set.univ, Set.univ, isEStarOpen_univ, isEStarOpen_univ, mem_univ x, mem_univ x, id⟩

/-- Theorem 3.4 (2b):
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(X) = X$. -/
@[simp, grind =]
theorem eStarBiPreClosure_univ (γ γ' : EStarOperation X) :
    eStarBiPreClosure γ γ' (Set.univ : Set X) = Set.univ :=
  Subset.antisymm (subset_univ _) (subset_eStarBiPreClosure γ γ' Set.univ)

/-- Theorem 3.4 (4): Monotonicity of
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}$. -/
@[mono, gcongr]
theorem eStarBiPreClosure_mono {γ γ' : EStarOperation X} {A B : Set X} (h : A ⊆ B) :
    eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure γ γ' B := by
  intro x hx U W hU hW hxU hxW
  exact (hx U W hU hW hxU hxW).mono (inter_subset_inter_right _ h)

/-- Proposition 3.14 (unconditional first step):
$e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(A) \subseteq
e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$. -/
theorem eStarBiPreClosure_idOp_subset (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiPreClosure EStarOperation.idOp EStarOperation.idOp A ⊆ eStarBiPreClosure γ γ' A := by
  intro x hx U W hU hW hxU hxW
  exact (hx U W hU hW hxU hxW).mono
    (inter_subset_inter_left _ (inter_subset_inter (γ.subset_apply hU) (γ'.subset_apply hW)))

/-- Proposition 3.14 (intersection-closed bridge): When binary intersections of
$e^\star$-open subsets are $e^\star$-open,
$e^\star\mathrm{Cl}(A) \subseteq e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$. -/
theorem eStarClosure_subset_eStarBiPreClosure_of_inter_closed
    (hinter : ∀ U V : Set X, IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V))
    (γ γ' : EStarOperation X) (A : Set X) :
    eStarClosure A ⊆ eStarBiPreClosure γ γ' A := by
  intro x hx U W hU hW hxU hxW
  have hmem := mem_eStarClosure_iff.mp hx (U ∩ W) (hinter U W hU hW) ⟨hxU, hxW⟩
  exact hmem.mono
    (inter_subset_inter_left _ (inter_subset_inter (γ.subset_apply hU) (γ'.subset_apply hW)))

/-- Proposition 3.14 (second step):
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) \subseteq
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$. -/
theorem eStarBiPreClosure_subset_eStarBiclosure (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiPreClosure γ γ' A ⊆ eStarBiclosure γ γ' A := by
  intro x hx
  rw [mem_eStarBiclosure_iff]
  intro V hV hxV
  obtain ⟨U, W, hU, hW, hxU, hxW, hsub⟩ := hV x hxV
  exact (hx U W hU hW hxU hxW).mono (inter_subset_inter_left _ hsub)

/-- Theorem 3.4 (3): A subset $A \subseteq X$ is
$e^\star_{[\gamma,\gamma']}$-closed if and only if
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) = A$. -/
theorem eStarBiPreClosure_eq_self_iff {γ γ' : EStarOperation X} {A : Set X} :
    eStarBiPreClosure γ γ' A = A ↔ IsEStarBiclosed γ γ' A := by
  refine ⟨fun h ↦ ?_, fun hA ↦ ?_⟩
  · rw [isEStarBiclosed_iff, isEStarBiopen_iff]
    intro x hxAc
    have hx : x ∉ eStarBiPreClosure γ γ' A := by
      rw [h]
      exact hxAc
    rw [mem_eStarBiPreClosure_iff] at hx
    push Not at hx
    obtain ⟨U, W, hU, hW, hxU, hxW, hempty⟩ := hx
    exact ⟨U, W, hU, hW, hxU, hxW,
      subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr hempty)⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) (subset_eStarBiPreClosure γ γ' A)
    by_contra hxA
    obtain ⟨U, W, hU, hW, hxU, hxW, hsub⟩ := hA x hxA
    obtain ⟨y, hyUW, hyA⟩ := hx U W hU hW hxU hxW
    exact hsub hyUW hyA

/-- Theorem 3.1: For any subset $A \subseteq X$, the following four conditions are
equivalent:
1. $A \in e^\star O(X, \tau)_{[\gamma,\gamma']}$,
2. $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(X \setminus A) = X \setminus A$,
3. $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(X \setminus A) = X \setminus A$,
4. $X \setminus A \in e^\star C(X, \tau)_{[\gamma,\gamma']}$. -/
theorem isEStarBiopen_tfae (γ γ' : EStarOperation X) (A : Set X) :
    [IsEStarBiopen γ γ' A,
      eStarBiPreClosure γ γ' Aᶜ = Aᶜ,
      eStarBiclosure γ γ' Aᶜ = Aᶜ,
      IsEStarBiclosed γ γ' Aᶜ].TFAE := by
  tfae_have 1 ↔ 4 := isEStarBiclosed_compl_iff.symm
  tfae_have 2 ↔ 4 := eStarBiPreClosure_eq_self_iff
  tfae_have 3 ↔ 4 := eStarBiclosure_eq_self_iff
  tfae_finish

/-- Theorem 3.2 (1) (unconditional inclusion): If $(X, \tau)$ is
$e^\star_{[\gamma,\gamma']}$-regular, then
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) \subseteq e^\star\mathrm{Cl}(A)$. -/
theorem IsEStarBiRegularSpace.eStarBiclosure_subset_eStarClosure {γ γ' : EStarOperation X}
    (hreg : IsEStarBiRegularSpace γ γ') (A : Set X) :
    eStarBiclosure γ γ' A ⊆ eStarClosure A := by
  intro x hx
  rw [mem_eStarClosure_iff]
  intro U hU hxU
  exact mem_eStarBiclosure_iff.mp hx U (isEStarBiRegularSpace_iff_subset.mp hreg hU) hxU

/-- Theorem 3.2 (1) (equality form): When $(X, \tau)$ is $e^\star_{[\gamma,\gamma']}$-regular and
binary intersections of $e^\star$-open subsets are $e^\star$-open,
$e^\star\mathrm{Cl}(A) = e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) =
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$. -/
theorem IsEStarBiRegularSpace.eStarClosure_eq_of_inter_closed {γ γ' : EStarOperation X}
    (hreg : IsEStarBiRegularSpace γ γ')
    (hinter : ∀ U V : Set X, IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V))
    (A : Set X) :
    eStarClosure A = eStarBiPreClosure γ γ' A ∧
      eStarBiPreClosure γ γ' A = eStarBiclosure γ γ' A := by
  have h1 := eStarClosure_subset_eStarBiPreClosure_of_inter_closed hinter γ γ' A
  have h2 := eStarBiPreClosure_subset_eStarBiclosure γ γ' A
  have h3 := hreg.eStarBiclosure_subset_eStarClosure A
  exact ⟨Subset.antisymm h1 (h2.trans h3), Subset.antisymm h2 (h3.trans h1)⟩

/-- Theorem 3.2 (2): When binary intersections of $e^\star$-open subsets are $e^\star$-open,
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ is an $e^\star$-closed subset of $(X, \tau)$. -/
theorem isEStarClosed_eStarBiPreClosure_of_inter_closed
    (hinter : ∀ U V : Set X, IsEStarOpen U → IsEStarOpen V → IsEStarOpen (U ∩ V))
    (γ γ' : EStarOperation X) (A : Set X) :
    IsEStarClosed (eStarBiPreClosure γ γ' A) := by
  rw [isEStarClosed_iff, ← eStarInterior_eq_self_iff]
  refine Subset.antisymm eStarInterior_subset fun x hx ↦ ?_
  rw [mem_compl_iff, mem_eStarBiPreClosure_iff] at hx
  push Not at hx
  obtain ⟨U, W, hU, hW, hxU, hxW, hempty⟩ := hx
  rw [mem_eStarInterior_iff]
  refine ⟨U ∩ W, hinter U W hU hW, ⟨hxU, hxW⟩, fun y hy hypre ↦ ?_⟩
  obtain ⟨z, hzUW, hzA⟩ := mem_eStarBiPreClosure_iff.mp hypre U W hU hW hy.1 hy.2
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hempty) hzUW hzA

/-- Theorem 3.3 (1): If $\gamma$ and $\gamma'$ are $e^\star$-open operations,
then $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) =
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$ for every $A \subseteq X$. -/
theorem IsEStarOpenOp.eStarBiPreClosure_eq_eStarBiclosure {γ γ' : EStarOperation X}
    (hγ : IsEStarOpenOp γ) (hγ' : IsEStarOpenOp γ') (A : Set X) :
    eStarBiPreClosure γ γ' A = eStarBiclosure γ γ' A := by
  refine Subset.antisymm (eStarBiPreClosure_subset_eStarBiclosure γ γ' A)
    fun x hx W S hW hS hxW hxS ↦ ?_
  obtain ⟨W', hW'open, hxW', hW'sub⟩ := hγ x W hW hxW
  obtain ⟨S', hS'open, hxS', hS'sub⟩ := hγ' x S hS hxS
  have hbi : IsEStarBiopen γ γ' (W' ∩ S') := hW'open.inter_isEStarBiopen hS'open
  obtain ⟨y, hy, hyA⟩ := mem_eStarBiclosure_iff.mp hx (W' ∩ S') hbi ⟨hxW', hxS'⟩
  exact ⟨y, ⟨hW'sub hy.1, hS'sub hy.2⟩, hyA⟩

/-- Theorem 3.3 (2): If $\gamma$ and $\gamma'$ are $e^\star$-open operations,
then $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)) =
e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ for every $A \subseteq X$. -/
theorem IsEStarOpenOp.eStarBiPreClosure_idem {γ γ' : EStarOperation X}
    (hγ : IsEStarOpenOp γ) (hγ' : IsEStarOpenOp γ') (A : Set X) :
    eStarBiPreClosure γ γ' (eStarBiPreClosure γ γ' A) = eStarBiPreClosure γ γ' A := by
  rw [hγ.eStarBiPreClosure_eq_eStarBiclosure hγ',
    hγ.eStarBiPreClosure_eq_eStarBiclosure hγ',
    eStarBiclosure_idem]

/-- Theorem 3.4 (5):
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A \cup B) \subseteq
e^\star\mathrm{Cl}_\gamma(A) \cup e^\star\mathrm{Cl}_{\gamma'}(B)$. -/
theorem eStarBiPreClosure_union_subset (γ γ' : EStarOperation X) (A B : Set X) :
    eStarBiPreClosure γ γ' (A ∪ B) ⊆ eStarOpPreClosure γ A ∪ eStarOpPreClosure γ' B := by
  intro x hx
  by_cases hxA : x ∈ eStarOpPreClosure γ A
  · exact Or.inl hxA
  · refine Or.inr ?_
    rw [mem_eStarOpPreClosure_iff] at hxA ⊢
    push Not at hxA
    obtain ⟨U, hU, hxU, hemptyU⟩ := hxA
    intro W hW hxW
    obtain ⟨y, hyUW, hyAB⟩ := hx U W hU hW hxU hxW
    rcases hyAB with hyA | hyB
    · exact False.elim
        (Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hemptyU) hyUW.1 hyA)
    · exact ⟨y, hyUW.2, hyB⟩

/-- Theorem 3.4 (6): If $\gamma$ and $\gamma'$ are $e^\star$-regular operations,
then $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A \cup B) =
e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) \cup e^\star\mathrm{Cl}_{[\gamma,\gamma']}(B)$. -/
theorem IsEStarRegularOp.eStarBiPreClosure_union {γ γ' : EStarOperation X}
    (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ') (A B : Set X) :
    eStarBiPreClosure γ γ' (A ∪ B) = eStarBiPreClosure γ γ' A ∪ eStarBiPreClosure γ γ' B := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (eStarBiPreClosure_mono subset_union_left)
      (eStarBiPreClosure_mono subset_union_right))
  by_contra hnot
  rw [mem_union, not_or] at hnot
  obtain ⟨hxA, hxB⟩ := hnot
  rw [mem_eStarBiPreClosure_iff] at hxA hxB
  push Not at hxA hxB
  obtain ⟨U, V, hU, hV, hxU, hxV, hemptyA⟩ := hxA
  obtain ⟨W, S, hW, hS, hxW, hxS, hemptyB⟩ := hxB
  obtain ⟨K, hK, hxK, hKsub⟩ := hγ x U W hU hW hxU hxW
  obtain ⟨L, hL, hxL, hLsub⟩ := hγ' x V S hV hS hxV hxS
  obtain ⟨y, hyKL, hyAB⟩ := hx K L hK hL hxK hxL
  rcases hyAB with hyA | hyB
  · exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hemptyA)
      ⟨(hKsub hyKL.1).1, (hLsub hyKL.2).1⟩ hyA
  · exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hemptyB)
      ⟨(hKsub hyKL.1).2, (hLsub hyKL.2).2⟩ hyB

/-- Theorem 3.4 (7):
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A \cap B) \subseteq
e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) \cap e^\star\mathrm{Cl}_{[\gamma,\gamma']}(B)$. -/
theorem eStarBiPreClosure_inter_subset (γ γ' : EStarOperation X) (A B : Set X) :
    eStarBiPreClosure γ γ' (A ∩ B) ⊆ eStarBiPreClosure γ γ' A ∩ eStarBiPreClosure γ γ' B :=
  subset_inter (eStarBiPreClosure_mono inter_subset_left)
    (eStarBiPreClosure_mono inter_subset_right)

end BiPreClosure

section BiInterior

variable {X : Type*} [TopologicalSpace X]

/-- The **$e^\star_{[\gamma,\gamma']}$-interior**
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A)$ of $A \subseteq X$ is the union of all
$e^\star_{[\gamma,\gamma']}$-open subsets of $X$ contained in $A$. -/
@[expose]
def eStarBiInterior (γ γ' : EStarOperation X) (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsEStarBiopen γ γ' U ∧ U ⊆ A}

/-- Explicit equational unfolding of `eStarBiInterior`. -/
lemma eStarBiInterior_def (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiInterior γ γ' A = ⋃₀ {U : Set X | IsEStarBiopen γ γ' U ∧ U ⊆ A} :=
  rfl

/-- Proposition (1) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$:
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A)$ is $e^\star_{[\gamma,\gamma']}$-open. -/
theorem isEStarBiopen_eStarBiInterior (γ γ' : EStarOperation X) (A : Set X) :
    IsEStarBiopen γ γ' (eStarBiInterior γ γ' A) :=
  IsEStarBiopen.sUnion fun _ hU ↦ hU.1

/-- Proposition (4) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$:
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A) \subseteq A$. -/
theorem eStarBiInterior_subset (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiInterior γ γ' A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- If $A$ is $e^\star_{[\gamma,\gamma']}$-open, then
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A) = A$. -/
theorem IsEStarBiopen.eStarBiInterior_eq {γ γ' : EStarOperation X} {A : Set X}
    (hA : IsEStarBiopen γ γ' A) : eStarBiInterior γ γ' A = A :=
  Subset.antisymm (eStarBiInterior_subset γ γ' A) (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- Proposition (2) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$: A subset $A \subseteq X$ is
$e^\star_{[\gamma,\gamma']}$-open if and only if
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A) = A$. -/
theorem eStarBiInterior_eq_self_iff {γ γ' : EStarOperation X} {A : Set X} :
    eStarBiInterior γ γ' A = A ↔ IsEStarBiopen γ γ' A :=
  ⟨fun h ↦ h ▸ isEStarBiopen_eStarBiInterior γ γ' A, IsEStarBiopen.eStarBiInterior_eq⟩

/-- Proposition (3) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$: Idempotence of
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$. -/
theorem eStarBiInterior_idem (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiInterior γ γ' (eStarBiInterior γ γ' A) = eStarBiInterior γ γ' A :=
  (isEStarBiopen_eStarBiInterior γ γ' A).eStarBiInterior_eq

/-- Proposition (5) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$: Monotonicity of
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$. -/
@[mono, gcongr]
theorem eStarBiInterior_mono {γ γ' : EStarOperation X} {A B : Set X} (h : A ⊆ B) :
    eStarBiInterior γ γ' A ⊆ eStarBiInterior γ γ' B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- Proposition (6) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$:
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A) \cup
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(B) \subseteq
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A \cup B)$. -/
theorem union_eStarBiInterior_subset (γ γ' : EStarOperation X) (A B : Set X) :
    eStarBiInterior γ γ' A ∪ eStarBiInterior γ γ' B ⊆ eStarBiInterior γ γ' (A ∪ B) :=
  union_subset (eStarBiInterior_mono subset_union_left) (eStarBiInterior_mono subset_union_right)

/-- Proposition (7) on $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}$:
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A \cap B) \subseteq
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A) \cap
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(B)$. -/
theorem eStarBiInterior_inter_subset (γ γ' : EStarOperation X) (A B : Set X) :
    eStarBiInterior γ γ' (A ∩ B) ⊆ eStarBiInterior γ γ' A ∩ eStarBiInterior γ γ' B :=
  subset_inter (eStarBiInterior_mono inter_subset_left) (eStarBiInterior_mono inter_subset_right)

/-- Complement duality (1):
$(e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A))^c =
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A^c)$. -/
theorem compl_eStarBiInterior (γ γ' : EStarOperation X) (A : Set X) :
    (eStarBiInterior γ γ' A)ᶜ = eStarBiclosure γ γ' Aᶜ := by
  ext x
  simp only [eStarBiInterior_def, eStarBiclosure_def, mem_compl_iff, mem_sUnion,
    Set.mem_ofPred_eq, not_exists, not_and, mem_sInter]
  constructor
  · intro h F ⟨hF, hAcF⟩
    by_contra hxF
    exact h Fᶜ ⟨hF, compl_subset_comm.mp hAcF⟩ hxF
  · intro h U ⟨hU, hUA⟩ hxU
    exact h Uᶜ ⟨isEStarBiclosed_compl_iff.mpr hU, compl_subset_compl.mpr hUA⟩ hxU

/-- Complement duality (2):
$(e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A))^c =
e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A^c)$. -/
theorem compl_eStarBiclosure (γ γ' : EStarOperation X) (A : Set X) :
    (eStarBiclosure γ γ' A)ᶜ = eStarBiInterior γ γ' Aᶜ := by
  have h := congrArg compl (compl_eStarBiInterior γ γ' Aᶜ)
  simpa only [compl_compl] using h.symm

/-- Complement duality (3):
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A) =
(e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A^c))^c$. -/
theorem eStarBiInterior_compl (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiInterior γ γ' A = (eStarBiclosure γ γ' Aᶜ)ᶜ := by
  rw [← compl_eStarBiInterior, compl_compl]

/-- Complement duality (4):
$e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) =
(e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Int}(A^c))^c$. -/
theorem eStarBiclosure_compl (γ γ' : EStarOperation X) (A : Set X) :
    eStarBiclosure γ γ' A = (eStarBiInterior γ γ' Aᶜ)ᶜ := by
  rw [← compl_eStarBiclosure, compl_compl]

end BiInterior

end Papers.arxiv_2412_12554
