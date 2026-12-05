module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodyna A. Hosny, Naglaa M. Madbouly,
   Mostafa K. El-Bably, "Essential Corrigenda to "Generalized approximation spaces generation
   from $\mathbb{I}_{j}$-neighborhoods and ideals with application to Chikungunya disease"",
   arXiv:2412.05284 (v1), https://arxiv.org/abs/2412.05284v1, DOI:
   https://doi.org/10.29020/nybg.ejpam.v18i4.6358. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Ideal
public import Mathlib.Order.Defs.Unbundled

/-!
# Relation Properties, Set Ideals, and Generalized Neighborhoods

This module formalizes the foundational relation properties, Kuratowski set ideals (modeled on
Mathlib's canonical `Order.Ideal (Set U)`), the eight neighborhood index types
$\Omega = \{a, b, \langle a \rangle, \langle b \rangle, i, u, \langle i \rangle,
\langle u \rangle\}$, and the four families of generalized neighborhoods $\omega_j$, $\rho_j$,
$\mathbb{I}_j$, and $\mathbb{I}_j^{\mathcal{K}}$, together with the $\mathbb{I}$-$G$ approximation
space structure $(U, R, \mathcal{K})$.

## Main declarations

* `Papers.arxiv_2412_05284.IsSerial`: serial binary relation predicate complementing Mathlib's
  canonical `Std.Refl`, `Std.Symm`, `IsTrans`, `IsPreorder`, and `IsEquiv`/`Equivalence`.
* `Papers.arxiv_2412_05284.BaseNbhdType`, `Papers.arxiv_2412_05284.NbhdType`: the base
  neighborhood indices $\{a, b, i, u\}$ and the full eight-element index set $\Omega$.
* `Papers.arxiv_2412_05284.omegaNbhd`: the eight $\omega_j$-neighborhoods of a point.
* `Papers.arxiv_2412_05284.rhoNbhd`: the eight adhesion ($\rho_j$-)neighborhoods of a point.
* `Papers.arxiv_2412_05284.iNbhd`: the eight $\mathbb{I}_j$-neighborhoods of a point.
* `Papers.arxiv_2412_05284.idealINbhd`: the eight ideal-based
  $\mathbb{I}_j^{\mathcal{K}}$-neighborhoods of a point.
* `Papers.arxiv_2412_05284.IGApproxSpace`: the $\mathbb{I}$-$G$ approximation space
  $(U, R, \mathcal{K})$.

## Source correspondence

Corresponds to Section 2 of `arXiv:2412.05284v1`: Definitions `\label{d1}` (relation properties),
`\label{d2}` ($\omega_j$-neighborhoods), `\label{d4}` ($\rho_j$-neighborhoods), `\label{d3}`
($\mathbb{I}_j$-neighborhoods), `\label{d7}` (set ideals via `Order.Ideal (Set U)`), `\label{d12}`
($\mathbb{I}_j^{\mathcal{K}}$-neighborhoods and the $\mathcal{K} = \{\emptyset\}$ specialization),
and `\label{d111}` ($\mathbb{I}$-$G$ approximation spaces). Following Allam et al. (2005) and
Example `\label{e4}`, the minimal-after and minimal-before neighborhoods
$\omega_{\langle a \rangle}(s)$ and $\omega_{\langle b \rangle}(s)$ are defined to be $\emptyset$
when no after- or before-neighborhood contains $s$.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2412_05284

universe u

section RelationProperties

variable {U : Type u}

/-- A binary relation `R` on `U` is serial if every element `s : U` is related to at least one
element `t : U`. -/
def IsSerial (R : U → U → Prop) : Prop :=
  ∀ s : U, ∃ t : U, R s t

lemma isSerial_def (R : U → U → Prop) :
    IsSerial R = ∀ s : U, ∃ t : U, R s t := by
  rfl

@[simp]
lemma isSerial_iff {R : U → U → Prop} :
    IsSerial R ↔ ∀ s : U, ∃ t : U, R s t := by
  rfl

/-- Every reflexive relation is serial. -/
theorem isSerial_of_refl {R : U → U → Prop} (hRefl : Std.Refl R) : IsSerial R :=
  fun s ↦ ⟨s, hRefl.refl s⟩

/-- A binary relation `R` on `U` is a preorder (`IsPreorder U R`) if and only if it is reflexive
and transitive. -/
theorem isPreorder_iff_refl_trans {R : U → U → Prop} :
    IsPreorder U R ↔ Std.Refl R ∧ IsTrans U R := by
  constructor
  · intro h
    exact ⟨h.toRefl, h.toIsTrans⟩
  · rintro ⟨hRefl, hTrans⟩
    exact { refl := hRefl.refl, trans := hTrans.trans }

/-- Symmetry (`Std.Symm R`) is equivalent to the biconditional `R s t ↔ R t s`. -/
theorem symm_iff_rel_iff {R : U → U → Prop} :
    Std.Symm R ↔ ∀ s t : U, R s t ↔ R t s :=
  ⟨fun h _ _ ↦ ⟨fun hst ↦ h.symm _ _ hst, fun hts ↦ h.symm _ _ hts⟩,
    fun h ↦ ⟨fun _ _ hst ↦ (h _ _).mp hst⟩⟩

/-- An equivalence relation (`IsEquiv U R`) is equivalently reflexive, symmetric, and transitive. -/
theorem isEquiv_iff_refl_symm_trans {R : U → U → Prop} :
    IsEquiv U R ↔ Std.Refl R ∧ Std.Symm R ∧ IsTrans U R := by
  constructor
  · intro h
    exact ⟨h.toRefl, h.toSymm, h.toIsTrans⟩
  · rintro ⟨hRefl, hSymm, hTrans⟩
    exact { refl := hRefl.refl, symm := hSymm.symm, trans := hTrans.trans }

/-- Characterization of Kuratowski set ideals on `U`: a family `I : Set (Set U)` is an
`Order.IsIdeal` if and only if it is nonempty, closed under subsets, and closed under binary
unions. -/
theorem isIdeal_set_iff {I : Set (Set U)} :
    Order.IsIdeal I ↔
      I.Nonempty ∧ (∀ ⦃A B : Set U⦄, A ⊆ B → B ∈ I → A ∈ I) ∧
        (∀ ⦃A B : Set U⦄, A ∈ I → B ∈ I → A ∪ B ∈ I) := by
  constructor
  · intro hI
    refine ⟨hI.Nonempty, fun A B hAB hB ↦ hI.IsLowerSet hAB hB, fun A B hA hB ↦ ?_⟩
    rcases hI.Directed A hA B hB with ⟨C, hC, hAC, hBC⟩
    exact hI.IsLowerSet (Set.union_subset hAC hBC) hC
  · rintro ⟨hNe, hDown, hUnion⟩
    refine ⟨fun A B hAB hB ↦ hDown hAB hB, hNe, fun A hA B hB ↦ ?_⟩
    exact ⟨A ∪ B, hUnion hA hB, Set.subset_union_left, Set.subset_union_right⟩

private lemma mem_bot_ideal_iff {A : Set U} : A ∈ (⊥ : Order.Ideal (Set U)) ↔ A = ∅ := by
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal]
  exact Set.subset_empty_iff

end RelationProperties

section NeighborhoodTypes

/-- The four base neighborhood types `{a, b, i, u}`: after (`after`), before (`before`),
intersection (`inter`), and union (`union`). -/
inductive BaseNbhdType : Type
  /-- After (right) neighborhood type `a`. -/
  | after
  /-- Before (left) neighborhood type `b`. -/
  | before
  /-- Intersection neighborhood type `i`. -/
  | inter
  /-- Union neighborhood type `u`. -/
  | union
  deriving DecidableEq, Repr

/-- The eight generalized neighborhood types
`Ω = {a, b, i, u, <a>, <b>, <i>, <u>}`, split into base types `.base j` and minimal types
`.min j` for `j : BaseNbhdType`. -/
inductive NbhdType : Type
  /-- Non-minimal neighborhood type `j ∈ {a, b, i, u}`. -/
  | base (j : BaseNbhdType)
  /-- Minimal neighborhood type `<j>` for `j ∈ {a, b, i, u}`. -/
  | min (j : BaseNbhdType)
  deriving DecidableEq, Repr

end NeighborhoodTypes

section OmegaNeighborhoods

variable {U : Type u}

/-- The eight $\omega_j$-neighborhoods of a point `s : U` with respect to a binary relation `R`.
Following Allam et al. (2005), the minimal-after neighborhood $\omega_{\langle a \rangle}(s)$ is
the intersection of all after-neighborhoods containing `s`, and is empty when no after-neighborhood
contains `s`; analogously for $\omega_{\langle b \rangle}(s)$. -/
def omegaNbhd (R : U → U → Prop) : NbhdType → U → Set U
  | .base .after, s => {t | R s t}
  | .base .before, s => {t | R t s}
  | .base .inter, s => {t | R s t} ∩ {t | R t s}
  | .base .union, s => {t | R s t} ∪ {t | R t s}
  | .min .after, s => {t | (∃ x, R x s) ∧ ∀ x, R x s → R x t}
  | .min .before, s => {t | (∃ x, R s x) ∧ ∀ x, R s x → R t x}
  | .min .inter, s =>
      {t | (∃ x, R x s) ∧ ∀ x, R x s → R x t} ∩ {t | (∃ x, R s x) ∧ ∀ x, R s x → R t x}
  | .min .union, s =>
      {t | (∃ x, R x s) ∧ ∀ x, R x s → R x t} ∪ {t | (∃ x, R s x) ∧ ∀ x, R s x → R t x}

lemma omegaNbhd_after_def (R : U → U → Prop) (s : U) :
    omegaNbhd R (.base .after) s = {t | R s t} := by
  rfl

lemma omegaNbhd_before_def (R : U → U → Prop) (s : U) :
    omegaNbhd R (.base .before) s = {t | R t s} := by
  rfl

lemma omegaNbhd_minAfter_def (R : U → U → Prop) (s : U) :
    omegaNbhd R (.min .after) s = {t | (∃ x, R x s) ∧ ∀ x, R x s → R x t} := by
  rfl

lemma omegaNbhd_minBefore_def (R : U → U → Prop) (s : U) :
    omegaNbhd R (.min .before) s = {t | (∃ x, R s x) ∧ ∀ x, R s x → R t x} := by
  rfl

@[simp]
lemma mem_omegaNbhd_after_iff {R : U → U → Prop} {s t : U} :
    t ∈ omegaNbhd R (.base .after) s ↔ R s t := by
  rfl

@[simp]
lemma mem_omegaNbhd_before_iff {R : U → U → Prop} {s t : U} :
    t ∈ omegaNbhd R (.base .before) s ↔ R t s := by
  rfl

@[simp]
lemma omegaNbhd_inter (R : U → U → Prop) (s : U) :
    omegaNbhd R (.base .inter) s =
      omegaNbhd R (.base .after) s ∩ omegaNbhd R (.base .before) s := by
  rfl

@[simp]
lemma omegaNbhd_union (R : U → U → Prop) (s : U) :
    omegaNbhd R (.base .union) s =
      omegaNbhd R (.base .after) s ∪ omegaNbhd R (.base .before) s := by
  rfl

@[simp]
lemma mem_omegaNbhd_minAfter_iff {R : U → U → Prop} {s t : U} :
    t ∈ omegaNbhd R (.min .after) s ↔ (∃ x, R x s) ∧ ∀ x, R x s → R x t := by
  rfl

@[simp]
lemma mem_omegaNbhd_minBefore_iff {R : U → U → Prop} {s t : U} :
    t ∈ omegaNbhd R (.min .before) s ↔ (∃ x, R s x) ∧ ∀ x, R s x → R t x := by
  rfl

@[simp]
lemma omegaNbhd_minInter (R : U → U → Prop) (s : U) :
    omegaNbhd R (.min .inter) s =
      omegaNbhd R (.min .after) s ∩ omegaNbhd R (.min .before) s := by
  rfl

@[simp]
lemma omegaNbhd_minUnion (R : U → U → Prop) (s : U) :
    omegaNbhd R (.min .union) s =
      omegaNbhd R (.min .after) s ∪ omegaNbhd R (.min .before) s := by
  rfl

/-- When at least one after-neighborhood contains `s`, $\omega_{\langle a \rangle}(s)$ equals the
intersection of all after-neighborhoods containing `s`. -/
theorem omegaNbhd_minAfter_eq_biInter {R : U → U → Prop} {s : U}
    (h : ∃ x, s ∈ omegaNbhd R (.base .after) x) :
    omegaNbhd R (.min .after) s =
      ⋂ x ∈ {x : U | s ∈ omegaNbhd R (.base .after) x}, omegaNbhd R (.base .after) x := by
  ext t
  simp only [mem_omegaNbhd_minAfter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    mem_omegaNbhd_after_iff]
  exact ⟨fun ht ↦ ht.2, fun ht ↦ ⟨h, ht⟩⟩

/-- When no after-neighborhood contains `s`, $\omega_{\langle a \rangle}(s)$ is empty. -/
theorem omegaNbhd_minAfter_eq_empty {R : U → U → Prop} {s : U}
    (h : ¬ ∃ x, s ∈ omegaNbhd R (.base .after) x) :
    omegaNbhd R (.min .after) s = ∅ := by
  ext t
  simp only [mem_omegaNbhd_minAfter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hex _ ↦ h hex

/-- When at least one before-neighborhood contains `s`, $\omega_{\langle b \rangle}(s)$ equals the
intersection of all before-neighborhoods containing `s`. -/
theorem omegaNbhd_minBefore_eq_biInter {R : U → U → Prop} {s : U}
    (h : ∃ x, s ∈ omegaNbhd R (.base .before) x) :
    omegaNbhd R (.min .before) s =
      ⋂ x ∈ {x : U | s ∈ omegaNbhd R (.base .before) x}, omegaNbhd R (.base .before) x := by
  ext t
  simp only [mem_omegaNbhd_minBefore_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    mem_omegaNbhd_before_iff]
  exact ⟨fun ht ↦ ht.2, fun ht ↦ ⟨h, ht⟩⟩

/-- When no before-neighborhood contains `s`, $\omega_{\langle b \rangle}(s)$ is empty. -/
theorem omegaNbhd_minBefore_eq_empty {R : U → U → Prop} {s : U}
    (h : ¬ ∃ x, s ∈ omegaNbhd R (.base .before) x) :
    omegaNbhd R (.min .before) s = ∅ := by
  ext t
  simp only [mem_omegaNbhd_minBefore_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hex _ ↦ h hex

/-- For a reflexive relation `R`, every point `s` belongs to its $\omega_j$-neighborhood for all
`j : NbhdType`. -/
theorem mem_omegaNbhd_self_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (j : NbhdType) (s : U) : s ∈ omegaNbhd R j s := by
  cases j with
  | base b =>
    cases b with
    | after => exact hRefl.refl s
    | before => exact hRefl.refl s
    | inter => exact ⟨hRefl.refl s, hRefl.refl s⟩
    | union => exact Or.inl (hRefl.refl s)
  | min b =>
    cases b with
    | after => exact ⟨⟨s, hRefl.refl s⟩, fun _ hxs ↦ hxs⟩
    | before => exact ⟨⟨s, hRefl.refl s⟩, fun _ hsx ↦ hsx⟩
    | inter => exact ⟨⟨⟨s, hRefl.refl s⟩, fun _ hxs ↦ hxs⟩, ⟨⟨s, hRefl.refl s⟩, fun _ hsx ↦ hsx⟩⟩
    | union => exact Or.inl ⟨⟨s, hRefl.refl s⟩, fun _ hxs ↦ hxs⟩

end OmegaNeighborhoods

section RhoNeighborhoods

variable {U : Type u}

/-- The eight adhesion ($\rho_j$-)neighborhoods of a point `s : U` with respect to a binary
relation `R`. -/
def rhoNbhd (R : U → U → Prop) : NbhdType → U → Set U
  | .base .after, s => {t | omegaNbhd R (.base .after) t = omegaNbhd R (.base .after) s}
  | .base .before, s => {t | omegaNbhd R (.base .before) t = omegaNbhd R (.base .before) s}
  | .base .inter, s =>
      {t | omegaNbhd R (.base .after) t = omegaNbhd R (.base .after) s} ∩
        {t | omegaNbhd R (.base .before) t = omegaNbhd R (.base .before) s}
  | .base .union, s =>
      {t | omegaNbhd R (.base .after) t = omegaNbhd R (.base .after) s} ∪
        {t | omegaNbhd R (.base .before) t = omegaNbhd R (.base .before) s}
  | .min .after, s => {t | omegaNbhd R (.min .after) t = omegaNbhd R (.min .after) s}
  | .min .before, s => {t | omegaNbhd R (.min .before) t = omegaNbhd R (.min .before) s}
  | .min .inter, s =>
      {t | omegaNbhd R (.min .after) t = omegaNbhd R (.min .after) s} ∩
        {t | omegaNbhd R (.min .before) t = omegaNbhd R (.min .before) s}
  | .min .union, s =>
      {t | omegaNbhd R (.min .after) t = omegaNbhd R (.min .after) s} ∪
        {t | omegaNbhd R (.min .before) t = omegaNbhd R (.min .before) s}

@[simp]
lemma mem_rhoNbhd_after_iff {R : U → U → Prop} {s t : U} :
    t ∈ rhoNbhd R (.base .after) s ↔
      omegaNbhd R (.base .after) t = omegaNbhd R (.base .after) s := by
  rfl

@[simp]
lemma mem_rhoNbhd_before_iff {R : U → U → Prop} {s t : U} :
    t ∈ rhoNbhd R (.base .before) s ↔
      omegaNbhd R (.base .before) t = omegaNbhd R (.base .before) s := by
  rfl

@[simp]
lemma rhoNbhd_inter (R : U → U → Prop) (s : U) :
    rhoNbhd R (.base .inter) s =
      rhoNbhd R (.base .after) s ∩ rhoNbhd R (.base .before) s := by
  rfl

@[simp]
lemma rhoNbhd_union (R : U → U → Prop) (s : U) :
    rhoNbhd R (.base .union) s =
      rhoNbhd R (.base .after) s ∪ rhoNbhd R (.base .before) s := by
  rfl

@[simp]
lemma mem_rhoNbhd_minAfter_iff {R : U → U → Prop} {s t : U} :
    t ∈ rhoNbhd R (.min .after) s ↔
      omegaNbhd R (.min .after) t = omegaNbhd R (.min .after) s := by
  rfl

@[simp]
lemma mem_rhoNbhd_minBefore_iff {R : U → U → Prop} {s t : U} :
    t ∈ rhoNbhd R (.min .before) s ↔
      omegaNbhd R (.min .before) t = omegaNbhd R (.min .before) s := by
  rfl

@[simp]
lemma rhoNbhd_minInter (R : U → U → Prop) (s : U) :
    rhoNbhd R (.min .inter) s =
      rhoNbhd R (.min .after) s ∩ rhoNbhd R (.min .before) s := by
  rfl

@[simp]
lemma rhoNbhd_minUnion (R : U → U → Prop) (s : U) :
    rhoNbhd R (.min .union) s =
      rhoNbhd R (.min .after) s ∪ rhoNbhd R (.min .before) s := by
  rfl

/-- Every point `s` always belongs to its adhesion neighborhood $\rho_j(s)$ for any relation `R`
and any `j : NbhdType`. -/
@[simp]
theorem mem_rhoNbhd_self (R : U → U → Prop) (j : NbhdType) (s : U) :
    s ∈ rhoNbhd R j s := by
  cases j with
  | base b =>
    cases b with
    | after => exact rfl
    | before => exact rfl
    | inter => exact ⟨rfl, rfl⟩
    | union => exact Or.inl rfl
  | min b =>
    cases b with
    | after => exact rfl
    | before => exact rfl
    | inter => exact ⟨rfl, rfl⟩
    | union => exact Or.inl rfl

end RhoNeighborhoods

section INeighborhoods

variable {U : Type u}

/-- The eight $\mathbb{I}_j$-neighborhoods (also known as $E_j$-neighborhoods) of a point `s : U`
induced by a binary relation `R`. -/
def iNbhd (R : U → U → Prop) : NbhdType → U → Set U
  | .base .after, s =>
      {t | (omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s).Nonempty}
  | .base .before, s =>
      {t | (omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s).Nonempty}
  | .base .inter, s =>
      {t | (omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s).Nonempty} ∩
        {t | (omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s).Nonempty}
  | .base .union, s =>
      {t | (omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s).Nonempty} ∪
        {t | (omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s).Nonempty}
  | .min .after, s =>
      {t | (omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s).Nonempty}
  | .min .before, s =>
      {t | (omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s).Nonempty}
  | .min .inter, s =>
      {t | (omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s).Nonempty} ∩
        {t | (omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s).Nonempty}
  | .min .union, s =>
      {t | (omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s).Nonempty} ∪
        {t | (omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s).Nonempty}

@[simp]
lemma mem_iNbhd_after_iff {R : U → U → Prop} {s t : U} :
    t ∈ iNbhd R (.base .after) s ↔
      (omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s).Nonempty := by
  rfl

@[simp]
lemma mem_iNbhd_before_iff {R : U → U → Prop} {s t : U} :
    t ∈ iNbhd R (.base .before) s ↔
      (omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s).Nonempty := by
  rfl

@[simp]
lemma iNbhd_inter (R : U → U → Prop) (s : U) :
    iNbhd R (.base .inter) s = iNbhd R (.base .after) s ∩ iNbhd R (.base .before) s := by
  rfl

@[simp]
lemma iNbhd_union (R : U → U → Prop) (s : U) :
    iNbhd R (.base .union) s = iNbhd R (.base .after) s ∪ iNbhd R (.base .before) s := by
  rfl

@[simp]
lemma mem_iNbhd_minAfter_iff {R : U → U → Prop} {s t : U} :
    t ∈ iNbhd R (.min .after) s ↔
      (omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s).Nonempty := by
  rfl

@[simp]
lemma mem_iNbhd_minBefore_iff {R : U → U → Prop} {s t : U} :
    t ∈ iNbhd R (.min .before) s ↔
      (omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s).Nonempty := by
  rfl

@[simp]
lemma iNbhd_minInter (R : U → U → Prop) (s : U) :
    iNbhd R (.min .inter) s = iNbhd R (.min .after) s ∩ iNbhd R (.min .before) s := by
  rfl

@[simp]
lemma iNbhd_minUnion (R : U → U → Prop) (s : U) :
    iNbhd R (.min .union) s = iNbhd R (.min .after) s ∪ iNbhd R (.min .before) s := by
  rfl

end INeighborhoods

section IdealINeighborhoods

variable {U : Type u}

/-- The eight ideal-based $\mathbb{I}_j^{\mathcal{K}}$-neighborhoods of a point `s : U` determined
by a binary relation `R` and a set ideal `K : Order.Ideal (Set U)`. -/
def idealINbhd (R : U → U → Prop) (K : Order.Ideal (Set U)) : NbhdType → U → Set U
  | .base .after, s => {t | omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s ∉ K}
  | .base .before, s => {t | omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s ∉ K}
  | .base .inter, s =>
      {t | omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s ∉ K} ∩
        {t | omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s ∉ K}
  | .base .union, s =>
      {t | omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s ∉ K} ∪
        {t | omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s ∉ K}
  | .min .after, s => {t | omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s ∉ K}
  | .min .before, s => {t | omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s ∉ K}
  | .min .inter, s =>
      {t | omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s ∉ K} ∩
        {t | omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s ∉ K}
  | .min .union, s =>
      {t | omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s ∉ K} ∪
        {t | omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s ∉ K}

@[simp]
lemma mem_idealINbhd_after_iff {R : U → U → Prop} {K : Order.Ideal (Set U)} {s t : U} :
    t ∈ idealINbhd R K (.base .after) s ↔
      omegaNbhd R (.base .after) t ∩ omegaNbhd R (.base .after) s ∉ K := by
  rfl

@[simp]
lemma mem_idealINbhd_before_iff {R : U → U → Prop} {K : Order.Ideal (Set U)} {s t : U} :
    t ∈ idealINbhd R K (.base .before) s ↔
      omegaNbhd R (.base .before) t ∩ omegaNbhd R (.base .before) s ∉ K := by
  rfl

@[simp]
lemma idealINbhd_inter (R : U → U → Prop) (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.base .inter) s =
      idealINbhd R K (.base .after) s ∩ idealINbhd R K (.base .before) s := by
  rfl

@[simp]
lemma idealINbhd_union (R : U → U → Prop) (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.base .union) s =
      idealINbhd R K (.base .after) s ∪ idealINbhd R K (.base .before) s := by
  rfl

@[simp]
lemma mem_idealINbhd_minAfter_iff {R : U → U → Prop} {K : Order.Ideal (Set U)} {s t : U} :
    t ∈ idealINbhd R K (.min .after) s ↔
      omegaNbhd R (.min .after) t ∩ omegaNbhd R (.min .after) s ∉ K := by
  rfl

@[simp]
lemma mem_idealINbhd_minBefore_iff {R : U → U → Prop} {K : Order.Ideal (Set U)} {s t : U} :
    t ∈ idealINbhd R K (.min .before) s ↔
      omegaNbhd R (.min .before) t ∩ omegaNbhd R (.min .before) s ∉ K := by
  rfl

@[simp]
lemma idealINbhd_minInter (R : U → U → Prop) (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.min .inter) s =
      idealINbhd R K (.min .after) s ∩ idealINbhd R K (.min .before) s := by
  rfl

@[simp]
lemma idealINbhd_minUnion (R : U → U → Prop) (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.min .union) s =
      idealINbhd R K (.min .after) s ∪ idealINbhd R K (.min .before) s := by
  rfl

/-- When `K = ⊥` (the trivial ideal `{∅}`), the ideal-based
$\mathbb{I}_j^{\mathcal{K}}$-neighborhood reduces identically to the classical
$\mathbb{I}_j$-neighborhood for every `j : NbhdType`. -/
@[simp]
theorem idealINbhd_bot (R : U → U → Prop) (j : NbhdType) (s : U) :
    idealINbhd R ⊥ j s = iNbhd R j s := by
  cases j with
  | base b =>
    cases b with
    | after => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
    | before => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
    | inter => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
    | union => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
  | min b =>
    cases b with
    | after => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
    | before => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
    | inter => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]
    | union => ext t; simp [mem_bot_ideal_iff, Set.nonempty_iff_ne_empty]

/-- Every $\mathbb{I}_j^{\mathcal{K}}$-neighborhood is contained in the corresponding
$\mathbb{I}_j$-neighborhood. -/
theorem idealINbhd_subset_iNbhd (R : U → U → Prop) (K : Order.Ideal (Set U))
    (j : NbhdType) (s : U) :
    idealINbhd R K j s ⊆ iNbhd R j s := by
  have hne : ∀ {A : Set U}, A ∉ K → A.Nonempty := fun hA ↦
    Set.nonempty_iff_ne_empty.mpr (fun hE ↦ hA (hE ▸ K.bot_mem))
  cases j with
  | base b =>
    cases b with
    | after => exact fun _ ht ↦ hne ht
    | before => exact fun _ ht ↦ hne ht
    | inter => exact fun _ ⟨ht1, ht2⟩ ↦ ⟨hne ht1, hne ht2⟩
    | union => exact fun _ ht ↦ ht.imp hne hne
  | min b =>
    cases b with
    | after => exact fun _ ht ↦ hne ht
    | before => exact fun _ ht ↦ hne ht
    | inter => exact fun _ ⟨ht1, ht2⟩ ↦ ⟨hne ht1, hne ht2⟩
    | union => exact fun _ ht ↦ ht.imp hne hne

/-- An $\mathbb{I}$-generalized ($\mathbb{I}$-$G$) approximation space $(U, R, \mathcal{K})$
consists of a binary relation `rel` and a Kuratowski set ideal `ideal` on the universe `U`. -/
@[ext]
structure IGApproxSpace (U : Type u) where
  /-- The binary relation `R` on the universe `U`. -/
  rel : U → U → Prop
  /-- The Kuratowski set ideal `K` on `U`. -/
  ideal : Order.Ideal (Set U)

end IdealINeighborhoods

end Papers.arxiv_2412_05284

end
