module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00220.Targets

/-!
# Consistent Sets, Dynamic Elements, and Limit Characterizations

This module formalizes Section 2.4 of Matthias Eberl,
*A Reflection Principle for Potential Infinite Models of Type Theory* (`arXiv:2407.00220v1`),
constructing concrete prefactor and factor limits via consistent sets and dynamic elements,
characterizing limits as maximal, extensional, and complete targets, and proving preservation of
stability, directness, and inverseness under top-compactification.

## Main declarations

- `ConsistentSet`, `ConsistentSet.toTarget`, `ConsistentSet.toPrefactorTarget`,
  `PrefactorTarget.extConsistentSet`: consistent stage-indexed families and extensions `Ext(a)`.
- `closure`, `IsDynamicElement`, `DynamicElement`, `DynamicElement.toPrefactorTarget`: maximal
  consistent closures `α^m` and the dynamic-element prefactor target `(EL(M_I), ∋)`.
- `mem_closure_iff_forall_pmap`, `mem_closure_iff_mem_filter`, `mem_closure_iff_isCofinal`,
  `mem_closure_iff_isConsistentWith`: equivalent characterizations of membership in `α^m`.
- `closure_eq_iff_consistent_same_stage`, `closure_eq_iff_consistent_all_stages`: equivalent
  characterizations of `α^m = β^m`.
- `embConeConsistentSet`, `elEmb`, `elFactorTarget`, `el_isPrefactorLimit`, `el_isFactorLimit`:
  canonical factor-limit structure on `DynamicElement M D`.
- `PrefactorTarget.IsMaximal`, `PrefactorTarget.IsExtensional`, `PrefactorTarget.IsComplete`,
  `isPrefactorLimit_of_maximal_extensional_complete`,
  `isPrefactorLimit_iff_maximal_extensional_complete`,
  `isFactorLimit_of_maximal_extensional_complete`, `isFactorLimit_iff_isPrefactorLimit`,
  `isFactorLimit_iff_maximal_extensional_complete`: single-universe characterizations of prefactor
  and factor limits.
- `compactify_isStable_of_isMaximal`, `compactify_isDirect_of_isExtensional`,
  `compactify_isInverse_of_isMaximal`, `compactify_isStable_of_isPrefactorLimit`,
  `compactify_isDirect_of_isFactorLimit`, `compactify_isInverse_of_isFactorLimit`: preservation of
  stability, directness, and inverseness under compactification.

## Source correspondence

- Section 2.4: `ConsistentSet`, `ConsistentSet.toTarget`,
  `ConsistentSet.toPrefactorTarget`, `PrefactorTarget.extConsistentSet`, `closure`,
  `IsDynamicElement`, `DynamicElement`.
- Equation `(\ref{elemtergeteq})`: `DynamicElement.toPrefactorTarget`, `el_isPrefactorLimit`.
- Lemma `\label{elemlem}`: `mem_closure_iff_isConsistentWith`, `mem_closure_iff_isCofinal`,
  `mem_closure_iff_forall_pmap`, `mem_closure_iff_mem_filter`.
- Lemma `\label{elemlem2}`: `closure_eq_iff_consistent_same_stage`,
  `closure_eq_iff_consistent_all_stages`.
- Limit elements and Equation `(\ref{Embdef})`: `PrefactorTarget.IsLimitOf`,
  `PrefactorTarget.isLimitOf_ext`, `embConeConsistentSet`, `elEmb`, `elFactorTarget`,
  `el_isFactorLimit`.
- Characterization of limits (Section 2.4): `PrefactorTarget.IsMaximal`,
  `PrefactorTarget.IsExtensional`, `PrefactorTarget.IsComplete`,
  `isPrefactorLimit_of_maximal_extensional_complete`,
  `isPrefactorLimit_iff_maximal_extensional_complete`,
  `isFactorLimit_of_maximal_extensional_complete`, `isFactorLimit_iff_isPrefactorLimit`,
  `isFactorLimit_iff_maximal_extensional_complete`.
- Proposition `\label{invdieprop}`: `compactify_isStable_of_isMaximal`,
  `compactify_isDirect_of_isExtensional`, `compactify_isInverse_of_isMaximal`.
- Corollary `\label{invdiecor}`: `compactify_isStable_of_isPrefactorLimit`,
  `compactify_isDirect_of_isFactorLimit`, `compactify_isInverse_of_isFactorLimit`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u v w w₂

/-! ### Consistent Sets and Dynamic Elements -/

/-- A *consistent set* in a system `M` over `D` is a stage-indexed family of subsets
`carrier : ∀ i, Set (M.carrier i)` that is pairwise `pmap`-compatible across comparable stages
and nonempty on `D`-many stages. -/
@[ext]
structure ConsistentSet {I : Type u} [Preorder I] (M : System.{u, v} I)
    (D : PotentialFilter I) where
  /-- Stage-indexed subsets of elements. -/
  carrier : ∀ i : I, Set (M.carrier i)
  /-- Any two elements at comparable stages are `pmap`-related. -/
  pmap_of_mem : ∀ {i i' : I} (h : i ≤ i') (a' : M.carrier i') (a : M.carrier i),
    a' ∈ carrier i' → a ∈ carrier i → M.pmap h a' a
  /-- The set of stages at which `carrier i` is nonempty belongs to `D`. -/
  definedSet_mem : {i : I | (carrier i).Nonempty} ∈ D

/-- The target `(ConsistentSet M D, ∋)` of all consistent sets of `M`. -/
def ConsistentSet.toTarget {I : Type u} [Preorder I] (M : System.{u, v} I)
    (D : PotentialFilter I) : Target M D where
  carrier := ConsistentSet M D
  pmap α i a := a ∈ α.carrier i
  definedSet_mem α := α.definedSet_mem

/-- The prefactor target `(ConsistentSet M D, ∋)` for a prefactor system `M`. -/
def ConsistentSet.toPrefactorTarget {I : Type u} [Preorder I] (M : PrefactorSystem.{u, v} I)
    (D : PotentialFilter I) : PrefactorTarget M D where
  toTarget := ConsistentSet.toTarget M.toSystem D
  pmap_of_pmap {α _ _} h {a' a} ha' ha := α.pmap_of_mem h a' a ha' ha

/-- For any element `a` of a `PrefactorTarget` `N`, its extension `N.ext a` is a consistent set. -/
def PrefactorTarget.extConsistentSet {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D) (a : N.carrier) :
    ConsistentSet M.toSystem D where
  carrier := N.ext a
  pmap_of_mem h _ _ ha' ha := N.pmap_of_pmap h ha' ha
  definedSet_mem := N.definedSet_mem a

/-- Maximal consistent closure `α^m` of a consistent set `α` in a prefactor system `M`:
`b ∈ (closure α).carrier i` iff `a' ↦ b` for all `i' ≥ i` and `a' ∈ α i'`. -/
def closure {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) : ConsistentSet M.toSystem D where
  carrier i := {b : M.carrier i | ∀ (i' : I) (h : i ≤ i') (a' : M.carrier i'),
    a' ∈ α.carrier i' → M.pmap h a' b}
  pmap_of_mem {i i'} h b' b hb' hb := by
    let _ : Nonempty I := ⟨i⟩
    obtain ⟨k, ⟨a_k, hak⟩, hk'⟩ := D.nonempty_of_mem (D.inter_mem α.definedSet_mem (D.ici_mem i'))
    exact (M.consistent_iff_pmap h b' b).mp
      ((M.consistent_def b' b).mpr
        ⟨k, hk', h.trans hk', a_k,
          (Iff.of_eq Set.mem_ofPred_eq).mp hb' k hk' a_k hak,
          (Iff.of_eq Set.mem_ofPred_eq).mp hb k (h.trans hk') a_k hak⟩)
  definedSet_mem := D.mem_of_superset α.definedSet_mem fun _ ⟨a, ha⟩ =>
    ⟨a, (Iff.of_eq Set.mem_ofPred_eq).mpr fun _ h a' ha' => α.pmap_of_mem h a' a ha' ha⟩

@[simp]
theorem mem_closure_iff {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} {α : ConsistentSet M.toSystem D} {i : I} {b : M.carrier i} :
    b ∈ (closure α).carrier i ↔
      ∀ (i' : I) (h : i ≤ i') (a' : M.carrier i'), a' ∈ α.carrier i' → M.pmap h a' b :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Every consistent set is contained in its closure `α^m`. -/
theorem subset_closure {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) (i : I) :
    α.carrier i ⊆ (closure α).carrier i :=
  fun a ha => mem_closure_iff.mpr fun _ h a' ha' => α.pmap_of_mem h a' a ha' ha

/-- A consistent set `α` is a *dynamic element* iff it is maximal with respect to stage-wise
subset inclusion. -/
def IsDynamicElement {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M D) : Prop :=
  ∀ β : ConsistentSet M D, (∀ i : I, α.carrier i ⊆ β.carrier i) →
    ∀ i : I, β.carrier i ⊆ α.carrier i

/-- For every consistent set `α` in a prefactor system, `closure α` is a dynamic element. -/
theorem closure_isDynamicElement {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) :
    IsDynamicElement (closure α) := by
  intro β hsub i b hb
  exact mem_closure_iff.mpr fun i' h a' ha' =>
    β.pmap_of_mem h a' b (hsub i' (subset_closure α i' ha')) hb

/-- Uniqueness of `closure α`: `closure α` is the unique dynamic element extending `α`. -/
theorem eq_closure_of_isDynamicElement {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} {α γ : ConsistentSet M.toSystem D}
    (hγ : IsDynamicElement γ) (hsub : ∀ i : I, α.carrier i ⊆ γ.carrier i) :
    γ = closure α := by
  have hle : ∀ i : I, γ.carrier i ⊆ (closure α).carrier i := fun i b hb =>
    mem_closure_iff.mpr fun i' h a' ha' => γ.pmap_of_mem h a' b (hsub i' ha') hb
  exact ConsistentSet.ext (funext fun i =>
    Set.ext fun a => ⟨fun ha => hle i ha, fun ha => hγ (closure α) hle i ha⟩)

@[simp]
theorem closure_idem {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) :
    closure (closure α) = closure α :=
  eq_closure_of_isDynamicElement (closure_isDynamicElement (closure α))
    fun i _ hx => subset_closure (closure α) i (subset_closure α i hx)

/-- The type `EL(M_I)` of dynamic elements of a system `M` over `D`. -/
abbrev DynamicElement {I : Type u} [Preorder I] (M : System.{u, v} I) (D : PotentialFilter I) :=
  {α : ConsistentSet M D // IsDynamicElement α}

/-- Every consistent set `α` in a prefactor system is contained in a unique dynamic element
`⟨closure α, closure_isDynamicElement α⟩` (Section 2.4). -/
theorem existsUnique_dynamicElement_superset {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (α : ConsistentSet M.toSystem D) :
    ∃! γ : DynamicElement M.toSystem D, ∀ i : I, α.carrier i ⊆ γ.1.carrier i :=
  ⟨⟨closure α, closure_isDynamicElement α⟩, subset_closure α,
    fun γ hsub ↦ Subtype.ext (eq_closure_of_isDynamicElement γ.2 hsub)⟩

/-- The prefactor target `(EL(M_I), ∋)` of dynamic elements. -/
def DynamicElement.toPrefactorTarget {I : Type u} [Preorder I] (M : PrefactorSystem.{u, v} I)
    (D : PotentialFilter I) : PrefactorTarget M D where
  carrier := DynamicElement M.toSystem D
  pmap e i a := a ∈ e.1.carrier i
  definedSet_mem e := e.1.definedSet_mem
  pmap_of_pmap {e _ _} h {a' a} ha' ha := e.1.pmap_of_mem h a' a ha' ha

/-! ### Characterizations of `b_i ∈ α^m` and `α^m = β^m` -/

/-- Stage-wise union `α ∪ {b_i}` obtained by inserting `b : M.carrier i` into `α` at stage `i`. -/
def ConsistentSet.insertAt {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M D) (i : I) (b : M.carrier i)
    (j : I) : Set (M.carrier j) :=
  α.carrier j ∪ {x : M.carrier j | ∃ e : i = j, e ▸ b = x}

/-- Predicate stating that `α ∪ {b_i}` forms a consistent set. -/
def ConsistentSet.IsConsistentWith {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M D) (i : I) (b : M.carrier i) : Prop :=
  ∃ β : ConsistentSet M D, ∀ (j : I) (x : M.carrier j), x ∈ β.carrier j ↔ x ∈ α.insertAt i b j

/-- `b_i ∈ α^m` iff `a_{i'} ↦ b_i` for all `i' ≥ i` and `a_{i'} ∈ α_{i'}`. -/
theorem mem_closure_iff_forall_pmap {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) (i : I) (b : M.carrier i) :
    b ∈ (closure α).carrier i ↔
      ∀ (i' : I) (h : i ≤ i') (a' : M.carrier i'), a' ∈ α.carrier i' → M.pmap h a' b :=
  mem_closure_iff

/-- `b_i ∈ α^m` iff there are `D`-many `i' ≥ i` with `a_{i'} ↦ b_i` for some `a_{i'} ∈ α_{i'}`. -/
theorem mem_closure_iff_mem_filter {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) (i : I) (b : M.carrier i) :
    b ∈ (closure α).carrier i ↔
      {i' : I | ∃ a' ∈ α.carrier i', ∃ h : i ≤ i', M.pmap h a' b} ∈ D := by
  refine ⟨fun hb => ?_, fun hmem => mem_closure_iff.mpr fun i' h a' ha' => ?_⟩
  · exact D.mem_of_superset (D.inter_mem α.definedSet_mem (D.ici_mem i))
      fun i' ⟨⟨a', ha'⟩, hi⟩ => ⟨a', ha', hi, mem_closure_iff.mp hb i' hi a' ha'⟩
  · let _ : Nonempty I := ⟨i'⟩
    obtain ⟨k, ⟨⟨a_k, hak, hk, hpkb⟩, _⟩, hk'⟩ :=
      D.nonempty_of_mem (D.inter_mem (D.inter_mem hmem α.definedSet_mem) (D.ici_mem i'))
    exact (M.consistent_iff_pmap h a' b).mp
      ((M.consistent_def a' b).mpr ⟨k, hk', hk, a_k, α.pmap_of_mem hk' a_k a' hak ha', hpkb⟩)

/-- `b_i ∈ α^m` iff there are cofinally many `i' ≥ i` with `a_{i'} ↦ b_i` for some
`a_{i'} ∈ α_{i'}`. -/
theorem mem_closure_iff_isCofinal {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (α : ConsistentSet M.toSystem D) (i : I) (b : M.carrier i) :
    b ∈ (closure α).carrier i ↔
      IsCofinal {i' : I | ∃ a' ∈ α.carrier i', ∃ h : i ≤ i', M.pmap h a' b} := by
  refine ⟨fun hb => D.cofinal_of_mem ((mem_closure_iff_mem_filter α i b).mp hb),
    fun hcof => mem_closure_iff.mpr fun i' h a' ha' => ?_⟩
  obtain ⟨k, ⟨a_k, hak, hk, hpkb⟩, hk'⟩ := hcof i'
  exact (M.consistent_iff_pmap h a' b).mp
    ((M.consistent_def a' b).mpr ⟨k, hk', hk, a_k, α.pmap_of_mem hk' a_k a' hak ha', hpkb⟩)

/-- `b_i ∈ α^m` iff `α ∪ {b_i}` is a consistent set. -/
theorem mem_closure_iff_isConsistentWith {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (α : ConsistentSet M.toSystem D) (i : I) (b : M.carrier i) :
    b ∈ (closure α).carrier i ↔ α.IsConsistentWith i b := by
  refine ⟨fun hb => ?_, fun ⟨β, hβ⟩ => ?_⟩
  · have hsub : ∀ j, α.insertAt i b j ⊆ (closure α).carrier j := by
      intro j x hx
      rcases hx with hxα | ⟨rfl, rfl⟩
      · exact subset_closure α j hxα
      · exact hb
    refine ⟨⟨α.insertAt i b,
      fun h a' a ha' ha => (closure α).pmap_of_mem h a' a (hsub _ ha') (hsub _ ha),
      D.mem_of_superset α.definedSet_mem fun j ⟨a, ha⟩ => ⟨a, Or.inl ha⟩⟩,
      fun _ _ => Iff.rfl⟩
  · have hαβ : ∀ j, α.carrier j ⊆ β.carrier j := fun j x hx => (hβ j x).mpr (Or.inl hx)
    have hsub_cl : ∀ j, β.carrier j ⊆ (closure α).carrier j := fun j x hx =>
      mem_closure_iff.mpr fun k h a' ha' => β.pmap_of_mem h a' x (hαβ k ha') hx
    exact hsub_cl i ((hβ i b).mpr (Or.inr ⟨rfl, rfl⟩))

/-- Two consistent sets `α` and `β` have the same closure iff `a_i ≍ b_i` for all stages `i` and
all `a_i ∈ α_i`, `b_i ∈ β_i`. -/
theorem closure_eq_iff_consistent_same_stage {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (α β : ConsistentSet M.toSystem D) :
    closure α = closure β ↔
      ∀ (i : I) (a b : M.carrier i), a ∈ α.carrier i → b ∈ β.carrier i → M.Consistent a b := by
  refine ⟨fun heq i a b ha hb => ?_, fun hcons => ?_⟩
  · let _ : Nonempty I := ⟨i⟩
    obtain ⟨k, ⟨a_k, hak⟩, hk⟩ := D.nonempty_of_mem (D.inter_mem α.definedSet_mem (D.ici_mem i))
    have ha' : a ∈ (closure α).carrier i := subset_closure α i ha
    have hb' : b ∈ (closure α).carrier i := heq ▸ subset_closure β i hb
    exact (M.consistent_def a b).mpr
      ⟨k, hk, hk, a_k, mem_closure_iff.mp ha' k hk a_k hak, mem_closure_iff.mp hb' k hk a_k hak⟩
  · have hα_sub : ∀ (i : I), α.carrier i ⊆ (closure β).carrier i := by
      intro i a ha
      rw [mem_closure_iff_mem_filter]
      refine D.mem_of_superset
        (D.inter_mem (D.inter_mem β.definedSet_mem α.definedSet_mem) (D.ici_mem i)) ?_
      rintro i' ⟨⟨⟨b', hb'⟩, ⟨a', ha'⟩⟩, hi⟩
      exact ⟨b', hb', hi, M.pmap_of_consistent_left
        (M.consistent_symm (hcons i' a' b' ha' hb')) (α.pmap_of_mem hi a' a ha' ha)⟩
    exact (eq_closure_of_isDynamicElement (closure_isDynamicElement β) hα_sub).symm

/-- Two consistent sets `α` and `β` have the same closure iff `a_i ≍ b_j` for all stages `i, j`
and all `a_i ∈ α_i`, `b_j ∈ β_j`. -/
theorem closure_eq_iff_consistent_all_stages {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (α β : ConsistentSet M.toSystem D) :
    closure α = closure β ↔
      ∀ (i j : I) (a : M.carrier i) (b : M.carrier j),
        a ∈ α.carrier i → b ∈ β.carrier j → M.Consistent a b := by
  refine ⟨fun heq i j a b ha hb => ?_, fun hcons => ?_⟩
  · let _ : Nonempty I := ⟨i⟩
    obtain ⟨k, ⟨⟨a_k, hak⟩, hi⟩, hj⟩ := D.nonempty_of_mem
      (D.inter_mem (D.inter_mem α.definedSet_mem (D.ici_mem i)) (D.ici_mem j))
    have ha' : a ∈ (closure α).carrier i := subset_closure α i ha
    have hb' : b ∈ (closure α).carrier j := heq ▸ subset_closure β j hb
    exact (M.consistent_def a b).mpr
      ⟨k, hi, hj, a_k, mem_closure_iff.mp ha' k hi a_k hak, mem_closure_iff.mp hb' k hj a_k hak⟩
  · exact (closure_eq_iff_consistent_same_stage α β).mpr fun i a b ha hb => hcons i i a b ha hb

/-- An element `a : N.carrier` of a prefactor target `N` is a *limit element* of a consistent set
`α` iff `Ext(a) ~ α`, i.e., `closure (N.extConsistentSet a) = closure α`. -/
def PrefactorTarget.IsLimitOf {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D)
    (a : N.carrier) (α : ConsistentSet M.toSystem D) : Prop :=
  closure (N.extConsistentSet a) = closure α

/-- Every element `a` of a prefactor target `N` is a limit element of its extension `Ext(a)`. -/
theorem PrefactorTarget.isLimitOf_ext {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D) (a : N.carrier) :
    N.IsLimitOf a (N.extConsistentSet a) :=
  rfl

/-! ### Dynamic Elements as Factor Limit and Single-Universe Limit Characterizations -/

/-- The consistent set `{emb_i^{i'}(a_i) | i' ≥ i}` generated by embedding `a_i` upward. -/
def embConeConsistentSet {I : Type u} [Preorder I] (M : FactorSystem.{u, v} I)
    (D : PotentialFilter I) (i : I) (a_i : M.carrier i) : ConsistentSet M.toSystem D where
  carrier j := {b : M.carrier j | ∃ h : i ≤ j, b = M.emb.emb h a_i}
  pmap_of_mem {j j'} h b' b hb' hb := by
    obtain ⟨hj', rfl⟩ := (Iff.of_eq Set.mem_ofPred_eq).mp hb'
    obtain ⟨hj, rfl⟩ := (Iff.of_eq Set.mem_ofPred_eq).mp hb
    have hp1 : M.pmap h (M.emb.emb h (M.emb.emb hj a_i)) (M.emb.emb hj a_i) :=
      IsCoherentEmb.pmap_emb_self M.coherent_emb h (M.emb.emb hj a_i)
    have hc : M.Consistent (M.emb.emb hj' a_i) (M.emb.emb h (M.emb.emb hj a_i)) :=
      M.consistent_symm (M.emb.emb_trans hj h a_i)
    exact M.pmap_of_consistent_left hc hp1
  definedSet_mem :=
    D.mem_of_superset (D.ici_mem i) fun j hj =>
      ⟨M.emb.emb hj a_i, (Iff.of_eq Set.mem_ofPred_eq).mpr ⟨hj, rfl⟩⟩

/-- Canonical embedding `Emb_i(a_i) := {emb_i^{i'}(a_i) | i' ≥ i}^m` into `EL(M_I)`. -/
def elEmb {I : Type u} [Preorder I] (M : FactorSystem.{u, v} I) (D : PotentialFilter I)
    (i : I) (a_i : M.carrier i) : DynamicElement M.toSystem D :=
  ⟨closure (embConeConsistentSet M D i a_i), closure_isDynamicElement _⟩

/-- `DynamicElement M D` equipped with `elEmb` and `projOfTarget` forms a `FactorTarget` for any
factor system `M`. -/
noncomputable def elFactorTarget {I : Type u} [Preorder I] (M : FactorSystem.{u, v} I)
    (D : PotentialFilter I) : FactorTarget M D where
  toPrefactorTarget := DynamicElement.toPrefactorTarget M.toPrefactorSystem D
  Emb := elEmb M D
  Proj := projOfTarget (M := M.toPrefactorWithProj)
    (DynamicElement.toPrefactorTarget M.toPrefactorSystem D).toTarget
  Emb_consistent {i a b} hab := by
    apply Subtype.ext
    change closure (embConeConsistentSet M D i a) = closure (embConeConsistentSet M D i b)
    rw [closure_eq_iff_consistent_same_stage]
    intro j x y hx hy
    obtain ⟨hj, rfl⟩ := (Iff.of_eq Set.mem_ofPred_eq).mp hx
    obtain ⟨_, rfl⟩ := (Iff.of_eq Set.mem_ofPred_eq).mp hy
    exact M.emb.map_consistent hj hab
  Emb_emb {i i'} h a := by
    apply Subtype.ext
    change closure (embConeConsistentSet M D i' (M.emb.emb h a)) =
      closure (embConeConsistentSet M D i a)
    rw [closure_eq_iff_consistent_all_stages]
    intro j₁ j₂ x y hx hy
    obtain ⟨hj₁, rfl⟩ := (Iff.of_eq Set.mem_ofPred_eq).mp hx
    obtain ⟨hj₂, rfl⟩ := (Iff.of_eq Set.mem_ofPred_eq).mp hy
    let _ : Nonempty I := ⟨i⟩
    obtain ⟨k, hk₁, hk₂⟩ := D.nonempty_of_mem (D.inter_mem (D.ici_mem j₁) (D.ici_mem j₂))
    have hp1 : M.pmap hk₁ (M.emb.emb (h.trans (hj₁.trans hk₁)) a)
        (M.emb.emb hj₁ (M.emb.emb h a)) := by
      have hp0 := IsCoherentEmb.pmap_emb_self M.coherent_emb hk₁ (M.emb.emb hj₁ (M.emb.emb h a))
      have hc0 : M.Consistent (M.emb.emb (h.trans (hj₁.trans hk₁)) a)
          (M.emb.emb hk₁ (M.emb.emb hj₁ (M.emb.emb h a))) :=
        M.consistent_trans_self (M.consistent_symm (M.emb.emb_trans h (hj₁.trans hk₁) a))
          (M.consistent_symm (M.emb.emb_trans hj₁ hk₁ (M.emb.emb h a)))
      exact M.pmap_of_consistent_left hc0 hp0
    have hp2 : M.pmap hk₂ (M.emb.emb (h.trans (hj₁.trans hk₁)) a) (M.emb.emb hj₂ a) := by
      have hp0 := IsCoherentEmb.pmap_emb_self M.coherent_emb hk₂ (M.emb.emb hj₂ a)
      have hc0 : M.Consistent (M.emb.emb (h.trans (hj₁.trans hk₁)) a)
          (M.emb.emb hk₂ (M.emb.emb hj₂ a)) :=
        M.consistent_symm (M.emb.emb_trans hj₂ hk₂ a)
      exact M.pmap_of_consistent_left hc0 hp0
    exact (M.consistent_def _ _).mpr
      ⟨k, hk₁, hk₂, M.emb.emb (h.trans (hj₁.trans hk₁)) a, hp1, hp2⟩
  pmap_Emb {i' i} h {a' a} hp := by
    change a ∈ (closure (embConeConsistentSet M D i' a')).carrier i
    rw [mem_closure_iff_mem_filter]
    refine D.mem_of_superset (D.ici_mem i') fun j hj => ?_
    exact ⟨M.emb.emb hj a', (Iff.of_eq Set.mem_ofPred_eq).mpr ⟨hj, rfl⟩,
      h.trans hj, M.coherent_emb h hj a' a hp⟩
  Proj_proj {i i'} h e :=
    projOfTarget_proj (M := M.toPrefactorWithProj)
      (DynamicElement.toPrefactorTarget M.toPrefactorSystem D) h e
  pmap_Proj {i' i} h {e a_i} hp :=
    pmap_projOfTarget (M := M.toPrefactorWithProj)
      (DynamicElement.toPrefactorTarget M.toPrefactorSystem D) h hp
  Proj_Emb_pair i a := by
    have hmem : (DynamicElement.toPrefactorTarget M.toPrefactorSystem D).pmap
        (elEmb M D i a) i (M.emb.emb (le_refl i) a) :=
      subset_closure (embConeConsistentSet M D i a) i
        ((Iff.of_eq Set.mem_ofPred_eq).mpr ⟨le_refl i, rfl⟩)
    have hc1 := projOfTarget_consistent (M := M.toPrefactorWithProj)
      (DynamicElement.toPrefactorTarget M.toPrefactorSystem D) (le_refl i) hmem
    have hc2 := M.proj.map_consistent (le_refl i) (M.emb.emb_refl i a)
    exact M.consistent_trans_self (M.consistent_trans_self hc1 hc2) (M.proj.proj_refl i a)

/-- `(EL(M_I), ∋)` is a prefactor limit of any prefactor system `M`. -/
theorem el_isPrefactorLimit {I : Type u} [Preorder I] (M : PrefactorSystem.{u, v} I)
    (D : PotentialFilter I) :
    IsPrefactorLimit.{u, v, max u v, w₂} (DynamicElement.toPrefactorTarget M D) := by
  intro N
  refine ⟨fun a => ⟨closure (N.extConsistentSet a), closure_isDynamicElement _⟩,
    fun a i a_i hp => subset_closure (N.extConsistentSet a) i hp, fun Ψ hΨ => ?_⟩
  funext a
  apply Subtype.ext
  exact eq_closure_of_isDynamicElement (Ψ a).2 fun i a_i hp => hΨ a i a_i hp

/-- `(EL(M_I), ∋)` is a factor limit of any factor system `M`. -/
theorem el_isFactorLimit {I : Type u} [Preorder I] (M : FactorSystem.{u, v} I)
    (D : PotentialFilter I) :
    IsFactorLimit.{u, v, max u v, w₂} (elFactorTarget M D) :=
  fun N => el_isPrefactorLimit.{u, v, w₂} M.toPrefactorSystem D N.toPrefactorTarget

/-- A target `N` is *maximal* over `M` iff `Ext(a) ∈ EL(M_I)` for every `a : N.carrier`. -/
def PrefactorTarget.IsMaximal {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D) : Prop :=
  ∀ a : N.carrier, IsDynamicElement (N.extConsistentSet a)

/-- A target `N` is *extensional* over `M` iff `Ext(a) ~ Ext(b)` implies `a = b` for all
`a, b : N.carrier`. -/
def PrefactorTarget.IsExtensional {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D) : Prop :=
  ∀ a b : N.carrier, closure (N.extConsistentSet a) = closure (N.extConsistentSet b) → a = b

/-- A target `N` is *complete* over `M` iff every consistent set `α` admits a limit element
`a : N.carrier` with `Ext(a) ~ α`. -/
def PrefactorTarget.IsComplete {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D) : Prop :=
  ∀ α : ConsistentSet M.toSystem D, ∃ a : N.carrier, N.IsLimitOf a α

private theorem maximal_extensional_complete_of_equiv {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M D)
    (e : N.carrier ≃ DynamicElement M.toSystem D)
    (he : ∀ (a : N.carrier) (i : I) (a_i : M.carrier i), a_i ∈ (e a).1.carrier i ↔ N.pmap a i a_i) :
    N.IsMaximal ∧ N.IsExtensional ∧ N.IsComplete := by
  have he_ext : ∀ a : N.carrier, N.extConsistentSet a = (e a).1 := fun a =>
    ConsistentSet.ext (funext fun i => Set.ext fun a_i => (he a i a_i).symm)
  refine ⟨fun a => he_ext a ▸ (e a).2, fun a b hcl => ?_, fun α => ?_⟩
  · have h1 : closure (N.extConsistentSet a) = (e a).1 := by
      rw [he_ext a]
      exact (eq_closure_of_isDynamicElement (e a).2 fun _ _ h => h).symm
    have h2 : closure (N.extConsistentSet b) = (e b).1 := by
      rw [he_ext b]
      exact (eq_closure_of_isDynamicElement (e b).2 fun _ _ h => h).symm
    exact e.injective (Subtype.ext (h1.symm.trans (hcl.trans h2)))
  · refine ⟨e.symm ⟨closure α, closure_isDynamicElement α⟩, ?_⟩
    change closure (N.extConsistentSet (e.symm ⟨closure α, closure_isDynamicElement α⟩)) =
      closure α
    rw [he_ext, Equiv.apply_symm_apply]
    exact closure_idem α

/-- Every maximal, extensional, and complete prefactor target `N` satisfies the universal limit
property against prefactor targets in an arbitrary universe `w₂`. -/
theorem isPrefactorLimit_of_maximal_extensional_complete {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M D)
    (hmax : N.IsMaximal) (hext : N.IsExtensional) (hcomp : N.IsComplete) :
    IsPrefactorLimit.{u, v, w, w₂} N := by
  intro K
  classical
  let Φ : K.carrier → N.carrier := fun x => (hcomp (K.extConsistentSet x)).choose
  have hΦ_cl : ∀ x : K.carrier,
      closure (N.extConsistentSet (Φ x)) = closure (K.extConsistentSet x) :=
    fun x => (hcomp (K.extConsistentSet x)).choose_spec
  have hΦ_pmap : ∀ (x : K.carrier) (i : I) (a_i : M.carrier i),
      K.pmap x i a_i → N.pmap (Φ x) i a_i := by
    intro x i a_i hp
    have hm : a_i ∈ (closure (N.extConsistentSet (Φ x))).carrier i := by
      rw [hΦ_cl x]
      exact subset_closure (K.extConsistentSet x) i hp
    have heq := eq_closure_of_isDynamicElement (hmax (Φ x)) fun _ _ h => h
    rw [← heq] at hm
    exact hm
  refine ⟨Φ, hΦ_pmap, fun Ψ hΨ => ?_⟩
  funext x
  apply hext
  have hΨ_eq : N.extConsistentSet (Ψ x) = closure (K.extConsistentSet x) :=
    eq_closure_of_isDynamicElement (hmax (Ψ x)) fun i a_i hp => hΨ x i a_i hp
  have hΨ_cl : closure (N.extConsistentSet (Ψ x)) = closure (K.extConsistentSet x) := by
    rw [hΨ_eq]
    exact closure_idem _
  exact hΨ_cl.trans (hΦ_cl x).symm

/-- Single-universe characterization of prefactor limits: a prefactor target `N` is a prefactor
limit at `max u v w` iff `N` is maximal, extensional, and complete over `M`. -/
theorem isPrefactorLimit_iff_maximal_extensional_complete {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M D) :
    IsPrefactorLimit.{u, v, w, max u v w} N ↔
      N.IsMaximal ∧ N.IsExtensional ∧ N.IsComplete := by
  refine ⟨fun hlim => ?_, fun ⟨hmax, hext, hcomp⟩ =>
    isPrefactorLimit_of_maximal_extensional_complete N hmax hext hcomp⟩
  have hel : IsPrefactorLimit.{u, v, max u v, max w (max u v)}
      (DynamicElement.toPrefactorTarget M D) :=
    el_isPrefactorLimit.{u, v, max u v w} M D
  exact maximal_extensional_complete_of_equiv N
    (IsPrefactorLimit.uniqueEquivOfMax hlim hel)
    (pmap_uniqueEquivOfMax_iff hlim hel)

/-- Every `FactorTarget` whose underlying `PrefactorTarget` is maximal, extensional, and complete
is a factor limit against factor targets in an arbitrary universe `w₂`. -/
theorem isFactorLimit_of_maximal_extensional_complete {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : FactorTarget.{u, v, w} M D)
    (hmax : N.toPrefactorTarget.IsMaximal) (hext : N.toPrefactorTarget.IsExtensional)
    (hcomp : N.toPrefactorTarget.IsComplete) :
    IsFactorLimit.{u, v, w, w₂} N :=
  fun K => isPrefactorLimit_of_maximal_extensional_complete N.toPrefactorTarget
    hmax hext hcomp K.toPrefactorTarget

/-- For a factor system `M`, a `FactorTarget` `N` is a factor limit at `max u v w` iff its
underlying `PrefactorTarget` is a prefactor limit at `max u v w`. -/
theorem isFactorLimit_iff_isPrefactorLimit {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : FactorTarget.{u, v, w} M D) :
    IsFactorLimit.{u, v, w, max u v w} N ↔
      IsPrefactorLimit.{u, v, w, max u v w} N.toPrefactorTarget := by
  refine ⟨fun hfac => ?_, fun hpre K => hpre K.toPrefactorTarget⟩
  have hel : IsFactorLimit.{u, v, max u v, max w (max u v)} (elFactorTarget M D) :=
    el_isFactorLimit.{u, v, max u v w} M D
  exact (isPrefactorLimit_iff_maximal_extensional_complete N.toPrefactorTarget).mpr
    (maximal_extensional_complete_of_equiv N.toPrefactorTarget
      (IsFactorLimit.uniqueEquivOfMax hfac hel)
      (IsFactorLimit.pmap_uniqueEquivOfMax_iff hfac hel))

/-- Single-universe characterization of factor limits: a `FactorTarget` `N` is a factor limit at
`max u v w` iff its underlying `PrefactorTarget` is maximal, extensional, and complete over `M`. -/
theorem isFactorLimit_iff_maximal_extensional_complete {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : FactorTarget.{u, v, w} M D) :
    IsFactorLimit.{u, v, w, max u v w} N ↔
      N.toPrefactorTarget.IsMaximal ∧ N.toPrefactorTarget.IsExtensional ∧
        N.toPrefactorTarget.IsComplete :=
  (isFactorLimit_iff_isPrefactorLimit N).trans
    (isPrefactorLimit_iff_maximal_extensional_complete N.toPrefactorTarget)

/-! ### Preservation of Stability, Directness, and Inverseness -/

/-- If `M` is stable and `N` is maximal over `M`, then the compactification `compactifyPrefactor N`
is also stable. -/
theorem compactify_isStable_of_isMaximal {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M D) (hstab : M.toSystem.IsStable) (hmax : N.IsMaximal) :
    (compactifyPrefactor N).toSystem.IsStable := by
  rw [(compactifyPrefactor N).toSystem.isStable_def]
  intro y x h a' a b ha hc
  cases y with
  | top =>
    cases x with
    | top =>
      exact ha.trans ((compactify_consistent_top_iff N.toTarget a b).mp hc)
    | coe i =>
      have hc' : M.Consistent a.down b.down :=
        (compactifyPrefactor_consistent_coe_iff N a.down b.down).mp hc
      have hcl : closure (N.extConsistentSet a'.down) = N.extConsistentSet a'.down :=
        (eq_closure_of_isDynamicElement (hmax a'.down) fun _ _ h' => h').symm
      change b.down ∈ (N.extConsistentSet a'.down).carrier i
      rw [← hcl, mem_closure_iff]
      intro i' hi c' hc'_mem
      exact (M.toSystem.isStable_def.mp hstab) hi c' a.down b.down
        (N.pmap_of_pmap hi hc'_mem ha) hc'
  | coe i' =>
    cases x with
    | top => exact False.elim (WithTop.not_top_le_coe i' h)
    | coe i =>
      exact (M.toSystem.isStable_def.mp hstab) (WithTop.coe_le_coe.mp h) a'.down a.down b.down ha
        ((compactifyPrefactor_consistent_coe_iff N a.down b.down).mp hc)

private theorem pmap_iff_eq_emb_of_isExtensional {I : Type u} [Preorder I]
    {M : PrefactorWithEmb.{u, v} I} {D : PotentialFilter I}
    (N : TargetWithEmb.{u, v, w} M D) (hdir : IsDirect M)
    (hext : N.toPrefactorTarget.IsExtensional)
    (a : N.carrier) (i : I) (a_i : M.carrier i) :
    N.pmap a i a_i ↔ a = N.Emb i a_i := by
  refine ⟨fun hp => hext a (N.Emb i a_i) ?_, fun heq => ?_⟩
  · have h1 : ∀ (j : I),
        (N.toPrefactorTarget.extConsistentSet a).carrier j ⊆
          (closure (N.toPrefactorTarget.extConsistentSet (N.Emb i a_i))).carrier j := by
      intro j b hpb
      rw [mem_closure_iff_mem_filter]
      refine D.mem_of_superset
        (D.inter_mem (D.inter_mem (N.definedSet_mem a) (D.ici_mem i)) (D.ici_mem j)) ?_
      rintro i' ⟨⟨⟨a', ha'⟩, hi⟩, hj⟩
      have hma_i : M.pmap hi a' a_i := N.pmap_of_pmap hi ha' hp
      have hmb : M.pmap hj a' b := N.pmap_of_pmap hj ha' hpb
      have hcons : M.Consistent a' (M.emb.emb hi a_i) := (hdir hi a' a_i).mp hma_i
      have hp_emb : N.pmap (N.Emb i a_i) i' (M.emb.emb hi a_i) := by
        rw [← N.Emb_emb hi a_i]
        exact N.pmap_Emb (le_refl i') (M.pmap_refl i' _)
      exact ⟨M.emb.emb hi a_i, hp_emb, hj,
        M.pmap_of_consistent_left (M.consistent_symm hcons) hmb⟩
    exact (eq_closure_of_isDynamicElement
      (closure_isDynamicElement (N.toPrefactorTarget.extConsistentSet (N.Emb i a_i))) h1).symm
  · rw [heq]
    exact N.pmap_Emb (le_refl i) (M.pmap_refl i a_i)

/-- If `M` is direct and `N` is extensional over `M`, then `compactifyPrefactorWithEmb N` is direct
and `N.definedSet a` contains an up-set `Set.Ici i` for every `a : N.carrier`. -/
theorem compactify_isDirect_of_isExtensional {I : Type u} [Preorder I] [Nonempty I]
    {M : PrefactorWithEmb.{u, v} I} {D : PotentialFilter I}
    (N : TargetWithEmb.{u, v, w} M D) (hdir : IsDirect M)
    (hext : N.toPrefactorTarget.IsExtensional) :
    IsDirect (compactifyPrefactorWithEmb N) ∧
      ∀ a : N.carrier, ∃ i : I, Set.Ici i ⊆ N.definedSet a := by
  refine ⟨fun {x y} h a' a => ?_, fun a => ?_⟩
  · cases y with
    | top =>
      cases x with
      | top =>
        exact ⟨fun hp => (compactify N.toTarget).consistent_of_pmap hp,
          (compactify_consistent_top_iff N.toTarget a' a).mp⟩
      | coe i =>
        exact (pmap_iff_eq_emb_of_isExtensional N hdir hext a'.down i a.down).trans <|
          Iff.trans ⟨congrArg ULift.up, congrArg ULift.down⟩
            (compactify_consistent_top_iff N.toTarget a' ⟨N.Emb i a.down⟩).symm
    | coe i' =>
      cases x with
      | top => exact False.elim (WithTop.not_top_le_coe i' h)
      | coe i =>
        exact (hdir (WithTop.coe_le_coe.mp h) a'.down a.down).trans
          (compactifyPrefactor_consistent_coe_iff N.toPrefactorTarget
            a'.down (M.emb.emb (WithTop.coe_le_coe.mp h) a.down)).symm
  · obtain ⟨i, a_i, hp⟩ := D.nonempty_of_mem (N.definedSet_mem a)
    have ha : a = N.Emb i a_i := (pmap_iff_eq_emb_of_isExtensional N hdir hext a i a_i).mp hp
    refine ⟨i, fun i' hi => ⟨M.emb.emb hi a_i, ?_⟩⟩
    rw [ha, ← N.Emb_emb hi a_i]
    exact N.pmap_Emb (le_refl i') (M.pmap_refl i' _)

/-- If `M` is inverse and `N` is maximal over `M`, then `compactifyPrefactorWithProj N` is inverse
and `N.definedSet a = Set.univ` for every `a : N.carrier`. -/
theorem compactify_isInverse_of_isMaximal {I : Type u} [Preorder I]
    {M : PrefactorWithProj.{u, v} I} {D : PotentialFilter I}
    (N : TargetWithProj.{u, v, w} M D) (hinv : IsInverse M)
    (hmax : N.toPrefactorTarget.IsMaximal) :
    IsInverse (compactifyPrefactorWithProj N) ∧
      ∀ a : N.carrier, N.definedSet a = Set.univ := by
  have key : ∀ (a : N.carrier) (i : I) (a_i : M.carrier i),
      N.pmap a i a_i ↔ M.Consistent (N.Proj i a) a_i := by
    intro a i a_i
    refine ⟨fun hp => M.consistent_of_pmap (N.pmap_Proj (le_refl i) hp), fun hc => ?_⟩
    have hcl : closure (N.toPrefactorTarget.extConsistentSet a) =
        N.toPrefactorTarget.extConsistentSet a :=
      (eq_closure_of_isDynamicElement (hmax a) fun _ _ h => h).symm
    change a_i ∈ (N.toPrefactorTarget.extConsistentSet a).carrier i
    rw [← hcl, mem_closure_iff_mem_filter]
    refine D.mem_of_superset (D.inter_mem (N.definedSet_mem a) (D.ici_mem i)) ?_
    rintro i' ⟨⟨a', ha'⟩, hi⟩
    have hc1 : M.Consistent (N.Proj i' a) a' :=
      M.consistent_of_pmap (N.pmap_Proj (le_refl i') ha')
    have hc2 : M.Consistent (M.proj.proj hi (N.Proj i' a)) (M.proj.proj hi a') :=
      M.proj.map_consistent hi hc1
    have hc3 : M.Consistent (M.proj.proj hi a') a_i :=
      M.consistent_trans_self
        (M.consistent_trans_self (M.consistent_symm hc2) (N.Proj_proj hi a)) hc
    exact ⟨a', ha', hi, (hinv hi a' a_i).mpr hc3⟩
  refine ⟨fun {x y} h a' a => ?_, fun a => Set.eq_univ_of_forall fun i => ?_⟩
  · cases y with
    | top =>
      cases x with
      | top =>
        exact ⟨fun hp => (compactify N.toTarget).consistent_of_pmap hp,
          (compactify_consistent_top_iff N.toTarget a' a).mp⟩
      | coe i =>
        exact (key a'.down i a.down).trans
          (compactifyPrefactor_consistent_coe_iff N.toPrefactorTarget
            (N.Proj i a'.down) a.down).symm
    | coe i' =>
      cases x with
      | top => exact False.elim (WithTop.not_top_le_coe i' h)
      | coe i =>
        exact (hinv (WithTop.coe_le_coe.mp h) a'.down a.down).trans
          (compactifyPrefactor_consistent_coe_iff N.toPrefactorTarget
            (M.proj.proj (WithTop.coe_le_coe.mp h) a'.down) a.down).symm
  · exact ⟨N.Proj i a, (key a i (N.Proj i a)).mpr (M.consistent_refl (N.Proj i a))⟩

/-- If `M` is stable and `N` is a prefactor limit of `M`, then `compactifyPrefactor N` is
stable (Corollary `\label{invdiecor}`). -/
theorem compactify_isStable_of_isPrefactorLimit {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M D) (hstab : M.toSystem.IsStable)
    (hlim : IsPrefactorLimit.{u, v, w, max u v w} N) :
    (compactifyPrefactor N).toSystem.IsStable :=
  compactify_isStable_of_isMaximal N hstab
    ((isPrefactorLimit_iff_maximal_extensional_complete N).mp hlim).1

/-- If `M` is a direct prefactor system with embeddings and `N` is a prefactor limit of `M`, then
`compactifyPrefactorWithEmb N` is direct (Corollary `\label{invdiecor}`). -/
theorem compactify_isDirect_of_isPrefactorLimit {I : Type u} [Preorder I] [Nonempty I]
    {M : PrefactorWithEmb.{u, v} I} {D : PotentialFilter I}
    (N : TargetWithEmb.{u, v, w} M D) (hdir : IsDirect M)
    (hlim : IsPrefactorLimit.{u, v, w, max u v w} N.toPrefactorTarget) :
    IsDirect (compactifyPrefactorWithEmb N) :=
  (compactify_isDirect_of_isExtensional N hdir
    ((isPrefactorLimit_iff_maximal_extensional_complete N.toPrefactorTarget).mp hlim).2.1).1

/-- If `M` is an inverse prefactor system with projections and `N` is a prefactor limit of `M`,
then `compactifyPrefactorWithProj N` is inverse (Corollary `\label{invdiecor}`). -/
theorem compactify_isInverse_of_isPrefactorLimit {I : Type u} [Preorder I]
    {M : PrefactorWithProj.{u, v} I} {D : PotentialFilter I}
    (N : TargetWithProj.{u, v, w} M D) (hinv : IsInverse M)
    (hlim : IsPrefactorLimit.{u, v, w, max u v w} N.toPrefactorTarget) :
    IsInverse (compactifyPrefactorWithProj N) :=
  (compactify_isInverse_of_isMaximal N hinv
    ((isPrefactorLimit_iff_maximal_extensional_complete N.toPrefactorTarget).mp hlim).1).1

/-- If `M` is direct and `N` is a factor limit of `M`, then `(compactifyFactorSystem N)` is
direct (Corollary `\label{invdiecor}`). -/
theorem compactify_isDirect_of_isFactorLimit {I : Type u} [Preorder I] [Nonempty I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : FactorTarget.{u, v, w} M D) (hdir : IsDirect M.toPrefactorWithEmb)
    (hlim : IsFactorLimit.{u, v, w, max u v w} N) :
    IsDirect (compactifyFactorSystem N).toPrefactorWithEmb := by
  rw [compactifyFactorSystem_toPrefactorWithEmb]
  exact compactify_isDirect_of_isPrefactorLimit N.toTargetWithEmb hdir
    ((isFactorLimit_iff_isPrefactorLimit N).mp hlim)

/-- If `M` is inverse and `N` is a factor limit of `M`, then `(compactifyFactorSystem N)` is
inverse (Corollary `\label{invdiecor}`). -/
theorem compactify_isInverse_of_isFactorLimit {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : FactorTarget.{u, v, w} M D) (hinv : IsInverse M.toPrefactorWithProj)
    (hlim : IsFactorLimit.{u, v, w, max u v w} N) :
    IsInverse (compactifyFactorSystem N).toPrefactorWithProj := by
  rw [compactifyFactorSystem_toPrefactorWithProj]
  exact compactify_isInverse_of_isPrefactorLimit N.toTargetWithProj hinv
    ((isFactorLimit_iff_isPrefactorLimit N).mp hlim)

end Papers.arxiv_2407_00220
