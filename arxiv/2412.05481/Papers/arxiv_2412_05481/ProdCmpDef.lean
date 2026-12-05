module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05481.BasicOps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Construction and Semantics of Compatible Product (`PROD-CMP`)

This module defines Lemma 1 (`decomposability_of_product`), the node space and transition function
for Algorithm 2 (`alg:prodcmp`, `prodCmpCircuit`), and proves its scope and evaluation semantics.
Structural properties, complexity bounds, and Theorem 2 live in `ProdCmp.lean`.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N N' : Type*} [Fintype N] [Fintype N']

/-! ## Lemma 1 (Decomposability of Product) -/

/-- **Lemma 1 (Decomposability of Product)** (`lem:decprod`, `main.tex:987-997`):
If `(V₁, V₂)` and `(V'₁, V'₂)` are disjoint scope pairs that agree on the shared variables `X`
(containing `(V₁ ∪ V₂) ∩ (V'₁ ∪ V'₂)`), then `V₁ ∪ V'₁` and `V₂ ∪ V'₂` are disjoint. -/
theorem decomposability_of_product {V₁ V₂ V'₁ V'₂ X : Finset ι}
    (h1 : Disjoint V₁ V₂) (h2 : Disjoint V'₁ V'₂)
    (hinter : (V₁ ∪ V₂) ∩ (V'₁ ∪ V'₂) ⊆ X)
    (hl : V₁ ∩ X = V'₁ ∩ X) (hr : V₂ ∩ X = V'₂ ∩ X) :
    Disjoint (V₁ ∪ V'₁) (V₂ ∪ V'₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_union.mp hv1 with h11 | h12 <;>
  rcases Finset.mem_union.mp hv2 with h21 | h22
  · exact Finset.disjoint_left.mp h1 h11 h21
  · have hvX : v ∈ X := hinter (Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ h11, Finset.mem_union_right _ h22⟩)
    have hv2' : v ∈ V₂ ∩ X := hr ▸ Finset.mem_inter.mpr ⟨h22, hvX⟩
    exact Finset.disjoint_left.mp h1 h11 (Finset.mem_inter.mp hv2').1
  · have hvX : v ∈ X := hinter (Finset.mem_inter.mpr
      ⟨Finset.mem_union_right _ h21, Finset.mem_union_left _ h12⟩)
    have hv1' : v ∈ V₁ ∩ X := hl.symm ▸ Finset.mem_inter.mpr ⟨h12, hvX⟩
    exact Finset.disjoint_left.mp h1 (Finset.mem_inter.mp hv1').1 h21
  · exact Finset.disjoint_left.mp h2 h12 h22

/-! ## Algorithm 2 (`PROD-CMP`) Node Space and Construction -/

/-- Underlying node tags for `PROD-CMP(C, C')`: copied left/right disjoint subgraph nodes and
paired nodes `(u, u')`. -/
inductive ProdCmpNode (N N' : Type*) where
  /-- Copied node from the left circuit `C` (disjoint from shared variables). -/
  | left (u : N)
  /-- Copied node from the right circuit `C'` (disjoint from shared variables). -/
  | right (u' : N')
  /-- Paired product node for `(u, u')` with matching shared-variable scope. -/
  | pair (u : N) (u' : N')
  deriving DecidableEq

/-- Equivalence between `ProdCmpNode N N'` and `N ⊕ N' ⊕ (N × N')`. -/
def prodCmpNodeEquiv (N N' : Type*) : ProdCmpNode N N' ≃ N ⊕ N' ⊕ (N × N') where
  toFun
    | .left u => Sum.inl u
    | .right u' => Sum.inr (Sum.inl u')
    | .pair u u' => Sum.inr (Sum.inr (u, u'))
  invFun
    | Sum.inl u => .left u
    | Sum.inr (Sum.inl u') => .right u'
    | Sum.inr (Sum.inr (u, u')) => .pair u u'
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with u | u' | ⟨u, u'⟩ <;> rfl

instance (M M' : Type*) [Fintype M] [Fintype M'] : Fintype (ProdCmpNode M M') :=
  Fintype.ofEquiv (M ⊕ M' ⊕ (M × M')) (prodCmpNodeEquiv M M').symm

/-- Validity invariant for nodes in `prodCmpCircuit C C'`. -/
def ProdCmpValid (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') :
    ProdCmpNode N N' → Prop
  | .left u => C.scope u ⊆ C.vars ∧ Disjoint (C.scope u) (C.vars ∩ C'.vars)
  | .right u' => C'.scope u' ⊆ C'.vars ∧ Disjoint (C'.scope u') (C.vars ∩ C'.vars)
  | .pair u u' =>
      C.scope u ⊆ C.vars ∧ C'.scope u' ⊆ C'.vars ∧
      C.scope u ∩ (C.vars ∩ C'.vars) = C'.scope u' ∩ (C.vars ∩ C'.vars)

instance instDecidableProdCmpValid (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') :
    DecidablePred (ProdCmpValid C C')
  | .left u => decidable_of_iff (C.scope u ⊆ C.vars ∧ Disjoint (C.scope u) (C.vars ∩ C'.vars))
      (by unfold ProdCmpValid; rfl)
  | .right u' =>
      decidable_of_iff (C'.scope u' ⊆ C'.vars ∧ Disjoint (C'.scope u') (C.vars ∩ C'.vars))
        (by unfold ProdCmpValid; rfl)
  | .pair u u' =>
      decidable_of_iff
        (C.scope u ⊆ C.vars ∧ C'.scope u' ⊆ C'.vars ∧
          C.scope u ∩ (C.vars ∩ C'.vars) = C'.scope u' ∩ (C.vars ∩ C'.vars))
        (by unfold ProdCmpValid; rfl)

/-- The finite subtype of valid `PROD-CMP` nodes. -/
abbrev ProdCmpVNode (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') : Type _ :=
  { p : ProdCmpNode N N' // ProdCmpValid C C' p }

/-- Helper: if `A` and `B` are disjoint and agree on `X`, both are disjoint from `X`. -/
theorem disjoint_inter_of_disjoint_and_eq {A B X : Finset ι}
    (hdisj : Disjoint A B) (heq : A ∩ X = B ∩ X) :
    Disjoint A X ∧ Disjoint B X := by
  have hA : Disjoint A X := by
    rw [Finset.disjoint_left]
    intro v hvA hvX
    have hvB : v ∈ B ∩ X := heq ▸ Finset.mem_inter.mpr ⟨hvA, hvX⟩
    exact Finset.disjoint_left.mp hdisj hvA (Finset.mem_inter.mp hvB).1
  have hB : Disjoint B X := by
    rw [Finset.disjoint_left]
    intro v hvB hvX
    have hvA : v ∈ A ∩ X := heq.symm ▸ Finset.mem_inter.mpr ⟨hvB, hvX⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hvA).1 hvB
  exact ⟨hA, hB⟩

/-- Helper: constructing `C.Splits X l r` from non-disjointness of both children. -/
theorem splits_of_not_disjoint (C : AlgCircuit ι Dom S N) {X : Finset ι} {l r : N}
    (hl : ¬Disjoint (C.scope l) X) (hr : ¬Disjoint (C.scope r) X) : C.Splits X l r :=
  (splits_iff C X l r).mpr
    ⟨Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hl (Finset.disjoint_iff_inter_eq_empty.mpr h)),
     Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hr (Finset.disjoint_iff_inter_eq_empty.mpr h))⟩

/-- A univariate input node cannot match the `X`-scope of a decomposable `X`-splitting product. -/
theorem not_input_eq_splitting_prod
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hdec' : C'.IsDecomposable) (huni : C.IsUnivariate)
    {u : N} {s : Finset ι} {fn dep} (hku : C.kind u = .input s fn dep)
    {u' l' r' : N'} (hku' : C'.kind u' = .prod l' r') {X : Finset ι}
    (hsp' : C'.Splits X l' r') (heq : C.scope u ∩ X = C'.scope u' ∩ X) : False := by
  have h1 : (C.scope u ∩ X).card ≤ 1 := by
    rw [C.scope_input hku]
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      ((isUnivariate_iff C).mp huni u s fn dep hku)
  have hsp'_p := (splits_iff C' X l' r').mp hsp'
  have hd : Disjoint (C'.scope l' ∩ X) (C'.scope r' ∩ X) :=
    ((isDecomposable_iff C').mp hdec' u' l' r' hku').mono
      Finset.inter_subset_left Finset.inter_subset_left
  have h2 : 2 ≤ (C'.scope u' ∩ X).card := by
    rw [C'.scope_prod hku', Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hd]
    have hl : 1 ≤ (C'.scope l' ∩ X).card := Finset.card_pos.mpr hsp'_p.1
    have hr : 1 ≤ (C'.scope r' ∩ X).card := Finset.card_pos.mpr hsp'_p.2
    omega
  rw [heq] at h1
  omega

/-- Scope of any sum child is a subset of the parent's scope. -/
theorem scope_child_subset_sum (C : AlgCircuit ι Dom S N) {u : N} {cs : List N}
    {hne : cs ≠ []} (hk : C.kind u = .sum cs hne) {v : N} (hv : v ∈ cs) :
    C.scope v ⊆ C.scope u :=
  fun _ hi ↦ (C.mem_scope_sum_iff hk).mpr ⟨v, hv, hi⟩

/-- Scope of the left child of a product is a subset of the parent's scope. -/
theorem scope_left_subset_prod (C : AlgCircuit ι Dom S N) {u l r : N}
    (hk : C.kind u = .prod l r) : C.scope l ⊆ C.scope u := by
  rw [C.scope_prod hk]; exact Finset.subset_union_left

/-- Scope of the right child of a product is a subset of the parent's scope. -/
theorem scope_right_subset_prod (C : AlgCircuit ι Dom S N) {u l r : N}
    (hk : C.kind u = .prod l r) : C.scope r ⊆ C.scope u := by
  rw [C.scope_prod hk]; exact Finset.subset_union_right

private theorem inter_eq_of_prod_disjoint_left (C : AlgCircuit ι Dom S N) {u l r : N}
    (hk : C.kind u = .prod l r) {X : Finset ι} (hd : Disjoint (C.scope l) X) :
    C.scope r ∩ X = C.scope u ∩ X := by
  rw [C.scope_prod hk, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.empty_union]

private theorem inter_eq_of_prod_disjoint_right (C : AlgCircuit ι Dom S N) {u l r : N}
    (hk : C.kind u = .prod l r) {X : Finset ι} (hd : Disjoint (C.scope r) X) :
    C.scope l ∩ X = C.scope u ∩ X := by
  rw [C.scope_prod hk, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty]

private def prodCmpKindLeft (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u : N) (hval : ProdCmpValid C C' (.left u)) :
    (k : NodeKind ι Dom S N) → C.kind u = k → NodeKind ι Dom S (ProdCmpVNode C C')
  | .input s fn dep, _ => .input s fn dep
  | .prod l r, hk =>
    .prod
      ⟨.left l, (C.scope_left_subset_prod hk).trans hval.1,
        hval.2.mono_left (C.scope_left_subset_prod hk)⟩
      ⟨.left r, (C.scope_right_subset_prod hk).trans hval.1,
        hval.2.mono_left (C.scope_right_subset_prod hk)⟩
  | .sum cs hne, hk =>
    let cs' : List (ProdCmpVNode C C') := cs.attach.map fun ⟨v, hv⟩ ↦
      ⟨.left v, (C.scope_child_subset_sum hk hv).trans hval.1,
        hval.2.mono_left (C.scope_child_subset_sum hk hv)⟩
    .sum cs' (by simp [cs', hne])

private def prodCmpKindRight (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u' : N') (hval : ProdCmpValid C C' (.right u')) :
    (k' : NodeKind ι Dom S N') → C'.kind u' = k' → NodeKind ι Dom S (ProdCmpVNode C C')
  | .input s fn dep, _ => .input s fn dep
  | .prod l' r', hk' =>
    .prod
      ⟨.right l', (C'.scope_left_subset_prod hk').trans hval.1,
        hval.2.mono_left (C'.scope_left_subset_prod hk')⟩
      ⟨.right r', (C'.scope_right_subset_prod hk').trans hval.1,
        hval.2.mono_left (C'.scope_right_subset_prod hk')⟩
  | .sum cs' hne', hk' =>
    let cs'' : List (ProdCmpVNode C C') := cs'.attach.map fun ⟨v', hv'⟩ ↦
      ⟨.right v', (C'.scope_child_subset_sum hk' hv').trans hval.1,
        hval.2.mono_left (C'.scope_child_subset_sum hk' hv')⟩
    .sum cs'' (by simp [cs'', hne'])

private def prodCmpKindPair (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    (u : N) (u' : N') (hval : ProdCmpValid C C' (.pair u u')) :
    (k : NodeKind ι Dom S N) → C.kind u = k →
    (k' : NodeKind ι Dom S N') → C'.kind u' = k' → NodeKind ι Dom S (ProdCmpVNode C C')
  | .sum cs hne, hku, .sum cs' hne', hku' =>
    let X := C.vars ∩ C'.vars
    have hsm := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).1
    have hsm' := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).2.2.1
    let mk (v : { w // w ∈ cs }) (v' : { w' // w' ∈ cs' }) : ProdCmpVNode C C' :=
      ⟨.pair v.1 v'.1,
        by rw [C.scope_child_eq_of_smooth hsm hku v.2]; exact hval.1,
        by rw [C'.scope_child_eq_of_smooth hsm' hku' v'.2]; exact hval.2.1,
        by rw [C.scope_child_eq_of_smooth hsm hku v.2,
               C'.scope_child_eq_of_smooth hsm' hku' v'.2]; exact hval.2.2⟩
    let children : List (ProdCmpVNode C C') :=
      cs.attach.flatMap fun v ↦ cs'.attach.map fun v' ↦ mk v v'
    .sum children (by
      intro hnil
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil cs hne
      obtain ⟨v', hv'⟩ := List.exists_mem_of_ne_nil cs' hne'
      have hmem : mk ⟨v, hv⟩ ⟨v', hv'⟩ ∈ children :=
        List.mem_flatMap.mpr ⟨⟨v, hv⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨⟨v', hv'⟩, List.mem_attach _ _, rfl⟩⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem)
  | .sum cs hne, hku, .input _ _ _, _
  | .sum cs hne, hku, .prod _ _, _ =>
    let X := C.vars ∩ C'.vars
    have hsm := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).1
    let children : List (ProdCmpVNode C C') := cs.attach.map fun ⟨v, hv⟩ ↦
      ⟨.pair v u',
        by rw [C.scope_child_eq_of_smooth hsm hku hv]; exact hval.1,
        hval.2.1,
        by rw [C.scope_child_eq_of_smooth hsm hku hv]; exact hval.2.2⟩
    .sum children (by simp [children, hne])
  | .input _ _ _, _, .sum cs' hne', hku'
  | .prod _ _, _, .sum cs' hne', hku' =>
    let X := C.vars ∩ C'.vars
    have hsm' := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).2.2.1
    let children : List (ProdCmpVNode C C') := cs'.attach.map fun ⟨v', hv'⟩ ↦
      ⟨.pair u v',
        hval.1,
        by rw [C'.scope_child_eq_of_smooth hsm' hku' hv']; exact hval.2.1,
        by rw [C'.scope_child_eq_of_smooth hsm' hku' hv']; exact hval.2.2⟩
    .sum children (by simp [children, hne'])
  | .input s fn dep, _, .input s' fn' dep', _ =>
    .input (s ∪ s') (prodFn fn fn') fun x y hxy ↦ by
      rw [prodFn_eq, prodFn_eq,
          dep x y (fun i hi ↦ hxy i (Finset.mem_union_left _ hi)),
          dep' x y (fun i hi ↦ hxy i (Finset.mem_union_right _ hi))]
  | .prod l r, hku, .input _ _ _, hku' =>
    let X := C.vars ∩ C'.vars
    if hdl : Disjoint (C.scope l) X then
      .prod
        ⟨.left l, (C.scope_left_subset_prod hku).trans hval.1, hdl⟩
        ⟨.pair r u', (C.scope_right_subset_prod hku).trans hval.1, hval.2.1,
          (C.inter_eq_of_prod_disjoint_left hku hdl).trans hval.2.2⟩
    else if hdr : Disjoint (C.scope r) X then
      .prod
        ⟨.pair l u', (C.scope_left_subset_prod hku).trans hval.1, hval.2.1,
          (C.inter_eq_of_prod_disjoint_right hku hdr).trans hval.2.2⟩
        ⟨.left r, (C.scope_right_subset_prod hku).trans hval.1, hdr⟩
    else
      have hdec := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).2.1
      (not_input_eq_splitting_prod C' C hdec huni' hku' hku
        (splits_of_not_disjoint C hdl hdr) hval.2.2.symm).elim
  | .input _ _ _, hku, .prod l' r', hku' =>
    let X := C.vars ∩ C'.vars
    if hdl' : Disjoint (C'.scope l') X then
      .prod
        ⟨.right l', (C'.scope_left_subset_prod hku').trans hval.2.1, hdl'⟩
        ⟨.pair u r', hval.1, (C'.scope_right_subset_prod hku').trans hval.2.1,
          hval.2.2.trans (C'.inter_eq_of_prod_disjoint_left hku' hdl').symm⟩
    else if hdr' : Disjoint (C'.scope r') X then
      .prod
        ⟨.pair u l', hval.1, (C'.scope_left_subset_prod hku').trans hval.2.1,
          hval.2.2.trans (C'.inter_eq_of_prod_disjoint_right hku' hdr').symm⟩
        ⟨.right r', (C'.scope_right_subset_prod hku').trans hval.2.1, hdr'⟩
    else
      have hdec' := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).2.2.2.1
      (not_input_eq_splitting_prod C C' hdec' huni hku hku'
        (splits_of_not_disjoint C' hdl' hdr') hval.2.2).elim
  | .prod l r, hku, .prod l' r', hku' =>
    let X := C.vars ∩ C'.vars
    if hdl : Disjoint (C.scope l) X then
      .prod
        ⟨.left l, (C.scope_left_subset_prod hku).trans hval.1, hdl⟩
        ⟨.pair r u', (C.scope_right_subset_prod hku).trans hval.1, hval.2.1,
          (C.inter_eq_of_prod_disjoint_left hku hdl).trans hval.2.2⟩
    else if hdr : Disjoint (C.scope r) X then
      .prod
        ⟨.pair l u', (C.scope_left_subset_prod hku).trans hval.1, hval.2.1,
          (C.inter_eq_of_prod_disjoint_right hku hdr).trans hval.2.2⟩
        ⟨.left r, (C.scope_right_subset_prod hku).trans hval.1, hdr⟩
    else if hdl' : Disjoint (C'.scope l') X then
      .prod
        ⟨.right l', (C'.scope_left_subset_prod hku').trans hval.2.1, hdl'⟩
        ⟨.pair u r', hval.1, (C'.scope_right_subset_prod hku').trans hval.2.1,
          hval.2.2.trans (C'.inter_eq_of_prod_disjoint_left hku' hdl').symm⟩
    else if hdr' : Disjoint (C'.scope r') X then
      .prod
        ⟨.pair u l', hval.1, (C'.scope_left_subset_prod hku').trans hval.2.1,
          hval.2.2.trans (C'.inter_eq_of_prod_disjoint_right hku' hdr').symm⟩
        ⟨.right r', (C'.scope_right_subset_prod hku').trans hval.2.1, hdr'⟩
    else
      have hsplit := ((isXCompatible_iff C C' X).mp ((isCompatible_iff C C').mp hcmp)).2.2.2.2.2
        u l r hku (splits_of_not_disjoint C hdl hdr)
        u' l' r' hku' (splits_of_not_disjoint C' hdl' hdr') hval.2.2
      .prod
        ⟨.pair l l', (C.scope_left_subset_prod hku).trans hval.1,
          (C'.scope_left_subset_prod hku').trans hval.2.1, hsplit.1⟩
        ⟨.pair r r', (C.scope_right_subset_prod hku).trans hval.1,
          (C'.scope_right_subset_prod hku').trans hval.2.1, hsplit.2⟩

/-- Node transition function for Algorithm 2 (`alg:prodcmp`, `main.tex:876-896`). -/
def prodCmpKind (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    ProdCmpVNode C C' → NodeKind ι Dom S (ProdCmpVNode C C')
  | ⟨.left u, hval⟩ => prodCmpKindLeft C C' u hval (C.kind u) rfl
  | ⟨.right u', hval⟩ => prodCmpKindRight C C' u' hval (C'.kind u') rfl
  | ⟨.pair u u', hval⟩ =>
    if hdisj : Disjoint (C.scope u) (C'.scope u') then
      have hd := disjoint_inter_of_disjoint_and_eq hdisj hval.2.2
      .prod ⟨.left u, hval.1, hd.1⟩ ⟨.right u', hval.2.1, hd.2⟩
    else
      prodCmpKindPair C C' hcmp huni huni' u u' hval (C.kind u) rfl (C'.kind u') rfl

/-! ### Clean Reduction Lemmas for `prodCmpKind` -/

private theorem prodCmpKind_left_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hcmp : C.IsCompatible C'} {huni : C.IsUnivariate} {huni' : C'.IsUnivariate}
    {u : N} {hval : ProdCmpValid C C' (.left u)} {k : NodeKind ι Dom S N} (hku : C.kind u = k) :
    prodCmpKind C C' hcmp huni huni' ⟨.left u, hval⟩ =
      prodCmpKindLeft C C' u hval k hku := by
  dsimp only [prodCmpKind]
  exact (show ∀ k₁ (hk₁ : C.kind u = k₁), ∀ (heq : k₁ = k),
    prodCmpKindLeft C C' u hval k₁ hk₁ = prodCmpKindLeft C C' u hval k (hk₁.trans heq) by
    rintro _ _ rfl; rfl) (C.kind u) rfl hku

private theorem prodCmpKind_right_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hcmp : C.IsCompatible C'} {huni : C.IsUnivariate} {huni' : C'.IsUnivariate}
    {u' : N'} {hval : ProdCmpValid C C' (.right u')} {k' : NodeKind ι Dom S N'}
    (hku' : C'.kind u' = k') :
    prodCmpKind C C' hcmp huni huni' ⟨.right u', hval⟩ =
      prodCmpKindRight C C' u' hval k' hku' := by
  dsimp only [prodCmpKind]
  exact (show ∀ k₁ (hk₁ : C'.kind u' = k₁), ∀ (heq : k₁ = k'),
    prodCmpKindRight C C' u' hval k₁ hk₁ = prodCmpKindRight C C' u' hval k' (hk₁.trans heq) by
    rintro _ _ rfl; rfl) (C'.kind u') rfl hku'

private theorem prodCmpKind_pair_disj {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hcmp : C.IsCompatible C'} {huni : C.IsUnivariate} {huni' : C'.IsUnivariate}
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : Disjoint (C.scope u) (C'.scope u')) :
    ∃ hl hr, prodCmpKind C C' hcmp huni huni' ⟨.pair u u', hval⟩ =
      .prod ⟨.left u, hl⟩ ⟨.right u', hr⟩ := by
  have hd := disjoint_inter_of_disjoint_and_eq hdisj hval.2.2
  refine ⟨⟨hval.1, hd.1⟩, ⟨hval.2.1, hd.2⟩, ?_⟩
  simp only [prodCmpKind, hdisj, ↓reduceDIte]

private theorem prodCmpKind_pair_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hcmp : C.IsCompatible C'} {huni : C.IsUnivariate} {huni' : C'.IsUnivariate}
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    {k : NodeKind ι Dom S N} (hku : C.kind u = k)
    {k' : NodeKind ι Dom S N'} (hku' : C'.kind u' = k') :
    prodCmpKind C C' hcmp huni huni' ⟨.pair u u', hval⟩ =
      prodCmpKindPair C C' hcmp huni huni' u u' hval k hku k' hku' := by
  simp only [prodCmpKind, hdisj, ↓reduceDIte]
  exact (show ∀ k₁ (hk₁ : C.kind u = k₁) k₂ (hk₂ : C'.kind u' = k₂),
    ∀ (e₁ : k₁ = k) (e₂ : k₂ = k'),
      prodCmpKindPair C C' hcmp huni huni' u u' hval k₁ hk₁ k₂ hk₂ =
      prodCmpKindPair C C' hcmp huni huni' u u' hval k (hk₁.trans e₁) k' (hk₂.trans e₂) by
    rintro _ _ _ _ rfl rfl; rfl) (C.kind u) rfl (C'.kind u') rfl hku hku'

/-- Rank function for `prodCmpCircuit C C'`. -/
def prodCmpRank (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (p : ProdCmpVNode C C') : ℕ :=
  match p.1 with
  | .left u => C.rank u
  | .right u' => C'.rank u'
  | .pair u u' => C.rank u + C'.rank u' + 1

/-- Algorithm 2 (`alg:prodcmp`, `main.tex:876-896`): product of two compatible univariate
algebraic circuits `C` and `C'` over the same semiring `S`. -/
def prodCmpCircuit (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    AlgCircuit ι Dom S (ProdCmpVNode C C') where
  kind := prodCmpKind C C' hcmp huni huni'
  rank := prodCmpRank C C'
  root := ⟨.pair C.root C'.root,
    by rw [← vars_eq],
    by rw [← vars_eq],
    by rw [← vars_eq, ← vars_eq]; ext i; simp only [Finset.mem_inter]; tauto⟩
  sum_lt p cs hne v hk hv := by
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
    · cases hku : C.kind u with
      | input _ _ _ | prod _ _ =>
        rw [prodCmpKind_left_eval hku] at hk; cases hk
      | sum cs₀ hne₀ =>
        rw [prodCmpKind_left_eval hku] at hk
        simp only [prodCmpKindLeft, NodeKind.sum.injEq] at hk
        subst hk
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        exact C.sum_lt u cs₀ hne₀ w hku hw
    · cases hku' : C'.kind u' with
      | input _ _ _ | prod _ _ =>
        rw [prodCmpKind_right_eval hku'] at hk; cases hk
      | sum cs₀' hne₀' =>
        rw [prodCmpKind_right_eval hku'] at hk
        simp only [prodCmpKindRight, NodeKind.sum.injEq] at hk
        subst hk
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨w', hw', rfl⟩ := hv
        exact C'.sum_lt u' cs₀' hne₀' w' hku' hw'
    · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
      · obtain ⟨_, _, hkp⟩ := prodCmpKind_pair_disj (hcmp := hcmp) (huni := huni)
          (huni' := huni') (hval := hval) hdisj
        rw [hkp] at hk; cases hk
      · cases hku : C.kind u <;> cases hku' : C'.kind u' <;>
          rw [prodCmpKind_pair_eval hdisj hku hku'] at hk
        · cases hk
        · simp only [prodCmpKindPair, NodeKind.sum.injEq] at hk; subst hk
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
          obtain ⟨w', hw', rfl⟩ := hv
          have := C'.sum_lt u' _ _ w' hku' hw'
          simp only [prodCmpRank]; omega
        · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl' hdr'
          have hdec' := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
            ((isCompatible_iff C C').mp hcmp)).2.2.2.1
          exact (not_input_eq_splitting_prod C C' hdec' huni hku hku'
            (splits_of_not_disjoint C' hdl' hdr') hval.2.2).elim
        · simp only [prodCmpKindPair, NodeKind.sum.injEq] at hk; subst hk
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
          obtain ⟨w, hw, rfl⟩ := hv
          have := C.sum_lt u _ _ w hku hw
          simp only [prodCmpRank]; omega
        · simp only [prodCmpKindPair, NodeKind.sum.injEq] at hk; subst hk
          simp only [List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
            Subtype.exists] at hv
          obtain ⟨w, hw, w', hw', rfl⟩ := hv
          have h1 := C.sum_lt u _ _ w hku hw
          have h2 := C'.sum_lt u' _ _ w' hku' hw'
          simp only [prodCmpRank]; omega
        · simp only [prodCmpKindPair, NodeKind.sum.injEq] at hk; subst hk
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
          obtain ⟨w, hw, rfl⟩ := hv
          have := C.sum_lt u _ _ w hku hw
          simp only [prodCmpRank]; omega
        · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl hdr
          have hdec := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
            ((isCompatible_iff C C').mp hcmp)).2.1
          exact (not_input_eq_splitting_prod C' C hdec huni' hku' hku
            (splits_of_not_disjoint C hdl hdr) hval.2.2.symm).elim
        · simp only [prodCmpKindPair, NodeKind.sum.injEq] at hk; subst hk
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
          obtain ⟨w', hw', rfl⟩ := hv
          have := C'.sum_lt u' _ _ w' hku' hw'
          simp only [prodCmpRank]; omega
        · dsimp only [prodCmpKindPair] at hk; split_ifs at hk
  prod_lt p l r hk := by
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
    · cases hku : C.kind u with
      | input _ _ _ | sum _ _ =>
        rw [prodCmpKind_left_eval hku] at hk; cases hk
      | prod l₀ r₀ =>
        rw [prodCmpKind_left_eval hku] at hk
        simp only [prodCmpKindLeft, NodeKind.prod.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact C.prod_lt u l₀ r₀ hku
    · cases hku' : C'.kind u' with
      | input _ _ _ | sum _ _ =>
        rw [prodCmpKind_right_eval hku'] at hk; cases hk
      | prod l₀' r₀' =>
        rw [prodCmpKind_right_eval hku'] at hk
        simp only [prodCmpKindRight, NodeKind.prod.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact C'.prod_lt u' l₀' r₀' hku'
    · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
      · obtain ⟨_, _, hkp⟩ := prodCmpKind_pair_disj (hcmp := hcmp) (huni := huni)
          (huni' := huni') (hval := hval) hdisj
        rw [hkp] at hk; cases hk; simp only [prodCmpRank]; omega
      · cases hku : C.kind u <;> cases hku' : C'.kind u' <;>
          rw [prodCmpKind_pair_eval hdisj hku hku'] at hk
        · cases hk
        · cases hk
        · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl' hdr'
          · cases hk; have := C'.prod_lt u' _ _ hku'; simp only [prodCmpRank]; omega
          · cases hk; have := C'.prod_lt u' _ _ hku'; simp only [prodCmpRank]; omega
          · have hdec' := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
              ((isCompatible_iff C C').mp hcmp)).2.2.2.1
            exact (not_input_eq_splitting_prod C C' hdec' huni hku hku'
              (splits_of_not_disjoint C' hdl' hdr') hval.2.2).elim
        · cases hk
        · cases hk
        · cases hk
        · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl hdr
          · cases hk; have := C.prod_lt u _ _ hku; simp only [prodCmpRank]; omega
          · cases hk; have := C.prod_lt u _ _ hku; simp only [prodCmpRank]; omega
          · have hdec := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
              ((isCompatible_iff C C').mp hcmp)).2.1
            exact (not_input_eq_splitting_prod C' C hdec huni' hku' hku
              (splits_of_not_disjoint C hdl hdr) hval.2.2.symm).elim
        · cases hk
        · dsimp only [prodCmpKindPair] at hk; split_ifs at hk <;> cases hk
          · have := C.prod_lt u _ _ hku; simp only [prodCmpRank]; omega
          · have := C.prod_lt u _ _ hku; simp only [prodCmpRank]; omega
          · have := C'.prod_lt u' _ _ hku'; simp only [prodCmpRank]; omega
          · have := C'.prod_lt u' _ _ hku'; simp only [prodCmpRank]; omega
          · have h1 := C.prod_lt u _ _ hku
            have h2 := C'.prod_lt u' _ _ hku'
            simp only [prodCmpRank]; omega

/-- Root tag of `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_root (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    ((C.prodCmpCircuit C' hcmp huni huni').root).1 = .pair C.root C'.root := by
  unfold prodCmpCircuit; rfl

/-- Node kind of `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_kind (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    (p : ProdCmpVNode C C') :
    (C.prodCmpCircuit C' hcmp huni huni').kind p = prodCmpKind C C' hcmp huni huni' p := by
  unfold prodCmpCircuit; rfl

/-! ### Public Case-Characterization Lemmas for `prodCmpCircuit.kind` -/

/-- `prodCmpCircuit.kind` on `.left u` when `C.kind u = .input`. -/
theorem prodCmpCircuit_kind_left_input (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {hval : ProdCmpValid C C' (.left u)} {s fn dep} (hku : C.kind u = .input s fn dep) :
    (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.left u, hval⟩ = .input s fn dep := by
  rw [prodCmpCircuit_kind, prodCmpKind_left_eval hku]; rfl

/-- `prodCmpCircuit.kind` on `.left u` when `C.kind u = .prod`. -/
theorem prodCmpCircuit_kind_left_prod (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u l r : N} {hval : ProdCmpValid C C' (.left u)} (hku : C.kind u = .prod l r) :
    ∃ hl hr, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.left u, hval⟩ =
      .prod ⟨.left l, hl⟩ ⟨.left r, hr⟩ :=
  ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_left_eval hku]; rfl⟩

/-- `prodCmpCircuit.kind` on `.left u` when `C.kind u = .sum`. -/
theorem prodCmpCircuit_kind_left_sum (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {cs : List N} {hne : cs ≠ []} {hval : ProdCmpValid C C' (.left u)}
    (hku : C.kind u = .sum cs hne) :
    ∃ csP hneP, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.left u, hval⟩ = .sum csP hneP ∧
      csP.map (fun q ↦ q.1) = cs.map ProdCmpNode.left := by
  refine ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_left_eval hku]; rfl, ?_⟩
  simp

/-- `prodCmpCircuit.kind` on `.right u'` when `C'.kind u' = .input`. -/
theorem prodCmpCircuit_kind_right_input (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u' : N'} {hval : ProdCmpValid C C' (.right u')} {s fn dep}
    (hku' : C'.kind u' = .input s fn dep) :
    (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.right u', hval⟩ = .input s fn dep := by
  rw [prodCmpCircuit_kind, prodCmpKind_right_eval hku']; rfl

/-- `prodCmpCircuit.kind` on `.right u'` when `C'.kind u' = .prod`. -/
theorem prodCmpCircuit_kind_right_prod (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u' l' r' : N'} {hval : ProdCmpValid C C' (.right u')} (hku' : C'.kind u' = .prod l' r') :
    ∃ hl hr, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.right u', hval⟩ =
      .prod ⟨.right l', hl⟩ ⟨.right r', hr⟩ :=
  ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_right_eval hku']; rfl⟩

/-- `prodCmpCircuit.kind` on `.right u'` when `C'.kind u' = .sum`. -/
theorem prodCmpCircuit_kind_right_sum (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u' : N'} {cs' : List N'} {hne' : cs' ≠ []} {hval : ProdCmpValid C C' (.right u')}
    (hku' : C'.kind u' = .sum cs' hne') :
    ∃ csP hneP, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.right u', hval⟩ = .sum csP hneP ∧
      csP.map (fun q ↦ q.1) = cs'.map ProdCmpNode.right := by
  refine ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_right_eval hku']; rfl, ?_⟩
  simp

/-- `prodCmpCircuit.kind` on `.pair u u'` when scopes are disjoint. -/
theorem prodCmpCircuit_kind_pair_disj (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : Disjoint (C.scope u) (C'.scope u')) :
    ∃ hl hr, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .prod ⟨.left u, hl⟩ ⟨.right u', hr⟩ := by
  rw [prodCmpCircuit_kind]; exact prodCmpKind_pair_disj hdisj

/-- `prodCmpCircuit.kind` on `.pair u u'` for sum × sum. -/
theorem prodCmpCircuit_kind_pair_sum_sum (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    {cs : List N} {hne : cs ≠ []} (hku : C.kind u = .sum cs hne)
    {cs' : List N'} {hne' : cs' ≠ []} (hku' : C'.kind u' = .sum cs' hne') :
    ∃ csP hneP, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ = .sum csP hneP ∧
      csP.map (fun q ↦ q.1) = cs.flatMap fun v ↦ cs'.map fun v' ↦ .pair v v' := by
  refine ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']; rfl, ?_⟩
  simp [List.map_flatMap]

/-- `prodCmpCircuit.kind` on `.pair u u'` for sum × non-sum. -/
theorem prodCmpCircuit_kind_pair_sum_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    {cs : List N} {hne : cs ≠ []} (hku : C.kind u = .sum cs hne)
    (hnsum' : ∀ cs' hne', C'.kind u' ≠ .sum cs' hne') :
    ∃ csP hneP, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ = .sum csP hneP ∧
      csP.map (fun q ↦ q.1) = cs.map fun v ↦ .pair v u' := by
  cases hku' : C'.kind u' with
  | sum cs' hne' => exact (hnsum' cs' hne' hku').elim
  | input _ _ _ | prod _ _ =>
    refine ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']; rfl, ?_⟩
    simp

/-- `prodCmpCircuit.kind` on `.pair u u'` for non-sum × sum. -/
theorem prodCmpCircuit_kind_pair_sum_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    (hnsum : ∀ cs hne, C.kind u ≠ .sum cs hne)
    {cs' : List N'} {hne' : cs' ≠ []} (hku' : C'.kind u' = .sum cs' hne') :
    ∃ csP hneP, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ = .sum csP hneP ∧
      csP.map (fun q ↦ q.1) = cs'.map fun v' ↦ .pair u v' := by
  cases hku : C.kind u with
  | sum cs hne => exact (hnsum cs hne hku).elim
  | input _ _ _ | prod _ _ =>
    refine ⟨_, _, by rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']; rfl, ?_⟩
    simp

/-- `prodCmpCircuit.kind` on `.pair u u'` for input × input. -/
theorem prodCmpCircuit_kind_pair_input_input (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    {s fn dep} (hku : C.kind u = .input s fn dep)
    {s' fn' dep'} (hku' : C'.kind u' = .input s' fn' dep') :
    ∃ d, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .input (s ∪ s') (prodFn fn fn') d :=
  ⟨_, by rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']; rfl⟩

/-- `prodCmpCircuit.kind` on `.pair u u'` peeling left child of `C`. -/
theorem prodCmpCircuit_kind_pair_peel_l (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u l r : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    (hku : C.kind u = .prod l r) (hnsum' : ∀ cs' hne', C'.kind u' ≠ .sum cs' hne')
    (hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .prod ⟨.left l, h1⟩ ⟨.pair r u', h2⟩ := by
  cases hku' : C'.kind u' with
  | sum cs' hne' => exact (hnsum' cs' hne' hku').elim
  | input _ _ _ | prod _ _ =>
    rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
    simp only [prodCmpKindPair, hdl, ↓reduceDIte]
    exact ⟨⟨(C.scope_left_subset_prod hku).trans hval.1, hdl⟩,
      ⟨(C.scope_right_subset_prod hku).trans hval.1, hval.2.1,
        (C.inter_eq_of_prod_disjoint_left hku hdl).trans hval.2.2⟩, trivial⟩

/-- `prodCmpCircuit.kind` on `.pair u u'` peeling right child of `C`. -/
theorem prodCmpCircuit_kind_pair_peel_r (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u l r : N} {u' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    (hku : C.kind u = .prod l r) (hnsum' : ∀ cs' hne', C'.kind u' ≠ .sum cs' hne')
    (hdl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars))
    (hdr : Disjoint (C.scope r) (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .prod ⟨.pair l u', h1⟩ ⟨.left r, h2⟩ := by
  cases hku' : C'.kind u' with
  | sum cs' hne' => exact (hnsum' cs' hne' hku').elim
  | input _ _ _ | prod _ _ =>
    rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
    simp only [prodCmpKindPair, hdl, hdr, ↓reduceDIte]
    exact ⟨⟨(C.scope_left_subset_prod hku).trans hval.1, hval.2.1,
        (C.inter_eq_of_prod_disjoint_right hku hdr).trans hval.2.2⟩,
      ⟨(C.scope_right_subset_prod hku).trans hval.1, hdr⟩, trivial⟩

/-- `prodCmpCircuit.kind` on `.pair u u'` peeling left child of `C'`. -/
theorem prodCmpCircuit_kind_pair_peel_l' (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' l' r' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    (hnsum : ∀ cs hne, C.kind u ≠ .sum cs hne)
    (hnpeel : ∀ l r, C.kind u = .prod l r →
      ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ ¬Disjoint (C.scope r) (C.vars ∩ C'.vars))
    (hku' : C'.kind u' = .prod l' r')
    (hdl' : Disjoint (C'.scope l') (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .prod ⟨.right l', h1⟩ ⟨.pair u r', h2⟩ := by
  have hw1 : ProdCmpValid C C' (.right l') :=
    ⟨(C'.scope_left_subset_prod hku').trans hval.2.1, hdl'⟩
  have hw2 : ProdCmpValid C C' (.pair u r') :=
    ⟨hval.1, (C'.scope_right_subset_prod hku').trans hval.2.1,
      hval.2.2.trans (C'.inter_eq_of_prod_disjoint_left hku' hdl').symm⟩
  cases hku : C.kind u with
  | sum cs hne => exact (hnsum cs hne hku).elim
  | input _ _ _ =>
    rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
    simp only [prodCmpKindPair, hdl', ↓reduceDIte]; exact ⟨hw1, hw2, trivial⟩
  | prod l r =>
    obtain ⟨hdl, hdr⟩ := hnpeel l r hku
    rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
    simp only [prodCmpKindPair, hdl, hdr, hdl', ↓reduceDIte]; exact ⟨hw1, hw2, trivial⟩

/-- `prodCmpCircuit.kind` on `.pair u u'` peeling right child of `C'`. -/
theorem prodCmpCircuit_kind_pair_peel_r' (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u : N} {u' l' r' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    (hnsum : ∀ cs hne, C.kind u ≠ .sum cs hne)
    (hnpeel : ∀ l r, C.kind u = .prod l r →
      ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ ¬Disjoint (C.scope r) (C.vars ∩ C'.vars))
    (hku' : C'.kind u' = .prod l' r')
    (hdl' : ¬Disjoint (C'.scope l') (C.vars ∩ C'.vars))
    (hdr' : Disjoint (C'.scope r') (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .prod ⟨.pair u l', h1⟩ ⟨.right r', h2⟩ := by
  have hw1 : ProdCmpValid C C' (.pair u l') :=
    ⟨hval.1, (C'.scope_left_subset_prod hku').trans hval.2.1,
      hval.2.2.trans (C'.inter_eq_of_prod_disjoint_right hku' hdr').symm⟩
  have hw2 : ProdCmpValid C C' (.right r') :=
    ⟨(C'.scope_right_subset_prod hku').trans hval.2.1, hdr'⟩
  cases hku : C.kind u with
  | sum cs hne => exact (hnsum cs hne hku).elim
  | input _ _ _ =>
    rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
    simp only [prodCmpKindPair, hdl', hdr', ↓reduceDIte]; exact ⟨hw1, hw2, trivial⟩
  | prod l r =>
    obtain ⟨hdl, hdr⟩ := hnpeel l r hku
    rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
    simp only [prodCmpKindPair, hdl, hdr, hdl', hdr', ↓reduceDIte]; exact ⟨hw1, hw2, trivial⟩

/-- `prodCmpCircuit.kind` on `.pair u u'` pairing splitting products `(l, l') × (r, r')`. -/
theorem prodCmpCircuit_kind_pair_prod_prod (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {u l r : N} {u' l' r' : N'} {hval : ProdCmpValid C C' (.pair u u')}
    (hdisj : ¬Disjoint (C.scope u) (C'.scope u'))
    (hku : C.kind u = .prod l r) (hku' : C'.kind u' = .prod l' r')
    (hdl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars))
    (hdr : ¬Disjoint (C.scope r) (C.vars ∩ C'.vars))
    (hdl' : ¬Disjoint (C'.scope l') (C.vars ∩ C'.vars))
    (hdr' : ¬Disjoint (C'.scope r') (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodCmpCircuit C' hcmp huni huni').kind ⟨.pair u u', hval⟩ =
      .prod ⟨.pair l l', h1⟩ ⟨.pair r r', h2⟩ := by
  have hsplit := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
    ((isCompatible_iff C C').mp hcmp)).2.2.2.2.2 u l r hku (splits_of_not_disjoint C hdl hdr)
    u' l' r' hku' (splits_of_not_disjoint C' hdl' hdr') hval.2.2
  rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku']
  simp only [prodCmpKindPair, hdl, hdr, hdl', hdr', ↓reduceDIte]
  exact ⟨⟨(C.scope_left_subset_prod hku).trans hval.1,
      (C'.scope_left_subset_prod hku').trans hval.2.1, hsplit.1⟩,
    ⟨(C.scope_right_subset_prod hku).trans hval.1,
      (C'.scope_right_subset_prod hku').trans hval.2.1, hsplit.2⟩, trivial⟩

/-! ### Equation and Case-Classification Lemmas for Downstream Modules -/

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodCmpNodeEquiv` on `Sum.inl`. -/
theorem prodCmpNodeEquiv_symm_inl (u : N) :
    (prodCmpNodeEquiv N N').symm (Sum.inl u) = .left u := by unfold prodCmpNodeEquiv; rfl

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodCmpNodeEquiv` on `Sum.inr (Sum.inl u')`. -/
theorem prodCmpNodeEquiv_symm_inr_inl (u' : N') :
    (prodCmpNodeEquiv N N').symm (Sum.inr (Sum.inl u')) = .right u' := by
  unfold prodCmpNodeEquiv; rfl

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodCmpNodeEquiv` on `Sum.inr (Sum.inr (u, u'))`. -/
theorem prodCmpNodeEquiv_symm_inr_inr (u : N) (u' : N') :
    (prodCmpNodeEquiv N N').symm (Sum.inr (Sum.inr (u, u'))) = .pair u u' := by
  unfold prodCmpNodeEquiv; rfl

/-- Characterization of `ProdCmpValid` on `.left u`. -/
theorem prodCmpValid_left_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') (u : N) :
    ProdCmpValid C C' (.left u) ↔
      C.scope u ⊆ C.vars ∧ Disjoint (C.scope u) (C.vars ∩ C'.vars) := by
  unfold ProdCmpValid; rfl

/-- Characterization of `ProdCmpValid` on `.right u'`. -/
theorem prodCmpValid_right_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') (u' : N') :
    ProdCmpValid C C' (.right u') ↔
      C'.scope u' ⊆ C'.vars ∧ Disjoint (C'.scope u') (C.vars ∩ C'.vars) := by
  unfold ProdCmpValid; rfl

/-- Characterization of `ProdCmpValid` on `.pair u u'`. -/
theorem prodCmpValid_pair_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u : N) (u' : N') :
    ProdCmpValid C C' (.pair u u') ↔
      C.scope u ⊆ C.vars ∧ C'.scope u' ⊆ C'.vars ∧
      C.scope u ∩ (C.vars ∩ C'.vars) = C'.scope u' ∩ (C.vars ∩ C'.vars) := by
  unfold ProdCmpValid; rfl

/-- Exhaustive case classification of sum nodes in `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_kind_sum_cases (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {p : ProdCmpVNode C C'} {csP : List (ProdCmpVNode C C')} {hneP : csP ≠ []}
    (hk : (C.prodCmpCircuit C' hcmp huni huni').kind p = .sum csP hneP) :
    (∃ u cs hne, p.1 = .left u ∧ C.kind u = .sum cs hne ∧
        csP.map Subtype.val = cs.map ProdCmpNode.left) ∨
    (∃ u' cs' hne', p.1 = .right u' ∧ C'.kind u' = .sum cs' hne' ∧
        csP.map Subtype.val = cs'.map ProdCmpNode.right) ∨
    (∃ u u' cs hne cs' hne', p.1 = .pair u u' ∧ ¬Disjoint (C.scope u) (C'.scope u') ∧
        C.kind u = .sum cs hne ∧ C'.kind u' = .sum cs' hne' ∧
        csP.map Subtype.val = cs.flatMap fun v ↦ cs'.map fun v' ↦ .pair v v') ∨
    (∃ u u' cs hne, p.1 = .pair u u' ∧ ¬Disjoint (C.scope u) (C'.scope u') ∧
        C.kind u = .sum cs hne ∧ (∀ cs' hne', C'.kind u' ≠ .sum cs' hne') ∧
        csP.map Subtype.val = cs.map fun v ↦ .pair v u') ∨
    (∃ u u' cs' hne', p.1 = .pair u u' ∧ ¬Disjoint (C.scope u) (C'.scope u') ∧
        (∀ cs hne, C.kind u ≠ .sum cs hne) ∧ C'.kind u' = .sum cs' hne' ∧
        csP.map Subtype.val = cs'.map fun v' ↦ .pair u v') := by
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
  · cases hku : C.kind u with
    | input _ _ _ => rw [C.prodCmpCircuit_kind_left_input C' hcmp huni huni' hku] at hk; cases hk
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_left_prod C' hcmp huni huni' (hval := hval) hku
      rw [hkp] at hk; cases hk
    | sum cs hne =>
      obtain ⟨csQ, hneQ, hkp, hmap⟩ :=
        C.prodCmpCircuit_kind_left_sum C' hcmp huni huni' (hval := hval) hku
      rw [hkp] at hk; cases hk
      exact Or.inl ⟨u, cs, hne, rfl, hku, hmap⟩
  · cases hku' : C'.kind u' with
    | input _ _ _ => rw [C.prodCmpCircuit_kind_right_input C' hcmp huni huni' hku'] at hk; cases hk
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_right_prod C' hcmp huni huni' (hval := hval) hku'
      rw [hkp] at hk; cases hk
    | sum cs' hne' =>
      obtain ⟨csQ, hneQ, hkp, hmap⟩ :=
        C.prodCmpCircuit_kind_right_sum C' hcmp huni huni' (hval := hval) hku'
      rw [hkp] at hk; cases hk
      exact Or.inr (Or.inl ⟨u', cs', hne', rfl, hku', hmap⟩)
  · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
    · obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_pair_disj C' hcmp huni huni' (hval := hval) hdisj
      rw [hkp] at hk; cases hk
    · by_cases hsum : ∃ cs hne, C.kind u = .sum cs hne
      · obtain ⟨cs, hne, hku⟩ := hsum
        by_cases hsum' : ∃ cs' hne', C'.kind u' = .sum cs' hne'
        · obtain ⟨cs', hne', hku'⟩ := hsum'
          obtain ⟨_, _, hkp, hmap⟩ :=
            C.prodCmpCircuit_kind_pair_sum_sum C' hcmp huni huni' (hval := hval) hdisj hku hku'
          rw [hkp] at hk; cases hk
          exact Or.inr (Or.inr (Or.inl ⟨u, u', cs, hne, cs', hne', rfl, hdisj, hku, hku', hmap⟩))
        · push Not at hsum'
          obtain ⟨_, _, hkp, hmap⟩ :=
            C.prodCmpCircuit_kind_pair_sum_left C' hcmp huni huni' (hval := hval) hdisj hku hsum'
          rw [hkp] at hk; cases hk
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, u', cs, hne, rfl, hdisj, hku, hsum', hmap⟩)))
      · push Not at hsum
        by_cases hsum' : ∃ cs' hne', C'.kind u' = .sum cs' hne'
        · obtain ⟨cs', hne', hku'⟩ := hsum'
          obtain ⟨_, _, hkp, hmap⟩ :=
            C.prodCmpCircuit_kind_pair_sum_right C' hcmp huni huni' (hval := hval) hdisj hsum hku'
          rw [hkp] at hk; cases hk
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, u', cs', hne', rfl, hdisj, hsum, hku', hmap⟩)))
        · push Not at hsum'
          exfalso
          cases hku : C.kind u with
          | sum cs hne => exact hsum cs hne hku
          | input _ _ _ =>
            cases hku' : C'.kind u' with
            | sum cs' hne' => exact hsum' cs' hne' hku'
            | input _ _ _ =>
              obtain ⟨_, hkp⟩ := C.prodCmpCircuit_kind_pair_input_input C' hcmp huni huni'
                (hval := hval) hdisj hku hku'
              rw [hkp] at hk; cases hk
            | prod l' r' =>
              rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku'] at hk
              dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl' hdr'
              have hdec' := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
                ((isCompatible_iff C C').mp hcmp)).2.2.2.1
              exact not_input_eq_splitting_prod C C' hdec' huni hku hku'
                (splits_of_not_disjoint C' hdl' hdr') hval.2.2
          | prod l r =>
            cases hku' : C'.kind u' with
            | sum cs' hne' => exact hsum' cs' hne' hku'
            | input _ _ _ =>
              rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku'] at hk
              dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl hdr
              have hdec := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
                ((isCompatible_iff C C').mp hcmp)).2.1
              exact not_input_eq_splitting_prod C' C hdec huni' hku' hku
                (splits_of_not_disjoint C hdl hdr) hval.2.2.symm
            | prod _ _ =>
              rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku'] at hk
              dsimp only [prodCmpKindPair] at hk; split_ifs at hk

/-- Exhaustive case classification of product nodes in `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_kind_prod_cases (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {p pl pr : ProdCmpVNode C C'}
    (hk : (C.prodCmpCircuit C' hcmp huni huni').kind p = .prod pl pr) :
    (∃ u l r, p.1 = .left u ∧ C.kind u = .prod l r ∧ pl.1 = .left l ∧ pr.1 = .left r) ∨
    (∃ u' l' r', p.1 = .right u' ∧ C'.kind u' = .prod l' r' ∧
        pl.1 = .right l' ∧ pr.1 = .right r') ∨
    (∃ u u', p.1 = .pair u u' ∧ Disjoint (C.scope u) (C'.scope u') ∧
        pl.1 = .left u ∧ pr.1 = .right u') ∨
    (∃ u l r u', p.1 = .pair u u' ∧ C.kind u = .prod l r ∧
        Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ pl.1 = .left l ∧ pr.1 = .pair r u') ∨
    (∃ u l r u', p.1 = .pair u u' ∧ C.kind u = .prod l r ∧
        Disjoint (C.scope r) (C.vars ∩ C'.vars) ∧ pl.1 = .pair l u' ∧ pr.1 = .left r) ∨
    (∃ u u' l' r', p.1 = .pair u u' ∧ C'.kind u' = .prod l' r' ∧
        Disjoint (C'.scope l') (C.vars ∩ C'.vars) ∧ pl.1 = .right l' ∧ pr.1 = .pair u r') ∨
    (∃ u u' l' r', p.1 = .pair u u' ∧ C'.kind u' = .prod l' r' ∧
        Disjoint (C'.scope r') (C.vars ∩ C'.vars) ∧ pl.1 = .pair u l' ∧ pr.1 = .right r') ∨
    (∃ u l r u' l' r', p.1 = .pair u u' ∧ C.kind u = .prod l r ∧ C'.kind u' = .prod l' r' ∧
        C.Splits (C.vars ∩ C'.vars) l r ∧ C'.Splits (C.vars ∩ C'.vars) l' r' ∧
        pl.1 = .pair l l' ∧ pr.1 = .pair r r') := by
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
  · cases hku : C.kind u with
    | input _ _ _ => rw [C.prodCmpCircuit_kind_left_input C' hcmp huni huni' hku] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ := C.prodCmpCircuit_kind_left_sum C' hcmp huni huni' (hval := hval) hku
      rw [hkp] at hk; cases hk
    | prod l r =>
      obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_left_prod C' hcmp huni huni' (hval := hval) hku
      rw [hkp] at hk; cases hk
      exact Or.inl ⟨u, l, r, rfl, hku, rfl, rfl⟩
  · cases hku' : C'.kind u' with
    | input _ _ _ => rw [C.prodCmpCircuit_kind_right_input C' hcmp huni huni' hku'] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ :=
        C.prodCmpCircuit_kind_right_sum C' hcmp huni huni' (hval := hval) hku'
      rw [hkp] at hk; cases hk
    | prod l' r' =>
      obtain ⟨_, _, hkp⟩ :=
        C.prodCmpCircuit_kind_right_prod C' hcmp huni huni' (hval := hval) hku'
      rw [hkp] at hk; cases hk
      exact Or.inr (Or.inl ⟨u', l', r', rfl, hku', rfl, rfl⟩)
  · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
    · obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_pair_disj C' hcmp huni huni' (hval := hval) hdisj
      rw [hkp] at hk; cases hk
      exact Or.inr (Or.inr (Or.inl ⟨u, u', rfl, hdisj, rfl, rfl⟩))
    · cases hku : C.kind u <;> cases hku' : C'.kind u' <;>
        rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku'] at hk
      · cases hk
      · cases hk
      · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl' hdr'
        · cases hk
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨u, u', _, _, rfl, hku', hdl', rfl, rfl⟩)))))
        · cases hk
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨u, u', _, _, rfl, hku', hdr', rfl, rfl⟩))))))
        · have hdec' := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
            ((isCompatible_iff C C').mp hcmp)).2.2.2.1
          exact (not_input_eq_splitting_prod C C' hdec' huni hku hku'
            (splits_of_not_disjoint C' hdl' hdr') hval.2.2).elim
      · cases hk
      · cases hk
      · cases hk
      · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl hdr
        · cases hk
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, _, _, u', rfl, hku, hdl, rfl, rfl⟩)))
        · cases hk
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, _, _, u', rfl, hku, hdr, rfl, rfl⟩))))
        · have hdec := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
            ((isCompatible_iff C C').mp hcmp)).2.1
          exact (not_input_eq_splitting_prod C' C hdec huni' hku' hku
            (splits_of_not_disjoint C hdl hdr) hval.2.2.symm).elim
      · cases hk
      · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl hdr hdl' hdr' <;> cases hk
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, _, _, u', rfl, hku, hdl, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, _, _, u', rfl, hku, hdr, rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨u, u', _, _, rfl, hku', hdl', rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨u, u', _, _, rfl, hku', hdr', rfl, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, _, _, u', _, _, rfl,
            hku, hku', splits_of_not_disjoint C hdl hdr, splits_of_not_disjoint C' hdl' hdr',
            rfl, rfl⟩))))))

/-- Exhaustive case classification of input nodes in `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_kind_input_cases (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {p : ProdCmpVNode C C'} {s : Finset ι} {fn dep}
    (hk : (C.prodCmpCircuit C' hcmp huni huni').kind p = .input s fn dep) :
    (∃ u, p.1 = .left u ∧ C.kind u = .input s fn dep) ∨
    (∃ u', p.1 = .right u' ∧ C'.kind u' = .input s fn dep) ∨
    (∃ u u' s₁ fn₁ dep₁ s₂ fn₂ dep₂, p.1 = .pair u u' ∧ ¬Disjoint (C.scope u) (C'.scope u') ∧
        C.kind u = .input s₁ fn₁ dep₁ ∧ C'.kind u' = .input s₂ fn₂ dep₂ ∧ s = s₁ ∪ s₂) := by
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
  · cases hku : C.kind u with
    | input s₀ fn₀ dep₀ =>
      rw [C.prodCmpCircuit_kind_left_input C' hcmp huni huni' hku] at hk; cases hk
      exact Or.inl ⟨u, rfl, hku⟩
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_left_prod C' hcmp huni huni' (hval := hval) hku
      rw [hkp] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ := C.prodCmpCircuit_kind_left_sum C' hcmp huni huni' (hval := hval) hku
      rw [hkp] at hk; cases hk
  · cases hku' : C'.kind u' with
    | input s₀ fn₀ dep₀ =>
      rw [C.prodCmpCircuit_kind_right_input C' hcmp huni huni' hku'] at hk; cases hk
      exact Or.inr (Or.inl ⟨u', rfl, hku'⟩)
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ :=
        C.prodCmpCircuit_kind_right_prod C' hcmp huni huni' (hval := hval) hku'
      rw [hkp] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ :=
        C.prodCmpCircuit_kind_right_sum C' hcmp huni huni' (hval := hval) hku'
      rw [hkp] at hk; cases hk
  · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
    · obtain ⟨_, _, hkp⟩ := C.prodCmpCircuit_kind_pair_disj C' hcmp huni huni' (hval := hval) hdisj
      rw [hkp] at hk; cases hk
    · cases hku : C.kind u <;> cases hku' : C'.kind u' <;>
        rw [prodCmpCircuit_kind, prodCmpKind_pair_eval hdisj hku hku'] at hk
      · cases hk
        exact Or.inr (Or.inr ⟨u, u', _, _, _, _, _, _, rfl, hdisj, hku, hku', rfl⟩)
      · cases hk
      · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl' hdr'
        have hdec' := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
          ((isCompatible_iff C C').mp hcmp)).2.2.2.1
        exact (not_input_eq_splitting_prod C C' hdec' huni hku hku'
          (splits_of_not_disjoint C' hdl' hdr') hval.2.2).elim
      · cases hk
      · cases hk
      · cases hk
      · dsimp only [prodCmpKindPair] at hk; split_ifs at hk with hdl hdr
        have hdec := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
          ((isCompatible_iff C C').mp hcmp)).2.1
        exact (not_input_eq_splitting_prod C' C hdec huni' hku' hku
          (splits_of_not_disjoint C hdl hdr) hval.2.2.symm).elim
      · cases hk
      · dsimp only [prodCmpKindPair] at hk; split_ifs at hk

end AlgCircuit

end Papers.arxiv_2412_05481
