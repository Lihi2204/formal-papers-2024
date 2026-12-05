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

public import Papers.arxiv_2412_05481.ProdCmp

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Construction of Linear-Time Support-Compatible Product (`PROD-SCMP`)

This module defines the `HasBoundedScopes` invariant, the node space and transition function for
Algorithm 3 (`alg:prodscmp`, `prodScmpCircuit`), the Finset disjointness helpers
`disjoint_of_not_nonempty_inter` and `not_nonempty_inter_of_disjoint`, and public
case-classification lemmas for `prodScmpCircuit.kind`. Scope/evaluation semantics, structural
properties, size bounds, support-compatibility preservation, and Theorem 3 live in `ProdScmp.lean`.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N N' : Type*} [Fintype N] [Fintype N']

/-! ## Bounded-Scope Invariant -/

/-- Every node of `C` has scope contained in `C.vars`. Implied by `C.IsReachable` and preserved by
all circuit operations (`aggCircuit`, `mapCircuit`, `factorizedMul`, `prodCmpCircuit`,
`prodScmpCircuit`). -/
def HasBoundedScopes (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u : N, C.scope u ⊆ C.vars

/-- Unfolding characterization of `HasBoundedScopes`. -/
theorem hasBoundedScopes_iff (C : AlgCircuit ι Dom S N) :
    C.HasBoundedScopes ↔ ∀ u : N, C.scope u ⊆ C.vars := by unfold HasBoundedScopes; rfl

/-- Every reachable circuit has bounded scopes. -/
theorem IsReachable.hasBoundedScopes {C : AlgCircuit ι Dom S N} (h : C.IsReachable) :
    C.HasBoundedScopes :=
  (hasBoundedScopes_iff C).mpr fun u ↦ C.scope_subset_vars_of_reachable ((isReachable_iff C).mp h u)

/-- `aggCircuit` preserves `HasBoundedScopes`. -/
theorem aggCircuit_hasBoundedScopes [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (hb : C.HasBoundedScopes) (W : Finset ι) :
    (C.aggCircuit W).HasBoundedScopes := by
  rw [hasBoundedScopes_iff]
  intro u
  rw [C.aggCircuit_scope W u, C.aggCircuit_vars W]
  exact Finset.sdiff_subset_sdiff ((hasBoundedScopes_iff C).mp hb u) Finset.Subset.rfl

/-- `mapCircuit` preserves `HasBoundedScopes`. -/
theorem mapCircuit_hasBoundedScopes {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (hb : C.HasBoundedScopes) (τ : S → S') :
    (C.mapCircuit τ).HasBoundedScopes := by
  rw [hasBoundedScopes_iff]
  intro u
  rw [C.mapCircuit_scope τ u, C.mapCircuit_vars τ]
  exact (hasBoundedScopes_iff C).mp hb u

/-- `factorizedMul` preserves `HasBoundedScopes`. -/
theorem factorizedMul_hasBoundedScopes (C : AlgCircuit ι Dom S N) (hb : C.HasBoundedScopes)
    (W : Finset ι) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).HasBoundedScopes := by
  rw [hasBoundedScopes_iff]
  intro u
  rw [C.factorizedMul_scope W ω u, C.factorizedMul_vars W ω]
  exact (hasBoundedScopes_iff C).mp hb u

/-- `prodCmpCircuit` always satisfies `HasBoundedScopes`. -/
theorem prodCmpCircuit_hasBoundedScopes (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').HasBoundedScopes := by
  rw [hasBoundedScopes_iff]
  intro p
  rw [C.prodCmpCircuit_scope C' hcmp huni huni' p, C.prodCmpCircuit_vars C' hcmp huni huni']
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
  · rw [prodCmpExpectedScope_left]
    exact ((prodCmpValid_left_iff C C' u).mp hval).1.trans Finset.subset_union_left
  · rw [prodCmpExpectedScope_right]
    exact ((prodCmpValid_right_iff C C' u').mp hval).1.trans Finset.subset_union_right
  · rw [prodCmpExpectedScope_pair]
    have hv := (prodCmpValid_pair_iff C C' u u').mp hval
    exact Finset.union_subset_union hv.1 hv.2.1

/-! ## Algorithm 3 (`PROD-SCMP`) Node Space and Construction -/

/-- Underlying node tags for `PROD-SCMP(C, C')`. -/
inductive ProdScmpNode (N N' : Type*) where
  /-- Copied node from `C` whose scope is disjoint from `C.vars ∩ C'.vars`. -/
  | left (u : N)
  /-- Copied node from `C'` whose scope is disjoint from `C.vars ∩ C'.vars`. -/
  | right (u' : N')
  /-- Paired node representing `PROD-SCMP(u, ι'(u))` for `u ∈ C[C.vars ∩ C'.vars]`. -/
  | paired (u : N)
  /-- Disjoint-child bridge product for a product node `u ∈ C[C.vars ∩ C'.vars]` having one child
  outside `C.vars ∩ C'.vars`. -/
  | bridge (u : N)
  /-- Root product node when `C.vars` and `C'.vars` are disjoint. -/
  | rootDisj
  deriving DecidableEq

/-- Equivalence between `ProdScmpNode N N'` and `N ⊕ N' ⊕ N ⊕ N ⊕ Unit`. -/
def prodScmpNodeEquiv (N N' : Type*) : ProdScmpNode N N' ≃ N ⊕ N' ⊕ N ⊕ N ⊕ Unit where
  toFun
    | .left u => Sum.inl u
    | .right u' => Sum.inr (Sum.inl u')
    | .paired u => Sum.inr (Sum.inr (Sum.inl u))
    | .bridge u => Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))
    | .rootDisj => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl u => .left u
    | Sum.inr (Sum.inl u') => .right u'
    | Sum.inr (Sum.inr (Sum.inl u)) => .paired u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl u))) => .bridge u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .rootDisj
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with u | u' | u | u | ⟨⟩ <;> rfl

instance (M M' : Type*) [Fintype M] [Fintype M'] : Fintype (ProdScmpNode M M') :=
  Fintype.ofEquiv (M ⊕ M' ⊕ M ⊕ M ⊕ Unit) (prodScmpNodeEquiv M M').symm

/-- Validity predicate for nodes in `prodScmpCircuit`. -/
def ProdScmpValid (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) : ProdScmpNode N N' → Prop
  | .left u => C.scope u ⊆ C.vars ∧ Disjoint (C.scope u) (C.vars ∩ C'.vars)
  | .right u' => C'.scope u' ⊆ C'.vars ∧ Disjoint (C'.scope u') (C.vars ∩ C'.vars)
  | .paired u =>
      C.scope u ⊆ C.vars ∧
      (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty ∧
      ∀ hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty,
        C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars
  | .bridge u =>
      C.scope u ⊆ C.vars ∧
      ((C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty ∧
       ∀ hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty,
         C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars) ∧
      match C.kind u with
      | .prod l r =>
          Disjoint (C.scope l) (C.vars ∩ C'.vars) ∨ Disjoint (C.scope r) (C.vars ∩ C'.vars)
      | _ => False
  | .rootDisj => Disjoint C.vars C'.vars

instance instDecidableProdScmpValid (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    DecidablePred (ProdScmpValid C C' ι')
  | .left u => decidable_of_iff (C.scope u ⊆ C.vars ∧ Disjoint (C.scope u) (C.vars ∩ C'.vars))
      (by unfold ProdScmpValid; rfl)
  | .right u' =>
      decidable_of_iff (C'.scope u' ⊆ C'.vars ∧ Disjoint (C'.scope u') (C.vars ∩ C'.vars))
        (by unfold ProdScmpValid; rfl)
  | .paired u =>
      if hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty then
        decidable_of_iff (C.scope u ⊆ C.vars ∧ C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars)
          (by unfold ProdScmpValid
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hu, fun _ ↦ h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2 hu⟩⟩)
      else
        isFalse (by unfold ProdScmpValid; rintro ⟨_, hu', _⟩; exact hu hu')
  | .bridge u =>
      if hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty then
        match hk : C.kind u with
        | .prod l r =>
          decidable_of_iff
            (C.scope u ⊆ C.vars ∧ C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars ∧
              (Disjoint (C.scope l) (C.vars ∩ C'.vars) ∨ Disjoint (C.scope r) (C.vars ∩ C'.vars)))
            (by
              unfold ProdScmpValid; dsimp only; rw [hk]
              exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ⟨hu, fun _ ↦ h2⟩, h3⟩,
                fun ⟨h1, ⟨_, h2⟩, h3⟩ ↦ ⟨h1, h2 hu, h3⟩⟩)
        | .input _ _ _ =>
          isFalse (by unfold ProdScmpValid; dsimp only; rw [hk]; rintro ⟨_, _, h⟩; exact h)
        | .sum _ _ =>
          isFalse (by unfold ProdScmpValid; dsimp only; rw [hk]; rintro ⟨_, _, h⟩; exact h)
      else
        isFalse (by unfold ProdScmpValid; rintro ⟨_, ⟨hu', _⟩, _⟩; exact hu hu')
  | .rootDisj => decidable_of_iff (Disjoint C.vars C'.vars) (by unfold ProdScmpValid; rfl)

/-- Finite subtype of valid nodes in `prodScmpCircuit`. -/
abbrev ProdScmpVNode (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) : Type _ :=
  { p : ProdScmpNode N N' // ProdScmpValid C C' ι' p }

/-- Disjointness from empty intersection. -/
theorem disjoint_of_not_nonempty_inter {A X : Finset ι}
    (h : ¬(A ∩ X).Nonempty) : Disjoint A X :=
  Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)

/-- Empty intersection from disjointness. -/
theorem not_nonempty_inter_of_disjoint {A X : Finset ι}
    (h : Disjoint A X) : ¬(A ∩ X).Nonempty :=
  Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp h)

/-- If a product node overlaps `X`, at least one child overlaps `X`. -/
theorem nonempty_inter_left_or_right {C : AlgCircuit ι Dom S N} {u l r : N}
    (hku : C.kind u = .prod l r) {X : Finset ι} (hu : (C.scope u ∩ X).Nonempty) :
    (C.scope l ∩ X).Nonempty ∨ (C.scope r ∩ X).Nonempty := by
  rw [C.scope_prod hku, Finset.union_inter_distrib_right, Finset.union_nonempty] at hu
  exact hu

private def prodScmpKindLeft (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (u : N) (hval : ProdScmpValid C C' ι' (.left u)) :
    (k : NodeKind ι Dom S N) → C.kind u = k → NodeKind ι Dom S (ProdScmpVNode C C' ι')
  | .input s fn dep, _ => .input s fn dep
  | .prod l r, hk =>
    .prod
      ⟨.left l, (C.scope_left_subset_prod hk).trans hval.1,
        hval.2.mono_left (C.scope_left_subset_prod hk)⟩
      ⟨.left r, (C.scope_right_subset_prod hk).trans hval.1,
        hval.2.mono_left (C.scope_right_subset_prod hk)⟩
  | .sum cs hne, hk =>
    let cs' : List (ProdScmpVNode C C' ι') := cs.attach.map fun ⟨v, hv⟩ ↦
      ⟨.left v, (C.scope_child_subset_sum hk hv).trans hval.1,
        hval.2.mono_left (C.scope_child_subset_sum hk hv)⟩
    .sum cs' (by simp [cs', hne])

private def prodScmpKindRight (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (u' : N') (hval : ProdScmpValid C C' ι' (.right u')) :
    (k' : NodeKind ι Dom S N') → C'.kind u' = k' → NodeKind ι Dom S (ProdScmpVNode C C' ι')
  | .input s fn dep, _ => .input s fn dep
  | .prod l' r', hk' =>
    .prod
      ⟨.right l', (C'.scope_left_subset_prod hk').trans hval.1,
        hval.2.mono_left (C'.scope_left_subset_prod hk')⟩
      ⟨.right r', (C'.scope_right_subset_prod hk').trans hval.1,
        hval.2.mono_left (C'.scope_right_subset_prod hk')⟩
  | .sum cs' hne', hk' =>
    let cs'' : List (ProdScmpVNode C C' ι') := cs'.attach.map fun ⟨v', hv'⟩ ↦
      ⟨.right v', (C'.scope_child_subset_sum hk' hv').trans hval.1,
        hval.2.mono_left (C'.scope_child_subset_sum hk' hv')⟩
    .sum cs'' (by simp [cs'', hne'])

private def prodScmpKindPaired (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (u : N) (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty)
    (hb : C.scope u ⊆ C.vars) (hb' : C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars) :
    (k : NodeKind ι Dom S N) → C.kind u = k →
    (k' : NodeKind ι Dom S N') → C'.kind (ι'.equiv ⟨u, hu⟩).1 = k' →
    NodeKind ι Dom S (ProdScmpVNode C C' ι')
  | .input s fn dep, _, .input s' fn' dep', _ =>
    .input (s ∪ s') (prodFn fn fn') fun x y hxy ↦ by
      rw [prodFn_eq, prodFn_eq,
          dep x y (fun i hi ↦ hxy i (Finset.mem_union_left _ hi)),
          dep' x y (fun i hi ↦ hxy i (Finset.mem_union_right _ hi))]
  | .prod l r, hku, .prod l' r', hku' =>
    let X := C.vars ∩ C'.vars
    have hmp := ι'.map_prod ⟨u, hu⟩ l r hku
    if hl : (C.scope l ∩ X).Nonempty then
      have hl' : C'.scope (ι'.equiv ⟨l, hl⟩).1 ⊆ C'.vars := by
        obtain ⟨l₁, r₁, hk1, hl1, _, _, _⟩ := hmp
        rw [hku'] at hk1; cases hk1
        obtain ⟨_, heq⟩ := hl1 hl; rw [heq]
        exact (C'.scope_left_subset_prod hku').trans hb'
      if hr : (C.scope r ∩ X).Nonempty then
        have hr' : C'.scope (ι'.equiv ⟨r, hr⟩).1 ⊆ C'.vars := by
          obtain ⟨l₁, r₁, hk1, _, _, hr1, _⟩ := hmp
          rw [hku'] at hk1; cases hk1
          obtain ⟨_, heq⟩ := hr1 hr; rw [heq]
          exact (C'.scope_right_subset_prod hku').trans hb'
        .prod
          ⟨.paired l, (C.scope_left_subset_prod hku).trans hb, hl, fun _ ↦ hl'⟩
          ⟨.paired r, (C.scope_right_subset_prod hku).trans hb, hr, fun _ ↦ hr'⟩
      else
        have hbr : ProdScmpValid C C' ι' (.bridge u) :=
          ⟨hb, ⟨hu, fun _ ↦ hb'⟩, by
            rw [hku]; exact Or.inr (disjoint_of_not_nonempty_inter hr)⟩
        .prod ⟨.paired l, (C.scope_left_subset_prod hku).trans hb, hl, fun _ ↦ hl'⟩
          ⟨.bridge u, hbr⟩
    else
      have hr : (C.scope r ∩ X).Nonempty := (nonempty_inter_left_or_right hku hu).resolve_left hl
      have hr' : C'.scope (ι'.equiv ⟨r, hr⟩).1 ⊆ C'.vars := by
        obtain ⟨l₁, r₁, hk1, _, _, hr1, _⟩ := hmp
        rw [hku'] at hk1; cases hk1
        obtain ⟨_, heq⟩ := hr1 hr; rw [heq]
        exact (C'.scope_right_subset_prod hku').trans hb'
      have hbr : ProdScmpValid C C' ι' (.bridge u) :=
        ⟨hb, ⟨hu, fun _ ↦ hb'⟩, by
          rw [hku]; exact Or.inl (disjoint_of_not_nonempty_inter hl)⟩
      .prod ⟨.bridge u, hbr⟩
        ⟨.paired r, (C.scope_right_subset_prod hku).trans hb, hr, fun _ ↦ hr'⟩
  | .sum cs hne, hku, .sum cs' hne', hku' =>
    have hms := ι'.map_sum ⟨u, hu⟩ cs hne hku
    let children : List (ProdScmpVNode C C' ι') := cs.attach.map fun ⟨v, hv⟩ ↦
      have hv_ne : (C.scope v ∩ (C.vars ∩ C'.vars)).Nonempty := by
        rw [C.scope_child_eq_of_smooth hsm hku hv]; exact hu
      have hv' : C'.scope (ι'.equiv ⟨v, hv_ne⟩).1 ⊆ C'.vars := by
        obtain ⟨cs₁, hne₁, hlen, hk1, hch, _⟩ := hms
        rw [hku'] at hk1; cases hk1
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
        obtain ⟨_, heq⟩ := hch i hv_ne
        rw [heq, C'.scope_child_eq_of_smooth hsm' hku' (List.get_mem _ _)]
        exact hb'
      ⟨.paired v, by rw [C.scope_child_eq_of_smooth hsm hku hv]; exact hb, hv_ne, fun _ ↦ hv'⟩
    .sum children (by simp [children, hne])
  | .input s fn dep, hku, .prod _ _, hku' =>
    False.elim (by
      obtain ⟨_, _, _, hk⟩ := ι'.map_input ⟨u, hu⟩ s fn dep hku; rw [hku'] at hk; cases hk)
  | .input s fn dep, hku, .sum _ _, hku' =>
    False.elim (by
      obtain ⟨_, _, _, hk⟩ := ι'.map_input ⟨u, hu⟩ s fn dep hku; rw [hku'] at hk; cases hk)
  | .prod l r, hku, .input _ _ _, hku' =>
    False.elim (by obtain ⟨_, _, hk, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku; rw [hku'] at hk; cases hk)
  | .prod l r, hku, .sum _ _, hku' =>
    False.elim (by obtain ⟨_, _, hk, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku; rw [hku'] at hk; cases hk)
  | .sum cs hne, hku, .input _ _ _, hku' =>
    False.elim (by
      obtain ⟨_, _, _, hk, _⟩ := ι'.map_sum ⟨u, hu⟩ cs hne hku; rw [hku'] at hk; cases hk)
  | .sum cs hne, hku, .prod _ _, hku' =>
    False.elim (by
      obtain ⟨_, _, _, hk, _⟩ := ι'.map_sum ⟨u, hu⟩ cs hne hku; rw [hku'] at hk; cases hk)

private def prodScmpKindBridge (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (u : N) (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty)
    (hb : C.scope u ⊆ C.vars) (hb' : C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars)
    (hbr : match C.kind u with
      | .prod l r =>
          Disjoint (C.scope l) (C.vars ∩ C'.vars) ∨ Disjoint (C.scope r) (C.vars ∩ C'.vars)
      | _ => False) :
    (k : NodeKind ι Dom S N) → C.kind u = k →
    (k' : NodeKind ι Dom S N') → C'.kind (ι'.equiv ⟨u, hu⟩).1 = k' →
    NodeKind ι Dom S (ProdScmpVNode C C' ι')
  | .prod l r, hku, .prod l' r', hku' =>
    let X := C.vars ∩ C'.vars
    have hmp := ι'.map_prod ⟨u, hu⟩ l r hku
    if hdl : Disjoint (C.scope l) X then
      have hdl' : Disjoint (C'.scope l') X := by
        obtain ⟨l₁, r₁, hk1, _, hl2, _, _⟩ := hmp
        rw [hku'] at hk1; cases hk1
        exact disjoint_of_not_nonempty_inter fun hne ↦
          not_nonempty_inter_of_disjoint hdl (hl2 hne).1
      .prod
        ⟨.left l, (C.scope_left_subset_prod hku).trans hb, hdl⟩
        ⟨.right l', (C'.scope_left_subset_prod hku').trans hb', hdl'⟩
    else
      have hdr : Disjoint (C.scope r) X := by rw [hku] at hbr; exact hbr.resolve_left hdl
      have hdr' : Disjoint (C'.scope r') X := by
        obtain ⟨l₁, r₁, hk1, _, _, _, hr2⟩ := hmp
        rw [hku'] at hk1; cases hk1
        exact disjoint_of_not_nonempty_inter fun hne ↦
          not_nonempty_inter_of_disjoint hdr (hr2 hne).1
      .prod
        ⟨.left r, (C.scope_right_subset_prod hku).trans hb, hdr⟩
        ⟨.right r', (C'.scope_right_subset_prod hku').trans hb', hdr'⟩
  | .prod l r, hku, .input _ _ _, hku' =>
    False.elim (by obtain ⟨_, _, hk, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku; rw [hku'] at hk; cases hk)
  | .prod l r, hku, .sum _ _, hku' =>
    False.elim (by obtain ⟨_, _, hk, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku; rw [hku'] at hk; cases hk)
  | .input _ _ _, hku, _, _ => False.elim (by rw [hku] at hbr; exact hbr)
  | .sum _ _, hku, _, _ => False.elim (by rw [hku] at hbr; exact hbr)

/-- Node transition function for Algorithm 3 (`alg:prodscmp`, `main.tex:899-916`). -/
def prodScmpKind (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    ProdScmpVNode C C' ι' → NodeKind ι Dom S (ProdScmpVNode C C' ι')
  | ⟨.left u, hval⟩ => prodScmpKindLeft C C' ι' u hval (C.kind u) rfl
  | ⟨.right u', hval⟩ => prodScmpKindRight C C' ι' u' hval (C'.kind u') rfl
  | ⟨.paired u, hval⟩ =>
    prodScmpKindPaired C C' hsm hsm' ι' u hval.2.1 hval.1 (hval.2.2 hval.2.1)
      (C.kind u) rfl (C'.kind (ι'.equiv ⟨u, hval.2.1⟩).1) rfl
  | ⟨.bridge u, hval⟩ =>
    prodScmpKindBridge C C' ι' u hval.2.1.1 hval.1 (hval.2.1.2 hval.2.1.1) hval.2.2
      (C.kind u) rfl (C'.kind (ι'.equiv ⟨u, hval.2.1.1⟩).1) rfl
  | ⟨.rootDisj, hval⟩ =>
    have hdl : Disjoint (C.scope C.root) (C.vars ∩ C'.vars) := by
      rw [← vars_eq, Finset.disjoint_iff_inter_eq_empty.mp hval]; simp
    have hdr : Disjoint (C'.scope C'.root) (C.vars ∩ C'.vars) := by
      rw [← vars_eq, Finset.disjoint_iff_inter_eq_empty.mp hval]; simp
    .prod
      ⟨.left C.root, by rw [← vars_eq], hdl⟩
      ⟨.right C'.root, by rw [← vars_eq], hdr⟩

/-- Rank function for `prodScmpCircuit`. -/
def prodScmpRank (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (p : ProdScmpVNode C C' ι') : ℕ :=
  match p with
  | ⟨.left u, _⟩ => C.rank u
  | ⟨.right u', _⟩ => C'.rank u'
  | ⟨.paired u, hval⟩ => C.rank u + C'.rank (ι'.equiv ⟨u, hval.2.1⟩).1 + 1
  | ⟨.bridge u, hval⟩ => C.rank u + C'.rank (ι'.equiv ⟨u, hval.2.1.1⟩).1
  | ⟨.rootDisj, _⟩ => C.rank C.root + C'.rank C'.root + 1

private theorem prodScmpKind_left_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hsm : C.IsSmooth} {hsm' : C'.IsSmooth} {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)}
    {u : N} {hval : ProdScmpValid C C' ι' (.left u)} {k : NodeKind ι Dom S N}
    (hku : C.kind u = k) :
    prodScmpKind C C' hsm hsm' ι' ⟨.left u, hval⟩ = prodScmpKindLeft C C' ι' u hval k hku := by
  dsimp only [prodScmpKind]
  exact (show ∀ k₁ (hk₁ : C.kind u = k₁) (e : k₁ = k),
    prodScmpKindLeft C C' ι' u hval k₁ hk₁ = prodScmpKindLeft C C' ι' u hval k (hk₁.trans e) by
    rintro _ _ rfl; rfl) (C.kind u) rfl hku

private theorem prodScmpKind_right_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hsm : C.IsSmooth} {hsm' : C'.IsSmooth} {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)}
    {u' : N'} {hval : ProdScmpValid C C' ι' (.right u')} {k' : NodeKind ι Dom S N'}
    (hku' : C'.kind u' = k') :
    prodScmpKind C C' hsm hsm' ι' ⟨.right u', hval⟩ =
      prodScmpKindRight C C' ι' u' hval k' hku' := by
  dsimp only [prodScmpKind]
  exact (show ∀ k₁ (hk₁ : C'.kind u' = k₁) (e : k₁ = k'),
    prodScmpKindRight C C' ι' u' hval k₁ hk₁ = prodScmpKindRight C C' ι' u' hval k' (hk₁.trans e) by
    rintro _ _ rfl; rfl) (C'.kind u') rfl hku'

private theorem prodScmpKind_paired_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hsm : C.IsSmooth} {hsm' : C'.IsSmooth} {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)}
    {u : N} {hval : ProdScmpValid C C' ι' (.paired u)}
    {k : NodeKind ι Dom S N} (hku : C.kind u = k)
    {k' : NodeKind ι Dom S N'} (hku' : C'.kind (ι'.equiv ⟨u, hval.2.1⟩).1 = k') :
    prodScmpKind C C' hsm hsm' ι' ⟨.paired u, hval⟩ =
      prodScmpKindPaired C C' hsm hsm' ι' u hval.2.1 hval.1 (hval.2.2 hval.2.1) k hku k' hku' := by
  dsimp only [prodScmpKind]
  exact (show ∀ k₁ (hk₁ : C.kind u = k₁) k₂ (hk₂ : C'.kind (ι'.equiv ⟨u, hval.2.1⟩).1 = k₂)
    (e₁ : k₁ = k) (e₂ : k₂ = k'),
      prodScmpKindPaired C C' hsm hsm' ι' u hval.2.1 hval.1 (hval.2.2 hval.2.1) k₁ hk₁ k₂ hk₂ =
      prodScmpKindPaired C C' hsm hsm' ι' u hval.2.1 hval.1 (hval.2.2 hval.2.1)
        k (hk₁.trans e₁) k' (hk₂.trans e₂) by
    rintro _ _ _ _ rfl rfl; rfl) (C.kind u) rfl (C'.kind (ι'.equiv ⟨u, hval.2.1⟩).1) rfl hku hku'

private theorem prodScmpKind_bridge_eval {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hsm : C.IsSmooth} {hsm' : C'.IsSmooth} {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)}
    {u : N} {hval : ProdScmpValid C C' ι' (.bridge u)}
    {k : NodeKind ι Dom S N} (hku : C.kind u = k)
    {k' : NodeKind ι Dom S N'} (hku' : C'.kind (ι'.equiv ⟨u, hval.2.1.1⟩).1 = k') :
    prodScmpKind C C' hsm hsm' ι' ⟨.bridge u, hval⟩ =
      prodScmpKindBridge C C' ι' u hval.2.1.1 hval.1 (hval.2.1.2 hval.2.1.1) hval.2.2
        k hku k' hku' := by
  dsimp only [prodScmpKind]
  exact (show ∀ k₁ (hk₁ : C.kind u = k₁) k₂ (hk₂ : C'.kind (ι'.equiv ⟨u, hval.2.1.1⟩).1 = k₂)
    (e₁ : k₁ = k) (e₂ : k₂ = k'),
      prodScmpKindBridge C C' ι' u hval.2.1.1 hval.1 (hval.2.1.2 hval.2.1.1) hval.2.2
        k₁ hk₁ k₂ hk₂ =
      prodScmpKindBridge C C' ι' u hval.2.1.1 hval.1 (hval.2.1.2 hval.2.1.1) hval.2.2
        k (hk₁.trans e₁) k' (hk₂.trans e₂) by
    rintro _ _ _ _ rfl rfl; rfl) (C.kind u) rfl (C'.kind (ι'.equiv ⟨u, hval.2.1.1⟩).1) rfl hku hku'

/-- Algorithm 3 (`alg:prodscmp`, `main.tex:899-916`): linear-time product of two
support-compatible algebraic circuits `C` and `C'` over the same semiring `S`. -/
def prodScmpCircuit (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    AlgCircuit ι Dom S (ProdScmpVNode C C' ι') where
  kind := prodScmpKind C C' hsm hsm' ι'
  rank := prodScmpRank C C' ι'
  root :=
    if hX : (C.vars ∩ C'.vars).Nonempty then
      have hr : (C.scope C.root ∩ (C.vars ∩ C'.vars)).Nonempty := by
        rw [← vars_eq]; convert hX using 1; ext i; simp only [Finset.mem_inter]; tauto
      have hr' : (C'.scope C'.root ∩ (C.vars ∩ C'.vars)).Nonempty := by
        rw [← vars_eq]; convert hX using 1; ext i; simp only [Finset.mem_inter]; tauto
      ⟨.paired C.root, by rw [← vars_eq], hr, fun _ ↦ by rw [ι'.root_eq hr hr', ← vars_eq]⟩
    else
      ⟨.rootDisj, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hX)⟩
  sum_lt p cs hne v hk hv := by
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
    · cases hku : C.kind u with
      | input _ _ _ | prod _ _ => rw [prodScmpKind_left_eval hku] at hk; cases hk
      | sum cs₀ hne₀ =>
        rw [prodScmpKind_left_eval hku] at hk
        simp only [prodScmpKindLeft, NodeKind.sum.injEq] at hk; subst hk
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨w, hw, rfl⟩ := hv; exact C.sum_lt u cs₀ hne₀ w hku hw
    · cases hku' : C'.kind u' with
      | input _ _ _ | prod _ _ => rw [prodScmpKind_right_eval hku'] at hk; cases hk
      | sum cs₀' hne₀' =>
        rw [prodScmpKind_right_eval hku'] at hk
        simp only [prodScmpKindRight, NodeKind.sum.injEq] at hk; subst hk
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨w', hw', rfl⟩ := hv; exact C'.sum_lt u' cs₀' hne₀' w' hku' hw'
    · cases hku : C.kind u with
      | input s fn dep =>
        obtain ⟨s', fn', dep', hku'⟩ := ι'.map_input ⟨u, hval.2.1⟩ s fn dep hku
        rw [prodScmpKind_paired_eval hku hku'] at hk; cases hk
      | prod l r =>
        obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
        rw [prodScmpKind_paired_eval hku hku'] at hk
        dsimp only [prodScmpKindPaired] at hk; split_ifs at hk
      | sum cs₀ hne₀ =>
        obtain ⟨cs₀', hne₀', hlen, hku', hch, _⟩ := ι'.map_sum ⟨u, hval.2.1⟩ cs₀ hne₀ hku
        rw [prodScmpKind_paired_eval hku hku'] at hk
        simp only [prodScmpKindPaired, NodeKind.sum.injEq] at hk; subst hk
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
        have h1 : C.rank (cs₀.get i) < C.rank u := C.sum_lt u cs₀ hne₀ _ hku (List.get_mem _ _)
        have hwi : (C.scope (cs₀.get i) ∩ (C.vars ∩ C'.vars)).Nonempty := by
          rw [C.scope_child_eq_of_smooth hsm hku (List.get_mem _ _)]; exact hval.2.1
        obtain ⟨_, heq⟩ := hch i hwi
        have h2 : C'.rank (ι'.equiv ⟨cs₀.get i, hwi⟩).1 < C'.rank (ι'.equiv ⟨u, hval.2.1⟩).1 := by
          rw [heq]; exact C'.sum_lt _ cs₀' hne₀' _ hku' (List.get_mem _ _)
        simp only [prodScmpRank]; omega
    · cases hku : C.kind u with
      | input _ _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
      | sum _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
      | prod l r =>
        obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l r hku
        rw [prodScmpKind_bridge_eval hku hku'] at hk
        dsimp only [prodScmpKindBridge] at hk; split_ifs at hk
    · cases hk
  prod_lt p l r hk := by
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
    · cases hku : C.kind u with
      | input _ _ _ | sum _ _ => rw [prodScmpKind_left_eval hku] at hk; cases hk
      | prod l₀ r₀ =>
        rw [prodScmpKind_left_eval hku] at hk
        simp only [prodScmpKindLeft, NodeKind.prod.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk; exact C.prod_lt u l₀ r₀ hku
    · cases hku' : C'.kind u' with
      | input _ _ _ | sum _ _ => rw [prodScmpKind_right_eval hku'] at hk; cases hk
      | prod l₀' r₀' =>
        rw [prodScmpKind_right_eval hku'] at hk
        simp only [prodScmpKindRight, NodeKind.prod.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk; exact C'.prod_lt u' l₀' r₀' hku'
    · cases hku : C.kind u with
      | input s fn dep =>
        obtain ⟨s', fn', dep', hku'⟩ := ι'.map_input ⟨u, hval.2.1⟩ s fn dep hku
        rw [prodScmpKind_paired_eval hku hku'] at hk; cases hk
      | sum cs₀ hne₀ =>
        obtain ⟨cs₀', hne₀', _, hku', _⟩ := ι'.map_sum ⟨u, hval.2.1⟩ cs₀ hne₀ hku
        rw [prodScmpKind_paired_eval hku hku'] at hk; cases hk
      | prod l₀ r₀ =>
        obtain ⟨l₀', r₀', hku', hl1, _, hr1, _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l₀ r₀ hku
        rw [prodScmpKind_paired_eval hku hku'] at hk
        dsimp only [prodScmpKindPaired] at hk
        have hltC := C.prod_lt u l₀ r₀ hku
        have hltC' := C'.prod_lt _ l₀' r₀' hku'
        split_ifs at hk with hl hr
        · cases hk
          obtain ⟨_, heql⟩ := hl1 hl; obtain ⟨_, heqr⟩ := hr1 hr
          simp only [prodScmpRank, heql, heqr]; omega
        · cases hk
          obtain ⟨_, heql⟩ := hl1 hl
          simp only [prodScmpRank, heql]; omega
        · cases hk
          have hr' := (nonempty_inter_left_or_right hku hval.2.1).resolve_left hl
          obtain ⟨_, heqr⟩ := hr1 hr'
          simp only [prodScmpRank, heqr]; omega
    · cases hku : C.kind u with
      | input _ _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
      | sum _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
      | prod l₀ r₀ =>
        obtain ⟨l₀', r₀', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l₀ r₀ hku
        rw [prodScmpKind_bridge_eval hku hku'] at hk
        dsimp only [prodScmpKindBridge] at hk
        have hltC := C.prod_lt u l₀ r₀ hku
        have hltC' := C'.prod_lt _ l₀' r₀' hku'
        split_ifs at hk <;> cases hk <;> simp only [prodScmpRank] <;> omega
    · cases hk; simp only [prodScmpRank]; omega

/-- Node kind of `prodScmpCircuit`. -/
theorem prodScmpCircuit_kind (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (p : ProdScmpVNode C C' ι') :
    (C.prodScmpCircuit C' hsm hsm' ι').kind p = prodScmpKind C C' hsm hsm' ι' p := by
  unfold prodScmpCircuit; rfl

/-- Root tag of `prodScmpCircuit` when shared variables are nonempty. -/
theorem prodScmpCircuit_root_nonempty (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (hX : (C.vars ∩ C'.vars).Nonempty) :
    ((C.prodScmpCircuit C' hsm hsm' ι').root).1 = .paired C.root := by
  unfold prodScmpCircuit; simp [hX]

/-- Root tag of `prodScmpCircuit` when variable sets are disjoint. -/
theorem prodScmpCircuit_root_disjoint (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (hX : ¬(C.vars ∩ C'.vars).Nonempty) :
    ((C.prodScmpCircuit C' hsm hsm' ι').root).1 = .rootDisj := by
  unfold prodScmpCircuit; simp [hX]

/-! ### Equation and Case-Classification Lemmas for Downstream Modules -/

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodScmpNodeEquiv` on `Sum.inl`. -/
theorem prodScmpNodeEquiv_symm_inl (u : N) :
    (prodScmpNodeEquiv N N').symm (Sum.inl u) = .left u := by unfold prodScmpNodeEquiv; rfl

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodScmpNodeEquiv` on `Sum.inr (Sum.inl u')`. -/
theorem prodScmpNodeEquiv_symm_inr_inl (u' : N') :
    (prodScmpNodeEquiv N N').symm (Sum.inr (Sum.inl u')) = .right u' := by
  unfold prodScmpNodeEquiv; rfl

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodScmpNodeEquiv` on `Sum.inr (Sum.inr (Sum.inl u))`. -/
theorem prodScmpNodeEquiv_symm_paired (u : N) :
    (prodScmpNodeEquiv N N').symm (Sum.inr (Sum.inr (Sum.inl u))) = .paired u := by
  unfold prodScmpNodeEquiv; rfl

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodScmpNodeEquiv` on `Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))`. -/
theorem prodScmpNodeEquiv_symm_bridge (u : N) :
    (prodScmpNodeEquiv N N').symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) = .bridge u := by
  unfold prodScmpNodeEquiv; rfl

omit [Fintype N] [Fintype N'] in
/-- Inverse of `prodScmpNodeEquiv` on `Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))`. -/
theorem prodScmpNodeEquiv_symm_rootDisj :
    (prodScmpNodeEquiv N N').symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = .rootDisj := by
  unfold prodScmpNodeEquiv; rfl

/-- Characterization of `ProdScmpValid` on `.left u`. -/
theorem prodScmpValid_left_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (u : N) :
    ProdScmpValid C C' ι' (.left u) ↔
      C.scope u ⊆ C.vars ∧ Disjoint (C.scope u) (C.vars ∩ C'.vars) := by
  unfold ProdScmpValid; rfl

/-- Characterization of `ProdScmpValid` on `.right u'`. -/
theorem prodScmpValid_right_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (u' : N') :
    ProdScmpValid C C' ι' (.right u') ↔
      C'.scope u' ⊆ C'.vars ∧ Disjoint (C'.scope u') (C.vars ∩ C'.vars) := by
  unfold ProdScmpValid; rfl

/-- Characterization of `ProdScmpValid` on `.paired u`. -/
theorem prodScmpValid_paired_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (u : N) :
    ProdScmpValid C C' ι' (.paired u) ↔
      C.scope u ⊆ C.vars ∧
      (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty ∧
      ∀ hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty,
        C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars := by
  unfold ProdScmpValid; rfl

/-- Characterization of `ProdScmpValid` on `.bridge u`. -/
theorem prodScmpValid_bridge_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (u : N) :
    ProdScmpValid C C' ι' (.bridge u) ↔
      C.scope u ⊆ C.vars ∧
      ((C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty ∧
       ∀ hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty,
         C'.scope (ι'.equiv ⟨u, hu⟩).1 ⊆ C'.vars) ∧
      match C.kind u with
      | .prod l r =>
          Disjoint (C.scope l) (C.vars ∩ C'.vars) ∨ Disjoint (C.scope r) (C.vars ∩ C'.vars)
      | _ => False := by
  unfold ProdScmpValid; rfl

/-- Characterization of `ProdScmpValid` on `.rootDisj`. -/
theorem prodScmpValid_rootDisj_iff (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    ProdScmpValid C C' ι' .rootDisj ↔ Disjoint C.vars C'.vars := by
  unfold ProdScmpValid; rfl

/-- `prodScmpCircuit.kind` on `.left u` when `C.kind u = .input`. -/
theorem prodScmpCircuit_kind_left_input (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u : N} {hval : ProdScmpValid C C' ι' (.left u)} {s fn dep} (hku : C.kind u = .input s fn dep) :
    (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.left u, hval⟩ = .input s fn dep := by
  rw [prodScmpCircuit_kind, prodScmpKind_left_eval hku]; rfl

/-- `prodScmpCircuit.kind` on `.left u` when `C.kind u = .prod`. -/
theorem prodScmpCircuit_kind_left_prod (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u l r : N} {hval : ProdScmpValid C C' ι' (.left u)} (hku : C.kind u = .prod l r) :
    ∃ hl hr, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.left u, hval⟩ =
      .prod ⟨.left l, hl⟩ ⟨.left r, hr⟩ :=
  ⟨_, _, by rw [prodScmpCircuit_kind, prodScmpKind_left_eval hku]; rfl⟩

/-- `prodScmpCircuit.kind` on `.left u` when `C.kind u = .sum`. -/
theorem prodScmpCircuit_kind_left_sum (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u : N} {cs : List N} {hne : cs ≠ []} {hval : ProdScmpValid C C' ι' (.left u)}
    (hku : C.kind u = .sum cs hne) :
    ∃ csP hneP, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.left u, hval⟩ = .sum csP hneP ∧
      csP.map Subtype.val = cs.map ProdScmpNode.left :=
  ⟨_, _, by rw [prodScmpCircuit_kind, prodScmpKind_left_eval hku]; rfl, by simp⟩

/-- `prodScmpCircuit.kind` on `.right u'` when `C'.kind u' = .input`. -/
theorem prodScmpCircuit_kind_right_input (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u' : N'} {hval : ProdScmpValid C C' ι' (.right u')} {s fn dep}
    (hku' : C'.kind u' = .input s fn dep) :
    (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.right u', hval⟩ = .input s fn dep := by
  rw [prodScmpCircuit_kind, prodScmpKind_right_eval hku']; rfl

/-- `prodScmpCircuit.kind` on `.right u'` when `C'.kind u' = .prod`. -/
theorem prodScmpCircuit_kind_right_prod (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u' l' r' : N'} {hval : ProdScmpValid C C' ι' (.right u')} (hku' : C'.kind u' = .prod l' r') :
    ∃ hl hr, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.right u', hval⟩ =
      .prod ⟨.right l', hl⟩ ⟨.right r', hr⟩ :=
  ⟨_, _, by rw [prodScmpCircuit_kind, prodScmpKind_right_eval hku']; rfl⟩

/-- `prodScmpCircuit.kind` on `.right u'` when `C'.kind u' = .sum`. -/
theorem prodScmpCircuit_kind_right_sum (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u' : N'} {cs' : List N'} {hne' : cs' ≠ []} {hval : ProdScmpValid C C' ι' (.right u')}
    (hku' : C'.kind u' = .sum cs' hne') :
    ∃ csP hneP, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.right u', hval⟩ = .sum csP hneP ∧
      csP.map Subtype.val = cs'.map ProdScmpNode.right :=
  ⟨_, _, by rw [prodScmpCircuit_kind, prodScmpKind_right_eval hku']; rfl, by simp⟩

/-- `prodScmpCircuit.kind` on `.paired u` when `C.kind u = .input`. -/
theorem prodScmpCircuit_kind_paired_input (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {hval : ProdScmpValid C C' ι' (.paired u)} {s fn dep s' fn' dep'}
    (hku : C.kind u = .input s fn dep)
    (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .input s' fn' dep') :
    ∃ d, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.paired u, hval⟩ =
      .input (s ∪ s') (prodFn fn fn') d :=
  ⟨_, by rw [prodScmpCircuit_kind, prodScmpKind_paired_eval hku hku']; rfl⟩

/-- `prodScmpCircuit.kind` on `.paired u` when `C.kind u = .sum`. -/
theorem prodScmpCircuit_kind_paired_sum (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {cs : List N} {hne : cs ≠ []} {hval : ProdScmpValid C C' ι' (.paired u)}
    (hku : C.kind u = .sum cs hne)
    {cs' : List N'} {hne' : cs' ≠ []}
    (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .sum cs' hne') :
    ∃ csP hneP, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.paired u, hval⟩ = .sum csP hneP ∧
      csP.map Subtype.val = cs.map ProdScmpNode.paired :=
  ⟨_, _, by rw [prodScmpCircuit_kind, prodScmpKind_paired_eval hku hku']; rfl, by simp⟩

/-- `prodScmpCircuit.kind` on `.paired u` when `C.kind u = .prod` and both children overlap `X`. -/
theorem prodScmpCircuit_kind_paired_prod_both (C : AlgCircuit ι Dom S N)
    (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u l r : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {hval : ProdScmpValid C C' ι' (.paired u)} (hku : C.kind u = .prod l r)
    {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty)
    (hr : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty) :
    ∃ h1 h2, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.paired u, hval⟩ =
      .prod ⟨.paired l, h1⟩ ⟨.paired r, h2⟩ := by
  obtain ⟨_, _, hk1, hl1, _, hr1, _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
  rw [hku'] at hk1; cases hk1
  obtain ⟨_, heql⟩ := hl1 hl; obtain ⟨_, heqr⟩ := hr1 hr
  rw [prodScmpCircuit_kind, prodScmpKind_paired_eval hku hku']
  simp only [prodScmpKindPaired, hl, hr, ↓reduceDIte]
  exact ⟨⟨(C.scope_left_subset_prod hku).trans hval.1, hl,
      fun _ ↦ heql ▸ (C'.scope_left_subset_prod hku').trans (hval.2.2 hval.2.1)⟩,
    ⟨(C.scope_right_subset_prod hku).trans hval.1, hr,
      fun _ ↦ heqr ▸ (C'.scope_right_subset_prod hku').trans (hval.2.2 hval.2.1)⟩, trivial⟩

/-- `prodScmpCircuit.kind` on `.paired u` when only the left child overlaps `X`. -/
theorem prodScmpCircuit_kind_paired_prod_left (C : AlgCircuit ι Dom S N)
    (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u l r : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {hval : ProdScmpValid C C' ι' (.paired u)} (hku : C.kind u = .prod l r)
    {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty)
    (hr : ¬(C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty) :
    ∃ h1 h2, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.paired u, hval⟩ =
      .prod ⟨.paired l, h1⟩ ⟨.bridge u, h2⟩ := by
  obtain ⟨_, _, hk1, hl1, _, _, _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
  rw [hku'] at hk1; cases hk1
  obtain ⟨_, heql⟩ := hl1 hl
  rw [prodScmpCircuit_kind, prodScmpKind_paired_eval hku hku']
  simp only [prodScmpKindPaired, hl, hr, ↓reduceDIte]
  exact ⟨⟨(C.scope_left_subset_prod hku).trans hval.1, hl,
      fun _ ↦ heql ▸ (C'.scope_left_subset_prod hku').trans (hval.2.2 hval.2.1)⟩,
    ⟨hval.1, ⟨hval.2.1, hval.2.2⟩,
      by rw [hku]; exact Or.inr (disjoint_of_not_nonempty_inter hr)⟩, trivial⟩

/-- `prodScmpCircuit.kind` on `.paired u` when only the right child overlaps `X`. -/
theorem prodScmpCircuit_kind_paired_prod_right (C : AlgCircuit ι Dom S N)
    (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u l r : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {hval : ProdScmpValid C C' ι' (.paired u)} (hku : C.kind u = .prod l r)
    {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hl : ¬(C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty) :
    ∃ h1 h2, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.paired u, hval⟩ =
      .prod ⟨.bridge u, h1⟩ ⟨.paired r, h2⟩ := by
  have hr := (nonempty_inter_left_or_right hku hval.2.1).resolve_left hl
  obtain ⟨_, _, hk1, _, _, hr1, _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
  rw [hku'] at hk1; cases hk1
  obtain ⟨_, heqr⟩ := hr1 hr
  rw [prodScmpCircuit_kind, prodScmpKind_paired_eval hku hku']
  simp only [prodScmpKindPaired, hl, ↓reduceDIte]
  exact ⟨⟨hval.1, ⟨hval.2.1, hval.2.2⟩,
      by rw [hku]; exact Or.inl (disjoint_of_not_nonempty_inter hl)⟩,
    ⟨(C.scope_right_subset_prod hku).trans hval.1, hr,
      fun _ ↦ heqr ▸ (C'.scope_right_subset_prod hku').trans (hval.2.2 hval.2.1)⟩, trivial⟩

/-- `prodScmpCircuit.kind` on `.bridge u` when the left child is disjoint from `X`. -/
theorem prodScmpCircuit_kind_bridge_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u l r : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {hval : ProdScmpValid C C' ι' (.bridge u)} (hku : C.kind u = .prod l r)
    {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.bridge u, hval⟩ =
      .prod ⟨.left l, h1⟩ ⟨.right l', h2⟩ := by
  obtain ⟨_, _, hk1, _, hl2, _, _⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l r hku
  rw [hku'] at hk1; cases hk1
  have hdl' : Disjoint (C'.scope l') (C.vars ∩ C'.vars) :=
    disjoint_of_not_nonempty_inter fun h ↦ not_nonempty_inter_of_disjoint hdl (hl2 h).1
  rw [prodScmpCircuit_kind, prodScmpKind_bridge_eval hku hku']
  simp only [prodScmpKindBridge, hdl, ↓reduceDIte]
  exact ⟨⟨(C.scope_left_subset_prod hku).trans hval.1, hdl⟩,
    ⟨(C'.scope_left_subset_prod hku').trans (hval.2.1.2 hval.2.1.1), hdl'⟩, trivial⟩

/-- `prodScmpCircuit.kind` on `.bridge u` when the right child is disjoint from `X`. -/
theorem prodScmpCircuit_kind_bridge_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {u l r : N} {hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty}
    {hval : ProdScmpValid C C' ι' (.bridge u)} (hku : C.kind u = .prod l r)
    {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hdl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars)) :
    ∃ h1 h2, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.bridge u, hval⟩ =
      .prod ⟨.left r, h1⟩ ⟨.right r', h2⟩ := by
  have hdr : Disjoint (C.scope r) (C.vars ∩ C'.vars) := by
    have := hval.2.2; rw [hku] at this; exact this.resolve_left hdl
  obtain ⟨_, _, hk1, _, _, _, hr2⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l r hku
  rw [hku'] at hk1; cases hk1
  have hdr' : Disjoint (C'.scope r') (C.vars ∩ C'.vars) :=
    disjoint_of_not_nonempty_inter fun h ↦ not_nonempty_inter_of_disjoint hdr (hr2 h).1
  rw [prodScmpCircuit_kind, prodScmpKind_bridge_eval hku hku']
  simp only [prodScmpKindBridge, hdl, ↓reduceDIte]
  exact ⟨⟨(C.scope_right_subset_prod hku).trans hval.1, hdr⟩,
    ⟨(C'.scope_right_subset_prod hku').trans (hval.2.1.2 hval.2.1.1), hdr'⟩, trivial⟩

/-- `prodScmpCircuit.kind` on `.rootDisj`. -/
theorem prodScmpCircuit_kind_rootDisj (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {hval : ProdScmpValid C C' ι' .rootDisj} :
    ∃ h1 h2, (C.prodScmpCircuit C' hsm hsm' ι').kind ⟨.rootDisj, hval⟩ =
      .prod ⟨.left C.root, h1⟩ ⟨.right C'.root, h2⟩ :=
  ⟨_, _, by rw [prodScmpCircuit_kind]; rfl⟩

/-- Exhaustive case classification of sum nodes in `prodScmpCircuit`. -/
theorem prodScmpCircuit_kind_sum_cases (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {p : ProdScmpVNode C C' ι'} {csP : List (ProdScmpVNode C C' ι')} {hneP : csP ≠ []}
    (hk : (C.prodScmpCircuit C' hsm hsm' ι').kind p = .sum csP hneP) :
    (∃ u cs hne, p.1 = .left u ∧ C.kind u = .sum cs hne ∧
        csP.map Subtype.val = cs.map ProdScmpNode.left) ∨
    (∃ u' cs' hne', p.1 = .right u' ∧ C'.kind u' = .sum cs' hne' ∧
        csP.map Subtype.val = cs'.map ProdScmpNode.right) ∨
    (∃ u cs hne, p.1 = .paired u ∧ C.kind u = .sum cs hne ∧
        csP.map Subtype.val = cs.map ProdScmpNode.paired) := by
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
  · cases hku : C.kind u with
    | input _ _ _ => rw [C.prodScmpCircuit_kind_left_input C' hsm hsm' ι' hku] at hk; cases hk
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_left_prod C' hsm hsm' ι' (hval := hval) hku
      rw [hkp] at hk; cases hk
    | sum cs hne =>
      obtain ⟨_, _, hkp, hmap⟩ := C.prodScmpCircuit_kind_left_sum C' hsm hsm' ι' (hval := hval) hku
      rw [hkp] at hk; cases hk; exact Or.inl ⟨u, cs, hne, rfl, hku, hmap⟩
  · cases hku' : C'.kind u' with
    | input _ _ _ => rw [C.prodScmpCircuit_kind_right_input C' hsm hsm' ι' hku'] at hk; cases hk
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_right_prod C' hsm hsm' ι' (hval := hval) hku'
      rw [hkp] at hk; cases hk
    | sum cs' hne' =>
      obtain ⟨_, _, hkp, hmap⟩ :=
        C.prodScmpCircuit_kind_right_sum C' hsm hsm' ι' (hval := hval) hku'
      rw [hkp] at hk; cases hk; exact Or.inr (Or.inl ⟨u', cs', hne', rfl, hku', hmap⟩)
  · cases hku : C.kind u with
    | input s fn dep =>
      obtain ⟨s', fn', dep', hku'⟩ := ι'.map_input ⟨u, hval.2.1⟩ s fn dep hku
      obtain ⟨_, hkp⟩ := C.prodScmpCircuit_kind_paired_input C' hsm hsm' ι' (hval := hval) hku hku'
      rw [hkp] at hk; cases hk
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
      by_cases hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty
      · by_cases hr : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty
        · obtain ⟨_, _, hkp⟩ :=
            C.prodScmpCircuit_kind_paired_prod_both C' hsm hsm' ι' (hval := hval) hku hku' hl hr
          rw [hkp] at hk; cases hk
        · obtain ⟨_, _, hkp⟩ :=
            C.prodScmpCircuit_kind_paired_prod_left C' hsm hsm' ι' (hval := hval) hku hku' hl hr
          rw [hkp] at hk; cases hk
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_paired_prod_right C' hsm hsm' ι' (hval := hval) hku hku' hl
        rw [hkp] at hk; cases hk
    | sum cs hne =>
      obtain ⟨cs', hne', _, hku', _⟩ := ι'.map_sum ⟨u, hval.2.1⟩ cs hne hku
      obtain ⟨_, _, hkp, hmap⟩ :=
        C.prodScmpCircuit_kind_paired_sum C' hsm hsm' ι' (hval := hval) hku hku'
      rw [hkp] at hk; cases hk; exact Or.inr (Or.inr ⟨u, cs, hne, rfl, hku, hmap⟩)
  · cases hku : C.kind u with
    | input _ _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
    | sum _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l r hku
      by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_bridge_left C' hsm hsm' ι' (hval := hval) hku hku' hdl
        rw [hkp] at hk; cases hk
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_bridge_right C' hsm hsm' ι' (hval := hval) hku hku' hdl
        rw [hkp] at hk; cases hk
  · obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_rootDisj C' hsm hsm' ι' (hval := hval)
    rw [hkp] at hk; cases hk

/-- Exhaustive case classification of product nodes in `prodScmpCircuit`. -/
theorem prodScmpCircuit_kind_prod_cases (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {p pl pr : ProdScmpVNode C C' ι'}
    (hk : (C.prodScmpCircuit C' hsm hsm' ι').kind p = .prod pl pr) :
    (∃ u l r, p.1 = .left u ∧ C.kind u = .prod l r ∧ pl.1 = .left l ∧ pr.1 = .left r) ∨
    (∃ u' l' r', p.1 = .right u' ∧ C'.kind u' = .prod l' r' ∧
        pl.1 = .right l' ∧ pr.1 = .right r') ∨
    (∃ (u : N) (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty) (l r : N) (l' r' : N'),
        p.1 = .paired u ∧ C.kind u = .prod l r ∧ C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r' ∧
        ((C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty ∧ (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty ∧
          pl.1 = .paired l ∧ pr.1 = .paired r ∨
         (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty ∧ Disjoint (C.scope r) (C.vars ∩ C'.vars) ∧
          pl.1 = .paired l ∧ pr.1 = .bridge u ∨
         Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty ∧
          pl.1 = .bridge u ∧ pr.1 = .paired r)) ∨
    (∃ (u : N) (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty) (l r : N) (l' r' : N'),
        p.1 = .bridge u ∧ C.kind u = .prod l r ∧ C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r' ∧
        (Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ pl.1 = .left l ∧ pr.1 = .right l' ∨
         ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ Disjoint (C.scope r) (C.vars ∩ C'.vars) ∧
          pl.1 = .left r ∧ pr.1 = .right r')) ∨
    (p.1 = .rootDisj ∧ Disjoint C.vars C'.vars ∧ pl.1 = .left C.root ∧ pr.1 = .right C'.root) := by
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
  · cases hku : C.kind u with
    | input _ _ _ => rw [C.prodScmpCircuit_kind_left_input C' hsm hsm' ι' hku] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ := C.prodScmpCircuit_kind_left_sum C' hsm hsm' ι' (hval := hval) hku
      rw [hkp] at hk; cases hk
    | prod l r =>
      obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_left_prod C' hsm hsm' ι' (hval := hval) hku
      rw [hkp] at hk; cases hk; exact Or.inl ⟨u, l, r, rfl, hku, rfl, rfl⟩
  · cases hku' : C'.kind u' with
    | input _ _ _ => rw [C.prodScmpCircuit_kind_right_input C' hsm hsm' ι' hku'] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ := C.prodScmpCircuit_kind_right_sum C' hsm hsm' ι' (hval := hval) hku'
      rw [hkp] at hk; cases hk
    | prod l' r' =>
      obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_right_prod C' hsm hsm' ι' (hval := hval) hku'
      rw [hkp] at hk; cases hk; exact Or.inr (Or.inl ⟨u', l', r', rfl, hku', rfl, rfl⟩)
  · cases hku : C.kind u with
    | input s fn dep =>
      obtain ⟨s', fn', dep', hku'⟩ := ι'.map_input ⟨u, hval.2.1⟩ s fn dep hku
      obtain ⟨_, hkp⟩ := C.prodScmpCircuit_kind_paired_input C' hsm hsm' ι' (hval := hval) hku hku'
      rw [hkp] at hk; cases hk
    | sum cs hne =>
      obtain ⟨cs', hne', _, hku', _⟩ := ι'.map_sum ⟨u, hval.2.1⟩ cs hne hku
      obtain ⟨_, _, hkp, _⟩ :=
        C.prodScmpCircuit_kind_paired_sum C' hsm hsm' ι' (hval := hval) hku hku'
      rw [hkp] at hk; cases hk
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
      by_cases hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty
      · by_cases hr : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty
        · obtain ⟨_, _, hkp⟩ :=
            C.prodScmpCircuit_kind_paired_prod_both C' hsm hsm' ι' (hval := hval) hku hku' hl hr
          rw [hkp] at hk; cases hk
          exact Or.inr (Or.inr (Or.inl ⟨u, hval.2.1, l, r, l', r', rfl, hku, hku',
            Or.inl ⟨hl, hr, rfl, rfl⟩⟩))
        · obtain ⟨_, _, hkp⟩ :=
            C.prodScmpCircuit_kind_paired_prod_left C' hsm hsm' ι' (hval := hval) hku hku' hl hr
          rw [hkp] at hk; cases hk
          exact Or.inr (Or.inr (Or.inl ⟨u, hval.2.1, l, r, l', r', rfl, hku, hku',
            Or.inr (Or.inl ⟨hl, disjoint_of_not_nonempty_inter hr, rfl, rfl⟩)⟩))
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_paired_prod_right C' hsm hsm' ι' (hval := hval) hku hku' hl
        rw [hkp] at hk; cases hk
        have hr := (nonempty_inter_left_or_right hku hval.2.1).resolve_left hl
        exact Or.inr (Or.inr (Or.inl ⟨u, hval.2.1, l, r, l', r', rfl, hku, hku',
          Or.inr (Or.inr ⟨disjoint_of_not_nonempty_inter hl, hr, rfl, rfl⟩)⟩))
  · cases hku : C.kind u with
    | input _ _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
    | sum _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l r hku
      by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_bridge_left C' hsm hsm' ι' (hval := hval) hku hku' hdl
        rw [hkp] at hk; cases hk
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hval.2.1.1, l, r, l', r', rfl, hku, hku',
          Or.inl ⟨hdl, rfl, rfl⟩⟩)))
      · have hdr : Disjoint (C.scope r) (C.vars ∩ C'.vars) := by
          have := hval.2.2; rw [hku] at this; exact this.resolve_left hdl
        obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_bridge_right C' hsm hsm' ι' (hval := hval) hku hku' hdl
        rw [hkp] at hk; cases hk
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hval.2.1.1, l, r, l', r', rfl, hku, hku',
          Or.inr ⟨hdl, hdr, rfl, rfl⟩⟩)))
  · obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_rootDisj C' hsm hsm' ι' (hval := hval)
    rw [hkp] at hk; cases hk
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hval, rfl, rfl⟩)))

/-- Exhaustive case classification of input nodes in `prodScmpCircuit`. -/
theorem prodScmpCircuit_kind_input_cases (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {p : ProdScmpVNode C C' ι'} {s : Finset ι} {fn dep}
    (hk : (C.prodScmpCircuit C' hsm hsm' ι').kind p = .input s fn dep) :
    (∃ u, p.1 = .left u ∧ C.kind u = .input s fn dep) ∨
    (∃ u', p.1 = .right u' ∧ C'.kind u' = .input s fn dep) ∨
    (∃ (u : N) (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty)
        (s₁ : Finset ι) (fn₁ : (∀ i, Dom i) → S) (dep₁ : _)
        (s₂ : Finset ι) (fn₂ : (∀ i, Dom i) → S) (dep₂ : _),
        p.1 = .paired u ∧ C.kind u = .input s₁ fn₁ dep₁ ∧
        C'.kind (ι'.equiv ⟨u, hu⟩).1 = .input s₂ fn₂ dep₂ ∧ s = s₁ ∪ s₂) := by
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
  · cases hku : C.kind u with
    | input s₀ fn₀ dep₀ =>
      rw [C.prodScmpCircuit_kind_left_input C' hsm hsm' ι' hku] at hk; cases hk
      exact Or.inl ⟨u, rfl, hku⟩
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_left_prod C' hsm hsm' ι' (hval := hval) hku
      rw [hkp] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ := C.prodScmpCircuit_kind_left_sum C' hsm hsm' ι' (hval := hval) hku
      rw [hkp] at hk; cases hk
  · cases hku' : C'.kind u' with
    | input s₀ fn₀ dep₀ =>
      rw [C.prodScmpCircuit_kind_right_input C' hsm hsm' ι' hku'] at hk; cases hk
      exact Or.inr (Or.inl ⟨u', rfl, hku'⟩)
    | prod _ _ =>
      obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_right_prod C' hsm hsm' ι' (hval := hval) hku'
      rw [hkp] at hk; cases hk
    | sum _ _ =>
      obtain ⟨_, _, hkp, _⟩ := C.prodScmpCircuit_kind_right_sum C' hsm hsm' ι' (hval := hval) hku'
      rw [hkp] at hk; cases hk
  · cases hku : C.kind u with
    | input s₁ fn₁ dep₁ =>
      obtain ⟨s₂, fn₂, dep₂, hku'⟩ := ι'.map_input ⟨u, hval.2.1⟩ s₁ fn₁ dep₁ hku
      obtain ⟨_, hkp⟩ := C.prodScmpCircuit_kind_paired_input C' hsm hsm' ι' (hval := hval) hku hku'
      rw [hkp] at hk; cases hk
      exact Or.inr (Or.inr ⟨u, hval.2.1, s₁, fn₁, dep₁, s₂, fn₂, dep₂, rfl, hku, hku', rfl⟩)
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1⟩ l r hku
      by_cases hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty
      · by_cases hr : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty
        · obtain ⟨_, _, hkp⟩ :=
            C.prodScmpCircuit_kind_paired_prod_both C' hsm hsm' ι' (hval := hval) hku hku' hl hr
          rw [hkp] at hk; cases hk
        · obtain ⟨_, _, hkp⟩ :=
            C.prodScmpCircuit_kind_paired_prod_left C' hsm hsm' ι' (hval := hval) hku hku' hl hr
          rw [hkp] at hk; cases hk
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_paired_prod_right C' hsm hsm' ι' (hval := hval) hku hku' hl
        rw [hkp] at hk; cases hk
    | sum cs hne =>
      obtain ⟨cs', hne', _, hku', _⟩ := ι'.map_sum ⟨u, hval.2.1⟩ cs hne hku
      obtain ⟨_, _, hkp, _⟩ :=
        C.prodScmpCircuit_kind_paired_sum C' hsm hsm' ι' (hval := hval) hku hku'
      rw [hkp] at hk; cases hk
  · cases hku : C.kind u with
    | input _ _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
    | sum _ _ => have := hval.2.2; rw [hku] at this; exact this.elim
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hval.2.1.1⟩ l r hku
      by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_bridge_left C' hsm hsm' ι' (hval := hval) hku hku' hdl
        rw [hkp] at hk; cases hk
      · obtain ⟨_, _, hkp⟩ :=
          C.prodScmpCircuit_kind_bridge_right C' hsm hsm' ι' (hval := hval) hku hku' hdl
        rw [hkp] at hk; cases hk
  · obtain ⟨_, _, hkp⟩ := C.prodScmpCircuit_kind_rootDisj C' hsm hsm' ι' (hval := hval)
    rw [hkp] at hk; cases hk

end AlgCircuit

end Papers.arxiv_2412_05481
