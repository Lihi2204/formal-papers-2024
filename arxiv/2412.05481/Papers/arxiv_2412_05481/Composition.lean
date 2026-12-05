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

public import Papers.arxiv_2412_05481.ProdScmp

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Compositional Property Preservation (Theorem 5 & Table 1 / Table 3)

This module proves **Theorem 5 (`thm:maintain`, `composability_conditions`)** covering all 11
entries `(5.1)–(5.11)` of Table 1 / Table 3 in *"A Compositional Atlas for Algebraic Circuits"*
(`arXiv:2412.05481`, Section 3.4 & Appendix A.4), together with:

* `(5.1)–(5.4)`: preservation of `X`-determinism through `aggCircuit`, `prodCmpCircuit`,
  `prodScmpCircuit`, and `mapCircuit`.
* `(5.5)–(5.8)`: preservation of `X`-compatibility through `aggCircuit`, `prodCmpCircuit`,
  `prodScmpCircuit` (including both shared `X ⊆ V ∩ V'` and one-sided disjoint `X` variants used
  in Frontdoor causal inference), `mapCircuit`, and `factorizedMul`.
* `(5.9)–(5.11)`: preservation of `X`-support-compatibility through `aggCircuit`,
  `prodScmpCircuit`, and `mapCircuit`.
* **Example 4 (`ex:counter_compatibility`, `example_counter_compatibility`)**: concrete
  counterexample showing why `(5.6)` preserves `X`-compatibility for fixed `X ⊆ V ∩ V'` but does
  not preserve full compatibility across varying variable overlaps.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N N' : Type*} [Fintype N] [Fintype N']

/-! ## Helper Lemmas -/

/-- Symmetry of compatibility. -/
theorem IsCompatible.symm {S' : Type*} [CommSemiring S']
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S' N'}
    (h : C.IsCompatible C') : C'.IsCompatible C := by
  rw [isCompatible_iff, Finset.inter_comm]
  exact ((isCompatible_iff C C').mp h).symm

/-- Symmetry of support-compatibility. -/
theorem IsSupportCompatible.symm {S' : Type*} [CommSemiring S']
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S' N'}
    (h : C.IsSupportCompatible C') : C'.IsSupportCompatible C := by
  rw [isSupportCompatible_iff, Finset.inter_comm]
  exact ((isSupportCompatible_iff C C').mp h).symm

/-- `X`-determinism implies nodewise determinism when `C` has bounded scopes, nonempty sum-node
scopes, and `C.vars ⊆ X`. -/
theorem isNodeDeterministic_of_isXDeterministic {C : AlgCircuit ι Dom S N}
    (hb : C.HasBoundedScopes) (hnes : C.HasNonemptySumScopes) {X : Finset ι} (hX : C.vars ⊆ X)
    (hdet : C.IsXDeterministic X) : C.IsNodeDeterministic := by
  rw [isNodeDeterministic_iff]
  intro u cs hne hk i j hij x hne1
  have hndisj : ¬Disjoint (C.scope u) X := by
    rw [Finset.not_disjoint_iff]
    obtain ⟨v, hv⟩ := (hasNonemptySumScopes_iff C).mp hnes u cs hne hk
    exact ⟨v, hv, hX ((hasBoundedScopes_iff C).mp hb u hv)⟩
  exact ((isXDeterministic_iff C X).mp hdet u cs hne hk).resolve_left hndisj i j hij x x
    (fun _ _ ↦ rfl) hne1

/-- `mapCircuit` preserves `HasNonemptySumScopes`. -/
theorem mapCircuit_hasNonemptySumScopes {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (hnes : C.HasNonemptySumScopes) (τ : S → S') :
    (C.mapCircuit τ).HasNonemptySumScopes := by
  rw [hasNonemptySumScopes_iff] at hnes ⊢
  intro u cs hne hk
  cases hku : C.kind u with
  | input _ _ _ => obtain ⟨_, hki⟩ := C.mapCircuit_kind_input τ hku; rw [hki] at hk; cases hk
  | prod _ _ => rw [C.mapCircuit_kind_prod τ hku] at hk; cases hk
  | sum cs' hne' =>
    rw [C.mapCircuit_kind_sum τ hku] at hk; cases hk
    rw [C.mapCircuit_scope τ]
    exact hnes u cs hne hku

/-- `prodScmpCircuit` preserves `HasNonemptySumScopes`. -/
theorem prodScmpCircuit_hasNonemptySumScopes (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (hnes : C.HasNonemptySumScopes) (hnes' : C'.HasNonemptySumScopes) :
    (C.prodScmpCircuit C' hsm hsm' ι').HasNonemptySumScopes := by
  rw [hasNonemptySumScopes_iff] at hnes hnes' ⊢
  intro p csP hneP hk
  rw [C.prodScmpCircuit_scope C' hsm hsm' ι']
  rcases C.prodScmpCircuit_kind_sum_cases C' hsm hsm' ι' hk with
    ⟨u, cs, hne, hp, hku, _⟩ | ⟨u', cs', hne', hp, hku', _⟩ |
    ⟨u, cs, hne, hp, hku, _⟩
  · rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
    rw [prodScmpExpectedScope_left]; exact hnes u cs hne hku
  · rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
    rw [prodScmpExpectedScope_right]; exact hnes' u' cs' hne' hku'
  · rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
    have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hvp).2.1
    rw [prodScmpExpectedScope_paired C C' ι' hvp hu]
    exact (hnes u cs hne hku).mono Finset.subset_union_left

private theorem sdiff_inter_eq_of_disjoint {A W X : Finset ι} (hd : Disjoint W X) :
    (A \ W) ∩ X = A ∩ X := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hA, _⟩, hX⟩; exact ⟨hA, hX⟩
  · rintro ⟨hA, hX⟩; exact ⟨⟨hA, Finset.disjoint_right.mp hd hX⟩, hX⟩

private theorem inter_eq_of_subset_inter_eq {A B X Y : Finset ι}
    (hXY : X ⊆ Y) (heq : A ∩ Y = B ∩ Y) : A ∩ X = B ∩ X := by
  ext i; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hA, hX⟩; exact ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_inter.mpr ⟨hA, hXY hX⟩)).1, hX⟩
  · rintro ⟨hB, hX⟩
    exact ⟨(Finset.mem_inter.mp (heq.symm ▸ Finset.mem_inter.mpr ⟨hB, hXY hX⟩)).1, hX⟩

private theorem flatMap_map_get {α β γ : Type*} (a : List α) (b : List β) (g : α → β → γ)
    (k : ℕ) (hk : k < (a.flatMap fun x ↦ b.map fun y ↦ g x y).length) :
    ∃ (ix : Fin a.length) (iy : Fin b.length),
      k = ix.1 * b.length + iy.1 ∧
      (a.flatMap fun x ↦ b.map fun y ↦ g x y)[k]? = some (g (a.get ix) (b.get iy)) := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map] at hk ⊢
    by_cases hlt : k < b.length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨k, hlt⟩, by simp, ?_⟩
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
    · have hle : b.length ≤ k := Nat.le_of_not_lt hlt
      have hk' : k - b.length < (xs.flatMap fun x ↦ b.map fun y ↦ g x y).length := by omega
      obtain ⟨ix, iy, hkeq, hget⟩ := ih (k - b.length) hk'
      refine ⟨ix.succ, iy, ?_, ?_⟩
      · simp only [Fin.val_succ, Nat.succ_mul]; omega
      · rw [List.getElem?_append_right (by simpa using hle)]
        simpa [List.length_map] using hget

/-! ## `(5.1)–(5.4)` Preservation of `X`-Determinism -/

/-- **`(5.1)` Aggregation preserves `X`-determinism** (`main.tex:1111-1119`):
if `C` is smooth, decomposable, and `X`-deterministic, and `Disjoint W X`, then
`C.aggCircuit W` is `X`-deterministic. -/
theorem aggCircuit_isXDeterministic [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    {W X : Finset ι} (hd : Disjoint W X) (hdet : C.IsXDeterministic X) :
    (C.aggCircuit W).IsXDeterministic X := by
  rw [isXDeterministic_iff] at hdet ⊢
  intro u cs hne hk
  cases hku : C.kind u with
  | input _ _ _ => obtain ⟨_, hki⟩ := C.aggCircuit_kind_input W hku; rw [hki] at hk; cases hk
  | prod _ _ =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hkp⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub; rw [hkp] at hk; cases hk
    · rw [C.aggCircuit_kind_prod_of_not_subset W hku hsub] at hk; cases hk
  | sum cs' hne' =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hks⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub; rw [hks] at hk; cases hk
    · rw [C.aggCircuit_kind_sum_of_not_subset W hku hsub] at hk; cases hk
      rcases hdet u cs hne hku with hdisj | hsupp
      · left
        rw [C.aggCircuit_scope W u]
        exact hdisj.mono_left Finset.sdiff_subset
      · right
        intro i j hij y₁ y₂ hagree hne1
        rw [C.aggCircuit_eval hsm hdec W, aggFn_eq_sum] at hne1 ⊢
        obtain ⟨w₁, _, hw₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
        refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
        apply hsupp i j hij (override y₁ w₁) (override y₂ w₂) _ hw₁
        intro k hk_mem
        have hkX : k ∈ X := (Finset.mem_inter.mp hk_mem).2
        have hkW : k ∉ W := Finset.disjoint_right.mp hd hkX
        have hk1 : k ∉ W ∩ C.scope (cs.get i) := fun h ↦ hkW (Finset.mem_inter.mp h).1
        have hk2 : k ∉ W ∩ C.scope (cs.get j) := fun h ↦ hkW (Finset.mem_inter.mp h).1
        rw [override_not_mem _ _ hk1, override_not_mem _ _ hk2]
        apply hagree k
        rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd]
        exact hk_mem

/-- **`(5.2)` Compatible product (`PROD-CMP`) preserves `X`-determinism** (`main.tex:1128-1137`):
if `C` and `C'` are compatible univariate circuits that are both `X`-deterministic for
`X ⊆ C.vars ∩ C'.vars`, then `C.prodCmpCircuit C'` is `X`-deterministic. -/
theorem prodCmpCircuit_isXDeterministic (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (hdet : C.IsXDeterministic X) (hdet' : C'.IsXDeterministic X) :
    (C.prodCmpCircuit C' hcmp huni huni').IsXDeterministic X := by
  set P := C.prodCmpCircuit C' hcmp huni huni'
  rw [isXDeterministic_iff] at hdet hdet' ⊢
  intro p csP hneP hk
  rcases C.prodCmpCircuit_kind_sum_cases C' hcmp huni huni' hk with
    ⟨u, cs, hne, hp, _, _⟩ | ⟨u', cs', hne', hp, _, _⟩ |
    ⟨u, u', cs, hne, cs', hne', hp, _, hku, hku', hmap⟩ |
    ⟨u, u', cs, hne, hp, _, hku, _, hmap⟩ |
    ⟨u, u', cs', hne', hp, _, _, hku', hmap⟩
  · left
    have hv := (prodCmpValid_left_iff C C' u).mp (hp ▸ p.2)
    rw [C.prodCmpCircuit_scope C' hcmp huni huni', hp, prodCmpExpectedScope_left]
    exact hv.2.mono_right hX
  · left
    have hv := (prodCmpValid_right_iff C C' u').mp (hp ▸ p.2)
    rw [C.prodCmpCircuit_scope C' hcmp huni huni', hp, prodCmpExpectedScope_right]
    exact hv.2.mono_right hX
  · have hv := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    have hscX : C.scope u ∩ X = C'.scope u' ∩ X := inter_eq_of_subset_inter_eq hX hv.2.2
    by_cases hdu : Disjoint (C.scope u) X
    · left
      have hdu' : Disjoint (C'.scope u') X :=
        Finset.disjoint_iff_inter_eq_empty.mpr
          (hscX.symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hdu))
      rw [C.prodCmpCircuit_scope C' hcmp huni huni', hp, prodCmpExpectedScope_pair]
      exact Finset.disjoint_union_left.mpr ⟨hdu, hdu'⟩
    · have hdu' : ¬Disjoint (C'.scope u') X := fun hd ↦ hdu
        (Finset.disjoint_iff_inter_eq_empty.mpr
          (hscX.trans (Finset.disjoint_iff_inter_eq_empty.mp hd)))
      have hsuppC := (hdet u cs hne hku).resolve_left hdu
      have hsuppC' := (hdet' u' cs' hne' hku').resolve_left hdu'
      right
      intro i j hij y₁ y₂ hagree hne1
      have hlen : csP.length = (cs.flatMap fun v ↦ cs'.map fun v' ↦ ProdCmpNode.pair v v').length :=
        by simpa using congrArg List.length hmap
      obtain ⟨ix, iy, hi_eq, hgi⟩ := flatMap_map_get cs cs' ProdCmpNode.pair i.1 (hlen ▸ i.2)
      obtain ⟨jx, jy, hj_eq, hgj⟩ := flatMap_map_get cs cs' ProdCmpNode.pair j.1 (hlen ▸ j.2)
      have hval_i : (csP.get i).1 = .pair (cs.get ix) (cs'.get iy) := by
        have hg := congrArg (fun l ↦ l[i.1]?) hmap
        rw [hgi] at hg
        have hi_lt : i.1 < csP.length := i.2
        simpa [hi_lt] using hg
      have hval_j : (csP.get j).1 = .pair (cs.get jx) (cs'.get jy) := by
        have hg := congrArg (fun l ↦ l[j.1]?) hmap
        rw [hgj] at hg
        have hj_lt : j.1 < csP.length := j.2
        simpa [hj_lt] using hg
      have hne_pair : ix ≠ jx ∨ iy ≠ jy := by
        by_contra h
        push Not at h
        apply hij
        exact Fin.ext (by rw [hi_eq, hj_eq, h.1, h.2])
      rcases hpi : csP.get i with ⟨qi, hvi⟩
      rcases hpj : csP.get j with ⟨qj, hvj⟩
      rw [hpi] at hval_i; dsimp only at hval_i; subst hval_i
      rw [hpj] at hval_j; dsimp only at hval_j; subst hval_j
      rw [C.prodCmpCircuit_eval C' hcmp huni huni', hpi, prodCmpExpectedEval_pair, prodFn_eq]
        at hne1
      rw [C.prodCmpCircuit_eval C' hcmp huni huni', prodCmpExpectedEval_pair, prodFn_eq]
      have hvi_p := (prodCmpValid_pair_iff C C' _ _).mp hvi
      have hsc_i : (C.scope (cs.get ix) ∪ C'.scope (cs'.get iy)) ∩ X = C.scope (cs.get ix) ∩ X := by
        rw [Finset.union_inter_distrib_right,
            ← inter_eq_of_subset_inter_eq hX hvi_p.2.2, Finset.union_idempotent]
      have hsc_i' : (C.scope (cs.get ix) ∪ C'.scope (cs'.get iy)) ∩ X =
          C'.scope (cs'.get iy) ∩ X := by
        rw [hsc_i, inter_eq_of_subset_inter_eq hX hvi_p.2.2]
      rcases hne_pair with hix | hiy
      · have h0 := hsuppC ix jx hix y₁ y₂ (fun k hk_mem ↦ hagree k (by
            rw [C.prodCmpCircuit_scope C' hcmp huni huni', hpi, prodCmpExpectedScope_pair, hsc_i]
            exact hk_mem)) (left_ne_zero_of_mul hne1)
        rw [h0, zero_mul]
      · have h0 := hsuppC' iy jy hiy y₁ y₂ (fun k hk_mem ↦ hagree k (by
            rw [C.prodCmpCircuit_scope C' hcmp huni huni', hpi, prodCmpExpectedScope_pair, hsc_i']
            exact hk_mem)) (right_ne_zero_of_mul hne1)
        rw [h0, mul_zero]
  · have hv := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    have hscX : C.scope u ∩ X = C'.scope u' ∩ X := inter_eq_of_subset_inter_eq hX hv.2.2
    by_cases hdu : Disjoint (C.scope u) X
    · left
      have hdu' : Disjoint (C'.scope u') X :=
        Finset.disjoint_iff_inter_eq_empty.mpr
          (hscX.symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hdu))
      rw [C.prodCmpCircuit_scope C' hcmp huni huni', hp, prodCmpExpectedScope_pair]
      exact Finset.disjoint_union_left.mpr ⟨hdu, hdu'⟩
    · have hsuppC := (hdet u cs hne hku).resolve_left hdu
      right
      intro i j hij y₁ y₂ hagree hne1
      have hlen : csP.length = cs.length := by simpa using congrArg List.length hmap
      have hval_k : ∀ k : Fin csP.length, (csP.get k).1 = .pair (cs.get (k.cast hlen)) u' := by
        intro k
        have hg := congrArg (fun l ↦ l[k.1]?) hmap
        have hk1 : k.1 < csP.length := k.2
        have hk2 : k.1 < cs.length := hlen ▸ k.2
        simpa [hk1, hk2] using hg
      have hval_i := hval_k i; have hval_j := hval_k j
      rcases hpi : csP.get i with ⟨qi, hvi⟩; rcases hpj : csP.get j with ⟨qj, hvj⟩
      rw [hpi] at hval_i; dsimp only at hval_i; subst hval_i
      rw [hpj] at hval_j; dsimp only at hval_j; subst hval_j
      rw [C.prodCmpCircuit_eval C' hcmp huni huni', hpi, prodCmpExpectedEval_pair, prodFn_eq]
        at hne1
      rw [C.prodCmpCircuit_eval C' hcmp huni huni', prodCmpExpectedEval_pair, prodFn_eq]
      have hvi_p := (prodCmpValid_pair_iff C C' _ _).mp hvi
      have hsc_i : (C.scope (cs.get (i.cast hlen)) ∪ C'.scope u') ∩ X =
          C.scope (cs.get (i.cast hlen)) ∩ X := by
        rw [Finset.union_inter_distrib_right,
            ← inter_eq_of_subset_inter_eq hX hvi_p.2.2, Finset.union_idempotent]
      have hij' : i.cast hlen ≠ j.cast hlen := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have h0 := hsuppC (i.cast hlen) (j.cast hlen) hij' y₁ y₂ (fun k hk_mem ↦ hagree k (by
          rw [C.prodCmpCircuit_scope C' hcmp huni huni', hpi, prodCmpExpectedScope_pair, hsc_i]
          exact hk_mem)) (left_ne_zero_of_mul hne1)
      rw [h0, zero_mul]
  · have hv := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    have hscX : C.scope u ∩ X = C'.scope u' ∩ X := inter_eq_of_subset_inter_eq hX hv.2.2
    by_cases hdu' : Disjoint (C'.scope u') X
    · left
      have hdu : Disjoint (C.scope u) X :=
        Finset.disjoint_iff_inter_eq_empty.mpr
          (hscX.trans (Finset.disjoint_iff_inter_eq_empty.mp hdu'))
      rw [C.prodCmpCircuit_scope C' hcmp huni huni', hp, prodCmpExpectedScope_pair]
      exact Finset.disjoint_union_left.mpr ⟨hdu, hdu'⟩
    · have hsuppC' := (hdet' u' cs' hne' hku').resolve_left hdu'
      right
      intro i j hij y₁ y₂ hagree hne1
      have hlen : csP.length = cs'.length := by simpa using congrArg List.length hmap
      have hval_k : ∀ k : Fin csP.length, (csP.get k).1 = .pair u (cs'.get (k.cast hlen)) := by
        intro k
        have hg := congrArg (fun l ↦ l[k.1]?) hmap
        have hk1 : k.1 < csP.length := k.2
        have hk2 : k.1 < cs'.length := hlen ▸ k.2
        simpa [hk1, hk2] using hg
      have hval_i := hval_k i; have hval_j := hval_k j
      rcases hpi : csP.get i with ⟨qi, hvi⟩; rcases hpj : csP.get j with ⟨qj, hvj⟩
      rw [hpi] at hval_i; dsimp only at hval_i; subst hval_i
      rw [hpj] at hval_j; dsimp only at hval_j; subst hval_j
      rw [C.prodCmpCircuit_eval C' hcmp huni huni', hpi, prodCmpExpectedEval_pair, prodFn_eq]
        at hne1
      rw [C.prodCmpCircuit_eval C' hcmp huni huni', prodCmpExpectedEval_pair, prodFn_eq]
      have hvi_p := (prodCmpValid_pair_iff C C' _ _).mp hvi
      have hsc_i' : (C.scope u ∪ C'.scope (cs'.get (i.cast hlen))) ∩ X =
          C'.scope (cs'.get (i.cast hlen)) ∩ X := by
        rw [Finset.union_inter_distrib_right,
            inter_eq_of_subset_inter_eq hX hvi_p.2.2, Finset.union_idempotent]
      have hij' : i.cast hlen ≠ j.cast hlen := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have h0 := hsuppC' (i.cast hlen) (j.cast hlen) hij' y₁ y₂ (fun k hk_mem ↦ hagree k (by
          rw [C.prodCmpCircuit_scope C' hcmp huni huni', hpi, prodCmpExpectedScope_pair, hsc_i']
          exact hk_mem)) (right_ne_zero_of_mul hne1)
      rw [h0, mul_zero]

/-- **`(5.3)` Support-compatible product (`PROD-SCMP`) preserves `X`-determinism**
(`main.tex:1140-1143`): if `C` and `C'` are support-compatible smooth circuits and `C` is
`X`-deterministic for `X ⊆ C.vars ∩ C'.vars`, then `C.prodScmpCircuit C'` is `X`-deterministic. -/
theorem prodScmpCircuit_isXDeterministic (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (hdet : C.IsXDeterministic X) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsXDeterministic X := by
  set P := C.prodScmpCircuit C' hsm hsm' ι'
  rw [isXDeterministic_iff] at hdet ⊢
  intro p csP hneP hk
  rcases C.prodScmpCircuit_kind_sum_cases C' hsm hsm' ι' hk with
    ⟨u, cs, hne, hp, _, _⟩ | ⟨u', cs', hne', hp, _, _⟩ |
    ⟨u, cs, hne, hp, hku, hmap⟩
  · left
    have hv := (prodScmpValid_left_iff C C' ι' u).mp (hp ▸ p.2)
    rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
    rw [C.prodScmpCircuit_scope C' hsm hsm' ι', prodScmpExpectedScope_left]
    exact hv.2.mono_right hX
  · left
    have hv := (prodScmpValid_right_iff C C' ι' u').mp (hp ▸ p.2)
    rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
    rw [C.prodScmpCircuit_scope C' hsm hsm' ι', prodScmpExpectedScope_right]
    exact hv.2.mono_right hX
  · have hu := ((prodScmpValid_paired_iff C C' ι' u).mp (hp ▸ p.2)).2.1
    have hscX : C.scope u ∩ X = C'.scope (ι'.equiv ⟨u, hu⟩).1 ∩ X :=
      inter_eq_of_subset_inter_eq hX (ι'.scope_eq ⟨u, hu⟩)
    by_cases hdu : Disjoint (C.scope u) X
    · left
      have hdu' : Disjoint (C'.scope (ι'.equiv ⟨u, hu⟩).1) X :=
        Finset.disjoint_iff_inter_eq_empty.mpr
          (hscX.symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hdu))
      rcases p with ⟨q, hval⟩; dsimp at hp; subst hp
      rw [C.prodScmpCircuit_scope C' hsm hsm' ι', prodScmpExpectedScope_paired C C' ι' hval hu]
      exact Finset.disjoint_union_left.mpr ⟨hdu, hdu'⟩
    · have hsuppC := (hdet u cs hne hku).resolve_left hdu
      right
      intro i j hij y₁ y₂ hagree hne1
      have hlen : csP.length = cs.length := by simpa using congrArg List.length hmap
      have hval_k : ∀ k : Fin csP.length, (csP.get k).1 = .paired (cs.get (k.cast hlen)) := by
        intro k
        have hg := congrArg (fun l ↦ l[k.1]?) hmap
        have hk1 : k.1 < csP.length := k.2
        have hk2 : k.1 < cs.length := hlen ▸ k.2
        simpa [hk1, hk2] using hg
      have hval_i := hval_k i; have hval_j := hval_k j
      rcases hpi : csP.get i with ⟨qi, hvi⟩; rcases hpj : csP.get j with ⟨qj, hvj⟩
      rw [hpi] at hval_i; dsimp only at hval_i; subst hval_i
      rw [hpj] at hval_j; dsimp only at hval_j; subst hval_j
      have hqi := ((prodScmpValid_paired_iff C C' ι' _).mp hvi).2.1
      have hqj := ((prodScmpValid_paired_iff C C' ι' _).mp hvj).2.1
      rw [C.prodScmpCircuit_eval C' hsm hsm' ι', hpi,
          prodScmpExpectedEval_paired C C' ι' hvi hqi, prodFn_eq] at hne1
      rw [C.prodScmpCircuit_eval C' hsm hsm' ι',
          prodScmpExpectedEval_paired C C' ι' hvj hqj, prodFn_eq]
      have hsc_i : (C.scope (cs.get (i.cast hlen)) ∪
            C'.scope (ι'.equiv ⟨cs.get (i.cast hlen), hqi⟩).1) ∩ X =
          C.scope (cs.get (i.cast hlen)) ∩ X := by
        rw [Finset.union_inter_distrib_right,
            ← inter_eq_of_subset_inter_eq hX (ι'.scope_eq ⟨cs.get (i.cast hlen), hqi⟩),
            Finset.union_idempotent]
      have hij' : i.cast hlen ≠ j.cast hlen := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have h0 := hsuppC (i.cast hlen) (j.cast hlen) hij' y₁ y₂ (fun k hk_mem ↦ hagree k (by
          rw [C.prodScmpCircuit_scope C' hsm hsm' ι', hpi,
              prodScmpExpectedScope_paired C C' ι' hvi hqi, hsc_i]
          exact hk_mem)) (left_ne_zero_of_mul hne1)
      rw [h0, zero_mul]

/-- **`(5.4)` Elementwise mapping preserves `X`-determinism** (`main.tex:1145-1148`):
if `τ 0 = 0`, `C` satisfies the mapping distributivity conditions for `τ`, and `C` is
`X`-deterministic, then `C.mapCircuit τ` is `X`-deterministic. -/
theorem mapCircuit_isXDeterministic {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) {τ : S → S'} (h0 : τ 0 = 0)
    (hsum : C.DistributesOverSums τ) (hprod : C.DistributesOverProds τ)
    {X : Finset ι} (hdet : C.IsXDeterministic X) :
    (C.mapCircuit τ).IsXDeterministic X := by
  rw [isXDeterministic_iff] at hdet ⊢
  intro u cs hne hk
  cases hku : C.kind u with
  | input _ _ _ => obtain ⟨_, hki⟩ := C.mapCircuit_kind_input τ hku; rw [hki] at hk; cases hk
  | prod _ _ => rw [C.mapCircuit_kind_prod τ hku] at hk; cases hk
  | sum cs' hne' =>
    rw [C.mapCircuit_kind_sum τ hku] at hk; cases hk
    rcases hdet u cs hne hku with hdisj | hsupp
    · exact Or.inl (by rwa [C.mapCircuit_scope τ])
    · right
      intro i j hij y₁ y₂ hagree hne1
      rw [C.mapCircuit_eval h0 hsum hprod] at hne1 ⊢
      have hne1' : C.eval (cs.get i) y₁ ≠ 0 := fun hz ↦ hne1 (by rw [hz, h0])
      have hagree' : ∀ k ∈ C.scope (cs.get i) ∩ X, y₁ k = y₂ k := by
        simpa only [C.mapCircuit_scope τ] using hagree
      rw [hsupp i j hij y₁ y₂ hagree' hne1', h0]

/-! ## `(5.5)–(5.8)` Preservation of `X`-Compatibility -/

/-- **`(5.5)` Aggregation preserves `X`-compatibility** (`main.tex:1152-1154`):
if `C` is `X`-compatible with `C_other` and `Disjoint W X`, then `C.aggCircuit W` is
`X`-compatible with `C_other`. -/
theorem aggCircuit_isXCompatible [∀ i, Fintype (Dom i)]
    {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C_other : AlgCircuit ι Dom S₀ N₀)
    {W X : Finset ι} (hd : Disjoint W X) (hcmp : C.IsXCompatible C_other X) :
    (C.aggCircuit W).IsXCompatible C_other X := by
  obtain ⟨hsm, hdec, hsmO, hdecO, hX, hsplit⟩ := (isXCompatible_iff C C_other X).mp hcmp
  rw [isXCompatible_iff]
  refine ⟨C.aggCircuit_isSmooth hsm W, C.aggCircuit_isDecomposable hdec W, hsmO, hdecO, ?_, ?_⟩
  · rw [C.aggCircuit_vars W]
    refine Finset.subset_inter ?_ (hX.trans Finset.inter_subset_right)
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hX hv)).1, Finset.disjoint_right.mp hd hv⟩
  · intro u l r hk hsp uO lO rO hkO hspO hsc
    cases hku : C.kind u with
    | input _ _ _ => obtain ⟨_, hki⟩ := C.aggCircuit_kind_input W hku; rw [hki] at hk; cases hk
    | sum _ _ =>
      by_cases hsub : C.scope u ⊆ W
      · obtain ⟨_, hks⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub; rw [hks] at hk; cases hk
      · rw [C.aggCircuit_kind_sum_of_not_subset W hku hsub] at hk; cases hk
    | prod l' r' =>
      by_cases hsub : C.scope u ⊆ W
      · obtain ⟨_, hkp⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub; rw [hkp] at hk; cases hk
      · rw [C.aggCircuit_kind_prod_of_not_subset W hku hsub] at hk; cases hk
        have hsp_p := (splits_iff (C.aggCircuit W) X l r).mp hsp
        rw [C.aggCircuit_scope W, C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd,
            sdiff_inter_eq_of_disjoint hd] at hsp_p ⊢
        rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd] at hsc
        exact hsplit u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc

private lemma prodScmpCircuit_isXCompatible_of_step
    {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hsm' : C'.IsSmooth) (hdec' : C'.IsDecomposable)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hsmO : C_other.IsSmooth) (hdecO : C_other.IsDecomposable)
    (hXsub : X ⊆ (C.vars ∪ C'.vars) ∩ C_other.vars)
    (hstep : ∀ (p pl pr : ProdScmpVNode C C' ι'),
      (C.prodScmpCircuit C' hsm hsm' ι').kind p = .prod pl pr →
      (prodScmpExpectedScope C C' ι' pl ∩ X).Nonempty ∧
        (prodScmpExpectedScope C C' ι' pr ∩ X).Nonempty →
      ∀ (uO lO rO : N₀), C_other.kind uO = .prod lO rO → C_other.Splits X lO rO →
      prodScmpExpectedScope C C' ι' p ∩ X = C_other.scope uO ∩ X →
      prodScmpExpectedScope C C' ι' pl ∩ X = C_other.scope lO ∩ X ∧
        prodScmpExpectedScope C C' ι' pr ∩ X = C_other.scope rO ∩ X) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsXCompatible C_other X := by
  set P := C.prodScmpCircuit C' hsm hsm' ι'
  rw [isXCompatible_iff]
  refine ⟨C.prodScmpCircuit_isSmooth C' hsm hsm' ι',
    C.prodScmpCircuit_isDecomposable C' hsm hdec hsm' hdec' ι', hsmO, hdecO, ?_, ?_⟩
  · rw [C.prodScmpCircuit_vars C' hsm hsm' ι']
    exact hXsub
  · intro p pl pr hk hsp uO lO rO hkO hspO hsc
    have hsp_p := (splits_iff P X pl pr).mp hsp
    rw [C.prodScmpCircuit_scope C' hsm hsm' ι'] at hsc
    rw [C.prodScmpCircuit_scope C' hsm hsm' ι',
        C.prodScmpCircuit_scope C' hsm hsm' ι'] at hsp_p ⊢
    exact hstep p pl pr hk hsp_p uO lO rO hkO hspO hsc

/-- **`(5.7a)` Support-compatible product (`PROD-SCMP`) preserves shared `X`-compatibility**
(`main.tex:1173`): if `C` and `C'` are support-compatible smooth decomposable circuits and `C`
is `X`-compatible with `C_other` for `X ⊆ C.vars ∩ C'.vars`, then `C.prodScmpCircuit C'` is
`X`-compatible with `C_other`. -/
theorem prodScmpCircuit_isXCompatible {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hsm' : C'.IsSmooth) (hdec' : C'.IsDecomposable)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (hCO : C.IsXCompatible C_other X) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsXCompatible C_other X := by
  obtain ⟨_, _, hsmO, hdecO, hXO, hcmpCO⟩ := (isXCompatible_iff C C_other X).mp hCO
  refine prodScmpCircuit_isXCompatible_of_step C C' C_other hsm hdec hsm' hdec' ι' hsmO hdecO
    (Finset.subset_inter (hX.trans (Finset.inter_subset_left.trans Finset.subset_union_left))
      (hXO.trans Finset.inter_subset_right)) fun p pl pr hk hsp_p uO lO rO hkO hspO hsc ↦ ?_
  · rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
      ⟨u, l, r, hp, _, hl, _⟩ | ⟨u', l', r', hp, _, hl, _⟩ |
      ⟨u, hu, l, r, l', r', hp, hku, hku', hcase⟩ |
      ⟨u, hu, l, r, l', r', hp, hku, hku', hcase⟩ | ⟨hp, hdisj, hl, _⟩
    · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
      have hv := (prodScmpValid_left_iff C C' ι' l).mp hvl
      rw [prodScmpExpectedScope_left] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hv.2.mono_right hX) hsp_p.1).elim
    · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
      have hv := (prodScmpValid_right_iff C C' ι' l').mp hvl
      rw [prodScmpExpectedScope_right] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hv.2.mono_right hX) hsp_p.1).elim
    · rcases hcase with ⟨hlne, hrne, hl, hr⟩ | ⟨hlne, hdr, hl, hr⟩ | ⟨hdl, hrne, hl, hr⟩
      · rcases p with ⟨_, hvp⟩; rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩
        dsimp at hp hl hr; subst hp hl hr
        obtain ⟨_, _, hk1, hl1, _, hr1, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        rw [hku'] at hk1; cases hk1
        have hu_u : (C.scope u ∪ C'.scope (ι'.equiv ⟨u, hu⟩).1) ∩ X = C.scope u ∩ X := by
          rw [Finset.union_inter_distrib_right,
              ← inter_eq_of_subset_inter_eq hX (ι'.scope_eq ⟨u, hu⟩), Finset.union_idempotent]
        have hl_u : (C.scope l ∪ C'.scope (ι'.equiv ⟨l, hlne⟩).1) ∩ X = C.scope l ∩ X := by
          rw [Finset.union_inter_distrib_right,
              ← inter_eq_of_subset_inter_eq hX (ι'.scope_eq ⟨l, hlne⟩), Finset.union_idempotent]
        have hr_u : (C.scope r ∪ C'.scope (ι'.equiv ⟨r, hrne⟩).1) ∩ X = C.scope r ∩ X := by
          rw [Finset.union_inter_distrib_right,
              ← inter_eq_of_subset_inter_eq hX (ι'.scope_eq ⟨r, hrne⟩), Finset.union_idempotent]
        rw [prodScmpExpectedScope_paired C C' ι' hvp hu, hu_u] at hsc
        rw [prodScmpExpectedScope_paired C C' ι' hvl hlne,
            prodScmpExpectedScope_paired C C' ι' hvr hrne, hl_u, hr_u] at hsp_p ⊢
        exact hcmpCO u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc
      · rcases pr with ⟨_, hvr⟩; dsimp at hr; subst hr
        obtain ⟨_, _, hk1, _, _, _, hr2⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        rw [hku'] at hk1; cases hk1
        have hdr' : Disjoint (C'.scope r') (C.vars ∩ C'.vars) :=
          disjoint_of_not_nonempty_inter fun h ↦ not_nonempty_inter_of_disjoint hdr (hr2 h).1
        have hndl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) :=
          fun hd ↦ not_nonempty_inter_of_disjoint hd hlne
        have hbr_sc := prodScmpExpectedScope_bridge_right C C' ι' hvr hu hku hku' hndl
        rw [hbr_sc] at hsp_p
        exact (not_nonempty_inter_of_disjoint
          ((Finset.disjoint_union_left.mpr ⟨hdr, hdr'⟩).mono_right hX) hsp_p.2).elim
      · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
        obtain ⟨_, _, hk1, _, hl2, _, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        rw [hku'] at hk1; cases hk1
        have hdl' : Disjoint (C'.scope l') (C.vars ∩ C'.vars) :=
          disjoint_of_not_nonempty_inter fun h ↦ not_nonempty_inter_of_disjoint hdl (hl2 h).1
        have hbr_sc := prodScmpExpectedScope_bridge_left C C' ι' hvl hu hku hku' hdl
        rw [hbr_sc] at hsp_p
        exact (not_nonempty_inter_of_disjoint
          ((Finset.disjoint_union_left.mpr ⟨hdl, hdl'⟩).mono_right hX) hsp_p.1).elim
    · rcases hcase with ⟨hdl, hl, _⟩ | ⟨_, hdr, hl, _⟩
      · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
        rw [prodScmpExpectedScope_left] at hsp_p
        exact (not_nonempty_inter_of_disjoint (hdl.mono_right hX) hsp_p.1).elim
      · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
        rw [prodScmpExpectedScope_left] at hsp_p
        exact (not_nonempty_inter_of_disjoint (hdr.mono_right hX) hsp_p.1).elim
    · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
      have hv := (prodScmpValid_left_iff C C' ι' C.root).mp hvl
      rw [prodScmpExpectedScope_left] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hv.2.mono_right hX) hsp_p.1).elim

/-- **`(5.7b)` Support-compatible product (`PROD-SCMP`) preserves right-only `X`-compatibility**:
if `C` has bounded scopes, `Disjoint X C.vars`, and `C'` is `X`-compatible with `C_other`, then
`C.prodScmpCircuit C'` is `X`-compatible with `C_other`. Used for Frontdoor causal inference
(`C_9 = prodScmpCircuit C_8 C_1` over `X ∪ Z` is `Z`-compatible with `C_10`). -/
theorem prodScmpCircuit_isXCompatible_right {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hsm' : C'.IsSmooth) (hdec' : C'.IsDecomposable)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hdXC : Disjoint X C.vars)
    (hC'O : C'.IsXCompatible C_other X) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsXCompatible C_other X := by
  obtain ⟨_, _, hsmO, hdecO, hXO, hcmpC'O⟩ := (isXCompatible_iff C' C_other X).mp hC'O
  have hdisjC : ∀ u : N, Disjoint (C.scope u) X := fun u ↦
    hdXC.symm.mono_left ((hasBoundedScopes_iff C).mp hb u)
  have hunion_eq : ∀ (u : N) (A : Finset ι), (C.scope u ∪ A) ∩ X = A ∩ X := fun u A ↦ by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hdisjC u),
        Finset.empty_union]
  refine prodScmpCircuit_isXCompatible_of_step C C' C_other hsm hdec hsm' hdec' ι' hsmO hdecO
    (Finset.subset_inter ((hXO.trans Finset.inter_subset_left).trans Finset.subset_union_right)
      (hXO.trans Finset.inter_subset_right)) fun p pl pr hk hsp_p uO lO rO hkO hspO hsc ↦ ?_
  · rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
      ⟨u, l, r, _, _, hl, _⟩ | ⟨u', l', r', hp, hku', hl, hr⟩ |
      ⟨u, hu, l, r, l', r', hp, hku, hku', hcase⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hcase⟩ | ⟨_, _, hl, _⟩
    · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
      rw [prodScmpExpectedScope_left] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hdisjC l) hsp_p.1).elim
    · rcases p with ⟨_, hvp⟩; rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩
      dsimp at hp hl hr; subst hp hl hr
      rw [prodScmpExpectedScope_right] at hsc
      rw [prodScmpExpectedScope_right, prodScmpExpectedScope_right] at hsp_p ⊢
      exact hcmpC'O u' l' r' hku' ((splits_iff C' X l' r').mpr hsp_p) uO lO rO hkO hspO hsc
    · rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
      obtain ⟨_, _, hk1, hl1, _, hr1, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
      rw [hku'] at hk1; cases hk1
      rw [prodScmpExpectedScope_paired C C' ι' hvp hu, hunion_eq] at hsc
      rcases hcase with ⟨hlne, hrne, hl, hr⟩ | ⟨hlne, _, hl, hr⟩ | ⟨hdl, hrne, hl, hr⟩
      · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
        obtain ⟨_, heql⟩ := hl1 hlne; obtain ⟨_, heqr⟩ := hr1 hrne
        rw [prodScmpExpectedScope_paired C C' ι' hvl hlne,
            prodScmpExpectedScope_paired C C' ι' hvr hrne, heql, heqr,
            hunion_eq, hunion_eq] at hsp_p ⊢
        exact hcmpC'O _ l' r' hku' ((splits_iff C' X l' r').mpr hsp_p) uO lO rO hkO hspO hsc
      · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
        obtain ⟨_, heql⟩ := hl1 hlne
        have hndl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) :=
          fun hd ↦ not_nonempty_inter_of_disjoint hd hlne
        have hbr := prodScmpExpectedScope_bridge_right C C' ι' hvr hu hku hku' hndl
        rw [prodScmpExpectedScope_paired C C' ι' hvl hlne, heql, hbr,
            hunion_eq, hunion_eq] at hsp_p ⊢
        exact hcmpC'O _ l' r' hku' ((splits_iff C' X l' r').mpr hsp_p) uO lO rO hkO hspO hsc
      · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
        obtain ⟨_, heqr⟩ := hr1 hrne
        have hbr := prodScmpExpectedScope_bridge_left C C' ι' hvl hu hku hku' hdl
        rw [hbr, prodScmpExpectedScope_paired C C' ι' hvr hrne, heqr,
            hunion_eq, hunion_eq] at hsp_p ⊢
        exact hcmpC'O _ l' r' hku' ((splits_iff C' X l' r').mpr hsp_p) uO lO rO hkO hspO hsc
    · rcases hcase with ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩
      · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
        rw [prodScmpExpectedScope_left] at hsp_p
        exact (not_nonempty_inter_of_disjoint (hdisjC _) hsp_p.1).elim
      · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
        rw [prodScmpExpectedScope_left] at hsp_p
        exact (not_nonempty_inter_of_disjoint (hdisjC _) hsp_p.1).elim
    · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
      rw [prodScmpExpectedScope_left] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hdisjC _) hsp_p.1).elim

/-- **`(5.7c)` Support-compatible product (`PROD-SCMP`) preserves left-only `X`-compatibility**:
symmetric counterpart to `(5.7b)` when `Disjoint X C'.vars` and `C'.HasBoundedScopes`. -/
theorem prodScmpCircuit_isXCompatible_left {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    (hsm' : C'.IsSmooth) (hdec' : C'.IsDecomposable) (hb' : C'.HasBoundedScopes)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hdXC' : Disjoint X C'.vars)
    (hCO : C.IsXCompatible C_other X) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsXCompatible C_other X := by
  obtain ⟨_, _, hsmO, hdecO, hXO, hcmpCO⟩ := (isXCompatible_iff C C_other X).mp hCO
  have hdisjC' : ∀ u' : N', Disjoint (C'.scope u') X := fun u' ↦
    hdXC'.symm.mono_left ((hasBoundedScopes_iff C').mp hb' u')
  have hunion_eq : ∀ (A : Finset ι) (u' : N'), (A ∪ C'.scope u') ∩ X = A ∩ X := fun A u' ↦ by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hdisjC' u'),
        Finset.union_empty]
  refine prodScmpCircuit_isXCompatible_of_step C C' C_other hsm hdec hsm' hdec' ι' hsmO hdecO
    (Finset.subset_inter ((hXO.trans Finset.inter_subset_left).trans Finset.subset_union_left)
      (hXO.trans Finset.inter_subset_right)) fun p pl pr hk hsp_p uO lO rO hkO hspO hsc ↦ ?_
  · rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
      ⟨u, l, r, hp, hku, hl, hr⟩ | ⟨u', l', r', _, _, hl, _⟩ |
      ⟨u, hu, l, r, l', r', hp, hku, hku', hcase⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hcase⟩ | ⟨_, _, _, hr⟩
    · rcases p with ⟨_, hvp⟩; rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩
      dsimp at hp hl hr; subst hp hl hr
      rw [prodScmpExpectedScope_left] at hsc
      rw [prodScmpExpectedScope_left, prodScmpExpectedScope_left] at hsp_p ⊢
      exact hcmpCO u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc
    · rcases pl with ⟨_, hvl⟩; dsimp at hl; subst hl
      rw [prodScmpExpectedScope_right] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hdisjC' l') hsp_p.1).elim
    · rcases p with ⟨_, hvp⟩; dsimp at hp; subst hp
      rw [prodScmpExpectedScope_paired C C' ι' hvp hu, hunion_eq] at hsc
      rcases hcase with ⟨hlne, hrne, hl, hr⟩ | ⟨hlne, _, hl, hr⟩ | ⟨hdl, hrne, hl, hr⟩
      · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
        rw [prodScmpExpectedScope_paired C C' ι' hvl hlne,
            prodScmpExpectedScope_paired C C' ι' hvr hrne, hunion_eq, hunion_eq] at hsp_p ⊢
        exact hcmpCO u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc
      · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
        have hndl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) :=
          fun hd ↦ not_nonempty_inter_of_disjoint hd hlne
        have hbr := prodScmpExpectedScope_bridge_right C C' ι' hvr hu hku hku' hndl
        rw [prodScmpExpectedScope_paired C C' ι' hvl hlne, hbr, hunion_eq, hunion_eq] at hsp_p ⊢
        exact hcmpCO u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc
      · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
        have hbr := prodScmpExpectedScope_bridge_left C C' ι' hvl hu hku hku' hdl
        rw [hbr, prodScmpExpectedScope_paired C C' ι' hvr hrne, hunion_eq, hunion_eq] at hsp_p ⊢
        exact hcmpCO u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc
    · rcases hcase with ⟨_, _, hr⟩ | ⟨_, _, _, hr⟩
      · rcases pr with ⟨_, hvr⟩; dsimp at hr; subst hr
        rw [prodScmpExpectedScope_right] at hsp_p
        exact (not_nonempty_inter_of_disjoint (hdisjC' _) hsp_p.2).elim
      · rcases pr with ⟨_, hvr⟩; dsimp at hr; subst hr
        rw [prodScmpExpectedScope_right] at hsp_p
        exact (not_nonempty_inter_of_disjoint (hdisjC' _) hsp_p.2).elim
    · rcases pr with ⟨_, hvr⟩; dsimp at hr; subst hr
      rw [prodScmpExpectedScope_right] at hsp_p
      exact (not_nonempty_inter_of_disjoint (hdisjC' _) hsp_p.2).elim

/-- **`(5.8)` Elementwise mapping preserves `X`-compatibility** (`main.tex:1175`):
since `mapCircuit` does not change node scopes or product structure, if `C` is `X`-compatible with
`C_other`, then `C.mapCircuit τ` is `X`-compatible with `C_other`. -/
theorem mapCircuit_isXCompatible {S' : Type*} [CommSemiring S']
    {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C_other : AlgCircuit ι Dom S₀ N₀) (τ : S → S')
    {X : Finset ι} (hcmp : C.IsXCompatible C_other X) :
    (C.mapCircuit τ).IsXCompatible C_other X := by
  obtain ⟨hsm, hdec, hsmO, hdecO, hX, hsplit⟩ := (isXCompatible_iff C C_other X).mp hcmp
  rw [isXCompatible_iff]
  refine ⟨C.mapCircuit_isSmooth hsm τ, C.mapCircuit_isDecomposable hdec τ, hsmO, hdecO, ?_, ?_⟩
  · simpa only [C.mapCircuit_vars τ] using hX
  · intro u l r hk hsp uO lO rO hkO hspO hsc
    cases hku : C.kind u with
    | input _ _ _ => obtain ⟨_, hki⟩ := C.mapCircuit_kind_input τ hku; rw [hki] at hk; cases hk
    | sum _ _ => rw [C.mapCircuit_kind_sum τ hku] at hk; cases hk
    | prod l' r' =>
      rw [C.mapCircuit_kind_prod τ hku] at hk; cases hk
      have hsp_p := (splits_iff (C.mapCircuit τ) X l r).mp hsp
      rw [C.mapCircuit_scope τ, C.mapCircuit_scope τ] at hsp_p ⊢
      rw [C.mapCircuit_scope τ] at hsc
      exact hsplit u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc

/-- `factorizedMul` preserves `X`-compatibility with any `C_other`. -/
theorem factorizedMul_isXCompatible {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C_other : AlgCircuit ι Dom S₀ N₀)
    (W : Finset ι) (ω : ∀ i, Dom i → S)
    {X : Finset ι} (hcmp : C.IsXCompatible C_other X) :
    (C.factorizedMul W ω).IsXCompatible C_other X := by
  obtain ⟨hsm, hdec, hsmO, hdecO, hX, hsplit⟩ := (isXCompatible_iff C C_other X).mp hcmp
  rw [isXCompatible_iff]
  refine ⟨C.factorizedMul_isSmooth hsm W ω, C.factorizedMul_isDecomposable hdec W ω,
    hsmO, hdecO, ?_, ?_⟩
  · simpa only [C.factorizedMul_vars W ω] using hX
  · intro u l r hk hsp uO lO rO hkO hspO hsc
    cases hku : C.kind u with
    | input _ _ _ =>
      obtain ⟨_, hki⟩ := C.factorizedMul_kind_input W ω hku; rw [hki] at hk; cases hk
    | sum _ _ => rw [C.factorizedMul_kind_sum W ω hku] at hk; cases hk
    | prod l' r' =>
      rw [C.factorizedMul_kind_prod W ω hku] at hk; cases hk
      have hsp_p := (splits_iff (C.factorizedMul W ω) X l r).mp hsp
      rw [C.factorizedMul_scope W ω, C.factorizedMul_scope W ω] at hsp_p ⊢
      rw [C.factorizedMul_scope W ω] at hsc
      exact hsplit u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc

/-! ## `(5.9)–(5.11)` Preservation of `X`-Support-Compatibility -/

/-- **`(5.9)` Aggregation preserves `X`-support-compatibility** (`main.tex:1185-1190`):
if `C_other` is `X`-support-compatible with `C` and `Disjoint W X`, then `C_other` is
`X`-support-compatible with `C.aggCircuit W`. -/
theorem aggCircuit_isXSupportCompatible [∀ i, Fintype (Dom i)]
    {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C_other : AlgCircuit ι Dom S₀ N₀)
    {W X : Finset ι} (hd : Disjoint W X) (h : C_other.IsXSupportCompatible C X) :
    C_other.IsXSupportCompatible (C.aggCircuit W) X := by
  obtain ⟨hsmO, hdecO, hsm, hdec, hX, ⟨ι'⟩⟩ := (isXSupportCompatible_iff ..).mp h
  have hnot_sub : ∀ u : N, (C.scope u ∩ X).Nonempty → ¬(C.scope u ⊆ W) := fun u hu hsub ↦ by
    obtain ⟨v, hv⟩ := hu
    exact Finset.disjoint_left.mp hd (hsub (Finset.mem_inter.mp hv).1) (Finset.mem_inter.mp hv).2
  let e : { u : N // (C.scope u ∩ X).Nonempty } ≃
      { u : N // ((C.aggCircuit W).scope u ∩ X).Nonempty } :=
    { toFun := fun ⟨u, hu⟩ ↦
        ⟨u, by rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd]; exact hu⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨u, by rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd] at hu; exact hu⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he_val : ∀ u, ((ι'.equiv.trans e) u).1 = (ι'.equiv u).1 := fun _ ↦ rfl
  rw [isXSupportCompatible_iff]
  refine ⟨hsmO, hdecO, C.aggCircuit_isSmooth hsm W, C.aggCircuit_isDecomposable hdec W, ?_, ⟨?_⟩⟩
  · rw [C.aggCircuit_vars W]
    refine Finset.subset_inter (hX.trans Finset.inter_subset_left) ?_
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hX hv)).2, Finset.disjoint_right.mp hd hv⟩
  · refine
      { equiv := ι'.equiv.trans e
        scope_eq := fun u ↦ by
          rw [he_val, C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd]
          exact ι'.scope_eq u
        root_eq := fun hr hr' ↦ by
          have hr'' : (C.scope C.root ∩ X).Nonempty := by
            rw [C.aggCircuit_root W, C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd] at hr'
            exact hr'
          have h1 := congrArg Subtype.val (ι'.root_eq hr hr'')
          apply Subtype.ext
          change ((ι'.equiv.trans e) ⟨C_other.root, hr⟩).1 = (C.aggCircuit W).root
          rw [he_val, C.aggCircuit_root W]
          exact h1
        map_input := fun u s fn dep hk ↦ by
          obtain ⟨s', fn', dep', hk'⟩ := ι'.map_input u s fn dep hk
          obtain ⟨d, hk''⟩ := C.aggCircuit_kind_input W hk'
          exact ⟨s' \ W, aggFn fn' (W ∩ s'), d, by rw [he_val]; exact hk''⟩
        map_prod := fun u l r hk ↦ by
          obtain ⟨l', r', hk', hl1, hl2, hr1, hr2⟩ := ι'.map_prod u l r hk
          have hns : ¬(C.scope (ι'.equiv u).1 ⊆ W) := hnot_sub _ (ι'.equiv u).2
          refine ⟨l', r', by rw [he_val]; exact C.aggCircuit_kind_prod_of_not_subset W hk' hns,
            ?_, ?_, ?_, ?_⟩
          · intro hl
            obtain ⟨hl', heq⟩ := hl1 hl
            refine ⟨by rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd]; exact hl',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hl'
            rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd] at hl'
            obtain ⟨hl, heq⟩ := hl2 hl'
            exact ⟨hl, Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hr
            obtain ⟨hr', heq⟩ := hr1 hr
            refine ⟨by rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd]; exact hr',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hr'
            rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd] at hr'
            obtain ⟨hr, heq⟩ := hr2 hr'
            exact ⟨hr, Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
        map_sum := fun u cs hne hk ↦ by
          obtain ⟨cs', hne', hlen, hk', hch, hdisj⟩ := ι'.map_sum u cs hne hk
          have hns : ¬(C.scope (ι'.equiv u).1 ⊆ W) := hnot_sub _ (ι'.equiv u).2
          refine ⟨cs', hne', hlen,
            by rw [he_val]; exact C.aggCircuit_kind_sum_of_not_subset W hk' hns, ?_, ?_⟩
          · intro i hi
            obtain ⟨hi', heq⟩ := hch i hi
            refine ⟨by rw [C.aggCircuit_scope W, sdiff_inter_eq_of_disjoint hd]; exact hi',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro i j hij y₁ y₂ hagree hne1
            rw [C.aggCircuit_eval hsm hdec W, aggFn_eq_sum]
            refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
            apply hdisj i j hij y₁ (override y₂ w₂) _ hne1
            intro k hk_mem
            have hkX : k ∈ X := (Finset.mem_inter.mp hk_mem).2
            have hkW : k ∉ W ∩ C.scope (cs'.get (j.cast hlen)) :=
              fun h ↦ Finset.disjoint_right.mp hd hkX (Finset.mem_inter.mp h).1
            rw [override_not_mem _ _ hkW]
            exact hagree k hk_mem }

/-- **`(5.10)` Support-compatible product (`PROD-SCMP`) preserves `X`-support-compatibility**
(`main.tex:1195-1199`): if `C` and `C'` are bounded-scope support-compatible circuits and
`C` is `X`-support-compatible with `C_other` for `X ⊆ C.vars ∩ C'.vars`, then
`C.prodScmpCircuit C'` is `X`-support-compatible with `C_other`. -/
theorem prodScmpCircuit_isXSupportCompatible {N₀ : Type*} [Fintype N₀]
    {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hsm' : C'.IsSmooth) (hdec' : C'.IsDecomposable) (hb' : C'.HasBoundedScopes)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (hCO : C.IsXSupportCompatible C_other X) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsXSupportCompatible C_other X := by
  obtain ⟨_, _, hsmO, hdecO, hXO, ⟨ιO⟩⟩ := (isXSupportCompatible_iff ..).mp hCO
  rw [isXSupportCompatible_iff]
  refine ⟨C.prodScmpCircuit_isSmooth C' hsm hsm' ι',
    C.prodScmpCircuit_isDecomposable C' hsm hdec hsm' hdec' ι', hsmO, hdecO, ?_,
    ⟨C.prodScmpXSupportIsoCompose C' C_other hsm hsm' hb hb' ι' hX ιO⟩⟩
  rw [C.prodScmpCircuit_vars C' hsm hsm' ι']
  exact Finset.subset_inter (hX.trans (Finset.inter_subset_left.trans Finset.subset_union_left))
    (hXO.trans Finset.inter_subset_right)

/-- **`(5.11)` Elementwise mapping preserves `X`-support-compatibility** (`main.tex:1203-1205`):
if `C_other` is `X`-support-compatible with `C`, `τ 0 = 0`, and `C` satisfies the mapping
distributivity conditions for `τ`, then `C_other` is `X`-support-compatible with
`C.mapCircuit τ`. -/
theorem mapCircuit_isXSupportCompatible {S' : Type*} [CommSemiring S']
    {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C_other : AlgCircuit ι Dom S₀ N₀)
    {τ : S → S'} (h0 : τ 0 = 0)
    (hsum : C.DistributesOverSums τ) (hprod : C.DistributesOverProds τ)
    {X : Finset ι} (h : C_other.IsXSupportCompatible C X) :
    C_other.IsXSupportCompatible (C.mapCircuit τ) X := by
  obtain ⟨hsmO, hdecO, hsm, hdec, hX, ⟨ι'⟩⟩ := (isXSupportCompatible_iff ..).mp h
  let e : { u : N // (C.scope u ∩ X).Nonempty } ≃
      { u : N // ((C.mapCircuit τ).scope u ∩ X).Nonempty } :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, by simpa only [C.mapCircuit_scope τ] using hu⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, by simpa only [C.mapCircuit_scope τ] using hu⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he_val : ∀ u, ((ι'.equiv.trans e) u).1 = (ι'.equiv u).1 := fun _ ↦ rfl
  rw [isXSupportCompatible_iff]
  refine ⟨hsmO, hdecO, C.mapCircuit_isSmooth hsm τ, C.mapCircuit_isDecomposable hdec τ, ?_, ⟨?_⟩⟩
  · simpa only [C.mapCircuit_vars τ] using hX
  · refine
      { equiv := ι'.equiv.trans e
        scope_eq := fun u ↦ by rw [he_val, C.mapCircuit_scope τ]; exact ι'.scope_eq u
        root_eq := fun hr hr' ↦ by
          have hr'' : (C.scope C.root ∩ X).Nonempty := by
            simpa only [C.mapCircuit_root τ, C.mapCircuit_scope τ] using hr'
          have h1 := congrArg Subtype.val (ι'.root_eq hr hr'')
          apply Subtype.ext
          change ((ι'.equiv.trans e) ⟨C_other.root, hr⟩).1 = (C.mapCircuit τ).root
          rw [he_val, C.mapCircuit_root τ]
          exact h1
        map_input := fun u s fn dep hk ↦ by
          obtain ⟨s', fn', dep', hk'⟩ := ι'.map_input u s fn dep hk
          obtain ⟨d, hk''⟩ := C.mapCircuit_kind_input τ hk'
          exact ⟨s', mapFn τ fn', d, by rw [he_val]; exact hk''⟩
        map_prod := fun u l r hk ↦ by
          obtain ⟨l', r', hk', hl1, hl2, hr1, hr2⟩ := ι'.map_prod u l r hk
          refine ⟨l', r', by rw [he_val]; exact C.mapCircuit_kind_prod τ hk', ?_, ?_, ?_, ?_⟩
          · intro hl
            obtain ⟨hl', heq⟩ := hl1 hl
            refine ⟨by simpa only [C.mapCircuit_scope τ] using hl',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hl'
            obtain ⟨hl, heq⟩ := hl2 (by simpa only [C.mapCircuit_scope τ] using hl')
            exact ⟨hl, Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hr
            obtain ⟨hr', heq⟩ := hr1 hr
            refine ⟨by simpa only [C.mapCircuit_scope τ] using hr',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hr'
            obtain ⟨hr, heq⟩ := hr2 (by simpa only [C.mapCircuit_scope τ] using hr')
            exact ⟨hr, Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
        map_sum := fun u cs hne hk ↦ by
          obtain ⟨cs', hne', hlen, hk', hch, hdisj⟩ := ι'.map_sum u cs hne hk
          refine ⟨cs', hne', hlen, by rw [he_val]; exact C.mapCircuit_kind_sum τ hk', ?_, ?_⟩
          · intro i hi
            obtain ⟨hi', heq⟩ := hch i hi
            refine ⟨by simpa only [C.mapCircuit_scope τ] using hi',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro i j hij y₁ y₂ hagree hne1
            rw [C.mapCircuit_eval h0 hsum hprod, hdisj i j hij y₁ y₂ hagree hne1, h0] }

/-! ## Theorem 5 (Unified Summary of Table 1 / Table 3) -/

/-- **Theorem 5 (Composability Conditions)** (`thm:maintain`, Table 1 / Table 3,
`main.tex:612-615`, `1087-1206`):
Summarizes all 11 property-preservation entries `(5.1)–(5.11)` for Aggregation, Compatible Product
(`PROD-CMP`), Support-Compatible Product (`PROD-SCMP`), and Elementwise Mapping. -/
theorem composability_conditions [∀ i, Fintype (Dom i)]
    {N₀ : Type*} [Fintype N₀] {S₀ S' : Type*} [CommSemiring S₀] [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀) :
    -- (5.1) Aggregation preserves X-Det
    (∀ W X, C.IsSmooth → C.IsDecomposable → Disjoint W X → C.IsXDeterministic X →
      (C.aggCircuit W).IsXDeterministic X) ∧
    -- (5.2) PROD-CMP preserves X-Det
    (∀ (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) X,
      X ⊆ C.vars ∩ C'.vars → C.IsXDeterministic X → C'.IsXDeterministic X →
      (C.prodCmpCircuit C' hcmp huni huni').IsXDeterministic X) ∧
    -- (5.3) PROD-SCMP preserves X-Det
    (∀ (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) X,
      X ⊆ C.vars ∩ C'.vars → C.IsXDeterministic X →
      (C.prodScmpCircuit C' hsm hsm' ι').IsXDeterministic X) ∧
    -- (5.4) Mapping preserves X-Det
    (∀ (τ : S → S') X, τ 0 = 0 → C.DistributesOverSums τ → C.DistributesOverProds τ →
      C.IsXDeterministic X → (C.mapCircuit τ).IsXDeterministic X) ∧
    -- (5.5) Aggregation preserves X-Cmp
    (∀ W X, Disjoint W X → C.IsXCompatible C_other X →
      (C.aggCircuit W).IsXCompatible C_other X) ∧
    -- (5.6) PROD-CMP preserves X-Cmp
    (∀ (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) X,
      X ⊆ C.vars ∩ C'.vars → C.IsXCompatible C_other X → C'.IsXCompatible C_other X →
      (C.prodCmpCircuit C' hcmp huni huni').IsXCompatible C_other X) ∧
    -- (5.7) PROD-SCMP preserves X-Cmp
    (∀ (hsm : C.IsSmooth) (_ : C.IsDecomposable) (hsm' : C'.IsSmooth) (_ : C'.IsDecomposable)
      (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) X,
      X ⊆ C.vars ∩ C'.vars → C.IsXCompatible C_other X →
      (C.prodScmpCircuit C' hsm hsm' ι').IsXCompatible C_other X) ∧
    -- (5.8) Mapping preserves X-Cmp
    (∀ (τ : S → S') X, C.IsXCompatible C_other X → (C.mapCircuit τ).IsXCompatible C_other X) ∧
    -- (5.9) Aggregation preserves X-SCmp
    (∀ W X, Disjoint W X → C_other.IsXSupportCompatible C X →
      C_other.IsXSupportCompatible (C.aggCircuit W) X) ∧
    -- (5.10) PROD-SCMP preserves X-SCmp
    (∀ (hsm : C.IsSmooth) (_ : C.IsDecomposable) (_ : C.HasBoundedScopes)
      (hsm' : C'.IsSmooth) (_ : C'.IsDecomposable) (_ : C'.HasBoundedScopes)
      (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) X,
      X ⊆ C.vars ∩ C'.vars → C.IsXSupportCompatible C_other X →
      (C.prodScmpCircuit C' hsm hsm' ι').IsXSupportCompatible C_other X) ∧
    -- (5.11) Mapping preserves X-SCmp
    (∀ (τ : S → S') X, τ 0 = 0 → C.DistributesOverSums τ → C.DistributesOverProds τ →
      C_other.IsXSupportCompatible C X → C_other.IsXSupportCompatible (C.mapCircuit τ) X) :=
  ⟨fun _ _ hsm hdec hd hdet ↦ C.aggCircuit_isXDeterministic hsm hdec hd hdet,
   fun hcmp huni huni' _ hX hdet hdet' ↦
     C.prodCmpCircuit_isXDeterministic C' hcmp huni huni' hX hdet hdet',
   fun hsm hsm' ι' _ hX hdet ↦ C.prodScmpCircuit_isXDeterministic C' hsm hsm' ι' hX hdet,
   fun _ _ h0 hsum hprod hdet ↦ C.mapCircuit_isXDeterministic h0 hsum hprod hdet,
   fun _ _ hd hcmp ↦ C.aggCircuit_isXCompatible C_other hd hcmp,
   fun hcmp huni huni' _ hX hCO hC'O ↦
     C.prodCmpCircuit_isXCompatible C' C_other hcmp huni huni' hX hCO hC'O,
   fun hsm hdec hsm' hdec' ι' _ hX hCO ↦
     C.prodScmpCircuit_isXCompatible C' C_other hsm hdec hsm' hdec' ι' hX hCO,
   fun τ _ hcmp ↦ C.mapCircuit_isXCompatible C_other τ hcmp,
   fun _ _ hd hscmp ↦ C.aggCircuit_isXSupportCompatible C_other hd hscmp,
   fun hsm hdec hb hsm' hdec' hb' ι' _ hX hCO ↦
     C.prodScmpCircuit_isXSupportCompatible C' C_other hsm hdec hb hsm' hdec' hb' ι' hX hCO,
   fun _ _ h0 hsum hprod hscmp ↦ C.mapCircuit_isXSupportCompatible C_other h0 hsum hprod hscmp⟩

/-! ## Example 4 (Counterexample to `(5.6)` for Full Compatibility) -/

private def ex4Tree (a b c : Fin 4) : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 5) where
  kind
    | ⟨0, _⟩ => .input {a} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    | ⟨1, _⟩ => .input {b} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    | ⟨2, _⟩ => .input {c} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    | ⟨3, _⟩ => .prod ⟨1, by omega⟩ ⟨2, by omega⟩
    | ⟨4, _⟩ => .prod ⟨0, by omega⟩ ⟨3, by omega⟩
  rank u := u.1
  root := ⟨4, by omega⟩
  sum_lt u _ _ _ hk _ := by rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 | 3 | 4 => cases hk
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 => cases hk
    | 3 | 4 => cases hk; exact ⟨by simp, by simp⟩

private def ex4Other : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 5) where
  kind
    | ⟨0, _⟩ => .input {2} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    | ⟨1, _⟩ => .input {3} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    | ⟨2, _⟩ => .input {1} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    | ⟨3, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
    | ⟨4, _⟩ => .prod ⟨3, by omega⟩ ⟨2, by omega⟩
  rank u := u.1
  root := ⟨4, by omega⟩
  sum_lt u _ _ _ hk _ := by rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 | 3 | 4 => cases hk
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 => cases hk
    | 3 | 4 => cases hk; exact ⟨by simp, by simp⟩

/-- **Example 4 (Counterexample to `(5.6)` for Compatibility)** (`ex:counter_compatibility`,
`main.tex:1168-1170`):
Take variables `{0, 1, 2, 3}` (playing the roles of `A, B, C, D`):
* `C₁` over `{0, 1, 2}` has decomposition `0 × (2 × 1)`,
* `C₂` over `{0, 1, 3}` has decomposition `0 × (3 × 1)`,
* `C_other` over `{1, 2, 3}` has decomposition `(2 × 3) × 1`.
All three circuits are reachable, smooth, structured decomposable, and univariate; `C₁` and `C₂`
are compatible with each other (over `{0, 1}`) and each is compatible with `C_other` (over `{1, 2}`
and `{1, 3}` respectively). Yet `P = prodCmpCircuit C₁ C₂` decomposes `{1, 2, 3}` as `2 × (3 × 1)`
rather than `(2 × 3) × 1`, so `P` is **not** compatible with `C_other` over `{1, 2, 3}`. -/
theorem example_counter_compatibility :
    ∃ (C₁ C₂ C_other : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 5))
      (hcmp : C₁.IsCompatible C₂) (huni₁ : C₁.IsUnivariate) (huni₂ : C₂.IsUnivariate),
      C₁.IsReachable ∧ C₂.IsReachable ∧ C_other.IsReachable ∧
      C₁.IsStructuredDecomposable ∧ C₂.IsStructuredDecomposable ∧
      C_other.IsStructuredDecomposable ∧
      C₁.IsCompatible C_other ∧ C₂.IsCompatible C_other ∧
      ¬(C₁.prodCmpCircuit C₂ hcmp huni₁ huni₂).IsCompatible C_other := by
  let C₁ := ex4Tree 0 2 1
  let C₂ := ex4Tree 0 3 1
  let C_other := ex4Other
  have hmk_sc : ∀ a b c,
      (ex4Tree a b c).scope ⟨0, by omega⟩ = {a} ∧
      (ex4Tree a b c).scope ⟨1, by omega⟩ = {b} ∧
      (ex4Tree a b c).scope ⟨2, by omega⟩ = {c} ∧
      (ex4Tree a b c).scope ⟨3, by omega⟩ = {b, c} ∧
      (ex4Tree a b c).scope ⟨4, by omega⟩ = {a, b, c} ∧
      (ex4Tree a b c).vars = {a, b, c} := fun a b c ↦ by
    have h0 : (ex4Tree a b c).scope ⟨0, by omega⟩ = {a} :=
      (ex4Tree a b c).scope_input (u := ⟨0, by omega⟩) rfl
    have h1 : (ex4Tree a b c).scope ⟨1, by omega⟩ = {b} :=
      (ex4Tree a b c).scope_input (u := ⟨1, by omega⟩) rfl
    have h2 : (ex4Tree a b c).scope ⟨2, by omega⟩ = {c} :=
      (ex4Tree a b c).scope_input (u := ⟨2, by omega⟩) rfl
    have h3 : (ex4Tree a b c).scope ⟨3, by omega⟩ = {b, c} := by
      rw [(ex4Tree a b c).scope_prod (u := ⟨3, by omega⟩) (l := ⟨1, by omega⟩) (r := ⟨2, by omega⟩)
          rfl, h1, h2]
      ext x; simp
    have h4 : (ex4Tree a b c).scope ⟨4, by omega⟩ = {a, b, c} := by
      rw [(ex4Tree a b c).scope_prod (u := ⟨4, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨3, by omega⟩)
          rfl, h0, h3]
      ext x; simp [or_left_comm]
    exact ⟨h0, h1, h2, h3, h4, by rw [vars_eq]; exact h4⟩
  obtain ⟨hs10, hs11, hs12, hs13, hs14, hv1⟩ := hmk_sc 0 2 1
  obtain ⟨hs20, hs21, hs22, hs23, hs24, hv2⟩ := hmk_sc 0 3 1
  have hsO0 : C_other.scope ⟨0, by omega⟩ = {2} := C_other.scope_input (u := ⟨0, by omega⟩) rfl
  have hsO1 : C_other.scope ⟨1, by omega⟩ = {3} := C_other.scope_input (u := ⟨1, by omega⟩) rfl
  have hsO2 : C_other.scope ⟨2, by omega⟩ = {1} := C_other.scope_input (u := ⟨2, by omega⟩) rfl
  have hsO3 : C_other.scope ⟨3, by omega⟩ = {2, 3} := by
    rw [C_other.scope_prod (u := ⟨3, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl,
        hsO0, hsO1]
    ext x; simp
  have hsO4 : C_other.scope ⟨4, by omega⟩ = {2, 3, 1} := by
    rw [C_other.scope_prod (u := ⟨4, by omega⟩) (l := ⟨3, by omega⟩) (r := ⟨2, by omega⟩) rfl,
        hsO3, hsO2]
    ext x; simp [or_comm, or_left_comm]
  have hvO : C_other.vars = {2, 3, 1} := by rw [vars_eq]; exact hsO4
  have hprod_mk : ∀ a b c v x y, (ex4Tree a b c).kind v = .prod x y →
      (v = ⟨3, by omega⟩ ∧ x = ⟨1, by omega⟩ ∧ y = ⟨2, by omega⟩) ∨
      (v = ⟨4, by omega⟩ ∧ x = ⟨0, by omega⟩ ∧ y = ⟨3, by omega⟩) := fun a b c v x y hkv ↦ by
    rcases v with ⟨v, hv'⟩
    match v with
    | 0 | 1 | 2 => cases hkv
    | 3 => cases hkv; exact Or.inl ⟨rfl, rfl, rfl⟩
    | 4 => cases hkv; exact Or.inr ⟨rfl, rfl, rfl⟩
  have hprodO : ∀ v x y, C_other.kind v = .prod x y →
      (v = ⟨3, by omega⟩ ∧ x = ⟨0, by omega⟩ ∧ y = ⟨1, by omega⟩) ∨
      (v = ⟨4, by omega⟩ ∧ x = ⟨3, by omega⟩ ∧ y = ⟨2, by omega⟩) := fun v x y hkv ↦ by
    rcases v with ⟨v, hv'⟩
    match v with
    | 0 | 1 | 2 => cases hkv
    | 3 => cases hkv; exact Or.inl ⟨rfl, rfl, rfl⟩
    | 4 => cases hkv; exact Or.inr ⟨rfl, rfl, rfl⟩
  have hsm_mk : ∀ a b c, (ex4Tree a b c).IsSmooth := fun a b c ↦
    (isSmooth_iff _).mpr fun u _ _ hk ↦ by
      rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 | 3 | 4 => cases hk
  have hsm1 : C₁.IsSmooth := hsm_mk 0 2 1
  have hsm2 : C₂.IsSmooth := hsm_mk 0 3 1
  have hsmO : C_other.IsSmooth := (isSmooth_iff C_other).mpr fun u _ _ hk ↦ by
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 | 3 | 4 => cases hk
  have hdec1 : C₁.IsDecomposable := (isDecomposable_iff C₁).mpr fun u l r hk ↦ by
    rcases hprod_mk 0 2 1 u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hs11, hs12]; decide
    · rw [hs10, hs13]; decide
  have hdec2 : C₂.IsDecomposable := (isDecomposable_iff C₂).mpr fun u l r hk ↦ by
    rcases hprod_mk 0 3 1 u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hs21, hs22]; decide
    · rw [hs20, hs23]; decide
  have hdecO : C_other.IsDecomposable := (isDecomposable_iff C_other).mpr fun u l r hk ↦ by
    rcases hprodO u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hsO0, hsO1]; decide
    · rw [hsO3, hsO2]; decide
  have huni_mk : ∀ a b c, (ex4Tree a b c).IsUnivariate := fun a b c ↦
    (isUnivariate_iff _).mpr fun u _ _ _ hk ↦ by
      rcases u with ⟨u, hu⟩
      match u with
      | 0 | 1 | 2 => cases hk; simp
      | 3 | 4 => cases hk
  have huni1 : C₁.IsUnivariate := huni_mk 0 2 1
  have huni2 : C₂.IsUnivariate := huni_mk 0 3 1
  have hcmp12 : C₁.IsCompatible C₂ := by
    rw [isCompatible_iff, isXCompatible_iff]
    refine ⟨hsm1, hdec1, hsm2, hdec2, Finset.Subset.rfl, ?_⟩
    intro u l r hk hsp u' l' r' hk' hsp' _
    rcases hprod_mk 0 2 1 u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hprod_mk 0 3 1 u' l' r' hk' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exfalso; have h := ((splits_iff ..).mp hsp).1; rw [hs11, hv1, hv2] at h; revert h; decide
    · exfalso; have h := ((splits_iff ..).mp hsp).1; rw [hs11, hv1, hv2] at h; revert h; decide
    · exfalso; have h := ((splits_iff ..).mp hsp').1; rw [hs21, hv1, hv2] at h; revert h; decide
    · rw [hs10, hs13, hs20, hs23, hv1, hv2]; exact ⟨by decide, by decide⟩
  have hcmp1O : C₁.IsCompatible C_other := by
    rw [isCompatible_iff, isXCompatible_iff]
    refine ⟨hsm1, hdec1, hsmO, hdecO, Finset.Subset.rfl, ?_⟩
    intro u l r hk hsp u' l' r' hk' hsp' _
    rcases hprod_mk 0 2 1 u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hprodO u' l' r' hk' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exfalso; have h := ((splits_iff ..).mp hsp').2; rw [hsO1, hv1, hvO] at h; revert h; decide
    · rw [hs11, hs12, hsO3, hsO2, hv1, hvO]; exact ⟨by decide, by decide⟩
    · exfalso; have h := ((splits_iff ..).mp hsp).1; rw [hs10, hv1, hvO] at h; revert h; decide
    · exfalso; have h := ((splits_iff ..).mp hsp).1; rw [hs10, hv1, hvO] at h; revert h; decide
  have hcmp2O : C₂.IsCompatible C_other := by
    rw [isCompatible_iff, isXCompatible_iff]
    refine ⟨hsm2, hdec2, hsmO, hdecO, Finset.Subset.rfl, ?_⟩
    intro u l r hk hsp u' l' r' hk' hsp' _
    rcases hprod_mk 0 3 1 u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hprodO u' l' r' hk' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exfalso; have h := ((splits_iff ..).mp hsp').1; rw [hsO0, hv2, hvO] at h; revert h; decide
    · rw [hs21, hs22, hsO3, hsO2, hv2, hvO]; exact ⟨by decide, by decide⟩
    · exfalso; have h := ((splits_iff ..).mp hsp).1; rw [hs20, hv2, hvO] at h; revert h; decide
    · exfalso; have h := ((splits_iff ..).mp hsp).1; rw [hs20, hv2, hvO] at h; revert h; decide
  have hreach_mk : ∀ a b c, (ex4Tree a b c).IsReachable := fun a b c ↦ by
    rw [isReachable_iff]; intro u
    have r4 : (ex4Tree a b c).Reachable ⟨4, by omega⟩ := Reachable.root
    have r3 : (ex4Tree a b c).Reachable ⟨3, by omega⟩ := Reachable.prod_right r4 rfl
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.prod_left r4 rfl
    | 1 => exact Reachable.prod_left r3 rfl
    | 2 => exact Reachable.prod_right r3 rfl
    | 3 => exact r3
    | 4 => exact r4
  have hreachO : C_other.IsReachable := by
    rw [isReachable_iff]; intro u
    have r4 : C_other.Reachable ⟨4, by omega⟩ := Reachable.root
    have r3 : C_other.Reachable ⟨3, by omega⟩ := Reachable.prod_left r4 rfl
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.prod_left r3 rfl
    | 1 => exact Reachable.prod_right r3 rfl
    | 2 => exact Reachable.prod_right r4 rfl
    | 3 => exact r3
    | 4 => exact r4
  have hsd_mk : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (ex4Tree a b c).IsSmooth → (ex4Tree a b c).IsDecomposable →
      (ex4Tree a b c).IsStructuredDecomposable := fun a b c hab hac hbc hsm hdec ↦ by
    obtain ⟨_, _, _, hs3, hs4, hv⟩ := hmk_sc a b c
    rw [isStructuredDecomposable_iff, isCompatible_iff, isXCompatible_iff]
    refine ⟨hsm, hdec, hsm, hdec, Finset.Subset.rfl, ?_⟩
    intro u l r hk _ u' l' r' hk' _ hsc
    rw [Finset.inter_self] at hsc
    rcases hprod_mk a b c u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hprod_mk a b c u' l' r' hk' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exfalso
      have ha : a ∈ (ex4Tree a b c).scope ⟨4, by omega⟩ ∩ (ex4Tree a b c).vars := by
        rw [hs4, hv]; simp
      rw [← hsc, hs3, hv] at ha; simp [hab, hac] at ha
    · exfalso
      have ha : a ∈ (ex4Tree a b c).scope ⟨4, by omega⟩ ∩ (ex4Tree a b c).vars := by
        rw [hs4, hv]; simp
      rw [hsc, hs3, hv] at ha; simp [hab, hac] at ha
    · exact ⟨rfl, rfl⟩
  have hsd1 : C₁.IsStructuredDecomposable :=
    hsd_mk 0 2 1 (by decide) (by decide) (by decide) hsm1 hdec1
  have hsd2 : C₂.IsStructuredDecomposable :=
    hsd_mk 0 3 1 (by decide) (by decide) (by decide) hsm2 hdec2
  have hsdO : C_other.IsStructuredDecomposable := by
    rw [isStructuredDecomposable_iff, isCompatible_iff, isXCompatible_iff]
    refine ⟨hsmO, hdecO, hsmO, hdecO, Finset.Subset.rfl, ?_⟩
    intro u l r hk _ u' l' r' hk' _ hsc
    rw [Finset.inter_self] at hsc
    rcases hprodO u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hprodO u' l' r' hk' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [hsO3, hsO4, hvO] at hsc; exfalso; revert hsc; decide
    · rw [hsO4, hsO3, hvO] at hsc; exfalso; revert hsc; decide
    · exact ⟨rfl, rfl⟩
  refine ⟨C₁, C₂, C_other, hcmp12, huni1, huni2, hreach_mk 0 2 1, hreach_mk 0 3 1, hreachO,
    hsd1, hsd2, hsdO, hcmp1O, hcmp2O, ?_⟩
  intro hPcmp
  set P := C₁.prodCmpCircuit C₂ hcmp12 huni1 huni2
  have hvP : P.vars = {0, 1, 2, 3} := by
    rw [C₁.prodCmpCircuit_vars C₂ hcmp12 huni1 huni2, hv1, hv2]; decide
  have hval33 : ProdCmpValid C₁ C₂ (.pair ⟨3, by omega⟩ ⟨3, by omega⟩) := by
    rw [prodCmpValid_pair_iff, hs13, hs23, hv1, hv2]
    exact ⟨by decide, by decide, by decide⟩
  have hndisj : ¬Disjoint (C₁.scope ⟨3, by omega⟩) (C₂.scope ⟨3, by omega⟩) := by
    rw [hs13, hs23]; decide
  have hnsum' : ∀ cs' hne', C₂.kind ⟨3, by omega⟩ ≠ .sum cs' hne' := fun _ _ h ↦ by cases h
  have hdl : Disjoint (C₁.scope ⟨1, by omega⟩) (C₁.vars ∩ C₂.vars) := by
    rw [hs11, hv1, hv2]; decide
  obtain ⟨hvl, hvr, hk33⟩ := C₁.prodCmpCircuit_kind_pair_peel_l C₂ hcmp12 huni1 huni2
    (hval := hval33) hndisj rfl hnsum' hdl
  have hspP : P.Splits (P.vars ∩ C_other.vars)
      ⟨.left ⟨1, by omega⟩, hvl⟩ ⟨.pair ⟨2, by omega⟩ ⟨3, by omega⟩, hvr⟩ := by
    rw [splits_iff, C₁.prodCmpCircuit_scope, C₁.prodCmpCircuit_scope,
        prodCmpExpectedScope_left, prodCmpExpectedScope_pair, hs11, hs12, hs23, hvP, hvO]
    exact ⟨by decide, by decide⟩
  have hspO : C_other.Splits (P.vars ∩ C_other.vars) ⟨3, by omega⟩ ⟨2, by omega⟩ := by
    rw [splits_iff, hsO3, hsO2, hvP, hvO]
    exact ⟨by decide, by decide⟩
  have hsc_eq : P.scope ⟨.pair ⟨3, by omega⟩ ⟨3, by omega⟩, hval33⟩ ∩ (P.vars ∩ C_other.vars) =
      C_other.scope ⟨4, by omega⟩ ∩ (P.vars ∩ C_other.vars) := by
    rw [C₁.prodCmpCircuit_scope, prodCmpExpectedScope_pair, hs13, hs23, hsO4, hvP, hvO]
    decide
  have hmatch := ((isXCompatible_iff ..).mp ((isCompatible_iff ..).mp hPcmp)).2.2.2.2.2
    ⟨.pair ⟨3, by omega⟩ ⟨3, by omega⟩, hval33⟩
    ⟨.left ⟨1, by omega⟩, hvl⟩ ⟨.pair ⟨2, by omega⟩ ⟨3, by omega⟩, hvr⟩ hk33 hspP
    ⟨4, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ rfl hspO hsc_eq
  have h1 := hmatch.1
  rw [C₁.prodCmpCircuit_scope, prodCmpExpectedScope_left, hs11, hsO3, hvP, hvO] at h1
  revert h1; decide

end AlgCircuit

end Papers.arxiv_2412_05481
