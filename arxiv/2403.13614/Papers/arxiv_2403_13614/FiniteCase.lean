module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Victoria Gould, Nik Ruškuc,
   Dandan Yang, "Graph products of residually finite monoids are residually finite",
   arXiv:2403.13614, https://arxiv.org/abs/2403.13614, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.07.057. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Separability.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2403_13614.BlockLengthMul

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Residual Finiteness of Finite Graph Products of Finite Monoids

This module formalizes Section 4 of Cho, Gould, Ruškuc, and Yang (`arXiv:2403.13614`): right
monoid actions and representations into full transformation monoids, the bounded-block-length
subset `F_k = {g ∈ MonoidGraphProduct Γ M | blockLength Γ g ≤ k}`, the truncated right action of
each vertex monoid `M v` on `F_k`, commutation of vertex actions along edges of `Γ`, the induced
homomorphism `MonoidGraphProduct Γ M →* (Function.End F_k)ᵐᵒᵖ`, and the residual finiteness of
graph products of finite monoids over finite graphs, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_13614.RightMonoidAction`,
  `Papers.arxiv_2403_13614.RightMonoidAction.toEndMulOppositeHom`,
  `Papers.arxiv_2403_13614.RightMonoidAction.equivEndMulOppositeHom`.
- `Papers.arxiv_2403_13614.BoundedBlockLength`,
  `Papers.arxiv_2403_13614.instNonemptyBoundedBlockLength`,
  `Papers.arxiv_2403_13614.instFiniteBoundedBlockLength`.
- `Papers.arxiv_2403_13614.vertexBlockAct`,
  `Papers.arxiv_2403_13614.vertexBlockRightAction`,
  `Papers.arxiv_2403_13614.vertexBlockHom`.
- `Papers.arxiv_2403_13614.vertexBlockAct_comm_of_adj`.
- `Papers.arxiv_2403_13614.graphProductBlockHom`,
  `Papers.arxiv_2403_13614.graphProductBlockRightAction`.
- `Papers.arxiv_2403_13614.isResiduallyFinite_monoidGraphProduct_of_finite`.

## Source correspondence

- `main.tex`, Section 4 (`The finite case`, Definition 4.1 –
  Proposition 4.5):
  - `\label{defn:monoidactions}`: `RightMonoidAction`, `RightMonoidAction.toEndMulOppositeHom`,
    `RightMonoidAction.equivEndMulOppositeHom`.
  - `\label{lem:action}`: `BoundedBlockLength`, `vertexBlockAct`, `vertexBlockRightAction`,
    `vertexBlockHom`.
  - `\label{lem:thecrux}`: `vertexBlockAct_comm_of_adj`.
  - `\label{prop:action}`: `graphProductBlockHom`, `graphProductBlockRightAction`.
  - `\label{main_prop_graph_products}`: `isResiduallyFinite_monoidGraphProduct_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13614

open SimpleGraph SimpleGraph.MonoidGraphProduct

section RightActions

/-- A right action of a monoid `M` on a type `A`, consisting of a map `rmul : A → M → A`
satisfying `rmul a 1 = a` and `rmul (rmul a s) t = rmul a (s * t)`. -/
@[ext]
structure RightMonoidAction (M : Type*) [Monoid M] (A : Type*) where
  /-- The right action map `(a, m) ↦ a * m`. -/
  rmul : A → M → A
  /-- Acting on the right by `1` fixes every element of `A`. -/
  rmul_one : ∀ a : A, rmul a 1 = a
  /-- Acting successively by `s` and `t` agrees with acting by `s * t`. -/
  rmul_mul : ∀ (a : A) (s t : M), rmul (rmul a s) t = rmul a (s * t)

/-- The monoid homomorphism `M →* (Function.End A)ᵐᵒᵖ` into the full transformation monoid
associated to a right monoid action `act : RightMonoidAction M A`. -/
def RightMonoidAction.toEndMulOppositeHom {M : Type*} [Monoid M] {A : Type*}
    (act : RightMonoidAction M A) : M →* (Function.End A)ᵐᵒᵖ where
  toFun m := MulOpposite.op fun a ↦ act.rmul a m
  map_one' := MulOpposite.unop_injective (funext act.rmul_one)
  map_mul' s t := MulOpposite.unop_injective (funext fun a ↦ (act.rmul_mul a s t).symm)

@[simp] theorem RightMonoidAction.toEndMulOppositeHom_apply_unop {M : Type*} [Monoid M]
    {A : Type*} (act : RightMonoidAction M A) (m : M) (a : A) :
    (act.toEndMulOppositeHom m).unop a = act.rmul a m := rfl

/-- The right monoid action on `A` induced by a monoid homomorphism
`φ : M →* (Function.End A)ᵐᵒᵖ`. -/
def RightMonoidAction.ofEndMulOppositeHom {M : Type*} [Monoid M] {A : Type*}
    (φ : M →* (Function.End A)ᵐᵒᵖ) : RightMonoidAction M A where
  rmul a m := (φ m).unop a
  rmul_one _ := by simp only [map_one, MulOpposite.unop_one]; rfl
  rmul_mul a s t := by simp only [map_mul, MulOpposite.unop_mul]; rfl

@[simp] theorem RightMonoidAction.ofEndMulOppositeHom_rmul {M : Type*} [Monoid M] {A : Type*}
    (φ : M →* (Function.End A)ᵐᵒᵖ) (a : A) (m : M) :
    (RightMonoidAction.ofEndMulOppositeHom φ).rmul a m = (φ m).unop a := rfl

/-- Right actions of a monoid `M` on `A` correspond bijectively to monoid homomorphisms
`M →* (Function.End A)ᵐᵒᵖ`. -/
def RightMonoidAction.equivEndMulOppositeHom (M : Type*) [Monoid M] (A : Type*) :
    RightMonoidAction M A ≃ (M →* (Function.End A)ᵐᵒᵖ) where
  toFun := RightMonoidAction.toEndMulOppositeHom
  invFun := RightMonoidAction.ofEndMulOppositeHom
  left_inv act := by ext a m; rfl
  right_inv φ := MonoidHom.ext fun m ↦ MulOpposite.unop_injective (funext fun _ ↦ rfl)

end RightActions

section Helpers

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

private lemma length_flatten_le_mul {α : Type*} (blocks : List (List α)) (c : ℕ)
    (h : ∀ b ∈ blocks, b.length ≤ c) : blocks.flatten.length ≤ blocks.length * c := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hb := h b List.mem_cons_self
    have hbs := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb')
    rw [Nat.succ_mul, Nat.add_comm (bs.length * c) c]
    exact Nat.add_le_add hb hbs

theorem induceHom_retractHom_eq_self_of_support_subset {U : Set V}
    {g : MonoidGraphProduct Γ M} (hsupp : (support g : Set V) ⊆ U) :
    induceHom Γ M U (retractHom Γ M U g) = g := by
  obtain ⟨R, hR_red, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [support_evalWord_of_isReducedWord hR_red] at hsupp
  induction R with
  | nil => simp
  | cons s R ih =>
    have hsU : s.1 ∈ U := hsupp (mem_wordSupport_iff.mpr ⟨s, List.mem_cons_self, rfl⟩)
    have hRU : (wordSupport R : Set V) ⊆ U := fun v hv ↦ by
      obtain ⟨t, ht, rfl⟩ := mem_wordSupport_iff.mp hv
      exact hsupp (mem_wordSupport_iff.mpr ⟨t, List.mem_cons_of_mem s ht, rfl⟩)
    simp [evalWord_cons, retractHom_of_mem Γ M hsU, induceHom_of, ih hR_red.tail hRU]

private lemma support_induceHom_subset (U : Set V)
    (h : MonoidGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ M u)) :
    (support (induceHom Γ M U h) : Set V) ⊆ U := by
  obtain ⟨R, hR_red, rfl⟩ := exists_isReducedWord_evalWord_eq
    (Γ := SimpleGraph.induce U Γ) (M := fun u : U ↦ M u) h
  let R' : List (Syllable M) := R.map fun s ↦ ⟨s.1.1, s.2⟩
  have hR'_red : IsReducedWord Γ R' := by
    intro i j hij hv
    have hiR : i.1 < R.length := by have := i.2; simp only [R', List.length_map] at this; exact this
    have hjR : j.1 < R.length := by have := j.2; simp only [R', List.length_map] at this; exact this
    have hij' : (⟨i.1, hiR⟩ : Fin R.length) < ⟨j.1, hjR⟩ := hij
    have hv' : (R[i.1]'hiR).1 = (R[j.1]'hjR).1 := by
      apply Subtype.ext
      change (R'[i.1]).1 = (R'[j.1]).1 at hv
      simp only [R', List.getElem_map] at hv
      exact hv
    obtain ⟨k, hik, hkj, hnotadj⟩ := hR_red ⟨i.1, hiR⟩ ⟨j.1, hjR⟩ hij' hv'
    have hkR' : k.1 < R'.length := by have := k.2; simp only [R', List.length_map]; exact this
    refine ⟨⟨k.1, hkR'⟩, hik, hkj, ?_⟩
    change ¬ Γ.Adj (R'[i.1]).1 (R'[k.1]'hkR').1
    simp only [R', List.getElem_map]
    exact hnotadj
  have heval_eq : induceHom Γ M U (evalWord (SimpleGraph.induce U Γ) R) = evalWord Γ R' := by
    induction R with
    | nil => simp [R']
    | cons s R ih =>
      simp only [R', List.map_cons, evalWord_cons, map_mul, induceHom_of]
      rw [ih hR_red.tail hR'_red.tail]
  rw [heval_eq, support_evalWord_of_isReducedWord hR'_red]
  intro v hv
  obtain ⟨s, hs, rfl⟩ := mem_wordSupport_iff.mp hv
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact t.1.2

private lemma support_mul_subset (g₁ g₂ : MonoidGraphProduct Γ M) {v : V}
    (hv : v ∈ support (g₁ * g₂)) : v ∈ support g₁ ∨ v ∈ support g₂ := by
  classical
  let U : Set V := (support g₁ : Set V) ∪ (support g₂ : Set V)
  have h1 : induceHom Γ M U (retractHom Γ M U g₁) = g₁ :=
    induceHom_retractHom_eq_self_of_support_subset fun w hw ↦
      Or.inl (Finset.mem_coe.mpr hw)
  have h2 : induceHom Γ M U (retractHom Γ M U g₂) = g₂ :=
    induceHom_retractHom_eq_self_of_support_subset fun w hw ↦
      Or.inr (Finset.mem_coe.mpr hw)
  have hprod : g₁ * g₂ = induceHom Γ M U (retractHom Γ M U (g₁ * g₂)) := by
    rw [map_mul, map_mul, h1, h2]
  have hvU : v ∈ U := by
    rw [hprod] at hv
    exact support_induceHom_subset U _ hv
  rcases hvU with hv1 | hv2
  · exact Or.inl (Finset.mem_coe.mp hv1)
  · exact Or.inr (Finset.mem_coe.mp hv2)

private lemma support_evalWord_subset_wordSupport (W : List (Syllable M)) :
    support (evalWord Γ W) ⊆ wordSupport W := by
  classical
  induction W with
  | nil => simp
  | cons s W ih =>
    rw [evalWord_cons]
    intro v hv
    rcases support_mul_subset _ _ hv with hv1 | hv2
    · have hsv : v = s.1 :=
        Finset.mem_singleton.mp ((support_of_ne_one s.2.2) ▸ hv1)
      exact mem_wordSupport_iff.mpr ⟨s, List.mem_cons_self, hsv.symm⟩
    · obtain ⟨t, ht, rfl⟩ := mem_wordSupport_iff.mp (ih hv2)
      exact mem_wordSupport_iff.mpr ⟨t, List.mem_cons_of_mem s ht, rfl⟩

private lemma shuffleStep_sublist {W₁ W₂ C : List (Syllable M)}
    (hsub : List.Sublist W₁ W₂) (hstep : ShuffleStep Γ W₂ C) :
    ∃ W₁' : List (Syllable M), List.Sublist W₁' C ∧ ShuffleEquiv Γ W₁ W₁' := by
  cases hstep with
  | swap pre suf s t hadj =>
    obtain ⟨L₁, R₁, rfl, hL, hR⟩ := List.sublist_append_iff.mp hsub
    cases hR with
    | cons _ hR₁ =>
      cases hR₁ with
      | cons _ hR₂ =>
        exact ⟨_,
          List.Sublist.append hL (List.Sublist.cons t (List.Sublist.cons s hR₂)),
          ShuffleEquiv.refl _⟩
      | cons_cons _ hR₂ =>
        exact ⟨_,
          List.Sublist.append hL (List.Sublist.cons_cons t (List.Sublist.cons s hR₂)),
          ShuffleEquiv.refl _⟩
    | cons_cons _ hR₁ =>
      cases hR₁ with
      | cons _ hR₂ =>
        exact ⟨_,
          List.Sublist.append hL (List.Sublist.cons t (List.Sublist.cons_cons s hR₂)),
          ShuffleEquiv.refl _⟩
      | cons_cons _ hR₂ =>
        refine ⟨L₁ ++ t :: s :: _,
          List.Sublist.append hL (List.Sublist.cons_cons t (List.Sublist.cons_cons s hR₂)), ?_⟩
        exact ShuffleEquiv.of_step (ShuffleStep.swap L₁ _ s t hadj)

private lemma shuffleEquiv_sublist {W₁ W₂ B : List (Syllable M)}
    (hsub : List.Sublist W₁ W₂) (hsh : ShuffleEquiv Γ W₂ B) :
    ∃ W₁' : List (Syllable M), List.Sublist W₁' B ∧ ShuffleEquiv Γ W₁ W₁' := by
  rw [shuffleEquiv_iff_reflTransGen] at hsh
  induction hsh with
  | refl => exact ⟨W₁, hsub, ShuffleEquiv.refl W₁⟩
  | tail _ hstep ih =>
    obtain ⟨W₁', hsub', hsh'⟩ := ih
    obtain ⟨W₁'', hsub'', hsh''⟩ := shuffleStep_sublist hsub' hstep
    exact ⟨W₁'', hsub'', hsh'.trans hsh''⟩

private lemma sublist_flatten_exists_blocks {α : Type*} {blocks : List (List α)} {W : List α}
    (hsub : List.Sublist W blocks.flatten) :
    ∃ blocks' : List (List α),
      blocks'.length = blocks.length ∧
      (∀ i (hi : i < blocks.length) (hi' : i < blocks'.length),
        List.Sublist blocks'[i] blocks[i]) ∧
      blocks'.flatten = W := by
  induction blocks generalizing W with
  | nil =>
    simp only [List.flatten_nil, List.sublist_nil] at hsub
    exact ⟨[], rfl, fun _ hi _ ↦ (Nat.not_lt_zero _ hi).elim, by simp [hsub]⟩
  | cons b bs ih =>
    simp only [List.flatten_cons] at hsub
    obtain ⟨W₁, W₂, rfl, hW₁, hW₂⟩ := List.sublist_append_iff.mp hsub
    obtain ⟨bs', hlen', hsub', hflat'⟩ := ih hW₂
    refine ⟨W₁ :: bs', by simp [hlen'], fun i hi hi' ↦ ?_, by simp [hflat']⟩
    cases i with
    | zero => exact hW₁
    | succ j => exact hsub' j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private lemma blockLength_evalWord_le_of_sublist {W₁ W₂ : List (Syllable M)}
    (hred₂ : IsReducedWord Γ W₂) (hsub : List.Sublist W₁ W₂) :
    blockLength Γ (evalWord Γ W₁) ≤ blockLength Γ (evalWord Γ W₂) := by
  obtain ⟨blocks, hblocks, heval₂⟩ := exists_isLFNF Γ (evalWord Γ W₂)
  have hsh₂ : ShuffleEquiv Γ W₂ blocks.flatten :=
    (evalWord_eq_evalWord_iff hred₂ hblocks.1).mp heval₂.symm
  obtain ⟨W₁', hsub', hsh₁⟩ := shuffleEquiv_sublist hsub hsh₂
  obtain ⟨blocks', hlen', hsub_blocks, hflat'⟩ := sublist_flatten_exists_blocks hsub'
  have hcomp' : ∀ b' ∈ blocks', IsCompleteBlock Γ b' := by
    intro b' hb'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb'
    have hi_b : i < blocks.length := hlen' ▸ hi
    exact (hblocks.2.1 blocks[i] (List.getElem_mem hi_b)).of_sublist (hsub_blocks i hi_b hi)
  have hle := blockLength_le_of_completeBlocks_evalWord hcomp'
  rw [hflat', ← hsh₁.evalWord_eq, hlen'] at hle
  rw [← heval₂, blockLength_evalWord_of_isLFNF hblocks]
  exact hle

end Helpers

section BoundedBlockLengthSet

variable {V : Type*} (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)]

/-- The subset `F_k = {g ∈ MonoidGraphProduct Γ M | blockLength Γ g ≤ k}` of elements having block
length at most `k`. -/
abbrev BoundedBlockLength (k : ℕ) : Type _ :=
  {g : MonoidGraphProduct Γ M // blockLength Γ g ≤ k}

/-- `BoundedBlockLength Γ M k` is always non-empty since `1` has block length `0 ≤ k`. -/
instance instNonemptyBoundedBlockLength (k : ℕ) : Nonempty (BoundedBlockLength Γ M k) :=
  ⟨⟨1, by simp⟩⟩

/-- When `V` and every vertex monoid `M v` are finite, `BoundedBlockLength Γ M k` is finite. -/
instance instFiniteBoundedBlockLength [Finite V] [∀ v, Finite (M v)] (k : ℕ) :
    Finite (BoundedBlockLength Γ M k) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let N : ℕ := k * Fintype.card V
  have hflat_le : ∀ g : BoundedBlockLength Γ M k,
      (Classical.choose (exists_isLFNF Γ g.1)).flatten.length ≤ N := by
    intro g
    have hspec := Classical.choose_spec (exists_isLFNF Γ g.1)
    have hblocks_len : (Classical.choose (exists_isLFNF Γ g.1)).length ≤ k := by
      simpa [blockLength_def, leftBlockLength_def] using g.2
    exact (length_flatten_le_mul _ (Fintype.card V)
      (fun b hb ↦ (hspec.1.2.1 b hb).length_le_card)).trans
      (Nat.mul_le_mul_right _ hblocks_len)
  let encode : BoundedBlockLength Γ M k → Fin (N + 1) × (Fin N → Option (Syllable M)) :=
    fun g ↦
      let W := (Classical.choose (exists_isLFNF Γ g.1)).flatten
      (⟨W.length, Nat.lt_succ_of_le (hflat_le g)⟩, fun i ↦ W[i.1]?)
  refine Finite.of_injective encode fun g₁ g₂ heq ↦ ?_
  have hlen_eq : (Classical.choose (exists_isLFNF Γ g₁.1)).flatten.length =
      (Classical.choose (exists_isLFNF Γ g₂.1)).flatten.length :=
    congrArg Fin.val (Prod.mk.inj heq).1
  have hW_eq : (Classical.choose (exists_isLFNF Γ g₁.1)).flatten =
      (Classical.choose (exists_isLFNF Γ g₂.1)).flatten :=
    List.ext_getElem? fun i ↦ by
      by_cases hi : i < (Classical.choose (exists_isLFNF Γ g₁.1)).flatten.length
      · exact congrFun (Prod.mk.inj heq).2 ⟨i, lt_of_lt_of_le hi (hflat_le g₁)⟩
      · rw [List.getElem?_eq_none (Nat.not_lt.mp hi),
          List.getElem?_eq_none (hlen_eq ▸ Nat.not_lt.mp hi)]
  have hspec₁ := Classical.choose_spec (exists_isLFNF Γ g₁.1)
  have hspec₂ := Classical.choose_spec (exists_isLFNF Γ g₂.1)
  exact Subtype.ext (hspec₁.2.symm.trans ((congrArg (evalWord Γ) hW_eq).trans hspec₂.2))

end BoundedBlockLengthSet

section VertexAction

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- **Lemma 4.2 (definition of action)**: Right action of a vertex monoid `M v` on
`BoundedBlockLength Γ M k`, given by right multiplication when `blockLength Γ (g * of Γ M v x) ≤ k`
and fixing `g` when `blockLength Γ (g * of Γ M v x) = k + 1`. -/
noncomputable def vertexBlockAct (k : ℕ) (v : V) (g : BoundedBlockLength Γ M k) (x : M v) :
    BoundedBlockLength Γ M k :=
  if h : blockLength Γ (g.1 * of Γ M v x) ≤ k then ⟨g.1 * of Γ M v x, h⟩ else g

@[simp] theorem vertexBlockAct_of_le {k : ℕ} {v : V} {g : BoundedBlockLength Γ M k} {x : M v}
    (h : blockLength Γ (g.1 * of Γ M v x) ≤ k) :
    vertexBlockAct k v g x = ⟨g.1 * of Γ M v x, h⟩ :=
  dite_eq_left h

@[simp] theorem vertexBlockAct_of_not_le {k : ℕ} {v : V} {g : BoundedBlockLength Γ M k} {x : M v}
    (h : ¬ blockLength Γ (g.1 * of Γ M v x) ≤ k) :
    vertexBlockAct k v g x = g :=
  dite_eq_right h

@[simp] theorem vertexBlockAct_one (k : ℕ) (v : V) (g : BoundedBlockLength Γ M k) :
    vertexBlockAct k v g 1 = g := by
  have h1 : blockLength Γ (g.1 * of Γ M v 1) ≤ k := by simpa using g.2
  rw [vertexBlockAct_of_le h1]
  ext; simp

/-- **Lemma 4.2**: For every `k : ℕ` and `v : V`, `vertexBlockAct k v` defines a right monoid
action of `M v` on `BoundedBlockLength Γ M k`. -/
theorem vertexBlockAct_mul (k : ℕ) (v : V) (g : BoundedBlockLength Γ M k) (x y : M v) :
    vertexBlockAct k v (vertexBlockAct k v g x) y = vertexBlockAct k v g (x * y) := by
  by_cases hx : x = 1
  · subst hx; simp
  by_cases hy : y = 1
  · subst hy; simp
  have hmul_of : ∀ (a : MonoidGraphProduct Γ M),
      a * of Γ M v x * of Γ M v y = a * of Γ M v (x * y) := fun a ↦ by
    rw [mul_assoc, ← map_mul]
  by_cases hlt : blockLength Γ g.1 < k
  · have hx_le : blockLength Γ (g.1 * of Γ M v x) ≤ k :=
      (blockLength_mul_of_le_succ g.1 v x).trans (Nat.succ_le_of_lt hlt)
    have hxy_le : blockLength Γ (g.1 * of Γ M v (x * y)) ≤ k :=
      (blockLength_mul_of_le_succ g.1 v (x * y)).trans (Nat.succ_le_of_lt hlt)
    have hxy_le' : blockLength Γ ((g.1 * of Γ M v x) * of Γ M v y) ≤ k := by
      simpa [hmul_of g.1] using hxy_le
    rw [vertexBlockAct_of_le hx_le, vertexBlockAct_of_le hxy_le', vertexBlockAct_of_le hxy_le]
    ext; exact hmul_of g.1
  · have heq_k : blockLength Γ g.1 = k := Nat.le_antisymm g.2 (Nat.not_lt.mp hlt)
    by_cases hx_le : blockLength Γ (g.1 * of Γ M v x) ≤ k
    · have hxy_le : blockLength Γ (g.1 * of Γ M v (x * y)) ≤ k := by
        by_cases hxy : x * y = 1
        · simpa [hxy] using g.2
        · have hx_le' : blockLength Γ (g.1 * of Γ M v x) ≤ blockLength Γ g.1 := by
            rw [heq_k]; exact hx_le
          have h1 := (blockLength_mul_of_le_iff_of_ne_one (g := g.1) hx hxy).mp hx_le'
          rwa [heq_k] at h1
      have hxy_le' : blockLength Γ ((g.1 * of Γ M v x) * of Γ M v y) ≤ k := by
        simpa [hmul_of g.1] using hxy_le
      rw [vertexBlockAct_of_le hx_le, vertexBlockAct_of_le hxy_le', vertexBlockAct_of_le hxy_le]
      ext; exact hmul_of g.1
    · have hy_not_le : ¬ blockLength Γ (g.1 * of Γ M v y) ≤ k := by
        intro hy_le
        have hy_le' : blockLength Γ (g.1 * of Γ M v y) ≤ blockLength Γ g.1 := by
          rw [heq_k]; exact hy_le
        have hx_le' := (blockLength_mul_of_le_iff_of_ne_one (g := g.1) hx hy).mpr hy_le'
        rw [heq_k] at hx_le'
        exact hx_le hx_le'
      by_cases hxy : x * y = 1
      · rw [hxy, vertexBlockAct_of_not_le hx_le, vertexBlockAct_of_not_le hy_not_le,
          vertexBlockAct_one]
      · have hxy_not_le : ¬ blockLength Γ (g.1 * of Γ M v (x * y)) ≤ k := by
          intro hxy_le
          have hxy_le' : blockLength Γ (g.1 * of Γ M v (x * y)) ≤ blockLength Γ g.1 := by
            rw [heq_k]; exact hxy_le
          have hx_le' := (blockLength_mul_of_le_iff_of_ne_one (g := g.1) hx hxy).mpr hxy_le'
          rw [heq_k] at hx_le'
          exact hx_le hx_le'
        rw [vertexBlockAct_of_not_le hx_le, vertexBlockAct_of_not_le hy_not_le,
          vertexBlockAct_of_not_le hxy_not_le]

/-- The right monoid action of `M v` on `BoundedBlockLength Γ M k` from Lemma 4.2. -/
noncomputable def vertexBlockRightAction (k : ℕ) (v : V) :
    RightMonoidAction (M v) (BoundedBlockLength Γ M k) where
  rmul := vertexBlockAct k v
  rmul_one := vertexBlockAct_one k v
  rmul_mul := vertexBlockAct_mul k v

/-- The induced monoid homomorphism `M v →* (Function.End (BoundedBlockLength Γ M k))ᵐᵒᵖ`. -/
noncomputable def vertexBlockHom (k : ℕ) (v : V) :
    M v →* (Function.End (BoundedBlockLength Γ M k))ᵐᵒᵖ :=
  (vertexBlockRightAction k v).toEndMulOppositeHom

end VertexAction

section CruxAndGlobalAction

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

private lemma retractHom_eq_one_of_disjoint_wordSupport {U : Set V}
    {W : List (Syllable M)} (hW : ∀ s ∈ W, s.1 ∉ U) :
    retractHom Γ M U (evalWord Γ W) = 1 := by
  induction W with
  | nil => simp
  | cons s W ih =>
    rw [evalWord_cons, map_mul, retractHom_of_notMem Γ M (hW s List.mem_cons_self),
      ih fun t ht ↦ hW t (List.mem_cons_of_mem s ht), one_mul]

private lemma not_pairwise_insert_of_eq_self_step {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ [])
    {α β : V} (hadj : Γ.Adj α β) {x : M α} (hx : x ≠ 1)
    (hnotpw_β : ¬ (insert β (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj)
    {i : Fin blocks.length} {bi' : List (Syllable M)}
    (hbi'_red : IsReducedWord Γ bi')
    (heval_bi' : evalWord Γ bi' = evalWord Γ (blocks[i] ++ [⟨α, ⟨x, hx⟩⟩]))
    (hlfnf_set : IsLFNF Γ (blocks.set i.1 bi')) :
    let hne' : blocks.set i.1 bi' ≠ [] := by simpa using hnonempty
    ¬ (insert β (wordSupport ((blocks.set i.1 bi').getLast hne')) : Set V).Pairwise Γ.Adj := by
  classical
  intro hne'
  by_cases hi_last : i.1 + 1 = blocks.length
  · have hgetLast_eq : (blocks.set i.1 bi').getLast hne' = bi' := by
      simp only [List.getLast_eq_getElem, List.length_set]
      have hi_idx : blocks.length - 1 = i.1 := by omega
      simp [hi_idx]
    rw [hgetLast_eq]
    have hlast_eq : blocks.getLast hnonempty = blocks[i] := by
      simp only [List.getLast_eq_getElem]
      congr 1; omega
    have hlast_cb : IsCompleteBlock Γ blocks[i] := hblocks.2.1 blocks[i] (List.getElem_mem i.2)
    have hbi'_mem : bi' ∈ blocks.set i.1 bi' := by
      have hmem := List.getElem_mem (l := blocks.set i.1 bi') (n := i.1) (by simp [i.2])
      rwa [List.getElem_set_self (by simp)] at hmem
    have hbi'_cb : IsCompleteBlock Γ bi' := hlfnf_set.2.1 bi' hbi'_mem
    have hsupp_sub : wordSupport bi' ⊆ insert α (wordSupport blocks[i]) := by
      rw [← support_evalWord_of_isReducedWord hbi'_red, heval_bi']
      refine (support_evalWord_subset_wordSupport _).trans ?_
      intro v hv
      obtain ⟨s, hs, rfl⟩ := mem_wordSupport_iff.mp hv
      rcases List.mem_append.mp hs with hs1 | hs2
      · exact Finset.mem_insert_of_mem (mem_wordSupport_iff.mpr ⟨s, hs1, rfl⟩)
      · rw [List.mem_singleton.mp hs2]; exact Finset.mem_insert_self α _
    have hsupp_other : ∀ δ ∈ wordSupport blocks[i], δ ≠ α → δ ∈ wordSupport bi' := by
      intro δ hδ hδα
      obtain ⟨t, ht_mem, rfl⟩ := mem_wordSupport_iff.mp hδ
      have hδ_in_supp : t.1 ∈ support (evalWord Γ (blocks[i] ++ [⟨α, ⟨x, hx⟩⟩])) := by
        rw [← heval_bi', support_evalWord_of_isReducedWord hbi'_red]
        by_contra hnot
        have hret1 : retractHom Γ M ({t.1} : Set V) (evalWord Γ bi') = 1 :=
          retractHom_eq_one_of_disjoint_wordSupport fun s hs hv ↦
            hnot (mem_wordSupport_iff.mpr ⟨s, hs, hv⟩)
        have hret2 : retractHom Γ M ({t.1} : Set V)
            (evalWord Γ (blocks[i] ++ [⟨α, ⟨x, hx⟩⟩])) =
            of (SimpleGraph.induce ({t.1} : Set V) Γ)
              (fun u : ({t.1} : Set V) ↦ M u.1) ⟨t.1, rfl⟩ t.2.1 := by
          rw [evalWord_append, map_mul, evalWord_singleton,
            retractHom_of_notMem Γ M (Set.mem_singleton_iff.not.mpr (Ne.symm hδα)), mul_one]
          obtain ⟨L, R, hLR⟩ := List.append_of_mem ht_mem
          have hL_not : ∀ s ∈ L, s.1 ∉ ({t.1} : Set V) := fun s hs hst ↦ by
            have hnd := hlast_cb.nodup_fst
            rw [hLR, List.map_append, List.map_cons, List.nodup_append] at hnd
            exact hnd.2.2 _ (List.mem_map_of_mem hs) _ List.mem_cons_self
              (Set.mem_singleton_iff.mp hst)
          have hR_not : ∀ s ∈ R, s.1 ∉ ({t.1} : Set V) := fun s hs hst ↦ by
            have hnd := hlast_cb.nodup_fst
            rw [hLR, List.map_append, List.map_cons, List.nodup_append] at hnd
            exact (List.nodup_cons.mp hnd.2.1).1
              ((Set.mem_singleton_iff.mp hst) ▸ List.mem_map_of_mem hs)
          rw [hLR]
          simp [evalWord_append, evalWord_cons,
            retractHom_eq_one_of_disjoint_wordSupport hL_not,
            retractHom_eq_one_of_disjoint_wordSupport hR_not,
            retractHom_of_mem Γ M (Set.mem_singleton t.1)]
        rw [heval_bi', hret2] at hret1
        exact t.2.2 ((of_eq_one_iff (Γ := SimpleGraph.induce ({t.1} : Set V) Γ)).mp hret1)
      rwa [← heval_bi', support_evalWord_of_isReducedWord hbi'_red] at hδ_in_supp
    intro hpw_bi'
    apply hnotpw_β
    rw [hlast_eq]
    intro u hu w hw huw
    simp only [Set.mem_insert_iff, Finset.mem_coe] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · exact (huw rfl).elim
    · by_cases hwα : w = α
      · subst hwα; exact hadj.symm
      · exact hpw_bi' (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (hsupp_other w hw hwα))) huw
    · by_cases huα : u = α
      · subst huα; exact hadj
      · exact hpw_bi' (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (hsupp_other u hu huα)))
          (Set.mem_insert _ _) huw
    · exact hlast_cb.pairwise_adj hu hw huw
  · have hgetLast_eq : (blocks.set i.1 bi').getLast hne' = blocks.getLast hnonempty := by
      simp only [List.getLast_eq_getElem, List.length_set]
      have hne_idx : i.1 ≠ blocks.length - 1 := by omega
      exact List.getElem_set_of_ne hne_idx bi' (by simp; omega)
    rwa [hgetLast_eq]

private lemma vertexBlockAct_comm_of_adj_of_le_of_not_le {k : ℕ} {α β : V} (hadj : Γ.Adj α β)
    {g : BoundedBlockLength Γ M k} {x : M α} {y : M β} (hx : x ≠ 1) (hy : y ≠ 1)
    (hx_le : blockLength Γ (g.1 * of Γ M α x) ≤ k)
    (hy_not_le : ¬ blockLength Γ (g.1 * of Γ M β y) ≤ k) :
    vertexBlockAct k β (vertexBlockAct k α g x) y =
      vertexBlockAct k α (vertexBlockAct k β g y) x := by
  obtain ⟨blocks, hblocks, heval_g⟩ := exists_isLFNF Γ g.1
  have hbl_g : blockLength Γ g.1 = blocks.length := by
    rw [← heval_g, blockLength_evalWord_of_isLFNF hblocks]
  have hnonempty : blocks ≠ [] := by
    intro hemp; subst hemp; simp only [List.length_nil] at hbl_g
    have hg1 : g.1 = 1 := (blockLength_eq_zero_iff (Γ := Γ)).mp hbl_g
    rw [hg1, one_mul, blockLength_of_ne_one hx] at hx_le
    have h1 : blockLength Γ (g.1 * of Γ M β y) = 1 := by
      rw [hg1, one_mul, blockLength_of_ne_one hy]
    omega
  have heq_k : blocks.length = k := by
    have hle_succ := blockLength_mul_of_le_succ g.1 β y
    omega
  have hsucc_y : blockLength Γ (evalWord Γ blocks.flatten * of Γ M β y) = blocks.length + 1 := by
    have hle_succ := blockLength_mul_of_le_succ g.1 β y
    rw [heval_g]; omega
  have hnotpw_β : ¬ (insert β (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj :=
    (blockLength_mul_of_eq_succ_iff hblocks hnonempty hy).mp hsucc_y
  have hpw_α : (insert α (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj := by
    by_contra hnotpw_α
    have hsucc_x := (blockLength_mul_of_eq_succ_iff hblocks hnonempty hx).mpr hnotpw_α
    rw [heval_g] at hsucc_x; omega
  have hnotcancel : ¬ ∃ (z : M α) (hz : z ≠ 1),
      blocks.getLast hnonempty = [⟨α, ⟨z, hz⟩⟩] ∧ z * x = 1 := by
    rintro ⟨z, hz, hlast_eq, _⟩
    apply hnotpw_β
    rw [hlast_eq, wordSupport_singleton]
    intro u hu w hw huw
    simp only [Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (huw rfl).elim
    · exact hadj.symm
    · exact hadj
    · exact (huw rfl).elim
  obtain ⟨_, i, bi', _, hbi'_red, heval_bi', hlfnf_set, heval_set⟩ :=
    blockLength_mul_of_eq_self hblocks hnonempty hx hpw_α hnotcancel
  let blocks' := blocks.set i.1 bi'
  have hne' : blocks' ≠ [] := by simpa [blocks'] using hnonempty
  have hnotpw_β' : ¬ (insert β (wordSupport (blocks'.getLast hne')) : Set V).Pairwise Γ.Adj :=
    not_pairwise_insert_of_eq_self_step hblocks hnonempty hadj hx hnotpw_β hbi'_red
      heval_bi' hlfnf_set
  have hsucc_xy : blockLength Γ ((g.1 * of Γ M α x) * of Γ M β y) = k + 1 := by
    have h1 := (blockLength_mul_of_eq_succ_iff hlfnf_set hne' hy).mpr hnotpw_β'
    rw [heval_set, heval_g] at h1
    simpa [blocks', heq_k] using h1
  have hnot_le_xy : ¬ blockLength Γ ((g.1 * of Γ M α x) * of Γ M β y) ≤ k := by omega
  rw [vertexBlockAct_of_le hx_le, vertexBlockAct_of_not_le hnot_le_xy,
    vertexBlockAct_of_not_le hy_not_le, vertexBlockAct_of_le hx_le]

/-- Vertex actions of adjacent vertices `α` and `β` (`Γ.Adj α β`) on
`BoundedBlockLength Γ M k` commute: `(g * x) * y = (g * y) * x`. -/
theorem vertexBlockAct_comm_of_adj {k : ℕ} {α β : V} (hadj : Γ.Adj α β)
    (g : BoundedBlockLength Γ M k) (x : M α) (y : M β) :
    vertexBlockAct k β (vertexBlockAct k α g x) y =
      vertexBlockAct k α (vertexBlockAct k β g y) x := by
  classical
  by_cases hx : x = 1
  · subst hx; simp
  by_cases hy : y = 1
  · subst hy; simp
  by_cases hx_le : blockLength Γ (g.1 * of Γ M α x) ≤ k
  · by_cases hy_le : blockLength Γ (g.1 * of Γ M β y) ≤ k
    · -- Case 4: both `blockLength (g * x) ≤ k` and `blockLength (g * y) ≤ k`.
      have hcomm_prod : (g.1 * of Γ M α x) * of Γ M β y = (g.1 * of Γ M β y) * of Γ M α x := by
        rw [mul_assoc, mul_assoc, (commute_of_adj (Γ := Γ) (M := M) hadj x y).eq]
      obtain ⟨blocks, hblocks, heval_g⟩ := exists_isLFNF Γ g.1
      have hbl_g : blockLength Γ g.1 = blocks.length := by
        rw [← heval_g, blockLength_evalWord_of_isLFNF hblocks]
      have hxy_le : blockLength Γ ((g.1 * of Γ M α x) * of Γ M β y) ≤ k := by
        by_cases hlt : blocks.length < k
        · let b_xy : List (Syllable M) := [(⟨α, ⟨x, hx⟩⟩ : Syllable M), ⟨β, ⟨y, hy⟩⟩]
          have hb_xy_cb : IsCompleteBlock Γ b_xy := by
            rw [isCompleteBlock_iff_clique_and_nodup]
            refine ⟨?_, ?_⟩
            · intro u hu w hw huw
              have hsupp : (wordSupport b_xy : Set V) = {α, β} := by
                ext v; simp [b_xy, mem_wordSupport_iff, eq_comm]
              rw [hsupp, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
              rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
              · exact (huw rfl).elim
              · exact hadj
              · exact hadj.symm
              · exact (huw rfl).elim
            · simp [b_xy, Γ.ne_of_adj hadj]
          have hcomp : ∀ b ∈ blocks ++ [b_xy], IsCompleteBlock Γ b := fun b hb ↦
            (List.mem_append.mp hb).elim (hblocks.2.1 b)
              (fun h ↦ List.mem_singleton.mp h ▸ hb_xy_cb)
          have hle := blockLength_le_of_completeBlocks_evalWord hcomp
          have heval_ext : evalWord Γ (blocks ++ [b_xy]).flatten =
              (g.1 * of Γ M α x) * of Γ M β y := by
            simp [b_xy, evalWord_append, evalWord_cons, heval_g, mul_assoc]
          rw [heval_ext] at hle
          simp only [List.length_append, List.length_singleton] at hle
          omega
        · have heq_k : blocks.length = k := by omega
          have hnonempty : blocks ≠ [] := by
            intro hemp; subst hemp; simp only [List.length_nil] at hbl_g heq_k
            have hg1 : g.1 = 1 := (blockLength_eq_zero_iff (Γ := Γ)).mp hbl_g
            rw [hg1, one_mul, blockLength_of_ne_one hx, ← heq_k] at hx_le
            exact Nat.not_succ_le_zero 0 hx_le
          have hk1 : 1 ≤ k := by
            rw [← heq_k]
            exact List.length_pos_iff.mpr hnonempty
          have hpw_α :
              (insert α (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj := by
            by_contra hnotpw
            have hsucc := (blockLength_mul_of_eq_succ_iff hblocks hnonempty hx).mpr hnotpw
            rw [heval_g] at hsucc; omega
          have hpw_β :
              (insert β (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj := by
            by_contra hnotpw
            have hsucc := (blockLength_mul_of_eq_succ_iff hblocks hnonempty hy).mpr hnotpw
            rw [heval_g] at hsucc; omega
          set last := blocks.getLast hnonempty
          obtain ⟨b_last', hb_last'_red, heval_last'⟩ :=
            exists_isReducedWord_evalWord_eq (Γ := Γ)
              (evalWord Γ last * (of Γ M α x * of Γ M β y))
          have hb_last'_cb : IsCompleteBlock Γ b_last' := by
            refine ⟨hb_last'_red, ?_⟩
            have hsupp_sub : wordSupport b_last' ⊆ insert α (insert β (wordSupport last)) := by
              rw [← support_evalWord_of_isReducedWord hb_last'_red, heval_last',
                ← evalWord_singleton (Γ := Γ) ⟨α, ⟨x, hx⟩⟩,
                ← evalWord_singleton (Γ := Γ) ⟨β, ⟨y, hy⟩⟩,
                ← evalWord_append, ← evalWord_append]
              refine (support_evalWord_subset_wordSupport _).trans ?_
              intro v hv
              obtain ⟨s, hs, rfl⟩ := mem_wordSupport_iff.mp hv
              rcases List.mem_append.mp hs with hs1 | hs23
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (mem_wordSupport_iff.mpr ⟨s, hs1, rfl⟩))
              · rcases List.mem_append.mp hs23 with hs2 | hs3
                · rw [List.mem_singleton.mp hs2]; exact Finset.mem_insert_self α _
                · rw [List.mem_singleton.mp hs3]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_self β _)
            have hpw_union :
                (insert α (insert β (wordSupport last)) : Set V).Pairwise Γ.Adj := by
              intro u hu w hw huw
              simp only [Set.mem_insert_iff, Finset.mem_coe] at hu hw
              rcases hu with huα | huβ | hu <;> rcases hw with hwα | hwβ | hw
              · rw [huα, hwα] at huw; exact (huw rfl).elim
              · rw [huα, hwβ]; exact hadj
              · rw [huα] at huw ⊢
                exact hpw_α (Set.mem_insert α _)
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hw)) huw
              · rw [huβ, hwα]; exact hadj.symm
              · rw [huβ, hwβ] at huw; exact (huw rfl).elim
              · rw [huβ] at huw ⊢
                exact hpw_β (Set.mem_insert β _)
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hw)) huw
              · rw [hwα] at huw ⊢
                exact hpw_α (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hu))
                  (Set.mem_insert α _) huw
              · rw [hwβ] at huw ⊢
                exact hpw_β (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hu))
                  (Set.mem_insert β _) huw
              · exact (hblocks.2.1 last (List.getLast_mem hnonempty)).pairwise_adj hu hw huw
            intro u hu w hw huw
            have hu' := Finset.mem_coe.mpr (hsupp_sub (Finset.mem_coe.mp hu))
            have hw' := Finset.mem_coe.mpr (hsupp_sub (Finset.mem_coe.mp hw))
            simp only [Finset.coe_insert] at hu' hw'
            exact hpw_union hu' hw' huw
          have hblocks_split : blocks = blocks.dropLast ++ [last] :=
            (List.dropLast_append_getLast hnonempty).symm
          let blocks' := blocks.dropLast ++ [b_last']
          have hcomp' : ∀ b ∈ blocks', IsCompleteBlock Γ b := fun b hb ↦
            (List.mem_append.mp hb).elim
              (fun h ↦ hblocks.2.1 b (hblocks_split ▸ List.mem_append_left _ h))
              (fun h ↦ List.mem_singleton.mp h ▸ hb_last'_cb)
          have heval' : evalWord Γ blocks'.flatten = (g.1 * of Γ M α x) * of Γ M β y := by
            have hg_split : g.1 = evalWord Γ blocks.dropLast.flatten * evalWord Γ last := by
              rw [← heval_g]; conv_lhs => rw [hblocks_split]
              simp [evalWord_append]
            simp [blocks', evalWord_append, heval_last', hg_split, mul_assoc]
          have hle := blockLength_le_of_completeBlocks_evalWord hcomp'
          rw [heval'] at hle
          simp only [blocks', List.length_append, List.length_dropLast, List.length_singleton,
            heq_k] at hle
          omega
      have hyx_le : blockLength Γ ((g.1 * of Γ M β y) * of Γ M α x) ≤ k := by
        simpa [hcomm_prod] using hxy_le
      rw [vertexBlockAct_of_le hx_le, vertexBlockAct_of_le hxy_le,
        vertexBlockAct_of_le hy_le, vertexBlockAct_of_le hyx_le]
      ext; exact hcomm_prod
    · -- Case 2: `blockLength (g * x) ≤ k` and `blockLength (g * y) = k + 1`.
      exact vertexBlockAct_comm_of_adj_of_le_of_not_le hadj (g := g) hx hy hx_le hy_le
  · by_cases hy_le : blockLength Γ (g.1 * of Γ M β y) ≤ k
    · -- Case 3: symmetric to Case 2.
      exact (vertexBlockAct_comm_of_adj_of_le_of_not_le hadj.symm (g := g) hy hx hy_le hx_le).symm
    · -- Case 1: both exceed `k`.
      rw [vertexBlockAct_of_not_le hx_le, vertexBlockAct_of_not_le hy_le,
        vertexBlockAct_of_not_le hx_le]

variable (Γ M)

/-- For every `k : ℕ`, the vertex actions `vertexBlockHom k v` extend to a monoid homomorphism
`graphProductBlockHom Γ M k : MonoidGraphProduct Γ M →*
(Function.End (BoundedBlockLength Γ M k))ᵐᵒᵖ`. -/
noncomputable def graphProductBlockHom (k : ℕ) :
    MonoidGraphProduct Γ M →* (Function.End (BoundedBlockLength Γ M k))ᵐᵒᵖ :=
  MonoidGraphProduct.lift (vertexBlockHom k) fun _ _ hadj x y ↦ by
    rw [commute_iff_eq]
    exact MulOpposite.unop_injective (funext fun g ↦ vertexBlockAct_comm_of_adj hadj g x y)

/-- The right action of `MonoidGraphProduct Γ M` on `BoundedBlockLength Γ M k` induced by
`graphProductBlockHom Γ M k`. -/
noncomputable def graphProductBlockRightAction (k : ℕ) :
    RightMonoidAction (MonoidGraphProduct Γ M) (BoundedBlockLength Γ M k) :=
  RightMonoidAction.ofEndMulOppositeHom (graphProductBlockHom Γ M k)

variable {Γ M}

@[simp] theorem graphProductBlockHom_of_apply_unop (k : ℕ) (v : V) (x : M v)
    (g : BoundedBlockLength Γ M k) :
    (graphProductBlockHom Γ M k (of Γ M v x)).unop g = vertexBlockAct k v g x := by
  dsimp only [graphProductBlockHom]
  rw [lift_of (Γ := Γ)]
  rfl

theorem graphProductBlockHom_evalWord_apply_unop (k : ℕ) (W : List (Syllable M))
    (g : BoundedBlockLength Γ M k) :
    (graphProductBlockHom Γ M k (evalWord Γ W)).unop g =
      W.foldl (fun acc s ↦ vertexBlockAct k s.1 acc s.2.1) g := by
  induction W generalizing g with
  | nil => rfl
  | cons s W ih =>
    simp only [evalWord_cons, map_mul, MulOpposite.unop_mul, List.foldl_cons]
    exact ih (vertexBlockAct k s.1 g s.2.1)

theorem graphProductBlockHom_evalWord_one_of_isReducedWord {k : ℕ} {W : List (Syllable M)}
    (hred : IsReducedWord Γ W) (hk : blockLength Γ (evalWord Γ W) ≤ k) :
    ((graphProductBlockHom Γ M k (evalWord Γ W)).unop ⟨1, by simp⟩).1 = evalWord Γ W := by
  suffices h : ∀ (U : List (Syllable M)), List.IsPrefix U W →
      ((graphProductBlockHom Γ M k (evalWord Γ U)).unop ⟨1, by simp⟩).1 = evalWord Γ U from
    h W (List.prefix_refl W)
  intro U hpre
  induction U using List.reverseRecOn with
  | nil => rfl
  | append_singleton U s ih =>
    have hU_pre : List.IsPrefix U W := (List.IsPrefix.trans ⟨[s], rfl⟩ hpre)
    have hUs_le : blockLength Γ (evalWord Γ (U ++ [s])) ≤ k :=
      (blockLength_evalWord_le_of_sublist hred hpre.sublist).trans hk
    rw [evalWord_append, evalWord_singleton, map_mul, MulOpposite.unop_mul]
    set gU : BoundedBlockLength Γ M k :=
      (graphProductBlockHom Γ M k (evalWord Γ U)).unop ⟨1, by simp⟩
    have hgU_val : gU.1 = evalWord Γ U := ih hU_pre
    have hact_eq : (graphProductBlockHom Γ M k (of Γ M s.1 s.2.1)).unop gU =
        ⟨gU.1 * of Γ M s.1 s.2.1, by simpa [hgU_val, evalWord_append] using hUs_le⟩ := by
      rw [graphProductBlockHom_of_apply_unop]
      exact vertexBlockAct_of_le _
    change ((graphProductBlockHom Γ M k (of Γ M s.1 s.2.1)).unop gU).1 =
      evalWord Γ U * of Γ M s.1 s.2.1
    rw [hact_eq]
    change gU.1 * of Γ M s.1 s.2.1 = evalWord Γ U * of Γ M s.1 s.2.1
    rw [hgU_val]

end CruxAndGlobalAction

section ResidualFinitenessFiniteCase

variable {V : Type*} (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)]

/-- Any graph product of finite monoids with respect to a finite graph is residually finite. -/
theorem isResiduallyFinite_monoidGraphProduct_of_finite [Finite V] [∀ v, Finite (M v)] :
    Semigroup.IsResiduallyFinite (MonoidGraphProduct Γ M) := by
  classical
  rw [Semigroup.isResiduallyFinite_iff_exists_hom]
  intro g₁ g₂ hne
  obtain ⟨W₁, hW₁_red, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g₁
  obtain ⟨W₂, hW₂_red, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g₂
  let k : ℕ := max (blockLength Γ (evalWord Γ W₁)) (blockLength Γ (evalWord Γ W₂))
  have hk₁ : blockLength Γ (evalWord Γ W₁) ≤ k := le_max_left _ _
  have hk₂ : blockLength Γ (evalWord Γ W₂) ≤ k := le_max_right _ _
  let n := Nat.card (BoundedBlockLength Γ M k)
  let e : BoundedBlockLength Γ M k ≃ Fin n := Finite.equivFin (BoundedBlockLength Γ M k)
  let conj : (Function.End (BoundedBlockLength Γ M k))ᵐᵒᵖ →* (Function.End (Fin n))ᵐᵒᵖ :=
    { toFun := fun f ↦ MulOpposite.op (e ∘ f.unop ∘ e.symm)
      map_one' := MulOpposite.unop_injective (funext fun x ↦ e.apply_symm_apply x)
      map_mul' := fun f g ↦ MulOpposite.unop_injective (funext fun x ↦ by
        dsimp only [MulOpposite.unop_op, MulOpposite.unop_mul, Function.comp_apply]
        change e (g.unop (f.unop (e.symm x))) = e (g.unop (e.symm (e (f.unop (e.symm x)))))
        rw [e.symm_apply_apply]) }
  have hfinEnd : Finite (Function.End (Fin n))ᵐᵒᵖ :=
    Finite.of_equiv (Fin n → Fin n) MulOpposite.opEquiv
  refine ⟨(Function.End (Fin n))ᵐᵒᵖ, inferInstance, hfinEnd,
    (conj.comp (graphProductBlockHom Γ M k)).toMulHom, fun heq ↦ hne ?_⟩
  have h1 := graphProductBlockHom_evalWord_one_of_isReducedWord hW₁_red hk₁
  have h2 := graphProductBlockHom_evalWord_one_of_isReducedWord hW₂_red hk₂
  have happly : e ((graphProductBlockHom Γ M k (evalWord Γ W₁)).unop ⟨1, by simp⟩) =
      e ((graphProductBlockHom Γ M k (evalWord Γ W₂)).unop ⟨1, by simp⟩) := by
    have hc := congrArg
      (fun f : (Function.End (Fin n))ᵐᵒᵖ ↦ f.unop (e ⟨1, by simp⟩)) heq
    change e ((graphProductBlockHom Γ M k (evalWord Γ W₁)).unop (e.symm (e ⟨1, by simp⟩))) =
      e ((graphProductBlockHom Γ M k (evalWord Γ W₂)).unop (e.symm (e ⟨1, by simp⟩))) at hc
    simp only [e.symm_apply_apply] at hc
    exact hc
  have hsub_eq : (graphProductBlockHom Γ M k (evalWord Γ W₁)).unop ⟨1, by simp⟩ =
      (graphProductBlockHom Γ M k (evalWord Γ W₂)).unop ⟨1, by simp⟩ :=
    e.injective happly
  exact h1.symm.trans ((congrArg Subtype.val hsub_eq).trans h2)

end ResidualFinitenessFiniteCase

end Papers.arxiv_2403_13614

end
