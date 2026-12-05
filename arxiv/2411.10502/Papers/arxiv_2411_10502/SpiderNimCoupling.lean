module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Papers.arxiv_2411_10502.TwoPlayerPath

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nim-Style Vertex-Deletion Coupling on Spider Graphs

Formalizes Section 5.1.1 (*Nim-style coupling for the spider graph*) of Ben Andrews,
*Strategies in a misère two-player tree search game* (`arXiv:2411.10502`), on the canonical
carrier `SimpleGraph.spiderGraph legs`:

- Vertex cardinality `card_spiderGraphVert`: `1 + ∑ i, legs i`.
- Root-cut component isomorphism `spiderGraphNoneComponentIso` onto `pathGraph (legs i)` for each
  positive leg and exact continuation formula `moveProbOf_spiderGraph_none`: guessing the root
  `none` reduces the game to `pathGraph (legs i)` with probability `legs i / n` for each positive
  leg `i` (and loses immediately with probability `1 / n`).
- Leg-cut graph isomorphism `spiderGraphInduceComplSomeIso` and exact continuation formula
  `moveProbOf_spiderGraph_cutFromEnd`: guessing the `c`-th vertex from the end of leg `i`
  (`1 ≤ c ≤ legs i`) reduces the game to `spiderGraph (Function.update legs i (legs i - c))` with
  probability `(n - c) / n` and to `pathGraph (c - 1)` with probability `(c - 1) / n` (losing
  immediately with probability `1 / n`).
- Specializations to `optimalMoveProb`, `exploitativeMoveProb`, and a genuine-carrier counterexample
  (`spiderGraph_cut_erratum_counterexample`) showing that the outer path component has `c - 1`
  vertices rather than `c`.

## Main declarations

- `card_spiderGraphVert`: vertex count `1 + ∑ i, legs i` of `SimpleGraph.spiderGraph legs`.
- `spiderGraphNoneComponentIso`, `moveProbOf_spiderGraph_none`: root deletion component isomorphism
  and transition probabilities.
- `spiderGraphInduceComplSomeIso`, `moveProbOf_spiderGraph_cutFromEnd`: leg-cut deletion isomorphism
  onto `spiderGraph (Function.update legs i (legs i - c)) ⊕g pathGraph (c - 1)` and transition
  probabilities.
- `optimalMoveProb_spiderGraph_none`, `optimalMoveProb_spiderGraph_cutFromEnd`,
  `exploitativeMoveProb_spiderGraph_none`, `exploitativeMoveProb_spiderGraph_cutFromEnd`:
  two-player and exploitative specializations.
- `spiderGraph_cut_erratum_counterexample`: genuine-carrier refutation of the `pathGraph c` typo on
  `spiderGraph (fun _ : Fin 1 ↦ 2)` at `c = 2`.

## Source correspondence

Formalizes Section 5.1.1 (`main.tex`, lines 568–580) of `arXiv:2411.10502`.

## Formalization Notes

In Section 5.1.1 (`main.tex`, line 575), when guessing the `c`-th vertex from the end of leg `i`,
the paper states that with probability `(c - 1) / n` the game reduces to a path of length `c`;
deleting the `c`-th vertex from the end leaves `c - 1` outer vertices, so the outer component is
isomorphic to `pathGraph (c - 1)` (`spiderGraphInduceComplSomeIso`,
`spiderGraph_cut_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2411_10502

open SimpleGraph
open scoped BigOperators

universe u

/-! ### 1. Cardinality of `spiderGraph` vertex types -/

/-- The vertex count of `SimpleGraph.spiderGraph legs` is `1 + ∑ i, legs i`. -/
theorem card_spiderGraphVert {ι : Type u} [Fintype ι] (legs : ι → ℕ) :
    Fintype.card (Option (Σ i : ι, Fin (legs i))) = 1 + ∑ i : ι, legs i := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

/-- Updating leg `i` from `legs i` to `legs i - c` (`c ≤ legs i`) reduces the spider vertex count
by `c`. -/
theorem card_spiderGraphVert_update_sub {ι : Type u} [Fintype ι] [DecidableEq ι]
    (legs : ι → ℕ) {i : ι} {c : ℕ} (hc : c ≤ legs i) :
    Fintype.card (Option (Σ j : ι, Fin (Function.update legs i (legs i - c) j))) =
      Fintype.card (Option (Σ j : ι, Fin (legs j))) - c := by
  rw [card_spiderGraphVert, card_spiderGraphVert]
  have hsum : (∑ j : ι, Function.update legs i (legs i - c) j) + c = ∑ j : ι, legs j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ legs (Finset.mem_univ i), Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, Function.update legs i (legs i - c) j =
        ∑ j ∈ Finset.univ.erase i, legs j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hrest]
    omega
  omega

/-! ### 2. Deleting the root vertex `none` -/

private def sumLeftComponentIso {W : Type*} {V₁ : Type*} {V₂ : Type*}
    {H : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Preconnected) (ψ : H ≃g G₁ ⊕g G₂) (v₀ : V₁) :
    ((H.connectedComponentMk (ψ.symm (Sum.inl v₀))).toSimpleGraph) ≃g G₁ := by
  have hmk : ψ.connectedComponentEquiv (H.connectedComponentMk (ψ.symm (Sum.inl v₀))) =
      (G₁ ⊕g G₂).connectedComponentMk (Sum.inl v₀) := by
    classical
    change (H.connectedComponentMk (ψ.symm (Sum.inl v₀))).map ψ.toHom = _
    rw [ConnectedComponent.map_mk]
    simp
  let isoEq : (ψ.connectedComponentEquiv _).toSimpleGraph ≃g
      ((G₁ ⊕g G₂).connectedComponentMk (Sum.inl v₀)).toSimpleGraph :=
    { toEquiv :=
        { toFun := fun ⟨a, ha⟩ ↦ ⟨a, hmk ▸ ha⟩
          invFun := fun ⟨a, ha⟩ ↦ ⟨a, hmk.symm ▸ ha⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := by intro _ _; rfl }
  have hL : ((G₁ ⊕g G₂).connectedComponentMk (Sum.inl v₀)).toSimpleGraph ≃g G₁ :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ match x with
            | Sum.inl a => a
            | Sum.inr b => False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b
                (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm))
          invFun := fun a ↦ ⟨Sum.inl a, ConnectedComponent.sound
            ((hG₁ a v₀).map SimpleGraph.Embedding.sumInl.toHom)⟩
          left_inv := fun ⟨x, hx⟩ ↦ match x with
            | Sum.inl _ => rfl
            | Sum.inr b => False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b
                (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm))
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        rintro ⟨a₁ | b₁, h₁⟩ ⟨a₂ | b₂, h₂⟩
        · exact @SimpleGraph.sum_adj_inl V₁ V₂ G₁ G₂ a₁ a₂
        · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b₂
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₂).symm))
        · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b₁
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm))
        · exact False.elim (SimpleGraph.not_reachable_sum_inl_inr v₀ b₁
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm)) }
  exact ((connectedComponentIsoOfIso ψ _).trans isoEq).trans hL

private def spiderNoneRestGraph {ι : Type u} (legs : ι → ℕ) (i : ι) :
    SimpleGraph (Σ j : {j : ι // j ≠ i}, Fin (legs j.1)) where
  Adj p q := p.1.1 = q.1.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)
  symm.symm := fun _ _ ⟨h, hd⟩ ↦ ⟨h.symm, hd.symm⟩
  loopless.irrefl := fun _ ⟨_, hd⟩ ↦ by omega

private def spiderInduceComplNoneSplitIso {ι : Type u} [DecidableEq ι] (legs : ι → ℕ) (i : ι) :
    ((SimpleGraph.spiderGraph legs).induce
      ({(none : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _)) ≃g
      SimpleGraph.pathGraph (legs i) ⊕g spiderNoneRestGraph legs i where
  toFun w :=
    match hw : w.1 with
    | none => False.elim (w.2 hw)
    | some ⟨j, a⟩ =>
        if hj : j = i then
          Sum.inl (hj ▸ a)
        else
          Sum.inr ⟨⟨j, hj⟩, a⟩
  invFun s :=
    match s with
    | Sum.inl a => ⟨some ⟨i, a⟩, fun h ↦ by cases h⟩
    | Sum.inr ⟨⟨j, _⟩, a⟩ => ⟨some ⟨j, a⟩, fun h ↦ by cases h⟩
  left_inv w := by
    rcases w with ⟨none | ⟨j, a⟩, hw⟩
    · exact False.elim (hw rfl)
    · by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
  right_inv s := by
    rcases s with a | ⟨⟨j, hj⟩, a⟩
    · simp
    · simp [hj]
  map_rel_iff' := by
    rintro ⟨none | ⟨j₁, a₁⟩, h₁⟩ ⟨none | ⟨j₂, a₂⟩, h₂⟩
    · exact False.elim (h₁ rfl)
    · exact False.elim (h₁ rfl)
    · exact False.elim (h₂ rfl)
    · by_cases hj₁ : j₁ = i <;> by_cases hj₂ : j₂ = i
      · subst hj₁; subst hj₂
        simp [SimpleGraph.pathGraph_adj, SimpleGraph.spiderGraph_adj_some_some]
      · subst hj₁
        simp [hj₂, Ne.symm hj₂, SimpleGraph.spiderGraph_adj_some_some]
      · subst hj₂
        simp [hj₁, SimpleGraph.spiderGraph_adj_some_some]
      · simp [hj₁, hj₂, spiderNoneRestGraph, SimpleGraph.spiderGraph_adj_some_some]

/-- After deleting the center `none` of `spiderGraph legs`, the connected component containing any
vertex `some ⟨i, k⟩` of leg `i` is isomorphic to `pathGraph (legs i)`. -/
noncomputable def spiderGraphNoneComponentIso {ι : Type u} (legs : ι → ℕ)
    (i : ι) (k : Fin (legs i)) :
    (((SimpleGraph.spiderGraph legs).induce ({none}ᶜ : Set _)).connectedComponentMk
      ⟨some ⟨i, k⟩, fun h ↦ by cases h⟩).toSimpleGraph ≃g SimpleGraph.pathGraph (legs i) := by
  classical
  exact sumLeftComponentIso (SimpleGraph.preconnected_pathGraph (legs i))
    (spiderInduceComplNoneSplitIso legs i) k

/-- Root-cut formula on `spiderGraph legs`: guessing `none` transitions to `pathGraph (legs i)`
with probability `legs i / n` for each positive leg `i`. -/
theorem moveProbOf_spiderGraph_none {ι : Type u} [Fintype ι] (legs : ι → ℕ)
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (g₀ : ∀ {W : Type} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (hg : ∀ {W₁ : Type u} {W₂ : Type} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → g hK₁ = g₀ hK₂) :
    moveProbOf g (SimpleGraph.isTree_spiderGraph legs) none =
      ∑ i : ι,
        if hi : 0 < legs i then
          let _ : NeZero (legs i) := ⟨Nat.pos_iff_ne_zero.mp hi⟩
          ((legs i : ℝ) / (Fintype.card (Option (Σ j : ι, Fin (legs j))) : ℝ)) *
            g₀ (isTree_pathGraph (legs i))
        else 0 := by
  classical
  rw [moveProbOf_eq]
  simp_rw [div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  rw [sum_cc_mul_card]
  let H := (SimpleGraph.spiderGraph legs).induce
    ({(none : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _)
  have hA := (SimpleGraph.isTree_spiderGraph legs).isAcyclic.induce
    ({(none : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _)
  let eCompl : (Σ i : ι, Fin (legs i)) ≃ ↥({(none : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _) :=
    { toFun := fun p ↦ ⟨some p, fun h ↦ by cases h⟩
      invFun := fun x ↦ match hx : x.1 with
        | none => False.elim (x.2 hx)
        | some p => p
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨_ | p, hx⟩
        · exact False.elim (hx rfl)
        · rfl }
  rw [← Equiv.sum_comp eCompl, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · let _ : NeZero (legs i) := ⟨Nat.pos_iff_ne_zero.mp hi⟩
    have hterm : ∀ k : Fin (legs i),
        g (hA.isTree_connectedComponent (H.connectedComponentMk (eCompl ⟨i, k⟩))) =
          g₀ (isTree_pathGraph (legs i)) :=
      fun k ↦ hg _ _ (spiderGraphNoneComponentIso legs i k)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have hzero : ∑ k : Fin (legs i),
        g (hA.isTree_connectedComponent (H.connectedComponentMk (eCompl ⟨i, k⟩))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ absurd (Nat.zero_lt_of_lt k.isLt) hi
    simp [hzero]

/-! ### 3. Deleting a leg vertex `some ⟨i, k⟩` (Nim-style leg cut) -/

private def spiderSomeToFun {ι : Type u} [DecidableEq ι] (legs : ι → ℕ)
    (i : ι) (k : Fin (legs i))
    (w : ↥({(some ⟨i, k⟩ : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _)) :
    Option (Σ j : ι, Fin (Function.update legs i k.val j)) ⊕ Fin (legs i - 1 - k.val) :=
  match hw : w.1 with
  | none => Sum.inl none
  | some ⟨j, r⟩ =>
      if hj : j = i then
        if hr : r.val < k.val then
          Sum.inl (some ⟨i, ⟨r.val, by simpa using hr⟩⟩)
        else
          Sum.inr ⟨r.val - (k.val + 1), by
            subst hj
            have hne : r.val ≠ k.val := fun heq ↦
              Set.mem_compl_singleton_iff.mp w.2 (hw.trans (by rw [Fin.ext heq]))
            omega⟩
      else
        Sum.inl (some ⟨j, ⟨r.val, by simp [Function.update_of_ne hj, r.isLt]⟩⟩)

private def spiderSomeInvFun {ι : Type u} [DecidableEq ι] (legs : ι → ℕ)
    (i : ι) (k : Fin (legs i))
    (s : Option (Σ j : ι, Fin (Function.update legs i k.val j)) ⊕ Fin (legs i - 1 - k.val)) :
    ↥({(some ⟨i, k⟩ : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _) :=
  match s with
  | Sum.inl none => ⟨none, Set.mem_compl_singleton_iff.mpr (by intro h; cases h)⟩
  | Sum.inl (some ⟨j, r⟩) =>
      if hj : j = i then
        have hr_lt : r.val < k.val := by subst hj; simpa using r.isLt
        ⟨some ⟨i, ⟨r.val, lt_trans hr_lt k.isLt⟩⟩, Set.mem_compl_singleton_iff.mpr fun h ↦ by
          injection h with h'
          have hfin : (⟨r.val, _⟩ : Fin (legs i)) = k := eq_of_heq (Sigma.mk.inj h').2
          exact hr_lt.ne (congrArg Fin.val hfin)⟩
      else
        ⟨some ⟨j, ⟨r.val, by simpa [Function.update_of_ne hj] using r.isLt⟩⟩,
          Set.mem_compl_singleton_iff.mpr fun h ↦ by
            injection h with h'
            exact hj (congrArg Sigma.fst h')⟩
  | Sum.inr t =>
      ⟨some ⟨i, ⟨k.val + 1 + t.val, by omega⟩⟩, Set.mem_compl_singleton_iff.mpr fun h ↦ by
        injection h with h'
        have hfin : (⟨k.val + 1 + t.val, _⟩ : Fin (legs i)) = k := eq_of_heq (Sigma.mk.inj h').2
        have hval := congrArg Fin.val hfin
        dsimp at hval
        omega⟩

private def spiderSomeEquiv {ι : Type u} [DecidableEq ι] (legs : ι → ℕ)
    (i : ι) (k : Fin (legs i)) :
    ↥({(some ⟨i, k⟩ : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _) ≃
      Option (Σ j : ι, Fin (Function.update legs i k.val j)) ⊕ Fin (legs i - 1 - k.val) where
  toFun := spiderSomeToFun legs i k
  invFun := spiderSomeInvFun legs i k
  left_inv w := by
    rcases w with ⟨none | ⟨j, r⟩, hw⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        have hne : r.val ≠ k.val := fun heq ↦ hw (by rw [Fin.ext heq]; rfl)
        by_cases hr : r.val < k.val
        · simp [spiderSomeToFun, spiderSomeInvFun, hr]
        · apply Subtype.ext
          simp only [spiderSomeToFun, spiderSomeInvFun, ↓reduceDIte, hr]
          congr 2
          ext
          dsimp
          omega
      · simp [spiderSomeToFun, spiderSomeInvFun, hj]
  right_inv s := by
    rcases s with (_ | ⟨j, r⟩) | t
    · rfl
    · by_cases hj : j = i
      · subst hj
        have hr_lt : r.val < k.val := by simpa using r.isLt
        rcases heq : spiderSomeInvFun legs j k (Sum.inl (some ⟨j, r⟩)) with ⟨v, hv⟩
        have hval : v = some ⟨j, ⟨r.val, lt_trans hr_lt k.isLt⟩⟩ := by
          have h := congrArg Subtype.val heq
          dsimp at h
          rw [← h]
          simp [spiderSomeInvFun]
        subst hval
        simp [spiderSomeToFun, hr_lt]
      · rcases heq : spiderSomeInvFun legs i k (Sum.inl (some ⟨j, r⟩)) with ⟨v, hv⟩
        have hval : v = some ⟨j, ⟨r.val, by simpa [Function.update_of_ne hj] using r.isLt⟩⟩ := by
          have h := congrArg Subtype.val heq
          dsimp at h
          rw [← h]
          simp [spiderSomeInvFun, hj]
        subst hval
        simp [spiderSomeToFun, hj]
    · have hnot : ¬ (k.val + 1 + t.val < k.val) := by omega
      simp only [spiderSomeInvFun, spiderSomeToFun, ↓reduceDIte, hnot, Sum.inr.injEq]
      ext
      dsimp
      omega

/-- Deleting vertex `some ⟨i, k⟩` from `spiderGraph legs` decomposes the remaining graph into
`spiderGraph (Function.update legs i k.val) ⊕g pathGraph (legs i - 1 - k.val)`. -/
def spiderGraphInduceComplSomeIso {ι : Type u} [DecidableEq ι] (legs : ι → ℕ)
    (i : ι) (k : Fin (legs i)) :
    ((SimpleGraph.spiderGraph legs).induce
      ({(some ⟨i, k⟩ : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _)) ≃g
      SimpleGraph.spiderGraph (Function.update legs i k.val) ⊕g
        SimpleGraph.pathGraph (legs i - 1 - k.val) where
  toEquiv := spiderSomeEquiv legs i k
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change _ ↔ ((SimpleGraph.spiderGraph legs).induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩
    rcases a with _ | ⟨j₁, r₁⟩ <;> rcases b with _ | ⟨j₂, r₂⟩
    · simp [spiderSomeEquiv, spiderSomeToFun]
    · by_cases hj₂ : j₂ = i
      · subst hj₂
        have hne₂ : r₂.val ≠ k.val := fun heq ↦
          Set.mem_compl_singleton_iff.mp hb (by rw [Fin.ext heq])
        have hr₂_lt := r₂.isLt
        have hk_lt := k.isLt
        by_cases hr₂ : r₂.val < k.val
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₂, SimpleGraph.spiderGraph_adj_none_some]
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₂, SimpleGraph.spiderGraph_adj_none_some]
          omega
      · simp [spiderSomeEquiv, spiderSomeToFun, hj₂, SimpleGraph.spiderGraph_adj_none_some]
    · by_cases hj₁ : j₁ = i
      · subst hj₁
        have hne₁ : r₁.val ≠ k.val := fun heq ↦
          Set.mem_compl_singleton_iff.mp ha (by rw [Fin.ext heq])
        have hr₁_lt := r₁.isLt
        have hk_lt := k.isLt
        by_cases hr₁ : r₁.val < k.val
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₁, SimpleGraph.spiderGraph_adj_some_none]
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₁, SimpleGraph.spiderGraph_adj_some_none]
          omega
      · simp [spiderSomeEquiv, spiderSomeToFun, hj₁, SimpleGraph.spiderGraph_adj_some_none]
    · by_cases hj₁ : j₁ = i <;> by_cases hj₂ : j₂ = i
      · subst hj₁; subst hj₂
        have hne₁ : r₁.val ≠ k.val := fun heq ↦
          Set.mem_compl_singleton_iff.mp ha (by rw [Fin.ext heq])
        have hne₂ : r₂.val ≠ k.val := fun heq ↦
          Set.mem_compl_singleton_iff.mp hb (by rw [Fin.ext heq])
        have hr₁_lt := r₁.isLt
        have hr₂_lt := r₂.isLt
        have hk_lt := k.isLt
        by_cases hr₁ : r₁.val < k.val <;> by_cases hr₂ : r₂.val < k.val
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₁, hr₂, SimpleGraph.spiderGraph_adj_some_some]
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₁, hr₂, SimpleGraph.spiderGraph_adj_some_some]
          omega
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₁, hr₂, SimpleGraph.spiderGraph_adj_some_some]
          omega
        · simp [spiderSomeEquiv, spiderSomeToFun, hr₁, hr₂, SimpleGraph.pathGraph_adj,
            SimpleGraph.spiderGraph_adj_some_some]
          omega
      · subst hj₁
        by_cases hr₁ : r₁.val < k.val
        · simp [spiderSomeEquiv, spiderSomeToFun, hj₂, hr₁, Ne.symm hj₂,
            SimpleGraph.spiderGraph_adj_some_some]
        · simp [spiderSomeEquiv, spiderSomeToFun, hj₂, hr₁, Ne.symm hj₂,
            SimpleGraph.spiderGraph_adj_some_some]
      · subst hj₂
        by_cases hr₂ : r₂.val < k.val
        · simp [spiderSomeEquiv, spiderSomeToFun, hj₁, hr₂, SimpleGraph.spiderGraph_adj_some_some]
        · simp [spiderSomeEquiv, spiderSomeToFun, hj₁, hr₂, SimpleGraph.spiderGraph_adj_some_some]
      · simp [spiderSomeEquiv, spiderSomeToFun, hj₁, hj₂, SimpleGraph.spiderGraph_adj_some_some]

/-- Nim-style leg-cut transition formula on `spiderGraph legs`: guessing the `c`-th vertex from the
end of leg `i` (`1 ≤ c ≤ legs i`) transitions to `spiderGraph (Function.update legs i (legs i - c))`
with probability `(n - c) / n` and to `pathGraph (c - 1)` with probability `(c - 1) / n`. -/
theorem moveProbOf_spiderGraph_cutFromEnd {ι : Type u} [Fintype ι] [DecidableEq ι]
    (legs : ι → ℕ) {i : ι} {c : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ legs i)
    (g : ∀ {W : Type u} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (g₀ : ∀ {W : Type} [Fintype W] {K : SimpleGraph W}, K.IsTree → ℝ)
    (hg_same : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → g hK₁ = g hK₂)
    (hg_path : ∀ {W₁ : Type u} {W₂ : Type} [Fintype W₁] [Fintype W₂]
      {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hK₁ : K₁.IsTree) (hK₂ : K₂.IsTree),
      K₁ ≃g K₂ → g hK₁ = g₀ hK₂) :
    let n := Fintype.card (Option (Σ j : ι, Fin (legs j)))
    moveProbOf g (SimpleGraph.isTree_spiderGraph legs) (some ⟨i, ⟨legs i - c, by omega⟩⟩) =
      (((n - c : ℕ) : ℝ) / (n : ℝ)) *
        g (SimpleGraph.isTree_spiderGraph (Function.update legs i (legs i - c))) +
      (if hc1 : 1 < c then
        let _ : NeZero (c - 1) := ⟨by omega⟩
        (((c - 1 : ℕ) : ℝ) / (n : ℝ)) * g₀ (isTree_pathGraph (c - 1))
      else 0) := by
  classical
  dsimp only
  set n := Fintype.card (Option (Σ j : ι, Fin (legs j)))
  set k : Fin (legs i) := ⟨legs i - c, by omega⟩
  rw [moveProbOf_eq]
  simp_rw [div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  rw [sum_cc_mul_card]
  let φ := spiderGraphInduceComplSomeIso legs i k
  have hA := (SimpleGraph.isTree_spiderGraph legs).isAcyclic.induce
    ({(some ⟨i, k⟩ : Option (Σ j : ι, Fin (legs j)))}ᶜ : Set _)
  rw [← Equiv.sum_comp φ.toEquiv.symm, Fintype.sum_sum_type, mul_add]
  congr 1
  · trans (n : ℝ)⁻¹ * ∑ _u : Option (Σ j : ι, Fin (Function.update legs i k.val j)),
        g (SimpleGraph.isTree_spiderGraph (Function.update legs i k.val))
    · congr 1
      exact Finset.sum_congr rfl fun u _ ↦ hg_same _ _
        (sumLeftComponentIso (SimpleGraph.isTree_spiderGraph _).connected.preconnected φ u)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_spiderGraphVert_update_sub legs hc_le]
  · have hm_eq : legs i - 1 - k.val = c - 1 := by
      change legs i - 1 - (legs i - c) = c - 1
      omega
    split_ifs with hc1
    · let _ : NeZero (c - 1) := ⟨by omega⟩
      trans (n : ℝ)⁻¹ * ∑ _t : Fin (legs i - 1 - k.val), g₀ (isTree_pathGraph (c - 1))
      · congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hiso₁ := sumLeftComponentIso
          (SimpleGraph.preconnected_pathGraph (legs i - 1 - k.val))
          (φ.trans SimpleGraph.Iso.sumComm) t
        have hiso₂ : SimpleGraph.pathGraph (legs i - 1 - k.val) ≃g
            SimpleGraph.pathGraph (c - 1) :=
          { toEquiv := finCongr hm_eq
            map_rel_iff' := by intro _ _; simp [SimpleGraph.pathGraph_adj] }
        exact hg_path _ _ (hiso₁.trans hiso₂)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm_eq, nsmul_eq_mul]
    · trans (n : ℝ)⁻¹ * 0
      · congr 1
        exact Finset.sum_eq_zero fun t _ ↦ absurd (by have ht := t.isLt; omega : 1 < c) hc1
      · ring

/-! ### 4. Specializations to `optimalMoveProb`, `exploitativeMoveProb`, and erratum check -/

/-- Two-player root-cut formula on `spiderGraph legs`. -/
theorem optimalMoveProb_spiderGraph_none {ι : Type u} [Fintype ι] (legs : ι → ℕ) :
    optimalMoveProb (SimpleGraph.isTree_spiderGraph legs) none =
      ∑ i : ι,
        if hi : 0 < legs i then
          let _ : NeZero (legs i) := ⟨Nat.pos_iff_ne_zero.mp hi⟩
          ((legs i : ℝ) / (Fintype.card (Option (Σ j : ι, Fin (legs j))) : ℝ)) *
            (1 - optimalWinProb (isTree_pathGraph (legs i)))
        else 0 := by
  rw [optimalMoveProb_def]
  exact moveProbOf_spiderGraph_none legs
    (fun hK ↦ 1 - optimalWinProb hK) (fun hK ↦ 1 - optimalWinProb hK)
    (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso])

/-- Two-player leg-cut formula on `spiderGraph legs`. -/
theorem optimalMoveProb_spiderGraph_cutFromEnd {ι : Type u} [Fintype ι] [DecidableEq ι]
    (legs : ι → ℕ) {i : ι} {c : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ legs i) :
    let n := Fintype.card (Option (Σ j : ι, Fin (legs j)))
    optimalMoveProb (SimpleGraph.isTree_spiderGraph legs) (some ⟨i, ⟨legs i - c, by omega⟩⟩) =
      (((n - c : ℕ) : ℝ) / (n : ℝ)) *
        (1 - optimalWinProb
          (SimpleGraph.isTree_spiderGraph (Function.update legs i (legs i - c)))) +
      (if hc1 : 1 < c then
        let _ : NeZero (c - 1) := ⟨by omega⟩
        (((c - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - optimalWinProb (isTree_pathGraph (c - 1)))
      else 0) := by
  dsimp only
  rw [optimalMoveProb_def]
  exact moveProbOf_spiderGraph_cutFromEnd legs hc_pos hc_le
    (fun hK ↦ 1 - optimalWinProb hK) (fun hK ↦ 1 - optimalWinProb hK)
    (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso])
    (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso])

/-- Exploitative root-cut formula on `spiderGraph legs`. -/
theorem exploitativeMoveProb_spiderGraph_none {ι : Type u} [Fintype ι] (legs : ι → ℕ) :
    exploitativeMoveProb (SimpleGraph.isTree_spiderGraph legs) none =
      ∑ i : ι,
        if hi : 0 < legs i then
          let _ : NeZero (legs i) := ⟨Nat.pos_iff_ne_zero.mp hi⟩
          ((legs i : ℝ) / (Fintype.card (Option (Σ j : ι, Fin (legs j))) : ℝ)) *
            exploitativeSecondProb (isTree_pathGraph (legs i))
        else 0 := by
  rw [exploitativeMoveProb_def]
  exact moveProbOf_spiderGraph_none legs
    exploitativeSecondProb exploitativeSecondProb exploitativeSecondProb_iso

/-- Exploitative leg-cut formula on `spiderGraph legs`. -/
theorem exploitativeMoveProb_spiderGraph_cutFromEnd {ι : Type u} [Fintype ι] [DecidableEq ι]
    (legs : ι → ℕ) {i : ι} {c : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ legs i) :
    let n := Fintype.card (Option (Σ j : ι, Fin (legs j)))
    exploitativeMoveProb (SimpleGraph.isTree_spiderGraph legs)
      (some ⟨i, ⟨legs i - c, by omega⟩⟩) =
      (((n - c : ℕ) : ℝ) / (n : ℝ)) *
        exploitativeSecondProb
          (SimpleGraph.isTree_spiderGraph (Function.update legs i (legs i - c))) +
      (if hc1 : 1 < c then
        let _ : NeZero (c - 1) := ⟨by omega⟩
        (((c - 1 : ℕ) : ℝ) / (n : ℝ)) * exploitativeSecondProb (isTree_pathGraph (c - 1))
      else 0) := by
  dsimp only
  rw [exploitativeMoveProb_def]
  exact moveProbOf_spiderGraph_cutFromEnd legs hc_pos hc_le
    exploitativeSecondProb exploitativeSecondProb
    exploitativeSecondProb_iso exploitativeSecondProb_iso

/-- Counterexample on `spiderGraph (fun _ : Fin 1 ↦ 2)` with `c = 2`: guessing the `2`nd vertex
from the end of the single leg of length `2` yields two-player win probability `2 / 3` (with outer
component `pathGraph 1`), whereas substituting `pathGraph c` (`= pathGraph 2`) for the outer
component gives `1 / 2`. -/
theorem spiderGraph_cut_erratum_counterexample :
    let legs : Fin 1 → ℕ := fun _ ↦ 2
    let n := Fintype.card (Option (Σ j : Fin 1, Fin (legs j)))
    optimalMoveProb (SimpleGraph.isTree_spiderGraph legs) (some ⟨0, ⟨0, by decide⟩⟩) = 2 / 3 ∧
      optimalMoveProb (SimpleGraph.isTree_spiderGraph legs) (some ⟨0, ⟨0, by decide⟩⟩) ≠
        (((n - 2 : ℕ) : ℝ) / (n : ℝ)) *
          (1 - optimalWinProb (SimpleGraph.isTree_spiderGraph (Function.update legs 0 0))) +
        (((2 - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - optimalWinProb (isTree_pathGraph 2)) := by
  dsimp only
  have hn : Fintype.card (Option (Σ _ : Fin 1, Fin 2)) = 3 := by
    rw [card_spiderGraphVert]
    simp
  have hupd : Function.update (fun _ : Fin 1 ↦ 2) 0 0 = fun _ : Fin 1 ↦ 0 := by
    ext j
    fin_cases j
    rfl
  have hsub : Subsingleton (Option (Σ _ : Fin 1, Fin 0)) :=
    ⟨by
      rintro (_ | ⟨_, k⟩) (_ | ⟨_, m⟩)
      · rfl
      · exact Fin.elim0 m
      · exact Fin.elim0 k
      · exact Fin.elim0 k⟩
  have hsp0 : optimalWinProb (SimpleGraph.isTree_spiderGraph (fun _ : Fin 1 ↦ 0)) = 0 :=
    @optimalWinProb_eq_zero_of_subsingleton _ _ hsub _ _
  have hmove := optimalMoveProb_spiderGraph_cutFromEnd (fun _ : Fin 1 ↦ 2) (i := 0) (c := 2)
    (by decide) (by decide)
  have hval : optimalMoveProb (SimpleGraph.isTree_spiderGraph (fun _ : Fin 1 ↦ 2))
      (some ⟨0, ⟨0, by decide⟩⟩) = 2 / 3 := by
    have hmove' : optimalMoveProb (SimpleGraph.isTree_spiderGraph (fun _ : Fin 1 ↦ 2))
        (some ⟨0, ⟨0, by decide⟩⟩) =
        (((Fintype.card (Option (Σ _ : Fin 1, Fin 2)) - 2 : ℕ) : ℝ) /
          (Fintype.card (Option (Σ _ : Fin 1, Fin 2)) : ℝ)) *
          (1 - optimalWinProb
            (SimpleGraph.isTree_spiderGraph (Function.update (fun _ : Fin 1 ↦ 2) 0 0))) +
        (((2 - 1 : ℕ) : ℝ) / (Fintype.card (Option (Σ _ : Fin 1, Fin 2)) : ℝ)) *
          (1 - optimalWinProb (isTree_pathGraph 1)) := hmove
    rw [hn, hupd, hsp0, optimalWinProb_pathGraph_one] at hmove'
    norm_num at hmove'
    exact hmove'
  refine ⟨hval, ?_⟩
  rw [hval, hn, hupd, hsp0, optimalWinProb_pathGraph_two]
  norm_num

end Papers.arxiv_2411_10502
