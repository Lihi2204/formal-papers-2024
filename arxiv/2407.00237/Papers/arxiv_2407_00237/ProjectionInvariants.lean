module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_00237.ProjectionNetworks
public import Papers.arxiv_2407_00237.CliqueSumPlanarity

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (`lem:proj_prop` Part 2 & Recursive Union): Planarity, Treewidth, and Projection Sets

This module proves Part 2 of `Lemma lem:proj_prop` (preservation of Wagner planarity and bounded
treewidth `k ≥ 2` when attaching a projection network along a 3-clique, `main.tex:1164-1196`) and
the recursive projection-set union identity (`main.tex:1199-1202`).

## Main results

* `Papers.arxiv_2407_00237.lem_proj_prop_part2_planar`
* `Papers.arxiv_2407_00237.lem_proj_prop_part2_treewidth`
* `Papers.arxiv_2407_00237.projSet_amalg_union`
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section ProjectionInvariants

variable {V₁ V₂ : Type*}

private theorem fin3_exhaustive {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (r : Fin 3) : r = a ∨ r = b ∨ r = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp_all

private theorem eq_or_third_or_eq {a c : Fin 3} (hac : a ≠ c) (r : Fin 3) :
    r = a ∨ r = thirdFin3 a c ∨ r = c := by
  fin_cases a <;> fin_cases c <;> fin_cases r <;> simp_all [thirdFin3_eq_ite]

/-! ### 5. `Lemma lem:proj_prop` Part 2: Planarity and Bounded Treewidth (`main.tex:1164-1196`) -/

private def seg1Endpoints : ProjectionNetwork → Fin 3 × Fin 3
  | .type1 _ _ => (0, 1)
  | .type2 i j _ _ _ => (i, j)
  | .type3 i j _ _ _ _ _ _ _ => (i, j)
  | .type4 i j _ _ _ _ _ _ => (i, j)

private lemma seg1Endpoints_ne (N : ProjectionNetwork) :
    (seg1Endpoints N).1 ≠ (seg1Endpoints N).2 := by
  cases N with
  | type1 _ _ => exact (by decide : (0 : Fin 3) ≠ 1)
  | type2 _ _ h _ _ => exact h
  | type3 _ _ _ h _ _ _ _ _ => exact h
  | type4 _ _ _ h _ _ _ _ => exact h

private def seg2Endpoints : ProjectionNetwork → Fin 3 × Fin 3
  | .type1 _ _ => (0, 1)
  | .type2 _ _ _ _ _ => (0, 1)
  | .type3 _ j k _ _ _ _ _ _ => (j, k)
  | .type4 _ _ _ _ _ _ _ _ => (0, 1)

private lemma seg2Endpoints_ne (N : ProjectionNetwork) :
    (seg2Endpoints N).1 ≠ (seg2Endpoints N).2 := by
  cases N with
  | type1 _ _ => exact (by decide : (0 : Fin 3) ≠ 1)
  | type2 _ _ _ _ _ => exact (by decide : (0 : Fin 3) ≠ 1)
  | type3 _ _ _ _ h _ _ _ _ => exact h
  | type4 _ _ _ _ _ _ _ _ => exact (by decide : (0 : Fin 3) ≠ 1)

private def targetBase : ProjectionNetwork → Fin 3
  | .type1 i _ => i
  | .type2 _ j _ _ _ => j
  | .type3 _ _ k _ _ _ _ _ _ => k
  | .type4 _ _ k _ _ _ _ _ => k

private def targetAux (N : ProjectionNetwork) : Fin 3 :=
  if targetBase N = 0 then 1 else 0

private lemma targetBase_ne_targetAux (N : ProjectionNetwork) :
    targetBase N ≠ targetAux N := by
  unfold targetAux
  split_ifs with h
  · rw [h]; decide
  · exact h

private lemma isWagnerPlanar_of_copy {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (c : Copy G H) (hH : H.IsWagnerPlanar) : G.IsWagnerPlanar := by
  have hlift : ∀ {W : Type} {K : SimpleGraph W}, IsMinor K G → IsMinor K H := by
    intro W K ⟨B, hB⟩
    refine ⟨fun w ↦ c '' B w, fun w ↦ (hB.nonempty w).image c, fun w ↦ ?_, ?_, ?_⟩
    · have : Nonempty (c '' B w) := ⟨⟨c (hB.nonempty w).choose,
        ⟨(hB.nonempty w).choose, (hB.nonempty w).choose_spec, rfl⟩⟩⟩
      refine SimpleGraph.Connected.mk ?_
      rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
      obtain ⟨p⟩ := (hB.connected w).preconnected ⟨x, hx⟩ ⟨y, hy⟩
      let hom : (G.induce (B w)) →g (H.induce (c '' B w)) :=
        { toFun := fun a ↦ ⟨c a.1, ⟨a.1, a.2, rfl⟩⟩
          map_rel' := fun hadj ↦ c.toHom.map_rel hadj }
      exact ⟨p.map hom⟩
    · intro u v hne
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      exact Set.disjoint_left.mp (hB.disjoint hne) hx (c.injective hxy ▸ hy)
    · intro u v huv
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      exact ⟨c x, ⟨x, hx, rfl⟩, c y, ⟨y, hy, rfl⟩, c.toHom.map_rel hxy⟩
  rw [SimpleGraph.isWagnerPlanar_iff] at hH ⊢
  exact ⟨fun hm ↦ hH.1 (hlift hm), fun hm ↦ hH.2 (hlift hm)⟩

/-- **`Lemma lem:proj_prop` Part 2 — Planarity (`main.tex:1164-1166`, `1184-1196`)**: if `H₁` is a
Wagner-planar supergraph of `underlyingGraph G₁` containing the 3-clique `g₁` (each pair of clique
terminals shares a face, even when all three no longer lie on a common face after Phase I), then
attaching any projection network `N` along `g₁` yields a Wagner-planar graph. -/
theorem lem_proj_prop_part2_planar {G₁ : Digraph V₁} {H₁ : SimpleGraph V₁}
    (hH₁ : underlyingGraph G₁ ≤ H₁) (g₁ : Copy (completeGraph (Fin 3)) H₁)
    (hpl : H₁.IsWagnerPlanar) (N : ProjectionNetwork) :
    (underlyingGraph (dirAmalg G₁ N.digraph g₁ projTerm)).IsWagnerPlanar := by
  let u₁ := (seg1Endpoints N).1
  let w₁ := (seg1Endpoints N).2
  let u₂ := (seg2Endpoints N).1
  let w₂ := (seg2Endpoints N).2
  let t₀ := targetBase N
  let t₁ := targetAux N
  -- Build a 4-step `addParallelSubdiv` supergraph `H₅` of `H₁`, preserving `IsWagnerPlanar`.
  let H₂ := addParallelSubdiv H₁ (g₁ u₁) (g₁ w₁)
  have hpl₂ : H₂.IsWagnerPlanar :=
    isWagnerPlanar_addParallelSubdiv (g₁.toHom.map_rel (seg1Endpoints_ne N)) hpl
  let H₃ := addParallelSubdiv H₂ (some (g₁ u₂)) (some (g₁ w₂))
  have hpl₃ : H₃.IsWagnerPlanar :=
    isWagnerPlanar_addParallelSubdiv (g₁.toHom.map_rel (seg2Endpoints_ne N)) hpl₂
  let H₄ := addParallelSubdiv H₃ (some (some (g₁ t₀))) (some (some (g₁ t₁)))
  have hpl₄ : H₄.IsWagnerPlanar :=
    isWagnerPlanar_addParallelSubdiv (g₁.toHom.map_rel (targetBase_ne_targetAux N)) hpl₃
  let H₅ := addParallelSubdiv H₄ none (some (some (some (g₁ t₀))))
  have hpl₅ : H₅.IsWagnerPlanar :=
    isWagnerPlanar_addParallelSubdiv (show H₄.Adj none (some (some (some (g₁ t₀)))) from Or.inl rfl)
      hpl₄
  -- Map `Quotient (amalgSetoid g₁ projTerm)` injectively into the vertex type of `H₅`.
  let embSum : V₁ ⊕ Fin 7 → Option (Option (Option (Option V₁)))
    | Sum.inl x => some (some (some (some x)))
    | Sum.inr v =>
        if h : v.val < 3 then some (some (some (some (g₁ ⟨v.val, h⟩))))
        else if v = 3 then none
        else if v = 4 then some (some (some none))
        else if v = 5 then some (some none)
        else some none
  have hemb_wd : ∀ a b : V₁ ⊕ Fin 7, amalgSetoid g₁ projTerm a b → embSum a = embSum b := by
    intro a b h
    rcases (SimpleGraph.amalgSetoid_rel_iff_of_injective g₁.injective projTerm_injective).mp h with
      rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rfl
    · simp [embSum, projTerm_val, i.isLt]
    · simp [embSum, projTerm_val, i.isLt]
  let emb : Quotient (amalgSetoid g₁ projTerm) → Option (Option (Option (Option V₁))) :=
    Quotient.lift embSum hemb_wd
  have hemb_inl : ∀ x : V₁, emb (amalgInl g₁ projTerm x) = some (some (some (some x))) := by
    intro x; rw [SimpleGraph.amalgInl_def]; rfl
  have hemb_inr : ∀ v : Fin 7, emb (amalgInr g₁ projTerm v) = embSum (Sum.inr v) := by
    intro v; rw [SimpleGraph.amalgInr_def]; rfl
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    induction a using Quotient.ind with
    | _ a =>
      induction b using Quotient.ind with
      | _ b =>
        change embSum a = embSum b at hab
        cases a with
        | inl x =>
          cases b with
          | inl y =>
            have hxy : x = y := by simpa [embSum] using hab
            rw [hxy]
          | inr v =>
            by_cases hv : v.val < 3
            · let r : Fin 3 := ⟨v.val, hv⟩
              have hv_eq : v = projTerm r := Fin.ext rfl
              have hx : x = g₁ r := by simpa [embSum, hv, r] using hab
              have hq := SimpleGraph.amalgInl_apply_f₁_eq_amalgInr g₁ projTerm r
              rw [SimpleGraph.amalgInl_def, SimpleGraph.amalgInr_def] at hq
              rw [hx, hv_eq]
              exact hq
            · simp only [embSum, eq_false hv, ↓reduceDIte] at hab
              split_ifs at hab <;> simp at hab
        | inr u =>
          cases b with
          | inl y =>
            by_cases hu : u.val < 3
            · let r : Fin 3 := ⟨u.val, hu⟩
              have hu_eq : u = projTerm r := Fin.ext rfl
              have hy : g₁ r = y := by simpa [embSum, hu, r] using hab
              have hq := SimpleGraph.amalgInl_apply_f₁_eq_amalgInr g₁ projTerm r
              rw [SimpleGraph.amalgInl_def, SimpleGraph.amalgInr_def] at hq
              rw [← hy, hu_eq]
              exact hq.symm
            · simp only [embSum, eq_false hu, ↓reduceDIte] at hab
              split_ifs at hab <;> simp at hab
          | inr v =>
            by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
            · have hEq : g₁ ⟨u.val, hu⟩ = g₁ ⟨v.val, hv⟩ := by simpa [embSum, hu, hv] using hab
              have huv : u = v :=
                Fin.ext (congrArg (fun z : Fin 3 ↦ z.val) (g₁.injective hEq))
              rw [huv]
            · simp only [embSum, hu, ↓reduceDIte, eq_false hv] at hab
              split_ifs at hab <;> simp at hab
            · simp only [embSum, eq_false hu, hv, ↓reduceDIte] at hab
              split_ifs at hab <;> simp at hab
            · fin_cases u <;> fin_cases v <;> simp_all [embSum]
  have hemb_adj : ∀ a b : Quotient (amalgSetoid g₁ projTerm),
      (underlyingGraph (dirAmalg G₁ N.digraph g₁ projTerm)).Adj a b → H₅.Adj (emb a) (emb b) := by
    have hdir : ∀ x y : Quotient (amalgSetoid g₁ projTerm),
        x ≠ y → (dirAmalg G₁ N.digraph g₁ projTerm).Adj x y → H₅.Adj (emb x) (emb y) := by
      rintro x y hne (⟨a, b, hab, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
      · have hab_ne : a ≠ b := fun h ↦ hne (by rw [h])
        rw [hemb_inl, hemb_inl]
        exact hH₁ ⟨hab_ne, Or.inl hab⟩
      · have hseg_adj : ∀ {a b : Fin 3} {s : Fin 7} {p : ZMod 2},
            a ≠ b →
            (s = 4 ∧ a = u₁ ∧ b = w₁ ∨ s = 5 ∧ a = u₂ ∧ b = w₂) →
            segAdj (projTerm a) (projTerm b) s p u v →
            H₅.Adj (emb (amalgInr g₁ projTerm u)) (emb (amalgInr g₁ projTerm v)) := by
          intro a b s p hab hs hstep
          rcases segAdj_dest_cases hstep with ⟨_, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · rw [hemb_inr, hemb_inr]
            simp only [embSum, projTerm_val, a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
            exact g₁.toHom.map_rel hab
          · rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rw [hemb_inr, hemb_inr]
              simp only [embSum, projTerm_val, u₁.isLt, ↓reduceDIte, Fin.eta]
              exact Or.inl rfl
            · rw [hemb_inr, hemb_inr]
              simp only [embSum, projTerm_val, u₂.isLt, ↓reduceDIte, Fin.eta]
              exact Or.inl rfl
          · rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rw [hemb_inr, hemb_inr]
              simp only [embSum, projTerm_val, w₁.isLt, ↓reduceDIte, Fin.eta]
              exact Or.inr rfl
            · rw [hemb_inr, hemb_inr]
              simp only [embSum, projTerm_val, w₂.isLt, ↓reduceDIte, Fin.eta]
              exact Or.inr rfl
        have ht_adj : ∀ {p : ZMod 2},
            segAdj (projTerm t₀) projTarget 6 p u v →
            H₅.Adj (emb (amalgInr g₁ projTerm u)) (emb (amalgInr g₁ projTerm v)) := by
          intro p hstep
          rcases segAdj_dest_cases hstep with ⟨_, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · rw [hemb_inr, hemb_inr]
            simp only [embSum, projTerm_val, projTarget_eq, t₀.isLt, ↓reduceDIte, Fin.eta]
            exact Or.inr rfl
          · rw [hemb_inr, hemb_inr]
            simp only [embSum, projTerm_val, t₀.isLt, ↓reduceDIte, Fin.eta]
            exact Or.inl rfl
          · rw [hemb_inr, hemb_inr]
            simp only [embSum, projTarget_eq]
            exact Or.inl rfl
        cases N with
        | type1 i p₁ => exact ht_adj huv
        | type2 i j hij p₁ p₂ =>
          rcases huv with h1 | h2
          · exact hseg_adj hij (Or.inl ⟨rfl, rfl, rfl⟩) h1
          · exact ht_adj h2
        | type3 i j k hij hjk hik p₁ p₂ p₃ =>
          rcases huv with h1 | h2 | h3
          · exact hseg_adj hij (Or.inl ⟨rfl, rfl, rfl⟩) h1
          · exact hseg_adj hjk (Or.inr ⟨rfl, rfl, rfl⟩) h2
          · exact ht_adj h3
        | type4 i j k hij hjk hik p₁ p₂ =>
          rcases huv with h1 | h2
          · exact hseg_adj hij (Or.inl ⟨rfl, rfl, rfl⟩) h1
          · exact ht_adj h2
    intro a b ⟨hne, hadj⟩
    rcases hadj with h | h
    · exact hdir a b hne h
    · exact (hdir b a hne.symm h).symm
  let c : Copy (underlyingGraph (dirAmalg G₁ N.digraph g₁ projTerm)) H₅ :=
    ⟨{ toFun := emb, map_rel' := fun hadj ↦ hemb_adj _ _ hadj }, hemb_inj⟩
  exact isWagnerPlanar_of_copy c hpl₅

private def star4 : SimpleGraph (Fin 4) where
  Adj x y := (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private lemma star4_isTree : star4.IsTree := by
  constructor
  · refine SimpleGraph.Connected.mk (fun a b ↦ ?_)
    have h0 : ∀ x : Fin 4, star4.Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
    exact (h0 a).symm.trans (h0 b)
  · intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at h3
    | @cons _ v _ huv rest =>
      cases rest with
      | nil => simp at h3
      | @cons _ w _ hvw rest' =>
        cases rest' with
        | nil => simp at h3
        | @cons _ z _ hwz rest'' =>
          have hnd : (v :: w :: z :: rest''.support.tail).Nodup := by
            have := hc.support_nodup
            simpa using this
          by_cases hu : u = 0
          · subst hu
            have hv0 : v ≠ 0 := by
              rcases huv with ⟨_, h⟩ | ⟨_, hne⟩
              · exact h
              · exact absurd rfl hne
            have hw0 : w = 0 := by
              rcases hvw with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hv0
              · exact h
            subst hw0
            have h0_mem : (0 : Fin 4) ∈ z :: rest''.support.tail := by
              cases rest'' with
              | nil => exact List.mem_cons_self
              | cons _ p => exact List.mem_cons_of_mem _ (SimpleGraph.Walk.end_mem_support p)
            have hnd_w := List.nodup_cons.mp (List.nodup_cons.mp hnd).2
            exact hnd_w.1 h0_mem
          · have hv0 : v = 0 := by
              rcases huv with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hu
              · exact h
            subst hv0
            have hw0 : w ≠ 0 := by
              rcases hvw with ⟨_, h⟩ | ⟨_, hne⟩
              · exact h
              · exact absurd rfl hne
            have hz0 : z = 0 := by
              rcases hwz with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hw0
              · exact h
            subst hz0
            exact (List.nodup_cons.mp hnd).1 (by simp)

/-- Supergraph of `underlyingGraph N.digraph` adding the virtual 3-clique on `{0, 1, 2}`. -/
private def projWithClique (N : ProjectionNetwork) : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ ((underlyingGraph N.digraph).Adj x y ∨ (x.val < 3 ∧ y.val < 3))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma projWithClique_hasTreewidthLe_two (N : ProjectionNetwork) :
    (projWithClique N).HasTreewidthLe 2 := by
  let u₁ := (seg1Endpoints N).1
  let w₁ := (seg1Endpoints N).2
  let u₂ := (seg2Endpoints N).1
  let w₂ := (seg2Endpoints N).2
  let t₀ := targetBase N
  let X : Fin 4 → Set (Fin 7)
    | 0 => {0, 1, 2}
    | 1 => {projTerm u₁, projTerm w₁, 4}
    | 2 => {projTerm u₂, projTerm w₂, 5}
    | 3 => {projTerm t₀, 6, 3}
  refine ⟨4, star4, X, ⟨star4_isTree, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v
    · exact ⟨0, by simp [X]⟩
    · exact ⟨0, by simp [X]⟩
    · exact ⟨0, by simp [X]⟩
    · exact ⟨3, by simp [X]⟩
    · exact ⟨1, by simp [X]⟩
    · exact ⟨2, by simp [X]⟩
    · exact ⟨3, by simp [X]⟩
  · rintro x y ⟨hne, hadj | ⟨hx3, hy3⟩⟩
    · have hdir : ∀ u v : Fin 7, N.digraph.Adj u v → ∃ b : Fin 4, u ∈ X b ∧ v ∈ X b := by
        intro u v huv
        have hseg1 : ∀ {p : ZMod 2}, segAdj (projTerm u₁) (projTerm w₁) 4 p u v →
            ∃ b : Fin 4, u ∈ X b ∧ v ∈ X b := fun h ↦ by
          rcases segAdj_dest_cases h with ⟨_, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
            exact ⟨1, by simp [X]⟩
        have hseg2 : ∀ {p : ZMod 2}, segAdj (projTerm u₂) (projTerm w₂) 5 p u v →
            ∃ b : Fin 4, u ∈ X b ∧ v ∈ X b := fun h ↦ by
          rcases segAdj_dest_cases h with ⟨_, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
            exact ⟨2, by simp [X]⟩
        have hseg3 : ∀ {p : ZMod 2}, segAdj (projTerm t₀) projTarget 6 p u v →
            ∃ b : Fin 4, u ∈ X b ∧ v ∈ X b := fun h ↦ by
          rcases segAdj_dest_cases h with ⟨_, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
            exact ⟨3, by simp [X, projTarget_eq]⟩
        cases N with
        | type1 _ _ => exact hseg3 huv
        | type2 _ _ _ _ _ => rcases huv with h | h <;> [exact hseg1 h; exact hseg3 h]
        | type3 _ _ _ _ _ _ _ _ _ =>
          rcases huv with h | h | h
          · exact hseg1 h
          · exact hseg2 h
          · exact hseg3 h
        | type4 _ _ _ _ _ _ _ _ => rcases huv with h | h <;> [exact hseg1 h; exact hseg3 h]
      rcases hadj.2 with h | h
      · exact hdir x y h
      · obtain ⟨b, h1, h2⟩ := hdir y x h
        exact ⟨b, h2, h1⟩
    · refine ⟨0, ?_, ?_⟩ <;>
      · fin_cases x <;> fin_cases y <;> simp_all [X]
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hv3 : v.val < 3
    · have hv0 : v ∈ X 0 := by fin_cases v <;> simp_all [X]
      have hreach : ∀ (c : Fin 4) (hc : v ∈ X c),
          (star4.induce {d | v ∈ X d}).Reachable ⟨0, hv0⟩ ⟨c, hc⟩ := by
        intro c hc
        by_cases hc0 : c = 0
        · subst hc0; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (show star4.Adj 0 c from Or.inl ⟨rfl, hc0⟩)
      exact (hreach a ha).symm.trans (hreach b hb)
    · have hbag : ∀ d : Fin 4, v ∈ X d → d = if v = 4 then 1 else if v = 5 then 2 else 3 := by
        intro d hd
        fin_cases d <;> simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
        · rcases hd with rfl | rfl | rfl <;> exact absurd (by decide) hv3
        · rcases hd with h | h | rfl
          · exact absurd (by rw [h]; exact u₁.isLt) hv3
          · exact absurd (by rw [h]; exact w₁.isLt) hv3
          · rfl
        · rcases hd with h | h | rfl
          · exact absurd (by rw [h]; exact u₂.isLt) hv3
          · exact absurd (by rw [h]; exact w₂.isLt) hv3
          · rfl
        · rcases hd with h | rfl | rfl
          · exact absurd (by rw [h]; exact t₀.isLt) hv3
          · rfl
          · rfl
      have huniq : a = b := (hbag a ha).trans (hbag b hb).symm
      subst huniq
      exact SimpleGraph.Reachable.refl _
  · intro b
    refine ⟨Set.toFinite _, ?_⟩
    have hcard3 : ∀ x y z : Fin 7, ({x, y, z} : Set (Fin 7)).ncard ≤ 3 := fun x y z ↦ by
      calc ({x, y, z} : Set (Fin 7)).ncard
          ≤ ({y, z} : Set (Fin 7)).ncard + 1 := Set.ncard_insert_le x {y, z}
        _ ≤ ({z} : Set (Fin 7)).ncard + 1 + 1 := by
            have := Set.ncard_insert_le y ({z} : Set (Fin 7)); omega
        _ = 3 := by simp
    fin_cases b <;> exact hcard3 _ _ _

/-- **`Lemma lem:proj_prop` Part 2 — Treewidth (`main.tex:1164-1166`, `1182-1183`)**: attaching any
projection network `N` along a 3-clique `g₁` preserves every treewidth upper bound `k ≥ 2`. -/
theorem lem_proj_prop_part2_treewidth {G₁ : Digraph V₁} {H₁ : SimpleGraph V₁}
    (hH₁ : underlyingGraph G₁ ≤ H₁) (g₁ : Copy (completeGraph (Fin 3)) H₁)
    {k : ℕ} (hk : 2 ≤ k) (htw : H₁.HasTreewidthLe k) (N : ProjectionNetwork) :
    (underlyingGraph (dirAmalg G₁ N.digraph g₁ projTerm)).HasTreewidthLe k := by
  let g₂ : Copy (completeGraph (Fin 3)) (projWithClique N) :=
    ⟨{ toFun := projTerm
       map_rel' := fun {a b} hab ↦ ⟨projTerm_injective.ne hab, Or.inr ⟨a.isLt, b.isLt⟩⟩ },
     projTerm_injective⟩
  have hle₂ : underlyingGraph N.digraph ≤ projWithClique N :=
    fun _ _ h ↦ ⟨h.1, Or.inl h⟩
  exact hasTreewidthLe_dirAmalg hH₁ hle₂ g₁ g₂ htw ((projWithClique_hasTreewidthLe_two N).mono hk)

/-! ### 6. Recursive projection-set union property (`main.tex:1199-1202`) -/

private lemma leftTrace_exists_append_last {W : Type*} {f₁ : Fin 3 → V₁} {g₂ : Fin 3 → W}
    (hf₁ : Function.Injective f₁) (hg₂ : Function.Injective g₂) {a : V₁}
    {l : List (Quotient (amalgSetoid f₁ g₂))} (hl : l.getLast? = some (amalgInl f₁ g₂ a)) :
    ∃ pre : List V₁, leftTrace hf₁ hg₂ l = pre ++ [a] := by
  have hne : l ≠ [] := by intro h; simp [h] at hl
  have heq : l = l.dropLast ++ [amalgInl f₁ g₂ a] := by
    rw [List.getLast?_eq_some_getLast hne] at hl
    have hgl := Option.some.inj hl
    conv_lhs => rw [← List.dropLast_append_getLast hne, hgl]
  rw [heq, leftTrace_append]
  exact ⟨leftTrace hf₁ hg₂ l.dropLast, by simpa using leftTrace_map_amalgInl hf₁ hg₂ [a]⟩

private lemma indexOf_le_of_leftTrace_eq {W₁ W₂ : Type*}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → W₁} {f₂' : Fin 3 → W₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (hf₂' : Function.Injective f₂')
    {P : List (Quotient (amalgSetoid f₁ f₂))} {P' : List (Quotient (amalgSetoid f₁ f₂'))}
    (htrace : leftTrace hf₁ hf₂' P' = leftTrace hf₁ hf₂ P)
    {G : Digraph (Quotient (amalgSetoid f₁ f₂))} {G' : Digraph (Quotient (amalgSetoid f₁ f₂'))}
    {s : V₁} {t : W₁} {t' : W₂}
    (hP : G.IsDipath (amalgInl f₁ f₂ s) (amalgInr f₁ f₂ t) P)
    (hP' : G'.IsDipath (amalgInl f₁ f₂' s) (amalgInr f₁ f₂' t') P')
    {a b : V₁}
    (hsplit : ∃ Q₁ Q₂ : List (Quotient (amalgSetoid f₁ f₂)),
      G.IsDipath (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ a) Q₁ ∧
      G.IsDipath (amalgInl f₁ f₂ a) (amalgInr f₁ f₂ t) Q₂ ∧
      Q₁ ++ Q₂.tail = P ∧ amalgInl f₁ f₂ b ∈ Q₂) :
    ∃ Q₁' Q₂' : List (Quotient (amalgSetoid f₁ f₂')),
      G'.IsDipath (amalgInl f₁ f₂' s) (amalgInl f₁ f₂' a) Q₁' ∧
      G'.IsDipath (amalgInl f₁ f₂' a) (amalgInr f₁ f₂' t') Q₂' ∧
      Q₁' ++ Q₂'.tail = P' ∧
      (∀ x, x ∈ Q₁' → x ∈ Q₂' → x = amalgInl f₁ f₂' a) ∧
      (∀ x, x ∈ P' ↔ x ∈ Q₁' ∨ x ∈ Q₂') ∧
      pathParity P' = pathParity Q₁' + pathParity Q₂' ∧
      amalgInl f₁ f₂' b ∈ Q₂' := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hcat, hbQ₂⟩ := hsplit
  have haP : amalgInl f₁ f₂ a ∈ P := by
    rw [← hcat]; exact List.mem_append_left _ (isDipath_end_mem hQ₁)
  have haP' : amalgInl f₁ f₂' a ∈ P' := by
    rw [← mem_leftTrace_iff hf₁ hf₂', htrace, mem_leftTrace_iff hf₁ hf₂]; exact haP
  obtain ⟨Q₁', Q₂', hQ₁', hQ₂', hcat', hdisj', hmem', hpar'⟩ := isDipath_split_at hP' haP'
  refine ⟨Q₁', Q₂', hQ₁', hQ₂', hcat', hdisj', hmem', hpar', ?_⟩
  by_cases hab : a = b
  · subst hab; exact isDipath_start_mem hQ₂'
  · -- Since `b ∈ Q₂` (`b ≠ a`), `b` appears AFTER `a` in `leftTrace P = leftTrace P'`, hence in
    -- `Q₂'.tail`!
    have hbP : amalgInl f₁ f₂ b ∈ P := by
      rcases hQ₂_eq : Q₂ with _ | ⟨u, us⟩
      · exact absurd hQ₂_eq (isDipath_ne_nil hQ₂)
      · have hu : u = amalgInl f₁ f₂ a := Option.some.inj (by simpa [hQ₂_eq] using hQ₂.2.1)
        subst hu
        rw [hQ₂_eq] at hbQ₂ hcat
        rcases List.mem_cons.mp hbQ₂ with hba | hbus
        · exact absurd (SimpleGraph.amalgInl_injective hf₁ hf₂ hba).symm hab
        · rw [← hcat]; exact List.mem_append_right _ hbus
    have hbP' : amalgInl f₁ f₂' b ∈ P' := by
      rw [← mem_leftTrace_iff hf₁ hf₂', htrace, mem_leftTrace_iff hf₁ hf₂]; exact hbP
    -- Prove by contradiction that `amalgInl b ∉ Q₁'`.
    by_contra hb_not2
    have hb1' : amalgInl f₁ f₂' b ∈ Q₁' := ((hmem' _).mp hbP').resolve_right hb_not2
    -- Split `leftTrace P` at `a` in two ways: from `Q₁ ++ Q₂.tail` and from `Q₁' ++ Q₂'.tail`.
    have htr1 : leftTrace hf₁ hf₂ P =
        leftTrace hf₁ hf₂ Q₁ ++ leftTrace hf₁ hf₂ Q₂.tail := by
      rw [← hcat, leftTrace_append]
    have htr2 : leftTrace hf₁ hf₂' P' =
        leftTrace hf₁ hf₂' Q₁' ++ leftTrace hf₁ hf₂' Q₂'.tail := by
      rw [← hcat', leftTrace_append]
    have ha_in_Q1 : a ∈ leftTrace hf₁ hf₂ Q₁ :=
      (mem_leftTrace_iff hf₁ hf₂ Q₁ a).mpr (isDipath_end_mem hQ₁)
    have ha_in_Q1' : a ∈ leftTrace hf₁ hf₂' Q₁' :=
      (mem_leftTrace_iff hf₁ hf₂' Q₁' a).mpr (isDipath_end_mem hQ₁')
    have hb_in_Q2t : b ∈ leftTrace hf₁ hf₂ Q₂.tail := by
      rw [mem_leftTrace_iff hf₁ hf₂]
      rcases hQ₂_eq : Q₂ with _ | ⟨u, us⟩
      · exact absurd hQ₂_eq (isDipath_ne_nil hQ₂)
      · have hu : u = amalgInl f₁ f₂ a := Option.some.inj (by simpa [hQ₂_eq] using hQ₂.2.1)
        subst hu
        rw [hQ₂_eq] at hbQ₂
        rcases List.mem_cons.mp hbQ₂ with hba | hbus
        · exact absurd (SimpleGraph.amalgInl_injective hf₁ hf₂ hba).symm hab
        · exact hbus
    have hb_in_Q1' : b ∈ leftTrace hf₁ hf₂' Q₁' :=
      (mem_leftTrace_iff hf₁ hf₂' Q₁' b).mpr hb1'
    -- Notice `a` is the LAST element of BOTH `leftTrace Q₁` and `leftTrace Q₁'`!
    obtain ⟨pre1, hpre1⟩ := leftTrace_exists_append_last hf₁ hf₂ hQ₁.2.2.1
    obtain ⟨pre2, hpre2⟩ := leftTrace_exists_append_last hf₁ hf₂' hQ₁'.2.2.1
    have htr_eq : pre1 ++ a :: leftTrace hf₁ hf₂ Q₂.tail =
        pre2 ++ a :: leftTrace hf₁ hf₂' Q₂'.tail := by
      have := htrace.symm
      rw [htr1, htr2, hpre1, hpre2] at this
      simpa [List.append_assoc] using this
    have hnd_tr : (pre1 ++ a :: leftTrace hf₁ hf₂ Q₂.tail).Nodup := by
      have := leftTrace_nodup hf₁ hf₂ hP.1
      rw [htr1, hpre1] at this
      simpa [List.append_assoc] using this
    have hpre_eq : pre1 = pre2 := by
      have ha1 : a ∉ pre1 := by
        rw [List.nodup_append] at hnd_tr
        exact fun hm ↦ hnd_tr.2.2 a hm a List.mem_cons_self rfl
      have ha2 : a ∉ pre2 := by
        have hnd2 : (pre2 ++ a :: leftTrace hf₁ hf₂' Q₂'.tail).Nodup := htr_eq ▸ hnd_tr
        rw [List.nodup_append] at hnd2
        exact fun hm ↦ hnd2.2.2 a hm a List.mem_cons_self rfl
      clear htr1 htr2 hpre1 hpre2 ha_in_Q1 ha_in_Q1' hb_in_Q2t hb_in_Q1' hQ₁ hQ₂ hQ₁' hQ₂'
        hcat hcat' hdisj' hmem' hpar' hP hP' htrace hbP hbP' hb1' hb_not2
      induction pre1 generalizing pre2 with
      | nil =>
        cases pre2 with
        | nil => rfl
        | cons x xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at htr_eq
          exact absurd (htr_eq.1 ▸ List.mem_cons_self) ha2
      | cons y ys ih =>
        cases pre2 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at htr_eq
          exact absurd (htr_eq.1.symm ▸ List.mem_cons_self) ha1
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at htr_eq
          rcases htr_eq with ⟨rfl, htail⟩
          have hnd' := (List.nodup_cons.mp hnd_tr).2
          rw [ih xs htail hnd' (fun hm ↦ ha1 (List.mem_cons_of_mem _ hm))
            (fun hm ↦ ha2 (List.mem_cons_of_mem _ hm))]
    rw [hpre2, ← hpre_eq] at hb_in_Q1'
    rcases List.mem_append.mp hb_in_Q1' with hb_pre1 | hb_a
    · exact (List.nodup_append.mp hnd_tr).2.2 b hb_pre1 b (List.mem_cons_of_mem _ hb_in_Q2t) rfl
    · simp only [List.mem_singleton] at hb_a
      exact hab hb_a.symm

/-- Either `P₁ : s₁ → t₁` lifts wholly into `G₁`, or a disjoint pair `(P₁ : s₁ → t₁, P₂ : s₂ → t)`
crosses the 3-vertex separator in a unique Type-4 pattern `(a, b, c)`. -/
private lemma disjoint_pair_amalg_decomp {W : Type*} {G₁ : Digraph V₁} {G₂ : Digraph W}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → W} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {s₁ t₁ s₂ : V₁} {t : W} (ht : t ∉ Set.range f₂)
    {P₁ P₂ : List (Quotient (amalgSetoid f₁ f₂))}
    (hP₁ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s₁) (amalgInl f₁ f₂ t₁) P₁)
    (hP₂ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s₂) (amalgInr f₁ f₂ t) P₂)
    (hdisj12 : ∀ x, x ∈ P₁ → x ∈ P₂ → False) :
    (∃ Q₁ : List V₁, G₁.IsDipath s₁ t₁ Q₁ ∧ P₁ = Q₁.map (amalgInl f₁ f₂)) ∨
    (∃ (a b c : Fin 3) (_ : a ≠ b) (_ : b ≠ c) (_ : a ≠ c)
        (Qa1 Qb1 Qa2 : List V₁) (Qm₁ Qm₂ : List W),
      G₁.IsDipath s₁ (f₁ a) Qa1 ∧ G₁.IsDipath (f₁ b) t₁ Qb1 ∧ G₁.IsDipath s₂ (f₁ c) Qa2 ∧
      G₂.IsDipath (f₂ a) (f₂ b) Qm₁ ∧ G₂.IsDipath (f₂ c) t Qm₂ ∧
      (∀ x, x ∈ Qa1 → x ∈ Qb1 → False) ∧
      (∀ x, (x ∈ Qa1 ∨ x ∈ Qb1) → x ∈ Qa2 → False) ∧
      (∀ x, x ∈ Qm₁ → x ∈ Qm₂ → False) ∧
      f₁ b ∉ Qa1 ∧ f₁ a ∉ Qb1 ∧
      pathParity P₁ = pathParity Qa1 + pathParity Qm₁ + pathParity Qb1 ∧
      pathParity P₂ = pathParity Qa2 + pathParity Qm₂) := by
  classical
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  by_cases hQ₁_in1 : ∃ Q₁ : List V₁, G₁.IsDipath s₁ t₁ Q₁ ∧ P₁ = Q₁.map (amalgInl f₁ f₂)
  · exact Or.inl hQ₁_in1
  · right
    let isT : Quotient (amalgSetoid f₁ f₂) → Prop :=
      fun z ↦ ∃ r : Fin 3, amalgInl f₁ f₂ (f₁ r) = z
    obtain ⟨_, R_a, R_b, ⟨c, rfl⟩, hR_a, hR_b, _, hRa_T, _, hmem_ab2, hpar_2⟩ :=
      split_dipath_at_first isT hP₂ (dirAmalg_path_hits_sep hf₁ hf₂ ht hP₂)
    have hP₁_hitsT : ∃ z ∈ P₁, isT z := by
      by_contra hno
      have hno_int : ∀ z ∈ P₁, isT z → z = amalgInl f₁ f₂ s₁ ∨ z = amalgInl f₁ f₂ t₁ :=
        fun z hz hT ↦ absurd ⟨z, hz, hT⟩ hno
      rcases dirAmalg_segment_pure hf₁ hf₂ hP₁ hno_int with
        ⟨x₁, y₁, Q₁, hQ₁, hEq⟩ | ⟨_, _, Q₂, hQ₂, hEq⟩
      · have hx : x₁ = s₁ := hinjL (Option.some.inj
          (by simpa [hEq, List.head?_map, hQ₁.2.1] using hP₁.2.1))
        have hy : y₁ = t₁ := hinjL (Option.some.inj
          (by simpa [hEq, List.getLast?_map, hQ₁.2.2.1] using hP₁.2.2.1))
        subst hx; subst hy
        exact hQ₁_in1 ⟨Q₁, hQ₁, hEq⟩
      · have hhead := hP₁.2.1
        rw [hEq, List.head?_map, hQ₂.2.1] at hhead
        obtain ⟨r, hr, _⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (Option.some.inj hhead).symm
        exact hno ⟨amalgInl f₁ f₂ s₁, isDipath_start_mem hP₁, r, by rw [hr]⟩
    obtain ⟨_, A₁, Rest₁, ⟨a, rfl⟩, hA₁, hRest₁, hcat_a, hA₁_T, hdisj_a, hmem_a, hpar_a⟩ :=
      split_dipath_at_first isT hP₁ hP₁_hitsT
    have hac : a ≠ c := fun h ↦ by
      subst h
      exact hdisj12 _ ((hmem_a _).mpr (Or.inl (isDipath_end_mem hA₁)))
        ((hmem_ab2 _).mpr (Or.inl (isDipath_end_mem hR_a)))
    let b := thirdFin3 a c
    have hb_ne := thirdFin3_ne hac
    have hfin3 : ∀ r : Fin 3, r = a ∨ r = b ∨ r = c := eq_or_third_or_eq hac
    have hc_nP1 : amalgInl f₁ f₂ (f₁ c) ∉ P₁ := fun hm ↦
      hdisj12 _ hm ((hmem_ab2 _).mpr (Or.inl (isDipath_end_mem hR_a)))
    have hlift_from_term : ∀ {u : Fin 3} {L : List (Quotient (amalgSetoid f₁ f₂))},
        (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ (f₁ u)) (amalgInl f₁ f₂ t₁) L →
        (∀ z ∈ L, isT z → z = amalgInl f₁ f₂ (f₁ u)) →
        ∃ Qb : List V₁, G₁.IsDipath (f₁ u) t₁ Qb ∧ L = Qb.map (amalgInl f₁ f₂) := by
      intro u L hL hLT
      by_cases ht1 : t₁ = f₁ u
      · have hLeq : L = [amalgInl f₁ f₂ (f₁ u)] := by
          rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · exact absurd rfl (isDipath_ne_nil hL)
          · have hx : x = amalgInl f₁ f₂ (f₁ u) := Option.some.inj hL.2.1; subst hx; rfl
          · exfalso
            have hx : x = amalgInl f₁ f₂ (f₁ u) := Option.some.inj hL.2.1; subst hx
            exact (List.nodup_cons.mp hL.1).1 (List.mem_of_getLast? (by simpa [ht1] using hL.2.2.1))
        rw [ht1]; exact ⟨[f₁ u], isDipath_singleton G₁ (f₁ u), hLeq⟩
      · rcases dirAmalg_segment_pure hf₁ hf₂ hL (fun z hz hT ↦ Or.inl (hLT z hz hT)) with
          ⟨x₁, y₁, Qb, hQb, hEq⟩ | ⟨_, _, Qb, hQb, hEq⟩
        · have hx : x₁ = f₁ u := hinjL (Option.some.inj
            (by simpa [hEq, List.head?_map, hQb.2.1] using hL.2.1))
          have hy : y₁ = t₁ := hinjL (Option.some.inj
            (by simpa [hEq, List.getLast?_map, hQb.2.2.1] using hL.2.2.1))
          subst hx; subst hy; exact ⟨Qb, hQb, hEq⟩
        · exfalso
          have hlast := hL.2.2.1
          rw [hEq, List.getLast?_map, hQb.2.2.1] at hlast
          obtain ⟨r, hr, _⟩ :=
            (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (Option.some.inj hlast).symm
          exact ht1 (hinjL (hLT _ (isDipath_end_mem hL) ⟨r, by rw [hr]⟩))
    have hb_in_Rest1 : amalgInl f₁ f₂ (f₁ b) ∈ Rest₁ := by
      by_contra hnb
      have hRest1_T : ∀ z ∈ Rest₁, isT z → z = amalgInl f₁ f₂ (f₁ a) := by
        intro z hz hTz
        obtain ⟨r, rfl⟩ := hTz
        rcases hfin3 r with rfl | rfl | rfl
        · rfl
        · exact absurd hz hnb
        · exact absurd ((hmem_a _).mpr (Or.inr hz)) hc_nP1
      obtain ⟨Qa, hQa, hQa_eq⟩ := dirAmalg_segment_left hf₁ hf₂ hA₁ hA₁_T
      obtain ⟨Qb, hQb, hQb_eq⟩ := hlift_from_term hRest₁ hRest1_T
      have hdisj_ab : ∀ x, x ∈ Qa → x ∈ Qb → x = f₁ a := fun x h1 h2 ↦
        hinjL (hdisj_a _ (by rw [hQa_eq]; exact List.mem_map_of_mem h1)
          (by rw [hQb_eq]; exact List.mem_map_of_mem h2))
      obtain ⟨hcat_ab, _⟩ := isDipath_append_of_inter_eq hQa hQb hdisj_ab
      exact hQ₁_in1 ⟨Qa ++ Qb.tail, hcat_ab, by
        rw [← hcat_a, hQa_eq, hQb_eq, List.map_append, List.map_tail]⟩
    obtain ⟨M₁, B₁, hM₁, hB₁, hcat_b, hdisj_b, hmem_b, hpar_b⟩ :=
      isDipath_split_at hRest₁ hb_in_Rest1
    obtain ⟨Qa1, hQa1, hQa1_eq⟩ := dirAmalg_segment_left hf₁ hf₂ hA₁ hA₁_T
    have ha_nB1 : amalgInl f₁ f₂ (f₁ a) ∉ B₁ := fun hm ↦
      hb_ne.1 (hf₁ (hinjL (hdisj_b _ (isDipath_start_mem hM₁) hm).symm))
    have hB1_T : ∀ z ∈ B₁, isT z → z = amalgInl f₁ f₂ (f₁ b) := by
      intro z hz hTz
      obtain ⟨r, rfl⟩ := hTz
      rcases hfin3 r with rfl | rfl | rfl
      · exact absurd hz ha_nB1
      · rfl
      · exact absurd ((hmem_a _).mpr (Or.inr ((hmem_b _).mpr (Or.inr hz)))) hc_nP1
    obtain ⟨Qb1, hQb1, hQb1_eq⟩ := hlift_from_term hB₁ hB1_T
    have hM1_int : ∀ z ∈ M₁, isT z → z = amalgInl f₁ f₂ (f₁ a) ∨ z = amalgInl f₁ f₂ (f₁ b) := by
      intro z hz hTz
      obtain ⟨r, rfl⟩ := hTz
      rcases hfin3 r with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ((hmem_a _).mpr (Or.inr ((hmem_b _).mpr (Or.inl hz)))) hc_nP1
    have hM1_R : ∃ Qm₁ : List W, G₂.IsDipath (f₂ a) (f₂ b) Qm₁ ∧ M₁ = Qm₁.map (amalgInr f₁ f₂) := by
      rcases dirAmalg_segment_pure hf₁ hf₂ hM₁ hM1_int with
        ⟨x₁, y₁, Qm1, hQm1, hEq⟩ | ⟨x₂, y₂, Qm1, hQm1, hEq⟩
      · exfalso
        have hx : x₁ = f₁ a := hinjL (Option.some.inj
          (by simpa [hEq, List.head?_map, hQm1.2.1] using hM₁.2.1))
        have hy : y₁ = f₁ b := hinjL (Option.some.inj
          (by simpa [hEq, List.getLast?_map, hQm1.2.2.1] using hM₁.2.2.1))
        subst hx; subst hy
        have hd1 : ∀ x, x ∈ Qa1 → x ∈ Qm1 → x = f₁ a := fun x h1 h2 ↦
          hinjL (hdisj_a _ (by rw [hQa1_eq]; exact List.mem_map_of_mem h1)
            ((hmem_b _).mpr (Or.inl (by rw [hEq]; exact List.mem_map_of_mem h2))))
        obtain ⟨hc1, _⟩ := isDipath_append_of_inter_eq hQa1 hQm1 hd1
        have hd2 : ∀ x, x ∈ Qa1 ++ Qm1.tail → x ∈ Qb1 → x = f₁ b := by
          intro x hx1 hx2
          have hB1m : amalgInl f₁ f₂ x ∈ B₁ := by rw [hQb1_eq]; exact List.mem_map_of_mem hx2
          rcases List.mem_append.mp hx1 with ha | hm
          · have := hdisj_a _ (by rw [hQa1_eq]; exact List.mem_map_of_mem ha)
              ((hmem_b _).mpr (Or.inr hB1m))
            exact absurd (this ▸ hB1m) ha_nB1
          · have hM1m : amalgInl f₁ f₂ x ∈ M₁ := by
              rw [hEq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hm)
            exact hinjL (hdisj_b _ hM1m hB1m)
        obtain ⟨hc2, _⟩ := isDipath_append_of_inter_eq hc1 hQb1 hd2
        have hP1_cat : P₁ = A₁ ++ M₁.tail ++ B₁.tail := by
          rw [← hcat_a, ← hcat_b, List.tail_append_of_ne_nil (isDipath_ne_nil hM₁),
            List.append_assoc]
        exact hQ₁_in1 ⟨(Qa1 ++ Qm1.tail) ++ Qb1.tail, hc2, by
          rw [hP1_cat, hQa1_eq, hEq, hQb1_eq]; simp [List.map_append, List.map_tail]⟩
      · have hx : x₂ = f₂ a := hinjR ((Option.some.inj
          (by simpa [hEq, List.head?_map, hQm1.2.1] using hM₁.2.1)).trans
          (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ a))
        have hy : y₂ = f₂ b := hinjR ((Option.some.inj
          (by simpa [hEq, List.getLast?_map, hQm1.2.2.1] using hM₁.2.2.1)).trans
          (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ b))
        subst hx; subst hy
        exact ⟨Qm1, hQm1, hEq⟩
    obtain ⟨Qm₁, hQm₁, hQm₁_eq⟩ := hM1_R
    obtain ⟨Qa2, hQa2, hQa2_eq⟩ := dirAmalg_segment_left hf₁ hf₂ hR_a hRa_T
    have hRb_T : ∀ z ∈ R_b, isT z → z = amalgInl f₁ f₂ (f₁ c) := by
      intro z hz hTz
      obtain ⟨r, rfl⟩ := hTz
      rcases hfin3 r with rfl | rfl | rfl
      · exact absurd (hdisj12 _ ((hmem_a _).mpr (Or.inl (isDipath_end_mem hA₁)))
          ((hmem_ab2 _).mpr (Or.inr hz))) id
      · exact absurd (hdisj12 _ ((hmem_a _).mpr (Or.inr hb_in_Rest1))
          ((hmem_ab2 _).mpr (Or.inr hz))) id
      · rfl
    obtain ⟨Qm₂, hQm₂, hQm₂_eq, _⟩ := dirAmalg_segment_right_to_target hf₁ hf₂ ht hR_b hRb_T
    refine ⟨a, b, c, hb_ne.1.symm, hb_ne.2, hac, Qa1, Qb1, Qa2, Qm₁, Qm₂,
      hQa1, hQb1, hQa2, hQm₁, hQm₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x h1 h2
      have hB1m : amalgInl f₁ f₂ x ∈ B₁ := by rw [hQb1_eq]; exact List.mem_map_of_mem h2
      have := hdisj_a _ (by rw [hQa1_eq]; exact List.mem_map_of_mem h1)
        ((hmem_b _).mpr (Or.inr hB1m))
      exact ha_nB1 (this ▸ hB1m)
    · intro x hx1 hx2
      have hP1m : amalgInl f₁ f₂ x ∈ P₁ := by
        rcases hx1 with h | h
        · exact (hmem_a _).mpr (Or.inl (by rw [hQa1_eq]; exact List.mem_map_of_mem h))
        · exact (hmem_a _).mpr (Or.inr ((hmem_b _).mpr
            (Or.inr (by rw [hQb1_eq]; exact List.mem_map_of_mem h))))
      have hP2m : amalgInl f₁ f₂ x ∈ P₂ :=
        (hmem_ab2 _).mpr (Or.inl (by rw [hQa2_eq]; exact List.mem_map_of_mem hx2))
      exact hdisj12 _ hP1m hP2m
    · intro x h1 h2
      exact hdisj12 (amalgInr f₁ f₂ x)
        ((hmem_a _).mpr (Or.inr ((hmem_b _).mpr (Or.inl
          (by rw [hQm₁_eq]; exact List.mem_map_of_mem h1)))))
        ((hmem_ab2 _).mpr (Or.inr (by rw [hQm₂_eq]; exact List.mem_map_of_mem h2)))
    · intro hm
      exact hb_ne.1 (hf₁ (hinjL (hdisj_a _ (by rw [hQa1_eq]; exact List.mem_map_of_mem hm)
        hb_in_Rest1)))
    · intro hm
      exact ha_nB1 (by rw [hQb1_eq]; exact List.mem_map_of_mem hm)
    · rw [hpar_a, hpar_b, ← pathParity_map (amalgInl f₁ f₂) Qa1,
        ← pathParity_map (amalgInr f₁ f₂) Qm₁, ← pathParity_map (amalgInl f₁ f₂) Qb1,
        ← hQa1_eq, ← hQm₁_eq, ← hQb1_eq]
      ring
    · rw [hpar_2, ← pathParity_map (amalgInl f₁ f₂) Qa2,
        ← pathParity_map (amalgInr f₁ f₂) Qm₂, ← hQa2_eq, ← hQm₂_eq]

/-- Helper: splice a disjoint pair `(W₁ : f₂ a → f₂ b, W₂ : f₂ c → t)` in `G₂` with three
`G₁`-paths `(Qa1 : s₁ → f₁ a, Qb1 : f₁ b → t₁, Qa2 : s₂ → f₁ c)` into two disjoint dipaths in
`dirAmalg G₁ G₂ f₁ f₂`. -/
private lemma splice_type4_pair {W : Type*} {G₁ : Digraph V₁} {G₂ : Digraph W}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → W} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {s₁ t₁ s₂ : V₁} {t : W} {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {Qa1 Qb1 Qa2 : List V₁} {W₁ W₂ : List W}
    (hQa1 : G₁.IsDipath s₁ (f₁ a) Qa1) (hQb1 : G₁.IsDipath (f₁ b) t₁ Qb1)
    (hQa2 : G₁.IsDipath s₂ (f₁ c) Qa2)
    (hW₁ : G₂.IsDipath (f₂ a) (f₂ b) W₁) (hW₂ : G₂.IsDipath (f₂ c) t W₂)
    (hdisj_ab : ∀ x, x ∈ Qa1 → x ∈ Qb1 → False)
    (hdisj_12 : ∀ x, (x ∈ Qa1 ∨ x ∈ Qb1) → x ∈ Qa2 → False)
    (hdisj_W : ∀ x, x ∈ W₁ → x ∈ W₂ → False) :
    ∃ P₁ P₂ : List (Quotient (amalgSetoid f₁ f₂)),
      (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s₁) (amalgInl f₁ f₂ t₁) P₁ ∧
      (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s₂) (amalgInr f₁ f₂ t) P₂ ∧
      (∀ z, z ∈ P₁ → z ∈ P₂ → False) ∧
      pathParity P₁ = pathParity Qa1 + pathParity W₁ + pathParity Qb1 ∧
      pathParity P₂ = pathParity Qa2 + pathParity W₂ := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  have hfin3 : ∀ r : Fin 3, r = a ∨ r = b ∨ r = c := fin3_exhaustive hab hbc hac
  have hQa1' := isDipath_amalgInl (G₂ := G₂) hf₁ hf₂ hQa1
  have hQb1' := isDipath_amalgInl (G₂ := G₂) hf₁ hf₂ hQb1
  have hQa2' := isDipath_amalgInl (G₂ := G₂) hf₁ hf₂ hQa2
  have hW₁' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₁
  have hW₂' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₂
  rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ a,
    ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ b] at hW₁'
  rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ c] at hW₂'
  have hd_a1w1 : ∀ z, z ∈ Qa1.map (amalgInl f₁ f₂) → z ∈ W₁.map (amalgInr f₁ f₂) →
      z = amalgInl f₁ f₂ (f₁ a) := by
    intro z h1 h2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
    obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
    rcases hfin3 r with rfl | rfl | rfl
    · rw [← hr1]
    · exact absurd (hr1 ▸ hx) (fun hm ↦ hdisj_ab _ hm (isDipath_start_mem hQb1))
    · exact absurd (hdisj_W (f₂ r) (hr2 ▸ hy) (isDipath_start_mem hW₂)) id
  obtain ⟨hc1, hp1⟩ := isDipath_append_of_inter_eq hQa1' hW₁' hd_a1w1
  have hd_w1b1 : ∀ z, z ∈ Qa1.map (amalgInl f₁ f₂) ++ (W₁.map (amalgInr f₁ f₂)).tail →
      z ∈ Qb1.map (amalgInl f₁ f₂) → z = amalgInl f₁ f₂ (f₁ b) := by
    intro z h1 h2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
    rcases List.mem_append.mp h1 with ha | hw
    · obtain ⟨x', hx', hxx'⟩ := List.mem_map.mp ha
      exact absurd (hinjL hxx' ▸ hx) (fun hm ↦ hdisj_ab _ hx' hm)
    · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.mem_of_mem_tail hw)
      obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
      rcases hfin3 r with rfl | rfl | rfl
      · exact absurd (hr1 ▸ hx) (fun hm ↦ hdisj_ab _ (isDipath_end_mem hQa1) hm)
      · rw [← hr1]
      · exact absurd (hdisj_W (f₂ r) (hr2 ▸ hy) (isDipath_start_mem hW₂)) id
  obtain ⟨hc1_full, hp1_full⟩ := isDipath_append_of_inter_eq hc1 hQb1' hd_w1b1
  have hd_a2w2 : ∀ z, z ∈ Qa2.map (amalgInl f₁ f₂) → z ∈ W₂.map (amalgInr f₁ f₂) →
      z = amalgInl f₁ f₂ (f₁ c) := by
    intro z h1 h2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
    obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
    rcases hfin3 r with rfl | rfl | rfl
    · exact absurd (hdisj_W (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy)) id
    · exact absurd (hdisj_W (f₂ r) (isDipath_end_mem hW₁) (hr2 ▸ hy)) id
    · rw [← hr1]
  obtain ⟨hc2_full, hp2_full⟩ := isDipath_append_of_inter_eq hQa2' hW₂' hd_a2w2
  refine ⟨_, _, hc1_full, hc2_full, ?_, ?_, ?_⟩
  · intro z hz1 hz2
    rcases List.mem_append.mp hz2 with h2a | h2w
    · obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp h2a
      rcases List.mem_append.mp hz1 with h1aw | h1b
      · rcases List.mem_append.mp h1aw with h1a | h1w
        · obtain ⟨x1, hx1, hxx⟩ := List.mem_map.mp h1a
          exact hdisj_12 x1 (Or.inl hx1) (hinjL hxx ▸ hx2)
        · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.mem_of_mem_tail h1w)
          obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
          rcases hfin3 r with rfl | rfl | rfl
          · exact hdisj_12 (f₁ r) (Or.inl (isDipath_end_mem hQa1)) (hr1 ▸ hx2)
          · exact hdisj_12 (f₁ r) (Or.inr (isDipath_start_mem hQb1)) (hr1 ▸ hx2)
          · exact hdisj_W (f₂ r) (hr2 ▸ hy) (isDipath_start_mem hW₂)
      · obtain ⟨x1, hx1, hxx⟩ := List.mem_map.mp (List.mem_of_mem_tail h1b)
        exact hdisj_12 x1 (Or.inr hx1) (hinjL hxx ▸ hx2)
    · obtain ⟨y2, hy2, hzy2⟩ := List.mem_map.mp (List.mem_of_mem_tail h2w)
      rcases List.mem_append.mp hz1 with h1aw | h1b
      · rcases List.mem_append.mp h1aw with h1a | h1w
        · obtain ⟨x1, hx1, hzx1⟩ := List.mem_map.mp h1a
          obtain ⟨r, hr1, hr2⟩ :=
            (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx1.trans hzy2.symm)
          rcases hfin3 r with rfl | rfl | rfl
          · exact hdisj_W (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy2)
          · exact hdisj_W (f₂ r) (isDipath_end_mem hW₁) (hr2 ▸ hy2)
          · exact hdisj_12 (f₁ r) (Or.inl (hr1 ▸ hx1)) (isDipath_end_mem hQa2)
        · obtain ⟨y1, hy1, hzy1⟩ := List.mem_map.mp (List.mem_of_mem_tail h1w)
          exact hdisj_W y1 hy1 (hinjR (hzy1.trans hzy2.symm) ▸ hy2)
      · obtain ⟨x1, hx1, hzx1⟩ := List.mem_map.mp (List.mem_of_mem_tail h1b)
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx1.trans hzy2.symm)
        rcases hfin3 r with rfl | rfl | rfl
        · exact hdisj_W (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy2)
        · exact hdisj_W (f₂ r) (isDipath_end_mem hW₁) (hr2 ▸ hy2)
        · exact hdisj_12 (f₁ r) (Or.inr (hr1 ▸ hx1)) (isDipath_end_mem hQa2)
  · rw [hp1_full, hp1, pathParity_map, pathParity_map, pathParity_map]
  · rw [hp2_full, pathParity_map, pathParity_map]

/-- Recursive projection-set union identity (`main.tex:1199-1202`): given a projection set `S₂` for
the leaf piece `(G₂, f₂, t)` and, for each `N ∈ S₂`, a projection set `S₁ N` for `G₁ + N` with
outer clique terminals `e₁` in `G₁`, the union `⋃ N ∈ S₂, S₁ N` is a valid projection set for
`G₁ + G₂` (with respect to outer terminals `amalgInl ∘ e₁` and target `amalgInr t`). -/
theorem projSet_amalg_union {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {e₁ f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂}
    (he₁ : Function.Injective e₁) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {t : V₂} (ht : t ∉ Set.range f₂)
    {S₂ : Set ProjectionNetwork} (hS₂ : IsProjectionSet G₂ f₂ t S₂)
    {S₁ : ProjectionNetwork → Set ProjectionNetwork}
    (hS₁ : ∀ N ∈ S₂, IsProjectionSet (dirAmalg G₁ N.digraph f₁ projTerm)
      (amalgInl f₁ projTerm ∘ e₁) (amalgInr f₁ projTerm projTarget) (S₁ N)) :
    IsProjectionSet (dirAmalg G₁ G₂ f₁ f₂)
      (amalgInl f₁ f₂ ∘ e₁) (amalgInr f₁ f₂ t) (⋃ N ∈ S₂, S₁ N) := by
  classical
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjL' := SimpleGraph.amalgInl_injective hf₁ projTerm_injective
  constructor
  · -- Soundness: every `M ∈ S₁ N` (`N ∈ S₂`) is realized in `G₁ + G₂` with exact segment parities.
    intro M hM
    simp only [Set.mem_iUnion, exists_prop] at hM
    obtain ⟨N, hNS₂, hMS₁⟩ := hM
    have hMreal := (hS₁ N hNS₂).1 M hMS₁
    have hNreal := hS₂.1 N hNS₂
    cases M with
    | type1 i p₁ =>
      obtain ⟨P', hP', hav', hp'⟩ := hMreal
      obtain ⟨P, hP, hp, htr, _⟩ := lift_from_projNet_trace hf₁ hf₂ hNreal hP'
      refine ⟨P, hP, fun r hr hm ↦ hav' r hr ?_, hp.trans hp'⟩
      change amalgInl f₁ projTerm (e₁ r) ∈ P'
      rw [← mem_leftTrace_iff hf₁ projTerm_injective, ← htr, mem_leftTrace_iff hf₁ hf₂]
      exact hm
    | type2 i j hij p₁ p₂ =>
      obtain ⟨P₁', P₂', h1', h2', hd12', hav', hp1', hp2'⟩ := hMreal
      obtain ⟨hcat', hpar'⟩ := isDipath_append_of_inter_eq h1' h2' hd12'
      obtain ⟨P, hP, hp, htr, hpref⟩ := lift_from_projNet_trace hf₁ hf₂ hNreal hcat'
      have hj_in_P : amalgInl f₁ f₂ (e₁ j) ∈ P := by
        rw [← mem_leftTrace_iff hf₁ hf₂, htr, mem_leftTrace_iff hf₁ projTerm_injective]
        exact List.mem_append_left _ (isDipath_end_mem h1')
      obtain ⟨P₁, P₂, h1, h2, hcat, hd12, hmem, hpar⟩ := isDipath_split_at hP hj_in_P
      have hP1_eq : prefixTo P (amalgInl f₁ f₂ (e₁ j)) = P₁ :=
        prefixTo_eq_of_split hP.1 hcat h1.2.2.1
      have hP1'_eq : prefixTo (P₁' ++ P₂'.tail) (amalgInl f₁ projTerm (e₁ j)) = P₁' :=
        prefixTo_eq_of_split hcat'.1 rfl h1'.2.2.1
      have hp1_eq : pathParity P₁ = p₁ := by
        rw [← hP1_eq, hpref (e₁ j) (List.mem_append_left _ (isDipath_end_mem h1')), hP1'_eq, hp1']
      have hp2_eq : pathParity P₂ = p₂ := by
        have hsum : pathParity P₁ + pathParity P₂ = p₁ + p₂ := by
          rw [← hpar, hp, hpar', hp1', hp2']
        rw [hp1_eq] at hsum
        exact add_left_cancel hsum
      refine ⟨P₁, P₂, h1, h2, hd12, fun r hr1 hr2 ↦ ?_, hp1_eq, hp2_eq⟩
      have hnotP : amalgInl f₁ f₂ (e₁ r) ∉ P := by
        intro hm
        rw [← mem_leftTrace_iff hf₁ hf₂, htr, mem_leftTrace_iff hf₁ projTerm_injective] at hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact (hav' r hr1 hr2).1 hm1
        · exact (hav' r hr1 hr2).2 (List.mem_of_mem_tail hm2)
      exact ⟨fun hm ↦ hnotP ((hmem _).mpr (Or.inl hm)),
        fun hm ↦ hnotP ((hmem _).mpr (Or.inr hm))⟩
    | type3 i j k hij hjk hik p₁ p₂ p₃ =>
      obtain ⟨P₁', P₂', P₃', h1', h2', h3', hd12', hd23', hd13', hp1', hp2', hp3'⟩ := hMreal
      obtain ⟨hc12', hp12'⟩ := isDipath_append_of_inter_eq h1' h2' hd12'
      have hd12_3' : ∀ x, x ∈ P₁' ++ P₂'.tail → x ∈ P₃' → x = amalgInl f₁ projTerm (e₁ k) := by
        intro x h12 hm3
        rcases List.mem_append.mp h12 with h1 | h2
        · exact absurd (hd13' x h1 hm3) id
        · exact hd23' x (List.mem_of_mem_tail h2) hm3
      obtain ⟨hcat', hpar'⟩ := isDipath_append_of_inter_eq hc12' h3' hd12_3'
      obtain ⟨P, hP, hp, htr, hpref⟩ := lift_from_projNet_trace hf₁ hf₂ hNreal hcat'
      obtain ⟨P₁, P₂₃, h1, h23, hcat1, hd1_23, _, hpar1, hk_in_23⟩ :=
        indexOf_le_of_leftTrace_eq hf₁ projTerm_injective hf₂ htr hcat' hP
          ⟨P₁', P₂' ++ P₃'.tail, h1', (isDipath_append_of_inter_eq h2' h3' hd23').1,
            by rw [List.tail_append_of_ne_nil (isDipath_ne_nil h2'), List.append_assoc],
            List.mem_append_left _ (isDipath_end_mem h2')⟩
      obtain ⟨P₂, P₃, h2, h3, hcat2, hd23, hmem23, hpar2⟩ := isDipath_split_at h23 hk_in_23
      have hP12_cat : (P₁ ++ P₂.tail) ++ P₃.tail = P := by
        rw [← hcat1, ← hcat2, List.tail_append_of_ne_nil (isDipath_ne_nil h2), List.append_assoc]
      have hP1_eq : prefixTo P (amalgInl f₁ f₂ (e₁ j)) = P₁ :=
        prefixTo_eq_of_split hP.1 hcat1 h1.2.2.1
      have hP1'_eq : prefixTo ((P₁' ++ P₂'.tail) ++ P₃'.tail) (amalgInl f₁ projTerm (e₁ j)) =
          P₁' :=
        prefixTo_eq_of_split hcat'.1
          (by rw [List.tail_append_of_ne_nil (isDipath_ne_nil h2'), List.append_assoc])
          h1'.2.2.1
      have hp1_eq : pathParity P₁ = p₁ := by
        rw [← hP1_eq, hpref (e₁ j) (List.mem_append_left _ (List.mem_append_left _
          (isDipath_end_mem h1'))), hP1'_eq, hp1']
      have h12_dip := isDipath_append_of_inter_eq h1 h2
        (fun x hx1 hx2 ↦ hd1_23 x hx1 ((hmem23 x).mpr (Or.inl hx2)))
      have hP12_eq : prefixTo P (amalgInl f₁ f₂ (e₁ k)) = P₁ ++ P₂.tail :=
        prefixTo_eq_of_split hP.1 hP12_cat h12_dip.1.2.2.1
      have hP12'_eq : prefixTo ((P₁' ++ P₂'.tail) ++ P₃'.tail) (amalgInl f₁ projTerm (e₁ k)) =
          P₁' ++ P₂'.tail :=
        prefixTo_eq_of_split hcat'.1 rfl hc12'.2.2.1
      have hp12_eq : pathParity P₁ + pathParity P₂ = p₁ + p₂ := by
        rw [← h12_dip.2, ← hP12_eq,
          hpref (e₁ k) (List.mem_append_left _ (isDipath_end_mem hc12')), hP12'_eq, hp12', hp1',
          hp2']
      have hp2_eq : pathParity P₂ = p₂ := by
        rw [hp1_eq] at hp12_eq; exact add_left_cancel hp12_eq
      have hp3_eq : pathParity P₃ = p₃ := by
        have hsum : (p₁ + p₂) + pathParity P₃ = (p₁ + p₂) + p₃ := by
          rw [← hp1_eq, ← hp2_eq, add_assoc, ← hpar2, ← hpar1, hp, hpar', hp12', hp1', hp2', hp3',
            hp1_eq, hp2_eq]
        exact add_left_cancel hsum
      refine ⟨P₁, P₂, P₃, h1, h2, h3,
        fun x hx1 hx2 ↦ hd1_23 x hx1 ((hmem23 x).mpr (Or.inl hx2)), hd23, ?_,
        hp1_eq, hp2_eq, hp3_eq⟩
      intro x hx1 hx3
      have hxj := hd1_23 x hx1 ((hmem23 x).mpr (Or.inr hx3))
      have hxk := hd23 x (hxj ▸ isDipath_start_mem h2) hx3
      exact hjk (he₁ (hinjL (hxj.symm.trans hxk)))
    | type4 i j k hij hjk hik p₁ p₂ =>
      obtain ⟨P₁', P₂', h1', h2', hd12', hp1', hp2'⟩ := hMreal
      rcases disjoint_pair_amalg_decomp hf₁ projTerm_injective projTarget_notMem_range h1' h2'
          hd12' with ⟨Q₁, hQ₁, hP₁'_eq⟩ |
        ⟨a, b, c, hab, hbc, hac, Qa1, Qb1, Qa2, Qm₁, Qm₂, hQa1, hQb1, hQa2, hQm₁, hQm₂,
          hd_ab, hd_12, hd_m, _, _, hpar1', hpar2'⟩
      · obtain ⟨P₂, hP₂, hp₂, htr₂, _⟩ := lift_from_projNet_trace hf₁ hf₂ hNreal h2'
        refine ⟨Q₁.map (amalgInl f₁ f₂), P₂, isDipath_amalgInl hf₁ hf₂ hQ₁, hP₂, ?_, ?_, ?_⟩
        · intro z hz1 hz2
          obtain ⟨x, hxQ₁, rfl⟩ := List.mem_map.mp hz1
          have hxP2' : amalgInl f₁ projTerm x ∈ P₂' := by
            rw [← mem_leftTrace_iff hf₁ projTerm_injective, ← htr₂, mem_leftTrace_iff hf₁ hf₂]
            exact hz2
          exact hd12' _ (by rw [hP₁'_eq]; exact List.mem_map_of_mem hxQ₁) hxP2'
        · rw [pathParity_map, ← pathParity_map (amalgInl f₁ projTerm) Q₁, ← hP₁'_eq, hp1']
        · exact hp₂.trans hp2'
      · have hfin3 : ∀ r : Fin 3, r = a ∨ r = b ∨ r = c := fin3_exhaustive hab hbc hac
        have hc1 := projNet_segment_cases N hQm₁ (projTerm_injective.ne hab)
          (Nat.lt_succ_of_lt a.isLt) (Nat.lt_succ_of_lt b.isLt) (fun z hz hz3 ↦ by
            let r : Fin 3 := ⟨z.val, hz3⟩
            have hrz : projTerm r = z := Fin.ext rfl
            rcases hfin3 r with rfl | rfl | rfl
            · exact Or.inl hrz.symm
            · exact Or.inr hrz.symm
            · exact absurd (hd_m (projTerm r) (hrz ▸ hz) (isDipath_start_mem hQm₂)) id)
        have hc2 := projNet_segment_cases N hQm₂ (projTerm_ne_three c)
          (Nat.lt_succ_of_lt c.isLt) (by decide) (fun z hz hz3 ↦ by
            let r : Fin 3 := ⟨z.val, hz3⟩
            have hrz : projTerm r = z := Fin.ext rfl
            rcases hfin3 r with rfl | rfl | rfl
            · exact absurd (hd_m (projTerm r) (isDipath_start_mem hQm₁) (hrz ▸ hz)) id
            · exact absurd (hd_m (projTerm r) (isDipath_end_mem hQm₁) (hrz ▸ hz)) id
            · exact Or.inl hrz.symm)
        have hexW : ∃ W₁ W₂ : List V₂, G₂.IsDipath (f₂ a) (f₂ b) W₁ ∧ G₂.IsDipath (f₂ c) t W₂ ∧
            (∀ x, x ∈ W₁ → x ∈ W₂ → False) ∧
            pathParity W₁ = pathParity Qm₁ ∧ pathParity W₂ = pathParity Qm₂ := by
          cases N with
          | type1 _ _ => exact absurd hc1.2.1 (projTerm_ne_three b)
          | type2 u v huv _ _ =>
            rcases hc2 with ⟨_, hbad, _⟩ | ⟨hcv, _, _⟩
            · exact absurd hbad (projTerm_ne_three v).symm
            · have hcv' : c = v := projTerm_injective hcv; subst v
              rcases hc1 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
              · exact absurd (projTerm_injective hbad) hbc
              · exact absurd hbad (projTerm_ne_three b)
          | type3 u v w huv hvw huw q₁ q₂ q₃ =>
            rcases hc2 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hcw, _, hq2⟩
            · exact absurd hbad (projTerm_ne_three v).symm
            · exact absurd hbad (projTerm_ne_three w).symm
            · have hcw' : c = w := projTerm_injective hcw; subst w
              rcases hc1 with ⟨hau, hbv, hq1⟩ | ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
              · have hau' : a = u := projTerm_injective hau; subst u
                have hbv' : b = v := projTerm_injective hbv; subst v
                obtain ⟨W₁, _, W₃, h1, _, h3, _, _, h13, hq1', _, hq3'⟩ := hNreal
                exact ⟨W₁, W₃, h1, h3, h13, hq1'.trans hq1.symm, hq3'.trans hq2.symm⟩
              · exact absurd (projTerm_injective hbad) hbc
              · exact absurd hbad (projTerm_ne_three b)
          | type4 u v w huv hvw huw q₁ q₂ =>
            rcases hc2 with ⟨_, hbad, _⟩ | ⟨hcw, _, hq2⟩
            · exact absurd hbad (projTerm_ne_three v).symm
            · have hcw' : c = w := projTerm_injective hcw; subst w
              rcases hc1 with ⟨hau, hbv, hq1⟩ | ⟨_, hbad, _⟩
              · have hau' : a = u := projTerm_injective hau; subst u
                have hbv' : b = v := projTerm_injective hbv; subst v
                obtain ⟨W₁, W₂, h1, h2, h12, hq1', hq2'⟩ := hNreal
                exact ⟨W₁, W₂, h1, h2, h12, hq1'.trans hq1.symm, hq2'.trans hq2.symm⟩
              · exact absurd hbad (projTerm_ne_three b)
        obtain ⟨W₁, W₂, hW₁, hW₂, hW12, hWp1, hWp2⟩ := hexW
        obtain ⟨P₁, P₂, hP₁, hP₂, hdP12, hPp1, hPp2⟩ :=
          splice_type4_pair hf₁ hf₂ hab hbc hac hQa1 hQb1 hQa2 hW₁ hW₂ hd_ab hd_12 hW12
        refine ⟨P₁, P₂, hP₁, hP₂, hdP12, ?_, ?_⟩
        · rw [hPp1, hWp1, ← hpar1', hp1']
        · rw [hPp2, hWp2, ← hpar2', hp2']
  · -- Completeness: every `SnapshotSpec` realized in `G₁ + G₂` is realized in `G₁ + N` for some
    -- `N ∈ S₂`, hence represented in `S₁ N ⊆ ⋃ N ∈ S₂, S₁ N`.
    intro spec hspec
    have hex_in_N : ∃ N ∈ S₂, RealizesSnapshot (dirAmalg G₁ N.digraph f₁ projTerm)
        (amalgInl f₁ projTerm ∘ e₁) (amalgInr f₁ projTerm projTarget) spec := by
      cases spec with
      | type1 i p =>
        obtain ⟨P, hP, hav, hp⟩ := hspec
        obtain ⟨N, hNS₂, P', hP', hp', htr⟩ := replace_with_projNet_trace hf₁ hf₂ ht hS₂ hP
        refine ⟨N, hNS₂, P', hP', fun r hr hm ↦ hav r hr ?_, hp'.trans hp⟩
        change amalgInl f₁ f₂ (e₁ r) ∈ P
        rw [← mem_leftTrace_iff hf₁ hf₂, ← htr, mem_leftTrace_iff hf₁ projTerm_injective]
        exact hm
      | type2 i j hij p =>
        obtain ⟨P₁, P₂, h1, h2, hd12, hav, hp⟩ := hspec
        obtain ⟨hcat, hpar⟩ := isDipath_append_of_inter_eq h1 h2 hd12
        obtain ⟨N, hNS₂, P', hP', hp', htr⟩ := replace_with_projNet_trace hf₁ hf₂ ht hS₂ hcat
        have hj_in_P' : amalgInl f₁ projTerm (e₁ j) ∈ P' := by
          rw [← mem_leftTrace_iff hf₁ projTerm_injective, htr, mem_leftTrace_iff hf₁ hf₂]
          exact List.mem_append_left _ (isDipath_end_mem h1)
        obtain ⟨P₁', P₂', h1', h2', _, hd12', hmem', hpar'⟩ := isDipath_split_at hP' hj_in_P'
        refine ⟨N, hNS₂, P₁', P₂', h1', h2', hd12', fun r hr1 hr2 ↦ ?_,
          by rw [← hpar', hp', hpar, hp]⟩
        have hnotP' : amalgInl f₁ projTerm (e₁ r) ∉ P' := by
          intro hm
          rw [← mem_leftTrace_iff hf₁ projTerm_injective, htr, mem_leftTrace_iff hf₁ hf₂] at hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · exact (hav r hr1 hr2).1 hm1
          · exact (hav r hr1 hr2).2 (List.mem_of_mem_tail hm2)
        exact ⟨fun hm ↦ hnotP' ((hmem' _).mpr (Or.inl hm)),
          fun hm ↦ hnotP' ((hmem' _).mpr (Or.inr hm))⟩
      | type3 i j k hij hjk hik p =>
        obtain ⟨P₁, P₂, P₃, h1, h2, h3, hd12, hd23, hd13, hp⟩ := hspec
        obtain ⟨hc12, hp12⟩ := isDipath_append_of_inter_eq h1 h2 hd12
        have hd12_3 : ∀ x, x ∈ P₁ ++ P₂.tail → x ∈ P₃ → x = amalgInl f₁ f₂ (e₁ k) := by
          intro x h12 hm3
          rcases List.mem_append.mp h12 with hm1 | hm2
          · exact absurd (hd13 x hm1 hm3) id
          · exact hd23 x (List.mem_of_mem_tail hm2) hm3
        obtain ⟨hcat, hpar⟩ := isDipath_append_of_inter_eq hc12 h3 hd12_3
        obtain ⟨N, hNS₂, P', hP', hp', htr⟩ := replace_with_projNet_trace hf₁ hf₂ ht hS₂ hcat
        obtain ⟨P₁', P₂₃', h1', h23', _, hd1_23', _, hpar1', hk_in_23'⟩ :=
          indexOf_le_of_leftTrace_eq hf₁ hf₂ projTerm_injective htr hcat hP'
            ⟨P₁, P₂ ++ P₃.tail, h1, (isDipath_append_of_inter_eq h2 h3 hd23).1,
              by rw [List.tail_append_of_ne_nil (isDipath_ne_nil h2), List.append_assoc],
              List.mem_append_left _ (isDipath_end_mem h2)⟩
        obtain ⟨P₂', P₃', h2', h3', _, hd23', hmem23', hpar2'⟩ := isDipath_split_at h23' hk_in_23'
        refine ⟨N, hNS₂, P₁', P₂', P₃', h1', h2', h3',
          fun x hx1 hx2 ↦ hd1_23' x hx1 ((hmem23' x).mpr (Or.inl hx2)), hd23', ?_, ?_⟩
        · intro x hx1 hx3
          have hxj := hd1_23' x hx1 ((hmem23' x).mpr (Or.inr hx3))
          have hxk := hd23' x (hxj ▸ isDipath_start_mem h2') hx3
          exact hjk (he₁ (hinjL' (hxj.symm.trans hxk)))
        · rw [add_assoc, ← hpar2', ← hpar1', hp', hpar, hp12, hp]
      | type4 i j k hij hjk hik p =>
        obtain ⟨P₁, P₂, h1, h2, hd12, hp⟩ := hspec
        rcases disjoint_pair_amalg_decomp hf₁ hf₂ ht h1 h2 hd12 with ⟨Q₁, hQ₁, hP₁_eq⟩ |
          ⟨a, b, c, hab, hbc, hac, Qa1, Qb1, Qa2, Qm₁, Qm₂, hQa1, hQb1, hQa2, hQm₁, hQm₂,
            hd_ab, hd_12, hd_m, _, _, hpar1, hpar2⟩
        · obtain ⟨N, hNS₂, P₂', hP₂', hp₂', htr₂⟩ := replace_with_projNet_trace hf₁ hf₂ ht hS₂ h2
          refine ⟨N, hNS₂, Q₁.map (amalgInl f₁ projTerm), P₂',
            isDipath_amalgInl hf₁ projTerm_injective hQ₁, hP₂', ?_, ?_⟩
          · intro z hz1 hz2
            obtain ⟨x, hxQ₁, rfl⟩ := List.mem_map.mp hz1
            have hxP2 : amalgInl f₁ f₂ x ∈ P₂ := by
              rw [← mem_leftTrace_iff hf₁ hf₂, ← htr₂, mem_leftTrace_iff hf₁ projTerm_injective]
              exact hz2
            exact hd12 _ (by rw [hP₁_eq]; exact List.mem_map_of_mem hxQ₁) hxP2
          · rw [pathParity_map, hp₂', ← pathParity_map (amalgInl f₁ f₂) Q₁, ← hP₁_eq, hp]
        · have hreal4 : RealizesSnapshot G₂ f₂ t
              (.type4 a b c hab hbc hac (pathParity Qm₁ + pathParity Qm₂)) :=
            ⟨Qm₁, Qm₂, hQm₁, hQm₂, hd_m, rfl⟩
          obtain ⟨N, hNS₂, hNspec⟩ := hS₂.2 _ hreal4
          cases N with
          | type4 a' b' c' hab' hbc' hac' q₁ q₂ =>
            simp only [ProjectionNetwork.spec_type4, SnapshotSpec.type4.injEq] at hNspec
            rcases hNspec with ⟨ha', hb', hc', hq_eq⟩
            subst a'; subst b'; subst c'
            let N₀ := ProjectionNetwork.type4 a b c hab hbc hac q₁ q₂
            have hseg1 := isDipath_segPath (projTerm_injective.ne hab) (projTerm_ne_four a)
              (projTerm_ne_four b) (G := N₀.digraph) (fun _ _ h ↦ Or.inl h)
            have hseg2 := isDipath_segPath (projTerm_ne_three c) (projTerm_ne_six c) (by decide)
              (G := N₀.digraph) (fun _ _ h ↦ Or.inr h)
            have hdisj_seg : ∀ x, x ∈ segPath (projTerm a) (projTerm b) 4 q₁ →
                x ∈ segPath (projTerm c) projTarget 6 q₂ → False := by
              intro x h1' h2'
              rcases mem_segPath h1' with rfl | rfl | rfl <;>
                rcases mem_segPath h2' with h | h | h
              · exact hac (projTerm_injective h)
              · exact projTerm_ne_six a h
              · exact projTerm_ne_three a h
              · exact projTerm_ne_four c h.symm
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · exact hbc (projTerm_injective h)
              · exact projTerm_ne_six b h
              · exact projTerm_ne_three b h
            obtain ⟨P₁', P₂', hP₁', hP₂', hdP12', hPp1', hPp2'⟩ :=
              splice_type4_pair hf₁ projTerm_injective hab hbc hac hQa1 hQb1 hQa2 hseg1.1 hseg2.1
                hd_ab hd_12 hdisj_seg
            refine ⟨N₀, hNS₂, P₁', P₂', hP₁', hP₂', hdP12', ?_⟩
            rw [hPp1', hPp2', hseg1.2, hseg2.2, ← hp, hpar1, hpar2]
            have hrearr : pathParity Qa1 + q₁ + pathParity Qb1 + (pathParity Qa2 + q₂) =
                pathParity Qa1 + pathParity Qb1 + pathParity Qa2 + (q₁ + q₂) := by ring
            rw [hrearr, hq_eq]; ring
          | type1 _ _ => simp at hNspec
          | type2 _ _ _ _ _ => simp at hNspec
          | type3 _ _ _ _ _ _ _ _ _ => simp at hNspec
    obtain ⟨N, hNS₂, hspecN⟩ := hex_in_N
    obtain ⟨M, hMS₁, hMspec⟩ := (hS₁ N hNS₂).2 spec hspecN
    exact ⟨M, Set.mem_biUnion hNS₂ hMS₁, hMspec⟩

end ProjectionInvariants

end Papers.arxiv_2407_00237
