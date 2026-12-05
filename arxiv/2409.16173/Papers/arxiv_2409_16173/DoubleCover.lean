module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Double Cover of Half-Matchings and Alternating-Path Charging

Formalizes the bipartite double-cover construction `M ↦ M''` and alternating-path combinatorial
tools used in Theorems 1, 2, and 4 of Gergely Csáji, *Extending Stable and Popular Matching
Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`):

- `exists_doubleCoverMatching` (`main.tex:389-393, 435, 614`): lifts any half-matching `M` on a
  finite loopless multigraph `G` to a bipartite matching `B ⊆ V × V` with `|B| = 2 * ∑ e, M(e)`,
  every `(u, v) ∈ B` coming from a positive edge of `M`, and `w` saturated in `M` iff `w` is both
  left-matched and right-matched in `B`.
- `bipartite_three_halves_or_short_component` (`main.tex:397-400, 438-441`): if two bipartite
  matchings `M'', N'' ⊆ V × V` satisfy `2 * |N''| > 3 * |M''|`, then `N'' Δ M''` contains either
  an `N''`-edge with both endpoints `M''`-unmatched or a 3-edge `N''-M''-N''` alternating path
  with `M''`-unmatched endpoints.
- `bip_alternating_seq_injective` & `bip_alternating_contradiction` (`main.tex:614-615`):
  injectivity of vertices along an `N''-M''` alternating chain starting at an `M''`-unmatched
  vertex, used to bound alternating chains in Theorem 4 Claim 1 by `|C|`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

section DoubleCover

variable {V : Type u} {E : Type v}

/-- A bipartite matching `B ⊆ V × V` on the bipartite double cover `(V, V')`. -/
structure IsBipMatching (B : Finset (V × V)) : Prop where
  /-- Each left vertex `u` has at most one partner in `B`. -/
  left_unique : ∀ u v₁ v₂, (u, v₁) ∈ B → (u, v₂) ∈ B → v₁ = v₂
  /-- Each right vertex `v` has at most one partner in `B`. -/
  right_unique : ∀ u₁ u₂ v, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂

/-- Left-matched predicate in a bipartite matching `B ⊆ V × V`. -/
@[expose] def IsLeftMatched (B : Finset (V × V)) (u : V) : Prop :=
  ∃ v, (u, v) ∈ B

/-- Right-matched predicate in a bipartite matching `B ⊆ V × V`. -/
@[expose] def IsRightMatched (B : Finset (V × V)) (v : V) : Prop :=
  ∃ u, (u, v) ∈ B

/-- Swapping the left and right sides of a bipartite matching `B ⊆ V × V`. -/
def swapBipMatching [DecidableEq V] (B : Finset (V × V)) : Finset (V × V) :=
  B.image Prod.swap

theorem isBipMatching_swap [DecidableEq V] {B : Finset (V × V)} (hB : IsBipMatching B) :
    IsBipMatching (swapBipMatching B) := by
  refine ⟨fun u v₁ v₂ h1 h2 => ?_, fun u₁ u₂ v h1 h2 => ?_⟩
  · obtain ⟨⟨a₁, b₁⟩, h₁, heq₁⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨a₂, b₂⟩, h₂, heq₂⟩ := Finset.mem_image.mp h2
    simp only [Prod.swap, Prod.mk.injEq] at heq₁ heq₂
    rcases heq₁ with ⟨rfl, rfl⟩
    rcases heq₂ with ⟨rfl, rfl⟩
    exact hB.right_unique _ _ _ h₁ h₂
  · obtain ⟨⟨a₁, b₁⟩, h₁, heq₁⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨a₂, b₂⟩, h₂, heq₂⟩ := Finset.mem_image.mp h2
    simp only [Prod.swap, Prod.mk.injEq] at heq₁ heq₂
    rcases heq₁ with ⟨rfl, rfl⟩
    rcases heq₂ with ⟨rfl, rfl⟩
    exact hB.left_unique _ _ _ h₁ h₂

theorem mem_swapBipMatching [DecidableEq V] {B : Finset (V × V)} {u w : V} :
    (u, w) ∈ swapBipMatching B ↔ (w, u) ∈ B := by
  simp only [swapBipMatching, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨w, u, h, rfl, rfl⟩

theorem isLeftMatched_swap [DecidableEq V] {B : Finset (V × V)} {u : V} :
    IsLeftMatched (swapBipMatching B) u ↔ IsRightMatched B u := by
  simp only [IsLeftMatched, IsRightMatched, mem_swapBipMatching]

theorem isRightMatched_swap [DecidableEq V] {B : Finset (V × V)} {v : V} :
    IsRightMatched (swapBipMatching B) v ↔ IsLeftMatched B v := by
  simp only [IsLeftMatched, IsRightMatched, mem_swapBipMatching]

/-- Orientation of a finite subset `F ⊆ E` of edges in a loopless multigraph with maximum degree
at most `2`: every edge `e ∈ F` can be directed `(tail e, head e)` so that every vertex has
indegree `≤ 1` and outdegree `≤ 1`. -/
private lemma exists_balanced_orientation [DecidableEq V]
    {G : Multigraph V E} (hG : G.IsLoopless) [∀ e w, Decidable (G.Inc e w)] :
    ∀ (F : Finset E), (∀ w : V, (F.filter fun e => G.Inc e w).card ≤ 2) →
      ∃ orient : E → V × V,
        (∀ e ∈ F, G.IsLink e (orient e).1 (orient e).2) ∧
        (∀ w : V, (F.filter fun e => (orient e).1 = w).card ≤ 1) ∧
        (∀ w : V, (F.filter fun e => (orient e).2 = w).card ≤ 1) := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    let dflt : E → V × V := fun e =>
      ((G.exists_isLink e).choose, (G.exists_isLink e).choose_spec.choose)
    exact ⟨dflt, fun e he => absurd he (Finset.notMem_empty e),
      fun _ => by simp, fun _ => by simp⟩
  | @insert e₀ F' he₀ ih =>
    intro hdeg
    have hdeg' : ∀ w : V, (F'.filter fun e => G.Inc e w).card ≤ 2 := fun w =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀ F')))
        (hdeg w)
    obtain ⟨ori, hlink, hout, hin⟩ := ih hdeg'
    obtain ⟨u, w, hlink0⟩ := G.exists_isLink e₀
    have hdeg_split : ∀ x : V,
        (F'.filter fun e => (ori e).1 = x).card + (F'.filter fun e => (ori e).2 = x).card =
          (F'.filter fun e => G.Inc e x).card := by
      intro x
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨he, h1⟩ | ⟨he, h2⟩)
          · exact ⟨he, h1 ▸ inc_left_of_isLink (hlink e he)⟩
          · exact ⟨he, h2 ▸ inc_right_of_isLink (hlink e he)⟩
        · rintro ⟨he, hinc⟩
          have hl := hlink e he
          rw [Multigraph.inc_iff, hl.ends_eq, Sym2.mem_iff] at hinc
          rcases hinc with rfl | rfl
          · exact Or.inl ⟨he, rfl⟩
          · exact Or.inr ⟨he, rfl⟩
      · rw [Finset.disjoint_filter]
        intro e he h1 h2
        exact hG.ne_of_isLink (hlink e he) (h1.trans h2.symm)
    have hdeg_u : (F'.filter fun e => G.Inc e u).card ≤ 1 := by
      have h1 := hdeg u
      have hu_inc : G.Inc e₀ u := inc_left_of_isLink hlink0
      have hnm : e₀ ∉ F'.filter fun e => G.Inc e u := by simp [he₀]
      rw [Finset.filter_insert] at h1
      simp only [hu_inc, ↓reduceIte] at h1
      rw [Finset.card_insert_of_notMem hnm] at h1
      omega
    have hdeg_w : (F'.filter fun e => G.Inc e w).card ≤ 1 := by
      have h1 := hdeg w
      have hw_inc : G.Inc e₀ w := inc_right_of_isLink hlink0
      have hnm : e₀ ∉ F'.filter fun e => G.Inc e w := by simp [he₀]
      rw [Finset.filter_insert] at h1
      simp only [hw_inc, ↓reduceIte] at h1
      rw [Finset.card_insert_of_notMem hnm] at h1
      omega
    have hu_sum := hdeg_split u
    have hw_sum := hdeg_split w
    have extend_ori : ∀ (o : E → V × V),
        (∀ e ∈ F', G.IsLink e (o e).1 (o e).2) →
        (∀ x, (F'.filter fun e => (o e).1 = x).card ≤ 1) →
        (∀ x, (F'.filter fun e => (o e).2 = x).card ≤ 1) →
        ∀ a b, G.IsLink e₀ a b →
        (F'.filter fun e => (o e).1 = a).card = 0 →
        (F'.filter fun e => (o e).2 = b).card = 0 →
        ∃ orient : E → V × V,
          (∀ e ∈ insert e₀ F', G.IsLink e (orient e).1 (orient e).2) ∧
          (∀ x, ((insert e₀ F').filter fun e => (orient e).1 = x).card ≤ 1) ∧
          (∀ x, ((insert e₀ F').filter fun e => (orient e).2 = x).card ≤ 1) := by
      intro o ho_link ho_out ho_in a b hab ha0 hb0
      let o' : E → V × V := fun e => if e = e₀ then (a, b) else o e
      refine ⟨o', ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · simpa [o'] using hab
        · have hne : e ≠ e₀ := fun h => he₀ (h ▸ he')
          simpa [o', hne] using ho_link e he'
      · intro x
        rw [Finset.filter_insert]
        have hf : F'.filter (fun e => (o' e).1 = x) = F'.filter (fun e => (o e).1 = x) := by
          refine Finset.filter_congr fun e he' => ?_
          have hne : e ≠ e₀ := fun h => he₀ (h ▸ he')
          simp [o', hne]
        rw [hf]
        by_cases hax : a = x
        · subst hax
          have hnm : e₀ ∉ F'.filter (fun e => (o e).1 = a) := by simp [he₀]
          simp only [o', ↓reduceIte, Finset.card_insert_of_notMem hnm, ha0]
          omega
        · simp only [o', ↓reduceIte, hax]
          exact ho_out x
      · intro x
        rw [Finset.filter_insert]
        have hf : F'.filter (fun e => (o' e).2 = x) = F'.filter (fun e => (o e).2 = x) := by
          refine Finset.filter_congr fun e he' => ?_
          have hne : e ≠ e₀ := fun h => he₀ (h ▸ he')
          simp [o', hne]
        rw [hf]
        by_cases hbx : b = x
        · subst hbx
          have hnm : e₀ ∉ F'.filter (fun e => (o e).2 = b) := by simp [he₀]
          simp only [o', ↓reduceIte, Finset.card_insert_of_notMem hnm, hb0]
          omega
        · simp only [o', ↓reduceIte, hbx]
          exact ho_in x
    by_cases h1 : (F'.filter fun e => (ori e).1 = u).card = 0 ∧
                  (F'.filter fun e => (ori e).2 = w).card = 0
    · exact extend_ori ori hlink hout hin u w hlink0 h1.1 h1.2
    · by_cases h2 : (F'.filter fun e => (ori e).1 = w).card = 0 ∧
                    (F'.filter fun e => (ori e).2 = u).card = 0
      · exact extend_ori ori hlink hout hin w u hlink0.symm h2.1 h2.2
      · have hcomp_flip : ∀ (a b : V) (hab : G.IsLink e₀ a b),
            (F'.filter fun e => (ori e).1 = a).card = 1 →
            (F'.filter fun e => (ori e).2 = a).card = 0 →
            (F'.filter fun e => (ori e).1 = b).card = 1 →
            (F'.filter fun e => (ori e).2 = b).card = 0 →
            ∃ orient : E → V × V,
              (∀ e ∈ insert e₀ F', G.IsLink e (orient e).1 (orient e).2) ∧
              (∀ x, ((insert e₀ F').filter fun e => (orient e).1 = x).card ≤ 1) ∧
              (∀ x, ((insert e₀ F').filter fun e => (orient e).2 = x).card ≤ 1) := by
          intro a b hab ha_out ha_in hb_out hb_in
          let fwd : V → V → Prop := fun x y => ∃ e ∈ F', ori e = (x, y)
          let R : V → Prop := Relation.ReflTransGen fwd b
          have hR_closed : ∀ e ∈ F', R (ori e).1 ↔ R (ori e).2 := by
            intro e he
            constructor
            · intro h1; exact Relation.ReflTransGen.tail h1 ⟨e, he, rfl⟩
            · intro h2
              generalize hy0 : (ori e).2 = y0 at h2
              cases h2 with
              | refl =>
                have hmem : e ∈ F'.filter fun e' => (ori e').2 = b :=
                  Finset.mem_filter.mpr ⟨he, hy0⟩
                have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
                omega
              | @tail y z hby hyz =>
                obtain ⟨e', he', he'_eq⟩ := hyz
                have h2' : (ori e').2 = (ori e).2 := (congrArg Prod.snd he'_eq).trans hy0.symm
                have heq : e' = e := Finset.card_le_one.mp (hin (ori e).2)
                  e' (Finset.mem_filter.mpr ⟨he', h2'⟩)
                  e (Finset.mem_filter.mpr ⟨he, rfl⟩)
                have hx : y = (ori e).1 := by
                  rw [← heq]; exact (congrArg Prod.fst he'_eq).symm
                rwa [← hx]
          have ha_notR : ¬ R a := by
            intro hRa
            cases hRa with
            | refl => exact hG.ne_of_isLink hab rfl
            | @tail y _ _ hya =>
              obtain ⟨e', he', he'_eq⟩ := hya
              have hmem : e' ∈ F'.filter fun f => (ori f).2 = a :=
                Finset.mem_filter.mpr ⟨he', congrArg Prod.snd he'_eq⟩
              have hpos := Finset.card_pos.mpr ⟨e', hmem⟩
              omega
          let o2 : E → V × V := fun e => if R (ori e).1 then ((ori e).2, (ori e).1) else ori e
          have ho2_link : ∀ e ∈ F', G.IsLink e (o2 e).1 (o2 e).2 := by
            intro e he
            dsimp only [o2]
            split_ifs
            · exact (hlink e he).symm
            · exact hlink e he
          have ho2_out_eq : ∀ x,
              (F'.filter fun e => (o2 e).1 = x) =
                if R x then (F'.filter fun e => (ori e).2 = x)
                else (F'.filter fun e => (ori e).1 = x) := by
            intro x
            ext e
            by_cases hRx : R x
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exact ⟨he, h⟩
                · subst h; exact absurd hRx h1
              · rintro ⟨he, h⟩
                have h1 : R (ori e).1 := (hR_closed e he).mpr (h.symm ▸ hRx)
                simp [he, h1, h]
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exfalso; exact hRx (h ▸ (hR_closed e he).mp h1)
                · exact ⟨he, h⟩
              · rintro ⟨he, h⟩
                simp [he, h, hRx]
          have ho2_in_eq : ∀ x,
              (F'.filter fun e => (o2 e).2 = x) =
                if R x then (F'.filter fun e => (ori e).1 = x)
                else (F'.filter fun e => (ori e).2 = x) := by
            intro x
            ext e
            by_cases hRx : R x
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exact ⟨he, h⟩
                · exfalso; exact h1 ((hR_closed e he).mpr (h.symm ▸ hRx))
              · rintro ⟨he, h⟩
                simp [he, h, hRx]
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exfalso; exact hRx (h ▸ h1)
                · exact ⟨he, h⟩
              · rintro ⟨he, h⟩
                have h1 : ¬ R (ori e).1 := fun hr => hRx (h ▸ (hR_closed e he).mp hr)
                simp [he, h1, h]
          have ho2_out : ∀ x, (F'.filter fun e => (o2 e).1 = x).card ≤ 1 := fun x => by
            rw [ho2_out_eq x]; split_ifs
            · exact hin x
            · exact hout x
          have ho2_in : ∀ x, (F'.filter fun e => (o2 e).2 = x).card ≤ 1 := fun x => by
            rw [ho2_in_eq x]; split_ifs
            · exact hout x
            · exact hin x
          have hRb : R b := Relation.ReflTransGen.refl
          have hb_out2 : (F'.filter fun e => (o2 e).1 = b).card = 0 := by
            rw [ho2_out_eq b]; simp only [hRb, ↓reduceIte]; exact hb_in
          have ha_in2 : (F'.filter fun e => (o2 e).2 = a).card = 0 := by
            rw [ho2_in_eq a]; simp only [ha_notR, ↓reduceIte]; exact ha_in
          exact extend_ori o2 ho2_link ho2_out ho2_in b a hab.symm hb_out2 ha_in2
        have hcomp_flip_in : ∀ (a b : V) (hab : G.IsLink e₀ a b),
            (F'.filter fun e => (ori e).1 = a).card = 0 →
            (F'.filter fun e => (ori e).2 = a).card = 1 →
            (F'.filter fun e => (ori e).1 = b).card = 0 →
            (F'.filter fun e => (ori e).2 = b).card = 1 →
            ∃ orient : E → V × V,
              (∀ e ∈ insert e₀ F', G.IsLink e (orient e).1 (orient e).2) ∧
              (∀ x, ((insert e₀ F').filter fun e => (orient e).1 = x).card ≤ 1) ∧
              (∀ x, ((insert e₀ F').filter fun e => (orient e).2 = x).card ≤ 1) := by
          intro a b hab ha_out ha_in hb_out hb_in
          let bwd : V → V → Prop := fun x y => ∃ e ∈ F', ori e = (y, x)
          let R : V → Prop := Relation.ReflTransGen bwd b
          have hR_closed : ∀ e ∈ F', R (ori e).2 ↔ R (ori e).1 := by
            intro e he
            constructor
            · intro h1; exact Relation.ReflTransGen.tail h1 ⟨e, he, rfl⟩
            · intro h2
              generalize hy0 : (ori e).1 = y0 at h2
              cases h2 with
              | refl =>
                have hmem : e ∈ F'.filter fun e' => (ori e').1 = b :=
                  Finset.mem_filter.mpr ⟨he, hy0⟩
                have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
                omega
              | @tail y z hby hyz =>
                obtain ⟨e', he', he'_eq⟩ := hyz
                have h1' : (ori e').1 = (ori e).1 := (congrArg Prod.fst he'_eq).trans hy0.symm
                have heq : e' = e := Finset.card_le_one.mp (hout (ori e).1)
                  e' (Finset.mem_filter.mpr ⟨he', h1'⟩)
                  e (Finset.mem_filter.mpr ⟨he, rfl⟩)
                have hx : y = (ori e).2 := by
                  rw [← heq]; exact (congrArg Prod.snd he'_eq).symm
                rwa [← hx]
          have ha_notR : ¬ R a := by
            intro hRa
            cases hRa with
            | refl => exact hG.ne_of_isLink hab rfl
            | @tail y _ _ hya =>
              obtain ⟨e', he', he'_eq⟩ := hya
              have hmem : e' ∈ F'.filter fun f => (ori f).1 = a :=
                Finset.mem_filter.mpr ⟨he', congrArg Prod.fst he'_eq⟩
              have hpos := Finset.card_pos.mpr ⟨e', hmem⟩
              omega
          let o2 : E → V × V := fun e => if R (ori e).2 then ((ori e).2, (ori e).1) else ori e
          have ho2_link : ∀ e ∈ F', G.IsLink e (o2 e).1 (o2 e).2 := by
            intro e he; dsimp only [o2]; split_ifs
            · exact (hlink e he).symm
            · exact hlink e he
          have ho2_out_eq : ∀ x,
              (F'.filter fun e => (o2 e).1 = x) =
                if R x then (F'.filter fun e => (ori e).2 = x)
                else (F'.filter fun e => (ori e).1 = x) := by
            intro x; ext e
            by_cases hRx : R x
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exact ⟨he, h⟩
                · exfalso; exact h1 ((hR_closed e he).mpr (h.symm ▸ hRx))
              · rintro ⟨he, h⟩
                simp [he, h, hRx]
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exfalso; exact hRx (h ▸ h1)
                · exact ⟨he, h⟩
              · rintro ⟨he, h⟩
                have h1 : ¬ R (ori e).2 := fun hr => hRx (h ▸ (hR_closed e he).mp hr)
                simp [he, h1, h]
          have ho2_in_eq : ∀ x,
              (F'.filter fun e => (o2 e).2 = x) =
                if R x then (F'.filter fun e => (ori e).1 = x)
                else (F'.filter fun e => (ori e).2 = x) := by
            intro x; ext e
            by_cases hRx : R x
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exact ⟨he, h⟩
                · subst h; exact absurd hRx h1
              · rintro ⟨he, h⟩
                have h1 : R (ori e).2 := (hR_closed e he).mpr (h.symm ▸ hRx)
                simp [he, h1, h]
            · simp only [hRx, ↓reduceIte, Finset.mem_filter, o2]
              constructor
              · rintro ⟨he, h⟩
                split_ifs at h with h1
                · exfalso; exact hRx (h ▸ (hR_closed e he).mp h1)
                · exact ⟨he, h⟩
              · rintro ⟨he, h⟩
                simp [he, h, hRx]
          have ho2_out : ∀ x, (F'.filter fun e => (o2 e).1 = x).card ≤ 1 := fun x => by
            rw [ho2_out_eq x]; split_ifs
            · exact hin x
            · exact hout x
          have ho2_in : ∀ x, (F'.filter fun e => (o2 e).2 = x).card ≤ 1 := fun x => by
            rw [ho2_in_eq x]; split_ifs
            · exact hout x
            · exact hin x
          have hRb : R b := Relation.ReflTransGen.refl
          have ha_out2 : (F'.filter fun e => (o2 e).1 = a).card = 0 := by
            rw [ho2_out_eq a]; simp only [ha_notR, ↓reduceIte]; exact ha_out
          have hb_in2 : (F'.filter fun e => (o2 e).2 = b).card = 0 := by
            rw [ho2_in_eq b]; simp only [hRb, ↓reduceIte]; exact hb_out
          exact extend_ori o2 ho2_link ho2_out ho2_in a b hab ha_out2 hb_in2
        have hcases :
            ((F'.filter fun e => (ori e).1 = u).card = 1 ∧
             (F'.filter fun e => (ori e).2 = u).card = 0 ∧
             (F'.filter fun e => (ori e).1 = w).card = 1 ∧
             (F'.filter fun e => (ori e).2 = w).card = 0) ∨
            ((F'.filter fun e => (ori e).1 = u).card = 0 ∧
             (F'.filter fun e => (ori e).2 = u).card = 1 ∧
             (F'.filter fun e => (ori e).1 = w).card = 0 ∧
             (F'.filter fun e => (ori e).2 = w).card = 1) := by
          omega
        rcases hcases with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
        · exact hcomp_flip u w hlink0 c1 c2 c3 c4
        · exact hcomp_flip_in u w hlink0 c1 c2 c3 c4

/-- Lifting any half-matching `M` on a finite loopless multigraph `G` to a bipartite matching
`B ⊆ V × V` in the double cover `G''` (`main.tex:389-393, 435, 614`):
- `|B| = 2 * ∑ e, M(e)`,
- every `(u, w) ∈ B` comes from an edge `e` linking `u, w` with `M(e) > 0`,
- `w` is saturated in `M` iff `w` is both left-matched and right-matched in `B`. -/
theorem exists_doubleCoverMatching [Fintype E] {G : Multigraph V E} (hG : G.IsLoopless)
    {M : E → ℝ} (hM : IsHalfMatching G M) :
    ∃ B : Finset (V × V),
      IsBipMatching B ∧
      (B.card : ℝ) = 2 * matchingSize M ∧
      (∀ p ∈ B, ∃ e : E, G.IsLink e p.1 p.2 ∧ 0 < M e) ∧
      (∀ w : V, IsSaturated G M w ↔ IsLeftMatched B w ∧ IsRightMatched B w) := by
  classical
  let F1 : Finset E := Finset.univ.filter fun e => M e = 1
  let Fh : Finset E := Finset.univ.filter fun e => M e = 1 / 2
  have hdeg_Fh : ∀ w : V, (Fh.filter fun e => G.Inc e w).card ≤ 2 := by
    intro w
    have hsub : (Fh.filter fun e => G.Inc e w) ⊆ incEdges G w := fun e he =>
      (mem_incEdges G).mpr (Finset.mem_filter.mp he).2
    have hsum : ∑ e ∈ Fh.filter (fun e => G.Inc e w), M e ≤ vertexLoad G M w := by
      rw [vertexLoad_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hM.toFractional.nonneg e
    have heq : ∑ e ∈ Fh.filter (fun e => G.Inc e w), M e =
        ((Fh.filter fun e => G.Inc e w).card : ℝ) * (1 / 2) := by
      rw [Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
        Finset.sum_const, nsmul_eq_mul]
    have hle1 := hM.toFractional.vertexLoad_le_one w
    have hcast : ((Fh.filter fun e => G.Inc e w).card : ℝ) ≤ 2 := by linarith
    exact_mod_cast hcast
  obtain ⟨ori, hori_link, hori_out, hori_in⟩ := exists_balanced_orientation hG Fh hdeg_Fh
  let endL : E → V := fun e => (G.exists_isLink e).choose
  let endR : E → V := fun e => (G.exists_isLink e).choose_spec.choose
  have hend_link : ∀ e, G.IsLink e (endL e) (endR e) := fun e =>
    (G.exists_isLink e).choose_spec.choose_spec
  let B1L : Finset (V × V) := F1.image fun e => (endL e, endR e)
  let B1R : Finset (V × V) := F1.image fun e => (endR e, endL e)
  let Bh : Finset (V × V) := Fh.image ori
  let B : Finset (V × V) := B1L ∪ B1R ∪ Bh
  have hF1_alone : ∀ w e, e ∈ F1 → G.Inc e w → ∀ f, G.Inc f w → 0 < M f → f = e := by
    intro w e heF1 hew f hfw hMf
    have hMe : M e = 1 := (Finset.mem_filter.mp heF1).2
    by_contra hne
    have hlt := hM.toFractional.lt_one_of_pos_other_edge hew hfw (Ne.symm hne) hMf
    linarith
  have hB_mem_edge : ∀ p ∈ B, ∃ e : E, G.IsLink e p.1 p.2 ∧
      ((e ∈ F1 ∧ (p = (endL e, endR e) ∨ p = (endR e, endL e))) ∨
       (e ∈ Fh ∧ p = ori e)) := by
    intro p hp
    simp only [B, B1L, B1R, Bh, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact ⟨e, hend_link e, Or.inl ⟨he, Or.inl rfl⟩⟩
    · exact ⟨e, (hend_link e).symm, Or.inl ⟨he, Or.inr rfl⟩⟩
    · exact ⟨e, hori_link e he, Or.inr ⟨he, rfl⟩⟩
  have hB_bip : IsBipMatching B := by
    refine ⟨fun u v₁ v₂ h1 h2 => ?_, fun u₁ u₂ v h1 h2 => ?_⟩
    · obtain ⟨e₁, hl₁, hc₁⟩ := hB_mem_edge (u, v₁) h1
      obtain ⟨e₂, hl₂, hc₂⟩ := hB_mem_edge (u, v₂) h2
      rcases hc₁ with ⟨he₁F1, _⟩ | ⟨he₁Fh, h1p⟩
      · have hMe₂ : 0 < M e₂ := by
          rcases hc₂ with ⟨he₂, _⟩ | ⟨he₂, _⟩ <;>
            have := (Finset.mem_filter.mp he₂).2 <;> linarith
        have heq := hF1_alone u e₁ he₁F1 (inc_left_of_isLink hl₁) e₂ (inc_left_of_isLink hl₂) hMe₂
        subst heq
        have := hl₁.ends_eq.symm.trans hl₂.ends_eq
        rcases Sym2.eq_iff.mp this with ⟨_, rfl⟩ | ⟨_, hv1u⟩
        · rfl
        · exact absurd hv1u.symm (hG.ne_of_isLink hl₁)
      · rcases hc₂ with ⟨he₂F1, _⟩ | ⟨he₂Fh, h2p⟩
        · have hMe₁ : 0 < M e₁ := by have := (Finset.mem_filter.mp he₁Fh).2; linarith
          have heq := hF1_alone u e₂ he₂F1 (inc_left_of_isLink hl₂) e₁ (inc_left_of_isLink hl₁) hMe₁
          subst heq
          have h0 := (Finset.mem_filter.mp he₁Fh).2
          have h1' := (Finset.mem_filter.mp he₂F1).2
          linarith
        · have heq : e₁ = e₂ := Finset.card_le_one.mp (hori_out u)
            e₁ (Finset.mem_filter.mpr ⟨he₁Fh, (congrArg Prod.fst h1p).symm⟩)
            e₂ (Finset.mem_filter.mpr ⟨he₂Fh, (congrArg Prod.fst h2p).symm⟩)
          subst heq
          exact congrArg Prod.snd (h1p.trans h2p.symm)
    · obtain ⟨e₁, hl₁, hc₁⟩ := hB_mem_edge (u₁, v) h1
      obtain ⟨e₂, hl₂, hc₂⟩ := hB_mem_edge (u₂, v) h2
      rcases hc₁ with ⟨he₁F1, _⟩ | ⟨he₁Fh, h1p⟩
      · have hMe₂ : 0 < M e₂ := by
          rcases hc₂ with ⟨he₂, _⟩ | ⟨he₂, _⟩ <;>
            have := (Finset.mem_filter.mp he₂).2 <;> linarith
        have heq := hF1_alone v e₁ he₁F1 (inc_right_of_isLink hl₁) e₂ (inc_right_of_isLink hl₂) hMe₂
        subst heq
        have := hl₁.ends_eq.symm.trans hl₂.ends_eq
        rcases Sym2.eq_iff.mp this with ⟨rfl, _⟩ | ⟨hu1v, _⟩
        · rfl
        · exact absurd hu1v (hG.ne_of_isLink hl₁)
      · rcases hc₂ with ⟨he₂F1, _⟩ | ⟨he₂Fh, h2p⟩
        · have hMe₁ : 0 < M e₁ := by have := (Finset.mem_filter.mp he₁Fh).2; linarith
          have heq := hF1_alone v e₂ he₂F1 (inc_right_of_isLink hl₂) e₁
            (inc_right_of_isLink hl₁) hMe₁
          subst heq
          have h0 := (Finset.mem_filter.mp he₁Fh).2
          have h1' := (Finset.mem_filter.mp he₂F1).2
          linarith
        · have heq : e₁ = e₂ := Finset.card_le_one.mp (hori_in v)
            e₁ (Finset.mem_filter.mpr ⟨he₁Fh, (congrArg Prod.snd h1p).symm⟩)
            e₂ (Finset.mem_filter.mpr ⟨he₂Fh, (congrArg Prod.snd h2p).symm⟩)
          subst heq
          exact congrArg Prod.fst (h1p.trans h2p.symm)
  have hB1L_card : B1L.card = F1.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h => ?_
    have hL : endL e₁ = endL e₂ := congrArg Prod.fst h
    exact (hF1_alone (endL e₁) e₁ he₁ (inc_left_of_isLink (hend_link e₁)) e₂
      (hL ▸ inc_left_of_isLink (hend_link e₂))
      (by have := (Finset.mem_filter.mp he₂).2; linarith)).symm
  have hB1R_card : B1R.card = F1.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h => ?_
    have hR : endR e₁ = endR e₂ := congrArg Prod.fst h
    exact (hF1_alone (endR e₁) e₁ he₁ (inc_right_of_isLink (hend_link e₁)) e₂
      (hR ▸ inc_right_of_isLink (hend_link e₂))
      (by have := (Finset.mem_filter.mp he₂).2; linarith)).symm
  have hBh_card : Bh.card = Fh.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h => ?_
    exact Finset.card_le_one.mp (hori_out (ori e₁).1)
      e₁ (Finset.mem_filter.mpr ⟨he₁, rfl⟩)
      e₂ (Finset.mem_filter.mpr ⟨he₂, (congrArg Prod.fst h).symm⟩)
  have hdisj_1L_1R : Disjoint B1L B1R := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e₂, he₂, h2eq⟩ := Finset.mem_image.mp h2
    have hL : endR e₂ = endL e₁ := congrArg Prod.fst h2eq
    have heq := hF1_alone (endL e₁) e₁ he₁ (inc_left_of_isLink (hend_link e₁)) e₂
      (hL ▸ inc_right_of_isLink (hend_link e₂))
      (by have := (Finset.mem_filter.mp he₂).2; linarith)
    subst heq
    exact hG.ne_of_isLink (hend_link e₂) hL.symm
  have hdisj_1_h : Disjoint (B1L ∪ B1R) Bh := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1L | h1R
    · obtain ⟨e₁, he₁, h1eq⟩ := Finset.mem_image.mp h1L
      have hL : endL e₁ = (ori e₂).1 := congrArg Prod.fst h1eq
      have heq := hF1_alone (endL e₁) e₁ he₁ (inc_left_of_isLink (hend_link e₁)) e₂
        (hL ▸ inc_left_of_isLink (hori_link e₂ he₂))
        (by have := (Finset.mem_filter.mp he₂).2; linarith)
      subst heq
      have h0 := (Finset.mem_filter.mp he₁).2
      have h1' := (Finset.mem_filter.mp he₂).2
      linarith
    · obtain ⟨e₁, he₁, h1eq⟩ := Finset.mem_image.mp h1R
      have hR : endR e₁ = (ori e₂).1 := congrArg Prod.fst h1eq
      have heq := hF1_alone (endR e₁) e₁ he₁ (inc_right_of_isLink (hend_link e₁)) e₂
        (hR ▸ inc_left_of_isLink (hori_link e₂ he₂))
        (by have := (Finset.mem_filter.mp he₂).2; linarith)
      subst heq
      have h0 := (Finset.mem_filter.mp he₁).2
      have h1' := (Finset.mem_filter.mp he₂).2
      linarith
  have hB_card : B.card = 2 * F1.card + Fh.card := by
    dsimp only [B]
    rw [Finset.card_union_of_disjoint hdisj_1_h, Finset.card_union_of_disjoint hdisj_1L_1R,
      hB1L_card, hB1R_card, hBh_card]
    omega
  have hsize : matchingSize M = (F1.card : ℝ) + (Fh.card : ℝ) / 2 := by
    rw [matchingSize_eq]
    have hdisj_F : Disjoint F1 Fh := by
      rw [Finset.disjoint_filter]; intro e _ h1 h2; linarith
    have hzero : ∀ e ∈ (Finset.univ : Finset E), e ∉ F1 ∪ Fh → M e = 0 := by
      intro e _ hn
      rcases hM.half_integral e with h | h | h
      · exact h
      · exact absurd (Finset.mem_union_right F1 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)) hn
      · exact absurd (Finset.mem_union_left Fh (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)) hn
    rw [← Finset.sum_subset (Finset.subset_univ (F1 ∪ Fh)) hzero,
      Finset.sum_union hdisj_F]
    have hs1 : ∑ e ∈ F1, M e = (F1.card : ℝ) := by
      rw [Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsh : ∑ e ∈ Fh, M e = (Fh.card : ℝ) / 2 := by
      rw [Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hs1, hsh]
  refine ⟨B, hB_bip, ?_, ?_, ?_⟩
  · rw [hB_card, hsize]; push_cast; ring
  · intro p hp
    obtain ⟨e, hl, hc⟩ := hB_mem_edge p hp
    refine ⟨e, hl, ?_⟩
    rcases hc with ⟨he, _⟩ | ⟨he, _⟩ <;> have := (Finset.mem_filter.mp he).2 <;> linarith
  · intro w
    rw [isSaturated_iff]
    let F1w := F1.filter fun e => G.Inc e w
    let Fhw := Fh.filter fun e => G.Inc e w
    have hload_w : vertexLoad G M w = (F1w.card : ℝ) + (Fhw.card : ℝ) / 2 := by
      rw [vertexLoad_eq]
      have hsub : F1w ∪ Fhw ⊆ incEdges G w := by
        intro e he
        rcases Finset.mem_union.mp he with h | h <;>
          exact (mem_incEdges G).mpr (Finset.mem_filter.mp h).2
      have hdisj : Disjoint F1w Fhw := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
        linarith
      have hzero : ∀ e ∈ incEdges G w, e ∉ F1w ∪ Fhw → M e = 0 := by
        intro e he hn
        have hinc := (mem_incEdges G).mp he
        rcases hM.half_integral e with h | h | h
        · exact h
        · exact absurd (Finset.mem_union_right F1w
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩, hinc⟩)) hn
        · exact absurd (Finset.mem_union_left Fhw
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩, hinc⟩)) hn
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
      have hs1 : ∑ e ∈ F1w, M e = (F1w.card : ℝ) := by
        rw [Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsh : ∑ e ∈ Fhw, M e = (Fhw.card : ℝ) / 2 := by
        rw [Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
          Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hs1, hsh]
    have hFhw_split : (Fh.filter fun e => (ori e).1 = w).card +
        (Fh.filter fun e => (ori e).2 = w).card = Fhw.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Fhw, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨he, h1⟩ | ⟨he, h2⟩)
          · exact ⟨he, h1 ▸ inc_left_of_isLink (hori_link e he)⟩
          · exact ⟨he, h2 ▸ inc_right_of_isLink (hori_link e he)⟩
        · rintro ⟨he, hinc⟩
          have hl := hori_link e he
          rw [Multigraph.inc_iff, hl.ends_eq, Sym2.mem_iff] at hinc
          rcases hinc with rfl | rfl
          · exact Or.inl ⟨he, rfl⟩
          · exact Or.inr ⟨he, rfl⟩
      · rw [Finset.disjoint_filter]
        intro e he h1 h2
        exact hG.ne_of_isLink (hori_link e he) (h1.trans h2.symm)
    constructor
    · intro hsat
      rw [hload_w] at hsat
      by_cases h1 : 0 < F1w.card
      · obtain ⟨e, he⟩ := Finset.card_pos.mp h1
        have heF1 := (Finset.mem_filter.mp he).1
        have heinc := (Finset.mem_filter.mp he).2
        have hl := hend_link e
        rw [Multigraph.inc_iff, hl.ends_eq, Sym2.mem_iff] at heinc
        rcases heinc with rfl | rfl
        · exact ⟨⟨endR e, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨e, heF1, rfl⟩))⟩,
            ⟨endR e, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, heF1, rfl⟩))⟩⟩
        · exact ⟨⟨endL e, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, heF1, rfl⟩))⟩,
            ⟨endL e, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨e, heF1, rfl⟩))⟩⟩
      · have hF1w0 : F1w.card = 0 := by omega
        rw [hF1w0] at hsat
        have hFhw2 : Fhw.card = 2 := by
          have : (Fhw.card : ℝ) = 2 := by linarith
          exact_mod_cast this
        have hout1 : 0 < (Fh.filter fun e => (ori e).1 = w).card := by
          have := hori_out w; have := hori_in w; omega
        have hin1 : 0 < (Fh.filter fun e => (ori e).2 = w).card := by
          have := hori_out w; have := hori_in w; omega
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hout1
        obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hin1
        have he₁Fh := (Finset.mem_filter.mp he₁).1
        have he₁_eq := (Finset.mem_filter.mp he₁).2
        have he₂Fh := (Finset.mem_filter.mp he₂).1
        have he₂_eq := (Finset.mem_filter.mp he₂).2
        exact ⟨⟨(ori e₁).2, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨e₁, he₁Fh, Prod.ext he₁_eq rfl⟩)⟩,
          ⟨(ori e₂).1, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨e₂, he₂Fh, Prod.ext rfl he₂_eq⟩)⟩⟩
    · rintro ⟨⟨v, hvB⟩, ⟨u, huB⟩⟩
      rw [hload_w]
      obtain ⟨e₁, hl₁, hc₁⟩ := hB_mem_edge (w, v) hvB
      obtain ⟨e₂, hl₂, hc₂⟩ := hB_mem_edge (u, w) huB
      rcases hc₁ with ⟨he₁F1, _⟩ | ⟨he₁Fh, h1p⟩
      · have h1pos : 1 ≤ F1w.card := Finset.card_pos.mpr
          ⟨e₁, Finset.mem_filter.mpr ⟨he₁F1, inc_left_of_isLink hl₁⟩⟩
        have hle1 := hM.toFractional.vertexLoad_le_one w
        rw [hload_w] at hle1
        have h1r : (1 : ℝ) ≤ (F1w.card : ℝ) := by exact_mod_cast h1pos
        have hhr : (0 : ℝ) ≤ (Fhw.card : ℝ) / 2 :=
          div_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      · rcases hc₂ with ⟨he₂F1, _⟩ | ⟨he₂Fh, h2p⟩
        · have h1pos : 1 ≤ F1w.card := Finset.card_pos.mpr
            ⟨e₂, Finset.mem_filter.mpr ⟨he₂F1, inc_right_of_isLink hl₂⟩⟩
          have hle1 := hM.toFractional.vertexLoad_le_one w
          rw [hload_w] at hle1
          have h1r : (1 : ℝ) ≤ (F1w.card : ℝ) := by exact_mod_cast h1pos
          have hhr : (0 : ℝ) ≤ (Fhw.card : ℝ) / 2 :=
            div_nonneg (Nat.cast_nonneg _) (by linarith)
          linarith
        · have hout1 : 1 ≤ (Fh.filter fun e => (ori e).1 = w).card :=
            Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁Fh, (congrArg Prod.fst h1p).symm⟩⟩
          have hin1 : 1 ≤ (Fh.filter fun e => (ori e).2 = w).card :=
            Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he₂Fh, (congrArg Prod.snd h2p).symm⟩⟩
          have h2 : 2 ≤ Fhw.card := by omega
          have hle1 := hM.toFractional.vertexLoad_le_one w
          rw [hload_w] at hle1
          have h2r : (2 : ℝ) ≤ (Fhw.card : ℝ) := by exact_mod_cast h2
          have h1r : (0 : ℝ) ≤ (F1w.card : ℝ) := Nat.cast_nonneg _
          linarith

/-- **Charging 3/2-approximation lemma** (`main.tex:397-400, 438-441`):
if two bipartite matchings `M'', N'' ⊆ V × V` satisfy `2 * |N''| > 3 * |M''|`, then either:
1. there is an edge `(u, v) ∈ N''` with `u` left-unmatched and `v` right-unmatched in `M''`, or
2. there is a 3-edge alternating path `(u₁, v₁) ∈ N''`, `(u₂, v₁) ∈ M''`, `(u₂, v₂) ∈ N''` with
   `u₁` left-unmatched in `M''`, `v₂` right-unmatched in `M''`, `u₁ ≠ u₂`, and `v₁ ≠ v₂`. -/
theorem bipartite_three_halves_or_short_component {M'' N'' : Finset (V × V)}
    (hM : IsBipMatching M'') (hN : IsBipMatching N'')
    (hgt : 3 * M''.card < 2 * N''.card) :
    (∃ u v, (u, v) ∈ N'' ∧ ¬ IsLeftMatched M'' u ∧ ¬ IsRightMatched M'' v) ∨
    (∃ u₁ v₁ u₂ v₂, (u₁, v₁) ∈ N'' ∧ (u₂, v₁) ∈ M'' ∧ (u₂, v₂) ∈ N'' ∧
      ¬ IsLeftMatched M'' u₁ ∧ ¬ IsRightMatched M'' v₂ ∧ u₁ ≠ u₂ ∧ v₁ ≠ v₂) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨hNo1, hNo3⟩ := hnone
  let ch : (V × V) → (V × V) → ℕ := fun e f =>
    if e ∈ M'' then (if f = e then 2 else 0)
    else
      (if f.1 = e.1 then (if IsRightMatched M'' e.2 then 1 else 2) else 0) +
      (if f.2 = e.2 then (if IsLeftMatched M'' e.1 then 1 else 2) else 0)
  have hrow : ∀ e ∈ N'', ∑ f ∈ M'', ch e f = 2 := by
    intro e heN
    rcases e with ⟨u, v⟩
    by_cases heM : (u, v) ∈ M''
    · dsimp only [ch]
      simp only [heM, ↓reduceIte, Finset.sum_ite_eq']
    · dsimp only [ch]
      simp only [heM, ↓reduceIte, Finset.sum_add_distrib]
      have hL_sum :
          ∑ f ∈ M'', (if f.1 = u then (if IsRightMatched M'' v then 1 else 2) else 0) =
            if IsLeftMatched M'' u then (if IsRightMatched M'' v then 1 else 2) else 0 := by
        by_cases hL : IsLeftMatched M'' u
        · obtain ⟨v', hv'⟩ := hL
          have hL' : IsLeftMatched M'' u := ⟨v', hv'⟩
          simp only [hL', ↓reduceIte]
          rw [Finset.sum_eq_single (u, v')]
          · simp
          · intro f hf hne
            have : f.1 ≠ u := fun h1 => hne (Prod.ext h1 (hM.left_unique u f.2 v' (h1 ▸ hf) hv'))
            simp [this]
          · intro hnot; exact absurd hv' hnot
        · simp only [hL, ↓reduceIte]
          refine Finset.sum_eq_zero fun f hf => ?_
          have : f.1 ≠ u := fun h1 => hL ⟨f.2, h1 ▸ hf⟩
          simp [this]
      have hR_sum :
          ∑ f ∈ M'', (if f.2 = v then (if IsLeftMatched M'' u then 1 else 2) else 0) =
            if IsRightMatched M'' v then (if IsLeftMatched M'' u then 1 else 2) else 0 := by
        by_cases hR : IsRightMatched M'' v
        · obtain ⟨u', hu'⟩ := hR
          have hR' : IsRightMatched M'' v := ⟨u', hu'⟩
          simp only [hR', ↓reduceIte]
          rw [Finset.sum_eq_single (u', v)]
          · simp
          · intro f hf hne
            have : f.2 ≠ v := fun h2 => hne (Prod.ext (hM.right_unique f.1 u' v (h2 ▸ hf) hu') h2)
            simp [this]
          · intro hnot; exact absurd hu' hnot
        · simp only [hR, ↓reduceIte]
          refine Finset.sum_eq_zero fun f hf => ?_
          have : f.2 ≠ v := fun h2 => hR ⟨f.1, h2 ▸ hf⟩
          simp [this]
      rw [hL_sum, hR_sum]
      by_cases hL : IsLeftMatched M'' u <;> by_cases hR : IsRightMatched M'' v
      · simp [hL, hR]
      · simp [hL, hR]
      · simp [hL, hR]
      · exact absurd (hNo1 u v heN hL) hR
  have hcol : ∀ f ∈ M'', ∑ e ∈ N'', ch e f ≤ 3 := by
    intro f hfM
    rcases f with ⟨u₂, v₁⟩
    by_cases hfN : (u₂, v₁) ∈ N''
    · have hsingle : ∑ e ∈ N'', ch e (u₂, v₁) = ch (u₂, v₁) (u₂, v₁) := by
        refine Finset.sum_eq_single (u₂, v₁) (fun e heN hne => ?_) (fun h => absurd hfN h)
        rcases e with ⟨a, b⟩
        dsimp only [ch]
        by_cases heM : (a, b) ∈ M''
        · simp [heM, Ne.symm hne]
        · have ha : u₂ ≠ a := fun h => hne (Prod.ext h.symm (hN.left_unique u₂ b v₁ (h ▸ heN) hfN))
          have hb : v₁ ≠ b := fun h => hne (Prod.ext (hN.right_unique a u₂ v₁ (h ▸ heN) hfN) h.symm)
          simp [heM, ha, hb]
      rw [hsingle]
      simp [ch, hfM]
    · have hsum_le :
          ∑ e ∈ N'', ch e (u₂, v₁) =
            (∑ e ∈ N'',
              if e ∉ M'' ∧ u₂ = e.1 then (if IsRightMatched M'' e.2 then 1 else 2) else 0) +
            (∑ e ∈ N'',
              if e ∉ M'' ∧ v₁ = e.2 then (if IsLeftMatched M'' e.1 then 1 else 2) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e heN => ?_
        have hne : (u₂, v₁) ≠ e := fun h => hfN (h ▸ heN)
        dsimp only [ch]
        by_cases heM : e ∈ M''
        · simp [heM, hne]
        · simp [heM]
      rw [hsum_le]
      have hterm1 : (∑ e ∈ N'',
          if e ∉ M'' ∧ u₂ = e.1 then (if IsRightMatched M'' e.2 then 1 else 2) else 0) ≤
          if ∃ v₂, (u₂, v₂) ∈ N'' ∧ ¬ IsRightMatched M'' v₂ then 2 else 1 := by
        by_cases hex : ∃ v₂, (u₂, v₂) ∈ N''
        · obtain ⟨v₂, hv₂⟩ := hex
          rw [Finset.sum_eq_single (u₂, v₂)]
          · by_cases h1 : (u₂, v₂) ∉ M''
            · by_cases hR : IsRightMatched M'' v₂
              · simp only [h1, hR, ↓reduceIte]
                split_ifs <;> omega
              · have hex2 : ∃ v₂, (u₂, v₂) ∈ N'' ∧ ¬ IsRightMatched M'' v₂ := ⟨v₂, hv₂, hR⟩
                simp [h1, hR, hex2]
            · simp [h1]
          · intro e heN hne
            have hu : u₂ ≠ e.1 := fun h =>
              hne (Prod.ext h.symm (hN.left_unique u₂ e.2 v₂ (h ▸ heN) hv₂))
            simp [hu]
          · intro hnot; exact absurd hv₂ hnot
        · push Not at hex
          have hz : ∀ e ∈ N'',
              (if e ∉ M'' ∧ u₂ = e.1 then
                (if IsRightMatched M'' e.2 then 1 else 2) else 0) = 0 := by
            intro e heN
            have hu : u₂ ≠ e.1 := fun h => hex e.2 (h ▸ heN)
            simp [hu]
          rw [Finset.sum_eq_zero hz]; omega
      have hterm2 : (∑ e ∈ N'',
          if e ∉ M'' ∧ v₁ = e.2 then (if IsLeftMatched M'' e.1 then 1 else 2) else 0) ≤
          if ∃ u₁, (u₁, v₁) ∈ N'' ∧ ¬ IsLeftMatched M'' u₁ then 2 else 1 := by
        by_cases hex : ∃ u₁, (u₁, v₁) ∈ N''
        · obtain ⟨u₁, hu₁⟩ := hex
          rw [Finset.sum_eq_single (u₁, v₁)]
          · by_cases h1 : (u₁, v₁) ∉ M''
            · by_cases hL : IsLeftMatched M'' u₁
              · simp only [h1, hL, ↓reduceIte]
                split_ifs <;> omega
              · have hex2 : ∃ u₁, (u₁, v₁) ∈ N'' ∧ ¬ IsLeftMatched M'' u₁ := ⟨u₁, hu₁, hL⟩
                simp [h1, hL, hex2]
            · simp [h1]
          · intro e heN hne
            have hv : v₁ ≠ e.2 := fun h =>
              hne (Prod.ext (hN.right_unique e.1 u₁ v₁ (h ▸ heN) hu₁) h.symm)
            simp [hv]
          · intro hnot; exact absurd hu₁ hnot
        · push Not at hex
          have hz : ∀ e ∈ N'',
              (if e ∉ M'' ∧ v₁ = e.2 then
                (if IsLeftMatched M'' e.1 then 1 else 2) else 0) = 0 := by
            intro e heN
            have hv : v₁ ≠ e.2 := fun h => hex e.1 (h ▸ heN)
            simp [hv]
          rw [Finset.sum_eq_zero hz]; omega
      by_cases hA : ∃ v₂, (u₂, v₂) ∈ N'' ∧ ¬ IsRightMatched M'' v₂
      · by_cases hB : ∃ u₁, (u₁, v₁) ∈ N'' ∧ ¬ IsLeftMatched M'' u₁
        · obtain ⟨v₂, hv₂N, hv₂U⟩ := hA
          obtain ⟨u₁, hu₁N, hu₁U⟩ := hB
          have hu_ne : u₁ ≠ u₂ := fun h => hu₁U ⟨v₁, h ▸ hfM⟩
          have hv_ne : v₁ ≠ v₂ := fun h => hv₂U ⟨u₂, h ▸ hfM⟩
          exact absurd (hNo3 u₁ v₁ u₂ v₂ hu₁N hfM hv₂N hu₁U hv₂U hu_ne) hv_ne
        · simp only [hA, hB, ↓reduceIte] at hterm1 hterm2; omega
      · simp only [hA, ↓reduceIte] at hterm1
        by_cases hB : ∃ u₁, (u₁, v₁) ∈ N'' ∧ ¬ IsLeftMatched M'' u₁
        · simp only [hB, ↓reduceIte] at hterm2; omega
        · simp only [hB, ↓reduceIte] at hterm2; omega
  have htot1 : ∑ e ∈ N'', ∑ f ∈ M'', ch e f = 2 * N''.card := by
    rw [Finset.sum_congr rfl hrow]; simp [mul_comm]
  have htot2 : ∑ f ∈ M'', ∑ e ∈ N'', ch e f ≤ 3 * M''.card := by
    calc
      ∑ f ∈ M'', ∑ e ∈ N'', ch e f ≤ ∑ _f ∈ M'', 3 := Finset.sum_le_sum hcol
      _ = 3 * M''.card := by simp [mul_comm]
  rw [Finset.sum_comm, htot1] at htot2
  omega

/-- Injectivity of left vertices along an `N''-M''` alternating chain starting from an
`M''`-left-unmatched vertex (`main.tex:614-615`). -/
theorem bip_alternating_seq_injective {M'' N'' : Finset (V × V)}
    (hM : IsBipMatching M'') (hN : IsBipMatching N'')
    {m : ℕ} {u v : ℕ → V}
    (hu0 : ¬ IsLeftMatched M'' (u 0))
    (hNstep : ∀ k < m, (u k, v k) ∈ N'')
    (hMstep : ∀ k < m, (u (k + 1), v k) ∈ M'') :
    ∀ i j, i ≤ m → j ≤ m → u i = u j → i = j := by
  suffices h : ∀ j, j ≤ m → ∀ i, i < j → u i ≠ u j by
    intro i j hi hj heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (h j hj i hlt)
    · rfl
    · exact absurd heq.symm (h i hi j hgt)
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro hjm i hij heq
    cases i with
    | zero =>
      exact hu0 ⟨v j, heq ▸ hMstep j (by omega)⟩
    | succ i =>
      have hv_eq : v i = v j :=
        hM.left_unique (u (i + 1)) (v i) (v j)
          (hMstep i (by omega)) (heq ▸ hMstep j (by omega))
      have hu_eq : u i = u j :=
        hN.right_unique (u i) (u j) (v i)
          (hNstep i (by omega)) (hv_eq ▸ hNstep j (by omega))
      exact ih (by omega) i (by omega) hu_eq

/-- Pigeonhole contradiction for critical alternating chains (`main.tex:614-615`):
there cannot exist an `N''-M''` alternating chain of `|C| + 1` vertices all lying in `C`
starting from an `M''`-left-unmatched vertex. -/
theorem bip_alternating_contradiction {M'' N'' : Finset (V × V)} {C : Finset V}
    (hM : IsBipMatching M'') (hN : IsBipMatching N'')
    {u v : ℕ → V}
    (hu0 : ¬ IsLeftMatched M'' (u 0))
    (hmem : ∀ k ≤ C.card, u k ∈ C)
    (hNstep : ∀ k < C.card, (u k, v k) ∈ N'')
    (hMstep : ∀ k < C.card, (u (k + 1), v k) ∈ M'') :
    False := by
  let f : Fin (C.card + 1) → {x // x ∈ C} := fun k => ⟨u k.val, hmem k.val (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hu : u a.val = u b.val := congrArg Subtype.val hab
    exact Fin.ext (bip_alternating_seq_injective hM hN hu0 hNstep hMstep
      a.val b.val (by omega) (by omega) hu)
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

end DoubleCover

end Papers.arxiv_2409_16173
