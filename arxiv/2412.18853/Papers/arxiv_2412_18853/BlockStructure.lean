module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.TutteBerge
public import Papers.arxiv_2412_18853.StarBlockDecomp
public import Papers.arxiv_2412_18853.StarExtremal

import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Reduced Star-Extremal Block Structure (Lemmas 2.8, 2.9, and 2.10)

Formalizes the star-extremal block-reduction machinery from Section 2 of Xiamiao Zhao and
Mei Lu, *Generalized Turán problems for a matching and long cycles* (`arXiv:2412.18853`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 1: `StarExtremalData` Bundled Structure -/

/-- Bundled star-extremal graph data centered at hub `s₁ ∈ S₀` with main clique `S₀`,
leaf set `Y` of order `≥ 2 * s + a + 4`, and first block `B₀` of cardinality `≥ M_B₁`. -/
structure StarExtremalData {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r a s M_B₁ : ℕ) where
  /-- Main `(a - 1) / 2`-clique `S₀` inside the distinguished first block. -/
  S₀ : Finset V
  /-- Distinguished set `Y` of leaves whose common neighborhood is `S₀`. -/
  Y : Finset V
  /-- Hub vertex shared by all star blocks. -/
  s₁ : V
  hs₁ : s₁ ∈ S₀
  /-- Star-block decomposition centered at `s₁`. -/
  d : StarBlockData G s₁
  S₀_sub : S₀ ⊆ d.blocks ⟨0, d.h_pos⟩
  Y_sub : Y ⊆ d.blocks ⟨0, d.h_pos⟩
  disj_S₀_Y : Disjoint S₀ Y
  S₀_card : S₀.card = (a - 1) / 2
  S₀_clique : G.IsClique (S₀ : Set V)
  Y_nbr : ∀ y ∈ Y, G.neighborFinset y = S₀
  Y_ge : 2 * s + a + 4 ≤ Y.card
  B₀_ge : M_B₁ ≤ (d.blocks ⟨0, d.h_pos⟩).card
  ext : IsExtremalGraph G r a s
  B₀_2conn : (G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).IsVertexConnected 2
  B₀_match_ge : (a - 1) / 2 ≤ (G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber
  s₁_covered : ((G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).induce
      ({⟨s₁, d.s₁_mem ⟨0, d.h_pos⟩⟩}ᶜ : Set (d.blocks ⟨0, d.h_pos⟩ : Set V))).matchingNumber + 1 =
    (G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber
  match_decomp : G.matchingNumber = (G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber +
    ∑ i : {i : Fin d.h // i.1 ≠ 0}, (G.induce ((d.blocks i.1).erase s₁ : Set V)).matchingNumber

/-- The distinguished first block `B₀ = d.blocks ⟨0, d.h_pos⟩` of `StarExtremalData`. -/
@[expose] def StarExtremalData.B₀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a s M_B₁ : ℕ} (data : StarExtremalData G r a s M_B₁) : Finset V :=
  data.d.blocks ⟨0, data.d.h_pos⟩

/-- Definitional expansion of `StarExtremalData.B₀`. -/
theorem StarExtremalData.B₀_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a s M_B₁ : ℕ} (data : StarExtremalData G r a s M_B₁) :
    data.B₀ = data.d.blocks ⟨0, data.d.h_pos⟩ := rfl

/-- In `StarExtremalData`, every vertex of `Y` is adjacent to `u` iff `u ∈ S₀`. -/
theorem StarExtremalData.adj_Y_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a s M_B₁ : ℕ} (data : StarExtremalData G r a s M_B₁)
    {y u : V} (hy : y ∈ data.Y) : G.Adj y u ↔ u ∈ data.S₀ := by
  rw [← mem_neighborFinset, data.Y_nbr y hy]

/-! ### Section 2: Shared Graph, Block, and Matching Helpers -/

section Helpers
variable {V : Type*}

private lemma card_coe (S : Finset V) [Fintype (S : Set V)] : Fintype.card (S : Set V) = S.card :=
  Fintype.card_coe S

private lemma match_ind_le (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).matchingNumber ≤ S.card / 2 := by
  have h := matchingNumber_le_card_div_two (G.induce (S : Set V))
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h; omega

private lemma le_match [Finite V] {G : SimpleGraph V} {k : ℕ} (f g : Fin k → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j)
    (hadj : ∀ i, G.Adj (f i) (g i)) : k ≤ G.matchingNumber :=
  (le_matchingNumber_iff.trans cliqueUnion_two_isContained_iff).mpr ⟨f, g, hf, hg, hfg, hadj⟩

private lemma ex_match [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : k ≤ G.matchingNumber) :
    ∃ f g : Fin k → V, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ ∀ i, G.Adj (f i) (g i) :=
  cliqueUnion_two_isContained_iff.mp (le_matchingNumber_iff.mp hk)

private lemma le_match_cons [Finite V] {G : SimpleGraph V} {k : ℕ} {a b : V} (f g : Fin k → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j)
    (ha : ∀ i, f i ≠ a) (hb : ∀ i, g i ≠ b) (hba : ∀ i, f i ≠ b) (hab : ∀ i, g i ≠ a)
    (hne : a ≠ b) (h0 : G.Adj a b) (hadj : ∀ i, G.Adj (f i) (g i)) :
    k + 1 ≤ G.matchingNumber :=
  le_match (Fin.cases a f) (Fin.cases b g)
    (fun i j heq ↦ by
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cases_zero, Fin.cases_succ] at heq
      exacts [rfl, (ha _ heq.symm).elim, (ha _ heq).elim, congrArg Fin.succ (hf heq)])
    (fun i j heq ↦ by
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cases_zero, Fin.cases_succ] at heq
      exacts [rfl, (hb _ heq.symm).elim, (hb _ heq).elim, congrArg Fin.succ (hg heq)])
    (fun i j heq ↦ by
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cases_zero, Fin.cases_succ] at heq
      exacts [hne heq, (hab _ heq.symm).elim, (hba _ heq).elim, hfg _ _ heq])
    (fun i ↦ by cases i using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
                exacts [h0, hadj _])

private lemma two_mul_ncard_match [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.coe.edgeSet.ncard = Nat.card M.verts := by
  have hsupp : M.coe.support = Set.univ := by
    ext ⟨v, hv⟩; obtain ⟨w, hvw, _⟩ := hM hv
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨w, M.edge_vert hvw.symm⟩, hvw⟩⟩
  have hdeg : ∀ v : M.verts, (M.coe.neighborSet v).ncard ≤ 1 := fun ⟨v, hv⟩ ↦ by
    obtain ⟨w, hvw, hu⟩ := hM hv
    exact le_trans (Set.ncard_le_ncard (t := {⟨w, M.edge_vert hvw.symm⟩})
      fun ⟨z, _⟩ hzv ↦ Subtype.ext (hu z hzv)) (by simp)
  rw [ncard_edgeSet_eq_matchingNumber_of_forall_degree_le_one_of_support_univ hsupp hdeg,
    two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ hsupp hdeg]

private lemma isClique_match_eq {G : SimpleGraph V} {B : Finset V} (hK : G.IsClique (B : Set V)) :
    (G.induce (B : Set V)).matchingNumber = B.card / 2 := by
  classical refine le_antisymm (match_ind_le G B) ?_
  let e := (Fintype.equivFinOfCardEq (card_coe B)).symm
  exact le_match (fun m ↦ e ⟨2 * m.1, by omega⟩) (fun m ↦ e ⟨2 * m.1 + 1, by omega⟩)
    (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (e.injective h); omega))
    (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (e.injective h); omega))
    (fun _ _ h ↦ by have := Fin.mk.inj (e.injective h); omega)
    fun m ↦ hK (e _).2 (e _).2 fun h ↦ by have := Fin.mk.inj (e.injective (Subtype.ext h)); omega

private lemma clqOn_congr [DecidableEq V] {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] {A B : Finset V} (hAB : A = B)
    (hadj : ∀ x ∈ A, ∀ y ∈ A, G₁.Adj x y ↔ G₂.Adj x y) (r : ℕ) :
    (G₁.cliqueFinsetOn A r).card = (G₂.cliqueFinsetOn B r).card := by
  subst hAB; congr 1; ext T; simp only [mem_cliqueFinsetOn_iff]
  exact ⟨fun ⟨s, k, c⟩ ↦ ⟨s, fun x hx y hy ↦ (hadj x (s hx) y (s hy)).mp ∘ k hx hy, c⟩,
    fun ⟨s, k, c⟩ ↦ ⟨s, fun x hx y hy ↦ (hadj x (s hx) y (s hy)).mpr ∘ k hx hy, c⟩⟩

private lemma vc2_iso {G₁ G₂ : SimpleGraph V} {A B : Finset V} (hAB : A = B)
    (hadj : ∀ x ∈ A, ∀ y ∈ A, G₁.Adj x y ↔ G₂.Adj x y)
    (h2 : (G₂.induce (B : Set V)).IsVertexConnected 2) :
    (G₁.induce (A : Set V)).IsVertexConnected 2 :=
  (Iso.isVertexConnected_iff ({
    toFun := fun x ↦ ⟨x.1, hAB ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, hAB.symm ▸ y.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_rel_iff' := fun {x y} ↦ (hadj x.1 x.2 y.1 y.2).symm } :
    G₁.induce (A : Set V) ≃g G₂.induce (B : Set V))).mp h2

private lemma vc2_clq {G : SimpleGraph V} {B : Finset V} (h3 : 3 ≤ B.card)
    (hK : G.IsClique (B : Set V)) : (G.induce (B : Set V)).IsVertexConnected 2 := by
  classical
  have h3e : (3 : ℕ∞) ≤ ENat.card (B : Set V) := by
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h3
  exact IsVertexConnected.mono (G := ⊤) (fun x y h ↦ hK x.2 y.2 fun e ↦ h (Subtype.ext e))
    (isVertexConnected_top_iff.mpr h3e)

private lemma vc2_hub [Fintype V] {G : SimpleGraph V} (h3 : 3 ≤ Fintype.card V)
    (hhub : ∀ s : Set V, s.encard < 2 →
      ∃ h : V, ∃ hh : h ∉ s, ∀ w (hw : w ∉ s), (G.induce sᶜ).Reachable ⟨w, hw⟩ ⟨h, hh⟩) :
    G.IsVertexConnected 2 := by
  classical rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast h3, fun s hs u v ↦ ?_⟩
  obtain ⟨h, hh, hw⟩ := hhub s hs; exact (hw u.1 u.2).trans (hw v.1 v.2).symm

private lemma hub_lt2 {U S₀ : Finset V} (hS₀U : S₀ ⊆ U) (h2S : 2 ≤ S₀.card)
    {s : Set (U : Set V)} (hs : s.encard < 2) :
    ∃ h ∈ S₀, ∃ hh : h ∈ U, (⟨h, hh⟩ : (U : Set V)) ∉ s := by
  obtain ⟨u₀, hu₀, u₁, hu₁, hu₀₁⟩ := one_lt_card.mp h2S
  by_cases h0 : (⟨u₀, hS₀U hu₀⟩ : (U : Set V)) ∈ s
  · by_cases h1 : (⟨u₁, hS₀U hu₁⟩ : (U : Set V)) ∈ s
    · exfalso; refine not_le_of_gt hs (le_trans (le_of_eq (Set.encard_pair
        (fun h ↦ hu₀₁ (Subtype.mk.inj h)) : ({(⟨u₀, hS₀U hu₀⟩ : (U : Set V)),
          ⟨u₁, hS₀U hu₁⟩} : Set _).encard = 2).symm) (Set.encard_le_encard fun x hx ↦ ?_))
      rcases hx with rfl | rfl <;> assumption
    · exact ⟨u₁, hu₁, hS₀U hu₁, h1⟩
  · exact ⟨u₀, hu₀, hS₀U hu₀, h0⟩

private lemma block_of_avoid {G : SimpleGraph V} {B : Finset V} {s₁ : V} (hs₁ : s₁ ∈ B)
    (h2 : (G.induce (B : Set V)).IsVertexConnected 2)
    (hstay : ∀ u v : V, u ∉ B → v ≠ s₁ → G.Adj u v → v ∉ B) : G.IsBlock (B : Set V) := by
  classical
  have h2p := isVertexConnected_two_iff.mp h2; have h3' := h2p.1
  rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard] at h3'
  have h3 : 3 ≤ B.card := by exact_mod_cast h3'
  rw [isBlock_iff]; refine ⟨h2p.2.1, h2p.2.2, fun D hDconn hDnocut hsub ↦ ?_⟩
  refine Set.Subset.antisymm hsub fun w hwD ↦ by_contra fun hw_not ↦ ?_
  obtain ⟨u, huB, hus₁⟩ := exists_mem_ne (by omega : 1 < B.card) s₁
  obtain ⟨q, hq⟩ := (hDconn ⟨w, hwD⟩ ⟨u, hsub huB⟩).exists_walk_notMem_support_of_not_isCutVertex
    (hDnocut ⟨s₁, hsub hs₁⟩) (fun h ↦ hw_not ((Subtype.mk.inj h) ▸ hs₁))
    (fun h ↦ hus₁ (Subtype.mk.inj h))
  have hw : ∀ {a b : D} (p : (G.induce D).Walk a b), a.1 ∉ B → (∀ z ∈ p.support, z.1 ≠ s₁) →
      b.1 ∉ B := fun {a b} p ↦ by
    induction p with | nil => exact fun ha _ ↦ ha | @cons x y _ hxy _ ih =>
      exact fun hx hne ↦ ih (hstay x.1 y.1 hx (hne y (by simp)) hxy) fun w hw ↦ hne w (by simp [hw])
  exact hw q hw_not (fun z hz hzs ↦ hq ((Subtype.ext hzs : z = ⟨s₁, hsub hs₁⟩) ▸ hz)) huB

private lemma leaf_match_avoid [DecidableEq V] {G : SimpleGraph V} {A S₀ : Finset V}
    (hdisj : Disjoint S₀ A) (hAnbr : ∀ y ∈ A, ∀ z : V, G.Adj y z → z ∈ S₀)
    {k : ℕ} (f g : Fin k → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (hadj : ∀ i, G.Adj (f i) (g i)) :
    (A ∩ (univ.image f ∪ univ.image g)).card ≤ S₀.card ∧
    (S₀.card + 1 ≤ A.card → ∃ y₀ ∈ A, (∀ i, f i ≠ y₀) ∧ (∀ i, g i ≠ y₀)) := by
  let hit := univ.filter fun i : Fin k ↦ f i ∈ A ∨ g i ∈ A
  have h1 : hit.card ≤ S₀.card := card_le_card_of_injOn (fun i ↦ if f i ∈ A then g i else f i)
    (fun i hi ↦ by
      dsimp only; split_ifs with hfi
      exacts [hAnbr _ hfi _ (hadj i),
        hAnbr _ ((mem_filter.mp (mem_coe.mp hi)).2.resolve_left hfi) _ (hadj i).symm])
    fun _ _ _ _ heq ↦ by
      dsimp only at heq; split_ifs at heq
      exacts [hg heq, (hfg _ _ heq.symm).elim, (hfg _ _ heq).elim, hf heq]
  have h2 : A ∩ (univ.image f ∪ univ.image g) ⊆ hit.image fun i ↦ if f i ∈ A then f i else g i :=
    fun y hy ↦ by
      obtain ⟨hyA, hm⟩ := mem_inter.mp hy
      rcases mem_union.mp hm with h | h <;> obtain ⟨i, _, rfl⟩ := mem_image.mp h
      · exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, .inl hyA⟩, by simp [hyA]⟩
      · have hnf : f i ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj (hAnbr _ h _ (hadj i)) hyA
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, .inr hyA⟩, by simp [hnf]⟩
  have hhit := le_trans (card_le_card h2) (le_trans card_image_le h1)
  refine ⟨hhit, fun hcard ↦ ?_⟩; by_contra hall; push Not at hall
  have hsub : A ⊆ A ∩ (univ.image f ∪ univ.image g) := fun y hy ↦ mem_inter.mpr ⟨hy, by
    by_cases h1 : ∃ i, f i = y
    · obtain ⟨i, rfl⟩ := h1; exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    · obtain ⟨i, rfl⟩ := hall y hy (by push Not at h1; exact h1)
      exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
  have := card_le_card hsub; omega

private lemma cov_of_sub [Finite V] {H : SimpleGraph V} {B S₀ Y : Finset V} {s₁ : V} (hs₁ : s₁ ∈ S₀)
    (hSB : S₀ ⊆ B) (hYB : Y ⊆ B) (hdisj : Disjoint S₀ Y) (hc : S₀.card + 1 ≤ Y.card)
    (hN : ∀ y ∈ Y, ∀ z : V, H.Adj y z ↔ z ∈ S₀) :
    ((H.induce (B : Set V)).induce ({⟨s₁, hSB hs₁⟩}ᶜ : Set (B : Set V))).matchingNumber + 1 =
      (H.induce (B : Set V)).matchingNumber := by
  classical have : DecidableEq V := Classical.decEq V
  set HB := H.induce (B : Set V); set sB : (B : Set V) := ⟨s₁, hSB hs₁⟩
  let S' := S₀.subtype (· ∈ B); let Y' := Y.subtype (· ∈ B)
  have hdisj' : Disjoint S' Y' := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.disjoint_left.mp hdisj (mem_subtype.mp h1) (mem_subtype.mp h2)
  have hY'card : S'.card + 1 ≤ Y'.card := by
    rw [card_subtype, filter_true_of_mem fun _ hx ↦ hSB hx,
      card_subtype, filter_true_of_mem fun _ hx ↦ hYB hx]; exact hc
  have hN' : ∀ y ∈ Y', ∀ z : (B : Set V), HB.Adj y z ↔ z ∈ S' := fun y hy z ↦ by
    rw [mem_subtype] at hy ⊢; exact hN y.1 hy z.1
  apply le_antisymm
  · obtain ⟨f, g, hf, hg, hfg, hadj⟩ := ex_match (G := HB.induce ({sB}ᶜ : Set (B : Set V))) le_rfl
    obtain ⟨y₀, hy₀Y, hy₀f, hy₀g⟩ := (leaf_match_avoid (G := HB) hdisj'
      (fun y hy z hz ↦ (hN' y hy z).mp hz) (fun i ↦ (f i).1) (fun i ↦ (g i).1)
      (fun _ _ h ↦ hf (Subtype.ext h)) (fun _ _ h ↦ hg (Subtype.ext h))
      (fun i j h ↦ hfg i j (Subtype.ext h)) hadj).2 hY'card
    exact le_match_cons (fun i ↦ (f i).1) (fun i ↦ (g i).1) (fun _ _ h ↦ hf (Subtype.ext h))
      (fun _ _ h ↦ hg (Subtype.ext h)) (fun i j h ↦ hfg i j (Subtype.ext h)) (fun i ↦ (f i).2)
      hy₀g hy₀f (fun i ↦ (g i).2) (fun h ↦ Finset.disjoint_left.mp hdisj' (mem_subtype.mpr hs₁)
        (h ▸ hy₀Y)) ((hN' y₀ hy₀Y sB).mpr (mem_subtype.mpr hs₁)).symm hadj
  · cases hk : HB.matchingNumber with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨f, g, hf, hg, hfg, hadj⟩ := ex_match (le_of_eq hk.symm)
      by_cases hex : ∃ i₀ : Fin (k + 1), f i₀ = sB ∨ g i₀ = sB
      · obtain ⟨i₀, hi₀⟩ := hex
        have hne : ∀ j : Fin k, f (i₀.succAbove j) ≠ sB ∧ g (i₀.succAbove j) ≠ sB := fun j ↦ by
          have hji := Fin.succAbove_ne i₀ j; rcases hi₀ with h | h
          exacts [⟨fun h' ↦ hji (hf (h'.trans h.symm)), fun h' ↦ hfg i₀ _ (h.trans h'.symm)⟩,
            ⟨fun h' ↦ hfg _ i₀ (h'.trans h.symm), fun h' ↦ hji (hg (h'.trans h.symm))⟩]
        suffices k ≤ (HB.induce ({sB}ᶜ : Set (B : Set V))).matchingNumber by omega
        exact le_match (fun j ↦ ⟨f (i₀.succAbove j), (hne j).1⟩)
          (fun j ↦ ⟨g (i₀.succAbove j), (hne j).2⟩)
          (fun _ _ h ↦ Fin.succAbove_right_injective (hf (Subtype.mk.inj h)))
          (fun _ _ h ↦ Fin.succAbove_right_injective (hg (Subtype.mk.inj h)))
          (fun _ _ h ↦ hfg _ _ (Subtype.mk.inj h)) fun j ↦ hadj (i₀.succAbove j)
      · push Not at hex
        suffices k + 1 ≤ (HB.induce ({sB}ᶜ : Set (B : Set V))).matchingNumber by omega
        exact le_match (fun i ↦ ⟨f i, (hex i).1⟩) (fun i ↦ ⟨g i, (hex i).2⟩)
          (fun _ _ h ↦ hf (Subtype.mk.inj h)) (fun _ _ h ↦ hg (Subtype.mk.inj h))
          (fun _ _ h ↦ hfg _ _ (Subtype.mk.inj h)) hadj

private lemma aux_starData [Fintype V] [DecidableEq V] {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {r a s M_B₁ : ℕ} (ha : 5 ≤ a) (hr2 : 2 ≤ r) (S₀ Y : Finset V) (s₁ : V) (hs₁ : s₁ ∈ S₀)
    (B₀' : Finset V) (hS₀B₀ : S₀ ⊆ B₀') (hYB₀ : Y ⊆ B₀') (hdisj : Disjoint S₀ Y)
    (hS₀card : S₀.card = (a - 1) / 2) (hS₀clq : G'.IsClique (S₀ : Set V))
    (hYNbr : ∀ y ∈ Y, G'.neighborFinset y = S₀) (hYge : 2 * s + a + 4 ≤ Y.card)
    (hB₀ge : M_B₁ ≤ B₀'.card) (hcmf : IsCycleMatchingFree G' a s)
    (hNr_ge : genTuranNum (Fintype.card V) r a s ≤ (G'.cliqueFinset r).card)
    (hconn : G'.Connected) (hB₀_block : G'.IsBlock (B₀' : Set V)) :
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data : StarExtremalData S r a s M_B₁),
      data.B₀ = B₀' := by
  classical
  have hcardV : 2 ≤ Fintype.card V := by have := card_le_univ Y; omega
  obtain ⟨S, instS, d, hd0, hSindB₁, _, _, hLem21, hScyc_of, hSclq_eq⟩ :=
    exists_starGraph_of_connected G' hcardV hconn (B₀' : Set V) hB₀_block s₁
      (mem_coe.mpr (hS₀B₀ hs₁))
  have hSB₁ : ∀ u v, u ∈ (B₀' : Set V) → v ∈ (B₀' : Set V) → (S.Adj u v ↔ G'.Adj u v) :=
    fun u v hu hv ↦
      iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hSindB₁) ⟨u, hu⟩) ⟨v, hv⟩)
  have hSNbrY : ∀ y ∈ Y, ∀ z : V, S.Adj y z ↔ z ∈ S₀ := fun y hy z ↦ by
    have hyB₁ : y ∈ (B₀' : Set V) := hYB₀ hy
    refine ⟨fun hSyz ↦ ?_, fun hzS₀ ↦ (hSB₁ y z hyB₁ (hS₀B₀ hzS₀)).mpr
      ((mem_neighborFinset G' y z).mp (by rw [hYNbr y hy]; exact hzS₀))⟩
    obtain ⟨i, hyi, hzi⟩ := d.adj_iff y z hSyz
    have hi0 := d.eq_of_mem_of_ne hyi (mem_coe.mp (hd0.symm ▸ hyB₁))
      (fun h ↦ Finset.disjoint_left.mp hdisj hs₁ (h ▸ hy)); subst hi0
    rw [← hYNbr y hy, mem_neighborFinset]; exact (hSB₁ y z hyB₁ (hd0 ▸ mem_coe.mp hzi)).mp hSyz
  have hS_match_le : S.matchingNumber ≤ G'.matchingNumber := by
    obtain ⟨M, hM, _, hMc⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber S)
    rw [← hMc]; by_cases hcond : s₁ ∉ M.verts ∨ ∃ v ∈ (B₀' : Set V), M.Adj s₁ v
    · exact hLem21 M hM hcond
    · push Not at hcond; obtain ⟨hs₁M, _⟩ := hcond; obtain ⟨u, hMu, hMu_u⟩ := hM hs₁M
      have hYM : (Y.filter (· ∈ M.verts)).card ≤ S₀.card := card_le_card_of_injOn
        (fun y ↦ if hy : y ∈ M.verts then (hM hy).choose else s₁)
        (fun y hy ↦ by
          have hy' := mem_filter.mp (mem_coe.mp hy); simp only [hy'.2, dite_true, mem_coe]
          exact (hSNbrY y hy'.1 _).mp (M.adj_sub (hM hy'.2).choose_spec.1))
        fun y₁ hy₁ y₂ hy₂ heq ↦ by
          have h1 := mem_filter.mp (mem_coe.mp hy₁); have h2 := mem_filter.mp (mem_coe.mp hy₂)
          simp only [h1.2, h2.2, dite_true] at heq
          have hz1 : M.Adj (hM h1.2).choose y₁ := (hM h1.2).choose_spec.1.symm
          exact (hM (M.edge_vert hz1)).unique hz1 (heq ▸ (hM h2.2).choose_spec.1).symm
      obtain ⟨y₀, hy₀Y, hy₀M⟩ : ∃ y₀ ∈ Y, y₀ ∉ M.verts := by
        by_contra h; push Not at h
        have := card_le_card (show Y ⊆ Y.filter (· ∈ M.verts) from fun y hy ↦
          mem_filter.mpr ⟨hy, h y hy⟩); omega
      have hs₁y₀ : S.Adj s₁ y₀ := ((hSNbrY y₀ hy₀Y s₁).mpr hs₁).symm
      let M' : S.Subgraph := M.deleteVerts {s₁, u} ⊔ S.subgraphOfAdj hs₁y₀
      have hM' : M'.IsMatching := .sup (fun a ha ↦ by
        rw [Subgraph.deleteVerts_verts] at ha; obtain ⟨b, hMab, hMbu⟩ := hM ha.1
        have hb_ne : b ∉ ({s₁, u} : Set V) := by
          rintro (rfl | rfl)
          · exact ha.2 (.inr (hMu_u a hMab.symm))
          · exact ha.2 (.inl ((hM (M.edge_vert hMu.symm)).unique hMab.symm hMu.symm))
        exact ⟨b, (Subgraph.deleteVerts_adj).mpr ⟨ha.1, ha.2, M.edge_vert hMab.symm, hb_ne, hMab⟩,
          fun c hc ↦ hMbu c ((Subgraph.deleteVerts_adj).mp hc).2.2.2.2⟩) (.subgraphOfAdj hs₁y₀)
        (by rw [Set.disjoint_left]; intro a ha1 ha2
            have h1 := (M.deleteVerts {s₁, u}).support_subset_verts ha1
            have h2 := (S.subgraphOfAdj hs₁y₀).support_subset_verts ha2
            rw [Subgraph.deleteVerts_verts] at h1; rw [subgraphOfAdj_verts] at h2
            rcases h2 with rfl | rfl; exacts [h1.2 (.inl rfl), hy₀M h1.1])
      have hverts : M'.verts = insert y₀ (M.verts \ {u}) := by
        ext v; simp only [M', Subgraph.verts_sup, Subgraph.deleteVerts_verts, subgraphOfAdj_verts,
          Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h1, fun e ↦ h2 (.inr e)⟩)
          (fun h ↦ h.elim (fun e ↦ .inr ⟨e ▸ hs₁M, e ▸ (M.adj_sub hMu).ne⟩) (.inl ·)),
          fun h ↦ h.elim (fun e ↦ .inr (.inr e)) fun ⟨h1, h2⟩ ↦
            if hs : v = s₁ then .inr (.inl hs) else .inl ⟨h1, fun e ↦ e.elim hs h2⟩⟩
      have he_eq : M'.coe.edgeSet.ncard = M.coe.edgeSet.ncard := by
        have hv_eq : Nat.card M'.verts = Nat.card M.verts := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hverts,
            Set.ncard_insert_of_notMem (fun h : y₀ ∈ M.verts \ {u} ↦ hy₀M h.1) (Set.toFinite _),
            Set.ncard_sdiff_singleton_of_mem (M.edge_vert hMu.symm)]
          have hpos : 0 < M.verts.ncard := (Set.ncard_pos).mpr ⟨u, M.edge_vert hMu.symm⟩; omega
        have := two_mul_ncard_match hM; have := two_mul_ncard_match hM'; omega
      exact he_eq ▸ hLem21 M' hM' (.inr ⟨y₀, hYB₀ hy₀Y,
        Or.inr (show (S.subgraphOfAdj hs₁y₀).Adj s₁ y₀ by rw [subgraphOfAdj_adj])⟩)
  have hS_ext : IsExtremalGraph S r a s := by
    rw [isExtremalGraph_iff, isCycleMatchingFree_iff]
    exact ⟨⟨hScyc_of a (isCycleMatchingFree_iff.mp hcmf).1,
        le_trans hS_match_le (isCycleMatchingFree_iff.mp hcmf).2⟩,
      (hSclq_eq r hr2).trans (le_antisymm (card_cliqueFinset_le_genTuranNum G' hcmf) hNr_ge)⟩
  set B₀ : Finset V := d.blocks ⟨0, d.h_pos⟩; have hB₀_eq : B₀ = B₀' := coe_injective hd0
  have hS₀B₀' : S₀ ⊆ B₀ := hB₀_eq ▸ hS₀B₀; have hYB₀' : Y ⊆ B₀ := hB₀_eq ▸ hYB₀
  have hB₀_2conn := d.isVertexConnected_two_of_three_le (i := ⟨0, d.h_pos⟩)
    (by have := card_le_card hYB₀'; change 3 ≤ B₀.card; omega)
  have ha₀_le_B₀ : (a - 1) / 2 ≤ (S.induce (B₀ : Set V)).matchingNumber := by
    obtain ⟨Y', hY'sub, hY'card⟩ := exists_subset_card_eq (show (a - 1) / 2 ≤ Y.card by omega)
    let eS := (Fintype.equivFinOfCardEq (by simp [hS₀card] : Fintype.card S₀ = (a - 1) / 2)).symm
    let eY := (Fintype.equivFinOfCardEq (by simp [hY'card] : Fintype.card Y' = (a - 1) / 2)).symm
    exact le_match (fun i ↦ ⟨(eS i).1, hS₀B₀' (eS i).2⟩) (fun i ↦ ⟨(eY i).1,
      hYB₀' (hY'sub (eY i).2)⟩) (fun _ _ h ↦ eS.injective (Subtype.ext (Subtype.mk.inj h)))
      (fun _ _ h ↦ eY.injective (Subtype.ext (Subtype.mk.inj h)))
      (fun i j h ↦ Finset.disjoint_left.mp hdisj (eS i).2 ((Subtype.mk.inj h) ▸ hY'sub (eY j).2))
      fun i ↦ ((hSNbrY (eY i).1 (hY'sub (eY i).2) (eS i).1).mpr (eS i).2).symm
  have hcov := cov_of_sub (H := S) hs₁ hS₀B₀' hYB₀' hdisj (by omega) hSNbrY
  exact ⟨S, instS, ⟨S₀, Y, s₁, hs₁, d, hS₀B₀', hYB₀', hdisj, hS₀card,
    fun u hu v hv huv ↦ (hSB₁ u v (hS₀B₀ hu) (hS₀B₀ hv)).mpr (hS₀clq hu hv huv),
    fun y hy ↦ by ext u; rw [mem_neighborFinset]; exact hSNbrY y hy u,
    hYge, show M_B₁ ≤ B₀.card from hB₀_eq ▸ hB₀ge, hS_ext, hB₀_2conn, ha₀_le_B₀, hcov,
    d.matchingNumber_eq_of_covered hcov⟩, hB₀_eq⟩

end Helpers

/-- Constructing an initial `StarExtremalData` from Lemma 2.6 and the block-cut star theorem. -/
theorem exists_starExtremalData {a r s M_B₁ : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → IsExtremalGraph G r a s →
      ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data : StarExtremalData S r a s M_B₁),
        M_B₁ ≤ data.B₀.card := by
  obtain ⟨N₁, hN₁⟩ := exists_main_clique_and_leaves_ge ha hr2 hr hs (max (2 * s + a + 4) M_B₁)
  obtain ⟨N₂, hN₂⟩ := connected_of_isExtremalGraph ha hr2 hr hs
  refine ⟨max (max N₁ N₂) 2, fun {V} _ _ G _ hn hExt ↦ ?_⟩; classical
  have hGcmf := (isExtremalGraph_iff.mp hExt).1
  have hconn := hN₂ G (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn) hExt
  obtain ⟨X, hX⟩ := (tutte_berge_le_iff G).mp (isCycleMatchingFree_iff.mp hGcmf).2
  obtain ⟨S₀, Y, _, _, hS₀card, hYcard, hS₀clq, hYNbr⟩ :=
    hN₁ G X (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn) hExt hX
  have hdisj : Disjoint S₀ Y := Finset.disjoint_left.mpr fun v hvS hvY ↦
    G.loopless.irrefl v ((mem_neighborFinset G v v).mp ((hYNbr v hvY).symm ▸ hvS))
  have hU_2conn : (G.induce ((S₀ ∪ Y : Finset V) : Set V)).IsVertexConnected 2 := by
    refine vc2_hub (by rw [card_coe, card_union_of_disjoint hdisj]; omega) fun s hs_lt ↦ ?_
    obtain ⟨u, huS₀, huU, hus⟩ := hub_lt2 subset_union_left (by omega) hs_lt
    refine ⟨⟨u, huU⟩, hus, fun w hw ↦ ?_⟩
    by_cases hwu : w.1 = u
    · exact (Subtype.ext (Subtype.ext hwu) : (⟨w, hw⟩ : (sᶜ : Set _)) = ⟨_, hus⟩) ▸ Reachable.rfl
    · exact Adj.reachable ((mem_union.mp (mem_coe.mp w.2)).elim (fun h ↦ hS₀clq h huS₀ hwu)
        fun h ↦ (mem_neighborFinset G w.1 u).mp (by rw [hYNbr w.1 h]; exact huS₀))
  have hU_props := isVertexConnected_two_iff.mp hU_2conn
  obtain ⟨B₁, hB₁, hUB₁⟩ := exists_isBlock_superset hU_props.2.1 hU_props.2.2
  let B₀' : Finset V := univ.filter (· ∈ B₁)
  have hB₀'_coe : (B₀' : Set V) = B₁ := by ext v; simp [B₀']
  obtain ⟨s₁, hs₁S₀⟩ := card_pos.mp (show 0 < S₀.card by omega)
  obtain ⟨S, instS, data, _⟩ := aux_starData ha hr2 S₀ Y s₁ hs₁S₀ B₀'
    (fun v hv ↦ mem_coe.mp (hB₀'_coe ▸ hUB₁ (mem_coe.mpr (mem_union_left Y hv))))
    (fun v hv ↦ mem_coe.mp (hB₀'_coe ▸ hUB₁ (mem_coe.mpr (mem_union_right S₀ hv))))
    hdisj hS₀card hS₀clq hYNbr (le_trans (le_max_left _ _) hYcard)
    (le_trans (le_max_right _ _) (le_trans hYcard (card_le_card
      fun v hv ↦ mem_coe.mp (hB₀'_coe ▸ hUB₁ (mem_coe.mpr (mem_union_right S₀ hv))))))
    hGcmf (le_of_eq (isExtremalGraph_iff.mp hExt).2.symm) hconn (hB₀'_coe ▸ hB₁)
  exact ⟨S, instS, data, data.B₀_ge⟩

/-! ### Section 3: Vertex and Block Switching Operations -/

section Switching
variable {V : Type*}

private lemma walk_reach_avoid {G G' : SimpleGraph V} {B T : Finset V}
    (hrest : ∀ u v, u ∉ T → v ∉ T → (G'.Adj u v ↔ G.Adj u v)) :
    ∀ {a b : (B : Set V)} (q : (G.induce (B : Set V)).Walk a b),
      (∀ z ∈ q.support, z.1 ∉ T) → G'.Reachable a.1 b.1
  | _, _, .nil, _ => Reachable.rfl
  | _, _, .cons (v := b) hab q', hn =>
    (Adj.reachable ((hrest _ _ (hn _ (by simp))
      (hn b (by simp [Walk.start_mem_support]))).mpr hab)).trans
        (walk_reach_avoid hrest q' fun z hz ↦ hn z (by simp [hz]))

private lemma reach_avoid_set [DecidableEq V] {G G' : SimpleGraph V} {s₁ : V}
    (d : StarBlockData G s₁) {T : Finset V}
    (hrest : ∀ u v, u ∉ T → v ∉ T → (G'.Adj u v ↔ G.Adj u v))
    (hT : ∀ j (x : V) (hxj : x ∈ d.blocks j), x ∉ T → x ≠ s₁ →
      ∃ p : (G.induce (d.blocks j : Set V)).Walk ⟨s₁, d.s₁_mem j⟩ ⟨x, hxj⟩,
        ∀ z ∈ p.support, z.1 ∉ T)
    (hTconn : ∀ x ∈ T, G'.Reachable s₁ x) : G'.Connected := by
  have : Nonempty V := ⟨s₁⟩
  have hr : ∀ x : V, G'.Reachable s₁ x := fun x ↦ by
    by_cases hxT : x ∈ T
    · exact hTconn x hxT
    · by_cases hxs : x = s₁
      · subst hxs; exact Reachable.rfl
      · obtain ⟨j, hxj⟩ := d.cover x; obtain ⟨p, hp⟩ := hT j x hxj hxT hxs
        exact walk_reach_avoid hrest p hp
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

private lemma reroute_leaves [DecidableEq V] {G G' : SimpleGraph V} {S₀ Y T A : Finset V}
    (hY_nbr : ∀ y ∈ Y, ∀ u : V, G.Adj y u ↔ u ∈ S₀)
    (hT_indep : ∀ u ∈ T, ∀ v ∈ T, ¬ G'.Adj u v)
    (hT_nbr : ∀ u ∈ T, ∀ v : V, v ∉ T → (G'.Adj u v ↔ v ∈ S₀))
    (hrest : ∀ u v : V, u ∉ T → v ∉ T → (G'.Adj u v ↔ G.Adj u v))
    (hc : (A ∩ T).card ≤ (Y \ A).card) :
    ∃ σ : V → V, Set.InjOn σ (A : Set V) ∧
      (∀ x ∈ A, ∀ y ∈ A, G'.Adj x y → G.Adj (σ x) (σ y)) := by
  let φ : ↥(A ∩ T) → ↥(Y \ A) := fun x ↦ (Fintype.equivFinOfCardEq (card_coe _)).symm
    (Fin.castLE hc (Fintype.equivFinOfCardEq (card_coe _) x))
  have hφ : Function.Injective φ := fun _ _ h ↦ (Fintype.equivFinOfCardEq _).injective
    (Fin.castLE_injective hc ((Fintype.equivFinOfCardEq _).symm.injective h))
  let σ : V → V := fun z ↦ if hz : z ∈ A ∩ T then (φ ⟨z, hz⟩).1 else z
  refine ⟨σ, fun x hx y hy e ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · dsimp only [σ] at e
    by_cases hxT : x ∈ A ∩ T <;> by_cases hyT : y ∈ A ∩ T <;>
      simp only [hxT, hyT, dite_true, dite_false] at e
    exacts [congrArg Subtype.val (hφ (Subtype.ext e)),
      ((mem_sdiff.mp (φ ⟨x, hxT⟩).2).2 (e ▸ hy)).elim,
      ((mem_sdiff.mp (φ ⟨y, hyT⟩).2).2 (e.symm ▸ hx)).elim, e]
  · by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
    · exact (hT_indep x hxT y hyT hxy).elim
    · have h1 : x ∈ A ∩ T := mem_inter.mpr ⟨hx, hxT⟩
      simp only [σ, h1, show y ∉ A ∩ T from fun h ↦ hyT (mem_inter.mp h).2, dite_true, dite_false]
      exact (hY_nbr _ (mem_sdiff.mp (φ ⟨x, h1⟩).2).1 y).mpr ((hT_nbr x hxT y hyT).mp hxy)
    · have h2 : y ∈ A ∩ T := mem_inter.mpr ⟨hy, hyT⟩
      simp only [σ, show x ∉ A ∩ T from fun h ↦ hxT (mem_inter.mp h).2, h2, dite_true, dite_false]
      exact ((hY_nbr _ (mem_sdiff.mp (φ ⟨y, h2⟩).2).1 x).mpr
        ((hT_nbr y hyT x hxT).mp hxy.symm)).symm
    · simp only [σ, show x ∉ A ∩ T from fun h ↦ hxT (mem_inter.mp h).2,
        show y ∉ A ∩ T from fun h ↦ hyT (mem_inter.mp h).2, dite_false]
      exact (hrest x y hxT hyT).mp hxy

private lemma replace_leaves_cmf [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] {r a s M_B₁ : ℕ} (data : StarExtremalData G r a s M_B₁) {T : Finset V}
    (hTB₀ : Disjoint T data.B₀) (hT_indep : ∀ u ∈ T, ∀ v ∈ T, ¬ G'.Adj u v)
    (hT_nbr : ∀ u ∈ T, ∀ v : V, v ∉ T → (G'.Adj u v ↔ v ∈ data.S₀))
    (hrest : ∀ u v : V, u ∉ T → v ∉ T → (G'.Adj u v ↔ G.Adj u v)) :
    IsCycleMatchingFree G' a s := by
  classical have hGcmf := (isExtremalGraph_iff.mp data.ext).1
  have hTS₀ := hTB₀.mono_right data.S₀_sub; have hTY := hTB₀.mono_right data.Y_sub
  have hTY_adj : ∀ u v, (u ∈ T ∨ u ∈ data.Y) → G'.Adj u v → v ∈ data.S₀ := fun u v hu huv ↦ by
    rcases hu with huT | huY
    · exact (hT_nbr u huT v fun hvT ↦ hT_indep u huT v hvT huv).mp huv
    · have huT : u ∉ T := disjoint_right.mp hTY huY
      have hvT : v ∉ T := fun h ↦
        Finset.disjoint_left.mp data.disj_S₀_Y ((hT_nbr v h u huT).mp huv.symm) huY
      exact (data.adj_Y_iff huY).mp ((hrest u v huT hvT).mp huv)
  have h_reroute : ∀ A : Finset V, (A.filter fun z ↦ z ∈ T ∨ z ∈ data.Y).card ≤ (a - 1) / 2 →
      ∃ σ : V → V, Set.InjOn σ (A : Set V) ∧
        (∀ x ∈ A, ∀ y ∈ A, G'.Adj x y → G.Adj (σ x) (σ y)) := fun A hle ↦
    reroute_leaves (fun y hy u ↦ data.adj_Y_iff hy) hT_indep hT_nbr hrest (A := A) (by
      have h3 : Disjoint (A ∩ T) (data.Y ∩ A) := Finset.disjoint_left.mpr fun z ha hb ↦
        Finset.disjoint_left.mp hTY (mem_inter.mp ha).2 (mem_inter.mp hb).1
      have hsub : (A ∩ T) ∪ (data.Y ∩ A) ⊆ A.filter (fun z ↦ z ∈ T ∨ z ∈ data.Y) :=
        union_subset (fun z hz ↦ mem_filter.mpr ⟨(mem_inter.mp hz).1, .inl (mem_inter.mp hz).2⟩)
          (fun z hz ↦ mem_filter.mpr ⟨(mem_inter.mp hz).2, .inr (mem_inter.mp hz).1⟩)
      have := card_union_of_disjoint h3; have := card_le_card hsub
      have := card_inter_add_card_sdiff data.Y A; have := data.Y_ge; omega)
  rw [isCycleMatchingFree_iff]; refine ⟨?_, ?_⟩
  · rw [isLongCycleFree_def]; intro w c hc; have hlen3 : 3 ≤ c.length := hc.three_le_length
    let C := c.support.toFinset
    let I := (univ : Finset (Fin c.length)).filter fun i ↦
      c.getVert i.1 ∈ T ∨ c.getVert i.1 ∈ data.Y
    have hI_le : I.card ≤ (a - 1) / 2 := by
      rw [← data.S₀_card]; exact card_le_card_of_injOn (fun i ↦ c.getVert (i.1 + 1))
        (fun i hi ↦ hTY_adj _ _ (mem_filter.mp (mem_coe.mp hi)).2 (c.adj_getVert_succ i.2))
        fun i₁ _ i₂ _ e ↦ Fin.ext (Nat.succ_inj.mp
          (hc.getVert_injOn ⟨Nat.le_add_left 1 _, i₁.2⟩ ⟨Nat.le_add_left 1 _, i₂.2⟩ e))
    have hCTY_sub : C.filter (fun z ↦ z ∈ T ∨ z ∈ data.Y) ⊆ I.image (fun i ↦ c.getVert i.1) := by
      intro z hz; obtain ⟨hzC, hzTY⟩ := mem_filter.mp hz
      obtain ⟨n, hn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hzC)
      refine mem_image.mpr (if hlt : n < c.length then
        ⟨⟨n, hlt⟩, mem_filter.mpr ⟨mem_univ _, hn ▸ hzTY⟩, hn⟩ else ⟨⟨0, by omega⟩, ?_⟩)
      have h0 : c.getVert 0 = z := by
        rw [Walk.getVert_zero, ← Walk.getVert_length c, show c.length = n by omega, hn]
      exact ⟨mem_filter.mpr ⟨mem_univ _, h0 ▸ hzTY⟩, h0⟩
    obtain ⟨σ, hσ_inj, hσ_adj⟩ :=
      h_reroute C (le_trans (card_le_card hCTY_sub) (le_trans card_image_le hI_le))
    let cC := c.induce (C : Set V) fun _ hz ↦ List.mem_toFinset.mpr hz
    have hcC : cC.IsCycle := Walk.IsCycle.of_map
      (by rw [Walk.map_induce]; exact hc : (cC.map (Embedding.induce (C : Set V)).toHom).IsCycle)
    let f : G'.induce (C : Set V) →g G :=
      { toFun := fun x ↦ σ x.1, map_rel' := fun {x y} hxy ↦ hσ_adj x.1 x.2 y.1 y.2 hxy }
    have hlt := (isLongCycleFree_def G a).mp (isCycleMatchingFree_iff.mp hGcmf).1 (cC.map f)
      (hcC.map fun x y h ↦ Subtype.ext (hσ_inj x.2 y.2 h))
    rwa [Walk.length_map, ← Walk.length_map (Embedding.induce (C : Set V)).toHom cC,
      Walk.map_induce] at hlt
  · by_contra hgt; push Not at hgt
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := ex_match (show s + 1 ≤ G'.matchingNumber by omega)
    set M_v : Finset V := univ.image f ∪ univ.image g
    have hhit := (leaf_match_avoid (G := G') (disjoint_union_right.mpr ⟨hTS₀.symm, data.disj_S₀_Y⟩)
      (fun u hu v hv ↦ hTY_adj u v (mem_union.mp hu) hv) f g hf hg hfg hadj).1
    have hfilt : (M_v.filter fun z ↦ z ∈ T ∨ z ∈ data.Y).card ≤ (a - 1) / 2 := by
      rw [← data.S₀_card]; exact le_trans (card_le_card fun z hz ↦
        mem_inter.mpr ⟨(mem_filter.mp hz).2.elim (mem_union_left _) (mem_union_right _),
          (mem_filter.mp hz).1⟩) hhit
    obtain ⟨σ, hσ_inj, hσ_adj⟩ := h_reroute M_v hfilt
    have hfM : ∀ i, f i ∈ M_v := fun i ↦ mem_union_left _ (mem_image.mpr ⟨i, by simp, rfl⟩)
    have hgM : ∀ i, g i ∈ M_v := fun i ↦ mem_union_right _ (mem_image.mpr ⟨i, by simp, rfl⟩)
    have hge_G := le_match (σ ∘ f) (σ ∘ g) (fun i j h ↦ hf (hσ_inj (hfM i) (hfM j) h))
      (fun i j h ↦ hg (hσ_inj (hgM i) (hgM j) h))
      (fun i j h ↦ hfg i j (hσ_inj (hfM i) (hgM j) h))
      fun i ↦ hσ_adj (f i) (hfM i) (g i) (hgM i) (hadj i)
    have := (isCycleMatchingFree_iff.mp hGcmf).2; omega

private lemma replace_hub_leaves [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {r a s M_B₁ : ℕ}
    (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a) (hr2 : 2 ≤ r) {T : Finset V}
    (hTB₀ : Disjoint T data.B₀) (hT_indep : ∀ u ∈ T, ∀ v ∈ T, ¬ G'.Adj u v)
    (hT_nbr : ∀ u ∈ T, ∀ v : V, v ∉ T → (G'.Adj u v ↔ v ∈ data.S₀))
    (hrest : ∀ u v : V, u ∉ T → v ∉ T → (G'.Adj u v ↔ G.Adj u v))
    (hNr_ge : genTuranNum (Fintype.card V) r a s ≤ (G'.cliqueFinset r).card)
    (hconn' : G'.Connected) :
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data' : StarExtremalData S r a s M_B₁),
      data'.B₀ = data.B₀ ∪ T := by
  classical have hTS₀ := hTB₀.mono_right data.S₀_sub
  have hcmf := replace_leaves_cmf data hTB₀ hT_indep hT_nbr hrest
  have hS₀clq' : G'.IsClique (data.S₀ : Set V) := fun x hx y hy hxy ↦
    (hrest x y (disjoint_right.mp hTS₀ hx) (disjoint_right.mp hTS₀ hy)).mpr
      (data.S₀_clique hx hy hxy)
  have hYNbr' : ∀ y ∈ data.Y, G'.neighborFinset y = data.S₀ := fun y hy ↦ by
    have hyT : y ∉ T := disjoint_right.mp hTB₀ (data.Y_sub hy)
    ext u; rw [mem_neighborFinset]; by_cases huT : u ∈ T
    · rw [G'.adj_comm, hT_nbr u huT y hyT]
      exact ⟨fun h ↦ (Finset.disjoint_left.mp data.disj_S₀_Y h hy).elim,
        fun h ↦ (Finset.disjoint_left.mp hTS₀ huT h).elim⟩
    · rw [hrest y u hyT huT, data.adj_Y_iff hy]
  let B₀' : Finset V := data.B₀ ∪ T
  have h2conn : (G'.induce (B₀' : Set V)).IsVertexConnected 2 := by
    have h3 : 3 ≤ Fintype.card (B₀' : Set V) := by
      have := card_le_card data.Y_sub
      rw [card_coe, card_union_of_disjoint hTB₀.symm, data.B₀_def]; have := data.Y_ge; omega
    refine vc2_hub h3 fun s hs_lt ↦ ?_
    obtain ⟨hub, hhubS, hhubB₀', hhub_s⟩ :=
      hub_lt2 (data.S₀_sub.trans subset_union_left) (by rw [data.S₀_card]; omega) hs_lt
    let s₀ : Set (data.B₀ : Set V) := {x | (⟨x.1, mem_union_left T x.2⟩ : (B₀' : Set V)) ∈ s}
    have hs₀_enc : s₀.encard < 2 := lt_of_le_of_lt (Set.encard_le_encard_of_injOn
      (f := fun x ↦ ⟨x.1, mem_union_left T x.2⟩) (fun _ hx ↦ hx)
      fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) hs_lt
    let ι : (G.induce (data.B₀ : Set V)).induce s₀ᶜ →g (G'.induce (B₀' : Set V)).induce sᶜ :=
      { toFun := fun x ↦ ⟨⟨x.1.1, mem_union_left T x.1.2⟩, x.2⟩
        map_rel' := fun {x y} hxy ↦ (hrest x.1.1 y.1.1
          (disjoint_right.mp hTB₀ x.1.2) (disjoint_right.mp hTB₀ y.1.2)).mpr hxy }
    refine ⟨⟨hub, hhubB₀'⟩, hhub_s, fun w hw ↦ ?_⟩; by_cases hwT : w.1 ∈ T
    · exact Adj.reachable ((hT_nbr w.1 hwT hub
        (disjoint_right.mp hTB₀ (data.S₀_sub hhubS))).mpr hhubS)
    · have hwB₀ : w.1 ∈ data.B₀ := (mem_union.mp w.2).resolve_right hwT
      exact ((isVertexConnected_iff.mp data.B₀_2conn).2 hs₀_enc
        ⟨⟨w.1, hwB₀⟩, hw⟩ ⟨⟨hub, data.S₀_sub hhubS⟩, hhub_s⟩).map ι
  have hB₀'_block : G'.IsBlock (B₀' : Set V) :=
    block_of_avoid (mem_union_left T (data.d.s₁_mem ⟨0, data.d.h_pos⟩)) h2conn
      fun u v hu hv hG'uv hvB ↦ by
        have huB₀ : u ∉ data.B₀ := fun h ↦ hu (mem_union_left T h)
        have huT : u ∉ T := fun h ↦ hu (mem_union_right data.B₀ h)
        rcases mem_union.mp hvB with hvB₀ | hvT
        · obtain ⟨j, hju, hjv⟩ :=
            data.d.adj_iff u v ((hrest u v huT (disjoint_right.mp hTB₀ hvB₀)).mp hG'uv)
          rw [data.d.eq_of_mem_of_ne hjv hvB₀ hv] at hju; exact huB₀ hju
        · exact huB₀ (data.S₀_sub ((hT_nbr v hvT u huT).mp hG'uv.symm))
  exact aux_starData ha hr2 data.S₀ data.Y data.s₁ data.hs₁ B₀'
    (data.S₀_sub.trans subset_union_left) (data.Y_sub.trans subset_union_left)
    data.disj_S₀_Y data.S₀_card hS₀clq' hYNbr' data.Y_ge
    (le_trans data.B₀_ge (card_le_card subset_union_left)) hcmf hNr_ge hconn' hB₀'_block

end Switching

/-- Switching a single vertex `v ∉ data.B₀` with `cliqueDeg G Finset.univ r v ≤ a₀.choose (r - 1)`
onto `data.S₀` preserves `StarExtremalData` and strictly enlarges `B₀` to `insert v data.B₀`. -/
theorem switchVertex_to_hub_preserves_starExtremal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r a s M_B₁ : ℕ}
    (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a) (hr2 : 2 ≤ r) {v : V} (hvB₀ : v ∉ data.B₀)
    (hdeg : cliqueDeg G Finset.univ r v ≤ ((a - 1) / 2).choose (r - 1)) :
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data' : StarExtremalData S r a s M_B₁),
      data'.B₀ = insert v data.B₀ := by
  classical let G₁ := switchVertex G v data.S₀
  have hvS₀ : v ∉ data.S₀ := fun h ↦ hvB₀ (data.S₀_sub h)
  have hNr_ge : genTuranNum (Fintype.card V) r a s ≤ (G₁.cliqueFinset r).card := by
    have hadd := card_cliqueFinset_switchVertex_add G hvS₀ data.S₀_clique (by omega : 1 ≤ r)
    rw [data.S₀_card, (isExtremalGraph_iff.mp data.ext).2] at hadd
    change _ ≤ ((switchVertex G v data.S₀).cliqueFinset r).card; omega
  have hconn₁ : G₁.Connected := reach_avoid_set (G' := G₁) data.d (T := {v})
    (fun x y hx hy ↦ by rw [mem_singleton] at hx hy; exact switchVertex_adj_of_ne hx hy)
    (fun j x hxj hxv hxs ↦ by
      rw [mem_singleton] at hxv; have hblk := data.d.isBlock j
      by_cases hvj : v ∈ data.d.blocks j
      · obtain ⟨p, hp⟩ := (hblk.connected ⟨data.s₁, data.d.s₁_mem j⟩
          ⟨x, hxj⟩).exists_walk_notMem_support_of_not_isCutVertex
          (hblk.not_isCutVertex ⟨v, hvj⟩) (fun h ↦ hvS₀ ((Subtype.mk.inj h) ▸ data.hs₁))
          (fun h ↦ hxv (Subtype.mk.inj h))
        exact ⟨p, fun z hz hzv ↦ hp ((Subtype.ext (mem_singleton.mp hzv) : z = ⟨v, hvj⟩) ▸ hz)⟩
      · obtain ⟨p⟩ := hblk.connected ⟨data.s₁, data.d.s₁_mem j⟩ ⟨x, hxj⟩
        exact ⟨p, fun z _ hzv ↦ hvj (mem_singleton.mp hzv ▸ z.2)⟩)
    fun x hx ↦ by
      rcases mem_singleton.mp hx with rfl
      exact (Adj.reachable (show G₁.Adj x data.s₁ from
        switchVertex_adj_left.mpr ⟨data.hs₁, fun h ↦ hvS₀ (h ▸ data.hs₁)⟩)).symm
  obtain ⟨S, instS, data', hB₀'⟩ := replace_hub_leaves data ha hr2 (T := {v})
    (disjoint_singleton_left.mpr hvB₀)
    (fun x hx y hy hxy ↦ by
      rw [mem_singleton] at hx hy; subst hx hy; exact G₁.loopless.irrefl _ hxy)
    (fun x hx y hy ↦ by
      rw [mem_singleton] at hx hy; subst hx; rw [switchVertex_adj_left]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩)
    (fun x y hx hy ↦ by rw [mem_singleton] at hx hy; exact switchVertex_adj_of_ne hx hy)
    hNr_ge hconn₁
  exact ⟨S, instS, data', by rw [hB₀']; ext x; simp⟩

/-- Switching an entire block `B_i \ {s₁}` (`i ≠ 0`) onto `data.S₀`. -/
@[expose] def switchBlockToHub {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a s M_B₁ : ℕ} (data : StarExtremalData G r a s M_B₁)
    (i : Fin data.d.h) (hi : i.1 ≠ 0) : SimpleGraph V where
  Adj u v := let T := (data.d.blocks i).erase data.s₁
    (u ∈ T ∧ v ∈ data.S₀) ∨ (v ∈ T ∧ u ∈ data.S₀) ∨ (u ∉ T ∧ v ∉ T ∧ G.Adj u v)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inr (.inl h1)) fun h ↦
    h.elim (fun h2 ↦ .inl h2) fun ⟨h3, h4, h5⟩ ↦ .inr (.inr ⟨h4, h3, h5.symm⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨huT, huS⟩ | ⟨huT, huS⟩ | ⟨_, _, huu⟩
    · exact hi (congrArg Fin.val (data.d.eq_of_mem_of_ne (mem_erase.mp huT).2
        (data.S₀_sub huS) (mem_erase.mp huT).1))
    · exact hi (congrArg Fin.val (data.d.eq_of_mem_of_ne (mem_erase.mp huT).2
        (data.S₀_sub huS) (mem_erase.mp huT).1))
    · exact G.loopless.irrefl u huu⟩

/-- Definitional expansion of adjacency in `switchBlockToHub`. -/
theorem switchBlockToHub_adj_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a s M_B₁ : ℕ} (data : StarExtremalData G r a s M_B₁)
    (i : Fin data.d.h) (hi : i.1 ≠ 0) (u v : V) :
    (switchBlockToHub data i hi).Adj u v ↔
      let T := (data.d.blocks i).erase data.s₁
      (u ∈ T ∧ v ∈ data.S₀) ∨ (v ∈ T ∧ u ∈ data.S₀) ∨ (u ∉ T ∧ v ∉ T ∧ G.Adj u v) := Iff.rfl

/-- Explicit decidability of adjacency in `switchBlockToHub`. -/
instance instDecidableRelSwitchBlockToHubAdj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r a s M_B₁ : ℕ}
    (data : StarExtremalData G r a s M_B₁) (i : Fin data.d.h) (hi : i.1 ≠ 0) :
    DecidableRel (switchBlockToHub data i hi).Adj :=
  fun u v ↦ decidable_of_iff _ (switchBlockToHub_adj_def data i hi u v).symm

/-- Switching an entire block `B_i \ {s₁}` (`i ≠ 0`) onto `data.S₀` when
`B_i.card.choose r ≤ (B_i.card - 1) * ((a - 1) / 2).choose (r - 1)` preserves `StarExtremalData`
and enlarges `B₀` to `B₀ ∪ (B_i.erase s₁)`. -/
theorem switchBlockToHub_preserves_starExtremal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r a s M_B₁ : ℕ}
    (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a) (hr2 : 2 ≤ r) {i : Fin data.d.h}
    (hi : i.1 ≠ 0)
    (hgain : (data.d.blocks i).card.choose r ≤
      ((data.d.blocks i).card - 1) * ((a - 1) / 2).choose (r - 1)) :
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data' : StarExtremalData S r a s M_B₁),
      data'.B₀ = data.B₀ ∪ (data.d.blocks i).erase data.s₁ := by
  classical let T := (data.d.blocks i).erase data.s₁; let G₁ := switchBlockToHub data i hi
  have hTB₀ : Disjoint T data.B₀ := Finset.disjoint_left.mpr fun v hvT hvB₀ ↦
    hi (congrArg Fin.val (data.d.eq_of_mem_of_ne (mem_erase.mp hvT).2 hvB₀ (mem_erase.mp hvT).1))
  have hTS₀ := hTB₀.mono_right data.S₀_sub
  have hT_indep : ∀ u ∈ T, ∀ v ∈ T, ¬ G₁.Adj u v := fun u hu v hv huv ↦
    huv.elim (fun ⟨_, hvS⟩ ↦ Finset.disjoint_left.mp hTS₀ hv hvS) fun h ↦
      h.elim (fun ⟨_, huS⟩ ↦ Finset.disjoint_left.mp hTS₀ hu huS) fun ⟨huT, _, _⟩ ↦ huT hu
  have hT_nbr : ∀ u ∈ T, ∀ v : V, v ∉ T → (G₁.Adj u v ↔ v ∈ data.S₀) := fun u hu v hv ↦ by
    rw [switchBlockToHub_adj_def]; exact ⟨fun h ↦ h.elim (·.2) fun h ↦
      h.elim (fun ⟨hvT, _⟩ ↦ (hv hvT).elim) fun ⟨huT, _, _⟩ ↦ (huT hu).elim, fun hvS ↦ .inl ⟨hu,
        hvS⟩⟩
  have hrest : ∀ u v : V, u ∉ T → v ∉ T → (G₁.Adj u v ↔ G.Adj u v) := fun u v hu hv ↦ by
    rw [switchBlockToHub_adj_def]; exact ⟨fun h ↦ h.elim (fun ⟨huT, _⟩ ↦ (hu huT).elim)
      fun h ↦ h.elim (fun ⟨hvT, _⟩ ↦ (hv hvT).elim) (·.2.2), fun huv ↦ .inr (.inr ⟨hu, hv, huv⟩)⟩
  have hNr_ge : genTuranNum (Fintype.card V) r a s ≤ (G₁.cliqueFinset r).card := by
    rw [← (isExtremalGraph_iff.mp data.ext).2, data.d.card_cliqueFinset_eq_sum hr2,
      card_cliqueFinset_eq_add_sum_cliqueDeg G₁ (X := data.S₀) (I := T) (by omega)
        (fun x hx y hy _ ↦ hT_indep x hx y hy)
        fun y hy u hyu ↦ (hT_nbr y hy u fun huT ↦ hT_indep y hy u huT hyu).mp hyu]
    have hT_card : T.card = (data.d.blocks i).card - 1 := card_erase_of_mem (data.d.s₁_mem i)
    have hbi_le := card_cliqueFinsetOn_le G (data.d.blocks i) r
    have hCout_ge : ∑ j ∈ univ.erase i, (G.cliqueFinsetOn (data.d.blocks j) r).card ≤
        (G₁.cliqueFinsetOn (univ \ T) r).card := by
      have hdisj : ((univ.erase i : Finset (Fin data.d.h)) : Set (Fin data.d.h)).PairwiseDisjoint
          fun j ↦ G.cliqueFinsetOn (data.d.blocks j) r := fun j₁ _ j₂ _ hj12 ↦ by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro K h1 h2
        rw [mem_cliqueFinsetOn_iff] at h1 h2
        have hsub : K ⊆ {data.s₁} := by
          rw [← data.d.pairwise_inter j₁ j₂ hj12]; exact subset_inter h1.1 h2.1
        have := card_le_card hsub; rw [h1.2.2, card_singleton] at this; omega
      rw [← card_biUnion hdisj]; refine card_le_card fun K hK ↦ ?_
      obtain ⟨j, hj_er, hKj⟩ := mem_biUnion.mp hK; rw [mem_cliqueFinsetOn_iff] at hKj ⊢
      have hKT : Disjoint K T := Finset.disjoint_left.mpr fun v hvK hvT ↦ (mem_erase.mp hj_er).1
        (data.d.eq_of_mem_of_ne (hKj.1 hvK) (mem_erase.mp hvT).2 (mem_erase.mp hvT).1)
      exact ⟨subset_sdiff.mpr ⟨subset_univ _, hKT⟩, fun x hx y hy hxy ↦
        (hrest x y (Finset.disjoint_left.mp hKT hx)
          (Finset.disjoint_left.mp hKT hy)).mpr (hKj.2.1 hx hy hxy),
        hKj.2.2⟩
    have hsum_deg : ∑ y ∈ T, cliqueDeg G₁ data.S₀ r y = T.card * ((a - 1) / 2).choose (r - 1) := by
      have heq : ∀ y ∈ T, cliqueDeg G₁ data.S₀ r y = ((a - 1) / 2).choose (r - 1) := fun y hy ↦ by
        rw [cliqueDeg_def, show cliqueNbrs G₁ data.S₀ r y = data.S₀.powersetCard (r - 1) by
          ext U; rw [mem_cliqueNbrs_iff, mem_powersetCard]
          exact ⟨fun ⟨hs, hc, _⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hc, fun u hu ↦
            (hT_nbr y hy u (disjoint_right.mp hTS₀ (hs hu))).mpr (hs hu),
            fun x hx y' hy' hxy ↦ (hrest x y' (disjoint_right.mp hTS₀ (hs hx))
              (disjoint_right.mp hTS₀ (hs hy'))).mpr (data.S₀_clique (hs hx) (hs hy') hxy)⟩⟩,
          card_powersetCard, data.S₀_card]
      rw [sum_congr rfl heq, sum_const, smul_eq_mul]
    have hsum_split :=
      add_sum_erase univ (fun j ↦ (G.cliqueFinsetOn (data.d.blocks j) r).card) (mem_univ i)
    rw [hsum_deg, hT_card]; omega
  have hconn₁ : G₁.Connected := reach_avoid_set data.d hrest
    (fun j x hxj hxT _ ↦ by
      have hji : j ≠ i := fun h ↦ hxT (mem_erase.mpr ⟨‹_›, h ▸ hxj⟩)
      obtain ⟨p⟩ := (data.d.isBlock j).connected ⟨data.s₁, data.d.s₁_mem j⟩ ⟨x, hxj⟩
      exact ⟨p, fun z _ hzT ↦ hji (data.d.eq_of_mem_of_ne z.2 (mem_erase.mp hzT).2
        (mem_erase.mp hzT).1)⟩)
    fun x hxT ↦ Adj.reachable ((hT_nbr x hxT data.s₁ (notMem_erase _ _)).mpr data.hs₁).symm
  exact replace_hub_leaves data ha hr2 hTB₀ hT_indep hT_nbr hrest hNr_ge hconn₁

/-! ### Section 4: Lemma 2.8 (Block Size Bounds) -/

private lemma block_deg_ind_ge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s₁ : V} (d : StarBlockData G s₁) {i : Fin d.h}
    {x : (d.blocks i : Set V)} (hx : x.1 ≠ s₁) :
    G.degree x.1 ≤ (G.induce (d.blocks i : Set V)).degree x := by
  classical simp only [SimpleGraph.degree]
  exact le_of_eq (card_bij (fun y hy ↦ ⟨y, by
    obtain ⟨j, hxj, hyj⟩ := d.adj_iff x.1 y ((mem_neighborFinset G x.1 y).mp hy)
    rwa [d.eq_of_mem_of_ne hxj x.2 hx] at hyj⟩)
    (fun y hy ↦ (mem_neighborFinset (G.induce _) x _).mpr ((mem_neighborFinset G x.1 y).mp hy))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    fun y hy ↦ ⟨y.1,
      (mem_neighborFinset G x.1 y.1).mpr ((mem_neighborFinset (G.induce _) x y).mp hy),
      Subtype.ext rfl⟩)

/-- **Lemma 2.8**: In a star-extremal graph where every vertex outside `B₀` has `K_r`-degree
strictly exceeding `((a - 1) / 2).choose (r - 1)`, every non-first block `B_i` (`i ≠ 0`)
satisfies `(a - 1) / 2 + 2 ≤ B_i.card ≤ a - 1`. -/
theorem card_block_bounds_of_starExtremal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r a s M_B₁ : ℕ}
    (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a)
    (hdeg : ∀ v : V, v ∉ data.B₀ → ((a - 1) / 2).choose (r - 1) < cliqueDeg G Finset.univ r v)
    (i : Fin data.d.h) (hi : i.1 ≠ 0) :
    (a - 1) / 2 + 2 ≤ (data.d.blocks i).card ∧ (data.d.blocks i).card ≤ a - 1 := by
  classical
  have hdeg_i : ∀ v ∈ data.d.blocks i, v ≠ data.s₁ → (a - 1) / 2 + 1 ≤ G.degree v := fun v hv hvs ↦
    add_one_le_degree_of_choose_lt_cliqueDeg G
      (hdeg v fun hvB₀ ↦ hi (congrArg Fin.val (data.d.eq_of_mem_of_ne hv hvB₀ hvs)))
  have hlow : (a - 1) / 2 + 2 ≤ (data.d.blocks i).card := by
    obtain ⟨v, hvi, hvs⟩ :=
      exists_mem_ne (by have := data.d.card_ge_two i; omega : 1 < (data.d.blocks i).card) data.s₁
    have hsub : insert v (G.neighborFinset v) ⊆ data.d.blocks i := fun w hw ↦
      (mem_insert.mp hw).elim (fun h ↦ h ▸ hvi) fun hvw ↦ by
        obtain ⟨j, hvj, hwj⟩ := data.d.adj_iff v w ((mem_neighborFinset G v w).mp hvw)
        rwa [data.d.eq_of_mem_of_ne hvj hvi hvs] at hwj
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (fun h ↦ G.loopless.irrefl v ((mem_neighborFinset G v v).mp h)),
      ← SimpleGraph.degree] at hcard
    have := hdeg_i v hvi hvs; omega
  refine ⟨hlow, ?_⟩; by_contra hgt; push Not at hgt
  have h2 := data.d.isVertexConnected_two_of_three_le (i := i) (by omega)
  have hfree :=
    (data.d.isLongCycleFree_iff a).mp
    (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).1 i
  obtain ⟨v, hvs, _⟩ := hfree.exists_ne_degree_lt_of_isVertexConnected_two h2
    ⟨data.s₁, data.d.s₁_mem i⟩ (d := (a - 1) / 2 + 1) (by omega) (by rw [card_coe]; omega)
  have hv_ne : v.1 ≠ data.s₁ := fun h ↦ hvs (Subtype.ext h)
  have := hdeg_i v.1 v.2 hv_ne; have := block_deg_ind_ge data.d hv_ne; omega

/-! ### Section 5: Lemmas 2.9 and 2.10 (Unified Block Surgery) -/

section Surgery
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r a s M_B₁ : ℕ}

private lemma vc2_erase_simplicial {B S₀ Y : Finset V} {y₀ : V}
    (h2 : (G.induce (B : Set V)).IsVertexConnected 2) (hYB : Y ⊆ B)
    (hS₀clq : G.IsClique (S₀ : Set V)) (hy₀Y : y₀ ∈ Y) (hy₀_nbr : G.neighborFinset y₀ = S₀)
    (hB_ge : 4 ≤ B.card) : (G.induce (B.erase y₀ : Set V)).IsVertexConnected 2 := by
  classical rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
    card_erase_of_mem (hYB hy₀Y)]
             exact_mod_cast (by omega : 3 ≤ B.card - 1), fun s hs u v ↦ ?_⟩
  let ι : ↥(B.erase y₀ : Set V) → ↥(B : Set V) := fun x ↦ ⟨x.1, (mem_erase.mp x.2).2⟩
  let sB : Set (B : Set V) := ι '' s
  have hm : ∀ z : (sᶜ : Set (B.erase y₀ : Set V)), ι z.1 ∉ sB :=
    fun z ⟨_, hx, e⟩ ↦ z.2 (Subtype.ext (Subtype.mk.inj e) ▸ hx)
  obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2
    (lt_of_le_of_lt (Set.encard_image_le ι s) hs) ⟨ι u.1, hm u⟩ ⟨ι v.1, hm v⟩
  let toV : ∀ {x : (sBᶜ : Set (B : Set V))}, x.1.1 ≠ y₀ → (sᶜ : Set (B.erase y₀ : Set V)) :=
    fun {x} hx ↦ ⟨⟨x.1.1, mem_erase.mpr ⟨hx, x.1.2⟩⟩, fun m ↦ x.2 ⟨_, m, rfl⟩⟩
  have hwalk : ∀ n : ℕ, ∀ (a : (sBᶜ : Set (B : Set V)))
      (q : ((G.induce (B : Set V)).induce sBᶜ).Walk a ⟨ι v.1, hm v⟩), q.length = n →
      (ha : a.1.1 ≠ y₀) → ((G.induce (B.erase y₀ : Set V)).induce sᶜ).Reachable (toV ha) v := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a q hl ha; cases q with
    | nil => exact Reachable.rfl
    | @cons _ b _ hab q' =>
      by_cases hby : b.1.1 = y₀
      · cases q' with
        | nil => exact ((mem_erase.mp v.1.2).1 hby).elim
        | @cons _ d _ hbd q'' =>
          have hda : d.1.1 ≠ y₀ := fun hd ↦ G.loopless.irrefl y₀ (by simp [hby, hd] at hbd)
          have hl'' : q''.length < n := by
            change (Walk.cons hab (Walk.cons hbd q'')).length = n at hl
            rw [Walk.length_cons, Walk.length_cons] at hl; omega
          have hrec := ih q''.length hl'' d q'' rfl hda
          by_cases had : a.1.1 = d.1.1
          · exact (show toV ha = toV hda from Subtype.ext (Subtype.ext had)) ▸ hrec
          · have haS₀ : a.1.1 ∈ S₀ := by rw [← hy₀_nbr, mem_neighborFinset, ← hby]; exact hab.symm
            have hdS₀ : d.1.1 ∈ S₀ := by rw [← hy₀_nbr, mem_neighborFinset, ← hby]; exact hbd
            exact (Adj.reachable (show ((G.induce _).induce sᶜ).Adj (toV ha) (toV hda) from
              hS₀clq haS₀ hdS₀ had)).trans hrec
      · have hl' : q'.length < n := by
          change (Walk.cons hab q').length = n at hl; rw [Walk.length_cons] at hl; omega
        exact (Adj.reachable (show ((G.induce _).induce sᶜ).Adj (toV ha) (toV hby) from hab)).trans
          (ih q'.length hl' b q' rfl hby)
  exact hwalk p.length _ p rfl (mem_erase.mp u.1.2).1

private lemma block_erase_match_eq (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a)
    (hdeg : ∀ v : V, v ∉ data.B₀ → ((a - 1) / 2).choose (r - 1) < cliqueDeg G Finset.univ r v)
    {i : Fin data.d.h} (hi : i.1 ≠ 0) (hup : (data.d.blocks i).card ≤ a - 1) :
    (G.induce ((data.d.blocks i).erase data.s₁ : Set V)).matchingNumber =
      ((data.d.blocks i).card - 1) / 2 := by
  classical refine le_antisymm (by
    have := match_ind_le G ((data.d.blocks i).erase data.s₁)
    rwa [card_erase_of_mem (data.d.s₁_mem i)] at this) ?_
  let H := G.induce (data.d.blocks i : Set V)
  let u₀ : (data.d.blocks i : Set V) := ⟨data.s₁, data.d.s₁_mem i⟩
  have hu₀ : 0 < H.degree u₀ := by
    obtain ⟨v, hvi, hvs⟩ := exists_mem_ne
      (by have := data.d.card_ge_two i; omega : 1 < (data.d.blocks i).card) data.s₁
    obtain ⟨w, hwi, huw⟩ :=
      (data.d.isBlock i).exists_adj_of_mem_of_ne (data.d.s₁_mem i) hvi hvs.symm
    exact card_pos.mpr ⟨⟨w, hwi⟩, (mem_neighborFinset H u₀ ⟨w, hwi⟩).mpr huw⟩
  obtain ⟨_, p, hp⟩ := exists_isHamiltonian_walk_from_of_degree_ge (G := H) u₀ hu₀
    (k := (a - 1) / 2 + 1) (by omega) (by rw [card_coe]; omega) fun x hx ↦ by
      have hne : x.1 ≠ data.s₁ := fun h ↦ hx (Subtype.ext h)
      exact le_trans (add_one_le_degree_of_choose_lt_cliqueDeg G (hdeg x.1 fun hx0 ↦
        hi (congrArg Fin.val (data.d.eq_of_mem_of_ne x.2 hx0 hne)))) (block_deg_ind_ge data.d hne)
  have hplen : p.length = (data.d.blocks i).card - 1 := by rw [hp.length_eq, card_coe]
  have hinj : ∀ k₁ k₂, k₁ ≤ p.length → k₂ ≤ p.length →
      (p.getVert k₁).1 = (p.getVert k₂).1 → k₁ = k₂ :=
    fun k₁ k₂ h1 h2 e ↦ hp.isPath.getVert_injOn h1 h2 (Subtype.ext e)
  have hne : ∀ k, 1 ≤ k → k ≤ p.length → (p.getVert k).1 ≠ data.s₁ := fun k _ hk2 e ↦ by
    have := hinj k 0 hk2 (Nat.zero_le _) (e.trans (congrArg Subtype.val p.getVert_zero).symm); omega
  exact le_match (fun j : Fin (((data.d.blocks i).card - 1) / 2) ↦ ⟨(p.getVert (2 * j.1 + 1)).1,
      mem_erase.mpr ⟨hne _ (by omega) (by omega), (p.getVert _).2⟩⟩)
    (fun j : Fin (((data.d.blocks i).card - 1) / 2) ↦ ⟨(p.getVert (2 * j.1 + 2)).1,
      mem_erase.mpr ⟨hne _ (by omega) (by omega), (p.getVert _).2⟩⟩)
    (fun _ _ h ↦ Fin.ext (by have := hinj _ _ (by omega) (by omega) (Subtype.mk.inj h); omega))
    (fun _ _ h ↦ Fin.ext (by have := hinj _ _ (by omega) (by omega) (Subtype.mk.inj h); omega))
    (fun _ _ h ↦ by have := hinj _ _ (by omega) (by omega) (Subtype.mk.inj h); omega)
    fun j ↦ p.adj_getVert_succ (by omega)

private def mvBlk (data : StarExtremalData G r a s M_B₁) (i src : Fin data.d.h) (U : Finset V)
    (k : Fin data.d.h) : Finset V :=
  if k = i then data.d.blocks i ∪ U else if k = src then data.d.blocks src \ U else data.d.blocks k

private lemma mvBlk_i (data : StarExtremalData G r a s M_B₁) (i src : Fin data.d.h) (U : Finset V) :
    mvBlk data i src U i = data.d.blocks i ∪ U := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma mvBlk_src (data : StarExtremalData G r a s M_B₁) {i src : Fin data.d.h}
    (hisrc : src ≠ i) (U : Finset V) : mvBlk data i src U src = data.d.blocks src \ U := by
  dsimp only [mvBlk]
  rw [ite_eq_right_iff.mpr fun h ↦ (hisrc h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma mvBlk_ne (data : StarExtremalData G r a s M_B₁) {i src k : Fin data.d.h}
    (hki : k ≠ i) (hks : k ≠ src) (U : Finset V) : mvBlk data i src U k = data.d.blocks k := by
  dsimp only [mvBlk]
  rw [ite_eq_right_iff.mpr fun h ↦ (hki h).elim, ite_eq_right_iff.mpr fun h ↦ (hks h).elim]

private def mvG (data : StarExtremalData G r a s M_B₁) (i src : Fin data.d.h) (U : Finset V) :
    SimpleGraph V where
  Adj x y :=
    (x ∈ mvBlk data i src U i ∧ y ∈ mvBlk data i src U i ∧ x ≠ y) ∨ (x ∉ U ∧ y ∉ U ∧ G.Adj x y)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b, c⟩ ↦ .inl ⟨b, a, c.symm⟩)
    fun ⟨a, b, c⟩ ↦ .inr ⟨b, a, c.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (·.2.2 rfl) fun ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩

private lemma mvBlk_mem (data : StarExtremalData G r a s M_B₁) {i src : Fin data.d.h}
    (hisrc : src ≠ i) {U : Finset V} (hUsub : U ⊆ (data.d.blocks src).erase data.s₁)
    {k : Fin data.d.h} {v : V} (hv : v ∈ mvBlk data i src U k) :
    (v ∈ U ∧ k = i) ∨ (v ∉ U ∧ v ∈ data.d.blocks k) := by
  have hUn : ∀ j ≠ src, ∀ u ∈ U, u ∉ data.d.blocks j := fun j hjs u hu huj ↦
    hjs (data.d.eq_of_mem_of_ne huj (mem_erase.mp (hUsub hu)).2 (mem_erase.mp (hUsub hu)).1)
  dsimp only [mvBlk] at hv; split_ifs at hv with hki hks
  · exact (mem_union.mp hv).elim
      (fun h ↦ .inr ⟨fun hu ↦ hUn i hisrc.symm v hu (hki ▸ h), hki ▸ h⟩) fun h ↦ .inl ⟨h, hki⟩
  · exact .inr ⟨(mem_sdiff.mp hv).2, hks ▸ (mem_sdiff.mp hv).1⟩
  · exact .inr ⟨fun hu ↦ hUn k hks v hu hv, hv⟩

private lemma mvG_adj_ne (data : StarExtremalData G r a s M_B₁) {i src : Fin data.d.h}
    (hisrc : src ≠ i) {U : Finset V} (hUsub : U ⊆ (data.d.blocks src).erase data.s₁)
    {k : Fin data.d.h} (hki : k ≠ i) {x y : V} (hx : x ∈ mvBlk data i src U k)
    (hy : y ∈ mvBlk data i src U k) : (mvG data i src U).Adj x y ↔ G.Adj x y := by
  obtain ⟨hxU, hxk⟩ := (mvBlk_mem data hisrc hUsub hx).resolve_left fun h ↦ hki h.2
  obtain ⟨hyU, hyk⟩ := (mvBlk_mem data hisrc hUsub hy).resolve_left fun h ↦ hki h.2
  refine ⟨fun h ↦ h.elim (fun ⟨hxi, hyi, hne⟩ ↦ ?_) (·.2.2), fun h ↦ .inr ⟨hxU, hyU, h⟩⟩
  obtain ⟨_, hxdi⟩ := (mvBlk_mem data hisrc hUsub hxi).resolve_left fun h ↦ hxU h.1
  obtain ⟨_, hydi⟩ := (mvBlk_mem data hisrc hUsub hyi).resolve_left fun h ↦ hyU h.1
  exact (hne ((by_contra fun hxs ↦ hki (data.d.eq_of_mem_of_ne hxk hxdi hxs) : x = data.s₁).trans
    (by_contra fun hys ↦ hki (data.d.eq_of_mem_of_ne hyk hydi hys)).symm)).elim

private lemma sum_erase_two {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) {i j : α}
    (hij : i ≠ j) : ∑ k : α, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [← add_sum_erase _ f (mem_univ i),
    ← add_sum_erase _ f (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), add_assoc]

private lemma false_of_move (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a) (hr2 : 2 ≤ r)
    (i src : Fin data.d.h) (hi0 : i.1 ≠ 0) (hisrc : src ≠ i) (U : Finset V)
    [DecidableRel (mvG data i src U).Adj] (hUsub : U ⊆ (data.d.blocks src).erase data.s₁)
    (hU0 : src.1 = 0 → U ⊆ data.Y ∧ U.card ≤ 1)
    (hblocks_ge : ∀ k : Fin data.d.h, k.1 ≠ 0 → (a - 1) / 2 + 2 ≤ (data.d.blocks k).card)
    (hblocks_le : ∀ k : Fin data.d.h, k.1 ≠ 0 → (data.d.blocks k).card ≤ a - 1)
    (hsrc_clq : src.1 ≠ 0 → G.IsClique (data.d.blocks src : Set V))
    (hsrc_3 : src.1 ≠ 0 → 3 ≤ (data.d.blocks src \ U).card)
    (hi_add : (data.d.blocks i ∪ U).card ≤ a - 1)
    (hmatch_sum : ∑ k : {k : Fin data.d.h // k.1 ≠ 0}, ((mvBlk data i src U k.1).card - 1) / 2 ≤
      ∑ k : {k : Fin data.d.h // k.1 ≠ 0},
        (G.induce ((data.d.blocks k.1).erase data.s₁ : Set V)).matchingNumber)
    (hpair_lt : (G.cliqueFinsetOn (data.d.blocks i) r).card +
        (G.cliqueFinsetOn (data.d.blocks src) r).card <
      ((mvG data i src U).cliqueFinsetOn (mvBlk data i src U i) r).card +
        ((mvG data i src U).cliqueFinsetOn (mvBlk data i src U src) r).card) : False := by
  classical let i0 : Fin data.d.h := ⟨0, data.d.h_pos⟩
  let B' := mvBlk data i src U; let G' := mvG data i src U
  let U₀ : Finset V := if src.1 = 0 then U else ∅
  have hs₁U : data.s₁ ∉ U := fun h ↦ (mem_erase.mp (hUsub h)).1 rfl
  have hmem' := fun {k v} hv ↦ mvBlk_mem data hisrc hUsub (k := k) (v := v) hv
  have hG'_noni : ∀ k ≠ i, ∀ x ∈ B' k, ∀ y ∈ B' k, G'.Adj x y ↔ G.Adj x y :=
    fun k hki x hx y hy ↦ mvG_adj_ne data hisrc hUsub (k := k) hki hx hy
  have h0i : i0 ≠ i := fun h ↦ hi0 (congrArg Fin.val h.symm)
  have hB₀_eq : B' i0 = data.d.blocks i0 \ U₀ := by
    by_cases hs0 : src.1 = 0
    · rw [show i0 = src from Fin.ext hs0.symm]
      simp only [U₀, hs0, ite_true, B']; exact mvBlk_src data hisrc U
    · simp only [U₀, hs0, ite_false, sdiff_empty, B']
      exact mvBlk_ne data h0i (fun h ↦ hs0 (congrArg Fin.val h.symm)) U
  have hB₀_card : 4 ≤ (data.d.blocks i0).card := by
    have := card_le_card (show data.Y ⊆ data.d.blocks i0 from data.Y_sub)
    have := data.Y_ge; omega
  have hU₀Y : U₀ ⊆ data.Y := by
    dsimp only [U₀]; split_ifs with h; exacts [(hU0 h).1, empty_subset _]
  have hU₀c : U₀.card ≤ 1 := by
    dsimp only [U₀]; split_ifs with h; exacts [(hU0 h).2, by simp]
  have hS₀_sub : data.S₀ ⊆ B' i0 := hB₀_eq ▸ fun v hv ↦
    mem_sdiff.mpr ⟨data.S₀_sub hv, fun hvU ↦ Finset.disjoint_left.mp data.disj_S₀_Y hv (hU₀Y hvU)⟩
  let Y' := data.Y \ U₀
  have hY'c : data.S₀.card + 1 ≤ Y'.card := by
    have h1 := card_le_card_sdiff_add_card (s := data.Y) (t := U₀); have h2 := data.S₀_card
    have h3 := data.Y_ge; change data.S₀.card + 1 ≤ (data.Y \ U₀).card; omega
  have hs₁_mem : ∀ k, data.s₁ ∈ B' k := fun k ↦ by
    dsimp only [B', mvBlk]; split_ifs
    exacts [mem_union_left _ (data.d.s₁_mem i), mem_sdiff.mpr ⟨data.d.s₁_mem src, hs₁U⟩,
      data.d.s₁_mem k]
  have h3 : ∀ k, 3 ≤ (B' k).card := fun k ↦ by
    dsimp only [B', mvBlk]; split_ifs with hki hks
    · have := hblocks_ge i hi0
      have := card_le_card (subset_union_left (s₁ := data.d.blocks i) (s₂ := U)); omega
    · by_cases hs0 : src.1 = 0
      · have hs' : src = i0 := Fin.ext hs0
        have hcs := card_le_card_sdiff_add_card (s := data.d.blocks src) (t := U)
        have := (hU0 hs0).2; rw [hs'] at hcs ⊢; omega
      · exact hsrc_3 hs0
    · by_cases hk0 : k.1 = 0; · rw [show k = i0 from Fin.ext hk0]; omega
      · have := hblocks_ge k hk0; omega
  have hinter : ∀ k₁ k₂, k₁ ≠ k₂ → B' k₁ ∩ B' k₂ = {data.s₁} := fun k₁ k₂ hne ↦ by
    ext v; simp only [mem_inter, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hvs ↦ ?_, fun hv ↦ hv ▸ ⟨hs₁_mem k₁, hs₁_mem k₂⟩⟩
    rcases hmem' h1 with ⟨hu1, rfl⟩ | ⟨hu1, hv1⟩ <;> rcases hmem' h2 with ⟨hu2, rfl⟩ | ⟨hu2, hv2⟩
    exacts [hne rfl, hu2 hu1, hu1 hu2, hne (data.d.eq_of_mem_of_ne hv1 hv2 hvs)]
  have hcover : ∀ v : V, ∃ k, v ∈ B' k := fun v ↦ by
    by_cases hvU : v ∈ U
    · exact ⟨i, by simp [B', mvBlk, hvU]⟩
    · obtain ⟨k, hvk⟩ := data.d.cover v; refine ⟨k, ?_⟩; dsimp only [B', mvBlk]
      split_ifs with hki hks
      exacts [mem_union_left _ (hki ▸ hvk), mem_sdiff.mpr ⟨hks ▸ hvk, hvU⟩, hvk]
  have hadj_iff : ∀ u v : V, G'.Adj u v → ∃ k, u ∈ B' k ∧ v ∈ B' k := fun x y h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨hxU, hyU, hGxy⟩; · exact ⟨i, h1, h2⟩
    · obtain ⟨k, hxk, hyk⟩ := data.d.adj_iff x y hGxy; refine ⟨k, ?_, ?_⟩ <;>
        (dsimp only [B', mvBlk]; split_ifs with hki hks)
      exacts [mem_union_left _ (hki ▸ hxk), mem_sdiff.mpr ⟨hks ▸ hxk, hxU⟩, hxk,
        mem_union_left _ (hki ▸ hyk), mem_sdiff.mpr ⟨hks ▸ hyk, hyU⟩, hyk]
  have h2conn : ∀ k, (G'.induce (B' k : Set V)).IsVertexConnected 2 := fun k ↦ by
    by_cases hki : k = i
    · subst hki; exact vc2_clq (h3 k) fun x hx y hy hxy ↦ .inl ⟨hx, hy, hxy⟩
    · refine vc2_iso rfl (hG'_noni k hki) ?_; by_cases hk0 : k.1 = 0
      · have hk : k = i0 := Fin.ext hk0; subst hk; by_cases hU0c : U₀.card = 0
        · exact vc2_iso (by rw [hB₀_eq, card_eq_zero.mp hU0c, sdiff_empty])
            (fun _ _ _ _ ↦ Iff.rfl) data.B₀_2conn
        · obtain ⟨y₀, hy₀⟩ := card_eq_one.mp (show U₀.card = 1 by omega)
          exact vc2_iso (by rw [hB₀_eq, hy₀, sdiff_singleton_eq_erase]) (fun _ _ _ _ ↦ Iff.rfl)
            (vc2_erase_simplicial data.B₀_2conn data.Y_sub data.S₀_clique
              (hU₀Y (hy₀ ▸ mem_singleton_self y₀))
              (data.Y_nbr y₀ (hU₀Y (hy₀ ▸ mem_singleton_self y₀))) hB₀_card)
      · by_cases hks : k = src
        · subst hks; exact vc2_clq (h3 k) ((hsrc_clq hk0).subset (coe_subset.mpr
            (by rw [show B' k =
              data.d.blocks k \ U from mvBlk_src data hisrc U]; exact sdiff_subset)))
        · exact vc2_iso (mvBlk_ne data hki hks U) (fun _ _ _ _ ↦ Iff.rfl)
            (data.d.isVertexConnected_two_of_three_le (i := k) (by have := hblocks_ge k hk0; omega))
  let d' : StarBlockData G' data.s₁ :=
    { h := data.d.h, h_pos := data.d.h_pos, blocks := B',
      card_ge_two := fun k ↦ Nat.le_trans (by omega) (h3 k),
      isBlock := fun k ↦ block_of_avoid (hs₁_mem k) (h2conn k) fun u v hu hv hG'uv hvB ↦ by
        obtain ⟨j, hju, hjv⟩ := hadj_iff u v hG'uv
        have hjk : j = k :=
          by_contra fun hne ↦ hv (mem_singleton.mp (hinter j k hne ▸ mem_inter.mpr ⟨hjv, hvB⟩))
        exact hu (hjk ▸ hju),
      pairwise_inter := hinter, cover := hcover, s₁_mem := hs₁_mem, adj_iff := hadj_iff }
  let emb : G'.induce (B' i0 : Set V) ↪g G.induce (data.d.blocks i0 : Set V) :=
    { toFun := fun x ↦ ⟨x.1, (hB₀_eq ▸ sdiff_subset) x.2⟩,
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h),
      map_rel_iff' := fun {x y} ↦ (hG'_noni _ h0i x.1 x.2 y.1 y.2).symm }
  have hcmf' : IsCycleMatchingFree G' a s := by
    rw [isCycleMatchingFree_iff]; refine ⟨(d'.isLongCycleFree_iff a).mpr fun k ↦ ?_, ?_⟩
    · by_cases hk0 : k.1 = 0
      · have hk : k = i0 := Fin.ext hk0; subst hk; rw [isLongCycleFree_def]; intro w c hc
        have hGfree := (data.d.isLongCycleFree_iff a).mp
          (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).1 i0
        have hlen := (isLongCycleFree_def _ a).mp hGfree (c.map emb.toHom) (hc.map emb.injective)
        rwa [Walk.length_map] at hlen
      · rw [isLongCycleFree_def]; intro w c hc; have h1 := hc.support_nodup.length_le_card
        rw [List.length_tail, Walk.length_support, card_coe] at h1
        have h2 : (d'.blocks k).card ≤ a - 1 := by
          dsimp only [d', B', mvBlk]; split_ifs with hki hks
          exacts [hi_add, le_trans (card_le_card sdiff_subset) (hks ▸ hblocks_le k hk0),
            hblocks_le k hk0]
        change c.length ≤ (d'.blocks k).card at h1; omega
    · have hcov' := cov_of_sub (H := G') (B := B' i0) (S₀ := data.S₀) (Y := Y') data.hs₁ hS₀_sub
        (hB₀_eq ▸ sdiff_subset_sdiff data.Y_sub (Subset.refl _))
        (data.disj_S₀_Y.mono_right sdiff_subset) hY'c fun y hy z ↦ by
          have hyY := (mem_sdiff.mp hy).1
          have h0U : ∀ v ∈ data.d.blocks i0, v ∈ U → src.1 = 0 := fun v hv0 hvU ↦
            by_contra fun hs0 ↦ hs0 (congrArg Fin.val
              (data.d.eq_of_mem_of_ne
              (mem_erase.mp (hUsub hvU)).2 hv0 (mem_erase.mp (hUsub hvU)).1))
          have hyU : y ∉ U := fun h ↦ (mem_sdiff.mp hy).2
            (by simp [U₀, h0U y (data.Y_sub hyY) h, h])
          have hyi : y ∉ B' i := fun h ↦ (hmem' h).elim (fun h' ↦ hyU h'.1) fun h' ↦ hi0
            (congrArg Fin.val (data.d.eq_of_mem_of_ne h'.2 (data.Y_sub hyY)
              (fun e ↦ Finset.disjoint_left.mp data.disj_S₀_Y data.hs₁ (e ▸ hyY))))
          have hG'yz : G'.Adj y z ↔ z ∉ U ∧ G.Adj y z :=
            ⟨fun h ↦ h.elim (fun ⟨h', _⟩ ↦ (hyi h').elim) (·.2), fun ⟨hz, h⟩ ↦ .inr ⟨hyU, hz, h⟩⟩
          rw [hG'yz, data.adj_Y_iff hyY]; refine ⟨(·.2), fun hzS ↦ ⟨fun hzU ↦ ?_, hzS⟩⟩
          exact Finset.disjoint_left.mp data.disj_S₀_Y hzS
            ((hU0 (h0U z (data.S₀_sub hzS) hzU)).1 hzU)
      have hdecomp' := d'.matchingNumber_eq_of_covered hcov'
      have hB₀'_le := matchingNumber_isContained emb.toCopy.isContained
      have hGs := (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).2
      have hml : ∑ k : {k : Fin data.d.h // k.1 ≠ 0},
          (G'.induce ((B' k.1).erase data.s₁ : Set V)).matchingNumber ≤ _ :=
        le_trans (sum_le_sum fun k _ ↦ by
          have := match_ind_le G' ((B' k.1).erase data.s₁)
          rwa [card_erase_of_mem (hs₁_mem k.1)] at this) hmatch_sum
      dsimp only [d'] at hdecomp'; rw [hdecomp']
      exact le_trans (Nat.add_le_add hB₀'_le hml) (data.match_decomp ▸ hGs)
  have hle := card_cliqueFinset_le_genTuranNum G' (r := r) hcmf'
  rw [← (isExtremalGraph_iff.mp data.ext).2, data.d.card_cliqueFinset_eq_sum hr2,
    d'.card_cliqueFinset_eq_sum hr2] at hle
  have hrest_clq : ∑ k ∈ (univ.erase i).erase src, (G'.cliqueFinsetOn (B' k) r).card =
      ∑ k ∈ (univ.erase i).erase src, (G.cliqueFinsetOn (data.d.blocks k) r).card :=
    sum_congr rfl fun k hk ↦ clqOn_congr
      (mvBlk_ne data (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1 U)
      (hG'_noni k (mem_erase.mp (mem_erase.mp hk).2).1) r
  dsimp only [d'] at hle
  rw [sum_erase_two _ hisrc.symm, sum_erase_two _ hisrc.symm, hrest_clq] at hle
  dsimp only [G', B'] at hle; omega

omit [Fintype V] [DecidableEq V] G r a s M_B₁ in
private lemma choose_lt_choose_of_lt {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m < n) :
    m.choose k < n.choose k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : m = n
    · subst heq; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have : 0 < m.choose k' := Nat.choose_pos (by omega)
      simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one]; omega
    · exact lt_of_lt_of_le (ih (by omega)) (Nat.choose_le_choose k (Nat.le_succ n))

omit [Fintype V] [DecidableEq V] G r a s M_B₁ in
private lemma choose_add_two_strict_mono {b₁ b₂ r : ℕ} (hr2 : 2 ≤ r) (h1 : r + 1 ≤ b₂)
    (hle : b₂ ≤ b₁) : b₁.choose r + b₂.choose r < (b₁ + 2).choose r + (b₂ - 2).choose r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, b₂ = m + 2 := ⟨b₂ - 2, by omega⟩
  have := choose_lt_choose_of_lt (m := m) (n := b₁) (k := k) (by omega) (by omega) (by omega)
  have := Nat.choose_le_choose k (show m + 1 ≤ b₁ + 1 by omega)
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.succ_eq_add_one]; omega

omit [Fintype V] in
private lemma clqOn_eq_choose {H : SimpleGraph V} [DecidableRel H.Adj] {B : Finset V}
    (hK : H.IsClique (B : Set V)) (r : ℕ) : (H.cliqueFinsetOn B r).card = B.card.choose r := by
  have heq : H.cliqueFinsetOn B r = B.powersetCard r := by
    ext T; rw [mem_cliqueFinsetOn_iff, mem_powersetCard]
    exact ⟨fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hK.subset (coe_subset.mpr hs), hc⟩⟩
  rw [heq, card_powersetCard]

end Surgery

/-- **Lemma 2.9**: For sufficiently large `n`, there exists a star-extremal graph `S` with
`StarExtremalData S r a s M_B₁` such that every non-first block `B_i` (`i ≠ 0`) has
`(a - 1) / 2 + 2 ≤ B_i.card ≤ a - 1`, is a clique in `S`, and satisfies
`B_i.card ≤ a - 2 → Even B_i.card`. -/
theorem exists_clique_even_starExtremal {a r s M_B₁ : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data : StarExtremalData S r a s M_B₁),
        (∀ v : V, v ∉ data.B₀ → ((a - 1) / 2).choose (r - 1) < cliqueDeg S Finset.univ r v) ∧
        (∀ i : Fin data.d.h, i.1 ≠ 0 →
          (a - 1) / 2 + 2 ≤ (data.d.blocks i).card ∧ (data.d.blocks i).card ≤ a - 1 ∧
          S.IsClique (data.d.blocks i : Set V) ∧
          ((data.d.blocks i).card ≤ a - 2 → Even (data.d.blocks i).card)) := by
  obtain ⟨N, hN⟩ := exists_starExtremalData (M_B₁ := M_B₁) ha hr2 hr hs
  refine ⟨N, fun {V} _ _ hn ↦ ?_⟩; classical
  let P (k : ℕ) : Prop :=
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data : StarExtremalData S r a s M_B₁),
      data.B₀.card = k
  obtain ⟨k₀, S₀, instS₀, data₀, hk₀⟩ : ∃ k : ℕ, P k := by
    obtain ⟨G₀, _, hExt₀⟩ := exists_isExtremalGraph (Fintype.card V) r a s
    obtain ⟨S, instS, data, _⟩ := hN (G₀.comap (Fintype.equivFin V)) hn
      ((Iso.isExtremalGraph_iff (Iso.comap (Fintype.equivFin V) G₀)
        (r := r) (a := a) (s := s)).mpr hExt₀)
    exact ⟨data.B₀.card, S, instS, data, rfl⟩
  let kMax := Nat.findGreatest P (Fintype.card V)
  obtain ⟨S, instS, data, hkMax⟩ : P kMax :=
    Nat.findGreatest_spec (P := P) (m := k₀) (hk₀ ▸ card_le_univ data₀.B₀)
      ⟨S₀, instS₀, data₀, hk₀⟩
  have hdeg : ∀ v : V, v ∉ data.B₀ →
      ((a - 1) / 2).choose (r - 1) < cliqueDeg S Finset.univ r v := fun v hvB₀ ↦ by
    by_contra hle; push Not at hle
    obtain ⟨S', instS', data', hB₀'⟩ :=
      switchVertex_to_hub_preserves_starExtremal data ha hr2 hvB₀ hle
    have hcard' : data'.B₀.card = kMax + 1 := by rw [hB₀', card_insert_of_notMem hvB₀, hkMax]
    have := Nat.le_findGreatest (P :=
      P) (hcard' ▸ card_le_univ data'.B₀) ⟨S', instS', data', hcard'⟩
    omega
  have hbounds := fun i hi ↦ card_block_bounds_of_starExtremal data ha hdeg i hi
  have hmatch_eq := fun i hi ↦ block_erase_match_eq data ha hdeg hi (hbounds i hi).2
  let src : Fin data.d.h := ⟨0, data.d.h_pos⟩
  have hclq : ∀ i : Fin data.d.h, i.1 ≠ 0 → S.IsClique (data.d.blocks i : Set V) := fun i hi ↦ by
    by_contra hnotK; simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hnotK
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hnotadj⟩ := hnotK
    have hisrc : src ≠ i := fun h ↦ hi (congrArg Fin.val h.symm)
    refine false_of_move data ha hr2 i src hi hisrc ∅ (empty_subset _)
      (fun _ ↦ ⟨empty_subset _, by simp⟩) (fun k hk ↦ (hbounds k hk).1)
      (fun k hk ↦ (hbounds k hk).2) (fun h ↦ (h rfl).elim) (fun h ↦ (h rfl).elim)
      (by simpa using (hbounds i hi).2) ?_ ?_
    · refine sum_le_sum fun k _ ↦ ?_; rw [hmatch_eq k.1 k.2]; by_cases hki : k.1 = i
      exacts [by rw [hki, mvBlk_i, union_empty],
        by rw [mvBlk_ne data hki (fun h ↦ k.2 (congrArg Fin.val h)) ∅]]
    · have hsrc_eq := clqOn_congr (G₁ := mvG data i src ∅) (G₂ := S)
        (by rw [mvBlk_src data hisrc, sdiff_empty])
        (fun x hx y hy ↦ mvG_adj_ne data hisrc (empty_subset _) hisrc hx hy) r
      have hK' : (mvG data i src ∅).IsClique (mvBlk data i src ∅ i : Set V) :=
        fun x hx y hy hxy ↦ .inl ⟨hx, hy, hxy⟩
      have hlt_i : (S.cliqueFinsetOn (data.d.blocks i) r).card <
          ((mvG data i src ∅).cliqueFinsetOn (mvBlk data i src ∅ i) r).card := by
        rw [clqOn_eq_choose hK', mvBlk_i, union_empty, ← card_powersetCard]
        refine card_lt_card ⟨fun T hT ↦ mem_powersetCard.mpr
          ⟨((mem_cliqueFinsetOn_iff S).mp hT).1, ((mem_cliqueFinsetOn_iff S).mp hT).2.2⟩,
          fun hsub ↦ ?_⟩
        obtain ⟨W, hWsub, hWcard⟩ :=
          exists_subset_card_eq (s := ((data.d.blocks i).erase u₀).erase v₀) (n := r - 2)
            (by have := (hbounds i hi).1
                rw [card_erase_of_mem (mem_erase.mpr ⟨huv₀.symm, hv₀⟩),
                  card_erase_of_mem hu₀]; omega)
        have hW : ∀ w ∈ W, w ≠ u₀ ∧ w ≠ v₀ ∧ w ∈ data.d.blocks i := fun w hw ↦
          ⟨(mem_erase.mp (mem_erase.mp (hWsub hw)).2).1, (mem_erase.mp (hWsub hw)).1,
            (mem_erase.mp (mem_erase.mp (hWsub hw)).2).2⟩
        have hT₀ : insert u₀ (insert v₀ W) ∈ (data.d.blocks i).powersetCard r :=
          mem_powersetCard.mpr ⟨fun x hx ↦ (mem_insert.mp hx).elim (· ▸ hu₀) fun hx' ↦
            (mem_insert.mp hx').elim (· ▸ hv₀) fun hxW ↦ (hW x hxW).2.2,
            by
            rw [card_insert_of_notMem fun h ↦ (mem_insert.mp h).elim huv₀ fun hw ↦ (hW _ hw).1 rfl,
                 card_insert_of_notMem fun hw ↦ (hW _ hw).2.1 rfl, hWcard]; omega⟩
        exact hnotadj (((mem_cliqueFinsetOn_iff S).mp (hsub hT₀)).2.1
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) huv₀)
      omega
  have heven : ∀ i : Fin data.d.h, i.1 ≠ 0 →
      (data.d.blocks i).card ≤ a - 2 → Even (data.d.blocks i).card := fun i hi hle2 ↦ by
    by_contra hnotEv
    obtain ⟨y₀, hy₀Y⟩ := card_pos.mp (by have := data.Y_ge; omega : 0 < data.Y.card)
    have hy₀_ne : y₀ ≠ data.s₁ := fun h ↦ Finset.disjoint_left.mp data.disj_S₀_Y data.hs₁ (h ▸ hy₀Y)
    have hy₀_noti : y₀ ∉ data.d.blocks i := fun h ↦
      hi (congrArg Fin.val (data.d.eq_of_mem_of_ne h (data.Y_sub hy₀Y) hy₀_ne))
    have h0i : src ≠ i := fun h ↦ hi (congrArg Fin.val h.symm)
    have hUsub : ({y₀} : Finset V) ⊆ (data.d.blocks src).erase data.s₁ :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨hy₀_ne, data.Y_sub hy₀Y⟩)
    refine false_of_move data ha hr2 i src hi h0i {y₀} hUsub
      (fun _ ↦ ⟨singleton_subset_iff.mpr hy₀Y, by simp⟩) (fun k hk ↦ (hbounds k hk).1)
      (fun k hk ↦ (hbounds k hk).2) (fun h ↦ (h rfl).elim) (fun h ↦ (h rfl).elim)
      (by rw [union_comm, ← insert_eq, card_insert_of_notMem hy₀_noti]; omega) ?_ ?_
    · refine sum_le_sum fun k _ ↦ ?_; rw [hmatch_eq k.1 k.2]; by_cases hki : k.1 = i
      · rw [hki, mvBlk_i, union_comm, ← insert_eq, card_insert_of_notMem hy₀_noti]
        rw [Nat.even_iff] at hnotEv; omega
      · rw [mvBlk_ne data hki (fun h ↦ k.2 (congrArg Fin.val h)) {y₀}]
    · have hbi' : mvBlk data i src {y₀} i = insert y₀ (data.d.blocks i) := by
        rw [mvBlk_i, union_comm, insert_eq]
      have hB₀' : mvBlk data i src {y₀} src = (data.d.blocks src).erase y₀ := by
        rw [mvBlk_src data h0i, sdiff_singleton_eq_erase]
      have h0_diff : (S.cliqueFinsetOn (data.d.blocks src) r).card =
          ((mvG data i src {y₀}).cliqueFinsetOn (mvBlk data i src {y₀} src) r).card +
            ((a - 1) / 2).choose (r - 1) := by
        have hpart := (card_filter_add_card_filter_not
          (s := S.cliqueFinsetOn (data.d.blocks src) r) (p := fun T ↦ y₀ ∈ T)).symm
        have h1 : (S.cliqueFinsetOn (data.d.blocks src) r).filter (fun T ↦ y₀ ∉ T) =
            (mvG data i src {y₀}).cliqueFinsetOn (mvBlk data i src {y₀} src) r := by
          ext T; simp only [mem_filter, mem_cliqueFinsetOn_iff, hB₀', subset_erase]
          exact ⟨fun ⟨⟨hs, hK, hc⟩, hny⟩ ↦ ⟨⟨hs, hny⟩, fun x hx y hy hxy ↦
              (mvG_adj_ne data h0i hUsub h0i (hB₀' ▸ mem_erase.mpr ⟨fun h ↦ hny (h ▸ hx), hs hx⟩)
                (hB₀' ▸ mem_erase.mpr ⟨fun h ↦ hny (h ▸ hy), hs hy⟩)).mpr (hK hx hy hxy), hc⟩,
            fun ⟨⟨hs, hny⟩, hK, hc⟩ ↦ ⟨⟨hs, fun x hx y hy hxy ↦
              (mvG_adj_ne data h0i hUsub h0i (hB₀' ▸ mem_erase.mpr ⟨fun h ↦ hny (h ▸ hx), hs hx⟩)
                (hB₀' ▸ mem_erase.mpr ⟨fun h ↦ hny (h ▸ hy), hs hy⟩)).mp (hK hx hy hxy), hc⟩, hny⟩⟩
        have h2 : ((S.cliqueFinsetOn (data.d.blocks src) r).filter (fun T ↦ y₀ ∈ T)).card =
            ((a - 1) / 2).choose (r - 1) := by
          rw [← insert_erase (data.Y_sub hy₀Y),
            ← cliqueDeg_eq_card_cliqueFinsetOn_filter S (by omega : 1 ≤ r), cliqueDeg_def,
            show cliqueNbrs S ((data.d.blocks src).erase y₀) r y₀ = data.S₀.powersetCard (r - 1) by
              ext U; rw [mem_cliqueNbrs_iff, mem_powersetCard]
              exact ⟨fun ⟨_, hc, hadj, _⟩ ↦ ⟨fun u hu ↦ (data.adj_Y_iff hy₀Y).mp (hadj u hu), hc⟩,
                fun ⟨hsub, hc⟩ ↦ ⟨fun u hu ↦ mem_erase.mpr
                  ⟨fun h ↦ Finset.disjoint_left.mp data.disj_S₀_Y (h ▸ hsub hu) hy₀Y,
                    data.S₀_sub (hsub hu)⟩,
                  hc, fun u hu ↦ (data.adj_Y_iff hy₀Y).mpr (hsub hu),
                  data.S₀_clique.subset (coe_subset.mpr hsub)⟩⟩,
            card_powersetCard, data.S₀_card]
        rw [hpart, h1, h2, add_comm]
      have hi_diff : ((mvG data i src {y₀}).cliqueFinsetOn (mvBlk data i src {y₀} i) r).card =
          (S.cliqueFinsetOn (data.d.blocks i) r).card + (data.d.blocks i).card.choose (r - 1) := by
        have hK' : (mvG data i src {y₀}).IsClique (mvBlk data i src {y₀} i : Set V) :=
          fun x hx y hy hxy ↦ .inl ⟨hx, hy, hxy⟩
        rw [clqOn_eq_choose hK', clqOn_eq_choose (hclq i hi), hbi', card_insert_of_notMem hy₀_noti]
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.add_sub_cancel]; omega
      have hlt_ch := choose_lt_choose_of_lt (m := (a - 1) / 2) (n := (data.d.blocks i).card)
        (k := r - 1) (by omega) (by omega) (by have := (hbounds i hi).1; omega)
      omega
  exact ⟨S, instS, data, hdeg, fun i hi ↦ ⟨(hbounds i hi).1, (hbounds i hi).2, hclq i hi,
    heven i hi⟩⟩

/-- **Lemma 2.10**: In a clique-even star-extremal graph, at most one non-first block `B_i`
(`i ≠ 0`) has order at most `a - 2 - (if Even a then 1 else 0)`. -/
theorem card_medium_blocks_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r a s M_B₁ : ℕ}
    (data : StarExtremalData G r a s M_B₁) (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1)
    (hbounds : ∀ i : Fin data.d.h, i.1 ≠ 0 →
      (a - 1) / 2 + 2 ≤ (data.d.blocks i).card ∧ (data.d.blocks i).card ≤ a - 1 ∧
      G.IsClique (data.d.blocks i : Set V) ∧
      ((data.d.blocks i).card ≤ a - 2 → Even (data.d.blocks i).card)) :
    ((Finset.univ : Finset (Fin data.d.h)).filter fun i ↦
      i.1 ≠ 0 ∧ (data.d.blocks i).card ≤ a - 2 - (if Even a then 1 else 0)).card ≤ 1 := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨i₁, hi₁, j₁, hj₁, hij₁⟩ := one_lt_card.mp hgt
  have hi₁' := (mem_filter.mp hi₁).2; have hj₁' := (mem_filter.mp hj₁).2
  have ⟨i, j, hi0, hj0, hij, hi_le, hj_le, hji⟩ : ∃ i j : Fin data.d.h, i.1 ≠ 0 ∧ j.1 ≠ 0 ∧ i ≠ j ∧
      (data.d.blocks i).card ≤ a - 2 - (if Even a then 1 else 0) ∧
      (data.d.blocks j).card ≤ a - 2 - (if Even a then 1 else 0) ∧
      (data.d.blocks j).card ≤ (data.d.blocks i).card :=
    if hcmp : (data.d.blocks j₁).card ≤ (data.d.blocks i₁).card then
      ⟨i₁, j₁, hi₁'.1, hj₁'.1, hij₁, hi₁'.2, hj₁'.2, hcmp⟩
    else ⟨j₁, i₁, hj₁'.1, hi₁'.1, hij₁.symm, hj₁'.2, hi₁'.2, by omega⟩
  have hbi_ev : Even (data.d.blocks i).card :=
    (hbounds i hi0).2.2.2 (by split_ifs at hi_le <;> omega)
  have hbj_ev : Even (data.d.blocks j).card :=
    (hbounds j hj0).2.2.2 (by split_ifs at hj_le <;> omega)
  have hbi_add2 : (data.d.blocks i).card + 2 ≤ a - 1 := by
    rw [Nat.even_iff] at hbi_ev
    by_cases ha_ev : Even a <;> (simp only [ha_ev, ↓reduceIte] at hi_le
                                 rw [Nat.even_iff] at ha_ev; omega)
  have hbj_ge6 : 6 ≤ (data.d.blocks j).card := by
    have := (hbounds j hj0).1; rw [Nat.even_iff] at hbj_ev
    by_cases ha_ev : Even a <;> (simp only [ha_ev, ↓reduceIte] at hj_le
                                 rw [Nat.even_iff] at ha_ev; omega)
  obtain ⟨u, hu_er, v, hv_er, huv⟩ := one_lt_card.mp
    (show 1 < ((data.d.blocks j).erase data.s₁).card
    by rw [card_erase_of_mem (data.d.s₁_mem j)]; omega)
  have ⟨hu_ne, huj⟩ := mem_erase.mp hu_er; have ⟨hv_ne, hvj⟩ := mem_erase.mp hv_er
  let U : Finset V := {u, v}; have hU_card : U.card = 2 := card_pair huv
  have hU_disj : Disjoint (data.d.blocks i) U := Finset.disjoint_left.mpr fun w hwi hw ↦
    (mem_insert.mp hw).elim (fun h ↦ hij (data.d.eq_of_mem_of_ne (h ▸ hwi) huj hu_ne))
      fun hw' ↦ hij (data.d.eq_of_mem_of_ne ((mem_singleton.mp hw') ▸ hwi) hvj hv_ne)
  have hU_sub_j : U ⊆ data.d.blocks j := fun w hw ↦
    (mem_insert.mp hw).elim (· ▸ huj) fun hw' ↦ (mem_singleton.mp hw') ▸ hvj
  have hUsub : U ⊆ (data.d.blocks j).erase data.s₁ := fun w hw ↦ mem_erase.mpr
    ⟨by rcases mem_insert.mp hw with rfl | hw'; exacts [hu_ne, (mem_singleton.mp hw') ▸ hv_ne],
      hU_sub_j hw⟩
  refine false_of_move data ha hr2 i j hi0 hij.symm U hUsub (fun h ↦ (hj0 h).elim)
    (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1) (fun _ ↦ (hbounds j hj0).2.2.1)
    (fun _ ↦ by rw [card_sdiff_of_subset hU_sub_j, hU_card]; omega)
    (by rw [card_union_of_disjoint hU_disj, hU_card]; exact hbi_add2) ?_ ?_
  · rw [show ∑ k : {k : Fin data.d.h // k.1 ≠ 0},
          (G.induce ((data.d.blocks k.1).erase data.s₁ : Set V)).matchingNumber =
        ∑ k : {k : Fin data.d.h // k.1 ≠ 0}, ((data.d.blocks k.1).card - 1) / 2 from
      sum_congr rfl fun k _ ↦ by
        rw [isClique_match_eq ((hbounds k.1 k.2).2.2.1.subset (coe_subset.mpr (erase_subset _ _))),
          card_erase_of_mem (data.d.s₁_mem k.1)]]
    let ii : {k : Fin data.d.h // k.1 ≠ 0} := ⟨i, hi0⟩
    let jj : {k : Fin data.d.h // k.1 ≠ 0} := ⟨j, hj0⟩
    have hiijj : ii ≠ jj := fun h ↦ hij (congrArg Subtype.val h)
    rw [sum_erase_two _ hiijj, sum_erase_two _ hiijj]
    have hrest : ∑ k ∈ (univ.erase ii).erase jj, ((mvBlk data i j U k.1).card - 1) / 2 =
        ∑ k ∈ (univ.erase ii).erase jj, ((data.d.blocks k.1).card - 1) / 2 :=
      sum_congr rfl fun k hk ↦ by
        rw [mvBlk_ne data (fun h ↦ (mem_erase.mp (mem_erase.mp hk).2).1 (Subtype.ext h))
          (fun h ↦ (mem_erase.mp hk).1 (Subtype.ext h)) U]
    have hbi' : (mvBlk data i j U ii.1).card = (data.d.blocks ii.1).card + 2 := by
      rw [show ii.1 = i from rfl, mvBlk_i, card_union_of_disjoint hU_disj, hU_card]
    have hbj' : (mvBlk data i j U jj.1).card = (data.d.blocks jj.1).card - 2 := by
      rw [show jj.1 = j from rfl, mvBlk_src data hij.symm, card_sdiff_of_subset hU_sub_j, hU_card]
    rw [hbi', hbj', hrest]; dsimp only [ii, jj]; rw [Nat.even_iff] at hbi_ev hbj_ev; omega
  · have hiG := clqOn_eq_choose (hbounds i hi0).2.2.1 r
    have hjG := clqOn_eq_choose (hbounds j hj0).2.2.1 r
    have hiG' : ((mvG data i j U).cliqueFinsetOn (mvBlk data i j U i) r).card =
        ((data.d.blocks i).card + 2).choose r := by
      rw [clqOn_eq_choose (H := mvG data i j U) (fun x hx y hy hxy ↦ .inl ⟨hx, hy, hxy⟩), mvBlk_i,
        card_union_of_disjoint hU_disj, hU_card]
    have hjG' : ((mvG data i j U).cliqueFinsetOn (mvBlk data i j U j) r).card =
        ((data.d.blocks j).card - 2).choose r := by
      have hb : mvBlk data i j U j = data.d.blocks j \ U := mvBlk_src data hij.symm U
      have hK' : (mvG data i j U).IsClique (mvBlk data i j U j : Set V) := fun x hx y hy hxy ↦ by
        rw [mvG_adj_ne data hij.symm hUsub hij.symm hx hy]
        exact (hbounds j hj0).2.2.1 (mem_sdiff.mp (hb ▸ hx)).1 (mem_sdiff.mp (hb ▸ hy)).1 hxy
      rw [clqOn_eq_choose hK', hb, card_sdiff_of_subset hU_sub_j, hU_card]
    have hlt := choose_add_two_strict_mono hr2 (by have := (hbounds j hj0).1; omega) hji; omega

/-- Combined reduced star-extremal block structure for Sections 3 and 4 (Lemmas 2.8, 2.9, 2.10). -/
theorem exists_reduced_starExtremalGraph {a r s M_B₁ : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data : StarExtremalData S r a s M_B₁),
        (∀ v : V, v ∉ data.B₀ → ((a - 1) / 2).choose (r - 1) < cliqueDeg S Finset.univ r v) ∧
        (∀ i : Fin data.d.h, i.1 ≠ 0 →
          (a - 1) / 2 + 2 ≤ (data.d.blocks i).card ∧ (data.d.blocks i).card ≤ a - 1 ∧
          S.IsClique (data.d.blocks i : Set V) ∧
          ((data.d.blocks i).card ≤ a - 2 → Even (data.d.blocks i).card)) ∧
        ((Finset.univ : Finset (Fin data.d.h)).filter fun i ↦
          i.1 ≠ 0 ∧ (data.d.blocks i).card ≤ a - 2 - (if Even a then 1 else 0)).card ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_clique_even_starExtremal (M_B₁ := M_B₁) ha hr2 hr hs
  exact ⟨N, fun hn ↦ by
    obtain ⟨S, instS, data, hdeg, hbounds⟩ := hN hn
    exact ⟨S, instS, data, hdeg, hbounds, card_medium_blocks_le_one data ha hr2 hr hbounds⟩⟩

end Papers.arxiv_2412_18853
