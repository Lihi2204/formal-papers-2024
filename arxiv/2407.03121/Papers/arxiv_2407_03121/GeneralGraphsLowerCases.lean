module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2407_03121.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Lower Bounds on $f_{F, G}(n)$ for Acyclic and Non-`2`-Connected Graphs $G$

This module formalizes the first two cases of the second statement of Theorem 3 (`\label{general}`,
lines 158–159 and 394–396) of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for
arbitrary pairs of graphs* (`arXiv:2407.03121v1`):

1. **Acyclic non-complete $G$ (`main.tex`, line 394)**: If $G$ is a finite acyclic graph that is
   not a clique (`G ≠ ⊤`), then either $|V(G)| = 2$ and $G = \bot$ (where $F = K_1$ is $G$-free
   and $f_{K_1, G}(n) = n$ for all $n \ge 2$), or $|V(G)| \ge 3$ and taking $F = K_2$ (`G.Free K₂`),
   every $n$-vertex $G$-free graph contains an independent set (hence a $K_2$-free induced
   subgraph) of size at least $n / |V(G)|$, giving $f_{K_2, G}(n) = \Omega(n)$.
2. **Non-`2`-connected non-acyclic $G$ (`main.tex`, lines 395–396)**: If $G$ is a finite graph that
   is neither acyclic nor `2`-vertex-connected, then $r := |V(G)| - 1 \ge 2$ and $F := K_r$ is
   $G$-free. In any $G$-free graph $H$, no two distinct $r$-cliques can share a vertex (otherwise
   their union contains a copy of $G$ via a disconnected partition or a cut vertex), so deleting
   one vertex from each $r$-clique yields a $K_r$-free induced subgraph of size at least
   $(1 - 1 / r) n$, giving $f_{K_r, G}(n) = \Omega(n)$.

## Main declarations

- `exists_isIndepSet_card_ge_of_isAcyclic_of_free`
- `exists_rpow_le_erdosRogers_of_isAcyclic_of_ne_top`
- `disjoint_of_isClique_ne_of_not_isVertexConnected_two`
- `exists_rpow_le_erdosRogers_of_not_isAcyclic_of_not_isVertexConnected_two`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 1 & Section 4):
  - `\label{general}` (Theorem 3, Part 2, lines 158–159, acyclic & non-`2`-connected cases at
    lines 394–396): `exists_rpow_le_erdosRogers_of_isAcyclic_of_ne_top`,
    `exists_rpow_le_erdosRogers_of_not_isAcyclic_of_not_isVertexConnected_two`.
-/

public section

namespace Papers.arxiv_2407_03121

universe u

open Finset SimpleGraph

/-! ### 1. Acyclic Graphs $G$: Linear Independent Sets and $F = K_2$ -/

section AcyclicCase

/-- If `G` is a finite acyclic graph on `k` vertices with `2 ≤ k`, then every `G`-free graph `H` on
a finite nonempty vertex type `V` contains a vertex of degree at most `k - 2`. -/
theorem exists_degree_le_sub_two_of_isAcyclic_of_free :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ {W : Type*} [Fintype W] {G : SimpleGraph W},
        G.IsAcyclic → Fintype.card W = k →
        ∀ {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
          [DecidableRel H.Adj],
          G.Free H → ∃ v : V, H.degree v ≤ k - 2
  | 0, hk, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, hk, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 2, _, W, _, G, _, hcardW, V, _, hV_ne, H, _, hG_free => by
    classical
    obtain ⟨v₀⟩ := hV_ne
    refine ⟨v₀, ?_⟩
    by_contra! hdeg
    have hdeg1 : 1 ≤ H.degree v₀ := by omega
    obtain ⟨v₁, hv₁⟩ := card_pos.mp (by rwa [H.card_neighborFinset_eq_degree])
    have hadjH : H.Adj v₀ v₁ := (H.mem_neighborFinset v₀ v₁).mp hv₁
    obtain ⟨w₀, w₁, hw₀₁⟩ : ∃ w₀ w₁ : W, w₀ ≠ w₁ := by
      by_contra! hall
      have hle1 : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr hall
      omega
    have hw_univ : (univ : Finset W) = {w₀, w₁} := by
      symm
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_pair hw₀₁, card_univ, hcardW]
    apply hG_free
    refine ⟨⟨⟨fun w ↦ if w = w₀ then v₀ else v₁, fun {a b} hab ↦ ?_⟩, fun a b hEq ↦ ?_⟩⟩
    · have ha : a = w₀ ∨ a = w₁ := by simpa [hw_univ] using (mem_univ a)
      have hb : b = w₀ ∨ b = w₁ := by simpa [hw_univ] using (mem_univ b)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl (G.ne_of_adj hab)
      · simp [hw₀₁.symm, hadjH]
      · simp [hw₀₁.symm, hadjH.symm]
      · exact absurd rfl (G.ne_of_adj hab)
    · change (if a = w₀ then v₀ else v₁) = (if b = w₀ then v₀ else v₁) at hEq
      have ha : a = w₀ ∨ a = w₁ := by simpa [hw_univ] using (mem_univ a)
      have hb : b = w₀ ∨ b = w₁ := by simpa [hw_univ] using (mem_univ b)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · simp only [↓reduceIte, hw₀₁.symm] at hEq
        exact absurd hEq hadjH.ne
      · simp only [↓reduceIte, hw₀₁.symm] at hEq
        exact absurd hEq hadjH.ne'
      · rfl
  | k + 3, _, W, _, G, hG_acyc, hcardW, V, _, hV_ne, H, _, hG_free => by
    classical
    by_contra! hall_deg
    have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u₀, hu₀_deg⟩ := hG_acyc.exists_degree_le_one
    let W' := {w : W // w ≠ u₀}
    let G' : SimpleGraph W' := G.induce {w : W | w ≠ u₀}
    have hG'_acyc : G'.IsAcyclic :=
      hG_acyc.embedding (SimpleGraph.Embedding.induce {w : W | w ≠ u₀})
    have hcardW' : Fintype.card W' = k + 2 := by
      have hcard_compl : Fintype.card {w : W // w ∉ ({u₀} : Finset W)} = k + 2 := by
        rw [Fintype.card_subtype_compl]
        simp [hcardW]
      simpa [W'] using hcard_compl
    have hnot_free : ¬ G'.Free H := by
      intro hfree'
      obtain ⟨v, hv⟩ :=
        exists_degree_le_sub_two_of_isAcyclic_of_free (k + 2) (by omega) hG'_acyc hcardW' hfree'
      have hlt := hall_deg v
      omega
    have hex_copy : Nonempty (G' ⊑ H) := by
      by_contra! hemp
      exact hnot_free fun hc ↦ hemp.false hc
    obtain ⟨⟨ψ⟩⟩ := hex_copy
    have hex_ext : ∃ x : V, (∀ w' : W', x ≠ ψ w') ∧ ∀ w' : W', G.Adj u₀ w'.1 → H.Adj x (ψ w') := by
      rcases Nat.eq_zero_or_pos (G.degree u₀) with hdeg0 | hdeg1
      · obtain ⟨v₀⟩ := hV_ne
        have hlt_V : #(univ.image (fun w' : W' ↦ ψ w')) < Fintype.card V := by
          have himg : #(univ.image (fun w' : W' ↦ ψ w')) = Fintype.card W' :=
            (card_image_of_injective _ (fun a b h ↦ ψ.injective h)).trans card_univ
          calc #(univ.image (fun w' : W' ↦ ψ w')) = Fintype.card W' := himg
            _ = k + 2 := hcardW'
            _ ≤ H.degree v₀ := hall_deg v₀
            _ = #(H.neighborFinset v₀) := (H.card_neighborFinset_eq_degree v₀).symm
            _ < Fintype.card V := by
                rw [← card_univ]
                exact card_lt_card ⟨subset_univ _, fun hsub ↦
                  H.loopless.irrefl v₀ ((H.mem_neighborFinset v₀ v₀).mp (hsub (mem_univ v₀)))⟩
        obtain ⟨x, -, hx_notMem⟩ := exists_mem_notMem_of_card_lt_card hlt_V
        refine ⟨x, fun w' hEq ↦ hx_notMem (mem_image.mpr ⟨w', mem_univ w', hEq.symm⟩),
          fun w' hadj ↦ ?_⟩
        have hpos : 0 < G.degree u₀ := by
          rw [← G.card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨w'.1, (G.mem_neighborFinset u₀ w'.1).mpr hadj⟩
        omega
      · have hdeg_eq1 : G.degree u₀ = 1 := by omega
        obtain ⟨w₀, hw₀_mem⟩ := card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
        have hw₀_adj : G.Adj u₀ w₀ := (G.mem_neighborFinset u₀ w₀).mp hw₀_mem
        let w₀' : W' := ⟨w₀, (G.ne_of_adj hw₀_adj).symm⟩
        let imgOther : Finset V := (univ.erase w₀').image (fun w' : W' ↦ ψ w')
        have hlt_nb : #imgOther < #(H.neighborFinset (ψ w₀')) := by
          have himg_o : #imgOther = #(univ.erase w₀') :=
            card_image_of_injective _ (fun a b h ↦ ψ.injective h)
          calc #imgOther = #(univ.erase w₀') := himg_o
            _ = Fintype.card W' - 1 := by rw [card_erase_of_mem (mem_univ w₀'), card_univ]
            _ = k + 1 := by omega
            _ < k + 2 := by omega
            _ ≤ H.degree (ψ w₀') := hall_deg (ψ w₀')
            _ = #(H.neighborFinset (ψ w₀')) := (H.card_neighborFinset_eq_degree (ψ w₀')).symm
        obtain ⟨x, hx_nb, hx_notMem⟩ := exists_mem_notMem_of_card_lt_card hlt_nb
        have hx_adj : H.Adj (ψ w₀') x := (H.mem_neighborFinset (ψ w₀') x).mp hx_nb
        refine ⟨x, fun w' hEq ↦ ?_, fun w' hadj ↦ ?_⟩
        · by_cases hw'_eq : w' = w₀'
          · subst hw'_eq; exact hx_adj.ne' hEq
          · exact hx_notMem (mem_image.mpr ⟨w', mem_erase.mpr ⟨hw'_eq, mem_univ w'⟩, hEq.symm⟩)
        · have hw_eq : w' = w₀' := by
            apply Subtype.ext
            have hw_mem : w'.1 ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ w'.1).mpr hadj
            have hsub_single : G.neighborFinset u₀ = {w₀} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw₀_mem)
                (by rw [card_singleton, G.card_neighborFinset_eq_degree, hdeg_eq1])).symm
            rw [hsub_single, mem_singleton] at hw_mem
            exact hw_mem
          subst hw_eq
          exact hx_adj.symm
    obtain ⟨x, hx_disj, hx_adj⟩ := hex_ext
    apply hG_free
    refine ⟨⟨⟨fun w ↦ if hw : w = u₀ then x else ψ ⟨w, hw⟩, fun {a b} hab ↦ ?_⟩,
      fun a b hEq ↦ ?_⟩⟩
    · by_cases ha : a = u₀ <;> by_cases hb : b = u₀
      · subst ha hb; exact absurd rfl (G.ne_of_adj hab)
      · simp only [ha, hb, ↓reduceDIte]
        exact hx_adj ⟨b, hb⟩ (ha ▸ hab)
      · simp only [ha, hb, ↓reduceDIte]
        exact (hx_adj ⟨a, ha⟩ (hb ▸ hab.symm)).symm
      · simp only [ha, hb, ↓reduceDIte]
        exact ψ.toHom.map_adj hab
    · change (if ha : a = u₀ then x else ψ ⟨a, ha⟩) = (if hb : b = u₀ then x else ψ ⟨b, hb⟩) at hEq
      by_cases ha : a = u₀ <;> by_cases hb : b = u₀
      · exact ha.trans hb.symm
      · simp only [ha, hb, ↓reduceDIte] at hEq
        exact absurd hEq (hx_disj ⟨b, hb⟩)
      · simp only [ha, hb, ↓reduceDIte] at hEq
        exact absurd hEq.symm (hx_disj ⟨a, ha⟩)
      · simp only [ha, hb, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (ψ.injective hEq)

/-- Greedy independent-set lemma: if every nonempty subset `S' ⊆ S` contains a vertex with at
most `d` neighbors inside `S'`, then `S` contains an independent set `I` of `H` with
`#S ≤ (d + 1) * #I`. -/
lemma exists_isIndepSet_card_ge_of_forall_subset_degree_le {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) :
    ∀ (m : ℕ) (S : Finset V), #S ≤ m →
      (∀ T : Finset V, T ⊆ S → T.Nonempty → ∃ v ∈ T, #(T.filter (H.Adj v)) ≤ d) →
      ∃ I : Finset V, I ⊆ S ∧ H.IsIndepSet (I : Set V) ∧ #S ≤ (d + 1) * #I
  | 0, S, hSm, _ => by
    have hS0 : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hSm)
    subst hS0
    exact ⟨∅, subset_refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
  | m + 1, S, hSm, hall => by
    classical
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, subset_refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
    · obtain ⟨v, hvS, hvdeg⟩ := hall S (subset_refl S) hSne
      let Nv : Finset V := S.filter (H.Adj v)
      let S' : Finset V := S.erase v \ Nv
      have hS'_sub : S' ⊆ S := sdiff_subset.trans (erase_subset _ _)
      have hS_le : #S ≤ #S' + (d + 1) := by
        have hsub : S ⊆ insert v (Nv ∪ S') := by
          intro x hx
          by_cases hxv : x = v
          · exact mem_insert.mpr (Or.inl hxv)
          · by_cases hxN : x ∈ Nv
            · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl hxN)))
            · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr
                (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, hx⟩, hxN⟩))))
        have h1 : #S ≤ #(insert v (Nv ∪ S')) := card_le_card hsub
        have h2 : #(insert v (Nv ∪ S')) ≤ #(Nv ∪ S') + 1 := card_insert_le _ _
        have h3 : #(Nv ∪ S') ≤ #Nv + #S' := card_union_le Nv S'
        have hNv : #Nv ≤ d := hvdeg
        omega
      have hS'_lt : #S' < #S := by
        have hv_not : v ∉ S' := fun h ↦ (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
        exact card_lt_card ⟨hS'_sub, fun hsub ↦ hv_not (hsub hvS)⟩
      obtain ⟨I', hI'S', hI'ind, hI'card⟩ :=
        exists_isIndepSet_card_ge_of_forall_subset_degree_le H d m S' (by omega)
          (fun T hT hTne ↦ hall T (hT.trans hS'_sub) hTne)
      refine ⟨insert v I', insert_subset hvS (hI'S'.trans hS'_sub), ?_, ?_⟩
      · intro x hx y hy hxy hadj
        rw [coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact hxy rfl
        · have hyN : y ∈ Nv := mem_filter.mpr ⟨hS'_sub (hI'S' hy'), hadj⟩
          exact (mem_sdiff.mp (hI'S' hy')).2 hyN
        · have hxN : x ∈ Nv := mem_filter.mpr ⟨hS'_sub (hI'S' hx'), hadj.symm⟩
          exact (mem_sdiff.mp (hI'S' hx')).2 hxN
        · exact hI'ind hx' hy' hxy hadj
      · have hv_notI' : v ∉ I' := fun h ↦ (mem_erase.mp (mem_sdiff.mp (hI'S' h)).1).1 rfl
        rw [card_insert_of_notMem hv_notI']
        nlinarith

/-- Every `G`-free graph `H` on a finite type `V` for a finite nonempty acyclic graph `G`
contains an independent set `I` of size `#V ≤ Fintype.card W * #I`. -/
theorem exists_isIndepSet_card_ge_of_isAcyclic_of_free {W V : Type*} [Fintype W] [Nonempty W]
    [Fintype V] {G : SimpleGraph W} (hG : G.IsAcyclic) {H : SimpleGraph V}
    (hH : G.Free H) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ Fintype.card W * #I := by
  classical
  have hk_pos : 0 < Fintype.card W := Fintype.card_pos
  rcases (by omega : Fintype.card W = 1 ∨ 2 ≤ Fintype.card W) with hk1 | hk2
  · have hV_empty : IsEmpty V := by
      refine ⟨fun v₀ ↦ ?_⟩
      apply hH
      refine ⟨⟨⟨fun _ ↦ v₀, fun {a b} hab ↦ ?_⟩, fun a b _ ↦ ?_⟩⟩
      · have hab' : a = b := Fintype.card_le_one_iff.mp (by omega) a b
        exact absurd hab' (G.ne_of_adj hab)
      · exact Fintype.card_le_one_iff.mp (by omega) a b
    exact ⟨∅, by simp [SimpleGraph.IsIndepSet], by simp [Fintype.card_eq_zero]⟩
  · obtain ⟨I, -, hIind, hIcard⟩ :=
      exists_isIndepSet_card_ge_of_forall_subset_degree_le H (Fintype.card W - 2)
        (Fintype.card V) univ (by simp) fun T _ hTne ↦ by
          have hT_nonempty : Nonempty T := hTne.to_subtype
          have hHT_free : G.Free (H.induce (T : Set V)) := fun hc ↦
            hH (hc.trans ⟨(SimpleGraph.Embedding.induce (T : Set V)).toCopy⟩)
          obtain ⟨⟨v, hvT⟩, hvdeg⟩ :=
            exists_degree_le_sub_two_of_isAcyclic_of_free (Fintype.card W) hk2 hG rfl hHT_free
          refine ⟨v, hvT, ?_⟩
          have hcard_eq : #(T.filter (H.Adj v)) = (H.induce (T : Set V)).degree ⟨v, hvT⟩ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine card_bij (fun x hx ↦ ⟨x, (mem_filter.mp hx).1⟩)
              (fun x hx ↦ ((H.induce (T : Set V)).mem_neighborFinset ⟨v, hvT⟩ _).mpr
                (mem_filter.mp hx).2)
              (fun _ _ _ _ h ↦ Subtype.mk.inj h)
              (fun y hy ↦ ⟨y.1, mem_filter.mpr ⟨y.2,
                ((H.induce (T : Set V)).mem_neighborFinset ⟨v, hvT⟩ y).mp hy⟩, rfl⟩)
          omega
    rw [card_univ] at hIcard
    have hsub_le : Fintype.card W - 2 + 1 ≤ Fintype.card W := by omega
    exact ⟨I, hIind, hIcard.trans (Nat.mul_le_mul_right _ hsub_le)⟩

/-- **Theorem 3 (`\label{general}`, Part 2, acyclic case)**: for every finite non-complete acyclic
graph `G` (`G ≠ ⊤`) and every `ε > 0`, there exists a `G`-free graph `F` (`F = K₁` if
`|V(G)| = 2` and `F = K₂` if `|V(G)| ≥ 3`) with `f_{F, G}(n) = Ω(n^{1 - ε})` as `n → ∞`. -/
theorem exists_rpow_le_erdosRogers_of_isAcyclic_of_ne_top {W : Type u} [Finite W]
    {G : SimpleGraph W} (hG : G.IsAcyclic) (hne_top : G ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (_ : 0 < t) (F : SimpleGraph (Fin t)) (c : ℝ),
      G.Free F ∧ 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (erdosRogers F G n : ℝ) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hW2 : 2 ≤ Fintype.card W := by
    by_contra! hlt
    apply hne_top
    ext u v
    have huv : u = v := Fintype.card_le_one_iff.mp (by omega) u v
    subst huv
    simp
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rcases (by omega : Fintype.card W = 2 ∨ 3 ≤ Fintype.card W) with hk2 | hk3
  · let F : SimpleGraph (Fin 1) := ⊤
    have hGF : G.Free F := by
      rintro ⟨f⟩
      have hle : Fintype.card W ≤ Fintype.card (Fin 1) := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin] at hle
      omega
    refine ⟨1, by omega, F, 1, hGF, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hno_free : ∀ H : SimpleGraph (Fin n), ¬ G.Free H := by
      intro H hH
      obtain ⟨w₀, w₁, hw₀₁⟩ : ∃ w₀ w₁ : W, w₀ ≠ w₁ := by
        by_contra! hall
        have hle1 : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr hall
        omega
      have hw_univ : (univ : Finset W) = {w₀, w₁} := by
        symm
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_pair hw₀₁, card_univ, hk2]
      have hnot_adj : ¬ G.Adj w₀ w₁ := fun hadj ↦ by
        apply hne_top
        ext a b
        have ha : a = w₀ ∨ a = w₁ := by simpa [hw_univ] using (mem_univ a)
        have hb : b = w₀ ∨ b = w₁ := by simpa [hw_univ] using (mem_univ b)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simp [hw₀₁, hadj]
        · simp [hw₀₁.symm, hadj.symm]
        · simp
      apply hH
      refine ⟨⟨⟨fun w ↦ if w = w₀ then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun {a b} hab ↦ ?_⟩,
        fun a b hEq ↦ ?_⟩⟩
      · have ha : a = w₀ ∨ a = w₁ := by simpa [hw_univ] using (mem_univ a)
        have hb : b = w₀ ∨ b = w₁ := by simpa [hw_univ] using (mem_univ b)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl (G.ne_of_adj hab)
        · exact absurd hab hnot_adj
        · exact absurd hab.symm hnot_adj
        · exact absurd rfl (G.ne_of_adj hab)
      · change (if a = w₀ then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) =
          (if b = w₀ then ⟨0, by omega⟩ else ⟨1, by omega⟩) at hEq
        have ha : a = w₀ ∨ a = w₁ := by simpa [hw_univ] using (mem_univ a)
        have hb : b = w₀ ∨ b = w₁ := by simpa [hw_univ] using (mem_univ b)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · simp only [↓reduceIte, hw₀₁.symm, Fin.mk.injEq] at hEq
          omega
        · simp only [↓reduceIte, hw₀₁.symm, Fin.mk.injEq] at hEq
          omega
        · rfl
    have her_eq : n ≤ erdosRogers F G n := by
      dsimp only [F]
      rw [le_erdosRogers_iff]
      exact ⟨le_refl n, fun H hH ↦ absurd hH (hno_free H)⟩
    have hrpow_le : (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    calc (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) - ε)
        = (n : ℝ) ^ ((1 : ℝ) - ε) := one_mul _
      _ ≤ (n : ℝ) := hrpow_le
      _ ≤ (erdosRogers F G n : ℝ) := by exact_mod_cast her_eq
  · let F : SimpleGraph (Fin 2) := ⊤
    have hGF : G.Free F := by
      rintro ⟨f⟩
      have hle : Fintype.card W ≤ Fintype.card (Fin 2) := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin] at hle
      omega
    set kW : ℕ := Fintype.card W
    have hk_pos : (0 : ℝ) < (kW : ℝ) := by exact_mod_cast (by omega : 0 < kW)
    refine ⟨2, by omega, F, 1 / (kW : ℝ), hGF, by positivity, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have h_inner : ∀ H : SimpleGraph (Fin n), G.Free H →
        ∃ S : Finset (Fin n), n ≤ kW * #S ∧ F.Free (H.induce (S : Set (Fin n))) := by
      intro H hH
      obtain ⟨I, hIind, hIcard⟩ := exists_isIndepSet_card_ge_of_isAcyclic_of_free hG hH
      rw [Fintype.card_fin] at hIcard
      refine ⟨I, hIcard, ?_⟩
      rintro ⟨g⟩
      have hadjH : H.Adj (g 0).1 (g 1).1 := g.toHom.map_adj (by decide : F.Adj 0 1)
      exact hIind (g 0).2 (g 1).2
        (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (g.injective (Subtype.ext h))) hadjH
    have hle_er : n ≤ kW * erdosRogers F G n := by
      dsimp only [F]
      have hex_H : (n < erdosRogers (⊤ : SimpleGraph (Fin 2)) G n + 1) ∨
          ∃ H : SimpleGraph (Fin n), G.Free H ∧
            ∀ S : Finset (Fin n), erdosRogers (⊤ : SimpleGraph (Fin 2)) G n + 1 ≤ #S →
              (⊤ : SimpleGraph (Fin 2)) ⊑ H.induce (S : Set (Fin n)) :=
        erdosRogers_lt_iff.mp (Nat.lt_succ_self _)
      rcases hex_H with hlt_n | ⟨H, hH, hall⟩
      · have hle_n : n ≤ erdosRogers (⊤ : SimpleGraph (Fin 2)) G n := by omega
        calc n = 1 * n := (one_mul n).symm
          _ ≤ kW * erdosRogers (⊤ : SimpleGraph (Fin 2)) G n :=
              Nat.mul_le_mul (by omega) hle_n
      · obtain ⟨S, hScard, hFfree⟩ := h_inner H hH
        have hS_le : #S ≤ erdosRogers (⊤ : SimpleGraph (Fin 2)) G n := by
          by_contra! hgt
          exact hFfree (hall S hgt)
        exact hScard.trans (Nat.mul_le_mul_left kW hS_le)
    have hle_erR : (n : ℝ) / (kW : ℝ) ≤ (erdosRogers F G n : ℝ) := by
      rw [div_le_iff₀ hk_pos, mul_comm]
      have hcast : (n : ℝ) ≤ (kW : ℝ) * (erdosRogers F G n : ℝ) := by exact_mod_cast hle_er
      exact hcast
    have hrpow_le : (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    calc (1 / (kW : ℝ)) * (n : ℝ) ^ ((1 : ℝ) - ε)
        ≤ (1 / (kW : ℝ)) * (n : ℝ) := by gcongr
      _ = (n : ℝ) / (kW : ℝ) := by ring
      _ ≤ (erdosRogers F G n : ℝ) := hle_erR

end AcyclicCase

/-! ### 2. Non-`2`-Connected Graphs $G$: Disjoint $K_r$ Cliques for $r = |V(G)| - 1$ -/

section NotTwoConnectedCase

private lemma isAcyclic_of_card_le_two {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hcard : Fintype.card W ≤ 2) : G.IsAcyclic := by
  intro v w hw
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support, Nat.add_sub_cancel]
  have hle_card : w.support.tail.length ≤ Fintype.card W := hnodup.length_le_card
  omega

private lemma exists_inj_of_nonempty_of_card_le {α β : Type*}
    (A : Finset α) (B : Finset β) (hAne : A.Nonempty) (hcard : #A ≤ #B) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f (A : Set α) := by
  classical
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq hcard
  have hBpos : 0 < #B := (card_pos.mpr hAne).trans_le hcard
  obtain ⟨b₀, _⟩ := card_pos.mp hBpos
  let e : A ≃ B' := Fintype.equivOfCardEq (by simp [hB'card])
  refine ⟨fun a ↦ if ha : a ∈ A then (e ⟨a, ha⟩).1 else b₀, fun a ha ↦ ?_,
    fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_⟩
  · simp only [ha, ↓reduceDIte]
    exact hB'sub (e ⟨a, ha⟩).2
  · rw [mem_coe] at ha₁ ha₂
    simp only [ha₁, ha₂, ↓reduceDIte] at hEq
    exact Subtype.mk.inj (e.injective (Subtype.ext hEq))

private lemma exists_disjoint_clique_subsets {V : Type*} [DecidableEq V]
    (C₁ C₂ : Finset V) (a b : ℕ) (h1 : a ≤ #C₁) (h2 : b ≤ #C₂)
    (hsum : a + b ≤ #(C₁ \ C₂) + #C₂) :
    ∃ S₁ S₂ : Finset V, S₁ ⊆ C₁ ∧ S₂ ⊆ C₂ ∧ Disjoint S₁ S₂ ∧ a ≤ #S₁ ∧ b ≤ #S₂ := by
  rcases le_or_gt a #(C₁ \ C₂) with ha_le | ha_gt
  · refine ⟨C₁ \ C₂, C₂, sdiff_subset, subset_refl _, sdiff_disjoint, ha_le, h2⟩
  · have hneed : a - #(C₁ \ C₂) ≤ #(C₁ ∩ C₂) := by
      have hcard₁ := card_sdiff_add_card_inter C₁ C₂
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hneed
    let S₁ : Finset V := (C₁ \ C₂) ∪ T
    let S₂ : Finset V := C₂ \ T
    have hdisj_T : Disjoint (C₁ \ C₂) T :=
      Disjoint.mono_right (hT_sub.trans inter_subset_right) sdiff_disjoint
    have hS₁_card : #S₁ = a := by
      rw [card_union_of_disjoint hdisj_T, hT_card]
      omega
    have hT_sub_C₂ : T ⊆ C₂ := hT_sub.trans inter_subset_right
    have hS₂_card : #S₂ = #C₂ - (a - #(C₁ \ C₂)) := by
      rw [card_sdiff_of_subset hT_sub_C₂, hT_card]
    refine ⟨S₁, S₂, union_subset sdiff_subset (hT_sub.trans inter_subset_left), sdiff_subset, ?_,
      hS₁_card.ge, by omega⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_union.mp hx₁ with hxs | hxT
    · exact (mem_sdiff.mp hxs).2 (mem_sdiff.mp hx₂).1
    · exact (mem_sdiff.mp hx₂).2 hxT

private lemma exists_partition_of_not_isVertexConnected_two {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hW3 : 3 ≤ Fintype.card W) (hnot2 : ¬ G.IsVertexConnected 2) :
    (∃ A B : Finset W, Disjoint A B ∧ A ∪ B = univ ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨
    (∃ (v₀ : W) (A B : Finset W), v₀ ∉ A ∧ v₀ ∉ B ∧ Disjoint A B ∧
      insert v₀ (A ∪ B) = univ ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := by
  classical
  rw [SimpleGraph.isVertexConnected_two_iff, ENat.card_eq_coe_fintype_card] at hnot2
  have hcard3 : ((3 : ℕ) : ℕ∞) ≤ (Fintype.card W : ℕ∞) := by exact_mod_cast hW3
  have hnot_and : ¬ (G.Connected ∧ ∀ v, ¬ G.IsCutVertex v) := fun ⟨hc, hcut⟩ ↦
    hnot2 ⟨hcard3, hc, hcut⟩
  by_cases hconn : G.Connected
  · push Not at hnot_and
    obtain ⟨v₀, hv₀⟩ := hnot_and hconn
    let W' := {w : W // w ≠ v₀}
    let G' : SimpleGraph W' := G.induce {w : W | w ≠ v₀}
    have hnot_conn' : ¬ G'.Connected := by
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv₀
      obtain ⟨u, w, hu, hw, _, hall⟩ := hv₀
      intro hc'
      obtain ⟨p⟩ := hc'.preconnected ⟨u, hu⟩ ⟨w, hw⟩
      have hv₀_mem : v₀ ∈ (p.map (SimpleGraph.Embedding.induce {x : W | x ≠ v₀}).toHom).support :=
        hall _
      rw [p.support_map, List.mem_map] at hv₀_mem
      obtain ⟨z, -, hz⟩ := hv₀_mem
      exact z.2 hz
    have hW'pos : 0 < Fintype.card W' := by
      have hcard_compl : Fintype.card {w : W // w ∉ ({v₀} : Finset W)} = Fintype.card W - 1 := by
        rw [Fintype.card_subtype_compl]
        simp
      have hW'_eq : Fintype.card W' = Fintype.card W - 1 := by simp [W']
      omega
    let u' : W' := Classical.choice (Fintype.card_pos_iff.mp hW'pos)
    have : Nonempty W' := ⟨u'⟩
    have hex_w' : ∃ w' : W', ¬ G'.Reachable u' w' := by
      by_contra! hall
      exact hnot_conn' ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
    obtain ⟨w', hw'⟩ := hex_w'
    let A' : Finset W' := univ.filter (G'.Reachable u')
    let B' : Finset W' := univ \ A'
    let emb : W' ↪ W := Function.Embedding.subtype _
    let A : Finset W := A'.map emb
    let B : Finset W := B'.map emb
    refine Or.inr ⟨v₀, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hvA
      rcases mem_map.mp hvA with ⟨x, -, hx⟩
      exact x.2 hx
    · intro hvB
      rcases mem_map.mp hvB with ⟨x, -, hx⟩
      exact x.2 hx
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases mem_map.mp hxA with ⟨a', ha', rfl⟩
      rcases mem_map.mp hxB with ⟨b', hb', hEq⟩
      have hab : a' = b' := Subtype.ext hEq.symm
      subst hab
      exact (mem_sdiff.mp hb').2 ha'
    · ext x
      refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
      by_cases hxv₀ : x = v₀
      · exact mem_insert.mpr (Or.inl hxv₀)
      · refine mem_insert.mpr (Or.inr (mem_union.mpr ?_))
        by_cases hreach : G'.Reachable u' ⟨x, hxv₀⟩
        · exact Or.inl (mem_map.mpr ⟨⟨x, hxv₀⟩, mem_filter.mpr ⟨mem_univ _, hreach⟩, rfl⟩)
        · exact Or.inr (mem_map.mpr ⟨⟨x, hxv₀⟩, mem_sdiff.mpr ⟨mem_univ _,
            by simp only [A', mem_filter, mem_univ, true_and]; exact hreach⟩, rfl⟩)
    · exact ⟨u'.1, mem_map.mpr ⟨u', mem_filter.mpr ⟨mem_univ _, Reachable.refl u'⟩, rfl⟩⟩
    · exact ⟨w'.1, mem_map.mpr ⟨w', mem_sdiff.mpr ⟨mem_univ _,
        by simp only [A', mem_filter, mem_univ, true_and]; exact hw'⟩, rfl⟩⟩
    · intro a ha b hb hadj
      rcases mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases mem_map.mp hb with ⟨b', hb', rfl⟩
      have hadj' : G'.Adj a' b' := hadj
      exact (mem_sdiff.mp hb').2
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha').2.trans hadj'.reachable⟩)
  · let u₀ : W := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W))
    have : Nonempty W := ⟨u₀⟩
    have hex_w₀ : ∃ w₀ : W, ¬ G.Reachable u₀ w₀ := by
      by_contra! hall
      exact hconn ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
    obtain ⟨w₀, hw₀⟩ := hex_w₀
    let A : Finset W := univ.filter (G.Reachable u₀)
    let B : Finset W := univ \ A
    refine Or.inl ⟨A, B, disjoint_sdiff, union_sdiff_of_subset (subset_univ A), ?_, ?_, ?_⟩
    · exact ⟨u₀, mem_filter.mpr ⟨mem_univ _, Reachable.refl u₀⟩⟩
    · exact ⟨w₀, mem_sdiff.mpr ⟨mem_univ _,
        by simp only [A, mem_filter, mem_univ, true_and]; exact hw₀⟩⟩
    · intro a ha b hb hadj
      exact (mem_sdiff.mp hb).2
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans hadj.reachable⟩)

private lemma embed_of_disconnected_pair {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    {G : SimpleGraph W} {H : SimpleGraph V}
    {A B : Finset W} (hunion : A ∪ B = univ)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {C₁ C₂ : Finset V} (hC₁_cl : H.IsClique (C₁ : Set V)) (hC₂_cl : H.IsClique (C₂ : Set V))
    (hA_le : #A ≤ #C₁) (hB_le : #B ≤ #C₂) (hsum : #A + #B ≤ #(C₁ \ C₂) + #C₂) :
    G ⊑ H := by
  classical
  obtain ⟨S₁, S₂, hS₁C₁, hS₂C₂, hSdisj, hAS₁, hBS₂⟩ :=
    exists_disjoint_clique_subsets C₁ C₂ #A #B hA_le hB_le hsum
  obtain ⟨fA, hfA_mem, hfA_inj⟩ := exists_inj_of_nonempty_of_card_le A S₁ hAne hAS₁
  obtain ⟨fB, hfB_mem, hfB_inj⟩ := exists_inj_of_nonempty_of_card_le B S₂ hBne hBS₂
  let f : W → V := fun w ↦ if w ∈ A then fA w else fB w
  have hw_memB : ∀ {w : W}, w ∉ A → w ∈ B := fun {w} hwA ↦ by
    have : w ∈ A ∪ B := hunion.symm ▸ mem_univ w
    exact (mem_union.mp this).resolve_left hwA
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hEq
    by_cases h1 : w₁ ∈ A <;> by_cases h2 : w₂ ∈ A
    · simp only [f, h1, h2, ↓reduceIte] at hEq
      exact hfA_inj h1 h2 hEq
    · simp only [f, h1, h2, ↓reduceIte] at hEq
      exact absurd (hEq ▸ hfB_mem w₂ (hw_memB h2))
        (Finset.disjoint_left.mp hSdisj (hfA_mem w₁ h1))
    · simp only [f, h1, h2, ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ hfB_mem w₁ (hw_memB h1))
        (Finset.disjoint_left.mp hSdisj (hfA_mem w₂ h2))
    · simp only [f, h1, h2, ↓reduceIte] at hEq
      exact hfB_inj (hw_memB h1) (hw_memB h2) hEq
  refine ⟨⟨⟨f, fun {w₁ w₂} hadj ↦ ?_⟩, hf_inj⟩⟩
  have hne : f w₁ ≠ f w₂ := hf_inj.ne (G.ne_of_adj hadj)
  by_cases h1 : w₁ ∈ A <;> by_cases h2 : w₂ ∈ A
  · simp only [f, h1, h2, ↓reduceIte] at hne ⊢
    exact hC₁_cl (hS₁C₁ (hfA_mem w₁ h1)) (hS₁C₁ (hfA_mem w₂ h2)) hne
  · exact absurd hadj (hno_edge w₁ h1 w₂ (hw_memB h2))
  · exact absurd hadj.symm (hno_edge w₂ h2 w₁ (hw_memB h1))
  · simp only [f, h1, h2, ↓reduceIte] at hne ⊢
    exact hC₂_cl (hS₂C₂ (hfB_mem w₁ (hw_memB h1))) (hS₂C₂ (hfB_mem w₂ (hw_memB h2))) hne

private lemma embed_of_cutVertex_pair {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    {G : SimpleGraph W} {H : SimpleGraph V}
    {v₀ : W} {A B : Finset W} (hvA : v₀ ∉ A) (hvB : v₀ ∉ B)
    (hdisj : Disjoint A B) (hunion : insert v₀ (A ∪ B) = univ)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {C₁ C₂ : Finset V} {x : V} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂)
    (hC₁_cl : H.IsClique (C₁ : Set V)) (hC₂_cl : H.IsClique (C₂ : Set V))
    (hA_le : #A ≤ #(C₁.erase x)) (hB_le : #B ≤ #(C₂.erase x))
    (hsum : #A + #B ≤ #(C₁.erase x \ C₂.erase x) + #(C₂.erase x)) :
    G ⊑ H := by
  classical
  obtain ⟨S₁, S₂, hS₁D₁, hS₂D₂, hSdisj, hAS₁, hBS₂⟩ :=
    exists_disjoint_clique_subsets (C₁.erase x) (C₂.erase x) #A #B hA_le hB_le hsum
  obtain ⟨fA, hfA_mem, hfA_inj⟩ := exists_inj_of_nonempty_of_card_le A S₁ hAne hAS₁
  obtain ⟨fB, hfB_mem, hfB_inj⟩ := exists_inj_of_nonempty_of_card_le B S₂ hBne hBS₂
  let f : W → V := fun w ↦ if w = v₀ then x else if w ∈ A then fA w else fB w
  have hw_memB : ∀ {w : W}, w ≠ v₀ → w ∉ A → w ∈ B := fun {w} hwv hwA ↦ by
    have : w ∈ insert v₀ (A ∪ B) := hunion.symm ▸ mem_univ w
    rcases mem_insert.mp this with rfl | hAB
    · exact absurd rfl hwv
    · exact (mem_union.mp hAB).resolve_left hwA
  have hf_memC₁ : ∀ {w : W}, w = v₀ ∨ w ∈ A → f w ∈ C₁ := by
    intro w hw
    rcases hw with rfl | hwA
    · simp [f, hx₁]
    · have hwv : w ≠ v₀ := fun h ↦ hvA (h ▸ hwA)
      simp only [f, hwv, hwA, ↓reduceIte]
      exact (mem_erase.mp (hS₁D₁ (hfA_mem w hwA))).2
  have hf_memC₂ : ∀ {w : W}, w = v₀ ∨ w ∈ B → f w ∈ C₂ := by
    intro w hw
    rcases hw with rfl | hwB
    · simp [f, hx₂]
    · have hwv : w ≠ v₀ := fun h ↦ hvB (h ▸ hwB)
      have hwA : w ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h hwB
      simp only [f, hwv, hwA, ↓reduceIte]
      exact (mem_erase.mp (hS₂D₂ (hfB_mem w hwB))).2
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hEq
    by_cases hv1 : w₁ = v₀ <;> by_cases hv2 : w₂ = v₀
    · exact hv1.trans hv2.symm
    · simp only [f, hv1, hv2, ↓reduceIte] at hEq
      split_ifs at hEq with h2A
      · exact absurd hEq.symm (mem_erase.mp (hS₁D₁ (hfA_mem w₂ h2A))).1
      · exact absurd hEq.symm (mem_erase.mp (hS₂D₂ (hfB_mem w₂ (hw_memB hv2 h2A)))).1
    · simp only [f, hv1, hv2, ↓reduceIte] at hEq
      split_ifs at hEq with h1A
      · exact absurd hEq (mem_erase.mp (hS₁D₁ (hfA_mem w₁ h1A))).1
      · exact absurd hEq (mem_erase.mp (hS₂D₂ (hfB_mem w₁ (hw_memB hv1 h1A)))).1
    · simp only [f, hv1, hv2, ↓reduceIte] at hEq
      by_cases h1A : w₁ ∈ A <;> by_cases h2A : w₂ ∈ A
      · simp only [h1A, h2A, ↓reduceIte] at hEq
        exact hfA_inj h1A h2A hEq
      · simp only [h1A, h2A, ↓reduceIte] at hEq
        exact absurd (hEq ▸ hfB_mem w₂ (hw_memB hv2 h2A))
          (Finset.disjoint_left.mp hSdisj (hfA_mem w₁ h1A))
      · simp only [h1A, h2A, ↓reduceIte] at hEq
        exact absurd (hEq.symm ▸ hfB_mem w₁ (hw_memB hv1 h1A))
          (Finset.disjoint_left.mp hSdisj (hfA_mem w₂ h2A))
      · simp only [h1A, h2A, ↓reduceIte] at hEq
        exact hfB_inj (hw_memB hv1 h1A) (hw_memB hv2 h2A) hEq
  refine ⟨⟨⟨f, fun {w₁ w₂} hadj ↦ ?_⟩, hf_inj⟩⟩
  have hne : f w₁ ≠ f w₂ := hf_inj.ne (G.ne_of_adj hadj)
  by_cases hv1 : w₁ = v₀
  · by_cases hv2 : w₂ = v₀
    · exact absurd (hv1.trans hv2.symm) (G.ne_of_adj hadj)
    · by_cases h2A : w₂ ∈ A
      · exact hC₁_cl (hf_memC₁ (Or.inl hv1)) (hf_memC₁ (Or.inr h2A)) hne
      · exact hC₂_cl (hf_memC₂ (Or.inl hv1)) (hf_memC₂ (Or.inr (hw_memB hv2 h2A))) hne
  · by_cases hv2 : w₂ = v₀
    · by_cases h1A : w₁ ∈ A
      · exact hC₁_cl (hf_memC₁ (Or.inr h1A)) (hf_memC₁ (Or.inl hv2)) hne
      · exact hC₂_cl (hf_memC₂ (Or.inr (hw_memB hv1 h1A))) (hf_memC₂ (Or.inl hv2)) hne
    · by_cases h1A : w₁ ∈ A <;> by_cases h2A : w₂ ∈ A
      · exact hC₁_cl (hf_memC₁ (Or.inr h1A)) (hf_memC₁ (Or.inr h2A)) hne
      · exact absurd hadj (hno_edge w₁ h1A w₂ (hw_memB hv2 h2A))
      · exact absurd hadj.symm (hno_edge w₂ h2A w₁ (hw_memB hv1 h1A))
      · exact hC₂_cl (hf_memC₂ (Or.inr (hw_memB hv1 h1A)))
          (hf_memC₂ (Or.inr (hw_memB hv2 h2A))) hne

/-- If `G` is a finite graph that is neither acyclic nor `2`-vertex-connected and `H` is `G`-free,
then any two distinct cliques of `H` of size `r = Fintype.card W - 1` are vertex-disjoint. -/
theorem disjoint_of_isClique_ne_of_not_isVertexConnected_two {W V : Type*} [Fintype W]
    {G : SimpleGraph W} {H : SimpleGraph V}
    (hnot_acyc : ¬ G.IsAcyclic) (hnot2 : ¬ G.IsVertexConnected 2) (hH : G.Free H)
    {C₁ C₂ : Finset V} (hC₁_card : #C₁ = Fintype.card W - 1)
    (hC₂_card : #C₂ = Fintype.card W - 1)
    (hC₁_cl : H.IsClique (C₁ : Set V)) (hC₂_cl : H.IsClique (C₂ : Set V)) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  classical
  have hW3 : 3 ≤ Fintype.card W := by
    by_contra! hlt
    exact hnot_acyc (isAcyclic_of_card_le_two G (by omega))
  set r : ℕ := Fintype.card W - 1
  have hr2 : 2 ≤ r := by omega
  by_contra hnot_disj
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnot_disj
  have hC₁_eq : #C₁ = r := hC₁_card
  have hC₂_eq : #C₂ = r := hC₂_card
  have hsdiff_pos : 1 ≤ #(C₁ \ C₂) := by
    by_contra! h0
    have hsub : C₁ ⊆ C₂ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  rcases exists_partition_of_not_isVertexConnected_two hW3 hnot2 with
    ⟨A, B, hdisj, hunion, hAne, hBne, hno_edge⟩ |
    ⟨v₀, A, B, hvA, hvB, hdisj, hunion, hAne, hBne, hno_edge⟩
  · have hA_pos : 1 ≤ #A := card_pos.mpr hAne
    have hB_pos : 1 ≤ #B := card_pos.mpr hBne
    have hAB_sum : #A + #B = r + 1 := by
      have hcard_u := card_union_of_disjoint hdisj
      rw [hunion, card_univ] at hcard_u
      omega
    exact hH (embed_of_disconnected_pair hunion hAne hBne hno_edge hC₁_cl hC₂_cl
      (by omega) (by omega) (by omega))
  · have hA_pos : 1 ≤ #A := card_pos.mpr hAne
    have hB_pos : 1 ≤ #B := card_pos.mpr hBne
    have hAB_sum : #A + #B = r := by
      have hcard_ins : #(insert v₀ (A ∪ B)) = Fintype.card W := by rw [hunion, card_univ]
      have hv_not_u : v₀ ∉ A ∪ B := fun h ↦ (mem_union.mp h).elim hvA hvB
      rw [card_insert_of_notMem hv_not_u, card_union_of_disjoint hdisj] at hcard_ins
      omega
    have herase₁ : #(C₁.erase x) = r - 1 := by rw [card_erase_of_mem hx₁, hC₁_eq]
    have herase₂ : #(C₂.erase x) = r - 1 := by rw [card_erase_of_mem hx₂, hC₂_eq]
    have hsdiff_erase : #(C₁.erase x \ C₂.erase x) = #(C₁ \ C₂) := by
      congr 1
      ext y
      simp only [mem_sdiff, mem_erase]
      refine ⟨fun ⟨⟨hyne, hy₁⟩, h2⟩ ↦ ⟨hy₁, fun hy₂ ↦ h2 ⟨hyne, hy₂⟩⟩,
        fun ⟨hy₁, hy₂⟩ ↦ ⟨⟨fun hyx ↦ hy₂ (hyx ▸ hx₂), hy₁⟩, fun ⟨_, hy₂'⟩ ↦ hy₂ hy₂'⟩⟩
    exact hH (embed_of_cutVertex_pair hvA hvB hdisj hunion hAne hBne hno_edge
      hx₁ hx₂ hC₁_cl hC₂_cl (by omega) (by omega) (by omega))

/-- **Theorem 3 (`\label{general}`, Part 2, non-`2`-connected case)**: if `G` is a finite graph
that is neither acyclic nor `2`-vertex-connected, then `r = Fintype.card W - 1 ≥ 2`, `F = K_r` is
`G`-free, and `f_{K_r, G}(n) = Ω(n^{1 - ε})` for every `ε > 0`. -/
theorem exists_rpow_le_erdosRogers_of_not_isAcyclic_of_not_isVertexConnected_two {W : Type u}
    [Finite W] {G : SimpleGraph W} (hnot_acyc : ¬ G.IsAcyclic)
    (hnot2 : ¬ G.IsVertexConnected 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (_ : 0 < t) (F : SimpleGraph (Fin t)) (c : ℝ),
      G.Free F ∧ 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (erdosRogers F G n : ℝ) := by
  have : Fintype W := Fintype.ofFinite W
  have hW3 : 3 ≤ Fintype.card W := by
    by_contra! hlt
    exact hnot_acyc (isAcyclic_of_card_le_two G (by omega))
  set r : ℕ := Fintype.card W - 1
  have hr2 : 2 ≤ r := by omega
  have hr_ne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let F : SimpleGraph (Fin r) := ⊤
  have hGF : G.Free F := by
    rintro ⟨f⟩
    have hcard_le : Fintype.card W ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin] at hcard_le
    omega
  refine ⟨r, by omega, F, 1 / 2, hGF, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have h_inner : ∀ H : SimpleGraph (Fin n), G.Free H →
      ∃ S : Finset (Fin n), n ≤ 2 * #S ∧ F.Free (H.induce (S : Set (Fin n))) := by
    intro H hH
    classical
    let cliques : Finset (Finset (Fin n)) :=
      (univ.powersetCard r).filter (fun C ↦ H.IsClique (C : Set (Fin n)))
    have hpw : (cliques : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      have h1 := mem_filter.mp hC₁
      have h2 := mem_filter.mp hC₂
      exact disjoint_of_isClique_ne_of_not_isVertexConnected_two hnot_acyc hnot2 hH
        (mem_powersetCard.mp h1.1).2 (mem_powersetCard.mp h2.1).2 h1.2 h2.2 hne
    have hcliques_mul : #cliques * r ≤ n := by
      calc #cliques * r = ∑ _C ∈ cliques, r := by simp [sum_const]
        _ = ∑ C ∈ cliques, #C := sum_congr rfl fun C hC ↦
            (mem_powersetCard.mp (mem_filter.mp hC).1).2.symm
        _ = #(cliques.biUnion id) := (card_biUnion hpw).symm
        _ ≤ #(univ : Finset (Fin n)) := card_le_card (subset_univ _)
        _ = n := card_fin n
    have hC_pos : ∀ C ∈ cliques, C.Nonempty := fun C hC ↦ by
      rw [← card_pos, (mem_powersetCard.mp (mem_filter.mp hC).1).2]; omega
    let rep : {C // C ∈ cliques} → Fin n := fun x ↦ (hC_pos x.1 x.2).choose
    have hrep_mem : ∀ x : {C // C ∈ cliques}, rep x ∈ x.1 := fun x ↦ (hC_pos x.1 x.2).choose_spec
    let delSet : Finset (Fin n) := cliques.attach.image rep
    let S : Finset (Fin n) := univ \ delSet
    have hdel_le : #delSet ≤ #cliques := card_image_le.trans_eq card_attach
    have hS_card : n - #cliques ≤ #S := by
      rw [card_sdiff_of_subset (subset_univ delSet), card_univ, Fintype.card_fin]
      omega
    have hmul2 : #cliques * 2 ≤ #cliques * r := Nat.mul_le_mul_left _ hr2
    have hn_le2S : n ≤ 2 * #S := by omega
    refine ⟨S, hn_le2S, ?_⟩
    rintro ⟨g⟩
    let C : Finset (Fin n) := univ.image (fun i : Fin r ↦ (g i).1)
    have hC_sub_S : C ⊆ S := by
      intro y hy
      rcases mem_image.mp hy with ⟨i, -, rfl⟩
      exact (g i).2
    have hC_card : #C = r :=
      (card_image_of_injective _ (fun i j h ↦ g.injective (Subtype.ext h))).trans
        (by rw [card_univ, Fintype.card_fin])
    have hC_cl : H.IsClique (C : Set (Fin n)) := by
      intro x hx y hy hxy
      rw [mem_coe] at hx hy
      rcases mem_image.mp hx with ⟨i, -, rfl⟩
      rcases mem_image.mp hy with ⟨j, -, rfl⟩
      have hij : i ≠ j := fun h ↦ hxy (congrArg (fun k ↦ (g k).1) h)
      exact g.toHom.map_adj hij
    have hC_mem : C ∈ cliques :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ C, hC_card⟩, hC_cl⟩
    have hrep_in_del : rep ⟨C, hC_mem⟩ ∈ delSet :=
      mem_image.mpr ⟨⟨C, hC_mem⟩, mem_attach cliques ⟨C, hC_mem⟩, rfl⟩
    have hrep_in_S : rep ⟨C, hC_mem⟩ ∈ S := hC_sub_S (hrep_mem ⟨C, hC_mem⟩)
    exact (mem_sdiff.mp hrep_in_S).2 hrep_in_del
  have hle_er : n ≤ 2 * erdosRogers F G n := by
    dsimp only [F]
    have hex_H : (n < erdosRogers (⊤ : SimpleGraph (Fin r)) G n + 1) ∨
        ∃ H : SimpleGraph (Fin n), G.Free H ∧
          ∀ S : Finset (Fin n), erdosRogers (⊤ : SimpleGraph (Fin r)) G n + 1 ≤ #S →
            (⊤ : SimpleGraph (Fin r)) ⊑ H.induce (S : Set (Fin n)) :=
      (@erdosRogers_lt_iff _ hr_ne _ (⊤ : SimpleGraph (Fin r)) G n
        (erdosRogers (⊤ : SimpleGraph (Fin r)) G n + 1)).mp (Nat.lt_succ_self _)
    rcases hex_H with hlt_n | ⟨H, hH, hall⟩
    · have hle_n : n ≤ erdosRogers (⊤ : SimpleGraph (Fin r)) G n := by omega
      calc n = 1 * n := (one_mul n).symm
        _ ≤ 2 * erdosRogers (⊤ : SimpleGraph (Fin r)) G n := by omega
    · obtain ⟨S, hScard, hFfree⟩ := h_inner H hH
      have hS_le : #S ≤ erdosRogers (⊤ : SimpleGraph (Fin r)) G n := by
        by_contra! hgt
        exact hFfree (hall S hgt)
      exact hScard.trans (Nat.mul_le_mul_left 2 hS_le)
  have hle_erR : (n : ℝ) / 2 ≤ (erdosRogers (⊤ : SimpleGraph (Fin r)) G n : ℝ) := by
    rw [div_le_iff₀ (by norm_num), mul_comm]
    have hcast : (n : ℝ) ≤ (2 : ℝ) * (erdosRogers (⊤ : SimpleGraph (Fin r)) G n : ℝ) := by
      exact_mod_cast hle_er
    exact hcast
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  calc (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) - ε)
      ≤ (1 / 2 : ℝ) * (n : ℝ) := by gcongr
    _ = (n : ℝ) / 2 := by ring
    _ ≤ (erdosRogers (⊤ : SimpleGraph (Fin r)) G n : ℝ) := hle_erR

end NotTwoConnectedCase

end Papers.arxiv_2407_03121

end
