module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14528.DeletionContraction
public import Papers.arxiv_2409_14528.ExamplesAndCircuits

import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Combinatorics.Matroid.TutteEval
import PaperLib.Combinatorics.Matroid.UniformTutte

/-!
# Section 5.2 Concrete Examples: Cycles, Alternating Digraphs, and Spanning Trees

This module formalizes the concrete examples of Section 5.2 (*Flowing colourings*) of Luigi
Caputi, Carlo Collari, and Sabino Di Trani, *Multipath matroids, digraph colourings, and the
Tutte polynomial* (`arXiv:2409.14528v1`, *Discrete Mathematics*, 2026):

- Coherently oriented cycle `C_n`: flowing `k`-colourings coincide with proper `k`-colourings of
  `C_n^{\mathrm{ud}}`, and `k T_{M_{C_n}}(1 - k, 0) = (-1)^{n - 1} χ_{C_n^{\mathrm{ud}}}(k) =
  (-1)^{n - 1} τ_{C_n}(k)` (`cycleGraph_tau_eq_graphColoringCount`, `cycleGraph_tuttePoly_eq_tau`);
- Alternating digraph `A_n`: `τ_{A_n}(k) = k (k - 1)` (`alternatingGraph_tau`), sharp undirected
  chromatic count `χ_{A_n^{\mathrm{ud}}}(k) = k (k - 1)^n`
  (`alternatingGraph_undirected_colorings`), and a counterexample to the off-by-one literal
  exponent `n - 1` (`alternatingGraph_undirected_colorings_literal_counterexample`);
- The 5-vertex, 5-edge digraph of Figure `fig:excolorazioni` (`figExColorazioni`): it admits no
  flowing `k`-colourings for any `k` (`figExColorazioni_tau_zero`), is an MP-digraph of rank `3`
  with Tutte polynomial `x (x + y)^2` (`figExColorazioni_isMPDigraph`, `figExColorazioni_rank`,
  `figExColorazioni_tuttePoly`), and its two directed spanning trees (`figSpanningTreeA`,
  `figSpanningTreeB`) have ranks `3` and `2` and `k (k - 1)^3` and `k (k - 1)^2` flowing
  `k`-colourings respectively (`figSpanningTreeA_spec`, `figSpanningTreeB_spec`).

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

/-! ### 1. Counting Helpers -/

private lemma card_ne_fin (k : ℕ) (a : Fin k) :
    Nat.card {b : Fin k // b ≠ a} = k - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun b : Fin k ↦ b ≠ a) = Finset.univ.erase a := by
    ext b; simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

private lemma card_sigma_const_finite {α : Type*} [Finite α] (f : α → Type*)
    [∀ a, Finite (f a)] (m : ℕ) (hm : ∀ a, Nat.card (f a) = m) :
    Nat.card (Σ a : α, f a) = Nat.card α * m := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (f a) := fun a ↦ Fintype.ofFinite (f a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card, hm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma card_sigma_const_fin (k : ℕ) (f : Fin k → Type*)
    [∀ a, Finite (f a)] (m : ℕ) (hm : ∀ a, Nat.card (f a) = m) :
    Nat.card (Σ a : Fin k, f a) = k * m := by
  rw [card_sigma_const_finite f m hm, Nat.card_fin]

/-! ### 2. Coherently Oriented Cycle `C_n` -/

private lemma cycleGraph_tgt_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (cycleGraph n hn).tgt := by
  intro e₁ e₂ h
  have hval := congrArg Fin.val h
  rw [cycleGraph_tgt, cycleGraph_tgt] at hval
  dsimp only at hval
  apply Fin.ext
  have h1 := e₁.2
  have h2 := e₂.2
  by_cases he1 : e₁.1 + 1 < n <;> by_cases he2 : e₂.1 + 1 < n
  · rw [Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt he2] at hval; omega
  · have h2eq : e₂.1 + 1 = n := by omega
    rw [Nat.mod_eq_of_lt he1, h2eq, Nat.mod_self] at hval; omega
  · have h1eq : e₁.1 + 1 = n := by omega
    rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt he2] at hval; omega
  · omega

/-- Flowing `k`-colourings of the coherently oriented cycle `C_n` (`n ≥ 2`) coincide with proper
`k`-colourings of its underlying undirected graph `C_n^{\mathrm{ud}}`. -/
theorem cycleGraph_tau_eq_graphColoringCount {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (cycleGraph n (by omega)).tau k = graphColoringCount (cycleGraph n (by omega)).toGraph k := by
  let C := cycleGraph n (by omega)
  let eqv : C.FlowingColoring k ≃ GraphProperColoring C.toGraph k :=
    { toFun := fun c ↦
        { toFun := fun v ↦ c.toFun ⟨v.1, by simp [C]⟩
          ne_of_isLink := fun {e u v} h ↦ by
            rw [toGraph_isLink] at h
            rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact c.ne_of_edge e h.1 _ _
            · exact (c.ne_of_edge e h.1 _ _).symm }
      invFun := fun c ↦
        { toFun := fun v ↦ c.toFun ⟨v.1, by simp [C]⟩
          ne_of_edge := fun e he _ _ ↦ by
            have hlink : C.toGraph.IsLink e (C.src e) (C.tgt e) := by
              rw [toGraph_isLink]; exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
            exact c.ne_of_isLink hlink
          eq_src_of_same_tgt := fun e₁ _ e₂ _ ht _ _ ↦ by
            have heq : e₁ = e₂ := cycleGraph_tgt_injective (by omega) ht
            subst heq; rfl
          eq_tgt_of_same_src := fun e₁ _ e₂ _ hs _ _ ↦ by
            have heq : e₁ = e₂ := by
              simpa [C, cycleGraph_src] using hs
            subst heq; rfl }
      left_inv := fun _ ↦ FlowingColoring.ext rfl
      right_inv := fun _ ↦ GraphProperColoring.ext rfl }
  rw [graphColoringCount_def]
  exact Nat.card_congr eqv

private lemma cycleGraph_toGraph_loopless {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n (by omega)).toGraph.Loopless := by
  rw [toGraph_loopless_iff]
  intro e _ hst
  have hval := congrArg Fin.val hst
  rw [cycleGraph_src, cycleGraph_tgt] at hval
  dsimp only at hval
  have he := e.2
  by_cases hlt : e.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : e.1 + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval; omega

private lemma cycleGraph_toGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph n hn).toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨⟨0, by omega⟩, by rw [toGraph_vertexSet, cycleGraph_vertexSet]; exact mem_univ _⟩,
    fun x y _ _ ↦ ?_⟩
  have hreach0 : ∀ m : ℕ, (hm : m < n) →
      (cycleGraph n hn).toGraph.Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Graph.Reachable.refl
        (by rw [toGraph_vertexSet, cycleGraph_vertexSet]; exact mem_univ _)
    | succ m ih =>
      intro hm
      have hstep : (cycleGraph n hn).toGraph.IsLink
          ⟨m, by omega⟩ ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
        rw [toGraph_isLink]
        refine ⟨by rw [cycleGraph_edgeSet]; exact mem_univ _,
          Or.inl ⟨cycleGraph_src n hn _, Fin.ext ?_⟩⟩
        rw [cycleGraph_tgt]; exact Nat.mod_eq_of_lt hm
      exact (ih (by omega)).trans hstep.reachable
  exact (hreach0 x.1 x.2).symm.trans (hreach0 y.1 y.2)

private lemma cycleGraph_toGraph_deleteEdge_isTree {n : ℕ} (hn : 2 ≤ n) (e₀ : Fin n) :
    ((cycleGraph n (by omega)).toGraph.restrict (Set.univ \ {e₀})).IsTree := by
  set G := (cycleGraph n (by omega)).toGraph
  set H := G.restrict (Set.univ \ {e₀})
  have hVH : V(H) = Set.univ := by simp [H, G]
  have hEH : E(H) = Set.univ \ {e₀} := by simp [H, G]
  have hfinV : Finite V(H) := by rw [hVH]; exact Set.finite_univ.to_subtype
  have hfinE : Finite E(H) := by rw [hEH]; exact Set.finite_univ.sdiff.to_subtype
  rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
  refine ⟨?_, ?_⟩
  · rw [Graph.connected_iff_forall_reachable]
    let v₀ : Fin n := ⟨(e₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hstep : ∀ t : ℕ, t < n →
        H.Reachable v₀ ⟨(e₀.1 + 1 + t) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        exact Graph.Reachable.refl (by rw [hVH]; exact mem_univ _)
      | succ t ih =>
        intro ht
        let u : Fin n := ⟨(e₀.1 + 1 + t) % n, Nat.mod_lt _ (by omega)⟩
        let w : Fin n := ⟨(e₀.1 + 1 + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩
        have hu_ne : u ≠ e₀ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only [u] at hval
          have he₀ := e₀.2
          by_cases h1 : e₀.1 + 1 + t < n
          · rw [Nat.mod_eq_of_lt h1] at hval; omega
          · have h2 : e₀.1 + 1 + t - n < n := by omega
            have hmod : (e₀.1 + 1 + t) % n = e₀.1 + 1 + t - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
            rw [hmod] at hval; omega
        have hlink : H.IsLink u u w := by
          rw [Graph.restrict_isLink]
          refine ⟨⟨mem_univ _, hu_ne⟩, ?_⟩
          rw [toGraph_isLink]
          refine ⟨by rw [cycleGraph_edgeSet]; exact mem_univ _,
            Or.inl ⟨cycleGraph_src n (by omega) u, Fin.ext ?_⟩⟩
          rw [cycleGraph_tgt]
          dsimp only [u, w]
          rw [Nat.mod_add_mod, add_assoc]
        exact (ih (by omega)).trans hlink.reachable
    refine ⟨⟨v₀, by rw [hVH]; exact mem_univ _⟩, fun x y _ _ ↦ ?_⟩
    have hreach : ∀ z : Fin n, H.Reachable v₀ z := fun z ↦ by
      let t := (z.1 + n - (e₀.1 + 1) % n) % n
      have ht : t < n := Nat.mod_lt _ (by omega)
      have hlt_mod : (e₀.1 + 1) % n < n := Nat.mod_lt _ (by omega)
      have hz : (⟨(e₀.1 + 1 + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = z := by
        apply Fin.ext; dsimp only [t]
        rw [Nat.add_mod (e₀.1 + 1), Nat.mod_mod, Nat.add_mod_mod,
          Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt z.2]
      exact hz ▸ hstep t ht
    exact (hreach x).symm.trans (hreach y)
  · rw [hVH, hEH, Set.ncard_sdiff (singleton_subset_iff.mpr (mem_univ e₀)),
      Set.ncard_univ, Set.ncard_singleton, Nat.card_fin]
    omega

private lemma cycleGraph_toGraph_cycleMatroid_eq {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n (by omega)).toGraph.cycleMatroid = unif (n - 1) n := by
  set G := (cycleGraph n (by omega)).toGraph
  have hfinV : Finite V(G) := by
    rw [toGraph_vertexSet, cycleGraph_vertexSet]; exact Set.finite_univ.to_subtype
  have hfinE : Finite E(G) := by
    rw [toGraph_edgeSet, cycleGraph_edgeSet]; exact Set.finite_univ.to_subtype
  have hconn : G.Connected := cycleGraph_toGraph_connected (by omega)
  have hcomp : G.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr hconn
  have hrk : G.cycleMatroid.rank = n - 1 := by
    rw [Graph.cycleMatroid_rank_eq, hcomp, toGraph_vertexSet, cycleGraph_vertexSet,
      Set.ncard_univ, Nat.card_fin]
  refine Matroid.ext_indep (by simp [G]) fun I _ ↦ ?_
  rw [ex_uniformMatroid_indep]
  constructor
  · intro hI
    have hle : I.encard ≤ G.cycleMatroid.eRank := hI.encard_le_eRank
    have hfinI : I.Finite := Set.toFinite I
    rw [← hfinI.cast_ncard_eq, ← Matroid.cast_rank_eq, hrk, Nat.cast_le] at hle
    exact hle
  · intro hle
    have hne : I ≠ Set.univ := fun hEq ↦ by
      rw [hEq, Set.ncard_univ, Nat.card_fin] at hle; omega
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin n, e₀ ∉ I := by
      by_contra hall; push Not at hall
      exact hne (Set.eq_univ_of_forall hall)
    have htree : (G.restrict (Set.univ \ {e₀})).IsTree :=
      cycleGraph_toGraph_deleteEdge_isTree hn e₀
    have hind : G.cycleMatroid.Indep (Set.univ \ {e₀}) := by
      rw [Graph.cycleMatroid_indep_iff]
      exact ⟨by simp [G], htree.isForest⟩
    exact hind.subset fun x hx ↦ ⟨mem_univ _, fun hxe ↦ he₀ (hxe ▸ hx)⟩

/-- Tutte polynomial chromatic evaluation on the coherently oriented cycle `C_n` (`n ≥ 2`):
`k T_{M_{C_n}}(1 - k, 0) = (-1)^{n - 1} χ_{C_n^{\mathrm{ud}}}(k) = (-1)^{n - 1} τ_{C_n}(k)`. -/
theorem cycleGraph_tuttePoly_eq_tau {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ hMP : (cycleGraph n (by omega)).IsMPDigraph,
      (k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0]
          ((cycleGraph n (by omega)).multipathMatroid hMP).tuttePoly =
        (-1 : ℤ) ^ (n - 1) * (graphColoringCount (cycleGraph n (by omega)).toGraph k : ℤ) ∧
      (-1 : ℤ) ^ (n - 1) * (graphColoringCount (cycleGraph n (by omega)).toGraph k : ℤ) =
        (-1 : ℤ) ^ (n - 1) * ((cycleGraph n (by omega)).tau k : ℤ) := by
  let C := cycleGraph n (by omega)
  have hMP : C.IsMPDigraph := (thm_boom C).mp ⟨unif (n - 1) n, ex_cycle_matroid n (by omega)⟩
  have hM_eq : C.multipathMatroid hMP = unif (n - 1) n :=
    (multipathMatroid_eq hMP (ex_cycle_matroid n (by omega)).1
      (ex_cycle_matroid n (by omega)).2).symm
  have hG_eq : C.toGraph.cycleMatroid = C.multipathMatroid hMP := by
    rw [hM_eq]; exact cycleGraph_toGraph_cycleMatroid_eq hn
  have hfinV : Finite V(C.toGraph) := by
    rw [toGraph_vertexSet, cycleGraph_vertexSet]; exact Set.finite_univ.to_subtype
  have hfinE : Finite E(C.toGraph) := by
    rw [toGraph_edgeSet, cycleGraph_edgeSet]; exact Set.finite_univ.to_subtype
  have hcomp : C.toGraph.componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr (cycleGraph_toGraph_connected (by omega))
  have hrk : C.toGraph.cycleMatroid.rank = n - 1 := by
    rw [Graph.cycleMatroid_rank_eq, hcomp, toGraph_vertexSet, cycleGraph_vertexSet,
      Set.ncard_univ, Nat.card_fin]
  have hT := thm_tuttePoly_colourings C.toGraph (cycleGraph_toGraph_loopless hn) k
  rw [hcomp, pow_one, hrk, hG_eq] at hT
  exact ⟨hMP, hT, by rw [cycleGraph_tau_eq_graphColoringCount hn k]⟩

/-! ### 3. Alternating Digraph `A_n` and Undirected Chromatic Counterexample -/

/-- For every `n ≥ 1` and `k : ℕ`, the alternating linear digraph `A_n` has `k (k - 1)` flowing
`k`-colourings. -/
theorem alternatingGraph_tau {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (alternatingGraph n).tau k = k * (k - 1) := by
  let A := alternatingGraph n
  have hmemV : ∀ v : Fin (n + 1), v ∈ A.vertexSet := fun v ↦ by simp [A]
  have hmemE : ∀ e : Fin n, e ∈ A.edgeSet := fun e ↦ by simp [A]
  have hpar_eq : ∀ (c : A.FlowingColoring k) (m : ℕ) (hm : m < n + 1),
      c.toFun ⟨⟨m, hm⟩, hmemV _⟩ =
        if m % 2 = 0 then c.toFun ⟨⟨0, by omega⟩, hmemV _⟩
        else c.toFun ⟨⟨1, by omega⟩, hmemV _⟩ := by
    intro c m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      match m with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        let e₁ : Fin n := ⟨m, by omega⟩
        let e₂ : Fin n := ⟨m + 1, by omega⟩
        have hstep : c.toFun ⟨⟨m + 2, hm⟩, hmemV _⟩ =
            c.toFun ⟨⟨m, by omega⟩, hmemV _⟩ := by
          by_cases hm_ev : m % 2 = 0
          · have hm1_ne : (m + 1) % 2 ≠ 0 := by omega
            have ht : A.tgt e₁ = A.tgt e₂ := by
              rw [alternatingGraph_tgt, alternatingGraph_tgt]
              ext; simp only [e₁, e₂, hm_ev, hm1_ne, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
            have hsrc := c.eq_src_of_same_tgt e₁ (hmemE _) e₂ (hmemE _) ht
              (hmemV _) (hmemV _)
            have hs1 : A.src e₁ = ⟨m, by omega⟩ := by
              rw [alternatingGraph_src]; ext
              simp only [e₁, hm_ev, ↓reduceIte, Fin.val_castSucc]
            have hs2 : A.src e₂ = ⟨m + 2, hm⟩ := by
              rw [alternatingGraph_src]; ext
              simp only [e₂, hm1_ne, ↓reduceIte, Fin.val_succ]
            have h1 : (⟨A.src e₁, hmemV _⟩ : A.vertexSet) = ⟨⟨m, by omega⟩, hmemV _⟩ :=
              Subtype.ext hs1
            have h2 : (⟨A.src e₂, hmemV _⟩ : A.vertexSet) = ⟨⟨m + 2, hm⟩, hmemV _⟩ :=
              Subtype.ext hs2
            rw [h1, h2] at hsrc
            exact hsrc.symm
          · have hm1_ev : (m + 1) % 2 = 0 := by omega
            have hs : A.src e₁ = A.src e₂ := by
              rw [alternatingGraph_src, alternatingGraph_src]
              ext; simp only [e₁, e₂, hm_ev, hm1_ev, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
            have htgt := c.eq_tgt_of_same_src e₁ (hmemE _) e₂ (hmemE _) hs
              (hmemV _) (hmemV _)
            have ht1 : A.tgt e₁ = ⟨m, by omega⟩ := by
              rw [alternatingGraph_tgt]; ext
              simp only [e₁, hm_ev, ↓reduceIte, Fin.val_castSucc]
            have ht2 : A.tgt e₂ = ⟨m + 2, hm⟩ := by
              rw [alternatingGraph_tgt]; ext
              simp only [e₂, hm1_ev, ↓reduceIte, Fin.val_succ]
            have h1 : (⟨A.tgt e₁, hmemV _⟩ : A.vertexSet) = ⟨⟨m, by omega⟩, hmemV _⟩ :=
              Subtype.ext ht1
            have h2 : (⟨A.tgt e₂, hmemV _⟩ : A.vertexSet) = ⟨⟨m + 2, hm⟩, hmemV _⟩ :=
              Subtype.ext ht2
            rw [h1, h2] at htgt
            exact htgt.symm
        rw [hstep, ih m (by omega) (by omega)]
        simp
  let eqv : A.FlowingColoring k ≃ Σ a : Fin k, {b : Fin k // b ≠ a} :=
    { toFun := fun c ↦
        ⟨c.toFun ⟨⟨0, by omega⟩, hmemV _⟩,
          ⟨c.toFun ⟨⟨1, by omega⟩, hmemV _⟩, by
            have hne := c.ne_of_edge ⟨0, by omega⟩ (hmemE _) (hmemV _) (hmemV _)
            have hs0 : A.src ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
              rw [alternatingGraph_src]; ext; simp
            have ht0 : A.tgt ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
              rw [alternatingGraph_tgt]; ext; simp
            have h1 : (⟨A.src ⟨0, by omega⟩, hmemV _⟩ : A.vertexSet) =
                ⟨⟨0, by omega⟩, hmemV _⟩ := Subtype.ext hs0
            have h2 : (⟨A.tgt ⟨0, by omega⟩, hmemV _⟩ : A.vertexSet) =
                ⟨⟨1, by omega⟩, hmemV _⟩ := Subtype.ext ht0
            rw [h1, h2] at hne
            exact hne.symm⟩⟩
      invFun := fun ⟨a, b⟩ ↦
        { toFun := fun v ↦ if v.1.1 % 2 = 0 then a else b.1
          ne_of_edge := fun e _ _ _ ↦ by
            simp only [A, alternatingGraph_src, alternatingGraph_tgt]
            by_cases he : e.1 % 2 = 0 <;> simp [he, b.2.symm] <;> omega
          eq_src_of_same_tgt := fun e₁ _ e₂ _ ht _ _ ↦ by
            have htval := congrArg Fin.val ht
            simp only [A, alternatingGraph_src, alternatingGraph_tgt] at htval ⊢
            split_ifs at htval ⊢ <;> simp_all <;> omega
          eq_tgt_of_same_src := fun e₁ _ e₂ _ hs _ _ ↦ by
            have hsval := congrArg Fin.val hs
            simp only [A, alternatingGraph_src, alternatingGraph_tgt] at hsval ⊢
            split_ifs at hsval ⊢ <;> simp_all <;> omega }
      left_inv := fun c ↦ by
        apply FlowingColoring.ext
        funext v
        exact (hpar_eq c v.1.1 v.1.2).symm
      right_inv := fun ⟨a, b⟩ ↦ by
        ext <;> simp }
  exact (Nat.card_congr eqv).trans (card_sigma_const_fin k _ (k - 1) (card_ne_fin k))

private lemma card_pathColoring (n k : ℕ) :
    Nat.card {f : Fin (n + 1) → Fin k // ∀ i : Fin n, f i.castSucc ≠ f i.succ} =
      k * (k - 1) ^ n := by
  induction n with
  | zero =>
    let eqv : {f : Fin 1 → Fin k // ∀ i : Fin 0, f i.castSucc ≠ f i.succ} ≃ Fin k :=
      { toFun := fun f ↦ f.1 0
        invFun := fun a ↦ ⟨fun _ ↦ a, fun i ↦ Fin.elim0 i⟩
        left_inv := fun f ↦ Subtype.ext (funext fun j ↦ by fin_cases j; rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_fin, pow_zero, mul_one]
  | succ n ih =>
    let P (m : ℕ) := {f : Fin (m + 1) → Fin k // ∀ i : Fin m, f i.castSucc ≠ f i.succ}
    let eqv : P (n + 1) ≃ Σ g : P n, {c : Fin k // c ≠ g.1 (Fin.last n)} :=
      { toFun := fun f ↦
          ⟨⟨fun j ↦ f.1 j.castSucc, fun i ↦ f.2 i.castSucc⟩,
            ⟨f.1 (Fin.last (n + 1)), fun h ↦ by
              have hne := f.2 (Fin.last n)
              exact hne h.symm⟩⟩
        invFun := fun ⟨g, c⟩ ↦
          ⟨Fin.lastCases c.1 g.1, fun i ↦ by
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last]
              exact c.2.symm
            · simp only [Fin.lastCases_castSucc, Fin.succ_castSucc]
              exact g.2 j⟩
        left_inv := fun f ↦ by
          apply Subtype.ext
          funext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp
          · simp
        right_inv := fun ⟨g, c⟩ ↦ by
          refine Sigma.ext (Subtype.ext (funext fun j ↦ by simp)) ?_
          exact (Subtype.heq_iff_coe_eq fun x ↦ by simp).mpr (by simp) }
    have hfin : Finite (P n) := Subtype.finite
    rw [Nat.card_congr eqv, card_sigma_const_finite _ (k - 1) (fun g ↦ card_ne_fin k _), ih,
      pow_succ, mul_assoc]

/-- Sharp undirected chromatic count for the alternating digraph `A_n` (a tree on `n + 1` vertices
and `n` edges): `χ_{A_n^{\mathrm{ud}}}(k) = k (k - 1)^n`. -/
theorem alternatingGraph_undirected_colorings (n k : ℕ) :
    graphColoringCount (alternatingGraph n).toGraph k = k * (k - 1) ^ n := by
  let A := alternatingGraph n
  let eqv : GraphProperColoring A.toGraph k ≃
      {f : Fin (n + 1) → Fin k // ∀ i : Fin n, f i.castSucc ≠ f i.succ} :=
    { toFun := fun c ↦
        ⟨fun v ↦
          c.toFun ⟨v, by rw [toGraph_vertexSet, alternatingGraph_vertexSet]; exact mem_univ _⟩,
          fun i ↦ by
            have hlink : A.toGraph.IsLink i i.castSucc i.succ := by
              rw [toGraph_isLink, alternatingGraph_edgeSet, alternatingGraph_src,
                alternatingGraph_tgt]
              refine ⟨mem_univ _, ?_⟩
              split_ifs
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            exact c.ne_of_isLink hlink⟩
      invFun := fun f ↦
        { toFun := fun v ↦ f.1 v.1
          ne_of_isLink := fun {i u v} h ↦ by
            rw [toGraph_isLink, alternatingGraph_src, alternatingGraph_tgt] at h
            rcases h.2 with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · split_ifs at hs ht
              · subst hs ht; exact f.2 i
              · subst hs ht; exact (f.2 i).symm
            · split_ifs at hs ht
              · subst hs ht; exact (f.2 i).symm
              · subst hs ht; exact f.2 i }
      left_inv := fun _ ↦ GraphProperColoring.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [graphColoringCount_def, Nat.card_congr eqv, card_pathColoring]

/-- Counterexample to the literal formula `χ_{A_n^{\mathrm{ud}}}(k) = k (k - 1)^{n - 1}`
(an off-by-one exponent error for `A_n`, which has `n + 1` vertices and `n` edges): for `n = 1`
and `k = 3`, `χ_{A_1^{\mathrm{ud}}}(3) = 6 ≠ 3 = 3 * (3 - 1)^{1 - 1}`. -/
theorem alternatingGraph_undirected_colorings_literal_counterexample :
    graphColoringCount (alternatingGraph 1).toGraph 3 ≠ 3 * (3 - 1) ^ (1 - 1) := by
  rw [alternatingGraph_undirected_colorings]
  norm_num

/-! ### 4. Figure `fig:excolorazioni` and Spanning-Tree Example (`fig:spanning tree`) -/

/-- The 5-vertex, 5-edge digraph of Figure `fig:excolorazioni` (`a1 = 0, a2 = 1, b1 = 2, b2 = 3,
c2 = 4`; edges `0 : 0 → 1`, `1 : 2 → 3`, `2 : 3 → 4`, `3 : 2 → 0`, `4 : 1 → 4`). -/
def figExColorazioni : MPDigraph (Fin 5) (Fin 5) where
  toMultigraph :=
    { src := fun e ↦ match e with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 1
      tgt := fun e ↦ match e with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 4 }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by
    intro e₁ e₂ _ _ hs ht _
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all

@[simp] theorem figExColorazioni_vertexSet : figExColorazioni.vertexSet = Set.univ := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_edgeSet : figExColorazioni.edgeSet = Set.univ := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_src_zero : figExColorazioni.src 0 = 0 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_tgt_zero : figExColorazioni.tgt 0 = 1 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_src_one : figExColorazioni.src 1 = 2 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_tgt_one : figExColorazioni.tgt 1 = 3 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_src_two : figExColorazioni.src 2 = 3 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_tgt_two : figExColorazioni.tgt 2 = 4 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_src_three : figExColorazioni.src 3 = 2 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_tgt_three : figExColorazioni.tgt 3 = 0 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_src_four : figExColorazioni.src 4 = 1 := by
  dsimp only [figExColorazioni]

@[simp] theorem figExColorazioni_tgt_four : figExColorazioni.tgt 4 = 4 := by
  dsimp only [figExColorazioni]

/-- The digraph of Figure `fig:excolorazioni` admits no flowing `k`-colouring for any `k : ℕ`. -/
theorem figExColorazioni_tau_zero (k : ℕ) : figExColorazioni.tau k = 0 := by
  have hempty : IsEmpty (figExColorazioni.FlowingColoring k) := by
    refine ⟨fun c ↦ ?_⟩
    have h30 : c.toFun ⟨3, mem_univ _⟩ = c.toFun ⟨0, mem_univ _⟩ :=
      c.eq_tgt_of_same_src 1 (mem_univ _) 3 (mem_univ _) rfl (mem_univ _) (mem_univ _)
    have h31 : c.toFun ⟨3, mem_univ _⟩ = c.toFun ⟨1, mem_univ _⟩ :=
      c.eq_src_of_same_tgt 2 (mem_univ _) 4 (mem_univ _) rfl (mem_univ _) (mem_univ _)
    exact c.ne_of_edge 0 (mem_univ _) (mem_univ _) (mem_univ _) (h30.symm.trans h31)
  exact Nat.card_of_isEmpty

private def figExColorazioniHeight : Fin 5 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 1
  | 4 => 3

private lemma figExColorazioni_height_lt (e : Fin 5) :
    figExColorazioniHeight (figExColorazioni.src e) <
      figExColorazioniHeight (figExColorazioni.tgt e) := by
  fin_cases e <;> decide

private lemma figExColorazioni_isMultipathSet_iff (I : Set (Fin 5)) :
    figExColorazioni.IsMultipathSet I ↔ ¬ ((1 : Fin 5) ∈ I ∧ (3 : Fin 5) ∈ I) ∧
      ¬ ((2 : Fin 5) ∈ I ∧ (4 : Fin 5) ∈ I) := by
  constructor
  · intro ⟨_, hmp⟩
    constructor
    · rintro ⟨h1, h3⟩
      have hout := (hmp.2.1 2 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).1
      have h13 : (1 : Fin 5) = 3 := (outdeg_le_one_iff _ _).mp hout
        1 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h1⟩)
        3 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h3⟩)
        (by rw [restrictEdges_src, figExColorazioni_src_one])
        (by rw [restrictEdges_src, figExColorazioni_src_three])
      exact absurd h13 (by decide)
    · rintro ⟨h2, h4⟩
      have hin := (hmp.2.1 4 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).2
      have h24 : (2 : Fin 5) = 4 := (indeg_le_one_iff _ _).mp hin
        2 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h2⟩)
        4 (by rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, h4⟩)
        (by rw [restrictEdges_tgt, figExColorazioni_tgt_two])
        (by rw [restrictEdges_tgt, figExColorazioni_tgt_four])
      exact absurd h24 (by decide)
  · rintro ⟨h13, h24⟩
    refine ⟨subset_univ I, ?_, ?_, ?_⟩
    · intro e _ hst
      rw [restrictEdges_src, restrictEdges_tgt] at hst
      have hlt := figExColorazioni_height_lt e
      rw [hst] at hlt
      exact lt_irrefl _ hlt
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at he₁ he₂
        rw [restrictEdges_src] at hs₁ hs₂
        have hs : figExColorazioni.src e₁ = figExColorazioni.src e₂ := hs₁.trans hs₂.symm
        have he1 : e₁ ∈ I := he₁.2
        have he2 : e₂ ∈ I := he₂.2
        clear hs₁ hs₂ he₁ he₂
        fin_cases e₁ <;> fin_cases e₂ <;> simp_all
      · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
        rw [restrictEdges_edgeSet] at he₁ he₂
        rw [restrictEdges_tgt] at ht₁ ht₂
        have ht : figExColorazioni.tgt e₁ = figExColorazioni.tgt e₂ := ht₁.trans ht₂.symm
        have he1 : e₁ ∈ I := he₁.2
        have he2 : e₂ ∈ I := he₂.2
        clear ht₁ ht₂ he₁ he₂
        fin_cases e₁ <;> fin_cases e₂ <;> simp_all
    · intro C hC hCcyc
      classical
      have hex : ∃ m, ∃ v ∈ C.vertexSet, figExColorazioniHeight v = m := by
        obtain ⟨v, hv⟩ := hCcyc.1; exact ⟨figExColorazioniHeight v, v, hv, rfl⟩
      obtain ⟨v, hv, hvm⟩ := Nat.find_spec hex
      have hin : 0 < C.indeg v := by rw [(hCcyc.2.2 v hv).2]; exact Nat.zero_lt_one
      obtain ⟨e, he, hte⟩ := (C.indeg_pos_iff v).mp hin
      have ⟨hs, ht⟩ := hC.2.2 e he
      rw [restrictEdges_src] at hs
      rw [restrictEdges_tgt] at ht
      have hlt : figExColorazioniHeight (C.src e) < Nat.find hex := by
        rw [← hvm, ← hte, hs, ht]
        exact figExColorazioni_height_lt e
      exact Nat.find_min hex hlt ⟨C.src e, C.src_mem he, rfl⟩

private lemma pair_inter_encard_le_one_iff {α : Type*} {a b : α} (hab : a ≠ b) (I : Set α) :
    (I ∩ ({a, b} : Set α)).encard ≤ 1 ↔ ¬ (a ∈ I ∧ b ∈ I) := by
  constructor
  · rintro hle ⟨ha, hb⟩
    have hsub : ({a, b} : Set α) ⊆ I ∩ {a, b} := by
      rintro x (rfl | rfl)
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hb, Or.inr rfl⟩
    have h2 : (2 : ℕ∞) ≤ 1 :=
      (Set.encard_pair hab).symm.le.trans ((Set.encard_le_encard hsub).trans hle)
    exact absurd h2 (by decide)
  · intro hnot
    by_cases ha : a ∈ I
    · have hb : b ∉ I := fun hb ↦ hnot ⟨ha, hb⟩
      have hsub : I ∩ {a, b} ⊆ {a} := by
        rintro x ⟨hx, rfl | rfl⟩
        · exact rfl
        · exact absurd hx hb
      exact (Set.encard_le_encard hsub).trans (Set.encard_singleton a).le
    · have hsub : I ∩ {a, b} ⊆ {b} := by
        rintro x ⟨hx, rfl | rfl⟩
        · exact absurd hx ha
        · exact rfl
      exact (Set.encard_le_encard hsub).trans (Set.encard_singleton b).le

private lemma figExColorazioni_disj2 :
    Disjoint (Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).E
      (Matroid.unifOn ({2, 4} : Set (Fin 5)) 1).E := by
  rw [Matroid.unifOn_ground, Matroid.unifOn_ground, Set.disjoint_left]
  intro x hx1 hx2; fin_cases x <;> simp_all

private lemma figExColorazioni_disj1 :
    Disjoint (Matroid.unifOn ({0} : Set (Fin 5)) 1).E
      ((Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).disjointSum
        (Matroid.unifOn ({2, 4} : Set (Fin 5)) 1) figExColorazioni_disj2).E := by
  rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.unifOn_ground,
    Matroid.unifOn_ground, Set.disjoint_left]
  intro x hx1 hx2; fin_cases x <;> simp_all

private def figExColorazioniMatroid : Matroid (Fin 5) :=
  (Matroid.unifOn ({0} : Set (Fin 5)) 1).disjointSum
    ((Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).disjointSum
      (Matroid.unifOn ({2, 4} : Set (Fin 5)) 1) figExColorazioni_disj2)
    figExColorazioni_disj1

private lemma figExColorazioniMatroid_ground :
    figExColorazioniMatroid.E = figExColorazioni.edgeSet := by
  simp only [figExColorazioniMatroid, Matroid.disjointSum_ground_eq, Matroid.unifOn_ground,
    figExColorazioni_edgeSet]
  ext x; fin_cases x <;> simp

private lemma figExColorazioniMatroid_indep_iff (I : Set (Fin 5)) :
    figExColorazioniMatroid.Indep I ↔ figExColorazioni.IsMultipathSet I := by
  rw [figExColorazioni_isMultipathSet_iff]
  simp only [figExColorazioniMatroid, Matroid.disjointSum_indep_iff, Matroid.disjointSum_ground_eq,
    Matroid.unifOn_ground, Matroid.unifOn_indep_iff, Nat.cast_one]
  have h0 : (I ∩ ({0} : Set (Fin 5))).encard ≤ 1 :=
    (Set.encard_le_encard inter_subset_right).trans (Set.encard_singleton (0 : Fin 5)).le
  have h13 : (I ∩ ({1, 3} ∪ {2, 4}) ∩ ({1, 3} : Set (Fin 5))) = I ∩ {1, 3} := by
    ext x; simp only [mem_inter_iff, mem_union]; tauto
  have h24 : (I ∩ ({1, 3} ∪ {2, 4}) ∩ ({2, 4} : Set (Fin 5))) = I ∩ {2, 4} := by
    ext x; simp only [mem_inter_iff, mem_union]; tauto
  have huniv : I ⊆ {0} ∪ ({1, 3} ∪ {2, 4}) := fun x _ ↦ by fin_cases x <;> simp
  rw [h13, h24, pair_inter_encard_le_one_iff (by decide : (1 : Fin 5) ≠ 3),
    pair_inter_encard_le_one_iff (by decide : (2 : Fin 5) ≠ 4)]
  simp only [inter_subset_right, h0, huniv, true_and, and_true]

/-- The digraph of Figure `fig:excolorazioni` is an MP-digraph. -/
theorem figExColorazioni_isMPDigraph : figExColorazioni.IsMPDigraph :=
  (thm_boom figExColorazioni).mp
    ⟨figExColorazioniMatroid, figExColorazioniMatroid_ground, figExColorazioniMatroid_indep_iff⟩

/-- The multipath matroid of `figExColorazioni` has rank `3`. -/
theorem figExColorazioni_rank :
    (figExColorazioni.multipathMatroid figExColorazioni_isMPDigraph).rank = 3 := by
  let M := figExColorazioni.multipathMatroid figExColorazioni_isMPDigraph
  have hbase : M.IsBase ({0, 1, 2} : Set (Fin 5)) := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨?_, fun I hI hsub ↦ ?_⟩
    · rw [multipathMatroid_indep_iff, figExColorazioni_isMultipathSet_iff]
      decide
    · rw [multipathMatroid_indep_iff, figExColorazioni_isMultipathSet_iff] at hI
      intro x hx
      fin_cases x
      · simp
      · simp
      · simp
      · exact False.elim (hI.1 ⟨hsub (by simp), hx⟩)
      · exact False.elim (hI.2 ⟨hsub (by simp), hx⟩)
  have hcard : ({0, 1, 2} : Set (Fin 5)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_pair (by decide)]
    rfl
  rw [Matroid.rank_def, ← hbase.encard_eq_eRank, hcard]
  rfl

/-- The Tutte polynomial of `M(figExColorazioni)` is `x (x + y)^2`. -/
theorem figExColorazioni_tuttePoly :
    (figExColorazioni.multipathMatroid figExColorazioni_isMPDigraph).tuttePoly =
      MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 := by
  have hEq : figExColorazioni.multipathMatroid figExColorazioni_isMPDigraph =
      figExColorazioniMatroid :=
    (multipathMatroid_eq figExColorazioni_isMPDigraph figExColorazioniMatroid_ground
      figExColorazioniMatroid_indep_iff).symm
  have hF0 : (Matroid.unifOn ({0} : Set (Fin 5)) 1).Finite := by
    rw [Matroid.finite_iff, Matroid.unifOn_ground]; exact Set.toFinite _
  have hF13 : (Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).Finite := by
    rw [Matroid.finite_iff, Matroid.unifOn_ground]; exact Set.toFinite _
  have hF24 : (Matroid.unifOn ({2, 4} : Set (Fin 5)) 1).Finite := by
    rw [Matroid.finite_iff, Matroid.unifOn_ground]; exact Set.toFinite _
  have hT0 : (Matroid.unifOn ({0} : Set (Fin 5)) 1).tuttePoly = MvPolynomial.X 0 := by
    have hiso := Matroid.unifOn_isIso_unif (Set.toFinite ({0} : Set (Fin 5))) 1
    rw [Set.ncard_singleton] at hiso
    obtain ⟨e⟩ := hiso
    rw [e.tuttePoly_eq, Matroid.unif_self_tuttePoly, pow_one]
  have hT12 : (unif 1 2).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [Matroid.unif_tuttePoly_eq (by omega) (by omega)]
    simp
  have hT13 : (Matroid.unifOn ({1, 3} : Set (Fin 5)) 1).tuttePoly =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
    have hiso := Matroid.unifOn_isIso_unif (Set.toFinite ({1, 3} : Set (Fin 5))) 1
    rw [Set.ncard_pair (by decide : (1 : Fin 5) ≠ 3)] at hiso
    obtain ⟨e⟩ := hiso
    rw [e.tuttePoly_eq, hT12]
  have hT24 : (Matroid.unifOn ({2, 4} : Set (Fin 5)) 1).tuttePoly =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
    have hiso := Matroid.unifOn_isIso_unif (Set.toFinite ({2, 4} : Set (Fin 5))) 1
    rw [Set.ncard_pair (by decide : (2 : Fin 5) ≠ 4)] at hiso
    obtain ⟨e⟩ := hiso
    rw [e.tuttePoly_eq, hT12]
  rw [hEq, figExColorazioniMatroid, prop_disjointSum_tuttePoly, prop_disjointSum_tuttePoly,
    hT0, hT13, hT24]
  ring

/-- The maximal-rank directed spanning tree of Figure `fig:spanningtreeA` (deleting edge `4`). -/
def figSpanningTreeA : MPDigraph (Fin 5) (Fin 5) :=
  figExColorazioni.delEdge 4

/-- The non-maximal-rank directed spanning tree of Figure `fig:spanningtreeB`
(deleting edge `0`). -/
def figSpanningTreeB : MPDigraph (Fin 5) (Fin 5) :=
  figExColorazioni.delEdge 0

/-- Specification of Figure `fig:spanningtreeA`: `figSpanningTreeA` is a spanning tree of
`figExColorazioni`, is an MP-digraph of maximal rank `3`, and has `k (k - 1)^3` flowing
`k`-colourings. -/
theorem figSpanningTreeA_spec (k : ℕ) :
    figSpanningTreeA.IsSpanningSubgraph figExColorazioni ∧
      figSpanningTreeA.IsTree ∧
      (∃ hA : figSpanningTreeA.IsMPDigraph, (figSpanningTreeA.multipathMatroid hA).rank = 3) ∧
      figSpanningTreeA.tau k = k * (k - 1) ^ 3 := by
  have hspan : figSpanningTreeA.IsSpanningSubgraph figExColorazioni :=
    ⟨⟨by simp [figSpanningTreeA], by simp [figSpanningTreeA],
      fun _ _ ↦ by simp [figSpanningTreeA]⟩, by simp [figSpanningTreeA]⟩
  have htree : figSpanningTreeA.IsTree := by
    rw [isTree_def]
    have hV : V(figSpanningTreeA.toGraph) = Set.univ := by simp [figSpanningTreeA]
    have hE : E(figSpanningTreeA.toGraph) = Set.univ \ {4} := by simp [figSpanningTreeA]
    have hfinV : Finite V(figSpanningTreeA.toGraph) := by
      rw [hV]; exact Set.finite_univ.to_subtype
    have hfinE : Finite E(figSpanningTreeA.toGraph) := by
      rw [hE]; exact Set.finite_univ.sdiff.to_subtype
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨?_, ?_⟩
    · rw [Graph.connected_iff_forall_reachable]
      have h20 : figSpanningTreeA.toGraph.IsLink 3 2 0 := by
        rw [toGraph_isLink]; simp [figSpanningTreeA]
      have h01 : figSpanningTreeA.toGraph.IsLink 0 0 1 := by
        rw [toGraph_isLink]; simp [figSpanningTreeA]
      have h23 : figSpanningTreeA.toGraph.IsLink 1 2 3 := by
        rw [toGraph_isLink]; simp [figSpanningTreeA]
      have h34 : figSpanningTreeA.toGraph.IsLink 2 3 4 := by
        rw [toGraph_isLink]; simp [figSpanningTreeA]
      have hreach : ∀ v : Fin 5, figSpanningTreeA.toGraph.Reachable 2 v := fun v ↦ by
        fin_cases v
        · exact h20.reachable
        · exact h20.reachable.trans h01.reachable
        · exact Graph.Reachable.refl (by rw [hV]; exact mem_univ _)
        · exact h23.reachable
        · exact h23.reachable.trans h34.reachable
      exact ⟨⟨2, by rw [hV]; exact mem_univ _⟩, fun x y _ _ ↦
        (hreach x).symm.trans (hreach y)⟩
    · rw [hV, hE, Set.ncard_sdiff (singleton_subset_iff.mpr (mem_univ (4 : Fin 5))),
        Set.ncard_univ, Set.ncard_singleton, Nat.card_fin]
  have hrank : ∃ hA : figSpanningTreeA.IsMPDigraph,
      (figSpanningTreeA.multipathMatroid hA).rank = 3 := by
    let hA : figSpanningTreeA.IsMPDigraph := rmk_delcontr_del figExColorazioni_isMPDigraph 4
    refine ⟨hA, ?_⟩
    have hdel : figSpanningTreeA.multipathMatroid hA =
        (figExColorazioni.multipathMatroid figExColorazioni_isMPDigraph) ＼ {4} :=
      prop_isodelcontr_del figExColorazioni_isMPDigraph 4
    have hbase : (figSpanningTreeA.multipathMatroid hA).IsBase ({0, 1, 2} : Set (Fin 5)) := by
      rw [hdel, Matroid.isBase_iff_maximal_indep]
      refine ⟨?_, fun I hI hsub ↦ ?_⟩
      · rw [Matroid.delete_indep_iff, multipathMatroid_indep_iff,
          figExColorazioni_isMultipathSet_iff, Set.disjoint_singleton_right]
        decide
      · rw [Matroid.delete_indep_iff, multipathMatroid_indep_iff,
          figExColorazioni_isMultipathSet_iff, Set.disjoint_singleton_right] at hI
        intro x hx
        fin_cases x
        · simp
        · simp
        · simp
        · exact False.elim (hI.1.1 ⟨hsub (by simp), hx⟩)
        · exact False.elim (hI.2 hx)
    have hcard : ({0, 1, 2} : Set (Fin 5)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by decide), Set.encard_pair (by decide)]
      rfl
    rw [Matroid.rank_def, ← hbase.encard_eq_eRank, hcard]
    rfl
  have htau : figSpanningTreeA.tau k = k * (k - 1) ^ 3 := by
    let vA (i : Fin 5) : figSpanningTreeA.vertexSet := ⟨i, by simp [figSpanningTreeA]⟩
    have hmemA : ∀ e : Fin 5, e ∈ figSpanningTreeA.edgeSet ↔ e ≠ 4 := fun e ↦ by
      simp [figSpanningTreeA]
    have h30_of (c : figSpanningTreeA.FlowingColoring k) : c.toFun (vA 3) = c.toFun (vA 0) := by
      have h := c.eq_tgt_of_same_src 1 ((hmemA 1).mpr (by decide)) 3 ((hmemA 3).mpr (by decide))
        (by simp [figSpanningTreeA]) (by simp [figSpanningTreeA]) (by simp [figSpanningTreeA])
      have ht1 : (⟨figSpanningTreeA.tgt 1, by simp [figSpanningTreeA]⟩ :
          figSpanningTreeA.vertexSet) = vA 3 := Subtype.ext (by simp [figSpanningTreeA, vA])
      have ht3 : (⟨figSpanningTreeA.tgt 3, by simp [figSpanningTreeA]⟩ :
          figSpanningTreeA.vertexSet) = vA 0 := Subtype.ext (by simp [figSpanningTreeA, vA])
      rwa [ht1, ht3] at h
    let eqv : figSpanningTreeA.FlowingColoring k ≃
        Σ a : Fin k, {b : Fin k // b ≠ a} × {b : Fin k // b ≠ a} × {b : Fin k // b ≠ a} :=
      { toFun := fun c ↦
          have hne20 : c.toFun (vA 2) ≠ c.toFun (vA 0) := by
            have h := c.ne_of_edge 3 ((hmemA 3).mpr (by decide))
              (by simp [figSpanningTreeA]) (by simp [figSpanningTreeA])
            have hs : (⟨figSpanningTreeA.src 3, by simp [figSpanningTreeA]⟩ :
                figSpanningTreeA.vertexSet) = vA 2 := Subtype.ext (by simp [figSpanningTreeA, vA])
            have ht : (⟨figSpanningTreeA.tgt 3, by simp [figSpanningTreeA]⟩ :
                figSpanningTreeA.vertexSet) = vA 0 := Subtype.ext (by simp [figSpanningTreeA, vA])
            rwa [hs, ht] at h
          have hne01 : c.toFun (vA 0) ≠ c.toFun (vA 1) := by
            have h := c.ne_of_edge 0 ((hmemA 0).mpr (by decide))
              (by simp [figSpanningTreeA]) (by simp [figSpanningTreeA])
            have hs : (⟨figSpanningTreeA.src 0, by simp [figSpanningTreeA]⟩ :
                figSpanningTreeA.vertexSet) = vA 0 := Subtype.ext (by simp [figSpanningTreeA, vA])
            have ht : (⟨figSpanningTreeA.tgt 0, by simp [figSpanningTreeA]⟩ :
                figSpanningTreeA.vertexSet) = vA 1 := Subtype.ext (by simp [figSpanningTreeA, vA])
            rwa [hs, ht] at h
          have hne34 : c.toFun (vA 3) ≠ c.toFun (vA 4) := by
            have h := c.ne_of_edge 2 ((hmemA 2).mpr (by decide))
              (by simp [figSpanningTreeA]) (by simp [figSpanningTreeA])
            have hs : (⟨figSpanningTreeA.src 2, by simp [figSpanningTreeA]⟩ :
                figSpanningTreeA.vertexSet) = vA 3 := Subtype.ext (by simp [figSpanningTreeA, vA])
            have ht : (⟨figSpanningTreeA.tgt 2, by simp [figSpanningTreeA]⟩ :
                figSpanningTreeA.vertexSet) = vA 4 := Subtype.ext (by simp [figSpanningTreeA, vA])
            rwa [hs, ht] at h
          ⟨c.toFun (vA 0),
            ⟨c.toFun (vA 2), hne20⟩,
            ⟨c.toFun (vA 1), hne01.symm⟩,
            ⟨c.toFun (vA 4), (h30_of c ▸ hne34).symm⟩⟩
        invFun := fun ⟨a, b2, b1, b4⟩ ↦
          { toFun := fun x ↦ match x.1 with
              | 0 => a
              | 1 => b1.1
              | 2 => b2.1
              | 3 => a
              | 4 => b4.1
            ne_of_edge := fun e he _ _ ↦ by
              rw [hmemA] at he
              dsimp only
              simp only [figSpanningTreeA, delEdge_src, delEdge_tgt]
              fin_cases e
              · exact b1.2.symm
              · exact b2.2
              · exact b4.2.symm
              · exact b2.2
              · exact absurd rfl he
            eq_src_of_same_tgt := fun e₁ he₁ e₂ he₂ ht _ _ ↦ by
              rw [hmemA] at he₁ he₂
              dsimp only
              simp only [figSpanningTreeA, delEdge_src, delEdge_tgt] at ht ⊢
              fin_cases e₁ <;> fin_cases e₂ <;> simp_all
            eq_tgt_of_same_src := fun e₁ he₁ e₂ he₂ hs _ _ ↦ by
              rw [hmemA] at he₁ he₂
              dsimp only
              simp only [figSpanningTreeA, delEdge_src, delEdge_tgt] at hs ⊢
              fin_cases e₁ <;> fin_cases e₂ <;> simp_all }
        left_inv := fun c ↦ by
          apply FlowingColoring.ext
          funext ⟨x, hx⟩
          have h30 := h30_of c
          fin_cases x
          · rfl
          · rfl
          · rfl
          · exact h30.symm
          · rfl
        right_inv := fun ⟨a, b2, b1, b4⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq ?_)
          ext <;> rfl }
    have hcard_prod : ∀ a : Fin k,
        Nat.card ({b : Fin k // b ≠ a} × {b : Fin k // b ≠ a} × {b : Fin k // b ≠ a}) =
          (k - 1) ^ 3 := fun a ↦ by
      rw [Nat.card_prod, Nat.card_prod, card_ne_fin k a]; ring
    exact (Nat.card_congr eqv).trans (card_sigma_const_fin k _ ((k - 1) ^ 3) hcard_prod)
  exact ⟨hspan, htree, hrank, htau⟩

/-- Specification of Figure `fig:spanningtreeB`: `figSpanningTreeB` is a spanning tree of
`figExColorazioni`, is an MP-digraph of non-maximal rank `2`, and has `k (k - 1)^2` flowing
`k`-colourings. -/
theorem figSpanningTreeB_spec (k : ℕ) :
    figSpanningTreeB.IsSpanningSubgraph figExColorazioni ∧
      figSpanningTreeB.IsTree ∧
      (∃ hB : figSpanningTreeB.IsMPDigraph, (figSpanningTreeB.multipathMatroid hB).rank = 2) ∧
      figSpanningTreeB.tau k = k * (k - 1) ^ 2 := by
  have hspan : figSpanningTreeB.IsSpanningSubgraph figExColorazioni :=
    ⟨⟨by simp [figSpanningTreeB], by simp [figSpanningTreeB],
      fun _ _ ↦ by simp [figSpanningTreeB]⟩, by simp [figSpanningTreeB]⟩
  have htree : figSpanningTreeB.IsTree := by
    rw [isTree_def]
    have hV : V(figSpanningTreeB.toGraph) = Set.univ := by simp [figSpanningTreeB]
    have hE : E(figSpanningTreeB.toGraph) = Set.univ \ {0} := by simp [figSpanningTreeB]
    have hfinV : Finite V(figSpanningTreeB.toGraph) := by
      rw [hV]; exact Set.finite_univ.to_subtype
    have hfinE : Finite E(figSpanningTreeB.toGraph) := by
      rw [hE]; exact Set.finite_univ.sdiff.to_subtype
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨?_, ?_⟩
    · rw [Graph.connected_iff_forall_reachable]
      have h20 : figSpanningTreeB.toGraph.IsLink 3 2 0 := by
        rw [toGraph_isLink]; simp [figSpanningTreeB]
      have h23 : figSpanningTreeB.toGraph.IsLink 1 2 3 := by
        rw [toGraph_isLink]; simp [figSpanningTreeB]
      have h34 : figSpanningTreeB.toGraph.IsLink 2 3 4 := by
        rw [toGraph_isLink]; simp [figSpanningTreeB]
      have h14 : figSpanningTreeB.toGraph.IsLink 4 1 4 := by
        rw [toGraph_isLink]; simp [figSpanningTreeB]
      have hreach : ∀ v : Fin 5, figSpanningTreeB.toGraph.Reachable 2 v := fun v ↦ by
        fin_cases v
        · exact h20.reachable
        · exact h23.reachable.trans (h34.reachable.trans h14.symm.reachable)
        · exact Graph.Reachable.refl (by rw [hV]; exact mem_univ _)
        · exact h23.reachable
        · exact h23.reachable.trans h34.reachable
      exact ⟨⟨2, by rw [hV]; exact mem_univ _⟩, fun x y _ _ ↦
        (hreach x).symm.trans (hreach y)⟩
    · rw [hV, hE, Set.ncard_sdiff (singleton_subset_iff.mpr (mem_univ (0 : Fin 5))),
        Set.ncard_univ, Set.ncard_singleton, Nat.card_fin]
  have hrank : ∃ hB : figSpanningTreeB.IsMPDigraph,
      (figSpanningTreeB.multipathMatroid hB).rank = 2 := by
    let hB : figSpanningTreeB.IsMPDigraph := rmk_delcontr_del figExColorazioni_isMPDigraph 0
    refine ⟨hB, ?_⟩
    have hdel : figSpanningTreeB.multipathMatroid hB =
        (figExColorazioni.multipathMatroid figExColorazioni_isMPDigraph) ＼ {0} :=
      prop_isodelcontr_del figExColorazioni_isMPDigraph 0
    have hbase : (figSpanningTreeB.multipathMatroid hB).IsBase ({1, 2} : Set (Fin 5)) := by
      rw [hdel, Matroid.isBase_iff_maximal_indep]
      refine ⟨?_, fun I hI hsub ↦ ?_⟩
      · rw [Matroid.delete_indep_iff, multipathMatroid_indep_iff,
          figExColorazioni_isMultipathSet_iff, Set.disjoint_singleton_right]
        decide
      · rw [Matroid.delete_indep_iff, multipathMatroid_indep_iff,
          figExColorazioni_isMultipathSet_iff, Set.disjoint_singleton_right] at hI
        intro x hx
        fin_cases x
        · exact False.elim (hI.2 hx)
        · simp
        · simp
        · exact False.elim (hI.1.1 ⟨hsub (by simp), hx⟩)
        · exact False.elim (hI.1.2 ⟨hsub (by simp), hx⟩)
    have hcard : ({1, 2} : Set (Fin 5)).encard = 2 := Set.encard_pair (by decide)
    rw [Matroid.rank_def, ← hbase.encard_eq_eRank, hcard]
    rfl
  have htau : figSpanningTreeB.tau k = k * (k - 1) ^ 2 := by
    let vB (i : Fin 5) : figSpanningTreeB.vertexSet := ⟨i, by simp [figSpanningTreeB]⟩
    have hmemB : ∀ e : Fin 5, e ∈ figSpanningTreeB.edgeSet ↔ e ≠ 0 := fun e ↦ by
      simp [figSpanningTreeB]
    have h30_of (c : figSpanningTreeB.FlowingColoring k) : c.toFun (vB 3) = c.toFun (vB 0) := by
      have h := c.eq_tgt_of_same_src 1 ((hmemB 1).mpr (by decide)) 3 ((hmemB 3).mpr (by decide))
        (by simp [figSpanningTreeB]) (by simp [figSpanningTreeB]) (by simp [figSpanningTreeB])
      have ht1 : (⟨figSpanningTreeB.tgt 1, by simp [figSpanningTreeB]⟩ :
          figSpanningTreeB.vertexSet) = vB 3 := Subtype.ext (by simp [figSpanningTreeB, vB])
      have ht3 : (⟨figSpanningTreeB.tgt 3, by simp [figSpanningTreeB]⟩ :
          figSpanningTreeB.vertexSet) = vB 0 := Subtype.ext (by simp [figSpanningTreeB, vB])
      rwa [ht1, ht3] at h
    have h31_of (c : figSpanningTreeB.FlowingColoring k) : c.toFun (vB 3) = c.toFun (vB 1) := by
      have h := c.eq_src_of_same_tgt 2 ((hmemB 2).mpr (by decide)) 4 ((hmemB 4).mpr (by decide))
        (by simp [figSpanningTreeB]) (by simp [figSpanningTreeB]) (by simp [figSpanningTreeB])
      have hs2 : (⟨figSpanningTreeB.src 2, by simp [figSpanningTreeB]⟩ :
          figSpanningTreeB.vertexSet) = vB 3 := Subtype.ext (by simp [figSpanningTreeB, vB])
      have hs4 : (⟨figSpanningTreeB.src 4, by simp [figSpanningTreeB]⟩ :
          figSpanningTreeB.vertexSet) = vB 1 := Subtype.ext (by simp [figSpanningTreeB, vB])
      rwa [hs2, hs4] at h
    let eqv : figSpanningTreeB.FlowingColoring k ≃
        Σ a : Fin k, {b : Fin k // b ≠ a} × {b : Fin k // b ≠ a} :=
      { toFun := fun c ↦
          have hne23 : c.toFun (vB 2) ≠ c.toFun (vB 3) := by
            have h := c.ne_of_edge 1 ((hmemB 1).mpr (by decide))
              (by simp [figSpanningTreeB]) (by simp [figSpanningTreeB])
            have hs : (⟨figSpanningTreeB.src 1, by simp [figSpanningTreeB]⟩ :
                figSpanningTreeB.vertexSet) = vB 2 := Subtype.ext (by simp [figSpanningTreeB, vB])
            have ht : (⟨figSpanningTreeB.tgt 1, by simp [figSpanningTreeB]⟩ :
                figSpanningTreeB.vertexSet) = vB 3 := Subtype.ext (by simp [figSpanningTreeB, vB])
            rwa [hs, ht] at h
          have hne34 : c.toFun (vB 3) ≠ c.toFun (vB 4) := by
            have h := c.ne_of_edge 2 ((hmemB 2).mpr (by decide))
              (by simp [figSpanningTreeB]) (by simp [figSpanningTreeB])
            have hs : (⟨figSpanningTreeB.src 2, by simp [figSpanningTreeB]⟩ :
                figSpanningTreeB.vertexSet) = vB 3 := Subtype.ext (by simp [figSpanningTreeB, vB])
            have ht : (⟨figSpanningTreeB.tgt 2, by simp [figSpanningTreeB]⟩ :
                figSpanningTreeB.vertexSet) = vB 4 := Subtype.ext (by simp [figSpanningTreeB, vB])
            rwa [hs, ht] at h
          ⟨c.toFun (vB 3), ⟨c.toFun (vB 2), hne23⟩, ⟨c.toFun (vB 4), hne34.symm⟩⟩
        invFun := fun ⟨a, b2, b4⟩ ↦
          { toFun := fun x ↦ match x.1 with
              | 0 => a
              | 1 => a
              | 2 => b2.1
              | 3 => a
              | 4 => b4.1
            ne_of_edge := fun e he _ _ ↦ by
              rw [hmemB] at he
              dsimp only
              simp only [figSpanningTreeB, delEdge_src, delEdge_tgt]
              fin_cases e
              · exact absurd rfl he
              · exact b2.2
              · exact b4.2.symm
              · exact b2.2
              · exact b4.2.symm
            eq_src_of_same_tgt := fun e₁ he₁ e₂ he₂ ht _ _ ↦ by
              rw [hmemB] at he₁ he₂
              dsimp only
              simp only [figSpanningTreeB, delEdge_src, delEdge_tgt] at ht ⊢
              fin_cases e₁ <;> fin_cases e₂ <;> simp_all
            eq_tgt_of_same_src := fun e₁ he₁ e₂ he₂ hs _ _ ↦ by
              rw [hmemB] at he₁ he₂
              dsimp only
              simp only [figSpanningTreeB, delEdge_src, delEdge_tgt] at hs ⊢
              fin_cases e₁ <;> fin_cases e₂ <;> simp_all }
        left_inv := fun c ↦ by
          apply FlowingColoring.ext
          funext ⟨x, hx⟩
          have h30 := h30_of c
          have h31 := h31_of c
          fin_cases x
          · exact h30
          · exact h31
          · rfl
          · rfl
          · rfl
        right_inv := fun ⟨a, b2, b4⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq ?_)
          ext <;> rfl }
    have hcard_prod : ∀ a : Fin k,
        Nat.card ({b : Fin k // b ≠ a} × {b : Fin k // b ≠ a}) = (k - 1) ^ 2 := fun a ↦ by
      rw [Nat.card_prod, card_ne_fin k a]; ring
    exact (Nat.card_congr eqv).trans (card_sigma_const_fin k _ ((k - 1) ^ 2) hcard_prod)
  exact ⟨hspan, htree, hrank, htau⟩

end MPDigraph

end Papers.arxiv_2409_14528
