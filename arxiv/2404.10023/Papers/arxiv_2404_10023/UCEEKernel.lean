module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.GreedyP3
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Quadratic `O(k^2)` Vertex Kernel for `UCEE` (`arXiv:2404.10023`, §4, Theorem `\ref{UCEE}`)

This module formalizes all reduction rules (`EEER0`, `EEER01`, `EEER1`–`EEER6`), Case 1 (`d ≥ 6k`,
Lemmas `\ref{c2k}` and `\ref{lemma2k}`), Case 2 (`d ≤ 6k - 1`, clique-partition bounds giving at
most `45k^2 + 10k` vertices), and the correctness and vertex bound of `uceeKernelRaw`.
Polynomial-time certificates and `HasPolyKernel` are in `UCEEKernelMain.lean`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity
open scoped symmDiff

/-! ### Isomorphism Invariance and Degree Bounds for `UCEE` -/

theorem hasUCEESolution_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HasUCEESolution G k) : HasUCEESolution H k := by
  classical
  obtain ⟨F, hnd, hcard, hU⟩ := h
  let F' : Finset (Sym2 W) := F.image (Sym2.map e.toEquiv)
  refine ⟨F', ?_, (Finset.card_image_le).trans hcard, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    induction y using Sym2.ind with
    | _ u v =>
      change ¬ (s(e.toEquiv u, e.toEquiv v) : Sym2 W).IsDiag
      rw [Sym2.mk_isDiag_iff]
      intro heq; exact hnd s(u, v) hy (by simp [e.toEquiv.injective heq])
  · refine isUniformClusterGraph_of_iso
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
            Finset.mem_coe, F', Finset.mem_image]
          have hmem_iff : (∃ y ∈ F, Sym2.map e.toEquiv y = s(e.toEquiv a, e.toEquiv b)) ↔
              s(a, b) ∈ F := by
            constructor
            · rintro ⟨y, hy, heq⟩
              have : y = s(a, b) := Sym2.map.injective e.toEquiv.injective heq
              rwa [← this]
            · intro hF; exact ⟨s(a, b), hF, rfl⟩
          have hadj_iff : H.Adj (e.toEquiv a) (e.toEquiv b) ↔ G.Adj a b := e.map_rel_iff
          rw [hmem_iff, hadj_iff]
          constructor
          · rintro ⟨h1, hne⟩; exact ⟨h1, fun h => hne (congrArg e.toEquiv h)⟩
          · rintro ⟨h1, hne⟩; exact ⟨h1, fun h => hne (e.toEquiv.injective h)⟩ } hU

theorem UCEE_iso_invariant (G₁ G₂ : Graph) (k : ℕ)
    (h : Nonempty (G₁.induced ≃g G₂.induced)) :
    (G₁, k) ∈ UCEE ↔ (G₂, k) ∈ UCEE := by
  obtain ⟨e⟩ := h
  exact ⟨hasUCEESolution_of_iso e, hasUCEESolution_of_iso e.symm⟩

theorem degree_symmDiff_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    [DecidableRel (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))).Adj] (v : V) :
    G.degree v ≤ (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))).degree v + F.card ∧
      (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))).degree v ≤
        G.degree v + F.card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  set N1 := (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))).neighborFinset v
  set N0 := G.neighborFinset v
  have h01 : (N0 \ N1).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun u => s(v, u)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_sdiff, N0, N1, SimpleGraph.mem_neighborFinset,
        SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet, Finset.mem_coe,
        not_and] at hu
      by_contra hnotF
      exact hu.2 (Or.inl ⟨hu.1, hnotF⟩) (G.ne_of_adj hu.1)
    · intro u₁ _ u₂ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
  have h10 : (N1 \ N0).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun u => s(v, u)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_sdiff, N0, N1, SimpleGraph.mem_neighborFinset,
        SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
          Finset.mem_coe] at hu
      rcases hu.1.1 with ⟨hG, _⟩ | ⟨hF, _⟩
      · exact absurd hG hu.2
      · exact hF
    · intro u₁ _ u₂ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
  have hle1 : N0.card ≤ N1.card + (N0 \ N1).card := by
    have hsub : N0 ⊆ N1 ∪ (N0 \ N1) := fun x hx => by
      by_cases h : x ∈ N1 <;> simp [hx, h]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hle2 : N1.card ≤ N0.card + (N1 \ N0).card := by
    have hsub : N1 ⊆ N0 ∪ (N1 \ N0) := fun x hx => by
      by_cases h : x ∈ N0 <;> simp [hx, h]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Safety of Reduction Rule `EEER0`. -/
theorem eeer0_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEESolutionOfSize G k (d + 1)) (v : V) :
    d ≤ G.degree v + k ∧ G.degree v ≤ d + k := by
  obtain ⟨F, _, hcard, hU⟩ := h
  classical
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
  have hb := degree_symmDiff_bounds G F v
  omega

/-- Safety of Reduction Rule `EEER01`. -/
theorem eeer01_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEESolutionOfSize G k (d + 1)) :
    (Finset.univ.filter fun v : V => G.degree v ≠ d).card ≤ 2 * k := by
  obtain ⟨F, _, hcard, hU⟩ := h
  classical
  have hsub : Finset.univ.filter (fun v : V => G.degree v ≠ d) ⊆ touchedVertices F := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hnt
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
    rw [degree_symmDiff_eq_of_notMem_touched G F hnt] at hdeg
    exact hv (by omega)
  exact (Finset.card_le_card hsub).trans ((card_touchedVertices_le F).trans (by omega))

/-! ### Case 1 (`d ≥ 6k`): Lemma `\ref{c2k}`, Rules `EEER1`–`EEER5`, and Lemma `\ref{lemma2k}` -/

/-- **Lemma `\ref{c2k}`**: In Case 1 (`d ≥ 6k`), if `|S| ≤ 3k`, `G - S` is a cluster graph, and
`EEER0` is inapplicable (`∀ v, d ≤ G.degree v + k`), then every clique `C` of `G - S` has size
strictly greater than `2k`. -/
theorem ucee_case1_clique_gt_2k {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k d : ℕ}
    (hS : S.card ≤ 3 * k) (hd : 6 * k ≤ d)
    (heeer0 : ∀ v : V, d ≤ G.degree v + k)
    {C : Finset V} (hCne : C.Nonempty)
    (hCcomp : ∀ v ∈ C, ∀ u : V, u ∉ S → G.Adj v u → u ∈ C) :
    2 * k < C.card := by
  classical
  obtain ⟨v, hvC⟩ := hCne
  have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨v, hvC⟩
  have hsub : G.neighborFinset v ⊆ (C.erase v) ∪ S := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    by_cases huS : u ∈ S
    · exact Finset.mem_union_right _ huS
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, hCcomp v hvC u huS hu⟩)
  have hdeg : G.degree v ≤ (C.card - 1) + S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc
      (G.neighborFinset v).card ≤ ((C.erase v) ∪ S).card := Finset.card_le_card hsub
      _ ≤ (C.erase v).card + S.card := Finset.card_union_le _ _
      _ = (C.card - 1) + S.card := by rw [Finset.card_erase_of_mem hvC]
  have h0 := heeer0 v
  omega

/-- A clique `C` of size `≥ 2k + 1` cannot be split across two components by at most `k` edge
edits (for `k ≥ 1`). -/
theorem clique_stays_together_of_ucee {V : Type*}
    {G : SimpleGraph V} {F : Finset (Sym2 V)} {k : ℕ} (hk : 1 ≤ k) (hFcard : F.card ≤ k)
    (hcl : IsClusterGraph (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))))
    {C : Finset V} (hCcl : G.IsClique (C : Set V)) (hCsz : 2 * k + 1 ≤ C.card) :
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))).Adj a b := by
  classical
  set H := SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))
  intro a ha b hb hab
  by_contra hnadj
  let A : Finset V := C.filter fun x => H.connectedComponentMk x = H.connectedComponentMk a
  let B : Finset V := C \ A
  have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, rfl⟩
  have hbB : b ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hbA
    have hcomp := (Finset.mem_filter.mp hbA).2
    have := hcl.connectedComponentMk_eq_iff.mp hcomp.symm
    rcases this with rfl | h
    · exact hab rfl
    · exact hnadj h
  have hApos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨a, haA⟩
  have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨b, hbB⟩
  have hAsubC : A ⊆ C := Finset.filter_subset _ _
  have hsum : A.card + B.card = C.card := by
    rw [Finset.card_sdiff_of_subset hAsubC]
    have := Finset.card_le_card hAsubC
    omega
  -- Every pair (x, y) ∈ A × B is adjacent in G and NOT adjacent in H, so s(x, y) ∈ F!
  have hprod_le : (A ×ˢ B).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p : V × V => s(p.1, p.2)) ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, Finset.mem_product] at hxy
      have hxC := hAsubC hxy.1
      have hyC := (Finset.mem_sdiff.mp hxy.2).1
      have hxy_ne : x ≠ y := fun h => (Finset.mem_sdiff.mp hxy.2).2 (h ▸ hxy.1)
      have hGxy : G.Adj x y := hCcl hxC hyC hxy_ne
      have hHnot : ¬ H.Adj x y := by
        intro hHxy
        apply (Finset.mem_sdiff.mp hxy.2).2
        refine Finset.mem_filter.mpr ⟨hyC, ?_⟩
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable hHxy.symm)).trans (Finset.mem_filter.mp hxy.1).2
      by_contra hnotF
      exact hHnot (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inl ⟨hGxy, hnotF⟩, hxy_ne⟩)
    · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h2.1 (Finset.mem_sdiff.mp h1.2).2
  rw [Finset.card_product] at hprod_le
  have hquad : 2 * k ≤ A.card * B.card := by
    have : (A.card - 1) * (B.card - 1) ≥ 0 := Nat.zero_le _
    nlinarith
  omega

/-- Two distinct non-adjacent cliques `C₁, C₂` of size `≥ 2k + 1` cannot be merged into the same
component by at most `k` edge edits (`k ≥ 1`). -/
theorem distinct_cliques_stay_separate_of_ucee {V : Type*}
    {G : SimpleGraph V} {F : Finset (Sym2 V)} {k : ℕ} (hk : 1 ≤ k) (hFcard : F.card ≤ k)
    (hcl : IsClusterGraph (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))))
    {C₁ C₂ : Finset V} (h1cl : G.IsClique (C₁ : Set V)) (h2cl : G.IsClique (C₂ : Set V))
    (h1sz : 2 * k + 1 ≤ C₁.card) (h2sz : 2 * k + 1 ≤ C₂.card)
    (hdisj : Disjoint C₁ C₂) (hno : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b) :
    ∀ a ∈ C₁, ∀ b ∈ C₂,
      ¬ (SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))).Adj a b := by
  classical
  set H := SimpleGraph.fromEdgeSet (G.edgeSet ∆ (F : Set (Sym2 V)))
  have h1H := clique_stays_together_of_ucee hk hFcard hcl h1cl h1sz
  have h2H := clique_stays_together_of_ucee hk hFcard hcl h2cl h2sz
  intro a ha b hb hab
  -- Then EVERY x ∈ C₁ and y ∈ C₂ are adjacent in H (since C₁, C₂ are cliques in H and H is
  -- cluster)!
  have hall : ∀ x ∈ C₁, ∀ y ∈ C₂, H.Adj x y := by
    intro x hx y hy
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
    have hxb : H.Adj x b := by
      by_cases hxa : x = a
      · rwa [hxa]
      · exact isClusterGraph_iff_adj_trans.mp hcl x a b
          (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hb)) (h1H x hx a ha hxa) hab
    by_cases hby : b = y
    · rwa [← hby]
    · exact isClusterGraph_iff_adj_trans.mp hcl x b y hxy hxb (h2H b hb y hy hby)
  have hprod_le : (C₁ ×ˢ C₂).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p : V × V => s(p.1, p.2)) ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, Finset.mem_product] at hxy
      have hHxy := hall x hxy.1 y hxy.2
      rw [SimpleGraph.fromEdgeSet_adj] at hHxy
      rcases hHxy.1 with ⟨hG, _⟩ | ⟨hF, _⟩
      · exact absurd hG (hno x hxy.1 y hxy.2)
      · exact hF
    · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h1.2 (Finset.disjoint_left.mp hdisj h2.1)
  rw [Finset.card_product] at hprod_le
  nlinarith

/-! ### Executable Primitives for `UCEE` (`cliqueOf`, Case 1 Target, Case 2 `EEER6`) -/

/-- Clique of `v ∈ V \ S` in `G - S` (assuming `G - S` is a cluster graph). -/
@[expose] def cliqueOf (G : Graph) (S : List ℕ) (v : ℕ) : List ℕ :=
  v :: (neighborsList G v).filter fun u => !S.contains u

/-- Whether `s ∈ S` is heavy into the clique of `v ∈ V \ S` (`|N(s) ∩ C_v| ≥ k + 1`). -/
@[expose] def isHeavyInto (G : Graph) (S : List ℕ) (k : ℕ) (s v : ℕ) : Bool :=
  decide (k + 1 ≤ ((cliqueOf G S v).filter fun u => G.adjBool s u).length)

/-- Canonical representative of `v`'s clique in `G - S` (`v` is the smallest vertex in its clique).
-/
@[expose] def isCliqueRep (G : Graph) (S : List ℕ) (v : ℕ) : Bool :=
  !S.contains v && (cliqueOf G S v).all fun u => decide (v ≤ u)

/-- Target adjacency in Case 1 (`d ≥ 6k`): edges inside `G - S` stay unchanged, `s ∈ S` connects
to all vertices of its heavy clique(s), and `s₁, s₂ ∈ S` connect iff they share a heavy clique. -/
@[expose] def uceeCase1Adj (G : Graph) (S : List ℕ) (k : ℕ) (a b : ℕ) : Bool :=
  if a == b then false
  else if !S.contains a && !S.contains b then G.adjBool a b
  else if S.contains a && !S.contains b then isHeavyInto G S k a b
  else if !S.contains a && S.contains b then isHeavyInto G S k b a
  else G.vertices.any fun v => !S.contains v && isHeavyInto G S k a v && isHeavyInto G S k b v

/-- Build the Case 1 target graph on `G.vertices` from `uceeCase1Adj`. -/
@[expose] def uceeCase1Target (G : Graph) (S : List ℕ) (k : ℕ) : Graph :=
  let n := G.vertices.length
  let es := (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && uceeCase1Adj G S k i j).map fun j => (i, j)
  ⟨G.vertices, es⟩

/-- Count symmetric-difference edges between canonical `G` and `uceeCase1Adj G S k`. -/
@[expose] def uceeCase1EditCount (G : Graph) (S : List ℕ) (k : ℕ) : ℕ :=
  let n := G.vertices.length
  ((List.range n).flatMap fun i =>
    (List.range n).filter fun j =>
      decide (i < j) && (G.adjBool i j != uceeCase1Adj G S k i j)).length

/-- Whether `v ∈ V \ S` belongs to an isolated `(d + 1)`-clique of `G - S` (`C_{0, d+1}`). -/
@[expose] def isInC0 (G : Graph) (S : List ℕ) (d : ℕ) (v : ℕ) : Bool :=
  !S.contains v &&
    decide ((cliqueOf G S v).length = d + 1) &&
    (cliqueOf G S v).all fun u => (neighborsList G u).all fun w => !S.contains w

/-- The raw `O(k^2)` vertex kernelization map for `UCEE` (`≤ 45k^2 + 10k` vertices for `k ≥ 1`). -/
@[expose] def uceeKernelRaw (x : Graph × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph x.1
  let k := x.2
  let n := G₀.vertices.length
  if k == 0 then
    if isUniformClusterBool G₀ then (graphK0, 0) else (graphP3, 0)
  else if decide (n ≤ 4 * k) then
    (G₀, k)
  else
    let P := greedyMaximalP3 G₀
    if decide (k < P.length) then (graphP3, 0)
    else
      match findMajorityVertex G₀ k with
      | none => (graphP3, 0)
      | some v₀ =>
        let d := degreeNat G₀ v₀
        if G₀.vertices.any fun v =>
            decide (degreeNat G₀ v + k < d) || decide (d + k < degreeNat G₀ v) then
          (graphP3, 0)
        else if decide (2 * k < nonDegCount G₀ d) then
          (graphP3, 0)
        else
          let S := p3Vertices P
          if decide (6 * k ≤ d) then
            let reps := G₀.vertices.filter fun r => isCliqueRep G₀ S r
            let okHeavy := S.all fun s =>
              decide ((reps.filter fun r => isHeavyInto G₀ S k s r).length = 1)
            if !okHeavy then (graphP3, 0)
            else
              let w := uceeCase1EditCount G₀ S k
              if decide (k < w) then (graphP3, 0)
              else
                let Gt := uceeCase1Target G₀ S k
                if Gt.vertices.all fun v => decide (degreeNat Gt v = d) then (graphK2, 0)
                else (graphP3, 0)
          else
            let c0Reps := G₀.vertices.filter fun r =>
              isCliqueRep G₀ S r && isInC0 G₀ S d r
            let keptReps := c0Reps.take (2 * k + 1)
            let keptVerts := G₀.vertices.filter fun v =>
              !isInC0 G₀ S d v || keptReps.any fun r => (cliqueOf G₀ S r).contains v
            (inducedSubgraphList G₀ keptVerts, k)

theorem cliqueOf_def (G : Graph) (S : List ℕ) (v : ℕ) :
    cliqueOf G S v = v :: (neighborsList G v).filter fun u => !S.contains u := rfl

theorem isCliqueRep_def (G : Graph) (S : List ℕ) (v : ℕ) :
    isCliqueRep G S v =
      (!S.contains v && (cliqueOf G S v).all fun u => decide (v ≤ u)) := rfl

theorem isInC0_def (G : Graph) (S : List ℕ) (d : ℕ) (v : ℕ) :
    isInC0 G S d v =
      (!S.contains v &&
        decide ((cliqueOf G S v).length = d + 1) &&
        (cliqueOf G S v).all fun u => (neighborsList G u).all fun w => !S.contains w) := rfl

theorem uceeKernelRaw_def (x : Graph × ℕ) :
    uceeKernelRaw x =
      (let G₀ := normalizeGraph x.1
       let k := x.2
       let n := G₀.vertices.length
       if k == 0 then
         if isUniformClusterBool G₀ then (graphK0, 0) else (graphP3, 0)
       else if decide (n ≤ 4 * k) then
         (G₀, k)
       else
         let P := greedyMaximalP3 G₀
         if decide (k < P.length) then (graphP3, 0)
         else
           match findMajorityVertex G₀ k with
           | none => (graphP3, 0)
           | some v₀ =>
             let d := degreeNat G₀ v₀
             if G₀.vertices.any fun v =>
                 decide (degreeNat G₀ v + k < d) || decide (d + k < degreeNat G₀ v) then
               (graphP3, 0)
             else if decide (2 * k < nonDegCount G₀ d) then
               (graphP3, 0)
             else
               let S := p3Vertices P
               if decide (6 * k ≤ d) then
                 let reps := G₀.vertices.filter fun r => isCliqueRep G₀ S r
                 let okHeavy := S.all fun s =>
                   decide ((reps.filter fun r => isHeavyInto G₀ S k s r).length = 1)
                 if !okHeavy then (graphP3, 0)
                 else
                   let w := uceeCase1EditCount G₀ S k
                   if decide (k < w) then (graphP3, 0)
                   else
                     let Gt := uceeCase1Target G₀ S k
                     if Gt.vertices.all fun v => decide (degreeNat Gt v = d) then (graphK2, 0)
                     else (graphP3, 0)
               else
                 let c0Reps := G₀.vertices.filter fun r =>
                   isCliqueRep G₀ S r && isInC0 G₀ S d r
                 let keptReps := c0Reps.take (2 * k + 1)
                 let keptVerts := G₀.vertices.filter fun v =>
                   !isInC0 G₀ S d v || keptReps.any fun r => (cliqueOf G₀ S r).contains v
                 (inducedSubgraphList G₀ keptVerts, k)) := rfl

/-- Certified `O(k^2)` vertex kernelization for `UCEE` (Theorem `\ref{UCEE}`). -/
@[expose] def uceeKernel (x : Graph × ℕ) : Graph × ℕ :=
  let r := uceeKernelRaw x
  (normalizeGraph r.1, r.2)

/-! ### Structural Lemmas for `cliqueOf` on a Cluster-Modulator Decomposition -/

theorem cliqueOf_mem_iff (G : Graph) (S : List ℕ) (v u : ℕ) :
    u ∈ cliqueOf G S v ↔ u = v ∨ (u ∈ G.vertices ∧ G.toSimpleGraph.Adj v u ∧ u ∉ S) := by
  simp only [cliqueOf, List.mem_cons, List.mem_filter, mem_neighborsList, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]

theorem cliqueOf_nodup (G : Graph) (S : List ℕ) (v : ℕ) :
    (cliqueOf G S v).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, (nodup_neighborsList G v).filter _⟩
  intro h
  have := (List.mem_filter.mp h).1
  exact G.toSimpleGraph.loopless.irrefl v ((mem_neighborsList G v v).mp this).2

theorem cliqueOf_eq_finset_of_adj {G : Graph} {S : List ℕ}
    (hcl : IsClusterGraph (G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ S}))
    {v u : ℕ} (hv : v ∈ G.vertices) (hvS : v ∉ S) (hu : u ∈ cliqueOf G S v) :
    u ∈ G.vertices ∧ u ∉ S ∧ (cliqueOf G S u).toFinset = (cliqueOf G S v).toFinset := by
  have hu' := (cliqueOf_mem_iff G S v u).mp hu
  have ⟨huV, huS, huv⟩ : u ∈ G.vertices ∧ u ∉ S ∧ (u = v ∨ G.toSimpleGraph.Adj v u) := by
    rcases hu' with rfl | ⟨huV, hadj, huS⟩
    · exact ⟨hv, hvS, Or.inl rfl⟩
    · exact ⟨huV, huS, Or.inr hadj⟩
  refine ⟨huV, huS, ?_⟩
  ext w
  simp only [List.mem_toFinset, cliqueOf_mem_iff]
  rcases huv with rfl | hadj
  · exact Iff.rfl
  · constructor
    · rintro (rfl | ⟨hwV, huw, hwS⟩)
      · exact Or.inr ⟨huV, hadj, huS⟩
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · right
          refine ⟨hwV, ?_, hwS⟩
          exact isClusterGraph_iff_adj_trans.mp hcl ⟨⟨v, hv⟩, hvS⟩ ⟨⟨u, huV⟩, huS⟩
            ⟨⟨w, hwV⟩, hwS⟩ (fun h => hwv (congrArg (fun z => z.1.1) h).symm) hadj huw
    · rintro (rfl | ⟨hwV, hvw, hwS⟩)
      · exact Or.inr ⟨hv, hadj.symm, hvS⟩
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · right
          refine ⟨hwV, ?_, hwS⟩
          exact isClusterGraph_iff_adj_trans.mp hcl ⟨⟨u, huV⟩, huS⟩ ⟨⟨v, hv⟩, hvS⟩
            ⟨⟨w, hwV⟩, hwS⟩ (fun h => hwu (congrArg (fun z => z.1.1) h).symm) hadj.symm hvw

theorem cliqueOf_isClique {G : Graph} {S : List ℕ}
    (hcl : IsClusterGraph (G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ S}))
    {v : ℕ} (hv : v ∈ G.vertices) (hvS : v ∉ S) :
    ∀ a ∈ cliqueOf G S v, ∀ b ∈ cliqueOf G S v, a ≠ b → G.toSimpleGraph.Adj a b := by
  intro a ha b hb hab
  have ha' := cliqueOf_eq_finset_of_adj hcl hv hvS ha
  have hbIn : b ∈ cliqueOf G S a := by
    rw [← List.mem_toFinset, ha'.2.2, List.mem_toFinset]; exact hb
  rcases (cliqueOf_mem_iff G S a b).mp hbIn with rfl | ⟨_, h, _⟩
  · exact absurd rfl hab
  · exact h

theorem exists_cliqueRep {G : Graph} {S : List ℕ}
    (hcl : IsClusterGraph (G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ S}))
    {v : ℕ} (hv : v ∈ G.vertices) (hvS : v ∉ S) :
    ∃ r ∈ G.vertices, isCliqueRep G S r = true ∧ v ∈ cliqueOf G S r := by
  let C : Finset ℕ := (cliqueOf G S v).toFinset
  have hCne : C.Nonempty := ⟨v, List.mem_toFinset.mpr List.mem_cons_self⟩
  let r := C.min' hCne
  have hrMem : r ∈ cliqueOf G S v := List.mem_toFinset.mp (Finset.min'_mem C hCne)
  have ⟨hrV, hrS, hrEq⟩ := cliqueOf_eq_finset_of_adj hcl hv hvS hrMem
  refine ⟨r, hrV, ?_, ?_⟩
  · simp only [isCliqueRep, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq]
    refine ⟨hrS, fun u hu => ?_⟩
    have huC : u ∈ C := by
      change u ∈ (cliqueOf G S v).toFinset
      rw [← hrEq, List.mem_toFinset]; exact hu
    exact Finset.min'_le C u huC
  · rw [← List.mem_toFinset, hrEq, List.mem_toFinset]; exact List.mem_cons_self

theorem cliqueRep_unique {G : Graph} {S : List ℕ}
    (hcl : IsClusterGraph (G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ S}))
    {r₁ r₂ : ℕ} (hr₁V : r₁ ∈ G.vertices) (hr₂V : r₂ ∈ G.vertices)
    (hr₁ : isCliqueRep G S r₁ = true) (hr₂ : isCliqueRep G S r₂ = true)
    (hmem : ∃ w, w ∈ cliqueOf G S r₁ ∧ w ∈ cliqueOf G S r₂) : r₁ = r₂ := by
  simp only [isCliqueRep, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at hr₁ hr₂
  obtain ⟨w, hw₁, hw₂⟩ := hmem
  have h1 := cliqueOf_eq_finset_of_adj hcl hr₁V hr₁.1 hw₁
  have h2 := cliqueOf_eq_finset_of_adj hcl hr₂V hr₂.1 hw₂
  have hEq : (cliqueOf G S r₁).toFinset = (cliqueOf G S r₂).toFinset := h1.2.2.symm.trans h2.2.2
  have hr₂in1 : r₂ ∈ cliqueOf G S r₁ := by
    rw [← List.mem_toFinset, hEq, List.mem_toFinset]; exact List.mem_cons_self
  have hr₁in2 : r₁ ∈ cliqueOf G S r₂ := by
    rw [← List.mem_toFinset, ← hEq, List.mem_toFinset]; exact List.mem_cons_self
  have hle1 := hr₁.2 r₂ hr₂in1
  have hle2 := hr₂.2 r₁ hr₁in2
  omega

theorem isHeavyInto_congr {G : Graph} {S : List ℕ} {k s v₁ v₂ : ℕ}
    (heq : (cliqueOf G S v₁).toFinset = (cliqueOf G S v₂).toFinset) :
    isHeavyInto G S k s v₁ = isHeavyInto G S k s v₂ := by
  unfold isHeavyInto
  have h1 : ((cliqueOf G S v₁).filter fun u => G.adjBool s u).length =
      ((cliqueOf G S v₁).toFinset.filter fun u => G.adjBool s u = true).card := by
    rw [← List.toFinset_card_of_nodup ((cliqueOf_nodup G S v₁).filter _)]
    congr 1; ext u; simp
  have h2 : ((cliqueOf G S v₂).filter fun u => G.adjBool s u).length =
      ((cliqueOf G S v₂).toFinset.filter fun u => G.adjBool s u = true).card := by
    rw [← List.toFinset_card_of_nodup ((cliqueOf_nodup G S v₂).filter _)]
    congr 1; ext u; simp
  rw [h1, h2, heq]

/-! ### Case 1 (`d ≥ 6k`) Exact Decision Proof -/

private theorem not_mem_of_isCliqueRep {G : Graph} {S : List ℕ} {r : ℕ}
    (h : isCliqueRep G S r = true) : r ∉ S := by
  simp only [isCliqueRep, List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact h.1

theorem ucee_case1_correct {G₀ : Graph} {S : List ℕ} {k d : ℕ}
    (hG₀ : IsCanonicalGraph G₀) (hk : 1 ≤ k) (_hSnd : S.Nodup)
    (hSsub : ∀ x ∈ S, x ∈ G₀.vertices) (hSlen : S.length ≤ 3 * k)
    (hcl : IsClusterGraph (G₀.induced.induce {v : {x // x ∈ G₀.vertices} | v.1 ∉ S}))
    (hd : 6 * k ≤ d)
    (heeer0 : ∀ v : {x // x ∈ G₀.vertices}, d ≤ G₀.induced.degree v + k ∧
      G₀.induced.degree v ≤ d + k) :
    let reps := G₀.vertices.filter fun r => isCliqueRep G₀ S r
    let okHeavy := S.all fun s => decide ((reps.filter fun r => isHeavyInto G₀ S k s r).length = 1)
    let w := uceeCase1EditCount G₀ S k
    let Gt := uceeCase1Target G₀ S k
    HasUCEESolutionOfSize G₀.induced k (d + 1) ↔
      okHeavy = true ∧ w ≤ k ∧ (Gt.vertices.all fun v => decide (degreeNat Gt v = d)) = true := by
  classical
  intro reps okHeavy w Gt
  have hVnd : G₀.vertices.Nodup := by rw [hG₀.1]; exact List.nodup_range
  have hdv₀ := isCanonicalGraph_distinctVertices hG₀
  have hmemV : ∀ i : ℕ, i < G₀.vertices.length ↔ i ∈ G₀.vertices := by
    intro i; rw [hG₀.1, List.mem_range, List.length_range]
  -- Every clique of G₀ - S has size ≥ 2k + 1 by Lemma \ref{c2k}!
  have hclique_gt : ∀ v ∈ G₀.vertices, v ∉ S → 2 * k + 1 ≤ (cliqueOf G₀ S v).length := by
    intro v hv hvS
    let Sfin : Finset {x // x ∈ G₀.vertices} := Finset.univ.filter fun x => x.1 ∈ S
    have hScard : Sfin.card ≤ 3 * k := by
      have hle : Sfin.card ≤ S.toFinset.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun x hx => List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h)
      exact hle.trans ((List.toFinset_card_le S).trans hSlen)
    let Cfin : Finset {x // x ∈ G₀.vertices} :=
      Finset.univ.filter fun x => x.1 ∈ cliqueOf G₀ S v
    have hCcard : Cfin.card = (cliqueOf G₀ S v).length := by
      rw [← List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S v)]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx
        have hx' := cliqueOf_eq_finset_of_adj hcl hv hvS (List.mem_toFinset.mp hx)
        exact ⟨⟨x, hx'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩, rfl⟩
    have hgt := ucee_case1_clique_gt_2k (G := G₀.induced) (S := Sfin) (k := k) (d := d)
      hScard hd (fun x => (heeer0 x).1)
      (C := Cfin) ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons_self⟩⟩
      (fun x hxC u huS hxu => by
        have hxMem : x.1 ∈ cliqueOf G₀ S v := (Finset.mem_filter.mp hxC).2
        have hx' := cliqueOf_eq_finset_of_adj hcl hv hvS hxMem
        have huS' : u.1 ∉ S := fun h => huS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have huInX : u.1 ∈ cliqueOf G₀ S x.1 :=
          (cliqueOf_mem_iff G₀ S x.1 u.1).mpr (Or.inr ⟨u.2, hxu, huS'⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← List.mem_toFinset, ← hx'.2.2, List.mem_toFinset]; exact huInX)
    omega
  have hadjComm : ∀ a b : ℕ, G₀.adjBool a b = G₀.adjBool b a := fun a b => by
    rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff, SimpleGraph.adj_comm]
  -- Adjacency of Gt is symmetric and matches uceeCase1Adj on G₀.vertices!
  have hAdjSymm : ∀ a b : ℕ, uceeCase1Adj G₀ S k a b = uceeCase1Adj G₀ S k b a := by
    intro a b
    unfold uceeCase1Adj
    by_cases hab : a = b
    · subst hab; simp
    · have h1 : (a == b) = false := beq_false_of_ne hab
      have h2 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp only [List.contains_eq_mem, decide_eq_true ha, decide_eq_true hb, Bool.not_true,
          Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true, Bool.and_eq_true]
        exact ⟨fun ⟨v, hv, ⟨h1, h2⟩, h3⟩ => ⟨v, hv, ⟨h1, h3⟩, h2⟩,
          fun ⟨v, hv, ⟨h1, h2⟩, h3⟩ => ⟨v, hv, ⟨h1, h3⟩, h2⟩⟩
      · simp [List.contains_eq_mem, ha, hb]
      · simp [List.contains_eq_mem, ha, hb]
      · simp [List.contains_eq_mem, ha, hb, hadjComm]
  have hGt_adj : ∀ a b : {x // x ∈ G₀.vertices},
      Gt.induced.Adj a b ↔ uceeCase1Adj G₀ S k a.1 b.1 = true := by
    intro a b
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, Gt, uceeCase1Target, List.mem_flatMap,
      List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨i, _, j, ⟨_, _, hadj⟩, hi, hj⟩ | ⟨i, _, j, ⟨_, _, hadj⟩, hi, hj⟩⟩
      · subst hi; subst hj; exact hadj
      · subst hi; subst hj; rw [hAdjSymm]; exact hadj
    · intro hadj
      have hne : a.1 ≠ b.1 := by
        intro h; rw [h] at hadj; simp [uceeCase1Adj] at hadj
      refine ⟨hne, ?_⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨a.1, (hmemV a.1).mpr a.2, b.1, ⟨(hmemV b.1).mpr b.2, hlt, hadj⟩, rfl, rfl⟩
      · rw [hAdjSymm] at hadj
        exact Or.inr ⟨b.1, (hmemV b.1).mpr b.2, a.1, ⟨(hmemV a.1).mpr a.2, hgt, hadj⟩, rfl, rfl⟩
  -- Symmetric difference size between G₀ and Gt equals w!
  let Fdiff : Finset (Sym2 {x // x ∈ G₀.vertices}) :=
    Finset.univ.filter fun e => (e ∈ G₀.induced.edgeSet) ≠ (e ∈ Gt.induced.edgeSet)
  have hFdiff_card : Fdiff.card = w := by
    let pairs := (List.range G₀.vertices.length).flatMap fun i =>
      ((List.range G₀.vertices.length).filter fun j =>
        decide (i < j) && (G₀.adjBool i j != uceeCase1Adj G₀ S k i j)).map fun j => (i, j)
    have hp_len : pairs.length = w := by
      simp only [pairs, w, uceeCase1EditCount, List.length_flatMap]
      congr 1; refine List.map_congr_left fun i _ => ?_; simp
    have hp_nd : pairs.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
        List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij e h1 h2 => ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2; exact hij (Prod.mk.inj heq).1.symm
    rw [← hp_len, ← List.toFinset_card_of_nodup hp_nd]
    symm
    refine Finset.card_bij
      (fun p hp =>
        have hp' := List.mem_toFinset.mp hp
        have hmem : p.1 < G₀.vertices.length ∧ p.2 < G₀.vertices.length := by
          simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, decide_eq_true_eq] at hp'
          obtain ⟨i, hi, j, ⟨hj, _, _⟩, heq⟩ := hp'
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hi, hj⟩
        s(⟨p.1, (hmemV p.1).mp hmem.1⟩, ⟨p.2, (hmemV p.2).mp hmem.2⟩)) ?_ ?_ ?_
    · intro p hp
      have hp' := List.mem_toFinset.mp hp
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp'
      obtain ⟨i, hi, j, ⟨hj, hij, hne⟩, rfl⟩ := hp'
      simp only [Fdiff, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
        Graph.induced_adj]
      intro hiff
      apply hne
      rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff]
      exact (iff_of_eq hiff).trans (hGt_adj ⟨i, (hmemV i).mp hi⟩ ⟨j, (hmemV j).mp hj⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt : ∀ p ∈ pairs.toFinset, p.1 < p.2 := by
        intro p hp
        have hp' := List.mem_toFinset.mp hp
        simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq] at hp'
        obtain ⟨i, _, j, ⟨_, hij, _⟩, rfl⟩ := hp'
        exact hij
      have h1 := hlt p₁ hp₁
      have h2 := hlt p₂ hp₂
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Fdiff, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
          Graph.induced_adj] at he
        have huv : u.1 ≠ v.1 := by
          intro h
          have heq : u = v := Subtype.ext h
          subst heq
          apply he
          exact propext ⟨fun h0 => absurd h0 (G₀.toSimpleGraph.loopless.irrefl u.1),
            fun h1 => absurd h1 (Gt.induced.loopless.irrefl u)⟩
        have hdiff : G₀.adjBool u.1 v.1 ≠ uceeCase1Adj G₀ S k u.1 v.1 := by
          intro h
          apply he
          exact propext ((Graph.adjBool_eq_true_iff _ _ _).symm.trans
            ((congrArg (· = true) h).to_iff.trans (hGt_adj u v).symm))
        rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
        · refine ⟨(u.1, v.1), ?_, rfl⟩
          rw [List.mem_toFinset]
          simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          exact ⟨u.1, (hmemV u.1).mpr u.2, v.1, ⟨(hmemV v.1).mpr v.2, hlt, hdiff⟩, rfl⟩
        · refine ⟨(v.1, u.1), ?_, Sym2.eq_swap⟩
          rw [List.mem_toFinset]
          simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          refine ⟨v.1, (hmemV v.1).mpr v.2, u.1, ⟨(hmemV u.1).mpr u.2, hgt, ?_⟩, rfl⟩
          rw [hadjComm, hAdjSymm]; exact hdiff
  -- Now prove the equivalence!
  constructor
  · rintro ⟨F, hFnd, hFcard, hU⟩
    set H := SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F : Set _))
    have hclH : IsClusterGraph H := hU.1
    -- Step 1: Every clique C of G₀ - S stays together in H, and distinct cliques stay separate!
    have hC_stays : ∀ v ∈ G₀.vertices, v ∉ S → ∀ a b : {x // x ∈ G₀.vertices},
        a.1 ∈ cliqueOf G₀ S v → b.1 ∈ cliqueOf G₀ S v → a ≠ b → H.Adj a b := by
      intro v hv hvS a b ha hb hab
      let Cfin : Finset {x // x ∈ G₀.vertices} :=
        Finset.univ.filter fun x => x.1 ∈ cliqueOf G₀ S v
      have hCcl : G₀.induced.IsClique (Cfin : Set _) := by
        intro x hx y hy hxy
        exact cliqueOf_isClique hcl hv hvS x.1 (Finset.mem_filter.mp hx).2
          y.1 (Finset.mem_filter.mp hy).2 (fun h => hxy (Subtype.ext h))
      have hCsz : 2 * k + 1 ≤ Cfin.card := by
        have hcardEq : Cfin.card = (cliqueOf G₀ S v).length := by
          rw [← List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S v)]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx
            have hx' := cliqueOf_eq_finset_of_adj hcl hv hvS (List.mem_toFinset.mp hx)
            exact ⟨⟨x, hx'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩,
              rfl⟩
        rw [hcardEq]; exact hclique_gt v hv hvS
      exact clique_stays_together_of_ucee hk hFcard hclH hCcl hCsz a
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) b
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) hab
    have hC_sep : ∀ u v : {x // x ∈ G₀.vertices}, u.1 ∉ S → v.1 ∉ S →
        ¬ G₀.induced.Adj u v → u ≠ v → ¬ H.Adj u v := by
      intro u v huS hvS hnadj huv
      let C₁ : Finset {x // x ∈ G₀.vertices} :=
        Finset.univ.filter fun x => x.1 ∈ cliqueOf G₀ S u.1
      let C₂ : Finset {x // x ∈ G₀.vertices} :=
        Finset.univ.filter fun x => x.1 ∈ cliqueOf G₀ S v.1
      have hdisj : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have h1 := cliqueOf_eq_finset_of_adj hcl u.2 huS (Finset.mem_filter.mp hw₁).2
        have h2 := cliqueOf_eq_finset_of_adj hcl v.2 hvS (Finset.mem_filter.mp hw₂).2
        have hvIn1 : v.1 ∈ cliqueOf G₀ S u.1 := by
          rw [← List.mem_toFinset, ← h1.2.2, h2.2.2, List.mem_toFinset]; exact List.mem_cons_self
        rcases (cliqueOf_mem_iff G₀ S u.1 v.1).mp hvIn1 with h | ⟨_, hadj, _⟩
        · exact huv (Subtype.ext h.symm)
        · exact hnadj hadj
      have hno : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G₀.induced.Adj a b := by
        intro a ha b hb hab
        have ha' := cliqueOf_eq_finset_of_adj hcl u.2 huS (Finset.mem_filter.mp ha).2
        have hb' := cliqueOf_eq_finset_of_adj hcl v.2 hvS (Finset.mem_filter.mp hb).2
        have hbInA : b.1 ∈ cliqueOf G₀ S a.1 :=
          (cliqueOf_mem_iff G₀ S a.1 b.1).mpr (Or.inr ⟨b.2, hab, hb'.2.1⟩)
        have hbIn1 : b.1 ∈ cliqueOf G₀ S u.1 := by
          rw [← List.mem_toFinset, ← ha'.2.2, List.mem_toFinset]; exact hbInA
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbIn1⟩) hb
      have hcardEq : ∀ w : {x // x ∈ G₀.vertices}, w.1 ∉ S →
          (Finset.univ.filter fun x : {y // y ∈ G₀.vertices} => x.1 ∈ cliqueOf G₀ S w.1).card =
            (cliqueOf G₀ S w.1).length := by
        intro w hwS
        rw [← List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S w.1)]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro x hx
          have hx' := cliqueOf_eq_finset_of_adj hcl w.2 hwS (List.mem_toFinset.mp hx)
          exact ⟨⟨x, hx'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩,
            rfl⟩
      exact distinct_cliques_stay_separate_of_ucee hk hFcard hclH
        (fun x hx y hy hxy => cliqueOf_isClique hcl u.2 huS x.1 (Finset.mem_filter.mp hx).2
          y.1 (Finset.mem_filter.mp hy).2 (fun h => hxy (Subtype.ext h)))
        (fun x hx y hy hxy => cliqueOf_isClique hcl v.2 hvS x.1 (Finset.mem_filter.mp hx).2
          y.1 (Finset.mem_filter.mp hy).2 (fun h => hxy (Subtype.ext h)))
        (by rw [hcardEq u huS]; exact hclique_gt u.1 u.2 huS)
        (by rw [hcardEq v hvS]; exact hclique_gt v.1 v.2 hvS)
        hdisj hno u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons_self⟩)
        v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons_self⟩)
    -- Step 2: For s ∈ S and v ∉ S: H.Adj s v ↔ isHeavyInto G₀ S k s v = true!
    have hs_adj_iff : ∀ s v : {x // x ∈ G₀.vertices}, s.1 ∈ S → v.1 ∉ S →
        (H.Adj s v ↔ isHeavyInto G₀ S k s.1 v.1 = true) := by
      intro s v hsS hvS
      let Clist := cliqueOf G₀ S v.1
      have hCge := hclique_gt v.1 v.2 hvS
      have hCsubV : ∀ u ∈ Clist, u ∈ G₀.vertices := fun u hu =>
        (cliqueOf_eq_finset_of_adj hcl v.2 hvS hu).1
      have hsv_ne : ∀ u ∈ Clist, s.1 ≠ u := fun u hu h =>
        (cliqueOf_eq_finset_of_adj hcl v.2 hvS hu).2.1 (h ▸ hsS)
      constructor
      · intro hsvH
        -- Since H is a cluster graph and Clist stays a clique in H, s is H-adjacent to ALL u ∈
        -- Clist!
        have hallH : ∀ u ∈ Clist, ∀ huV : u ∈ G₀.vertices, H.Adj s ⟨u, huV⟩ := by
          intro u hu huV
          by_cases huv : u = v.1
          · subst huv; exact hsvH
          · exact isClusterGraph_iff_adj_trans.mp hclH s v ⟨u, huV⟩
              (fun h => hsv_ne u hu (congrArg Subtype.val h)) hsvH
              (hC_stays v.1 v.2 hvS v ⟨u, huV⟩ List.mem_cons_self hu
                (fun h => huv (congrArg Subtype.val h).symm))
        -- Every non-neighbor u ∈ Clist of s in G₀ must have s(s, u) ∈ F, so ≤ k non-neighbors!
        let nonNb := Clist.filter fun u => !G₀.adjBool s.1 u
        have hnonNb_le : nonNb.length ≤ F.card := by
          rw [← List.toFinset_card_of_nodup ((cliqueOf_nodup G₀ S v.1).filter _)]
          refine Finset.card_le_card_of_injOn
            (fun u => if h : u ∈ nonNb then s(s, ⟨u, hCsubV u (List.mem_of_mem_filter h)⟩) else
              s(s, s)) ?_ ?_
          · intro u hu
            have hu' := List.mem_toFinset.mp hu
            dsimp only
            rw [dite_eq_left hu']
            have h1 := List.mem_filter.mp hu'
            have hH := hallH u h1.1 (hCsubV u h1.1)
            rw [SimpleGraph.fromEdgeSet_adj] at hH
            rcases hH.1 with ⟨hG, _⟩ | ⟨hF, _⟩
            · exfalso
              have hfalse : G₀.adjBool s.1 u = false := by simpa using h1.2
              exact (Graph.adjBool_eq_false_iff G₀ s.1 u).mp hfalse hG
            · exact hF
          · intro u₁ hu₁ u₂ hu₂ heq
            have hu₁' := List.mem_toFinset.mp hu₁
            have hu₂' := List.mem_toFinset.mp hu₂
            dsimp only at heq
            rw [dite_eq_left hu₁', dite_eq_left hu₂'] at heq
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk, Subtype.mk.injEq] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd (congrArg Subtype.val h) (hsv_ne u₂ (List.mem_of_mem_filter hu₂'))
        have hsplit : (Clist.filter fun u => G₀.adjBool s.1 u).length + nonNb.length =
            Clist.length := by
          change (Clist.filter fun u => G₀.adjBool s.1 u).length +
            (Clist.filter fun u => !G₀.adjBool s.1 u).length = Clist.length
          induction Clist with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filter]
            cases G₀.adjBool s.1 x <;> simp <;> omega
        have hClen : Clist.length = (cliqueOf G₀ S v.1).length := rfl
        unfold isHeavyInto
        rw [decide_eq_true_eq]
        change k + 1 ≤ (Clist.filter fun u => G₀.adjBool s.1 u).length
        omega
      · intro hheavy
        by_contra hnH
        -- Since H is cluster and Clist stays a clique in H, s is H-adjacent to NO u ∈ Clist!
        have hnoneH : ∀ u ∈ Clist, ∀ huV : u ∈ G₀.vertices, ¬ H.Adj s ⟨u, huV⟩ := by
          intro u hu huV hsuH
          by_cases huv : u = v.1
          · subst huv; exact hnH hsuH
          · exact hnH (isClusterGraph_iff_adj_trans.mp hclH s ⟨u, huV⟩ v
              (fun h => hsv_ne v.1 List.mem_cons_self (congrArg Subtype.val h)) hsuH
              (hC_stays v.1 v.2 hvS ⟨u, huV⟩ v hu List.mem_cons_self
                (fun h => huv (congrArg Subtype.val h))))
        let nb := Clist.filter fun u => G₀.adjBool s.1 u
        have hnb_le : nb.length ≤ F.card := by
          rw [← List.toFinset_card_of_nodup ((cliqueOf_nodup G₀ S v.1).filter _)]
          refine Finset.card_le_card_of_injOn
            (fun u => if h : u ∈ nb then s(s, ⟨u, hCsubV u (List.mem_of_mem_filter h)⟩) else
              s(s, s)) ?_ ?_
          · intro u hu
            have hu' := List.mem_toFinset.mp hu
            dsimp only
            rw [dite_eq_left hu']
            have h1 := List.mem_filter.mp hu'
            have hG : G₀.induced.Adj s ⟨u, hCsubV u h1.1⟩ :=
              (Graph.adjBool_eq_true_iff _ _ _).mp h1.2
            by_contra hnotF
            exact hnoneH u h1.1 (hCsubV u h1.1)
              (by
                rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨Or.inl ⟨hG, hnotF⟩, fun h => hsv_ne u h1.1 (congrArg Subtype.val h)⟩)
          · intro u₁ hu₁ u₂ hu₂ heq
            have hu₁' := List.mem_toFinset.mp hu₁
            have hu₂' := List.mem_toFinset.mp hu₂
            dsimp only at heq
            rw [dite_eq_left hu₁', dite_eq_left hu₂'] at heq
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk, Subtype.mk.injEq] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd (congrArg Subtype.val h) (hsv_ne u₂ (List.mem_of_mem_filter hu₂'))
        unfold isHeavyInto at hheavy
        rw [decide_eq_true_eq] at hheavy
        change k + 1 ≤ nb.length at hheavy
        omega
    -- Step 3: Every s ∈ S is heavy into EXACTLY ONE representative r ∈ reps!
    have hokH : okHeavy = true := by
      simp only [okHeavy, List.all_eq_true, decide_eq_true_eq]
      intro s hsS
      have hsV : s ∈ G₀.vertices := hSsub s hsS
      -- At least one rep (else s has H-degree ≤ |S| - 1 < d!)
      have hex1 : ∃ r ∈ reps, isHeavyInto G₀ S k s r = true := by
        by_contra hno
        push Not at hno
        have hHdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 ⟨s, hsV⟩
        have hsubS : H.neighborFinset ⟨s, hsV⟩ ⊆ Finset.univ.filter fun u => u.1 ∈ S := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra huS
          obtain ⟨r, hrV, hrRep, huInR⟩ := exists_cliqueRep hcl u.2 huS
          have hheavyU := (hs_adj_iff ⟨s, hsV⟩ u hsS huS).mp hu
          have hEq := (cliqueOf_eq_finset_of_adj hcl hrV
            (not_mem_of_isCliqueRep hrRep) huInR).2.2
          have hheavyR : isHeavyInto G₀ S k s r = true := by
            rw [← isHeavyInto_congr hEq]; exact hheavyU
          exact hno r (List.mem_filter.mpr ⟨hrV, hrRep⟩) hheavyR
        have hScard : (Finset.univ.filter fun u : {x // x ∈ G₀.vertices} => u.1 ∈ S).card ≤
          3 * k := by
          have hle : (Finset.univ.filter fun u : {x // x ∈ G₀.vertices} => u.1 ∈ S).card ≤
              S.toFinset.card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun x hx => List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
              (fun _ _ _ _ h => Subtype.ext h)
          exact hle.trans ((List.toFinset_card_le S).trans hSlen)
        have hle := Finset.card_le_card hsubS
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        omega
      -- At most one rep (by transitivity of H and hC_sep!)
      have huniq : ∀ r₁ ∈ reps.filter (fun r => isHeavyInto G₀ S k s r),
          ∀ r₂ ∈ reps.filter (fun r => isHeavyInto G₀ S k s r), r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂
        by_contra hne
        simp only [reps, List.mem_filter] at hr₁ hr₂
        have hr₁S : r₁ ∉ S := not_mem_of_isCliqueRep hr₁.1.2
        have hr₂S : r₂ ∉ S := not_mem_of_isCliqueRep hr₂.1.2
        have hsr1 : H.Adj ⟨s, hsV⟩ ⟨r₁, hr₁.1.1⟩ :=
          (hs_adj_iff ⟨s, hsV⟩ ⟨r₁, hr₁.1.1⟩ hsS hr₁S).mpr hr₁.2
        have hsr2 : H.Adj ⟨s, hsV⟩ ⟨r₂, hr₂.1.1⟩ :=
          (hs_adj_iff ⟨s, hsV⟩ ⟨r₂, hr₂.1.1⟩ hsS hr₂S).mpr hr₂.2
        have hr12H : H.Adj ⟨r₁, hr₁.1.1⟩ ⟨r₂, hr₂.1.1⟩ :=
          isClusterGraph_iff_adj_trans.mp hclH ⟨r₁, hr₁.1.1⟩ ⟨s, hsV⟩ ⟨r₂, hr₂.1.1⟩
            (fun h => hne (congrArg Subtype.val h)) hsr1.symm hsr2
        have hnG : ¬ G₀.induced.Adj ⟨r₁, hr₁.1.1⟩ ⟨r₂, hr₂.1.1⟩ := by
          intro hadj
          have hr2in1 : r₂ ∈ cliqueOf G₀ S r₁ :=
            (cliqueOf_mem_iff G₀ S r₁ r₂).mpr (Or.inr ⟨hr₂.1.1, hadj, hr₂S⟩)
          exact hne (cliqueRep_unique hcl hr₁.1.1 hr₂.1.1 hr₁.1.2 hr₂.1.2
            ⟨r₂, hr2in1, List.mem_cons_self⟩)
        exact hC_sep ⟨r₁, hr₁.1.1⟩ ⟨r₂, hr₂.1.1⟩ hr₁S hr₂S hnG
          (fun h => hne (congrArg Subtype.val h)) hr12H
      obtain ⟨r₀, hr₀R, hr₀H⟩ := hex1
      have hndF : (reps.filter fun r => isHeavyInto G₀ S k s r).Nodup := (hVnd.filter _).filter _
      rw [← List.toFinset_card_of_nodup hndF]
      have hsing : (reps.filter fun r => isHeavyInto G₀ S k s r).toFinset = {r₀} := by
        ext r
        simp only [List.mem_toFinset, Finset.mem_singleton]
        constructor
        · intro hr; exact huniq r hr r₀ (List.mem_filter.mpr ⟨hr₀R, hr₀H⟩)
        · rintro rfl; exact List.mem_filter.mpr ⟨hr₀R, hr₀H⟩
      rw [hsing]; rfl
    -- Step 4: H = Gt.induced!
    have hHeq : H = Gt.induced := by
      ext a b
      rw [hGt_adj]
      by_cases hab : a = b
      · subst hab; simp [uceeCase1Adj]
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        unfold uceeCase1Adj
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [beq_false_of_ne hne]))]
        by_cases haS : a.1 ∈ S <;> by_cases hbS : b.1 ∈ S
        · simp only [List.contains_eq_mem, decide_eq_true haS, decide_eq_true hbS, Bool.not_true,
            Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · intro habH
            have haEx : ∃ r ∈ reps, isHeavyInto G₀ S k a.1 r = true := by
              have hlen1 := (List.all_eq_true.mp hokH a.1 haS)
              rw [decide_eq_true_eq] at hlen1
              obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos
                (by omega : 0 < (reps.filter fun r => isHeavyInto G₀ S k a.1 r).length)
              exact ⟨r, (List.mem_filter.mp hr).1, (List.mem_filter.mp hr).2⟩
            obtain ⟨r, hrR, hrHa⟩ := haEx
            have hrV : r ∈ G₀.vertices := (List.mem_filter.mp hrR).1
            have hrS : r ∉ S := not_mem_of_isCliqueRep (List.mem_filter.mp hrR).2
            have harH := (hs_adj_iff a ⟨r, hrV⟩ haS hrS).mpr hrHa
            have hbrH : H.Adj b ⟨r, hrV⟩ :=
              isClusterGraph_iff_adj_trans.mp hclH b a ⟨r, hrV⟩
                (fun h => hrS (by have hval : b.1 = r := congrArg Subtype.val h; exact hval ▸ hbS))
                habH.symm harH
            exact ⟨r, hrV, ⟨hrS, hrHa⟩, (hs_adj_iff b ⟨r, hrV⟩ hbS hrS).mp hbrH⟩
          · rintro ⟨v, hvV, ⟨hvS, hvHa⟩, hvHb⟩
            have havH := (hs_adj_iff a ⟨v, hvV⟩ haS hvS).mpr hvHa
            have hbvH := (hs_adj_iff b ⟨v, hvV⟩ hbS hvS).mpr hvHb
            exact isClusterGraph_iff_adj_trans.mp hclH a ⟨v, hvV⟩ b hab havH hbvH.symm
        · simp only [List.contains_eq_mem, decide_eq_true haS, decide_eq_false hbS, Bool.not_true,
            Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          exact hs_adj_iff a b haS hbS
        · simp only [List.contains_eq_mem, decide_eq_false haS, decide_eq_true hbS, Bool.not_true,
            Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [SimpleGraph.adj_comm]; exact hs_adj_iff b a hbS haS
        · simp only [List.contains_eq_mem, decide_eq_false haS, decide_eq_false hbS, Bool.not_false,
            Bool.and_self, ↓reduceIte, Graph.adjBool_eq_true_iff]
          constructor
          · intro habH
            by_contra hnG
            exact hC_sep a b haS hbS hnG hab habH
          · intro habG
            have hbInA : b.1 ∈ cliqueOf G₀ S a.1 :=
              (cliqueOf_mem_iff G₀ S a.1 b.1).mpr (Or.inr ⟨b.2, habG, hbS⟩)
            exact hC_stays a.1 a.2 haS a b List.mem_cons_self hbInA hab
    -- Step 5: Fdiff ⊆ F ⇒ w ≤ k, and Gt has all degrees equal to d!
    have hFdiff_sub : Fdiff ⊆ F := by
      intro e he
      simp only [Fdiff, Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with
      | _ u v =>
        by_contra hnotF
        apply he
        apply propext
        have h1 : (s(u, v) ∈ Gt.induced.edgeSet) ↔ H.Adj u v := by
          change Gt.induced.Adj u v ↔ H.Adj u v
          rw [hHeq]
        rw [h1, SimpleGraph.mem_edgeSet]
        simp only [H, SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
          Finset.mem_coe]
        by_cases huv : G₀.induced.Adj u v
        · have hne : u ≠ v := G₀.induced.ne_of_adj huv
          exact ⟨fun _ => ⟨Or.inl ⟨huv, hnotF⟩, hne⟩, fun _ => huv⟩
        · exact ⟨fun h => absurd h huv, fun h => by
            rcases h.1 with ⟨hG, _⟩ | ⟨hF, _⟩
            · exact absurd hG huv
            · exact absurd hF hnotF⟩
    refine ⟨hokH, by rw [← hFdiff_card]; exact (Finset.card_le_card hFdiff_sub).trans hFcard, ?_⟩
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro v hv
    have hv' : v ∈ G₀.vertices := hv
    rw [degreeNat_eq_degree Gt ⟨v, hv⟩]
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 ⟨v, hv'⟩
    have hdegEq : Gt.induced.degree ⟨v, hv⟩ = H.degree ⟨v, hv'⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij
        (fun (w : {x // x ∈ Gt.vertices}) _ => (⟨w.1, w.2⟩ : {x // x ∈ G₀.vertices}))
        (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h)) (fun w hw => ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact (congrFun (congrFun (congrArg SimpleGraph.Adj hHeq) ⟨v, hv'⟩) ⟨w.1, w.2⟩).symm.mp hw
      · refine ⟨⟨w.1, w.2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact (congrFun (congrFun (congrArg SimpleGraph.Adj hHeq) ⟨v, hv'⟩) w).mp hw
    omega
  · rintro ⟨hokH, hwle, hallDeg⟩
    -- Construct F := Fdiff; prove Gt.induced is a cluster graph of degree d!
    have hGt_cl : IsClusterGraph Gt.induced := by
      rw [isClusterGraph_iff_adj_trans]
      -- Each vertex x has a unique associated rep r(x) ∈ reps:
      -- for x ∉ S it's its clique rep; for x ∈ S it's its unique heavy rep from okHeavy!
      -- Two distinct vertices are adjacent in Gt iff they have the same rep!
      have hrep_map : ∀ x : {v // v ∈ G₀.vertices}, ∃ r ∈ reps,
          ∀ y : {v // v ∈ G₀.vertices}, x ≠ y →
            (Gt.induced.Adj x y ↔
              (y.1 ∉ S ∧ y.1 ∈ cliqueOf G₀ S r) ∨
              (y.1 ∈ S ∧ isHeavyInto G₀ S k y.1 r = true)) := by
        intro x
        by_cases hxS : x.1 ∈ S
        · have hlen1 := List.all_eq_true.mp hokH x.1 hxS
          rw [decide_eq_true_eq] at hlen1
          obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos
            (by omega : 0 < (reps.filter fun r => isHeavyInto G₀ S k x.1 r).length)
          have hrR := (List.mem_filter.mp hr).1
          have hrH := (List.mem_filter.mp hr).2
          have hrV : r ∈ G₀.vertices := (List.mem_filter.mp hrR).1
          have hrRep : isCliqueRep G₀ S r = true := (List.mem_filter.mp hrR).2
          have hrS : r ∉ S := not_mem_of_isCliqueRep hrRep
          have huniqR : ∀ r' ∈ reps, isHeavyInto G₀ S k x.1 r' = true → r' = r := by
            intro r' hr'R hr'H
            have hndF : (reps.filter fun q => isHeavyInto G₀ S k x.1 q).Nodup :=
              (hVnd.filter _).filter _
            have h1 : r ∈ (reps.filter fun q => isHeavyInto G₀ S k x.1 q).toFinset :=
              List.mem_toFinset.mpr hr
            have h2 : r' ∈ (reps.filter fun q => isHeavyInto G₀ S k x.1 q).toFinset :=
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr'R, hr'H⟩)
            have hcard1 : (reps.filter fun q => isHeavyInto G₀ S k x.1 q).toFinset.card = 1 := by
              rw [List.toFinset_card_of_nodup hndF]; exact hlen1
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
            rw [hz, Finset.mem_singleton] at h1 h2
            exact h2.trans h1.symm
          refine ⟨r, hrR, fun y hxy => ?_⟩
          rw [hGt_adj]
          unfold uceeCase1Adj
          rw [ite_eq_right_of_eq_false _ _
            (eq_false (by simp [beq_false_of_ne (fun h => hxy (Subtype.ext h))]))]
          by_cases hyS : y.1 ∈ S
          · simp only [List.contains_eq_mem, decide_eq_true hxS, Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              hyS, not_true_eq_false, false_and, true_and, false_or, decide_true]
            constructor
            · rintro ⟨v, hvV, ⟨hvS, hvHx⟩, hvHy⟩
              obtain ⟨r', hr'V, hr'Rep, hvInR'⟩ := exists_cliqueRep hcl hvV hvS
              have hEq := (cliqueOf_eq_finset_of_adj hcl hr'V
                (not_mem_of_isCliqueRep hr'Rep) hvInR').2.2
              have hr'Hx : isHeavyInto G₀ S k x.1 r' = true := by
                rw [← isHeavyInto_congr hEq]; exact hvHx
              have hr'Eq := huniqR r' (List.mem_filter.mpr ⟨hr'V, hr'Rep⟩) hr'Hx
              subst hr'Eq
              rw [← isHeavyInto_congr hEq]; exact hvHy
            · intro hyHr
              exact ⟨r, hrV, ⟨hrS, hrH⟩, hyHr⟩
          · simp only [List.contains_eq_mem, decide_eq_true hxS, Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              hyS, not_false_eq_true, true_and, false_and, or_false, decide_false]
            constructor
            · intro hxyH
              obtain ⟨r', hr'V, hr'Rep, hyInR'⟩ := exists_cliqueRep hcl y.2 hyS
              have hEq := (cliqueOf_eq_finset_of_adj hcl hr'V
                (not_mem_of_isCliqueRep hr'Rep) hyInR').2.2
              have hr'Hx : isHeavyInto G₀ S k x.1 r' = true := by
                rw [← isHeavyInto_congr hEq]; exact hxyH
              have hr'Eq := huniqR r' (List.mem_filter.mpr ⟨hr'V, hr'Rep⟩) hr'Hx
              rwa [← hr'Eq]
            · intro hyInR
              have hEq := (cliqueOf_eq_finset_of_adj hcl hrV hrS hyInR).2.2
              rw [isHeavyInto_congr hEq]; exact hrH
        · obtain ⟨r, hrV, hrRep, hxInR⟩ := exists_cliqueRep hcl x.2 hxS
          have hrS : r ∉ S := not_mem_of_isCliqueRep hrRep
          have hEqX := (cliqueOf_eq_finset_of_adj hcl hrV hrS hxInR).2.2
          refine ⟨r, List.mem_filter.mpr ⟨hrV, hrRep⟩, fun y hxy => ?_⟩
          rw [hGt_adj]
          unfold uceeCase1Adj
          rw [ite_eq_right_of_eq_false _ _
            (eq_false (by simp [beq_false_of_ne (fun h => hxy (Subtype.ext h))]))]
          by_cases hyS : y.1 ∈ S
          · simp only [List.contains_eq_mem, decide_eq_false hxS, hyS, decide_true, Bool.not_true,
              Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
              not_true_eq_false, false_and, true_and, false_or]
            rw [isHeavyInto_congr hEqX]
          · simp only [List.contains_eq_mem, decide_eq_false hxS, hyS, decide_false,
              Bool.not_false, Bool.and_self, ↓reduceIte, Graph.adjBool_eq_true_iff,
              not_false_eq_true, true_and, false_and, or_false]
            constructor
            · intro hxyG
              have hyInX : y.1 ∈ cliqueOf G₀ S x.1 :=
                (cliqueOf_mem_iff G₀ S x.1 y.1).mpr (Or.inr ⟨y.2, hxyG, hyS⟩)
              rw [← List.mem_toFinset, ← hEqX, List.mem_toFinset]; exact hyInX
            · intro hyInR
              exact cliqueOf_isClique hcl hrV hrS x.1 hxInR y.1 hyInR
                (fun h => hxy (Subtype.ext h))
      intro u v w huw huv hvw
      obtain ⟨rv, hrvR, hrv⟩ := hrep_map v
      have huv_ne : u ≠ v := Gt.induced.ne_of_adj huv
      have hvw_ne : v ≠ w := Gt.induced.ne_of_adj hvw
      have huP := (hrv u huv_ne.symm).mp huv.symm
      have hwP := (hrv w hvw_ne).mp hvw
      have hrvV : rv ∈ G₀.vertices := (List.mem_filter.mp hrvR).1
      have hrvRep : isCliqueRep G₀ S rv = true := (List.mem_filter.mp hrvR).2
      have hrvS : rv ∉ S := not_mem_of_isCliqueRep hrvRep
      refine (hGt_adj u w).mpr ?_
      unfold uceeCase1Adj
      rw [ite_eq_right_of_eq_false _ _
        (eq_false (by simp [beq_false_of_ne (fun h => huw (Subtype.ext h))]))]
      rcases huP with ⟨huS, huIn⟩ | ⟨huS, huH⟩ <;> rcases hwP with ⟨hwS, hwIn⟩ | ⟨hwS, hwH⟩
      · simp only [List.contains_eq_mem, decide_eq_false huS, decide_eq_false hwS, Bool.not_false,
          Bool.and_self, ↓reduceIte, Graph.adjBool_eq_true_iff]
        exact cliqueOf_isClique hcl hrvV hrvS u.1 huIn w.1 hwIn (fun h => huw (Subtype.ext h))
      · simp only [List.contains_eq_mem, decide_eq_false huS, decide_eq_true hwS, Bool.not_true,
          Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rw [isHeavyInto_congr (cliqueOf_eq_finset_of_adj hcl hrvV hrvS huIn).2.2]; exact hwH
      · simp only [List.contains_eq_mem, decide_eq_true huS, decide_eq_false hwS, Bool.not_true,
          Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rw [isHeavyInto_congr (cliqueOf_eq_finset_of_adj hcl hrvV hrvS hwIn).2.2]; exact huH
      · simp only [List.contains_eq_mem, decide_eq_true huS, decide_eq_true hwS, Bool.not_true,
          Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨rv, hrvV, ⟨hrvS, huH⟩, hwH⟩
    have hGt_U : IsUniformClusterGraphOfSize Gt.induced (d + 1) := by
      rw [isUniformClusterGraphOfSize_iff_cluster_and_deg]
      refine ⟨hGt_cl, fun v => ?_⟩
      have h1 := List.all_eq_true.mp hallDeg v.1 v.2
      rw [decide_eq_true_eq, degreeNat_eq_degree Gt v] at h1
      omega
    refine ⟨Fdiff, ?_, by rw [hFdiff_card]; exact hwle, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Fdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeSet] at he
        simp only [Sym2.mk_isDiag_iff]
        intro h; subst h
        exact he (propext ⟨fun h => absurd h (G₀.induced.loopless.irrefl _),
          fun h => absurd h (Gt.induced.loopless.irrefl _)⟩)
    · have heq : SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (Fdiff : Set _)) = Gt.induced := by
        ext a b
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
          Finset.mem_coe, Fdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem2 : (s(a, b) ∈ Gt.induced.edgeSet) ↔ Gt.induced.Adj a b := Iff.rfl
        rw [hmem2]
        by_cases h1 : G₀.induced.Adj a b <;> by_cases h2 : Gt.induced.Adj a b
        · exact ⟨fun _ => h2, fun _ =>
            ⟨Or.inl ⟨h1, fun h => h (propext ⟨fun _ => h2, fun _ => h1⟩)⟩,
              Gt.induced.ne_of_adj h2⟩⟩
        · exact ⟨fun h => by
            rcases h.1 with ⟨_, hne⟩ | ⟨hne, hnot1⟩
            · exact absurd (fun heq' : G₀.induced.Adj a b = Gt.induced.Adj a b =>
                h2 (heq' ▸ h1)) hne
            · exact absurd h1 hnot1, fun h => absurd h h2⟩
        · exact ⟨fun _ => h2, fun _ =>
            ⟨Or.inr ⟨fun heq' : G₀.induced.Adj a b = Gt.induced.Adj a b =>
              h1 (heq'.symm ▸ h2), h1⟩, Gt.induced.ne_of_adj h2⟩⟩
        · exact ⟨fun h => by
            rcases h.1 with ⟨hG, _⟩ | ⟨hne, _⟩
            · exact absurd hG h1
            · exact absurd (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩) hne,
            fun h => absurd h h2⟩
      rwa [heq]

/-! ### Case 2 (`d ≤ 6k - 1`) `EEER6` Safety and `≤ 45k^2 + 10k` Vertex Bound -/


end Papers.arxiv_2404_10023
