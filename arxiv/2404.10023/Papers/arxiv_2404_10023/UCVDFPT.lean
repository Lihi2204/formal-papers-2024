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

public import Papers.arxiv_2404_10023.PolyTimeHelpers
public import CslibFrontier.Algorithms.WordRAM.Hungarian.Instance
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import Mathlib.Tactic.Linarith

/-!
# FPT Algorithm (`O*(2^k)`) for Uniform Cluster Vertex Deletion (`arXiv:2404.10023`, §2.2)

This module implements and verifies the `2^k * n^{O(1)}` parameterized algorithm for `UCVD`
(Theorem `\ref{FPTevd}`):
1. **Phase 1 (Disjoint CVD + Iterative Compression)**: Given a cluster vertex deletion set of size
   `k + 1` on a prefix graph `G_i`, every partition `(X_in, X_out)` is solved optimally by reducing
   to minimum-cost balanced bipartite matching (`Cslib.Algorithms.WordRAM.Hungarian.Instance`).
2. **Phase 2 (Disjoint UCVD via Bipartite Perfect Matching)**: Given a CVD set `X` of size `≤ k`,
   every partition `(X_in, X_out)` and target `(c, p)` reduces to a square bipartite perfect
   matching query (`Cslib.Complexity.BipartitePerfectMatching.decider`), including the
   no-`X_out`-neighbor filter on dummy rows so newly formed cliques stay isolated from `X_out`.
3. **Unified Step Loop**: Both phases are scheduled in a single `(n + 1) * 2^(k + 1)`-step state
   machine `ucvdFPTStep` (using list indexing helper `getD_eq_getElem_of_lt`) whose polynomial-time
   step complexity is certified in `UCVDFPTMain.lean`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Cslib.Algorithms.WordRAM.Hungarian Cslib.Algorithms.Lean.MaxFlow

theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_sum_range_map (q : ℕ) (g : ℕ → ℕ) :
    ((List.range q).map g).sum = ∑ b : Fin q, g b.val := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-! ### Cluster Cliques and Representatives on Nodup Graphs -/

/-- Closed neighborhood clique of `v` in a graph `H`. -/
@[expose] def clOf (H : Graph) (v : ℕ) : List ℕ :=
  v :: H.vertices.filter fun u => H.adjBool v u

/-- Whether `v` is the minimum-label vertex of its clique in `H`. -/
@[expose] def isRep (H : Graph) (v : ℕ) : Bool :=
  H.vertices.contains v && (clOf H v).all fun u => decide (v ≤ u)

/-- Canonical list of clique representatives of `H`. -/
@[expose] def repsOf (H : Graph) : List ℕ :=
  H.vertices.filter (isRep H)

theorem mem_clOf_iff (H : Graph) (v u : ℕ) :
    u ∈ clOf H v ↔ u = v ∨ (u ∈ H.vertices ∧ H.toSimpleGraph.Adj v u) := by
  simp only [clOf, List.mem_cons, List.mem_filter, Graph.adjBool_eq_true_iff]

theorem clOf_nodup {H : Graph} (hnd : H.vertices.Nodup) (v : ℕ) : (clOf H v).Nodup := by
  rw [clOf, List.nodup_cons]
  refine ⟨?_, hnd.filter _⟩
  simp only [List.mem_filter, Graph.adjBool_eq_true_iff, not_and]
  intro _ hadj
  exact hadj.ne rfl

theorem clOf_subset_vertices {H : Graph} {v : ℕ} (hv : v ∈ H.vertices) :
    ∀ u ∈ clOf H v, u ∈ H.vertices := by
  intro u hu
  rcases (mem_clOf_iff H v u).mp hu with rfl | ⟨huV, _⟩
  · exact hv
  · exact huV

theorem mem_clOf_self (H : Graph) (v : ℕ) : v ∈ clOf H v :=
  List.mem_cons_self

theorem mem_clOf_symm {H : Graph} {v u : ℕ} (hv : v ∈ H.vertices) (hu : u ∈ clOf H v) :
    v ∈ clOf H u := by
  rcases (mem_clOf_iff H v u).mp hu with rfl | ⟨_, hadj⟩
  · exact mem_clOf_self H u
  · exact (mem_clOf_iff H u v).mpr (Or.inr ⟨hv, hadj.symm⟩)

theorem mem_clOf_trans {H : Graph} (hcl : IsClusterGraph H.induced)
    {a b c : ℕ} (ha : a ∈ H.vertices) (hb : b ∈ clOf H a) (hc : c ∈ clOf H b) :
    c ∈ clOf H a := by
  have hbV := clOf_subset_vertices ha b hb
  have hcV := clOf_subset_vertices hbV c hc
  rcases (mem_clOf_iff H a b).mp hb with rfl | ⟨_, hab⟩
  · exact hc
  · rcases (mem_clOf_iff H b c).mp hc with rfl | ⟨_, hbc⟩
    · exact (mem_clOf_iff H a c).mpr (Or.inr ⟨hcV, hab⟩)
    · by_cases hac : a = c
      · exact hac ▸ mem_clOf_self H a
      · have hadj := isClusterGraph_iff_adj_trans.mp hcl
          ⟨a, ha⟩ ⟨b, hbV⟩ ⟨c, hcV⟩ (fun h => hac (congrArg Subtype.val h)) hab hbc
        exact (mem_clOf_iff H a c).mpr (Or.inr ⟨hcV, hadj⟩)

theorem clOf_mem_iff_of_mem {H : Graph} (hcl : IsClusterGraph H.induced)
    {a b : ℕ} (ha : a ∈ H.vertices) (hb : b ∈ clOf H a) (x : ℕ) :
    x ∈ clOf H b ↔ x ∈ clOf H a := by
  have hbV := clOf_subset_vertices ha b hb
  exact ⟨fun hx => mem_clOf_trans hcl ha hb hx,
    fun hx => mem_clOf_trans hcl hbV (mem_clOf_symm ha hb) hx⟩

theorem clOf_isClique {H : Graph} (hcl : IsClusterGraph H.induced)
    {r : ℕ} (hr : r ∈ H.vertices) {u v : ℕ}
    (hu : u ∈ clOf H r) (hv : v ∈ clOf H r) (huv : u ≠ v) :
    H.toSimpleGraph.Adj u v := by
  have huV := clOf_subset_vertices hr u hu
  have hv' := (clOf_mem_iff_of_mem hcl hr hu v).mpr hv
  rcases (mem_clOf_iff H u v).mp hv' with rfl | ⟨_, hadj⟩
  · exact absurd rfl huv
  · exact hadj

theorem repsOf_nodup {H : Graph} (hnd : H.vertices.Nodup) : (repsOf H).Nodup :=
  hnd.filter _

theorem mem_repsOf_iff {H : Graph} (v : ℕ) :
    v ∈ repsOf H ↔ v ∈ H.vertices ∧ ∀ u ∈ clOf H v, v ≤ u := by
  simp only [repsOf, isRep, List.mem_filter, Bool.and_eq_true, List.contains_eq_mem,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨hv, _, hall⟩ => ⟨hv, hall⟩, fun ⟨hv, hall⟩ => ⟨hv, hv, hall⟩⟩

theorem exists_unique_rep {H : Graph} (hcl : IsClusterGraph H.induced)
    {v : ℕ} (hv : v ∈ H.vertices) :
    ∃! r, r ∈ repsOf H ∧ v ∈ clOf H r := by
  have hne : (clOf H v).toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (mem_clOf_self H v)⟩
  let r := (clOf H v).toFinset.min' hne
  have hr_mem : r ∈ clOf H v := List.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hrV : r ∈ H.vertices := clOf_subset_vertices hv r hr_mem
  have hr_rep : r ∈ repsOf H := by
    rw [mem_repsOf_iff]
    refine ⟨hrV, fun u hu => ?_⟩
    have hu' : u ∈ clOf H v := (clOf_mem_iff_of_mem hcl hv hr_mem u).mp hu
    exact Finset.min'_le _ u (List.mem_toFinset.mpr hu')
  refine ⟨r, ⟨hr_rep, mem_clOf_symm hv hr_mem⟩, ?_⟩
  rintro r' ⟨hr'_rep, hv'⟩
  have ⟨hr'V, hr'_min⟩ := (mem_repsOf_iff r').mp hr'_rep
  have ⟨_, hr_min⟩ := (mem_repsOf_iff r).mp hr_rep
  have hr'_in_r : r' ∈ clOf H r :=
    mem_clOf_trans hcl hrV (mem_clOf_symm hv hr_mem) (mem_clOf_symm hr'V hv')
  have hr_in_r' : r ∈ clOf H r' := mem_clOf_symm hrV hr'_in_r
  exact Nat.le_antisymm (hr'_min r hr_in_r') (hr_min r' hr'_in_r)

theorem clOf_disjoint_of_ne_reps {H : Graph} (hcl : IsClusterGraph H.induced)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ repsOf H) (hr₂ : r₂ ∈ repsOf H) (hne : r₁ ≠ r₂) :
    ∀ x, x ∈ clOf H r₁ → x ∉ clOf H r₂ := by
  intro x hx₁ hx₂
  have hxV := clOf_subset_vertices ((mem_repsOf_iff r₁).mp hr₁).1 x hx₁
  obtain ⟨r, _, huniq⟩ := exists_unique_rep hcl hxV
  exact hne ((huniq r₁ ⟨hr₁, hx₁⟩).trans (huniq r₂ ⟨hr₂, hx₂⟩).symm)

theorem not_adj_of_ne_reps {H : Graph} (hcl : IsClusterGraph H.induced)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ repsOf H) (hr₂ : r₂ ∈ repsOf H) (hne : r₁ ≠ r₂)
    {u v : ℕ} (hu : u ∈ clOf H r₁) (hv : v ∈ clOf H r₂) :
    ¬ H.toSimpleGraph.Adj u v := by
  intro hadj
  have hr₁V := ((mem_repsOf_iff r₁).mp hr₁).1
  have huV := clOf_subset_vertices hr₁V u hu
  have hvV := clOf_subset_vertices ((mem_repsOf_iff r₂).mp hr₂).1 v hv
  have hv_in_1 : v ∈ clOf H r₁ :=
    mem_clOf_trans hcl hr₁V hu ((mem_clOf_iff H u v).mpr (Or.inr ⟨hvV, hadj⟩))
  exact clOf_disjoint_of_ne_reps hcl hr₁ hr₂ hne v hv_in_1 hv

theorem sum_clOf_length_eq {H : Graph} (hnd : H.vertices.Nodup)
    (hcl : IsClusterGraph H.induced) :
    ∑ r ∈ (repsOf H).toFinset, (clOf H r).length = H.vertices.length := by
  have hdisj : ((repsOf H).toFinset : Set ℕ).PairwiseDisjoint (fun r => (clOf H r).toFinset) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (clOf H r₁).toFinset (clOf H r₂).toFinset
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact clOf_disjoint_of_ne_reps hcl (List.mem_toFinset.mp hr₁)
      (List.mem_toFinset.mp hr₂) hne x (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hx₂)
  have hunion : (repsOf H).toFinset.biUnion (fun r => (clOf H r).toFinset) =
    H.vertices.toFinset := by
    ext v
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨r, hr, hv⟩
      exact clOf_subset_vertices ((mem_repsOf_iff r).mp hr).1 v hv
    · intro hv
      obtain ⟨r, ⟨hr, hvr⟩, _⟩ := exists_unique_rep hcl hv
      exact ⟨r, hr, hvr⟩
  have hcard : H.vertices.toFinset.card = ∑ r ∈ (repsOf H).toFinset, (clOf H r).toFinset.card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  rw [List.toFinset_card_of_nodup hnd] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (List.toFinset_card_of_nodup (clOf_nodup hnd r)).symm

/-! ### Vertex Types Between Two Cluster Sides `A` and `B` -/

/-- Whether `v` has no neighbors in `A` inside `G`. -/
@[expose] def isTypeNone (G : Graph) (A : List ℕ) (v : ℕ) : Bool :=
  A.all fun a => !G.adjBool v a

/-- Whether `N_G(v) ∩ A = clOf GA rA`. -/
@[expose] def isTypeClique (G GA : Graph) (A : List ℕ) (rA v : ℕ) : Bool :=
  A.all fun a => G.adjBool v a == (clOf GA rA).contains a

/-- Number of type-`none` vertices in `clOf GB rB`. -/
@[expose] def cntNone (G : Graph) (A : List ℕ) (GB : Graph) (rB : ℕ) : ℕ :=
  ((clOf GB rB).filter (isTypeNone G A)).length

/-- Number of type-`rA` vertices in `clOf GB rB`. -/
@[expose] def cntType (G GA GB : Graph) (A : List ℕ) (rA rB : ℕ) : ℕ :=
  ((clOf GB rB).filter (isTypeClique G GA A rA)).length

theorem isTypeNone_eq_true_iff (G : Graph) (A : List ℕ) (v : ℕ) :
    isTypeNone G A v = true ↔ ∀ a ∈ A, ¬ G.toSimpleGraph.Adj v a := by
  simp [isTypeNone, Graph.adjBool_eq_false_iff]

theorem isTypeClique_eq_true_iff (G GA : Graph) (A : List ℕ) (rA v : ℕ) :
    isTypeClique G GA A rA v = true ↔
      ∀ a ∈ A, (G.toSimpleGraph.Adj v a ↔ a ∈ clOf GA rA) := by
  simp only [isTypeClique, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h a ha
    rw [← Graph.adjBool_eq_true_iff, h a ha, List.contains_eq_mem, decide_eq_true_eq]
  · intro h a ha
    rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, List.contains_eq_mem, decide_eq_true_eq]
    exact h a ha

/-- Fundamental classification lemma: if `G[A ∪ U]` is a cluster graph and `GA = G[A]` is a cluster
graph, then every vertex `v ∈ U` (disjoint from `A`) has either `isTypeNone G A v = true` or
`isTypeClique G GA A rA v = true` for a unique `rA ∈ repsOf GA`. -/
theorem type_of_vertex_in_cluster {G : Graph} {A : List ℕ}
    (hAsub : ∀ a ∈ A, a ∈ G.vertices)
    (hclA : IsClusterGraph (inducedSubgraphList G A).induced)
    {U : Finset {v // v ∈ G.vertices}}
    (hAU : ∀ a (ha : a ∈ A), (⟨a, hAsub a ha⟩ : {v // v ∈ G.vertices}) ∈ U)
    (hclU : IsClusterGraph (G.induced.induce {v | v ∈ U}))
    {v : ℕ} (hvG : v ∈ G.vertices) (hvU : (⟨v, hvG⟩ : {x // x ∈ G.vertices}) ∈ U) (hvA : v ∉ A) :
    isTypeNone G A v = true ∨
      ∃ rA ∈ repsOf (inducedSubgraphList G A),
        isTypeClique G (inducedSubgraphList G A) A rA v = true := by
  let GA := inducedSubgraphList G A
  by_cases hnone : ∀ a ∈ A, ¬ G.toSimpleGraph.Adj v a
  · exact Or.inl ((isTypeNone_eq_true_iff G A v).mpr hnone)
  · push Not at hnone
    obtain ⟨a₀, ha₀A, hva₀⟩ := hnone
    have ha₀GA : a₀ ∈ GA.vertices := ha₀A
    obtain ⟨rA, ⟨hrA_rep, ha₀_cl⟩, _⟩ := exists_unique_rep hclA ha₀GA
    refine Or.inr ⟨rA, hrA_rep, (isTypeClique_eq_true_iff G GA A rA v).mpr fun a haA => ?_⟩
    have hvne : v ≠ a := fun h => hvA (h ▸ haA)
    have hvne0 : v ≠ a₀ := fun h => hvA (h ▸ ha₀A)
    constructor
    · intro hva
      by_cases haa0 : a = a₀
      · exact haa0 ▸ ha₀_cl
      · have hadjG : G.toSimpleGraph.Adj a₀ a := by
          have := isClusterGraph_iff_adj_trans.mp hclU
            ⟨⟨a₀, hAsub a₀ ha₀A⟩, hAU a₀ ha₀A⟩
            ⟨⟨v, hvG⟩, hvU⟩
            ⟨⟨a, hAsub a haA⟩, hAU a haA⟩
            (fun h => haa0 (congrArg (fun x => x.1.1) h).symm)
            hva₀.symm hva
          exact this
        have hadjGA : GA.toSimpleGraph.Adj a₀ a :=
          (inducedSubgraphList_adj_iff G A ha₀A haA).mpr hadjG
        exact mem_clOf_trans hclA ((mem_repsOf_iff rA).mp hrA_rep).1 ha₀_cl
          ((mem_clOf_iff GA a₀ a).mpr (Or.inr ⟨haA, hadjGA⟩))
    · intro ha_cl
      by_cases haa0 : a = a₀
      · exact haa0 ▸ hva₀
      · have hadjGA : GA.toSimpleGraph.Adj a₀ a :=
          clOf_isClique hclA ((mem_repsOf_iff rA).mp hrA_rep).1 ha₀_cl ha_cl (Ne.symm haa0)
        have hadjG : G.toSimpleGraph.Adj a₀ a :=
          (inducedSubgraphList_adj_iff G A ha₀A haA).mp hadjGA
        have := isClusterGraph_iff_adj_trans.mp hclU
          ⟨⟨v, hvG⟩, hvU⟩
          ⟨⟨a₀, hAsub a₀ ha₀A⟩, hAU a₀ ha₀A⟩
          ⟨⟨a, hAsub a haA⟩, hAU a haA⟩
          (fun h => hvne (congrArg (fun x => x.1.1) h))
          hva₀ hadjG
        exact this

theorem not_both_typeNone_and_typeClique {G : Graph} {A : List ℕ}
    {rA v : ℕ} (hrA : rA ∈ repsOf (inducedSubgraphList G A)) :
    ¬ (isTypeNone G A v = true ∧ isTypeClique G (inducedSubgraphList G A) A rA v = true) := by
  rintro ⟨hn, hc⟩
  have hrAA : rA ∈ A := ((mem_repsOf_iff rA).mp hrA).1
  have h1 := (isTypeNone_eq_true_iff G A v).mp hn rA hrAA
  have h2 := ((isTypeClique_eq_true_iff G (inducedSubgraphList G A) A rA v).mp hc rA hrAA).mpr
    (mem_clOf_self _ rA)
  exact h1 h2

theorem typeClique_unique {G : Graph} {A : List ℕ}
    (hclA : IsClusterGraph (inducedSubgraphList G A).induced)
    {r₁ r₂ v : ℕ}
    (hr₁ : r₁ ∈ repsOf (inducedSubgraphList G A))
    (hr₂ : r₂ ∈ repsOf (inducedSubgraphList G A))
    (h₁ : isTypeClique G (inducedSubgraphList G A) A r₁ v = true)
    (h₂ : isTypeClique G (inducedSubgraphList G A) A r₂ v = true) :
    r₁ = r₂ := by
  have hr₁A : r₁ ∈ A := ((mem_repsOf_iff r₁).mp hr₁).1
  have hadj : G.toSimpleGraph.Adj v r₁ :=
    ((isTypeClique_eq_true_iff G (inducedSubgraphList G A) A r₁ v).mp h₁ r₁ hr₁A).mpr
      (mem_clOf_self _ r₁)
  have hr₁_in_2 : r₁ ∈ clOf (inducedSubgraphList G A) r₂ :=
    ((isTypeClique_eq_true_iff G (inducedSubgraphList G A) A r₂ v).mp h₂ r₁ hr₁A).mp hadj
  by_contra hne
  exact clOf_disjoint_of_ne_reps hclA hr₁ hr₂ hne r₁ (mem_clOf_self _ r₁) hr₁_in_2

/-! ### Phase 1: Disjoint CVD via Hungarian Minimum-Cost Matching -/

/-- Balanced `(p + q) × (p + q)` Hungarian instance solving Disjoint CVD on `G` with kept side `A`.
Costs lie in `[0, 2 * |V(G)|]`. -/
@[expose] def cvdHungarianInst (G : Graph) (A : List ℕ) : Instance :=
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let p := repsA.length
  let q := repsB.length
  let M := G.vertices.length
  { n := p + q
    cost := fun e =>
      if h₁ : e.1.val < p then
        if h₂ : e.2.val < q then
          (M : ℤ) + (cntNone G A GB (repsB[e.2.val]'h₂) : ℤ) -
            (cntType G GA GB A (repsA[e.1.val]'h₁) (repsB[e.2.val]'h₂) : ℤ)
        else (M : ℤ)
      else (M : ℤ) }

/-- Reconstruct the kept vertex list from a matching assignment `assign` of `cvdHungarianInst`. -/
@[expose] def cvdKeptFromAssign (G : Graph) (A : List ℕ) (assign : List ℕ) : List ℕ :=
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let p := repsA.length
  let q := repsB.length
  A ++ (List.range q).flatMap fun b =>
    let rB := repsB.getD b 0
    match (List.range p).find? (fun a => assign.getD a (p + q) == b) with
    | some a => (clOf GB rB).filter (isTypeClique G GA A (repsA.getD a 0))
    | none => (clOf GB rB).filter (isTypeNone G A)

/-- Optimal Disjoint CVD deletion set `Y ⊆ V(G) \ A` obtained via the Hungarian algorithm. -/
@[expose] def disjointCVDOpt (G : Graph) (A : List ℕ) : List ℕ :=
  let kept := cvdKeptFromAssign G A (cvdHungarianInst G A).assignment
  G.vertices.filter fun v => !kept.contains v

theorem clOf_def (H : Graph) (v : ℕ) :
    clOf H v = v :: H.vertices.filter fun u => H.adjBool v u := rfl

theorem cvdHungarianInst_def (G : Graph) (A : List ℕ) :
    cvdHungarianInst G A =
      (let B := G.vertices.filter fun v => !A.contains v
       let GA := inducedSubgraphList G A
       let GB := inducedSubgraphList G B
       let repsA := repsOf GA
       let repsB := repsOf GB
       let p := repsA.length
       let q := repsB.length
       let M := G.vertices.length
       { n := p + q
         cost := fun e =>
           if h₁ : e.1.val < p then
             if h₂ : e.2.val < q then
               (M : ℤ) + (cntNone G A GB (repsB[e.2.val]'h₂) : ℤ) -
                 (cntType G GA GB A (repsA[e.1.val]'h₁) (repsB[e.2.val]'h₂) : ℤ)
             else (M : ℤ)
           else (M : ℤ) }) := rfl

theorem disjointCVDOpt_def (G : Graph) (A : List ℕ) :
    disjointCVDOpt G A =
      (let kept := cvdKeptFromAssign G A (cvdHungarianInst G A).assignment
       G.vertices.filter fun v => !kept.contains v) := rfl

theorem cvdHungarianInst_cost_bounds (G : Graph) (A : List ℕ)
    (hnd : G.vertices.Nodup) (e : Fin (cvdHungarianInst G A).n × Fin (cvdHungarianInst G A).n) :
    0 ≤ (cvdHungarianInst G A).cost e ∧
      (cvdHungarianInst G A).cost e ≤ 2 * (G.vertices.length : ℤ) := by
  dsimp only [cvdHungarianInst]
  split_ifs with h₁ h₂
  · have hndB : (G.vertices.filter fun v => !A.contains v).Nodup := hnd.filter _
    let GB := inducedSubgraphList G (G.vertices.filter fun v => !A.contains v)
    have hrB_in : (repsOf GB)[e.2.val]'h₂ ∈ GB.vertices :=
      ((mem_repsOf_iff _).mp (List.getElem_mem h₂)).1
    have hcl_le' : (clOf GB ((repsOf GB)[e.2.val]'h₂)).length ≤ G.vertices.length := by
      have hnd_cl := clOf_nodup (H := GB) hndB ((repsOf GB)[e.2.val]'h₂)
      have hsub : (clOf GB ((repsOf GB)[e.2.val]'h₂)).toFinset ⊆ G.vertices.toFinset := by
        intro x hx
        exact List.mem_toFinset.mpr
          (List.mem_filter.mp (clOf_subset_vertices (H := GB) hrB_in x (List.mem_toFinset.mp hx))).1
      have h1 := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd_cl, List.toFinset_card_of_nodup hnd] at h1
      exact h1
    have hN : cntNone G A GB ((repsOf GB)[e.2.val]'h₂) ≤ G.vertices.length :=
      (List.length_filter_le _ _).trans hcl_le'
    have hT : cntType G (inducedSubgraphList G A) GB A
        ((repsOf (inducedSubgraphList G A))[e.1.val]'h₁) ((repsOf GB)[e.2.val]'h₂)
        ≤ G.vertices.length := (List.length_filter_le _ _).trans hcl_le'
    change 0 ≤ (G.vertices.length : ℤ) + (cntNone G A GB ((repsOf GB)[e.2.val]'h₂) : ℤ) -
      (cntType G (inducedSubgraphList G A) GB A
        ((repsOf (inducedSubgraphList G A))[e.1.val]'h₁) ((repsOf GB)[e.2.val]'h₂) : ℤ) ∧
      (G.vertices.length : ℤ) + (cntNone G A GB ((repsOf GB)[e.2.val]'h₂) : ℤ) -
      (cntType G (inducedSubgraphList G A) GB A
        ((repsOf (inducedSubgraphList G A))[e.1.val]'h₁) ((repsOf GB)[e.2.val]'h₂) : ℤ) ≤
      2 * (G.vertices.length : ℤ)
    omega
  · omega
  · omega

theorem cvdHungarianInst_n_le (G : Graph) (A : List ℕ)
    (hnd : G.vertices.Nodup) (hAsub : ∀ a ∈ A, a ∈ G.vertices) (hAnd : A.Nodup) :
    (cvdHungarianInst G A).n ≤ G.vertices.length := by
  let B := G.vertices.filter fun v => !A.contains v
  have hp : (repsOf (inducedSubgraphList G A)).length ≤ A.length := List.length_filter_le _ _
  have hq : (repsOf (inducedSubgraphList G B)).length ≤ B.length := List.length_filter_le _ _
  have hdisj : Disjoint A.toFinset B.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have := (List.mem_filter.mp (List.mem_toFinset.mp hxB)).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (List.mem_toFinset.mp hxA)
  have hsub : A.toFinset ∪ B.toFinset ⊆ G.vertices.toFinset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact List.mem_toFinset.mpr (hAsub x (List.mem_toFinset.mp hxA))
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hxB)).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hAnd,
    List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_card_of_nodup hnd] at hcard
  change A.length + B.length ≤ G.vertices.length at hcard
  change (repsOf (inducedSubgraphList G A)).length + (repsOf (inducedSubgraphList G B)).length ≤
    G.vertices.length
  omega

theorem cvdHungarianInst_wordBound_fits (G : Graph) (A : List ℕ)
    (hnd : G.vertices.Nodup) (hAsub : ∀ a ∈ A, a ∈ G.vertices) (hAnd : A.Nodup) :
    Cslib.WordRAM.Fits (2 * G.vertices.length + 10) (cvdHungarianInst G A).wordBound := by
  have hn : (cvdHungarianInst G A).n ≤ G.vertices.length :=
    cvdHungarianInst_n_le G A hnd hAsub hAnd
  have hmag : (cvdHungarianInst G A).maxMag ≤ 2 * G.vertices.length := by
    unfold Instance.maxMag
    refine Finset.sup_le fun e _ => ?_
    have ⟨h0, h2⟩ := cvdHungarianInst_cost_bounds G A hnd e
    omega
  rw [Cslib.WordRAM.Fits, Instance.wordBound]
  have hpow : ∀ m : ℕ, 10 * m * m + 16 * m + 4 < 2 ^ (2 * m + 10) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      cases m with
      | zero => norm_num
      | succ m =>
        have h1 : 2 ^ (2 * (m + 2) + 10) = 4 * 2 ^ (2 * (m + 1) + 10) := by
          rw [show 2 * (m + 2) + 10 = (2 * (m + 1) + 10) + 2 by omega, pow_add]; ring
        nlinarith
  have hwb : 2 * (cvdHungarianInst G A).n * (cvdHungarianInst G A).n +
      8 * (cvdHungarianInst G A).n +
      4 * ((cvdHungarianInst G A).n + 1) * (cvdHungarianInst G A).maxMag + 4 ≤
      10 * G.vertices.length * G.vertices.length + 16 * G.vertices.length + 4 := by
    nlinarith
  exact lt_of_le_of_lt hwb (hpow G.vertices.length)

/-- Helper: extending a partial injection `f : Fin q → Option (Fin p)` (injective on `some`)
to a full permutation `σ : Equiv.Perm (Fin (p + q))` such that for `a < p` and `b < q`,
`σ ⟨a, _⟩ = ⟨b, _⟩ ↔ f b = some a`. -/
theorem exists_perm_of_partial_inj {p q : ℕ} (f : Fin q → Option (Fin p))
    (hinj : ∀ b₁ b₂ a, f b₁ = some a → f b₂ = some a → b₁ = b₂) :
    ∃ σ : Equiv.Perm (Fin (p + q)),
      ∀ (a : Fin p) (b : Fin q),
        σ ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ ↔ f b = some a := by
  classical
  let matchedPairs : Finset (Fin p × Fin q) :=
    Finset.univ.filter fun e : Fin p × Fin q => f e.2 = some e.1
  let matchedA : Finset (Fin (p + q)) :=
    matchedPairs.image fun e => ⟨e.1.val, by omega⟩
  let matchedB : Finset (Fin (p + q)) :=
    matchedPairs.image fun e => ⟨e.2.val, by omega⟩
  have hcardA : matchedA.card = matchedPairs.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    have ha : e₁.1 = e₂.1 := Fin.ext (by simpa using congrArg Fin.val heq)
    exact Prod.ext ha (hinj e₁.2 e₂.2 e₁.1 h1 (ha ▸ h2))
  have hcardB : matchedB.card = matchedPairs.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    have hb : e₁.2 = e₂.2 := Fin.ext (by simpa using congrArg Fin.val heq)
    have ha : e₁.1 = e₂.1 := Option.some.inj ((hb ▸ h1).symm.trans h2)
    exact Prod.ext ha hb
  let unmatchedA : Finset (Fin (p + q)) :=
    (Finset.univ.filter fun x : Fin (p + q) => x.val < p) \ matchedA
  let dummyB : Finset (Fin (p + q)) :=
    Finset.univ.filter fun y : Fin (p + q) => q ≤ y.val
  have hcard_uA : unmatchedA.card + matchedA.card = p := by
    have hsub : matchedA ⊆ Finset.univ.filter (fun x : Fin (p + q) => x.val < p) := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.isLt⟩
    rw [Finset.card_sdiff_add_card_eq_card hsub]
    have : (Finset.univ.filter fun x : Fin (p + q) => x.val < p).card = p := by
      refine Finset.card_eq_of_bijective (fun i hi => ⟨i, by omega⟩) ?_ ?_ ?_
      · intro x hx
        exact ⟨x.val, (Finset.mem_filter.mp hx).2, rfl⟩
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · intro i j _ _ h; exact congrArg Fin.val h
    exact this
  have hcard_dB : dummyB.card = p := by
    refine Finset.card_eq_of_bijective (fun i hi => ⟨q + i, by omega⟩) ?_ ?_ ?_
    · intro y hy
      have hqy : q ≤ y.val := (Finset.mem_filter.mp hy).2
      have hylt : y.val < p + q := y.isLt
      exact ⟨y.val - q, by omega, Fin.ext (by dsimp only; omega)⟩
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro i j _ _ h; have := congrArg Fin.val h; dsimp only at this; omega
  have hle_uA : unmatchedA.card ≤ dummyB.card := by omega
  obtain ⟨embU⟩ := Function.Embedding.nonempty_of_card_le (α := unmatchedA) (β := dummyB)
    (by simpa [Fintype.card_coe] using hle_uA)
  let leftPart : Finset (Fin (p + q)) := matchedA ∪ unmatchedA
  let imgU : Finset (Fin (p + q)) := Finset.univ.image fun x : unmatchedA => (embU x).1
  have hdisj_left : Disjoint matchedA unmatchedA := Finset.disjoint_sdiff
  have hdisj_right : Disjoint matchedB imgU := by
    rw [Finset.disjoint_left]
    intro y hyB hyU
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hyB
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hyU
    have hge : q ≤ (embU x).1.val := (Finset.mem_filter.mp (embU x).2).2
    have hlt : e.2.val < q := e.2.isLt
    have hval := congrArg Fin.val hx
    dsimp only at hval
    omega
  let rightPart : Finset (Fin (p + q)) := matchedB ∪ imgU
  have hcard_imgU : imgU.card = unmatchedA.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x₁ x₂ h
      exact embU.injective (Subtype.ext h)
  have hcard_lr : leftPart.card = rightPart.card := by
    rw [Finset.card_union_of_disjoint hdisj_left, Finset.card_union_of_disjoint hdisj_right,
      hcardA, hcardB, hcard_imgU]
  have hcard_compl : (Finset.univ \ leftPart).card = (Finset.univ \ rightPart).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_lr]
  obtain ⟨eCompl⟩ := Fintype.card_eq.mp (by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hcard_compl :
      Fintype.card ↑(Finset.univ \ leftPart) = Fintype.card ↑(Finset.univ \ rightPart))
  have hmatch_fn : ∀ x ∈ matchedA, ∃! y : Fin (p + q), ∃ (a : Fin p) (b : Fin q),
      x.val = a.val ∧ y.val = b.val ∧ f b = some a := by
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    have hfb := (Finset.mem_filter.mp hab).2
    refine ⟨⟨b.val, by omega⟩, ⟨a, b, rfl, rfl, hfb⟩, ?_⟩
    rintro y ⟨a', b', ha', hb', hfb'⟩
    have ha_eq : a = a' := Fin.ext ha'
    have hb_eq : b' = b := hinj b' b a (ha_eq ▸ hfb') hfb
    exact Fin.ext (by dsimp only; rw [hb', hb_eq])
  let fwd : Fin (p + q) → Fin (p + q) := fun x =>
    if hxM : x ∈ matchedA then
      (hmatch_fn x hxM).choose
    else if hxU : x ∈ unmatchedA then
      (embU ⟨x, hxU⟩).1
    else
      (eCompl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩⟩).1
  have hfwd_inj : Function.Injective fwd := by
    intro x₁ x₂ heq
    dsimp only [fwd] at heq
    by_cases h1M : x₁ ∈ matchedA <;> by_cases h2M : x₂ ∈ matchedA
    · simp only [h1M, h2M, ↓reduceDIte] at heq
      obtain ⟨a₁, b₁, hx₁, hy₁, hf₁⟩ := (hmatch_fn x₁ h1M).choose_spec.1
      obtain ⟨a₂, b₂, hx₂, hy₂, hf₂⟩ := (hmatch_fn x₂ h2M).choose_spec.1
      have hb : b₁ = b₂ := Fin.ext (by have := congrArg Fin.val heq; omega)
      have ha : a₁ = a₂ := Option.some.inj (hf₁.symm.trans (hb ▸ hf₂))
      exact Fin.ext (by omega)
    · simp only [h1M, h2M, ↓reduceDIte] at heq
      obtain ⟨a₁, b₁, _, hy₁, hf₁⟩ := (hmatch_fn x₁ h1M).choose_spec.1
      have hyB : (hmatch_fn x₁ h1M).choose ∈ matchedB :=
        Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁⟩,
          Fin.ext hy₁.symm⟩
      by_cases h2U : x₂ ∈ unmatchedA
      · simp only [h2U, ↓reduceDIte] at heq
        have hyU : (embU ⟨x₂, h2U⟩).1 ∈ imgU :=
          Finset.mem_image.mpr ⟨⟨x₂, h2U⟩, Finset.mem_univ _, rfl⟩
        exact False.elim (Finset.disjoint_left.mp hdisj_right hyB (heq ▸ hyU))
      · simp only [h2U, ↓reduceDIte] at heq
        have hnotR := (Finset.mem_sdiff.mp (eCompl ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩⟩).2).2
        exact False.elim (hnotR (heq ▸ Finset.mem_union_left _ hyB))
    · simp only [h1M, h2M, ↓reduceDIte] at heq
      obtain ⟨a₂, b₂, _, hy₂, hf₂⟩ := (hmatch_fn x₂ h2M).choose_spec.1
      have hyB : (hmatch_fn x₂ h2M).choose ∈ matchedB :=
        Finset.mem_image.mpr ⟨(a₂, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂⟩,
          Fin.ext hy₂.symm⟩
      by_cases h1U : x₁ ∈ unmatchedA
      · simp only [h1U, ↓reduceDIte] at heq
        have hyU : (embU ⟨x₁, h1U⟩).1 ∈ imgU :=
          Finset.mem_image.mpr ⟨⟨x₁, h1U⟩, Finset.mem_univ _, rfl⟩
        exact False.elim (Finset.disjoint_left.mp hdisj_right hyB (heq.symm ▸ hyU))
      · simp only [h1U, ↓reduceDIte] at heq
        have hnotR := (Finset.mem_sdiff.mp (eCompl ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩⟩).2).2
        exact False.elim (hnotR (heq.symm ▸ Finset.mem_union_left _ hyB))
    · simp only [h1M, h2M, ↓reduceDIte] at heq
      by_cases h1U : x₁ ∈ unmatchedA <;> by_cases h2U : x₂ ∈ unmatchedA
      · simp only [h1U, h2U, ↓reduceDIte] at heq
        exact congrArg Subtype.val (embU.injective (Subtype.ext heq))
      · simp only [h1U, h2U, ↓reduceDIte] at heq
        have hyU : (embU ⟨x₁, h1U⟩).1 ∈ imgU :=
          Finset.mem_image.mpr ⟨⟨x₁, h1U⟩, Finset.mem_univ _, rfl⟩
        have hnotR := (Finset.mem_sdiff.mp (eCompl ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩⟩).2).2
        exact False.elim (hnotR (heq ▸ Finset.mem_union_right _ hyU))
      · simp only [h1U, h2U, ↓reduceDIte] at heq
        have hyU : (embU ⟨x₂, h2U⟩).1 ∈ imgU :=
          Finset.mem_image.mpr ⟨⟨x₂, h2U⟩, Finset.mem_univ _, rfl⟩
        have hnotR := (Finset.mem_sdiff.mp (eCompl ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩⟩).2).2
        exact False.elim (hnotR (heq.symm ▸ Finset.mem_union_right _ hyU))
      · simp only [h1U, h2U, ↓reduceDIte] at heq
        exact congrArg Subtype.val (eCompl.injective (Subtype.ext heq))
  refine ⟨Equiv.ofBijective fwd ((Finite.injective_iff_bijective).mp hfwd_inj), fun a b => ?_⟩
  change fwd ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ ↔ f b = some a
  dsimp only [fwd]
  by_cases hM : (⟨a.val, by omega⟩ : Fin (p + q)) ∈ matchedA
  · simp only [hM, ↓reduceDIte]
    obtain ⟨a', b', ha', hb', hfb'⟩ := (hmatch_fn _ hM).choose_spec.1
    have ha_eq : a' = a := Fin.ext ha'.symm
    subst ha_eq
    constructor
    · intro h
      have hb_eq : b' = b := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      exact hb_eq ▸ hfb'
    · intro hfb
      have hb_eq : b' = b := hinj b' b a' hfb' hfb
      exact Fin.ext (by dsimp only; rw [hb', hb_eq])
  · have hU : (⟨a.val, by omega⟩ : Fin (p + q)) ∈ unmatchedA :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, hM⟩
    simp only [hM, hU, ↓reduceDIte]
    constructor
    · intro h
      have hge := (Finset.mem_filter.mp (embU ⟨⟨a.val, by omega⟩, hU⟩).2).2
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro hfb
      exact False.elim (hM (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩, rfl⟩))

/-- Full correctness of `disjointCVDOpt`: returns a minimum-size subset `Y ⊆ V(G) \ A` such that
`G - Y` is a cluster graph. -/
theorem disjointCVDOpt_spec {G : Graph} {A : List ℕ}
    (hnd : G.vertices.Nodup) (hAsub : ∀ a ∈ A, a ∈ G.vertices) (hAnd : A.Nodup)
    (hclA : IsClusterGraph (inducedSubgraphList G A).induced)
    (hclB : IsClusterGraph
      (inducedSubgraphList G (G.vertices.filter fun v => !A.contains v)).induced) :
    let Y := disjointCVDOpt G A
    (∀ y ∈ Y, y ∈ G.vertices ∧ y ∉ A) ∧ Y.Nodup ∧
    IsClusterGraph (inducedSubgraphList G (G.vertices.filter fun v => !Y.contains v)).induced ∧
    ∀ Y' : Finset {v // v ∈ G.vertices}, (∀ v ∈ Y', v.1 ∉ A) →
      IsClusterGraph (G.induced.induce {v | v ∉ Y'}) → Y.length ≤ Y'.card := by
  classical
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let p := repsA.length
  let q := repsB.length
  let M := G.vertices.length
  let inst := cvdHungarianInst G A
  let assign := inst.assignment
  let kept := cvdKeptFromAssign G A assign
  let Y := disjointCVDOpt G A
  have hn_eq : inst.n = p + q := rfl
  have hndB : B.Nodup := hnd.filter _
  have hmin := inst.isMinCostPerfectMatching_assignment
  obtain ⟨⟨hsubM, hleftInj, hrightInj⟩, hleftCov, hrightCov⟩ := hmin.1
  have hassCol_inj : Function.Injective inst.assignedCol := by
    intro u₁ u₂ heq
    have h1 : (u₁, inst.assignedCol u₁) ∈
        (Finset.univ.image fun u : Fin inst.n => (u, inst.assignedCol u)) :=
      Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, rfl⟩
    have h2 : (u₂, inst.assignedCol u₁) ∈
        (Finset.univ.image fun u : Fin inst.n => (u, inst.assignedCol u)) :=
      Finset.mem_image.mpr ⟨u₂, Finset.mem_univ _, by rw [heq]⟩
    exact hrightInj u₁ u₂ (inst.assignedCol u₁) h1 h2
  have hfind_spec : ∀ (b : Fin q),
      match (List.range p).find? (fun a => assign.getD a (p + q) == b.val) with
      | some a => ∃ ha : a < p, inst.assignedCol ⟨a, by omega⟩ = ⟨b.val, by omega⟩
      | none => ∀ (a : Fin p), inst.assignedCol ⟨a.val, by omega⟩ ≠ ⟨b.val, by omega⟩ := by
    intro b
    cases hf : (List.range p).find? (fun a => assign.getD a (p + q) == b.val) with
    | some a =>
      have ha_mem : a ∈ List.range p := List.mem_of_find?_eq_some hf
      have ha : a < p := List.mem_range.mp ha_mem
      have hbeq : (assign.getD a (p + q) == b.val) = true :=
        List.find?_some (p := fun a => assign.getD a (p + q) == b.val) hf
      have hget : assign.getD a (p + q) = (inst.assignedCol ⟨a, by omega⟩).val := by
        have hlt : a < assign.length := by rw [inst.length_assignment]; omega
        rw [getD_eq_getElem_of_lt _ _ hlt]
        exact inst.getElem_assignment ⟨a, by omega⟩
      rw [beq_iff_eq, hget] at hbeq
      exact ⟨ha, Fin.ext hbeq⟩
    | none =>
      intro a heq
      have hnone := List.find?_eq_none.mp hf a.val (List.mem_range.mpr a.isLt)
      have hlt : a.val < assign.length := by rw [inst.length_assignment]; omega
      have hget : assign.getD a.val (p + q) = (inst.assignedCol ⟨a.val, by omega⟩).val := by
        rw [getD_eq_getElem_of_lt _ _ hlt]
        exact inst.getElem_assignment ⟨a.val, by omega⟩
      rw [beq_iff_eq, hget, heq] at hnone
      exact hnone rfl
  -- Basic properties of `kept` and `Y`
  have hA_kept : ∀ a ∈ A, a ∈ kept := fun a ha => List.mem_append_left _ ha
  have hY_sub : ∀ y ∈ Y, y ∈ G.vertices ∧ y ∉ A := by
    intro y hy
    have hy' := List.mem_filter.mp hy
    refine ⟨hy'.1, fun hyA => ?_⟩
    have hnot : y ∉ kept := by
      simpa [Bool.not_eq_true', List.contains_eq_mem] using hy'.2
    exact hnot (hA_kept y hyA)
  have hY_nd : Y.Nodup := hnd.filter _
  -- Exact membership characterization of `kept` on `G.vertices`
  have hkept_sub_V : ∀ v ∈ kept, v ∈ G.vertices := by
    intro v hv
    rcases List.mem_append.mp hv with hvA | hvB
    · exact hAsub v hvA
    · obtain ⟨b, hb, hv'⟩ := List.mem_flatMap.mp hvB
      have hbq : b < q := List.mem_range.mp hb
      have hrB_eq : repsB.getD b 0 = repsB[b]'hbq := getD_eq_getElem_of_lt _ _ hbq
      have hrB_V : repsB[b]'hbq ∈ GB.vertices :=
        ((mem_repsOf_iff _).mp (List.getElem_mem hbq)).1
      dsimp only at hv'
      rw [hrB_eq] at hv'
      split at hv' <;>
        exact (List.mem_filter.mp (clOf_subset_vertices (H := GB) hrB_V v
          (List.mem_filter.mp hv').1)).1
  have hkept_B_spec : ∀ {v : ℕ}, v ∈ kept → v ∉ A →
      ∃ b : Fin q, v ∈ clOf GB (repsB[b.val]'b.isLt) ∧
        match (List.range p).find? (fun a => assign.getD a (p + q) == b.val) with
        | some a => ∃ ha : a < p, isTypeClique G GA A (repsA[a]'ha) v = true
        | none => isTypeNone G A v = true := by
    intro v hv hvA
    rcases List.mem_append.mp hv with h | hvB
    · exact absurd h hvA
    · obtain ⟨b, hb, hv'⟩ := List.mem_flatMap.mp hvB
      have hbq : b < q := List.mem_range.mp hb
      refine ⟨⟨b, hbq⟩, ?_⟩
      have hrB_eq : repsB.getD b 0 = repsB[b]'hbq := getD_eq_getElem_of_lt _ _ hbq
      dsimp only at hv'
      rw [hrB_eq] at hv'
      have hfs := hfind_spec ⟨b, hbq⟩
      cases hf : (List.range p).find? (fun a => assign.getD a (p + q) == b) with
      | some a =>
        rw [hf] at hv' hfs
        obtain ⟨ha, _⟩ := hfs
        have hrA_eq : repsA.getD a 0 = repsA[a]'ha := getD_eq_getElem_of_lt _ _ ha
        dsimp only at hv'
        rw [hrA_eq] at hv'
        exact ⟨(List.mem_filter.mp hv').1, ha, (List.mem_filter.mp hv').2⟩
      | none =>
        rw [hf] at hv'
        exact ⟨(List.mem_filter.mp hv').1, (List.mem_filter.mp hv').2⟩
  -- `G - Y` is a cluster graph!
  have hkept_cluster : IsClusterGraph
      (inducedSubgraphList G (G.vertices.filter fun v => !Y.contains v)).induced := by
    let Vkeep := G.vertices.filter fun v => !Y.contains v
    have hVkeep_iff : ∀ v, v ∈ Vkeep ↔ v ∈ kept := by
      intro v
      simp only [Vkeep, Y, disjointCVDOpt, List.mem_filter, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not, not_and, not_not]
      exact ⟨fun ⟨hvG, h⟩ => h hvG, fun hv => ⟨hkept_sub_V v hv, fun _ => hv⟩⟩
    rw [isClusterGraph_iff_adj_trans]
    intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
    have huK := (hVkeep_iff u).mp hu
    have hvK := (hVkeep_iff v).mp hv
    have hwK := (hVkeep_iff w).mp hw
    have huw' : u ≠ w := fun h => huw (Subtype.ext h)
    have huvG : G.toSimpleGraph.Adj u v :=
      (inducedSubgraphList_adj_iff G Vkeep hu hv).mp huv
    have hvwG : G.toSimpleGraph.Adj v w :=
      (inducedSubgraphList_adj_iff G Vkeep hv hw).mp hvw
    suffices G.toSimpleGraph.Adj u w from
      (inducedSubgraphList_adj_iff G Vkeep hu hw).mpr this
    have h_adj_A : ∀ {x a : ℕ}, x ∈ kept → x ∉ A → a ∈ A → G.toSimpleGraph.Adj x a →
        ∃ (b : Fin q) (aIdx : Fin p), x ∈ clOf GB (repsB[b.val]'b.isLt) ∧
          inst.assignedCol ⟨aIdx.val, by omega⟩ = ⟨b.val, by omega⟩ ∧
          isTypeClique G GA A (repsA[aIdx.val]'aIdx.isLt) x = true ∧
          a ∈ clOf GA (repsA[aIdx.val]'aIdx.isLt) := by
      intro x a hxK hxA haA hxa
      obtain ⟨b, hxb, htype⟩ := hkept_B_spec hxK hxA
      have hfs := hfind_spec b
      cases hf : (List.range p).find? (fun i => assign.getD i (p + q) == b.val) with
      | none =>
        rw [hf] at htype
        exact absurd hxa ((isTypeNone_eq_true_iff G A x).mp htype a haA)
      | some aIdx =>
        rw [hf] at htype hfs
        obtain ⟨haLt, hcol⟩ := hfs
        obtain ⟨_, htc⟩ := htype
        have ha_cl := ((isTypeClique_eq_true_iff G GA A (repsA[aIdx]'haLt) x).mp htc a haA).mp hxa
        exact ⟨b, ⟨aIdx, haLt⟩, hxb, hcol, htc, ha_cl⟩
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> by_cases hwA : w ∈ A
    · have h1 := (inducedSubgraphList_adj_iff G A huA hvA).mpr huvG
      have h2 := (inducedSubgraphList_adj_iff G A hvA hwA).mpr hvwG
      have h3 := isClusterGraph_iff_adj_trans.mp hclA ⟨u, huA⟩ ⟨v, hvA⟩ ⟨w, hwA⟩
        (fun h => huw' (congrArg Subtype.val h)) h1 h2
      exact (inducedSubgraphList_adj_iff G A huA hwA).mp h3
    · obtain ⟨b, aIdx, _, _, htc, hwv⟩ := h_adj_A hwK hwA hvA hvwG.symm
      have huvGA := (inducedSubgraphList_adj_iff G A huA hvA).mpr huvG
      have hrA_V := ((mem_repsOf_iff _).mp (List.getElem_mem aIdx.isLt)).1
      have hu_cl := mem_clOf_trans hclA hrA_V hwv
        ((mem_clOf_iff GA v u).mpr (Or.inr ⟨huA, huvGA.symm⟩))
      exact (((isTypeClique_eq_true_iff G GA A (repsA[aIdx.val]'aIdx.isLt) w).mp htc u huA).mpr
        hu_cl).symm
    · obtain ⟨b, aIdx, _, _, htc, hu_cl⟩ := h_adj_A hvK hvA huA huvG.symm
      have hw_cl :=
        ((isTypeClique_eq_true_iff G GA A (repsA[aIdx.val]'aIdx.isLt) v).mp htc w hwA).mp hvwG
      have hrA_V := ((mem_repsOf_iff _).mp (List.getElem_mem aIdx.isLt)).1
      exact (inducedSubgraphList_adj_iff G A huA hwA).mp
        (clOf_isClique hclA hrA_V hu_cl hw_cl huw')
    · obtain ⟨b₁, aIdx, hv_cl, hcol₁, htc₁, hu_cl⟩ := h_adj_A hvK hvA huA huvG.symm
      obtain ⟨b₂, hw_cl, htype₂⟩ := hkept_B_spec hwK hwA
      have hvB : v ∈ B := List.mem_filter.mpr ⟨hkept_sub_V v hvK, by simp [hvA]⟩
      have hwB : w ∈ B := List.mem_filter.mpr ⟨hkept_sub_V w hwK, by simp [hwA]⟩
      have hvwGB := (inducedSubgraphList_adj_iff G B hvB hwB).mpr hvwG
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have hrne : repsB[b₁.val]'b₁.isLt ≠ repsB[b₂.val]'b₂.isLt := fun h =>
          hne (Fin.ext ((List.Nodup.getElem_inj_iff (repsOf_nodup hndB)).mp h))
        exact not_adj_of_ne_reps hclB (List.getElem_mem b₁.isLt) (List.getElem_mem b₂.isLt)
          hrne hv_cl hw_cl hvwGB
      subst hb_eq
      have hfs := hfind_spec b₁
      cases hf : (List.range p).find? (fun i => assign.getD i (p + q) == b₁.val) with
      | none =>
        rw [hf] at hfs
        exact absurd hcol₁ (hfs aIdx)
      | some a₂ =>
        rw [hf] at htype₂ hfs
        obtain ⟨ha₂, hcol₂⟩ := hfs
        have ha_eq : aIdx.val = a₂ := congrArg Fin.val (hassCol_inj (hcol₁.trans hcol₂.symm))
        have htc₂ := htype₂.2
        have hreps_eq : repsA[a₂]'ha₂ = repsA[aIdx.val]'aIdx.isLt := by congr 1; exact ha_eq.symm
        rw [hreps_eq] at htc₂
        exact (((isTypeClique_eq_true_iff G GA A _ w).mp htc₂ u huA).mpr hu_cl).symm
    · obtain ⟨b, aIdx, _, _, htc, hv_cl⟩ := h_adj_A huK huA hvA huvG
      have hvwGA := (inducedSubgraphList_adj_iff G A hvA hwA).mpr hvwG
      have hrA_V := ((mem_repsOf_iff _).mp (List.getElem_mem aIdx.isLt)).1
      have hw_cl := mem_clOf_trans hclA hrA_V hv_cl
        ((mem_clOf_iff GA v w).mpr (Or.inr ⟨hwA, hvwGA⟩))
      exact ((isTypeClique_eq_true_iff G GA A _ u).mp htc w hwA).mpr hw_cl
    · obtain ⟨b₁, aIdx₁, hu_cl, hcol₁, _, hv_cl₁⟩ := h_adj_A huK huA hvA huvG
      obtain ⟨b₂, aIdx₂, hw_cl, hcol₂, _, hv_cl₂⟩ := h_adj_A hwK hwA hvA hvwG.symm
      have ha_eq : aIdx₁ = aIdx₂ := by
        by_contra hne
        have hrne : repsA[aIdx₁.val]'aIdx₁.isLt ≠ repsA[aIdx₂.val]'aIdx₂.isLt := fun h =>
          hne (Fin.ext ((List.Nodup.getElem_inj_iff (repsOf_nodup hAnd)).mp h))
        exact clOf_disjoint_of_ne_reps hclA (List.getElem_mem aIdx₁.isLt)
          (List.getElem_mem aIdx₂.isLt) hrne v hv_cl₁ hv_cl₂
      subst ha_eq
      have hb_eq : b₁ = b₂ := Fin.ext (by
        have := congrArg Fin.val (hcol₁.symm.trans hcol₂); simpa using this)
      subst hb_eq
      have hrB_V := ((mem_repsOf_iff _).mp (List.getElem_mem b₁.isLt)).1
      have huB : u ∈ B := List.mem_filter.mpr ⟨hkept_sub_V u huK, by simp [huA]⟩
      have hwB : w ∈ B := List.mem_filter.mpr ⟨hkept_sub_V w hwK, by simp [hwA]⟩
      exact (inducedSubgraphList_adj_iff G B huB hwB).mp
        (clOf_isClique hclB hrB_V hu_cl hw_cl huw')
    · obtain ⟨b₁, aIdx, hv_cl, hcol₁, _, hw_cl⟩ := h_adj_A hvK hvA hwA hvwG
      obtain ⟨b₂, hu_cl, htype₂⟩ := hkept_B_spec huK huA
      have huB : u ∈ B := List.mem_filter.mpr ⟨hkept_sub_V u huK, by simp [huA]⟩
      have hvB : v ∈ B := List.mem_filter.mpr ⟨hkept_sub_V v hvK, by simp [hvA]⟩
      have huvGB := (inducedSubgraphList_adj_iff G B huB hvB).mpr huvG
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have hrne : repsB[b₁.val]'b₁.isLt ≠ repsB[b₂.val]'b₂.isLt := fun h =>
          hne (Fin.ext ((List.Nodup.getElem_inj_iff (repsOf_nodup hndB)).mp h))
        exact not_adj_of_ne_reps hclB (List.getElem_mem b₁.isLt) (List.getElem_mem b₂.isLt)
          hrne hv_cl hu_cl huvGB.symm
      subst hb_eq
      have hfs := hfind_spec b₁
      cases hf : (List.range p).find? (fun i => assign.getD i (p + q) == b₁.val) with
      | none =>
        rw [hf] at hfs
        exact absurd hcol₁ (hfs aIdx)
      | some a₂ =>
        rw [hf] at htype₂ hfs
        obtain ⟨ha₂, hcol₂⟩ := hfs
        have ha_eq : aIdx.val = a₂ := congrArg Fin.val (hassCol_inj (hcol₁.trans hcol₂.symm))
        have htc₂ := htype₂.2
        have hreps_eq : repsA[a₂]'ha₂ = repsA[aIdx.val]'aIdx.isLt := by congr 1; exact ha_eq.symm
        rw [hreps_eq] at htc₂
        exact ((isTypeClique_eq_true_iff G GA A _ u).mp htc₂ w hwA).mpr hw_cl
    · have huB : u ∈ B := List.mem_filter.mpr ⟨hkept_sub_V u huK, by simp [huA]⟩
      have hvB : v ∈ B := List.mem_filter.mpr ⟨hkept_sub_V v hvK, by simp [hvA]⟩
      have hwB : w ∈ B := List.mem_filter.mpr ⟨hkept_sub_V w hwK, by simp [hwA]⟩
      have h1 := (inducedSubgraphList_adj_iff G B huB hvB).mpr huvG
      have h2 := (inducedSubgraphList_adj_iff G B hvB hwB).mpr hvwG
      have h3 := isClusterGraph_iff_adj_trans.mp hclB ⟨u, huB⟩ ⟨v, hvB⟩ ⟨w, hwB⟩
        (fun h => huw' (congrArg Subtype.val h)) h1 h2
      exact (inducedSubgraphList_adj_iff G B huB hwB).mp h3
  -- Now prove optimality of `Y.length` via the exact cost identity!
  refine ⟨hY_sub, hY_nd, hkept_cluster, fun Y' hY'A hclY' => ?_⟩
  have hkept_nd : kept.Nodup := by
    dsimp only [kept, cvdKeptFromAssign]
    rw [List.nodup_append]
    refine ⟨hAnd, ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun b hb => ?_, ?_⟩
      · split <;> exact (clOf_nodup (H := GB) hndB _).filter _
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_range] at hi hj
        rw [List.getElem_range, List.getElem_range]
        intro x hxi hxj
        have hxi' : x ∈ clOf GB (repsB[i]'hi) := by
          dsimp only at hxi
          rw [getD_eq_getElem_of_lt _ _ hi] at hxi
          split at hxi <;> exact (List.mem_filter.mp hxi).1
        have hxj' : x ∈ clOf GB (repsB[j]'hj) := by
          dsimp only at hxj
          rw [getD_eq_getElem_of_lt _ _ hj] at hxj
          split at hxj <;> exact (List.mem_filter.mp hxj).1
        have hrne : repsB[i]'hi ≠ repsB[j]'hj := fun h =>
          Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff (repsOf_nodup hndB)).mp h)
        exact clOf_disjoint_of_ne_reps hclB (List.getElem_mem hi) (List.getElem_mem hj) hrne x
          hxi' hxj'
    · intro a ha b hb hab
      subst hab
      obtain ⟨idx, hidx, ha'⟩ := List.mem_flatMap.mp hb
      have hlt := List.mem_range.mp hidx
      rw [getD_eq_getElem_of_lt _ _ hlt] at ha'
      have ha_cl : a ∈ clOf GB (repsB[idx]'hlt) := by
        split at ha' <;> exact (List.mem_filter.mp ha').1
      have haB := clOf_subset_vertices (H := GB)
        ((mem_repsOf_iff _).mp (List.getElem_mem hlt)).1 a ha_cl
      have := (List.mem_filter.mp haB).2
      simp [ha] at this
  have hY_add_kept : Y.length + kept.length = M := by
    have hdisj : Disjoint Y.toFinset kept.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvY hvK
      have hvK' : v ∈ kept := List.mem_toFinset.mp hvK
      have := (List.mem_filter.mp (List.mem_toFinset.mp hvY)).2
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this hvK'
    have hunion : Y.toFinset ∪ kept.toFinset = G.vertices.toFinset := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, Y, disjointCVDOpt, List.mem_filter,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hkept_sub_V v h2),
        fun hv => by by_cases hk : v ∈ kept <;> [exact Or.inr hk; exact Or.inl ⟨hv, hk⟩]⟩
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hY_nd,
      List.toFinset_card_of_nodup hkept_nd, List.toFinset_card_of_nodup hnd] at hcard
    exact hcard
  let gain : Fin p → Fin q → ℤ := fun a b =>
    (cntType G GA GB A (repsA[a.val]'a.isLt) (repsB[b.val]'b.isLt) : ℤ) -
      (cntNone G A GB (repsB[b.val]'b.isLt) : ℤ)
  have hcost_eq : ∀ (col : Fin (p + q) → Fin (p + q)),
      (∑ u : Fin (p + q), inst.cost (u, col u)) =
        ((p + q : ℕ) : ℤ) * (M : ℤ) -
          ∑ a : Fin p, ∑ b : Fin q,
            if col ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0 := by
    intro col
    have hinner : ∀ a : Fin p,
        (∑ b : Fin q,
          if col ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) =
        if h₂ : (col ⟨a.val, by omega⟩).val < q then
          gain a ⟨(col ⟨a.val, by omega⟩).val, h₂⟩
        else 0 := by
      intro a
      by_cases h₂ : (col ⟨a.val, by omega⟩).val < q
      · simp only [h₂, ↓reduceDIte]
        let b₀ : Fin q := ⟨(col ⟨a.val, by omega⟩).val, h₂⟩
        rw [Finset.sum_eq_single b₀]
        · simp [b₀]
        · intro b _ hne
          have hne' : col ⟨a.val, by omega⟩ ≠ ⟨b.val, by omega⟩ := fun heq =>
            hne (Fin.ext (by have := congrArg Fin.val heq; simp [b₀] at this ⊢; omega))
          simp only [hne', ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · simp only [h₂, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne' : col ⟨a.val, by omega⟩ ≠ ⟨b.val, by omega⟩ := fun heq => by
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have hbLt : b.val < q := b.isLt
          omega
        simp only [hne', ↓reduceIte]
    have hsum_split :
        (∑ u : Fin (p + q), inst.cost (u, col u)) =
          (∑ u : Fin (p + q), (M : ℤ)) -
            ∑ u : Fin (p + q),
              if h₁ : u.val < p then
                if h₂ : (col u).val < q then gain ⟨u.val, h₁⟩ ⟨(col u).val, h₂⟩ else 0
              else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [inst, cvdHungarianInst, gain, GA, GB, B, repsA, repsB, p, q, M]
      split_ifs with h₁ h₂ <;> omega
    rw [hsum_split, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hsum_p :
        (∑ u : Fin (p + q),
          if h₁ : u.val < p then
            if h₂ : (col u).val < q then gain ⟨u.val, h₁⟩ ⟨(col u).val, h₂⟩ else 0
          else 0) =
        ∑ a : Fin p,
          if h₂ : (col ⟨a.val, by omega⟩).val < q then
            gain a ⟨(col ⟨a.val, by omega⟩).val, h₂⟩
          else 0 := by
      rw [Fin.sum_univ_add]
      have hright : (∑ j : Fin q,
          if h₁ : (Fin.natAdd p j).val < p then
            if h₂ : (col (Fin.natAdd p j)).val < q then
              gain ⟨(Fin.natAdd p j).val, h₁⟩ ⟨(col (Fin.natAdd p j)).val, h₂⟩
            else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (Fin.natAdd p j).val < p := by simp
        simp only [hnot, ↓reduceDIte]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      have haLt : (Fin.castAdd q a).val < p := a.isLt
      simp only [haLt, ↓reduceDIte]
      rfl
    rw [hsum_p]
    refine Finset.sum_congr rfl fun a _ => (hinner a).symm
  have hkept_eq_gain :
      (kept.length : ℤ) = (A.length : ℤ) +
        (∑ b : Fin q, (cntNone G A GB (repsB[b.val]'b.isLt) : ℤ)) +
        ∑ a : Fin p, ∑ b : Fin q,
          if inst.assignedCol ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0 := by
    rw [Finset.sum_comm]
    have hkl : kept.length = A.length +
        ∑ b : Fin q,
          match (List.range p).find? (fun a => assign.getD a (p + q) == b.val) with
          | some a =>
            ((clOf GB (repsB[b.val]'b.isLt)).filter (isTypeClique G GA A (repsA.getD a 0))).length
          | none => cntNone G A GB (repsB[b.val]'b.isLt) := by
      dsimp only [kept, cvdKeptFromAssign]
      rw [List.length_append, List.length_flatMap]
      congr 1
      let g : ℕ → ℕ := fun b =>
        (match (List.range p).find? (fun a => assign.getD a (p + q) == b) with
         | some a => (clOf GB (repsB.getD b 0)).filter (isTypeClique G GA A (repsA.getD a 0))
         | none => (clOf GB (repsB.getD b 0)).filter (isTypeNone G A)).length
      change ((List.range q).map g).sum = _
      rw [list_sum_range_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [g, cntNone]
      rw [getD_eq_getElem_of_lt _ _ b.isLt]
      cases (List.range p).find? (fun a => assign.getD a (p + q) == b.val) <;> rfl
    have hklZ : (kept.length : ℤ) = (A.length : ℤ) +
        ∑ b : Fin q,
          ((match (List.range p).find? (fun a => assign.getD a (p + q) == b.val) with
            | some a =>
              ((clOf GB (repsB[b.val]'b.isLt)).filter (isTypeClique G GA A (repsA.getD a 0))).length
            | none => cntNone G A GB (repsB[b.val]'b.isLt) : ℕ) : ℤ) := by
      exact_mod_cast hkl
    rw [hklZ, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfs := hfind_spec b
    cases hf : (List.range p).find? (fun a => assign.getD a (p + q) == b.val) with
    | some a =>
      rw [hf] at hfs
      obtain ⟨ha, hcol⟩ := hfs
      have hrA_eq : repsA.getD a 0 = repsA[a]'ha := getD_eq_getElem_of_lt _ _ ha
      dsimp only
      rw [hrA_eq]
      let a₀ : Fin p := ⟨a, ha⟩
      rw [Finset.sum_eq_single a₀]
      · simp only [a₀, hcol, ↓reduceIte, gain, cntType]
        omega
      · intro a' _ hne
        have hne' : inst.assignedCol ⟨a'.val, by omega⟩ ≠ ⟨b.val, by omega⟩ := fun hcol' =>
          hne (Fin.ext (by
            have := congrArg Fin.val (hassCol_inj (hcol'.trans hcol.symm)); simpa using this))
        simp only [hne', ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    | none =>
      rw [hf] at hfs
      have hzero : (∑ a : Fin p,
          if inst.assignedCol ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne' := hfs a
        simp only [hne', ↓reduceIte]
      rw [hzero, add_zero]
  let U' : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v ∉ Y'
  have hAU' : ∀ a (ha : a ∈ A), (⟨a, hAsub a ha⟩ : {v // v ∈ G.vertices}) ∈ U' := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hY'A _ h ha⟩
  have hclU' : IsClusterGraph (G.induced.induce {v | v ∈ U'}) := by
    refine isClusterGraph_iff_adj_trans.mpr fun u v w huw huv hvw => ?_
    have hu' : u.1 ∉ Y' := (Finset.mem_filter.mp (show u.1 ∈ U' from u.2)).2
    have hv' : v.1 ∉ Y' := (Finset.mem_filter.mp (show v.1 ∈ U' from v.2)).2
    have hw' : w.1 ∉ Y' := (Finset.mem_filter.mp (show w.1 ∈ U' from w.2)).2
    exact isClusterGraph_iff_adj_trans.mp hclY' ⟨u.1, hu'⟩ ⟨v.1, hv'⟩ ⟨w.1, hw'⟩
      (fun h => huw (Subtype.ext (by have := congrArg Subtype.val h; exact this))) huv hvw
  have hU'_card : Y'.card + U'.card = M := by
    have h1 := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset {v // v ∈ G.vertices}))
      (p := fun v => v ∈ Y')
    have hY'_eq : (Finset.univ.filter fun v : {v // v ∈ G.vertices} => v ∈ Y') = Y' := by
      ext v; simp
    rw [hY'_eq] at h1
    change Y'.card + U'.card = Fintype.card {v // v ∈ G.vertices} at h1
    rw [h1]
    have hcardV : Fintype.card {v // v ∈ G.vertices} = M := by
      have heq : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
            invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, List.toFinset_card_of_nodup hnd]
    exact hcardV
  have hb_type : ∀ (b : Fin q),
      (∀ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) → isTypeNone G A v.1 = true) ∨
      ∃ a : Fin p, (∃ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) ∧
          isTypeClique G GA A (repsA[a.val]'a.isLt) v.1 = true) ∧
        (∀ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) →
          isTypeClique G GA A (repsA[a.val]'a.isLt) v.1 = true) := by
    intro b
    by_cases hall : ∀ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) → isTypeNone G A v.1 = true
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨v₀, hv₀U, hv₀cl, hv₀notNone⟩ := hall
      have hrB_V := ((mem_repsOf_iff _).mp (List.getElem_mem b.isLt)).1
      have hv₀B : v₀.1 ∈ B := clOf_subset_vertices (H := GB) hrB_V v₀.1 hv₀cl
      have hv₀notA : v₀.1 ∉ A := by
        have := (List.mem_filter.mp hv₀B).2
        simpa [Bool.not_eq_true', List.contains_eq_mem] using this
      have htype₀ := type_of_vertex_in_cluster hAsub hclA hAU' hclU' v₀.2 hv₀U hv₀notA
      rcases htype₀ with hN | ⟨rA, hrA_rep, htc₀⟩
      · exact absurd hN hv₀notNone
      · obtain ⟨aIdx, haLt, hrA_eq⟩ := List.mem_iff_getElem.mp hrA_rep
        subst hrA_eq
        refine Or.inr ⟨⟨aIdx, haLt⟩, ⟨v₀, hv₀U, hv₀cl, htc₀⟩, fun v hvU hvcl => ?_⟩
        by_cases hvv0 : v.1 = v₀.1
        · exact hvv0 ▸ htc₀
        · have hvB : v.1 ∈ B := clOf_subset_vertices (H := GB) hrB_V v.1 hvcl
          have hvnotA : v.1 ∉ A := by
            have := (List.mem_filter.mp hvB).2
            simpa [Bool.not_eq_true', List.contains_eq_mem] using this
          have hvv0_adj : G.toSimpleGraph.Adj v.1 v₀.1 :=
            (inducedSubgraphList_adj_iff G B hvB hv₀B).mp
              (clOf_isClique hclB hrB_V hvcl hv₀cl hvv0)
          have hrA_inA : repsA[aIdx]'haLt ∈ A := ((mem_repsOf_iff _).mp hrA_rep).1
          have hv₀_rA : G.toSimpleGraph.Adj v₀.1 (repsA[aIdx]'haLt) :=
            ((isTypeClique_eq_true_iff G GA A _ v₀.1).mp htc₀ _ hrA_inA).mpr (mem_clOf_self _ _)
          have hv_rA : G.toSimpleGraph.Adj v.1 (repsA[aIdx]'haLt) :=
            isClusterGraph_iff_adj_trans.mp hclU'
              ⟨v, hvU⟩ ⟨v₀, hv₀U⟩ ⟨⟨repsA[aIdx]'haLt, hAsub _ hrA_inA⟩, hAU' _ hrA_inA⟩
              (fun h => hvnotA (by
                have := congrArg (fun x => x.1.1) h
                dsimp only at this; rw [this]; exact hrA_inA))
              hvv0_adj hv₀_rA
          rcases type_of_vertex_in_cluster hAsub hclA hAU' hclU' v.2 hvU hvnotA with
            hN' | ⟨rA', hrA'_rep, htc'⟩
          · exact absurd hv_rA ((isTypeNone_eq_true_iff G A v.1).mp hN' _ hrA_inA)
          · have hrA_in_rA' :=
              ((isTypeClique_eq_true_iff G GA A rA' v.1).mp htc' _ hrA_inA).mp hv_rA
            have heq_rA : rA' = repsA[aIdx]'haLt := by
              by_contra hne
              exact clOf_disjoint_of_ne_reps hclA hrA'_rep hrA_rep hne _ hrA_in_rA'
                (mem_clOf_self _ _)
            exact heq_rA ▸ htc'
  let f : Fin q → Option (Fin p) := fun b =>
    if h : ∃ a : Fin p, (∃ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) ∧
        isTypeClique G GA A (repsA[a.val]'a.isLt) v.1 = true) ∧
      (∀ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) →
        isTypeClique G GA A (repsA[a.val]'a.isLt) v.1 = true)
    then some h.choose else none
  have hf_inj : ∀ b₁ b₂ a, f b₁ = some a → f b₂ = some a → b₁ = b₂ := by
    intro b₁ b₂ a h₁ h₂
    dsimp only [f] at h₁ h₂
    split_ifs at h₁ with hex₁
    split_ifs at h₂ with hex₂
    have ha₁ : hex₁.choose = a := Option.some.inj h₁
    have ha₂ : hex₂.choose = a := Option.some.inj h₂
    obtain ⟨v₁, hv₁U, hv₁cl, htc₁⟩ := (ha₁ ▸ hex₁.choose_spec).1
    obtain ⟨v₂, hv₂U, hv₂cl, htc₂⟩ := (ha₂ ▸ hex₂.choose_spec).1
    by_contra hne
    have hrB₁_V := ((mem_repsOf_iff _).mp (List.getElem_mem b₁.isLt)).1
    have hrB₂_V := ((mem_repsOf_iff _).mp (List.getElem_mem b₂.isLt)).1
    have hv₁B : v₁.1 ∈ B := clOf_subset_vertices (H := GB) hrB₁_V v₁.1 hv₁cl
    have hv₂B : v₂.1 ∈ B := clOf_subset_vertices (H := GB) hrB₂_V v₂.1 hv₂cl
    have hrne : repsB[b₁.val]'b₁.isLt ≠ repsB[b₂.val]'b₂.isLt := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff (repsOf_nodup hndB)).mp h))
    have hv₁v₂_ne : v₁.1 ≠ v₂.1 := fun h =>
      clOf_disjoint_of_ne_reps hclB (List.getElem_mem b₁.isLt) (List.getElem_mem b₂.isLt) hrne
        v₁.1 hv₁cl (h ▸ hv₂cl)
    have hrA_inA : repsA[a.val]'a.isLt ∈ A := ((mem_repsOf_iff _).mp (List.getElem_mem a.isLt)).1
    have h1adj : G.toSimpleGraph.Adj v₁.1 (repsA[a.val]'a.isLt) :=
      ((isTypeClique_eq_true_iff G GA A _ v₁.1).mp htc₁ _ hrA_inA).mpr (mem_clOf_self _ _)
    have h2adj : G.toSimpleGraph.Adj (repsA[a.val]'a.isLt) v₂.1 :=
      (((isTypeClique_eq_true_iff G GA A _ v₂.1).mp htc₂ _ hrA_inA).mpr (mem_clOf_self _ _)).symm
    have hv₁v₂_adj : G.toSimpleGraph.Adj v₁.1 v₂.1 :=
      isClusterGraph_iff_adj_trans.mp hclU'
        ⟨v₁, hv₁U⟩ ⟨⟨repsA[a.val]'a.isLt, hAsub _ hrA_inA⟩, hAU' _ hrA_inA⟩ ⟨v₂, hv₂U⟩
        (fun h => hv₁v₂_ne (congrArg (fun x => x.1.1) h)) h1adj h2adj
    exact not_adj_of_ne_reps hclB (List.getElem_mem b₁.isLt) (List.getElem_mem b₂.isLt) hrne
      hv₁cl hv₂cl ((inducedSubgraphList_adj_iff G B hv₁B hv₂B).mpr hv₁v₂_adj)
  obtain ⟨σ, hσ⟩ := exists_perm_of_partial_inj f hf_inj
  have hU'_le : (U'.card : ℤ) ≤ (A.length : ℤ) +
      (∑ b : Fin q, (cntNone G A GB (repsB[b.val]'b.isLt) : ℤ)) +
      ∑ a : Fin p, ∑ b : Fin q,
        if σ ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0 := by
    rw [Finset.sum_comm, add_assoc, ← Finset.sum_add_distrib]
    let U'A : Finset {v // v ∈ G.vertices} := U'.filter fun v => v.1 ∈ A
    let U'B : Finset {v // v ∈ G.vertices} := U'.filter fun v => v.1 ∉ A
    have hU'split : U'.card = U'A.card + U'B.card :=
      (Finset.card_filter_add_card_filter_not (s := U') (p := fun v => v.1 ∈ A)).symm
    have hU'A_le : U'A.card ≤ A.length := by
      have hinj : (U'A.image Subtype.val).card = U'A.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hsub : U'A.image Subtype.val ⊆ A.toFinset := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      rw [← hinj, ← List.toFinset_card_of_nodup hAnd]
      exact Finset.card_le_card hsub
    have hU'B_le : (U'B.card : ℤ) ≤
        ∑ b : Fin q, ((cntNone G A GB (repsB[b.val]'b.isLt) : ℤ) +
          ∑ a : Fin p, if σ ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) := by
      let part : Fin q → Finset {v // v ∈ G.vertices} := fun b =>
        U'B.filter fun v => v.1 ∈ clOf GB (repsB[b.val]'b.isLt)
      have hcovB : U'B = Finset.univ.biUnion part := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
        constructor
        · intro hv
          have hvB : v.1 ∈ B := List.mem_filter.mpr ⟨v.2, by simp [(Finset.mem_filter.mp hv).2]⟩
          obtain ⟨rB, ⟨hrB_rep, hvcl⟩, _⟩ := exists_unique_rep hclB hvB
          obtain ⟨bIdx, hbLt, rfl⟩ := List.mem_iff_getElem.mp hrB_rep
          exact ⟨⟨bIdx, hbLt⟩, hv, hvcl⟩
        · rintro ⟨_, hv, _⟩; exact hv
      have hU'B_sum : U'B.card ≤ ∑ b : Fin q, (part b).card := by
        rw [hcovB]; exact Finset.card_biUnion_le
      have hU'B_sumZ : (U'B.card : ℤ) ≤ ∑ b : Fin q, ((part b).card : ℤ) := by
        exact_mod_cast hU'B_sum
      refine le_trans hU'B_sumZ (Finset.sum_le_sum fun b _ => ?_)
      dsimp only [f] at hσ
      by_cases hex : ∃ a : Fin p, (∃ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) ∧
          isTypeClique G GA A (repsA[a.val]'a.isLt) v.1 = true) ∧
        (∀ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) →
          isTypeClique G GA A (repsA[a.val]'a.isLt) v.1 = true)
      · let a₀ : Fin p := hex.choose
        have hpart_le : (part b).card ≤ cntType G GA GB A (repsA[a₀.val]'a₀.isLt)
            (repsB[b.val]'b.isLt) := by
          have hinj : ((part b).image Subtype.val).card = (part b).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          have hsub : (part b).image Subtype.val ⊆
              ((clOf GB (repsB[b.val]'b.isLt)).filter
                (isTypeClique G GA A (repsA[a₀.val]'a₀.isLt))).toFinset := by
            intro x hx
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            have hv1 := Finset.mem_filter.mp hv
            have hvU := (Finset.mem_filter.mp hv1.1).1
            exact List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hv1.2, hex.choose_spec.2 v hvU hv1.2⟩)
          rw [← hinj, cntType, ← List.toFinset_card_of_nodup ((clOf_nodup (H :=
            GB) hndB _).filter _)]
          exact Finset.card_le_card hsub
        have hsum_a : (∑ a : Fin p,
            if σ ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) = gain a₀ b := by
          rw [Finset.sum_eq_single a₀]
          · have hpos : σ ⟨a₀.val, by omega⟩ = ⟨b.val, by omega⟩ :=
              (hσ a₀ b).mpr (by dsimp only [a₀, f]; simp only [hex, ↓reduceDIte])
            simp only [hpos, ↓reduceIte]
          · intro a' _ hne
            have hneg : σ ⟨a'.val, by omega⟩ ≠ ⟨b.val, by omega⟩ := fun heq => by
              have hfa' := (hσ a' b).mp heq
              simp only [hex, ↓reduceDIte, Option.some.injEq] at hfa'
              exact hne hfa'.symm
            simp only [hneg, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ a₀) h
        rw [hsum_a]
        dsimp only [gain]
        omega
      · have hallNone : ∀ v ∈ U', v.1 ∈ clOf GB (repsB[b.val]'b.isLt) →
            isTypeNone G A v.1 = true :=
          (hb_type b).resolve_right hex
        have hpart_le : (part b).card ≤ cntNone G A GB (repsB[b.val]'b.isLt) := by
          have hinj : ((part b).image Subtype.val).card = (part b).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          have hsub : (part b).image Subtype.val ⊆
              ((clOf GB (repsB[b.val]'b.isLt)).filter (isTypeNone G A)).toFinset := by
            intro x hx
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            have hv1 := Finset.mem_filter.mp hv
            have hvU := (Finset.mem_filter.mp hv1.1).1
            exact List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hv1.2, hallNone v hvU hv1.2⟩)
          rw [← hinj, cntNone, ← List.toFinset_card_of_nodup ((clOf_nodup (H :=
            GB) hndB _).filter _)]
          exact Finset.card_le_card hsub
        have hsum_a : (∑ a : Fin p,
            if σ ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hneg : σ ⟨a.val, by omega⟩ ≠ ⟨b.val, by omega⟩ := fun heq => by
            have hfa := (hσ a b).mp heq
            simp only [hex, ↓reduceDIte] at hfa
            cases hfa
          simp only [hneg, ↓reduceIte]
        rw [hsum_a, add_zero]
        omega
    omega
  let σ' : Equiv.Perm (Fin inst.n) := σ
  let Mσ : Finset (Fin inst.n × Fin inst.n) := Finset.univ.image fun u => (u, σ' u)
  have hMσ_perf : IsPerfectMatching (fun _ => true) Mσ := by
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h₂
      have hu1 : u₁ = u := (Prod.mk.inj he₁).1
      have hu2 : u₂ = u := (Prod.mk.inj he₂).1
      have hv1 : σ' u₁ = v₁ := (Prod.mk.inj he₁).2
      have hv2 : σ' u₂ = v₂ := (Prod.mk.inj he₂).2
      rw [← hv1, ← hv2, hu1, hu2]
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨w₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨w₂, _, he₂⟩ := Finset.mem_image.mp h₂
      have hu1 : w₁ = u₁ := (Prod.mk.inj he₁).1
      have hu2 : w₂ = u₂ := (Prod.mk.inj he₂).1
      have hv1 : σ' w₁ = v := (Prod.mk.inj he₁).2
      have hv2 : σ' w₂ = v := (Prod.mk.inj he₂).2
      rw [← hu1, ← hu2]
      exact σ'.injective (hv1.trans hv2.symm)
    · ext u
      simp only [Finset.mem_univ, iff_true, mem_matchedLeft]
      exact ⟨σ' u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
    · ext v
      simp only [Finset.mem_univ, iff_true, mem_matchedRight]
      exact ⟨σ'.symm v, Finset.mem_image.mpr ⟨σ'.symm v, Finset.mem_univ _, by simp⟩⟩
  have hcost_le := hmin.2 Mσ hMσ_perf
  have hcost_opt : matchingCost inst.cost (Finset.univ.image fun u => (u, inst.assignedCol u)) =
      ∑ u : Fin (p + q), inst.cost (u, inst.assignedCol u) := by
    rw [inst.image_assignedCol_eq_matching, ← inst.sum_cost_assignedCol]
    rfl
  have hcost_sig : matchingCost inst.cost Mσ = ∑ u : Fin (p + q), inst.cost (u, σ u) := by
    unfold matchingCost
    exact Finset.sum_image (f := inst.cost) (g := fun u : Fin inst.n => (u, σ' u))
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
  let colOpt : Fin (p + q) → Fin (p + q) :=
    fun u => (inst.assignedCol ⟨u.val, by omega⟩).cast hn_eq
  have hcost_opt_eq : (∑ u : Fin (p + q), inst.cost (u, inst.assignedCol u)) =
      ((p + q : ℕ) : ℤ) * (M : ℤ) -
        ∑ a : Fin p, ∑ b : Fin q,
          if colOpt ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0 :=
    hcost_eq colOpt
  rw [hcost_opt, hcost_sig, hcost_opt_eq, hcost_eq σ] at hcost_le
  have hgain_le := (sub_le_sub_iff_left (↑(p + q) * ↑M : ℤ)).mp hcost_le
  have hgain_le' :
      (∑ a : Fin p, ∑ b : Fin q,
        if σ ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) ≤
      (∑ a : Fin p, ∑ b : Fin q,
        if inst.assignedCol ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ then gain a b else 0) := by
    refine hgain_le.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    have hiff : colOpt ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ ↔
        inst.assignedCol ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ := by
      simp [colOpt, Fin.ext_iff]
    simp only [hiff]
  have hU_le_kept : (U'.card : ℤ) ≤ (kept.length : ℤ) := by
    linarith [hU'_le, hkept_eq_gain, hgain_le']
  have hU_le_kept_nat : U'.card ≤ kept.length := Int.ofNat_le.mp hU_le_kept
  change Y.length ≤ Y'.card
  omega

end Papers.arxiv_2404_10023


