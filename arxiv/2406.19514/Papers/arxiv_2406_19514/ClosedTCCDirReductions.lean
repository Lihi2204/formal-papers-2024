module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2406_19514.CliqueToUndirOpenTCC
public import Papers.arxiv_2406_19514.ClosedTCCSelfReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Strict and Directed `Closed-TCC` Reductions (`arXiv:2406.19514`, §5)

Under standard Lean axioms, this module constructs the single-missing-arc (`δ_vd = δ_am = 1`)
subproblem predicates for `Closed-TCC`, the 5-apex `Clique` padding (`k' = m + 5 > 4`), the strict
undirected and strict directed `FPT`-reductions (`redUndirStrictClosed`, `redDirStrictClosed`), and
the 4-snapshot proper bipartite `FPT`-reduction (`redDirNonStrictClosed`) for both strict and
non-strict directed `Closed-TCC` (`Main-Transitivity.tex:1575–1579`).
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Single-Missing-Arc (`δ_vd = δ_am = 1`) Restricted `Closed-TCC` Subproblems -/

/-- Predicate that an undirected `TCCInstance` has a reachability digraph missing only a single arc
and satisfies `tvd = 1` and `tae = 1`. -/
@[expose]
def HasUnitTransitivityDistUndir (strict : Bool) (I : TCCInstance) : Prop :=
  IsMissingSingleArc (I.tgraph.toTemporalGraph.reachabilityDigraph strict) ∧
    I.tgraph.tvd strict = 1 ∧ I.tgraph.tae strict = 1

/-- Predicate that a directed `TCCInstance` has a reachability digraph missing only a single arc
and satisfies `dirTvd = 1` and `dirTae = 1`. -/
@[expose]
def HasUnitTransitivityDistDir (strict : Bool) (I : TCCInstance) : Prop :=
  IsMissingSingleArc (I.tgraph.toDirTemporalGraph.reachabilityDigraph strict) ∧
    I.tgraph.dirTvd strict = 1 ∧ I.tgraph.dirTae strict = 1

/-- Restricted undirected `Closed-TCC` language on single-missing-arc (`tvd = tae = 1`) instances
(`Main-Transitivity.tex:1575–1577`). -/
@[expose]
def SingleMissingArcClosedTCC (strict : Bool) : Set TCCInstance :=
  {I | I ∈ ClosedTCC strict ∧ HasUnitTransitivityDistUndir strict I}

/-- Restricted directed `Closed-TCC` language on single-missing-arc (`dirTvd = dirTae = 1`)
instances (`Main-Transitivity.tex:1575–1577`). -/
@[expose]
def SingleMissingArcDirClosedTCC (strict : Bool) : Set TCCInstance :=
  {I | I ∈ DirClosedTCC strict ∧ HasUnitTransitivityDistDir strict I}

/-! ### 5-Apex Clique Padding (`k' = m + 5 > 4`) -/

/-- Edge list obtained by adding `5` universal apex vertices `n, ..., n + 4` to `E₀` (`u < v < n`).
-/
def padEdges5 (n : ℕ) (E₀ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E₀ ++ ((rangeBin (n + 5)).flatMap fun u ↦
    ((rangeBin 5).filter fun d ↦ decide (u < n + d)).map fun d ↦ (u, n + d))

/-- Polynomial-time computability of `padEdges5` on `CliqueInstance`. -/
theorem computableInPolyTime_padEdges5 :
    ComputableInPolyTime (fun X : CliqueInstance ↦
        padEdges5 X.graph.distinctVertices.length (normEdges X.graph))
      encCliqueInstance (encList (encPair encNat encNat)) := by
  unfold padEdges5
  have hG := encCliqueInstance_graph_polyTime id'
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn_un := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn_un
  have hE₀ := computableInPolyTime_normEdges.comp hG
  have hn5_un := unary_add.comp (hn_un.prod (const 5))
  refine listAppend' hE₀ (flatMapWithInput (computableInPolyTime_rangeBin.comp hn5_un) ?_)
  let enc1 := encPair encCliqueInstance encNat
  have hX1 := fst encCliqueInstance encNat
  have hu1 := snd encCliqueInstance encNat
  apply mapWithInput
  · apply filterWithInput (computableInPolyTime_rangeBin.comp (const 5))
    have hp := fst enc1 encNat
    have hd := snd enc1 encNat
    exact binary_lt' (hu1.comp hp) (binary_add' (hn_bin.comp (hX1.comp hp)) hd)
  · have hp := fst enc1 encNat
    have hd := snd enc1 encNat
    exact (hu1.comp hp).prod (binary_add' (hn_bin.comp (hX1.comp hp)) hd)

private theorem mem_padEdges5_iff {n : ℕ} {E₀ : List (ℕ × ℕ)}
    (hE₀ : ∀ uv ∈ E₀, uv.1 < uv.2 ∧ uv.2 < n) {u v : ℕ} :
    (u, v) ∈ padEdges5 n E₀ ↔
      (u < v ∧ v < n ∧ (u, v) ∈ E₀) ∨ (u < v ∧ n ≤ v ∧ v < n + 5) := by
  simp only [padEdges5, rangeBin_eq, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro (h0 | ⟨u', _, d, ⟨hd, hlt⟩, rfl, rfl⟩)
    · obtain ⟨h1, h2⟩ := hE₀ (u, v) h0
      exact Or.inl ⟨h1, h2, h0⟩
    · exact Or.inr ⟨hlt, by omega, by omega⟩
  · rintro (⟨_, _, h0⟩ | ⟨hlt, hge, hhi⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨u, by omega, v - n, ⟨by omega, by omega⟩, rfl, by omega⟩

/-- Every pair in `padEdges5 n E₀` is strictly ordered and bounded by `n + 5`. -/
theorem padEdges5_valid {n : ℕ} {E₀ : List (ℕ × ℕ)}
    (hE₀ : ∀ uv ∈ E₀, uv.1 < uv.2 ∧ uv.2 < n) :
    ∀ uv ∈ padEdges5 n E₀, uv.1 < uv.2 ∧ uv.2 < n + 5 := by
  rintro ⟨u, v⟩ hmem
  rcases (mem_padEdges5_iff hE₀).mp hmem with ⟨h1, h2, _⟩ | ⟨h1, _, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Adding `5` universal apex vertices shifts the clique threshold from `X.m` to `X.m + 5`. -/
theorem mem_Clique_iff_padEdges5 (X : CliqueInstance) :
    X ∈ Clique ↔
      ∃ C : Finset ℕ, C.card = X.m + 5 ∧
        (∀ u ∈ C, u < X.graph.distinctVertices.length + 5) ∧
        ∀ u ∈ C, ∀ v ∈ C, u < v →
          (u, v) ∈ padEdges5 X.graph.distinctVertices.length (normEdges X.graph) := by
  classical
  set n := X.graph.distinctVertices.length
  set E₀ := normEdges X.graph
  have hE₀ : ∀ uv ∈ E₀, uv.1 < uv.2 ∧ uv.2 < n := fun uv h ↦ by
    obtain ⟨h1, h2, _⟩ := mem_normEdges.mp h; exact ⟨h1, h2⟩
  rw [mem_Clique_iff_normEdges]
  constructor
  · rintro ⟨C₀, hcard₀, hlt₀, hedge₀⟩
    let A : Finset ℕ := (Finset.range 5).image fun d ↦ n + d
    have hinjA : Set.InjOn (fun d : ℕ ↦ n + d) (Finset.range 5 : Set ℕ) :=
      fun a _ b _ h ↦ by dsimp at h; omega
    have hAcard : A.card = 5 := by rw [Finset.card_image_of_injOn hinjA, Finset.card_range]
    have hdisj : Disjoint C₀ A := Finset.disjoint_left.mpr fun u hu0 huA ↦ by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp huA
      have := hlt₀ _ hu0; omega
    refine ⟨C₀ ∪ A, by rw [Finset.card_union_of_disjoint hdisj, hcard₀, hAcard],
      fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rcases Finset.mem_union.mp hu with h0 | hA
      · have := hlt₀ u h0; omega
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hA
        rw [Finset.mem_range] at hd; omega
    · rw [mem_padEdges5_iff hE₀]
      rcases Finset.mem_union.mp hv with hv0 | hvA
      · have hv_lt : v < n := hlt₀ v hv0
        have hu0 : u ∈ C₀ := (Finset.mem_union.mp hu).resolve_right fun huA ↦ by
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp huA; omega
        exact Or.inl ⟨huv, hv_lt, hedge₀ u hu0 v hv0 huv⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hvA
        rw [Finset.mem_range] at hd
        exact Or.inr ⟨huv, by omega, by omega⟩
  · rintro ⟨C, hCcard, hClt, hCedge⟩
    let C₀ := C.filter (· < n)
    let C₁ := C.filter (n ≤ ·)
    have hunion : C₀ ∪ C₁ = C := by
      ext u; simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hu ↦ if h : u < n then Or.inl ⟨hu, h⟩ else Or.inr ⟨hu, by omega⟩⟩
    have hdisj : Disjoint C₀ C₁ := Finset.disjoint_left.mpr fun u h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hC₁_sub : C₁ ⊆ (Finset.range 5).image (fun d ↦ n + d) := fun u hu ↦ by
      obtain ⟨huC, hge⟩ := Finset.mem_filter.mp hu
      have hhi := hClt u huC
      exact Finset.mem_image.mpr ⟨u - n, Finset.mem_range.mpr (by omega), by omega⟩
    have hC₁_le : C₁.card ≤ 5 :=
      (Finset.card_le_card hC₁_sub).trans (Finset.card_image_le.trans (Finset.card_range 5).le)
    have hsplit : C.card = C₀.card + C₁.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    obtain ⟨D, hDC₀, hDcard⟩ := Finset.exists_subset_card_eq (by omega : X.m ≤ C₀.card)
    refine ⟨D, hDcard, fun u hu ↦ (Finset.mem_filter.mp (hDC₀ hu)).2, fun u hu v hv huv ↦ ?_⟩
    have huC := (Finset.mem_filter.mp (hDC₀ hu)).1
    have hv_flt := Finset.mem_filter.mp (hDC₀ hv)
    rcases (mem_padEdges5_iff hE₀).mp (hCedge u huC v hv_flt.1 huv) with ⟨_, _, h0⟩ | ⟨_, hge, _⟩
    · exact h0
    · omega

/-! ### Reductions 1 & 2: Strict Undirected and Strict Directed `Closed-TCC` -/

/-- 1-snapshot strict undirected `Closed-TCC` instance with `k = X.m + 5 > 4`. -/
def baseUndirStrictClosed (X : CliqueInstance) : TCCInstance :=
  let n := X.graph.distinctVertices.length
  ⟨⟨rangeBin (n + 5), [padEdges5 n (normEdges X.graph)]⟩, X.m + 5⟩

/-- Single-missing-arc (`tvd = tae = 1`) reduction for strict undirected `Closed-TCC`. -/
def redUndirStrictClosed (X : CliqueInstance) : TCCInstance :=
  undirClosedSelfRed (baseUndirStrictClosed X)

/-- Single-missing-arc (`dirTvd = dirTae = 1`) reduction for strict directed `Closed-TCC`. -/
def redDirStrictClosed (X : CliqueInstance) : TCCInstance :=
  dirClosedSelfRed ⟨(baseUndirStrictClosed X).tgraph.symmetrizeSnapshots, X.m + 5⟩

private theorem computableInPolyTime_baseUndirStrictClosed :
    ComputableInPolyTime baseUndirStrictClosed encCliqueInstance encTCCInstance := by
  unfold baseUndirStrictClosed
  have hG := encCliqueInstance_graph_polyTime id'
  have hm := encCliqueInstance_m_polyTime id'
  have hn_un := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hverts := computableInPolyTime_rangeBin.comp (unary_add.comp (hn_un.prod (const 5)))
  have hsnaps := cons' computableInPolyTime_padEdges5 (const [])
  exact encTCCInstance_mk_polyTime (encTemporalGraphData_mk_polyTime hverts hsnaps)
    (binary_add' hm (const 5))

/-- Polynomial-time computability of `redUndirStrictClosed`. -/
theorem computableInPolyTime_redUndirStrictClosed :
    ComputableInPolyTime redUndirStrictClosed encCliqueInstance encTCCInstance :=
  computableInPolyTime_undirClosedSelfRed.comp computableInPolyTime_baseUndirStrictClosed

/-- Polynomial-time computability of `redDirStrictClosed`. -/
theorem computableInPolyTime_redDirStrictClosed :
    ComputableInPolyTime redDirStrictClosed encCliqueInstance encTCCInstance := by
  unfold redDirStrictClosed
  apply computableInPolyTime_dirClosedSelfRed.comp
  have htg := TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp
    (encTCCInstance_tgraph_polyTime computableInPolyTime_baseUndirStrictClosed)
  have hk := binary_add' (encCliqueInstance_m_polyTime id') (const 5)
  exact encTCCInstance_mk_polyTime htg hk

private theorem baseUndirStrictClosed_mem_iff (X : CliqueInstance) :
    baseUndirStrictClosed X ∈ ClosedTCC true ↔ X ∈ Clique := by
  classical
  rw [mem_Clique_iff_padEdges5]
  set n := X.graph.distinctVertices.length
  set E := padEdges5 n (normEdges X.graph)
  have hE_valid : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n + 5 :=
    padEdges5_valid fun uv h ↦ ⟨(mem_normEdges.mp h).1, (mem_normEdges.mp h).2.1⟩
  constructor
  · rintro ⟨S, hkS, hcl⟩
    dsimp only [baseUndirStrictClosed] at S hkS hcl
    simp_rw [undir_isClosedTCC_iff, DirectedTemporalGraph.isClosedTCC_iff,
      DirectedTemporalGraph.reachesIn_iff] at hcl
    obtain ⟨D, hDS, hDcard⟩ := Finset.exists_subset_card_eq hkS
    have hinj : Set.InjOn Subtype.val (D : Set {v // v ∈ rangeBin (n + 5)}) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    refine ⟨D.image Subtype.val, by rw [Finset.card_image_of_injOn hinj, hDcard],
      fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      simpa [rangeBin_eq] using u.2
    · obtain ⟨u, huD, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hvD, rfl⟩ := Finset.mem_image.mp hb
      have huv : u ≠ v := fun h ↦ (ne_of_lt hab) (congrArg Subtype.val h)
      obtain ⟨p, _⟩ := hcl (hDS huD) (hDS hvD)
      obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints huv p
      have hlen1 : p.times.length = 1 := by
        by_contra hgt
        have h2 : 1 < p.times.length := by omega
        have hlt := p.timeRel_of_lt (i := 0) (j := 1) (by omega) h2
        simp only [timeRel_true, Fin.lt_def] at hlt
        have ht0 : (p.times[0]'(by omega)).1 < 1 := (p.times[0]'(by omega)).2
        have ht1 : (p.times[1]'h2).1 < 1 := (p.times[1]'h2).2
        omega
      have hv1 : p.verts[1]'(by have := p.length_verts; omega) = v := by simpa [hlen1] using hvr
      have hadj := p.adj_step 0 hpos
      rw [hv0, hv1] at hadj
      have ht0_z : (p.times[0]'hpos).1 = 0 := by
        have : (p.times[0]'hpos).1 < 1 := (p.times[0]'hpos).2; omega
      change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ [E][(p.times[0]'hpos).1] ∨
        (v.1, u.1) ∈ [E][(p.times[0]'hpos).1]) at hadj
      simp only [ht0_z, List.getElem_cons_zero] at hadj
      rcases hadj.2 with h1 | h2
      · exact h1
      · have := (hE_valid _ h2).1; omega
  · rintro ⟨C, hCcard, hClt, hCedge⟩
    have hmem : ∀ i ∈ C, i ∈ rangeBin (n + 5) := fun i hi ↦ by
      rw [rangeBin_eq, List.mem_range]; exact hClt i hi
    let fC : ℕ → {v // v ∈ (baseUndirStrictClosed X).tgraph.vertices} :=
      fun i ↦ if hi : i ∈ C then ⟨i, hmem i hi⟩ else ⟨0, by
        simp [baseUndirStrictClosed, rangeBin_eq]⟩
    have hinj : Set.InjOn fC (C : Set ℕ) := fun a ha b hb hab ↦ by
      have ha' : (fC a).1 = a := by simp [fC, Finset.mem_coe.mp ha]
      have hb' : (fC b).1 = b := by simp [fC, Finset.mem_coe.mp hb]
      rw [← ha', ← hb', hab]
    refine ⟨C.image fC, by rw [Finset.card_image_of_injOn hinj, hCcard]; rfl, ?_⟩
    rw [undir_isClosedTCC_iff, DirectedTemporalGraph.isClosedTCC_iff]
    intro x hx y hy
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hy
    by_cases huv : u = v
    · subst huv; exact DirectedTemporalGraph.reachesIn_refl hx
    · rw [DirectedTemporalGraph.reachesIn_iff]
      have hui : (fC u).1 = u := by simp [fC, huC]
      have hvj : (fC v).1 = v := by simp [fC, hvC]
      let t0 : Fin (baseUndirStrictClosed X).tgraph.toTemporalGraph.toDirected.lifetime :=
        ⟨0, by simp [baseUndirStrictClosed]⟩
      have hadj : ((baseUndirStrictClosed X).tgraph.toTemporalGraph.toDirected.snapshot t0).Adj
          (fC u) (fC v) := by
        change (fC u).1 ≠ (fC v).1 ∧ (((fC u).1, (fC v).1) ∈ E ∨ ((fC v).1, (fC u).1) ∈ E)
        rw [hui, hvj]
        refine ⟨huv, ?_⟩
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact Or.inl (hCedge u huC v hvC hlt)
        · exact Or.inr (hCedge v hvC u huC hgt)
      refine ⟨DirectedTemporalGraph.TemporalPath.single true t0 hadj, fun z hz ↦ ?_⟩
      simp only [DirectedTemporalGraph.TemporalPath.single_verts, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption

/-- Correctness and unit-distance invariant of `redUndirStrictClosed`. -/
theorem redUndirStrictClosed_spec (X : CliqueInstance) :
    (redUndirStrictClosed X ∈ ClosedTCC true ↔ X ∈ Clique) ∧
      HasUnitTransitivityDistUndir true (redUndirStrictClosed X) ∧
      (redUndirStrictClosed X).k = X.m + 5 := by
  have hself := (ctcc_self_reduction_undir true).2 (baseUndirStrictClosed X)
    (by dsimp [baseUndirStrictClosed]; omega)
  refine ⟨hself.2.1.trans (baseUndirStrictClosed_mem_iff X),
    ⟨hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2⟩, hself.1⟩

/-- Correctness and unit-distance invariant of `redDirStrictClosed`. -/
theorem redDirStrictClosed_spec (X : CliqueInstance) :
    (redDirStrictClosed X ∈ DirClosedTCC true ↔ X ∈ Clique) ∧
      HasUnitTransitivityDistDir true (redDirStrictClosed X) ∧
      (redDirStrictClosed X).k = X.m + 5 := by
  let B : TCCInstance := ⟨(baseUndirStrictClosed X).tgraph.symmetrizeSnapshots, X.m + 5⟩
  have hB : B ∈ DirClosedTCC true ↔ X ∈ Clique := by
    have heq : (baseUndirStrictClosed X).k = X.m + 5 := rfl
    have hsym :=
      (mem_ClosedTCC_iff_symmetrizeSnapshots (strict := true) (I := baseUndirStrictClosed X)).symm
    rw [heq] at hsym
    exact hsym.trans (baseUndirStrictClosed_mem_iff X)
  have hself := (ctcc_self_reduction_dir true).2 B (by dsimp [B]; omega)
  exact ⟨hself.2.1.trans hB, ⟨hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2⟩, hself.1⟩

/-! ### Reduction 3: 4-Snapshot Proper Bipartite Gadget for Non-Strict `DirClosedTCC false` -/

/-- Four-step strict temporal path `a →[t₁] b →[t₂] c →[t₃] d →[t₄] e`. -/
@[expose]
def path4Strict {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c d e : V}
    {t₁ t₂ t₃ t₄ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1) (ht23 : t₂.1 < t₃.1)
    (ht34 : t₃.1 < t₄.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c)
    (h3 : (ℋ.snapshot t₃).Adj c d) (h4 : (ℋ.snapshot t₄).Adj d e) :
    ℋ.TemporalPath true a e where
  verts := [a, b, c, d, e]
  verts_ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  times := [t₁, t₂, t₃, t₄]
  length_verts := rfl
  adj_step i hi := by
    rcases (by simp at hi; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  time_chain := by
    simp [timeRel_true, Fin.lt_def, ht12, ht23, ht34]

@[simp]
theorem path4Strict_verts {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c d e : V}
    {t₁ t₂ t₃ t₄ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1) (ht23 : t₂.1 < t₃.1)
    (ht34 : t₃.1 < t₄.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c)
    (h3 : (ℋ.snapshot t₃).Adj c d) (h4 : (ℋ.snapshot t₄).Adj d e) :
    (path4Strict ht12 ht23 ht34 h1 h2 h3 h4).verts = [a, b, c, d, e] :=
  rfl

private def mcEncV (N i u : ℕ) : ℕ :=
  2 * (i * N + u)

private def mcEncE (M N i j u v : ℕ) : ℕ :=
  2 * (((i * M + j) * N + u) * N + v) + 1

private def mcPairsIJ (M : ℕ) : List (ℕ × ℕ) :=
  (rangeBin M).flatMap fun i ↦
    ((rangeBin M).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (i, j)

/-- 4-snapshot proper bipartite `MulticoloredClique` gadget on `M` parts of `[0, N)` and directed
half-edges `H`. -/
def mcProperDirGraph (M N : ℕ) (H : List (ℕ × ℕ)) : TemporalGraphData :=
  let vList := (rangeBin M).flatMap fun i ↦ (rangeBin N).map fun u ↦ mcEncV N i u
  let ijs := mcPairsIJ M
  let eList := ijs.flatMap fun ij ↦ H.map fun uv ↦ mcEncE M N ij.1 ij.2 uv.1 uv.2
  let snapEV := ijs.flatMap fun ij ↦
    H.map fun uv ↦ (mcEncE M N ij.1 ij.2 uv.1 uv.2, mcEncV N ij.2 uv.2)
  let snapVE := ijs.flatMap fun ij ↦
    H.map fun uv ↦ (mcEncV N ij.1 uv.1, mcEncE M N ij.1 ij.2 uv.1 uv.2)
  ⟨vList ++ eList, [snapEV, snapVE, snapEV, snapVE]⟩

/-- Constant 1-vertex no-instance with target `k = 5 > 4`. -/
@[expose]
def closedNoTCC5 : TCCInstance where
  tgraph := ⟨[0], []⟩
  k := 5

private theorem closedNoTCC5_notMem_DirClosedTCC (strict : Bool) :
    closedNoTCC5 ∉ DirClosedTCC strict := by
  rintro ⟨S, hk, _⟩
  have hle : S.card ≤ 1 := by
    have : Fintype.card {v // v ∈ closedNoTCC5.tgraph.vertices} = 1 := by decide
    exact (Finset.card_le_univ S).trans_eq this
  have hk' : 5 ≤ S.card := hk
  omega

/-- Unary-capped `min (n + 1) X.m` for polytime grid construction. -/
private def capM (X : CliqueInstance) : ℕ :=
  ((rangeBin (X.graph.distinctVertices.length + 1)).filter fun j ↦ decide (j < X.m)).length

private theorem capM_eq_of_le {X : CliqueInstance}
    (hle : X.m ≤ X.graph.distinctVertices.length) : capM X = X.m := by
  unfold capM
  rw [rangeBin_eq]
  have hnd : ((List.range (X.graph.distinctVertices.length + 1)).filter fun j ↦
      decide (j < X.m)).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  have hfin : ((List.range (X.graph.distinctVertices.length + 1)).filter fun j ↦
      decide (j < X.m)).toFinset = Finset.range X.m := by
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]
    omega
  rw [hfin, Finset.card_range]

private theorem computableInPolyTime_capM :
    ComputableInPolyTime capM encCliqueInstance encUnary := by
  unfold capM
  have hG := encCliqueInstance_graph_polyTime id'
  have hn_un := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  apply (length_list encNat).comp
  apply filterWithInput
    (computableInPolyTime_rangeBin.comp (unary_add.comp (hn_un.prod (const 1))))
  exact binary_lt' (snd encCliqueInstance encNat)
    (encCliqueInstance_m_polyTime (fst encCliqueInstance encNat))

/-- Base proper directed `Closed-TCC` instance (`k = (X.m + 5)^2 ≥ 25 > 4` when `X.m ≤ n`, or
`closedNoTCC5` with `k = 5 > 4` when `n < X.m`). -/
def baseDirProperClosed (X : CliqueInstance) : TCCInstance :=
  let n := X.graph.distinctVertices.length
  if decide (n < X.m) then closedNoTCC5
  else
    let M := capM X + 5
    let H := halfEdges (padEdges5 n (normEdges X.graph))
    ⟨mcProperDirGraph M (n + 5) H, M * M⟩

/-- Single-missing-arc (`dirTvd = dirTae = 1`) FPT-reduction for non-strict (and strict)
`DirClosedTCC`. -/
def redDirNonStrictClosed (X : CliqueInstance) : TCCInstance :=
  dirClosedSelfRed (baseDirProperClosed X)

private theorem computableInPolyTime_baseDirProperClosed :
    ComputableInPolyTime baseDirProperClosed encCliqueInstance encTCCInstance := by
  unfold baseDirProperClosed
  have hG := encCliqueInstance_graph_polyTime id'
  have hm := encCliqueInstance_m_polyTime id'
  have hn_un := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hn_bin := unary_to_binary.comp hn_un
  have hN_un := unary_add.comp (hn_un.prod (const 5))
  have hN_bin := unary_to_binary.comp hN_un
  have hM_un := unary_add.comp (computableInPolyTime_capM.prod (const 5))
  have hM_bin := unary_to_binary.comp hM_un
  have hH : ComputableInPolyTime
      (fun X : CliqueInstance ↦ halfEdges (padEdges5 X.graph.distinctVertices.length
        (normEdges X.graph)))
      encCliqueInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_halfEdges.comp computableInPolyTime_padEdges5
  have hijs : ComputableInPolyTime (fun X : CliqueInstance ↦ mcPairsIJ (capM X + 5))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    unfold mcPairsIJ
    apply flatMapWithInput (computableInPolyTime_rangeBin.comp hM_un)
    let enc1 := encPair encCliqueInstance encNat
    have hX1 := fst encCliqueInstance encNat
    have hi1 := snd encCliqueInstance encNat
    apply mapWithInput
    · apply filterWithInput (computableInPolyTime_rangeBin.comp (hM_un.comp hX1))
      have hp := fst enc1 encNat
      have hj := snd enc1 encNat
      exact bool_not.comp (decide_eq' (hi1.comp hp) hj)
    · exact (hi1.comp (fst enc1 encNat)).prod (snd enc1 encNat)
  have hvList : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (rangeBin (capM X + 5)).flatMap fun i ↦
          (rangeBin (X.graph.distinctVertices.length + 5)).map fun u ↦
            mcEncV (X.graph.distinctVertices.length + 5) i u)
      encCliqueInstance (encList encNat) := by
    apply flatMapWithInput (computableInPolyTime_rangeBin.comp hM_un)
    let enc1 := encPair encCliqueInstance encNat
    have hX1 := fst encCliqueInstance encNat
    have hi1 := snd encCliqueInstance encNat
    apply mapWithInput (computableInPolyTime_rangeBin.comp (hN_un.comp hX1))
    have hp := fst enc1 encNat
    have hu := snd enc1 encNat
    have hN2 := hN_bin.comp (hX1.comp hp)
    exact binary_mul' (const 2) (binary_add' (binary_mul' (hi1.comp hp) hN2) hu)
  let encP := encPair encNat encNat
  let enc1 := encPair encCliqueInstance encP
  have hencE_body : ComputableInPolyTime
      (fun q : (CliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        mcEncE (capM q.1.1 + 5) (q.1.1.graph.distinctVertices.length + 5)
          q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair enc1 encP) encNat := by
    have hp := fst enc1 encP
    have huv := snd enc1 encP
    have hX2 := (fst encCliqueInstance encP).comp hp
    have hij := (snd encCliqueInstance encP).comp hp
    have hi := (fst encNat encNat).comp hij
    have hj := (snd encNat encNat).comp hij
    have hu := (fst encNat encNat).comp huv
    have hv := (snd encNat encNat).comp huv
    have hM2 := hM_bin.comp hX2
    have hN2 := hN_bin.comp hX2
    have t1 := binary_add' (binary_mul' hi hM2) hj
    have t2 := binary_add' (binary_mul' t1 hN2) hu
    have t3 := binary_add' (binary_mul' t2 hN2) hv
    exact binary_add' (binary_mul' (const 2) t3) (const 1)
  have heList : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (mcPairsIJ (capM X + 5)).flatMap fun ij ↦
          (halfEdges (padEdges5 X.graph.distinctVertices.length (normEdges X.graph))).map fun uv ↦
            mcEncE (capM X + 5) (X.graph.distinctVertices.length + 5) ij.1 ij.2 uv.1 uv.2)
      encCliqueInstance (encList encNat) := by
    apply flatMapWithInput hijs
    exact mapWithInput (hH.comp (fst encCliqueInstance encP)) hencE_body
  have hsnapEV : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (mcPairsIJ (capM X + 5)).flatMap fun ij ↦
          (halfEdges (padEdges5 X.graph.distinctVertices.length (normEdges X.graph))).map fun uv ↦
            (mcEncE (capM X + 5) (X.graph.distinctVertices.length + 5) ij.1 ij.2 uv.1 uv.2,
              mcEncV (X.graph.distinctVertices.length + 5) ij.2 uv.2))
      encCliqueInstance (encList encP) := by
    apply flatMapWithInput hijs
    apply mapWithInput (hH.comp (fst encCliqueInstance encP))
    have hp := fst enc1 encP
    have huv := snd enc1 encP
    have hX2 := (fst encCliqueInstance encP).comp hp
    have hj := (snd encNat encNat).comp ((snd encCliqueInstance encP).comp hp)
    have hv := (snd encNat encNat).comp huv
    have hv_enc := binary_mul' (const 2) (binary_add' (binary_mul' hj (hN_bin.comp hX2)) hv)
    exact hencE_body.prod hv_enc
  have hsnapVE : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (mcPairsIJ (capM X + 5)).flatMap fun ij ↦
          (halfEdges (padEdges5 X.graph.distinctVertices.length (normEdges X.graph))).map fun uv ↦
            (mcEncV (X.graph.distinctVertices.length + 5) ij.1 uv.1,
              mcEncE (capM X + 5) (X.graph.distinctVertices.length + 5) ij.1 ij.2 uv.1 uv.2))
      encCliqueInstance (encList encP) := by
    apply flatMapWithInput hijs
    apply mapWithInput (hH.comp (fst encCliqueInstance encP))
    have hp := fst enc1 encP
    have huv := snd enc1 encP
    have hX2 := (fst encCliqueInstance encP).comp hp
    have hi := (fst encNat encNat).comp ((snd encCliqueInstance encP).comp hp)
    have hu := (fst encNat encNat).comp huv
    have hu_enc := binary_mul' (const 2) (binary_add' (binary_mul' hi (hN_bin.comp hX2)) hu)
    exact hu_enc.prod hencE_body
  have hmain : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        let n := X.graph.distinctVertices.length
        let M := capM X + 5
        let H := halfEdges (padEdges5 n (normEdges X.graph))
        (⟨mcProperDirGraph M (n + 5) H, M * M⟩ : TCCInstance))
      encCliqueInstance encTCCInstance := by
    unfold mcProperDirGraph
    have hsnaps := cons' hsnapEV (cons' hsnapVE (cons' hsnapEV (cons' hsnapVE (const []))))
    exact encTCCInstance_mk_polyTime
      (encTemporalGraphData_mk_polyTime (listAppend' hvList heList) hsnaps)
      (binary_mul' hM_bin hM_bin)
  exact (binary_lt' hn_bin hm).ite (const closedNoTCC5) hmain

/-- Polynomial-time computability of `redDirNonStrictClosed`. -/
theorem computableInPolyTime_redDirNonStrictClosed :
    ComputableInPolyTime redDirNonStrictClosed encCliqueInstance encTCCInstance :=
  computableInPolyTime_dirClosedSelfRed.comp computableInPolyTime_baseDirProperClosed

private theorem mul_add_div_right_of_lt {B q r : ℕ} (hr : r < B) :
    (q * B + r) / B = q := by
  have hB : 0 < B := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hr, add_zero]

private theorem mcEncV_inj {N i₁ u₁ i₂ u₂ : ℕ} (hu₁ : u₁ < N) (hu₂ : u₂ < N)
    (heq : mcEncV N i₁ u₁ = mcEncV N i₂ u₂) : i₁ = i₂ ∧ u₁ = u₂ := by
  dsimp only [mcEncV] at heq
  have h1 : i₁ * N + u₁ = i₂ * N + u₂ := by omega
  have hdiv : (i₁ * N + u₁) / N = (i₂ * N + u₂) / N := congrArg (· / N) h1
  rw [mul_add_div_right_of_lt hu₁, mul_add_div_right_of_lt hu₂] at hdiv
  exact ⟨hdiv, by subst hdiv; omega⟩

private theorem mcEncE_inj {M N i₁ j₁ u₁ v₁ i₂ j₂ u₂ v₂ : ℕ}
    (hj₁ : j₁ < M) (hj₂ : j₂ < M) (hu₁ : u₁ < N) (hu₂ : u₂ < N)
    (hv₁ : v₁ < N) (hv₂ : v₂ < N)
    (heq : mcEncE M N i₁ j₁ u₁ v₁ = mcEncE M N i₂ j₂ u₂ v₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  dsimp only [mcEncE] at heq
  have h1 : ((i₁ * M + j₁) * N + u₁) * N + v₁ = ((i₂ * M + j₂) * N + u₂) * N + v₂ := by omega
  have qv := congrArg (· / N) h1
  rw [mul_add_div_right_of_lt hv₁, mul_add_div_right_of_lt hv₂] at qv
  have hv_eq : v₁ = v₂ := by rw [qv] at h1; omega
  have qu := congrArg (· / N) qv
  rw [mul_add_div_right_of_lt hu₁, mul_add_div_right_of_lt hu₂] at qu
  have hu_eq : u₁ = u₂ := by rw [qu] at qv; omega
  have qi := congrArg (· / M) qu
  rw [mul_add_div_right_of_lt hj₁, mul_add_div_right_of_lt hj₂] at qi
  exact ⟨qi, by rw [qi] at qu; omega, hu_eq, hv_eq⟩

private theorem mem_mcPairsIJ {M : ℕ} {ij : ℕ × ℕ} :
    ij ∈ mcPairsIJ M ↔ ij.1 < M ∧ ij.2 < M ∧ ij.1 ≠ ij.2 := by
  rcases ij with ⟨i, j⟩
  simp only [mcPairsIJ, rangeBin_eq, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hne⟩, rfl, rfl⟩; exact ⟨hi', hj', hne⟩
  · rintro ⟨hi, hj, hne⟩; exact ⟨i, hi, j, ⟨hj, hne⟩, rfl, rfl⟩

private theorem mem_mcProperDirGraph_vertices {M N : ℕ} {H : List (ℕ × ℕ)} {z : ℕ} :
    z ∈ (mcProperDirGraph M N H).vertices ↔
      (∃ i < M, ∃ u < N, z = mcEncV N i u) ∨
        (∃ i < M, ∃ j < M, i ≠ j ∧ ∃ uv ∈ H, z = mcEncE M N i j uv.1 uv.2) := by
  simp only [mcProperDirGraph, rangeBin_eq, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map, mem_mcPairsIJ]
  constructor
  · rintro (⟨i, hi, u, hu, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hj, hij⟩, uv, huv, rfl⟩)
    · exact Or.inl ⟨i, hi, u, hu, rfl⟩
    · exact Or.inr ⟨i, hi, j, hj, hij, uv, huv, rfl⟩
  · rintro (⟨i, hi, u, hu, rfl⟩ | ⟨i, hi, j, hj, hij, uv, huv, rfl⟩)
    · exact Or.inl ⟨i, hi, u, hu, rfl⟩
    · exact Or.inr ⟨⟨i, j⟩, ⟨hi, hj, hij⟩, uv, huv, rfl⟩

private theorem mcProperDirGraph_snap_adj {M N : ℕ} {H : List (ℕ × ℕ)} :
    let ℋ := (mcProperDirGraph M N H).toDirTemporalGraph
    (∀ (t : Fin ℋ.lifetime), (t.1 = 0 ∨ t.1 = 2) → ∀ x y,
      (ℋ.snapshot t).Adj x y ↔
        ∃ i < M, ∃ j < M, i ≠ j ∧ ∃ uv ∈ H,
          x.1 = mcEncE M N i j uv.1 uv.2 ∧ y.1 = mcEncV N j uv.2) ∧
    (∀ (t : Fin ℋ.lifetime), (t.1 = 1 ∨ t.1 = 3) → ∀ x y,
      (ℋ.snapshot t).Adj x y ↔
        ∃ i < M, ∃ j < M, i ≠ j ∧ ∃ uv ∈ H,
          x.1 = mcEncV N i uv.1 ∧ y.1 = mcEncE M N i j uv.1 uv.2) := by
  refine ⟨fun t ht x y ↦ ?_, fun t ht x y ↦ ?_⟩
  · have ht' : t.1 < (mcProperDirGraph M N H).snapshots.length := t.2
    change (x.1 ≠ y.1 ∧ (x.1, y.1) ∈ (mcProperDirGraph M N H).snapshots[t.1]'ht') ↔ _
    have hget : (mcProperDirGraph M N H).snapshots[t.1]'ht' =
        (mcPairsIJ M).flatMap fun ij ↦
          H.map fun uv ↦ (mcEncE M N ij.1 ij.2 uv.1 uv.2, mcEncV N ij.2 uv.2) := by
      rcases ht with h | h <;> simp [mcProperDirGraph, h]
    rw [hget]
    simp only [List.mem_flatMap, List.mem_map, mem_mcPairsIJ, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨i, j⟩, ⟨hi, hj, hij⟩, uv, huv, hx, hy⟩
      exact ⟨i, hi, j, hj, hij, uv, huv, hx.symm, hy.symm⟩
    · rintro ⟨i, hi, j, hj, hij, uv, huv, hx, hy⟩
      exact ⟨by dsimp [mcEncE, mcEncV] at hx hy; omega,
        ⟨i, j⟩, ⟨hi, hj, hij⟩, uv, huv, hx.symm, hy.symm⟩
  · have ht' : t.1 < (mcProperDirGraph M N H).snapshots.length := t.2
    change (x.1 ≠ y.1 ∧ (x.1, y.1) ∈ (mcProperDirGraph M N H).snapshots[t.1]'ht') ↔ _
    have hget : (mcProperDirGraph M N H).snapshots[t.1]'ht' =
        (mcPairsIJ M).flatMap fun ij ↦
          H.map fun uv ↦ (mcEncV N ij.1 uv.1, mcEncE M N ij.1 ij.2 uv.1 uv.2) := by
      rcases ht with h | h <;> simp [mcProperDirGraph, h]
    rw [hget]
    simp only [List.mem_flatMap, List.mem_map, mem_mcPairsIJ, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨i, j⟩, ⟨hi, hj, hij⟩, uv, huv, hx, hy⟩
      exact ⟨i, hi, j, hj, hij, uv, huv, hx.symm, hy.symm⟩
    · rintro ⟨i, hi, j, hj, hij, uv, huv, hx, hy⟩
      exact ⟨by dsimp [mcEncE, mcEncV] at hx hy; omega,
        ⟨i, j⟩, ⟨hi, hj, hij⟩, uv, huv, hx.symm, hy.symm⟩

private theorem mcProperDirGraph_isProper (M N : ℕ) (H : List (ℕ × ℕ)) :
    (mcProperDirGraph M N H).toDirTemporalGraph.IsProper := by
  rw [DirectedTemporalGraph.isProper_iff]
  obtain ⟨hev, hve⟩ := mcProperDirGraph_snap_adj (M := M) (N := N) (H := H)
  intro t z
  have ht_lt : t.1 < 4 := t.2
  by_cases hpar : z.1 % 2 = 0
  · by_cases heven_t : t.1 = 0 ∨ t.1 = 2
    · left; intro w hadj
      obtain ⟨i, _, j, _, _, uv, _, h1, _⟩ := (hev t heven_t z w).mp hadj
      dsimp [mcEncE] at h1; omega
    · right; intro w hadj
      have hodd_t : t.1 = 1 ∨ t.1 = 3 := by omega
      obtain ⟨i, _, j, _, _, uv, _, _, h2⟩ := (hve t hodd_t w z).mp hadj
      dsimp [mcEncE] at h2; omega
  · by_cases heven_t : t.1 = 0 ∨ t.1 = 2
    · right; intro w hadj
      obtain ⟨i, _, j, _, _, uv, _, _, h2⟩ := (hev t heven_t w z).mp hadj
      dsimp [mcEncV] at h2; omega
    · left; intro w hadj
      have hodd_t : t.1 = 1 ∨ t.1 = 3 := by omega
      obtain ⟨i, _, j, _, _, uv, _, h1, _⟩ := (hve t hodd_t z w).mp hadj
      dsimp [mcEncV] at h1; omega

private theorem mcProperDirGraph_closedTCC_iff {M N : ℕ} {H : List (ℕ × ℕ)}
    (hM : 2 ≤ M) (hH : ∀ uv ∈ H, uv.1 < N ∧ uv.2 < N ∧ uv.1 ≠ uv.2) :
    (⟨mcProperDirGraph M N H, M * M⟩ : TCCInstance) ∈ DirClosedTCC true ↔
      ∃ f : Fin M → ℕ, (∀ i, f i < N) ∧
        ∀ i j : Fin M, i ≠ j → (f i, f j) ∈ H := by
  classical
  obtain ⟨hev, hve⟩ := mcProperDirGraph_snap_adj (M := M) (N := N) (H := H)
  constructor
  · rintro ⟨S, hkS, hcl⟩
    dsimp only at S hkS hcl
    simp_rw [DirectedTemporalGraph.isClosedTCC_iff,
      DirectedTemporalGraph.reachesIn_iff] at hcl
    have hcard_ge4 : 4 ≤ S.card := by nlinarith
    -- No two distinct vertices in the same `V_i` can reach each other strictly
    have hVi_unique : ∀ x ∈ S, ∀ y ∈ S, ∀ i < M, ∀ u₁ < N, ∀ u₂ < N,
        x.1 = mcEncV N i u₁ → y.1 = mcEncV N i u₂ → x = y := by
      intro x hxS y hyS i _ u₁ hu₁ u₂ hu₂ hx hy
      by_contra hxy
      obtain ⟨p, _⟩ := hcl hxS hyS
      obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hxy p
      have hpv := p.length_verts
      have hadj0 := p.adj_step 0 hpos
      rw [hv0] at hadj0
      have ht0_lt : (p.times[0]'hpos).1 < 4 := (p.times[0]'hpos).2
      have ht0_odd : (p.times[0]'hpos).1 = 1 ∨ (p.times[0]'hpos).1 = 3 := by
        by_contra hno
        have hev0 : (p.times[0]'hpos).1 = 0 ∨ (p.times[0]'hpos).1 = 2 := by omega
        obtain ⟨a, _, b, _, _, uv, _, h1, _⟩ := (hev _ hev0 x _).mp hadj0
        dsimp [mcEncV, mcEncE] at hx h1; omega
      let r := p.times.length
      have hadjr := p.adj_step (r - 1) (by omega)
      have hlast : p.verts[r - 1 + 1]'(by omega) = y := by
        simpa [r, Nat.sub_add_cancel hpos] using hvr
      rw [hlast] at hadjr
      have htr_lt : (p.times[r - 1]'(by omega)).1 < 4 := (p.times[r - 1]'(by omega)).2
      have htr_even : (p.times[r - 1]'(by omega)).1 = 0 ∨ (p.times[r - 1]'(by omega)).1 = 2 := by
        by_contra hno
        have hoddr : (p.times[r - 1]'(by omega)).1 = 1 ∨ (p.times[r - 1]'(by omega)).1 = 3 := by
          omega
        obtain ⟨a, _, b, _, _, uv, _, _, h2⟩ := (hve _ hoddr _ y).mp hadjr
        dsimp [mcEncV, mcEncE] at hy h2; omega
      have hgt1 : 1 < r := by
        by_contra hle1
        have heq_t : p.times[r - 1]'(by omega) = p.times[0]'hpos := by congr 1; omega
        rw [heq_t] at htr_even
        rcases ht0_odd with h1 | h3 <;> rcases htr_even with h0 | h2 <;> omega
      have hlt_0r := p.timeRel_of_lt (i := 0) (j := r - 1) (by omega) (by omega)
      simp only [timeRel_true, Fin.lt_def] at hlt_0r
      have ht0_eq1 : (p.times[0]'hpos).1 = 1 ∧ (p.times[r - 1]'(by omega)).1 = 2 := by
        rcases ht0_odd with h1 | h3 <;> rcases htr_even with h0 | h2 <;> omega
      have hr2 : r = 2 := by
        by_contra hne2
        have h01 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) (by omega)
        have h1r := p.timeRel_of_lt (i := 1) (j := r - 1) (by omega) (by omega)
        simp only [timeRel_true, Fin.lt_def] at h01 h1r
        omega
      obtain ⟨i', _, j', hj', hij', uv, huv, hx_e, hm1⟩ :=
        (hve _ (Or.inl ht0_eq1.1) x _).mp hadj0
      have hv_idx : p.verts[r - 1]'(by omega) = p.verts[1]'(by omega) := by congr 1; omega
      rw [hv_idx] at hadjr
      obtain ⟨i'', _, j'', hj'', _, uv', huv', hm2, hy_e⟩ :=
        (hev _ (Or.inr ht0_eq1.2) _ y).mp hadjr
      obtain ⟨hi_eq, _⟩ := mcEncV_inj hu₁ (hH uv huv).1 (hx.symm.trans hx_e)
      obtain ⟨_, hj_eq, _, _⟩ := mcEncE_inj hj' hj'' (hH uv huv).1 (hH uv' huv').1
        (hH uv huv).2.1 (hH uv' huv').2.1 (hm1.symm.trans hm2)
      obtain ⟨hj2_eq, _⟩ := mcEncV_inj (hH uv' huv').2.1 hu₂ (hy_e.symm.trans hy)
      exact hij' (by omega)
    -- Every `E(i, j, u, v) ∈ S` forces `V(i, u) ∈ S` and `V(j, v) ∈ S`
    have hE_endpoints_in_S : ∀ z ∈ S, ∀ i < M, ∀ j < M, i ≠ j → ∀ uv ∈ H,
        z.1 = mcEncE M N i j uv.1 uv.2 →
        (∃ x ∈ S, x.1 = mcEncV N i uv.1) ∧ (∃ y ∈ S, y.1 = mcEncV N j uv.2) := by
      intro z hzS i _ j hj _ uv huv hz
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨w, hwS, hwz⟩ : ∃ w ∈ S, w ≠ z :=
        if haz : a = z then ⟨b, hbS, haz ▸ hab.symm⟩ else ⟨a, haS, haz⟩
      -- Outgoing step from `z` to `w`
      obtain ⟨p_out, hp_out⟩ := hcl hzS hwS
      obtain ⟨hpos_o, hv0_o, _⟩ := path_pos_and_endpoints hwz.symm p_out
      have hadj_o := p_out.adj_step 0 hpos_o
      rw [hv0_o] at hadj_o
      have ht_o_ev : (p_out.times[0]'hpos_o).1 = 0 ∨ (p_out.times[0]'hpos_o).1 = 2 := by
        have hlt4 : (p_out.times[0]'hpos_o).1 < 4 := (p_out.times[0]'hpos_o).2
        by_contra hno
        obtain ⟨_, _, _, _, _, _, _, h1, _⟩ :=
          (hve _ (by omega) z _).mp hadj_o
        dsimp [mcEncV, mcEncE] at hz h1; omega
      obtain ⟨i', _, j', hj', _, uv', huv', hz_o, hy_o⟩ := (hev _ ht_o_ev z _).mp hadj_o
      obtain ⟨_, hj_eq, _, hv_eq⟩ := mcEncE_inj hj hj' (hH uv huv).1 (hH uv' huv').1
        (hH uv huv).2.1 (hH uv' huv').2.1 (hz.symm.trans hz_o)
      have hy_mem_S : p_out.verts[1]'(by have := p_out.length_verts; omega) ∈ S :=
        hp_out _ (List.getElem_mem (by have := p_out.length_verts; omega))
      -- Incoming step from `w` to `z`
      obtain ⟨p_in, hp_in⟩ := hcl hwS hzS
      obtain ⟨hpos_i, _, hvr_i⟩ := path_pos_and_endpoints hwz p_in
      let ri := p_in.times.length
      have hadj_i := p_in.adj_step (ri - 1) (by omega)
      have hlast_i : p_in.verts[ri - 1 + 1]'(by have := p_in.length_verts; omega) = z := by
        simpa [ri, Nat.sub_add_cancel hpos_i] using hvr_i
      rw [hlast_i] at hadj_i
      have ht_i_od : (p_in.times[ri - 1]'(by omega)).1 = 1 ∨
          (p_in.times[ri - 1]'(by omega)).1 = 3 := by
        have hlt4 : (p_in.times[ri - 1]'(by omega)).1 < 4 := (p_in.times[ri - 1]'(by omega)).2
        by_contra hno
        obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := (hev _ (by omega) _ z).mp hadj_i
        dsimp [mcEncV, mcEncE] at hz h2; omega
      obtain ⟨i'', _, j'', hj'', _, uv'', huv'', hx_i, hz_i⟩ := (hve _ ht_i_od _ z).mp hadj_i
      obtain ⟨hi_eq, _, hu_eq, _⟩ := mcEncE_inj hj hj'' (hH uv huv).1 (hH uv'' huv'').1
        (hH uv huv).2.1 (hH uv'' huv'').2.1 (hz.symm.trans hz_i)
      have hx_mem_S : p_in.verts[ri - 1]'(by have := p_in.length_verts; omega) ∈ S :=
        hp_in _ (List.getElem_mem (by have := p_in.length_verts; omega))
      exact ⟨⟨_, hx_mem_S, by rw [hx_i, ← hi_eq, ← hu_eq]⟩,
        ⟨_, hy_mem_S, by rw [hy_o, ← hj_eq, ← hv_eq]⟩⟩
    have hN_gt0 : 0 < N := by
      obtain ⟨z₀, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      rcases mem_mcProperDirGraph_vertices.mp z₀.2 with
        ⟨_, _, u, hu, _⟩ | ⟨_, _, _, _, _, uv, huv, _⟩
      · omega
      · have := (hH uv huv).1; omega
    -- Define slot map `S → Fin (M * M)`
    let slot : {v // v ∈ (mcProperDirGraph M N H).vertices} → Fin (M * M) := fun z ↦
      if z.1 % 2 = 0 then
        let i := (z.1 / 2) / N
        if hi : i < M then ⟨i * M + i, by nlinarith⟩ else ⟨0, by nlinarith⟩
      else
        let q := ((z.1 - 1) / 2) / N / N
        let i := q / M
        let j := q % M
        if hij : i < M ∧ j < M then ⟨i * M + j, by nlinarith [hij.1, hij.2]⟩
        else ⟨0, by nlinarith⟩
    have hslot_V : ∀ (z : {v // v ∈ (mcProperDirGraph M N H).vertices})
        (i : ℕ) (hi : i < M) (u : ℕ), u < N →
        z.1 = mcEncV N i u → slot z = ⟨i * M + i, by nlinarith⟩ := by
      intro z i hi u hu hz
      have hpar : z.1 % 2 = 0 := by rw [hz]; dsimp [mcEncV]; omega
      have hdiv2 : z.1 / 2 = i * N + u := by rw [hz]; dsimp [mcEncV]; omega
      have hi_eq : (z.1 / 2) / N = i := by
        rw [hdiv2, mul_add_div_right_of_lt hu]
      simp only [slot, hpar, ↓reduceIte, hi_eq, hi, ↓reduceDIte]
    have hslot_E : ∀ (z : {v // v ∈ (mcProperDirGraph M N H).vertices})
        (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) (u v : ℕ), u < N → v < N →
        z.1 = mcEncE M N i j u v → slot z = ⟨i * M + j, by nlinarith⟩ := by
      intro z i hi j hj u v hu hv hz
      have hpar : ¬(z.1 % 2 = 0) := by rw [hz]; dsimp [mcEncE]; omega
      have hd1 : (z.1 - 1) / 2 = ((i * M + j) * N + u) * N + v := by rw [hz]; dsimp [mcEncE]; omega
      have hd2 : ((z.1 - 1) / 2) / N = (i * M + j) * N + u := by
        rw [hd1, mul_add_div_right_of_lt hv]
      have hq : ((z.1 - 1) / 2) / N / N = i * M + j := by
        rw [hd2, mul_add_div_right_of_lt hu]
      have hi_eq : (i * M + j) / M = i := mul_add_div_right_of_lt hj
      have hj_eq : (i * M + j) % M = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [slot, hpar, ↓reduceIte, hq, hi_eq, hj_eq, hi, hj, and_self, ↓reduceDIte]
    have hinj_slot : Set.InjOn slot (S : Set _) := by
      intro z₁ hz₁ z₂ hz₂ h_eq
      rcases mem_mcProperDirGraph_vertices.mp z₁.2 with
        ⟨i₁, hi₁, u₁, hu₁, he₁⟩ | ⟨i₁, hi₁, j₁, hj₁, hij₁, uv₁, huv₁, he₁⟩ <;>
      rcases mem_mcProperDirGraph_vertices.mp z₂.2 with
        ⟨i₂, hi₂, u₂, hu₂, he₂⟩ | ⟨i₂, hi₂, j₂, hj₂, hij₂, uv₂, huv₂, he₂⟩
      · rw [hslot_V z₁ i₁ hi₁ u₁ hu₁ he₁, hslot_V z₂ i₂ hi₂ u₂ hu₂ he₂] at h_eq
        have hval := congrArg Fin.val h_eq
        dsimp only at hval
        have hi_eq : i₁ = i₂ := by nlinarith
        subst hi_eq
        exact hVi_unique z₁ hz₁ z₂ hz₂ i₁ hi₁ u₁ hu₁ u₂ hu₂ he₁ he₂
      · rw [hslot_V z₁ i₁ hi₁ u₁ hu₁ he₁,
          hslot_E z₂ i₂ hi₂ j₂ hj₂ uv₂.1 uv₂.2 (hH _ huv₂).1 (hH _ huv₂).2.1 he₂] at h_eq
        have hval := congrArg Fin.val h_eq
        dsimp only at hval
        have q1 := congrArg (· / M) hval
        rw [mul_add_div_right_of_lt hi₁, mul_add_div_right_of_lt hj₂] at q1
        have hi_eq : i₁ = i₂ := q1
        subst hi_eq; exact absurd (by omega : i₁ = j₂) hij₂
      · rw [hslot_E z₁ i₁ hi₁ j₁ hj₁ uv₁.1 uv₁.2 (hH _ huv₁).1 (hH _ huv₁).2.1 he₁,
          hslot_V z₂ i₂ hi₂ u₂ hu₂ he₂] at h_eq
        have hval := congrArg Fin.val h_eq
        dsimp only at hval
        have q1 := congrArg (· / M) hval
        rw [mul_add_div_right_of_lt hj₁, mul_add_div_right_of_lt hi₂] at q1
        have hi_eq : i₁ = i₂ := q1
        subst hi_eq; exact absurd (by omega : i₁ = j₁) hij₁
      · rw [hslot_E z₁ i₁ hi₁ j₁ hj₁ uv₁.1 uv₁.2 (hH _ huv₁).1 (hH _ huv₁).2.1 he₁,
          hslot_E z₂ i₂ hi₂ j₂ hj₂ uv₂.1 uv₂.2 (hH _ huv₂).1 (hH _ huv₂).2.1 he₂] at h_eq
        have hval := congrArg Fin.val h_eq
        dsimp only at hval
        have q1 := congrArg (· / M) hval
        rw [mul_add_div_right_of_lt hj₁, mul_add_div_right_of_lt hj₂] at q1
        have hi_eq : i₁ = i₂ := q1
        subst hi_eq
        have hj_eq : j₁ = j₂ := by omega
        subst hj_eq
        obtain ⟨⟨x₁, hx₁S, hx₁⟩, ⟨y₁, hy₁S, hy₁⟩⟩ :=
          hE_endpoints_in_S z₁ hz₁ i₁ hi₁ j₁ hj₁ hij₁ uv₁ huv₁ he₁
        obtain ⟨⟨x₂, hx₂S, hx₂⟩, ⟨y₂, hy₂S, hy₂⟩⟩ :=
          hE_endpoints_in_S z₂ hz₂ i₁ hi₁ j₁ hj₁ hij₁ uv₂ huv₂ he₂
        have hxeq := hVi_unique x₁ hx₁S x₂ hx₂S i₁ hi₁ uv₁.1 (hH _ huv₁).1 uv₂.1 (hH _ huv₂).1
          hx₁ hx₂
        have hyeq := hVi_unique y₁ hy₁S y₂ hy₂S j₁ hj₁ uv₁.2 (hH _ huv₁).2.1 uv₂.2 (hH _ huv₂).2.1
          hy₁ hy₂
        obtain ⟨_, hu_eq⟩ := mcEncV_inj (hH _ huv₁).1 (hH _ huv₂).1
          (hx₁.symm.trans (congrArg Subtype.val hxeq |>.trans hx₂))
        obtain ⟨_, hv_eq⟩ := mcEncV_inj (hH _ huv₁).2.1 (hH _ huv₂).2.1
          (hy₁.symm.trans (congrArg Subtype.val hyeq |>.trans hy₂))
        exact Subtype.ext (by rw [he₁, he₂, hu_eq, hv_eq])
    have himg_card : (S.image slot).card = S.card := Finset.card_image_of_injOn hinj_slot
    have hcard_le : S.card ≤ M * M := by
      have := Finset.card_le_univ (S.image slot)
      rw [himg_card, Fintype.card_fin] at this; exact this
    have himg_univ : S.image slot = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [himg_card, Fintype.card_fin]; omega)
    -- Every diagonal slot `(i, i)` is hit by a unique `V(i, c_i) ∈ S`
    have hex_V : ∀ i : Fin M, ∃ u < N, ∃ x ∈ S, x.1 = mcEncV N i.1 u := by
      intro i
      have hmem : (⟨i.1 * M + i.1, by nlinarith [i.2]⟩ : Fin (M * M)) ∈ S.image slot := by
        rw [himg_univ]; exact Finset.mem_univ _
      obtain ⟨z, hzS, hzs⟩ := Finset.mem_image.mp hmem
      rcases mem_mcProperDirGraph_vertices.mp z.2 with
        ⟨i', hi', u, hu, he⟩ | ⟨i', hi', j', hj', hij', uv, huv, he⟩
      · rw [hslot_V z i' hi' u hu he] at hzs
        have hval := congrArg Fin.val hzs
        dsimp only at hval
        have : i' = i.1 := by nlinarith [i.2]
        subst this; exact ⟨u, hu, z, hzS, he⟩
      · rw [hslot_E z i' hi' j' hj' uv.1 uv.2 (hH _ huv).1 (hH _ huv).2.1 he] at hzs
        have hval := congrArg Fin.val hzs
        dsimp only at hval
        have q1 := congrArg (· / M) hval
        rw [mul_add_div_right_of_lt hj', mul_add_div_right_of_lt i.2] at q1
        have hi_eq : i' = i.1 := q1
        subst hi_eq; exact absurd (by omega : i.1 = j') hij'
    let f : Fin M → ℕ := fun i ↦ (hex_V i).choose
    have hf_spec : ∀ i : Fin M, f i < N ∧ ∃ x ∈ S, x.1 = mcEncV N i.1 (f i) :=
      fun i ↦ (hex_V i).choose_spec
    refine ⟨f, fun i ↦ (hf_spec i).1, fun i j hij ↦ ?_⟩
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hmem_ij : (⟨i.1 * M + j.1, by nlinarith [i.2, j.2]⟩ : Fin (M * M)) ∈ S.image slot := by
      rw [himg_univ]; exact Finset.mem_univ _
    obtain ⟨z, hzS, hzs⟩ := Finset.mem_image.mp hmem_ij
    rcases mem_mcProperDirGraph_vertices.mp z.2 with
      ⟨i', hi', u, hu, he⟩ | ⟨i', hi', j', hj', _, uv, huv, he⟩
    · rw [hslot_V z i' hi' u hu he] at hzs
      have hval := congrArg Fin.val hzs
      dsimp only at hval
      have q1 := congrArg (· / M) hval
      rw [mul_add_div_right_of_lt hi', mul_add_div_right_of_lt j.2] at q1
      have : i' = i.1 := q1
      subst this; exact absurd (by omega : i.1 = j.1) hij_val
    · rw [hslot_E z i' hi' j' hj' uv.1 uv.2 (hH _ huv).1 (hH _ huv).2.1 he] at hzs
      have hval := congrArg Fin.val hzs
      dsimp only at hval
      have q1 := congrArg (· / M) hval
      rw [mul_add_div_right_of_lt hj', mul_add_div_right_of_lt j.2] at q1
      have hi_eq : i' = i.1 := q1
      subst hi_eq
      have hj_eq : j' = j.1 := by omega
      subst hj_eq
      obtain ⟨⟨x, hxS, hx⟩, ⟨y, hyS, hy⟩⟩ :=
        hE_endpoints_in_S z hzS i.1 i.2 j.1 j.2 hij_val uv huv he
      obtain ⟨x₀, hx₀S, hx₀⟩ := (hf_spec i).2
      obtain ⟨y₀, hy₀S, hy₀⟩ := (hf_spec j).2
      have hxeq := hVi_unique x hxS x₀ hx₀S i.1 i.2 uv.1 (hH _ huv).1 (f i) (hf_spec i).1 hx hx₀
      have hyeq := hVi_unique y hyS y₀ hy₀S j.1 j.2 uv.2 (hH _ huv).2.1 (f j) (hf_spec j).1 hy hy₀
      obtain ⟨_, hu_eq⟩ := mcEncV_inj (hH _ huv).1 (hf_spec i).1
        (hx.symm.trans (congrArg Subtype.val hxeq |>.trans hx₀))
      obtain ⟨_, hv_eq⟩ := mcEncV_inj (hH _ huv).2.1 (hf_spec j).1
        (hy.symm.trans (congrArg Subtype.val hyeq |>.trans hy₀))
      rw [← hu_eq, ← hv_eq]
      simpa only [Prod.mk.eta] using huv
  · rintro ⟨f, hfN, hfH⟩
    -- Build `S = SV ∪ SE` of cardinality `M + M * (M - 1) = M * M`
    let mkV : Fin M → {v // v ∈ (mcProperDirGraph M N H).vertices} := fun i ↦
      ⟨mcEncV N i.1 (f i), mem_mcProperDirGraph_vertices.mpr (Or.inl ⟨i.1, i.2, f i, hfN i, rfl⟩)⟩
    let offDiag : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let mkE : {p : Fin M × Fin M // p ∈ offDiag} →
        {v // v ∈ (mcProperDirGraph M N H).vertices} := fun p ↦
      have hp : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp p.2).2
      ⟨mcEncE M N p.1.1.1 p.1.2.1 (f p.1.1) (f p.1.2),
        mem_mcProperDirGraph_vertices.mpr (Or.inr
          ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, fun h ↦ hp (Fin.ext h),
            (f p.1.1, f p.1.2), hfH p.1.1 p.1.2 hp, rfl⟩)⟩
    let SV := Finset.univ.image mkV
    let SE := Finset.univ.image mkE
    have hinjV : Function.Injective mkV := fun i j hij ↦
      Fin.ext (mcEncV_inj (hfN i) (hfN j) (congrArg Subtype.val hij)).1
    have hinjE : Function.Injective mkE := fun p q hpq ↦ by
      obtain ⟨hi, hj, _, _⟩ := mcEncE_inj p.1.2.2 q.1.2.2 (hfN p.1.1) (hfN q.1.1)
        (hfN p.1.2) (hfN q.1.2) (congrArg Subtype.val hpq)
      exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
    have hdisj : Disjoint SV SE := Finset.disjoint_left.mpr fun z hzV hzE ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzV
      obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hzE
      have := congrArg Subtype.val heq
      dsimp [mkV, mkE, mcEncV, mcEncE] at this; omega
    have hcard_off : offDiag.card + M = M * M := by
      let diag : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 = p.2
      have hu : offDiag ∪ diag = Finset.univ := by
        ext p; simp only [offDiag, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact iff_of_true (ne_or_eq p.1 p.2) trivial
      have hd : Disjoint offDiag diag := Finset.disjoint_left.mpr fun p h1 h2 ↦
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hc_u : (offDiag ∪ diag).card = M * M := by
        rw [hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hc_d : diag.card = M := by
        have hdiag_eq : diag = Finset.univ.image (fun i : Fin M ↦ (i, i)) := by
          ext ⟨a, b⟩
          simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨c, ha, hb⟩ ↦ ha.symm.trans hb⟩
        rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hd, hc_d] at hc_u
      exact hc_u
    have hScard : (SV ∪ SE).card = M * M := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjV,
        Finset.card_image_of_injective _ hinjE, Finset.card_univ, Fintype.card_fin,
        Finset.card_univ, Fintype.card_coe, add_comm]
      exact hcard_off
    refine ⟨SV ∪ SE, hScard.symm.le, ?_⟩
    rw [DirectedTemporalGraph.isClosedTCC_iff]
    let t0 : Fin (mcProperDirGraph M N H).toDirTemporalGraph.lifetime := ⟨0, by change 0 < 4; omega⟩
    let t1 : Fin (mcProperDirGraph M N H).toDirTemporalGraph.lifetime := ⟨1, by change 1 < 4; omega⟩
    let t2 : Fin (mcProperDirGraph M N H).toDirTemporalGraph.lifetime := ⟨2, by change 2 < 4; omega⟩
    let t3 : Fin (mcProperDirGraph M N H).toDirTemporalGraph.lifetime := ⟨3, by change 3 < 4; omega⟩
    have mkE_mem : ∀ (a b : Fin M) (hab : a ≠ b),
        mkE ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ ∈ SV ∪ SE :=
      fun a b hab ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have mkV_mem : ∀ a : Fin M, mkV a ∈ SV ∪ SE :=
      fun a ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have adj_VE_1 : ∀ (a b : Fin M) (hab : a ≠ b),
        ((mcProperDirGraph M N H).toDirTemporalGraph.snapshot t1).Adj (mkV a)
          (mkE ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩) := fun a b hab ↦
      (hve t1 (Or.inl rfl) _ _).mpr ⟨a.1, a.2, b.1, b.2, fun h ↦ hab (Fin.ext h),
        (f a, f b), hfH a b hab, rfl, rfl⟩
    have adj_VE_3 : ∀ (a b : Fin M) (hab : a ≠ b),
        ((mcProperDirGraph M N H).toDirTemporalGraph.snapshot t3).Adj (mkV a)
          (mkE ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩) := fun a b hab ↦
      (hve t3 (Or.inr rfl) _ _).mpr ⟨a.1, a.2, b.1, b.2, fun h ↦ hab (Fin.ext h),
        (f a, f b), hfH a b hab, rfl, rfl⟩
    have adj_EV_0 : ∀ (a b : Fin M) (hab : a ≠ b),
        ((mcProperDirGraph M N H).toDirTemporalGraph.snapshot t0).Adj
          (mkE ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩) (mkV b) := fun a b hab ↦
      (hev t0 (Or.inl rfl) _ _).mpr ⟨a.1, a.2, b.1, b.2, fun h ↦ hab (Fin.ext h),
        (f a, f b), hfH a b hab, rfl, rfl⟩
    have adj_EV_2 : ∀ (a b : Fin M) (hab : a ≠ b),
        ((mcProperDirGraph M N H).toDirTemporalGraph.snapshot t2).Adj
          (mkE ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩) (mkV b) := fun a b hab ↦
      (hev t2 (Or.inr rfl) _ _).mpr ⟨a.1, a.2, b.1, b.2, fun h ↦ hab (Fin.ext h),
        (f a, f b), hfH a b hab, rfl, rfl⟩
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact DirectedTemporalGraph.reachesIn_refl hx
    · rw [DirectedTemporalGraph.reachesIn_iff]
      rcases Finset.mem_union.mp hx with hxV | hxE <;>
      rcases Finset.mem_union.mp hy with hyV | hyE
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxV
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyV
        have hij : i ≠ j := fun h ↦ hxy (congrArg mkV h)
        refine ⟨path2Strict (by dsimp [t1, t2]; omega) (adj_VE_1 i j hij) (adj_EV_2 i j hij),
          fun z hz ↦ ?_⟩
        simp only [path2Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact mkV_mem i
        · exact mkE_mem i j hij
        · exact mkV_mem j
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxV
        obtain ⟨⟨⟨a, b⟩, hab_mem⟩, _, rfl⟩ := Finset.mem_image.mp hyE
        have hab : a ≠ b := (Finset.mem_filter.mp hab_mem).2
        by_cases hia : i = a
        · subst hia
          refine ⟨DirectedTemporalGraph.TemporalPath.single true t1 (adj_VE_1 i b hab),
            fun z hz ↦ ?_⟩
          simp only [DirectedTemporalGraph.TemporalPath.single_verts, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact mkV_mem i
          · exact mkE_mem i b hab
        · refine ⟨path3Strict (by dsimp [t1, t2]; omega) (by dsimp [t2, t3]; omega)
            (adj_VE_1 i a hia) (adj_EV_2 i a hia) (adj_VE_3 a b hab), fun z hz ↦ ?_⟩
          simp only [path3Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact mkV_mem i
          · exact mkE_mem i a hia
          · exact mkV_mem a
          · exact mkE_mem a b hab
      · obtain ⟨⟨⟨a, b⟩, hab_mem⟩, _, rfl⟩ := Finset.mem_image.mp hxE
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyV
        have hab : a ≠ b := (Finset.mem_filter.mp hab_mem).2
        by_cases hbj : b = j
        · subst hbj
          refine ⟨DirectedTemporalGraph.TemporalPath.single true t0 (adj_EV_0 a b hab),
            fun z hz ↦ ?_⟩
          simp only [DirectedTemporalGraph.TemporalPath.single_verts, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact mkE_mem a b hab
          · exact mkV_mem b
        · refine ⟨path3Strict (by dsimp [t0, t1]; omega) (by dsimp [t1, t2]; omega)
            (adj_EV_0 a b hab) (adj_VE_1 b j hbj) (adj_EV_2 b j hbj), fun z hz ↦ ?_⟩
          simp only [path3Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact mkE_mem a b hab
          · exact mkV_mem b
          · exact mkE_mem b j hbj
          · exact mkV_mem j
      · obtain ⟨⟨⟨a, b⟩, hab_mem⟩, _, rfl⟩ := Finset.mem_image.mp hxE
        obtain ⟨⟨⟨c, d⟩, hcd_mem⟩, _, rfl⟩ := Finset.mem_image.mp hyE
        have hab : a ≠ b := (Finset.mem_filter.mp hab_mem).2
        have hcd : c ≠ d := (Finset.mem_filter.mp hcd_mem).2
        by_cases hbc : b = c
        · subst hbc
          refine ⟨path2Strict (by dsimp [t0, t1]; omega) (adj_EV_0 a b hab) (adj_VE_1 b d hcd),
            fun z hz ↦ ?_⟩
          simp only [path2Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact mkE_mem a b hab
          · exact mkV_mem b
          · exact mkE_mem b d hcd
        · refine ⟨path4Strict (by dsimp [t0, t1]; omega) (by dsimp [t1, t2]; omega)
            (by dsimp [t2, t3]; omega) (adj_EV_0 a b hab) (adj_VE_1 b c hbc)
            (adj_EV_2 b c hbc) (adj_VE_3 c d hcd), fun z hz ↦ ?_⟩
          simp only [path4Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact mkE_mem a b hab
          · exact mkV_mem b
          · exact mkE_mem b c hbc
          · exact mkV_mem c
          · exact mkE_mem c d hcd

private theorem baseDirProperClosed_mem_iff (strict : Bool) (X : CliqueInstance) :
    baseDirProperClosed X ∈ DirClosedTCC strict ↔ X ∈ Clique := by
  classical
  set n := X.graph.distinctVertices.length
  have hIf : baseDirProperClosed X =
      if decide (n < X.m) then closedNoTCC5
      else ⟨mcProperDirGraph (capM X + 5) (n + 5) (halfEdges (padEdges5 n (normEdges X.graph))),
        (capM X + 5) * (capM X + 5)⟩ := rfl
  rw [hIf]
  by_cases hlt : n < X.m
  · rw [ite_eq_left (by simp [hlt])]
    exact iff_of_false (closedNoTCC5_notMem_DirClosedTCC strict) (notMem_Clique_of_lt hlt)
  · rw [ite_eq_right (by simp [hlt])]
    have hle : X.m ≤ n := Nat.le_of_not_lt hlt
    rw [capM_eq_of_le hle]
    set M := X.m + 5
    set E := padEdges5 n (normEdges X.graph)
    set H := halfEdges E
    have hE_val : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n + 5 :=
      padEdges5_valid fun uv h ↦ ⟨(mem_normEdges.mp h).1, (mem_normEdges.mp h).2.1⟩
    have hH_val : ∀ uv ∈ H, uv.1 < n + 5 ∧ uv.2 < n + 5 ∧ uv.1 ≠ uv.2 := by
      intro uv huv
      rcases mem_halfEdges.mp huv with h1 | h2
      · obtain ⟨h_lt, h_hi⟩ := hE_val uv h1; exact ⟨h_lt.trans h_hi, h_hi, ne_of_lt h_lt⟩
      · obtain ⟨h_lt, h_hi⟩ := hE_val _ h2; exact ⟨h_hi, h_lt.trans h_hi, (ne_of_lt h_lt).symm⟩
    have hprop := mcProperDirGraph_isProper M (n + 5) H
    have hiff_s : (⟨mcProperDirGraph M (n + 5) H, M * M⟩ : TCCInstance) ∈ DirClosedTCC strict ↔
        (⟨mcProperDirGraph M (n + 5) H, M * M⟩ : TCCInstance) ∈ DirClosedTCC true := by
      cases strict
      · simp only [mem_DirClosedTCC_iff,
          DirectedTemporalGraph.isClosedTCC_false_iff_true_of_isProper hprop]
      · rfl
    rw [hiff_s, mcProperDirGraph_closedTCC_iff (by omega) hH_val, mem_Clique_iff_padEdges5]
    change (∃ f : Fin M → ℕ, (∀ i, f i < n + 5) ∧ ∀ i j : Fin M, i ≠ j → (f i, f j) ∈ H) ↔
      ∃ C : Finset ℕ, C.card = M ∧ (∀ u ∈ C, u < n + 5) ∧
        ∀ u ∈ C, ∀ v ∈ C, u < v → (u, v) ∈ E
    constructor
    · rintro ⟨f, hfN, hfH⟩
      have hinj : Function.Injective f := fun i j hfeq ↦ by
        by_contra hij
        exact (hH_val _ (hfH i j hij)).2.2 hfeq
      refine ⟨Finset.univ.image f,
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
        fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hfN i
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hij : i ≠ j := fun h ↦ (ne_of_lt huv) (congrArg f h)
        rcases mem_halfEdges.mp (hfH i j hij) with h1 | h2
        · exact h1
        · have := (hE_val _ h2).1; omega
    · rintro ⟨C, hCcard, hClt, hCedge⟩
      let e : Fin M ≃ {x // x ∈ C} :=
        (Fintype.equivOfCardEq (by simp [hCcard])).symm
      let f : Fin M → ℕ := fun i ↦ (e i).1
      refine ⟨f, fun i ↦ hClt (f i) (e i).2, fun i j hij ↦ ?_⟩
      have hne : f i ≠ f j := fun h ↦ hij (e.injective (Subtype.ext h))
      rw [mem_halfEdges]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl (hCedge _ (e i).2 _ (e j).2 h1)
      · exact Or.inr (hCedge _ (e j).2 _ (e i).2 h2)

/-- Correctness, unit-distance invariant, and quadratic parameter bound of `redDirNonStrictClosed`
for both `strict = true` and `strict = false`. -/
theorem redDirNonStrictClosed_spec (strict : Bool) (X : CliqueInstance) :
    (redDirNonStrictClosed X ∈ DirClosedTCC strict ↔ X ∈ Clique) ∧
      HasUnitTransitivityDistDir strict (redDirNonStrictClosed X) ∧
      (redDirNonStrictClosed X).k ≤ (X.m + 5) * (X.m + 5) := by
  have hk_gt4 : 4 < (baseDirProperClosed X).k := by
    unfold baseDirProperClosed
    dsimp only
    split_ifs <;> [decide; nlinarith]
  have hk_le : (baseDirProperClosed X).k ≤ (X.m + 5) * (X.m + 5) := by
    unfold baseDirProperClosed
    dsimp only
    split_ifs with hlt
    · change 5 ≤ (X.m + 5) * (X.m + 5); nlinarith
    · rw [capM_eq_of_le (by rw [decide_eq_true_eq] at hlt; omega)]
  have hself := (ctcc_self_reduction_dir strict).2 (baseDirProperClosed X) hk_gt4
  exact ⟨hself.2.1.trans (baseDirProperClosed_mem_iff strict X),
    ⟨hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2⟩, hself.1 ▸ hk_le⟩

end Papers.arxiv_2406_19514
