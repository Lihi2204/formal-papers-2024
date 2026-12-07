module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v2, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Distinguishing
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Graph.Bipartition
public import TauCeti.Combinatorics.Graph.Matching.Coloring
public import TauCeti.Combinatorics.Graph.Matching.OrdinaryHall
public import TauCeti.Combinatorics.Graph.Simple

/-!
# Bipartite Matchings, Missing-Color Parity, König, and McDiarmid Interfaces

This module formalizes under standard Lean axioms the foundational matching, parity, and equitable
edge-coloring tools of Section 2 of Gao, Shan, and Wang (`arXiv:2412.05352v2`):

- **Perfect matchings in balanced half-degree bipartite graphs (`\label{lem:PM}`)**: multigraph and
  simple-graph forms.
- **Missing-color vertex counts and parity (`\label{Parity}`)**:
  `missingCount(i) + 2 * |φ⁻¹(i)| = |V(G)|`, hence `missingCount(i) ≡ |V(G)| (mod 2)`.
- **König's bipartite chromatic-index interfaces (`\label{konig}`)**.
- **McDiarmid's equitable edge-`k`-coloring theorem (`\label{lem:equa-edge-coloring}`)** and
  color-class cardinality matching across graphs with equal edge counts.

## Main declarations

- `Papers.«arxiv-2412.05352».exists_isPerfectMatching_of_two_mul_le`,
  `Papers.«arxiv-2412.05352».exists_isPerfectMatching_of_two_mul_degree_ge` (`\label{lem:PM}`).
- `Papers.«arxiv-2412.05352».graphMissingVertices`, `Papers.«arxiv-2412.05352».graphMissingCount`,
  `Papers.«arxiv-2412.05352».graphMissingCount_add_two_mul_ncard_eq_natCard`,
  `Papers.«arxiv-2412.05352».graphMissingCount_mod_two`,
  `Papers.«arxiv-2412.05352».missingVertices`, `Papers.«arxiv-2412.05352».missingCount`,
  `Papers.«arxiv-2412.05352».missingCount_mod_two` (`\label{Parity}`).
- `Papers.«arxiv-2412.05352».chromaticNumber_lineGraph_eq_maxDegree_of_isBipartiteWith`,
  `Papers.«arxiv-2412.05352».exists_isEdgeKColoring_of_isBipartite` (`\label{konig}`).
- `Papers.«arxiv-2412.05352».IsEquitableEdgeKColoring`,
  `Papers.«arxiv-2412.05352».exists_isEquitableEdgeKColoring`,
  `Papers.«arxiv-2412.05352».exists_isEquitableEdgeKColoring_ncard_eq`
  (`\label{lem:equa-edge-coloring}`).

## Source correspondence

- `arxiv.tex`, Section 2: `\label{lem:PM}`, `\label{thm-equitable}`
  (via `SimpleGraph.hajnal_szemeredi` in `PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi`),
  `\label{konig}`, `\label{lem:equa-edge-coloring}`, and `\label{Parity}`.
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Perfect Matchings in Balanced Half-Degree Bipartite Graphs (`\label{lem:PM}`) -/

section PerfectMatching

/-- If `G[L, R]` is a finite bipartite multigraph with `|L| = |R|` in which every `v ∈ L` satisfies
`L.card ≤ 2 * (G.neighborsIn {v} R).card` and every `w ∈ R` satisfies
`L.card ≤ 2 * (G.neighborsIn {w} L).card`, then `G` has a perfect matching. -/
theorem exists_isPerfectMatching_of_two_mul_le {α β : Type*} {G : Graph α β} {L R : Finset V(G)}
    [Finite E(G)] (hLR : G.IsBipartition L R) (hcard : L.card = R.card)
    (hdegL : ∀ v ∈ L, L.card ≤ 2 * (G.neighborsIn {v} R).card)
    (hdegR : ∀ w ∈ R, L.card ≤ 2 * (G.neighborsIn {w} L).card) :
    ∃ M : Finset E(G), G.IsPerfectMatching (M : Set E(G)) := by
  classical
  have hHall : ∀ S ⊆ L, S.card ≤ (G.neighborsIn S R).card := by
    intro S hSL
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hvS⟩
    · simp
    have hsubN : G.neighborsIn {v} R ⊆ G.neighborsIn S R :=
      G.neighborsIn_mono (Finset.singleton_subset_iff.mpr hvS)
    have hL_le : L.card ≤ 2 * (G.neighborsIn S R).card :=
      (hdegL v (hSL hvS)).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsubN))
    by_cases hhalf : 2 * S.card ≤ L.card
    · omega
    · have hfull : R ⊆ G.neighborsIn S R := by
        intro w hwR
        by_contra hwN
        have hdisj : Disjoint (G.neighborsIn {w} L) S := by
          rw [Finset.disjoint_left]
          intro u huw huS
          rcases (G.mem_neighborsIn.mp huw).2 with ⟨z, hz, hadj⟩
          rw [Finset.mem_singleton] at hz
          exact hwN (G.mem_neighborsIn.mpr ⟨hwR, u, huS, hz ▸ hadj.symm⟩)
        have hsubL : G.neighborsIn {w} L ⊆ L \ S :=
          Finset.subset_sdiff.mpr ⟨G.neighborsIn_subset, hdisj⟩
        have hwcard : (G.neighborsIn {w} L).card ≤ L.card - S.card :=
          (Finset.card_le_card hsubL).trans_eq (Finset.card_sdiff_of_subset hSL)
        have hSL_card : S.card ≤ L.card := Finset.card_le_card hSL
        have hLw := hdegR w hwR
        omega
      calc
        S.card ≤ L.card := Finset.card_le_card hSL
        _ = R.card := hcard
        _ ≤ (G.neighborsIn S R).card := Finset.card_le_card hfull
  obtain ⟨M, hM, hsatL⟩ := hLR.exists_isMatching_saturating_left_iff.mpr hHall
  refine ⟨M, Graph.isPerfectMatching_def.mpr ⟨hM, fun x ↦ ?_⟩⟩
  rcases hLR.mem_or_mem x with hxL | hxR
  · exact hsatL x hxL
  · let leftEnd : L → E(G) := fun y ↦ (hsatL y.1 y.2).choose
    have hleft_mem (y : L) : leftEnd y ∈ M := (hsatL y.1 y.2).choose_spec.1
    have hleft_inc (y : L) : G.Inc (leftEnd y).1 y.1 := (hsatL y.1 y.2).choose_spec.2
    have hleft_inj : Function.Injective leftEnd := fun y₁ y₂ heq ↦ by
      have hu := hLR.existsUnique_mem_left_inc (leftEnd y₁)
      exact Subtype.ext (hu.unique ⟨y₁.2, hleft_inc y₁⟩ ⟨y₂.2, heq ▸ hleft_inc y₂⟩)
    have hL_le_M : L.card ≤ M.card := by
      have hsub : Finset.univ.image leftEnd ⊆ M := by
        intro e he; rcases Finset.mem_image.mp he with ⟨y, _, rfl⟩; exact hleft_mem y
      calc
        L.card = Fintype.card L := (Fintype.card_coe L).symm
        _ = (Finset.univ.image leftEnd).card :=
          (Finset.card_image_of_injective Finset.univ hleft_inj).symm
        _ ≤ M.card := Finset.card_le_card hsub
    let rightEnd (e : E(G)) : V(G) := (hLR.existsUnique_mem_right_inc e).choose
    have hright_spec (e : E(G)) : rightEnd e ∈ R ∧ G.Inc e.1 (rightEnd e).1 :=
      (hLR.existsUnique_mem_right_inc e).choose_spec.1
    have hright_inj : Set.InjOn rightEnd M := fun e₁ he₁ e₂ he₂ heq ↦
      hM.eq_of_inc he₁ he₂ (hright_spec e₁).2 (heq ▸ (hright_spec e₂).2)
    have himg_sub : M.image rightEnd ⊆ R := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨e, _, rfl⟩; exact (hright_spec e).1
    have himg_card : (M.image rightEnd).card = M.card := Finset.card_image_of_injOn hright_inj
    have hM_le_R : M.card ≤ R.card := himg_card ▸ Finset.card_le_card himg_sub
    have himg_eq : M.image rightEnd = R := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_img : x ∈ M.image rightEnd := himg_eq ▸ hxR
    rcases Finset.mem_image.mp hx_img with ⟨e, heM, rfl⟩
    exact ⟨e, heM, (hright_spec e).2⟩

/-- If `G[X, Y]` is a finite simple bipartite graph whose parts partition `V`, satisfy
`X.ncard = Y.ncard`, and have `X.ncard ≤ 2 * G.degree v` at every vertex `v`, then `G` admits a
perfect matching. -/
theorem exists_isPerfectMatching_of_two_mul_degree_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hcard : X.ncard = Y.ncard)
    (hdegX : ∀ v ∈ X, X.ncard ≤ 2 * G.degree v)
    (hdegY : ∀ w ∈ Y, X.ncard ≤ 2 * G.degree w) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  let L : Finset V(Graph.ofSimpleGraph G) :=
    Finset.univ.filter fun v : V(Graph.ofSimpleGraph G) ↦ v.1 ∈ X
  let R : Finset V(Graph.ofSimpleGraph G) :=
    Finset.univ.filter fun v : V(Graph.ofSimpleGraph G) ↦ v.1 ∈ Y
  have hLR : (Graph.ofSimpleGraph G).IsBipartition L R := by
    refine ⟨Finset.disjoint_left.mpr fun v hvL hvR ↦ ?_, fun v ↦ ?_, fun {e x y} he ↦ ?_⟩
    · exact Set.disjoint_left.mp hbip.disjoint
        (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvR).2
    · have hx : v.1 ∈ X ∪ Y := by rw [hcov]; exact Set.mem_univ _
      rcases hx with hvX | hvY
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩)
    · have hadj : G.Adj x.1 y.1 := (Graph.ofSimpleGraph_adj_iff x.1 y.1).1 ⟨_, he⟩
      rcases hbip.mem_of_adj hadj with ⟨hxX, hyY⟩ | ⟨hxY, hyX⟩
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyY⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyX⟩⟩
  have hV_univ : ∀ v : V, v ∈ V(Graph.ofSimpleGraph G) := fun v ↦ by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.mem_univ v
  have hXcard : L.card = X.ncard := by
    rw [← Set.ncard_coe_finset L]
    exact (Set.ncard_congr (s := X) (t := (L : Set V(Graph.ofSimpleGraph G)))
      (fun v _ ↦ ⟨v, hV_univ v⟩) (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun v hv ↦
      ⟨v.1, (Finset.mem_filter.mp hv).2, Subtype.ext rfl⟩).symm
  have hYcard : R.card = Y.ncard := by
    rw [← Set.ncard_coe_finset R]
    exact (Set.ncard_congr (s := Y) (t := (R : Set V(Graph.ofSimpleGraph G)))
      (fun v _ ↦ ⟨v, hV_univ v⟩) (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun v hv ↦
      ⟨v.1, (Finset.mem_filter.mp hv).2, Subtype.ext rfl⟩).symm
  have hLRcard : L.card = R.card := by omega
  have hdegL : ∀ v ∈ L, L.card ≤ 2 * ((Graph.ofSimpleGraph G).neighborsIn {v} R).card := by
    intro v hvL
    have hvX : v.1 ∈ X := (Finset.mem_filter.mp hvL).2
    have hsub : G.neighborFinset v.1 =
        ((Graph.ofSimpleGraph G).neighborsIn {v} R).image Subtype.val := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Graph.mem_neighborsIn,
        Finset.mem_singleton, exists_eq_left, Subtype.exists]
      exact ⟨fun hvw ↦ ⟨w, hV_univ w, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hbip.mem_of_mem_adj hvX hvw⟩, (Graph.ofSimpleGraph_adj_iff v.1 w).mpr hvw⟩, rfl⟩,
        fun ⟨w', _, ⟨_, hvw⟩, hweq⟩ ↦ hweq ▸ (Graph.ofSimpleGraph_adj_iff v.1 w').mp hvw⟩
    have hcard_eq : ((Graph.ofSimpleGraph G).neighborsIn {v} R).card = G.degree v.1 := by
      rw [← G.card_neighborFinset_eq_degree, hsub,
        Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard_eq, hXcard]; exact hdegX v.1 hvX
  have hdegR : ∀ w ∈ R, L.card ≤ 2 * ((Graph.ofSimpleGraph G).neighborsIn {w} L).card := by
    intro w hwR
    have hwY : w.1 ∈ Y := (Finset.mem_filter.mp hwR).2
    have hsub : G.neighborFinset w.1 =
        ((Graph.ofSimpleGraph G).neighborsIn {w} L).image Subtype.val := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Graph.mem_neighborsIn,
        Finset.mem_singleton, exists_eq_left, Subtype.exists]
      exact ⟨fun hwu ↦ ⟨u, hV_univ u, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hbip.mem_of_mem_adj' hwY hwu.symm⟩, (Graph.ofSimpleGraph_adj_iff w.1 u).mpr hwu⟩, rfl⟩,
        fun ⟨u', _, ⟨_, hwu⟩, hueq⟩ ↦ hueq ▸ (Graph.ofSimpleGraph_adj_iff w.1 u').mp hwu⟩
    have hcard_eq : ((Graph.ofSimpleGraph G).neighborsIn {w} L).card = G.degree w.1 := by
      rw [← G.card_neighborFinset_eq_degree, hsub,
        Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard_eq, hXcard]; exact hdegY w.1 hwY
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_two_mul_le hLR hLRcard hdegL hdegR
  have hMp := Graph.isPerfectMatching_def.mp hM
  refine ⟨{
    verts := Set.univ
    Adj u v := (s(u, v) : Sym2 V) ∈ Subtype.val '' (M : Set E(Graph.ofSimpleGraph G))
    adj_sub := by
      rintro u v ⟨e, _, he⟩
      have heE : e.1 ∈ G.edgeSet := by simpa [Graph.edgeSet_ofSimpleGraph G] using e.2
      rwa [he] at heE
    edge_vert := by simp
    symm := ⟨by intro u v h; simpa [Sym2.eq_swap] using h⟩
  }, ?_, fun _ ↦ trivial⟩
  intro u _
  obtain ⟨e, heM, heu⟩ := hMp.2 ⟨u, hV_univ u⟩
  rw [Graph.inc_ofSimpleGraph G] at heu
  obtain ⟨w, hwu⟩ := Sym2.mem_iff_exists.mp heu.2
  have hne : w ≠ u := fun hweq ↦ by
    subst hweq; have heE : e.1 ∈ G.edgeSet := heu.1; rw [hwu] at heE
    exact G.loopless.irrefl w heE
  refine ⟨w, ⟨e, heM, hwu⟩, fun z ⟨f, hfM, hfz⟩ ↦ ?_⟩
  have hf_inc : (Graph.ofSimpleGraph G).Inc f.1 u :=
    (Graph.inc_ofSimpleGraph G).mpr ⟨by simpa [Graph.edgeSet_ofSimpleGraph G] using f.2,
      hfz ▸ Sym2.mem_mk_left u z⟩
  have hfe : f = e := hMp.1.eq_of_inc hfM heM hf_inc ((Graph.inc_ofSimpleGraph G).mpr heu)
  have hpair : s(u, z) = s(u, w) := hfz.symm.trans ((congrArg Subtype.val hfe).trans hwu)
  rcases Sym2.eq_iff.mp hpair with ⟨_, hzw⟩ | ⟨huw, _⟩
  · exact hzw
  · exact False.elim (hne huw.symm)

end PerfectMatching

/-! ### 2. Missing-Color Counts and Parity (`\label{Parity}`) -/

section MissingParity

/-- The set of vertices of a multigraph `G` at which color `i` is missing under `c`. -/
def graphMissingVertices {α β ι : Type*} (G : Graph α β) (c : G.EdgeColoring ι) (i : ι) :
    Set V(G) :=
  {v : V(G) | ∀ e : E(G), G.Inc e.1 v.1 → c e ≠ i}

lemma graphMissingVertices_def {α β ι : Type*} (G : Graph α β) (c : G.EdgeColoring ι) (i : ι) :
    graphMissingVertices G c i = {v : V(G) | ∀ e : E(G), G.Inc e.1 v.1 → c e ≠ i} := (rfl)

@[simp, grind =]
theorem mem_graphMissingVertices {α β ι : Type*} {G : Graph α β} {c : G.EdgeColoring ι} {i : ι}
    {v : V(G)} :
    v ∈ graphMissingVertices G c i ↔ ∀ e : E(G), G.Inc e.1 v.1 → c e ≠ i := Iff.rfl

/-- Number of vertices of a multigraph `G` missing color `i` under edge coloring `c` (totalized to
`0` if infinite). -/
noncomputable def graphMissingCount {α β ι : Type*} (G : Graph α β) (c : G.EdgeColoring ι)
    (i : ι) : ℕ :=
  (graphMissingVertices G c i).ncard

lemma graphMissingCount_def {α β ι : Type*} (G : Graph α β) (c : G.EdgeColoring ι) (i : ι) :
    graphMissingCount G c i = (graphMissingVertices G c i).ncard := (rfl)

/-- Double counting endpoints of color-`i` edges in any finite loopless multigraph:
`graphMissingCount G c i + 2 * (c ⁻¹' {i}).ncard = Nat.card V(G)`. -/
theorem graphMissingCount_add_two_mul_ncard_eq_natCard {α β ι : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (c : G.EdgeColoring ι) (i : ι) :
    graphMissingCount G c i + 2 * (c ⁻¹' {i}).ncard = Nat.card V(G) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let vMiss : Finset V(G) := Finset.univ.filter fun v ↦ ∀ e : E(G), G.Inc e.1 v.1 → c e ≠ i
  let vHit : Finset V(G) := Finset.univ.filter fun v ↦ ∃ e : E(G), G.Inc e.1 v.1 ∧ c e = i
  have hvMiss : graphMissingCount G c i = vMiss.card := by
    rw [graphMissingCount_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp [vMiss]
  have hpart : vMiss.card + vHit.card = Fintype.card V(G) := by
    rw [← Finset.card_univ]
    have hdisj : Disjoint vMiss vHit := Finset.disjoint_left.mpr fun v hm hh ↦ by
      rcases (Finset.mem_filter.mp hh).2 with ⟨e, he, hce⟩
      exact (Finset.mem_filter.mp hm).2 e he hce
    have hunion : vMiss ∪ vHit = Finset.univ := by
      ext v
      simp only [vMiss, vHit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases h : ∃ e : E(G), G.Inc e.1 v.1 ∧ c e = i
      · exact Or.inr h
      · exact Or.inl fun e he hce ↦ h ⟨e, he, hce⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let eCol : Finset E(G) := Finset.univ.filter fun e ↦ c e = i
  have heCol : (c ⁻¹' {i}).ncard = eCol.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [eCol]
  let endVert (e : E(G)) (b : Bool) : V(G) :=
    let h := G.exists_isLink_of_mem_edgeSet e.2
    if b then ⟨h.choose, h.choose_spec.choose_spec.left_mem⟩
    else ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩
  have endVert_inc (e : E(G)) (b : Bool) : G.Inc e.1 (endVert e b).1 := by
    let h := G.exists_isLink_of_mem_edgeSet e.2
    cases b
    · exact h.choose_spec.choose_spec.inc_right
    · exact h.choose_spec.choose_spec.inc_left
  have endVert_ne (e : E(G)) : endVert e true ≠ endVert e false := fun heq ↦ by
    let h := G.exists_isLink_of_mem_edgeSet e.2
    have hlink := h.choose_spec.choose_spec
    have hv : h.choose = h.choose_spec.choose := congrArg Subtype.val heq
    rw [← hv] at hlink
    exact G.not_isLoopAt e.1 h.choose hlink
  have hbij : (eCol ×ˢ (Finset.univ : Finset Bool)).card = vHit.card := by
    refine Finset.card_bij (fun p _ ↦ endVert p.1 p.2) ?_ ?_ ?_
    · rintro ⟨e, b⟩ hp
      have he : c e = i := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, endVert_inc e b, he⟩
    · rintro ⟨e₁, b₁⟩ hp₁ ⟨e₂, b₂⟩ hp₂ heq
      have hce₁ : c e₁ = i := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have hce₂ : c e₂ = i := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have he_eq : e₁ = e₂ := by
        by_contra hne
        exact c.ne_of_inc hne (endVert_inc e₁ b₁) (heq ▸ endVert_inc e₂ b₂) (hce₁.trans hce₂.symm)
      subst he_eq
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim ((endVert_ne e₁) heq.symm)
      · exact False.elim ((endVert_ne e₁) heq)
      · rfl
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨e, hev, hce⟩
      let h := G.exists_isLink_of_mem_edgeSet e.2
      have hlink := h.choose_spec.choose_spec
      rcases hev.eq_or_eq_of_isLink hlink with hleft | hright
      · exact ⟨(e, true), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩, Finset.mem_univ _⟩,
          Subtype.ext hleft.symm⟩
      · exact ⟨(e, false), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩, Finset.mem_univ _⟩,
          Subtype.ext hright.symm⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hbij
  rw [hvMiss, heCol, Nat.card_eq_fintype_card, hbij, hpart]

/-- In any finite loopless multigraph, the number of vertices missing color `i` under a proper edge
coloring `c` has the same parity as `|V(G)|`. -/
theorem graphMissingCount_mod_two {α β ι : Type*} (G : Graph α β) [G.Loopless] [Finite V(G)]
    [Finite E(G)] (c : G.EdgeColoring ι) (i : ι) :
    graphMissingCount G c i % 2 = Nat.card V(G) % 2 := by
  have h := graphMissingCount_add_two_mul_ncard_eq_natCard G c i
  omega

/-- The set of vertices of a simple graph `G` missing color `i` under edge labeling `φ`. -/
def missingVertices {V α : Type*} (G : SimpleGraph V) (φ : G.EdgeLabeling α) (i : α) : Set V :=
  {v : V | i ∉ φ.incidentColorSet v}

lemma missingVertices_def {V α : Type*} (G : SimpleGraph V) (φ : G.EdgeLabeling α) (i : α) :
    missingVertices G φ i = {v : V | i ∉ φ.incidentColorSet v} := (rfl)

@[simp, grind =]
theorem mem_missingVertices {V α : Type*} {G : SimpleGraph V} {φ : G.EdgeLabeling α}
    {i : α} {v : V} : v ∈ missingVertices G φ i ↔ i ∉ φ.incidentColorSet v := Iff.rfl

/-- Number of vertices of a simple graph `G` missing color `i` under edge labeling `φ`. -/
noncomputable def missingCount {V α : Type*} (G : SimpleGraph V) (φ : G.EdgeLabeling α)
    (i : α) : ℕ :=
  (missingVertices G φ i).ncard

lemma missingCount_def {V α : Type*} (G : SimpleGraph V) (φ : G.EdgeLabeling α) (i : α) :
    missingCount G φ i = (missingVertices G φ i).ncard := (rfl)

/-- Canonical bridge converting a proper `SimpleGraph` edge coloring to a multigraph
`EdgeColoring` on `Graph.ofSimpleGraph G`. -/
noncomputable def toMultigraphEdgeColoring {V ι : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling ι} (hφ : G.IsProperEdgeColoring φ) :
    (Graph.ofSimpleGraph G).EdgeColoring ι :=
  Graph.EdgeColoring.mk (fun e ↦ φ (Graph.ofSimpleGraphEdgeSetEquiv G e))
    fun {e f} {x} hef hex hfx hcol ↦ by
      rw [Graph.inc_ofSimpleGraph G] at hex hfx
      have hx_e : x ∈ ((Graph.ofSimpleGraphEdgeSetEquiv G e : Sym2 V)) := by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hex.2
      have hx_f : x ∈ ((Graph.ofSimpleGraphEdgeSetEquiv G f : Sym2 V)) := by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hfx.2
      have hadj : G.lineGraph.Adj (Graph.ofSimpleGraphEdgeSetEquiv G e)
          (Graph.ofSimpleGraphEdgeSetEquiv G f) :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨fun h ↦ hef ((Graph.ofSimpleGraphEdgeSetEquiv G).injective h), x, hx_e, hx_f⟩
      exact hφ hadj hcol

@[simp]
theorem toMultigraphEdgeColoring_apply {V ι : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling ι} (hφ : G.IsProperEdgeColoring φ) (e : E(Graph.ofSimpleGraph G)) :
    toMultigraphEdgeColoring hφ e = φ (Graph.ofSimpleGraphEdgeSetEquiv G e) :=
  congrFun (Graph.EdgeColoring.coe_mk _ _) e

/-- Missing-color count agreement between `G` and `Graph.ofSimpleGraph G`. -/
theorem graphMissingCount_ofSimpleGraph_eq {V ι : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling ι} (hφ : G.IsProperEdgeColoring φ) (i : ι) :
    graphMissingCount (Graph.ofSimpleGraph G) (toMultigraphEdgeColoring hφ) i =
      missingCount G φ i := by
  rw [graphMissingCount_def, missingCount_def]
  have hV_univ : ∀ v : V, v ∈ V(Graph.ofSimpleGraph G) := fun v ↦ by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.mem_univ v
  refine Set.ncard_congr (fun v _ ↦ v.1) (fun v hv hinc ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, hV_univ v⟩, fun e he_inc he_col ↦ ?_, rfl⟩)
  · obtain ⟨w, hadj, hget⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hinc
    rw [EdgeLabeling.get_eq] at hget
    have heE : (s(v.1, w) : Sym2 V) ∈ E(Graph.ofSimpleGraph G) := by
      rw [Graph.edgeSet_ofSimpleGraph G]; exact hadj
    have hinc' : (Graph.ofSimpleGraph G).Inc s(v.1, w) v.1 :=
      (Graph.inc_ofSimpleGraph G).mpr ⟨hadj, Sym2.mem_mk_left v.1 w⟩
    have hcol : toMultigraphEdgeColoring hφ ⟨s(v.1, w), heE⟩ = i := by
      rw [toMultigraphEdgeColoring_apply]
      have heqv : Graph.ofSimpleGraphEdgeSetEquiv G ⟨s(v.1, w), heE⟩ = ⟨s(v.1, w), hadj⟩ :=
        Subtype.ext (Graph.coe_ofSimpleGraphEdgeSetEquiv_apply G _)
      rwa [heqv]
    exact hv ⟨s(v.1, w), heE⟩ hinc' hcol
  · rw [Graph.inc_ofSimpleGraph G] at he_inc
    obtain ⟨w, hwu⟩ := Sym2.mem_iff_exists.mp he_inc.2
    have hadj : G.Adj v w := by have : s(v, w) ∈ G.edgeSet := hwu ▸ he_inc.1; exact this
    refine hv (EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨w, hadj, ?_⟩)
    rw [EdgeLabeling.get_eq]
    have hsub : (⟨s(v, w), hadj⟩ : G.edgeSet) = Graph.ofSimpleGraphEdgeSetEquiv G e :=
      Subtype.ext (hwu.symm.trans (Graph.coe_ofSimpleGraphEdgeSetEquiv_apply G e).symm)
    rw [hsub, ← toMultigraphEdgeColoring_apply hφ e]; exact he_col

/-- In any finite simple graph, the number of vertices missing color `i` under any proper edge
coloring has the same parity as `|V|`. -/
theorem missingCount_mod_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsProperEdgeColoring φ) (i : ℕ) :
    missingCount G φ i % 2 = Fintype.card V % 2 := by
  have _ : Finite V := Finite.of_fintype V
  have _ : Finite V(Graph.ofSimpleGraph G) :=
    Set.finite_coe_iff.mpr (by rw [Graph.vertexSet_ofSimpleGraph G]; exact Set.finite_univ)
  have _ : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph G]; exact Set.Finite.to_subtype (Set.toFinite G.edgeSet)
  let _ : Fintype V(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  have hcardV : Nat.card V(Graph.ofSimpleGraph G) = Fintype.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr ⟨fun v ↦ v.1,
      fun v ↦ ⟨v, by rw [Graph.vertexSet_ofSimpleGraph G]; exact Set.mem_univ v⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [← graphMissingCount_ofSimpleGraph_eq hφ i,
    graphMissingCount_mod_two (Graph.ofSimpleGraph G) (toMultigraphEdgeColoring hφ) i, hcardV]

end MissingParity

/-! ### 3. König (`\label{konig}`) and McDiarmid (`\label{lem:equa-edge-coloring}`) -/

section KonigAndEquitable

variable {V : Type*} {G : SimpleGraph V}

/-- König's theorem for `G.IsBipartiteWith X Y`: the chromatic number of the line graph equals
`G.maxDegree`. -/
theorem chromaticNumber_lineGraph_eq_maxDegree_of_isBipartiteWith [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Set V} (hbip : G.IsBipartiteWith X Y) :
    G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) :=
  hbip.isBipartite.chromaticNumber_lineGraph_eq_maxDegree

/-- Every finite bipartite simple graph `G` with `G.maxDegree ≤ k` admits a proper
edge-`k`-coloring. -/
theorem exists_isEdgeKColoring_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) {k : ℕ} (hk : G.maxDegree ≤ k) :
    ∃ φ : G.EdgeLabeling ℕ, G.IsEdgeKColoring k φ := by
  rw [exists_isEdgeKColoring_iff_colorable_lineGraph, ← chromaticNumber_le_iff_colorable,
    hbip.chromaticNumber_lineGraph_eq_maxDegree]
  exact Nat.cast_le.mpr hk

/-- An **equitable edge-`k`-coloring** of a simple graph `G` is a proper edge-`k`-coloring `φ`
whose color classes `φ ⁻¹' {i}` for `i ∈ Set.Icc 1 k` differ in cardinality by at most `1`. -/
def IsEquitableEdgeKColoring (G : SimpleGraph V) (k : ℕ) (φ : G.EdgeLabeling ℕ) : Prop :=
  G.IsEdgeKColoring k φ ∧
    ∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k, (φ ⁻¹' {i}).ncard ≤ (φ ⁻¹' {j}).ncard + 1

lemma isEquitableEdgeKColoring_def (G : SimpleGraph V) (k : ℕ) (φ : G.EdgeLabeling ℕ) :
    IsEquitableEdgeKColoring G k φ =
      (G.IsEdgeKColoring k φ ∧
        ∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k, (φ ⁻¹' {i}).ncard ≤ (φ ⁻¹' {j}).ncard + 1) := (rfl)

@[simp, grind =]
theorem isEquitableEdgeKColoring_iff {k : ℕ} {φ : G.EdgeLabeling ℕ} :
    IsEquitableEdgeKColoring G k φ ↔
      G.IsEdgeKColoring k φ ∧
        ∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k, (φ ⁻¹' {i}).ncard ≤ (φ ⁻¹' {j}).ncard + 1 :=
  Iff.rfl

private lemma sum_ncard_preimage_eq_edgeSet_ncard [Finite G.edgeSet] {k : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsEdgeKColoring k φ) :
    ∑ i ∈ Finset.Icc 1 k, (φ ⁻¹' {i}).ncard = G.edgeSet.ncard := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let fn : G.edgeSet → ℕ := φ
  have hnc (i : ℕ) :
      (φ ⁻¹' {i}).ncard = (Finset.univ.filter fun e : G.edgeSet ↦ fn e = i).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  simp_rw [hnc]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fn) (t := Finset.Icc 1 k)
    fun e _ ↦ Finset.mem_Icc.mpr (hφ.mem_Icc e), Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

private lemma div_le_and_le_ceil_of_equitable [Finite G.edgeSet] {k : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsEquitableEdgeKColoring G k φ) {i : ℕ} (hi : i ∈ Set.Icc 1 k) :
    G.edgeSet.ncard / k ≤ (φ ⁻¹' {i}).ncard ∧
      (φ ⁻¹' {i}).ncard ≤ (G.edgeSet.ncard + k - 1) / k ∧
      (G.edgeSet.ncard + k - 1) / k ≤ G.edgeSet.ncard / k + 1 := by
  have hk_pos : 0 < k := by obtain ⟨_, _⟩ := hi; omega
  have hiF : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hi
  have hsum := sum_ncard_preimage_eq_edgeSet_ncard hφ.1
  have herase := Finset.add_sum_erase (Finset.Icc 1 k) (fun j ↦ (φ ⁻¹' {j}).ncard) hiF
  have hcardE : ((Finset.Icc 1 k).erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem hiF]; simp
  have hub_sum : ∑ _j ∈ (Finset.Icc 1 k).erase i, (φ ⁻¹' {i}).ncard ≤
      ∑ j ∈ (Finset.Icc 1 k).erase i, ((φ ⁻¹' {j}).ncard + 1) :=
    Finset.sum_le_sum fun j hj ↦ hφ.2 i hi j (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hcardE, smul_eq_mul,
    smul_eq_mul, mul_one] at hub_sum
  have hlb_sum : ∑ j ∈ (Finset.Icc 1 k).erase i, (φ ⁻¹' {j}).ncard ≤
      ∑ _j ∈ (Finset.Icc 1 k).erase i, ((φ ⁻¹' {i}).ncard + 1) :=
    Finset.sum_le_sum fun j hj ↦ hφ.2 j (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)) i hi
  rw [Finset.sum_const, hcardE, smul_eq_mul] at hlb_sum
  have hmul_ub : k * (φ ⁻¹' {i}).ncard ≤ G.edgeSet.ncard + k - 1 := by
    have : (φ ⁻¹' {i}).ncard + (k - 1) * (φ ⁻¹' {i}).ncard = k * (φ ⁻¹' {i}).ncard := by
      rw [add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
    omega
  have hmul_lb : G.edgeSet.ncard < k * ((φ ⁻¹' {i}).ncard + 1) := by
    have : (k - 1) * ((φ ⁻¹' {i}).ncard + 1) + ((φ ⁻¹' {i}).ncard + 1) =
        k * ((φ ⁻¹' {i}).ncard + 1) := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
    omega
  have hq_le : G.edgeSet.ncard / k ≤ (φ ⁻¹' {i}).ncard := by
    by_contra hlt
    have := (Nat.mul_le_mul_left k (by omega : (φ ⁻¹' {i}).ncard + 1 ≤ G.edgeSet.ncard / k)).trans
      (Nat.mul_div_le G.edgeSet.ncard k)
    omega
  refine ⟨hq_le, (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact hmul_ub), ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred hk_pos]
  have := Nat.div_add_mod G.edgeSet.ncard k; have := Nat.mod_lt G.edgeSet.ncard hk_pos
  have := Nat.mul_add_one k (G.edgeSet.ncard / k); omega

/-- Under an equitable edge-`k`-coloring of a graph `G` with finitely many edges, every color class
`i ∈ Set.Icc 1 k` has cardinality `⌊|E(G)| / k⌋` or `⌈|E(G)| / k⌉`. -/
theorem IsEquitableEdgeKColoring.ncard_preimage_eq_div_or [Finite G.edgeSet] {k : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsEquitableEdgeKColoring G k φ) {i : ℕ} (hi : i ∈ Set.Icc 1 k) :
    (φ ⁻¹' {i}).ncard = G.edgeSet.ncard / k ∨
      (φ ⁻¹' {i}).ncard = (G.edgeSet.ncard + k - 1) / k := by
  obtain ⟨_, _, _⟩ := div_le_and_le_ceil_of_equitable hφ hi; omega

/-- Convert a `Fin k`-valued multigraph edge coloring of `Graph.ofSimpleGraph G` into a
`1`-indexed `SimpleGraph.EdgeLabeling ℕ`. -/
def edgeLabelingOfMultigraphColoring {k : ℕ}
    (c : (Graph.ofSimpleGraph G).EdgeColoring (Fin k)) : G.EdgeLabeling ℕ :=
  fun e ↦ (c ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e)).1 + 1

@[simp]
lemma edgeLabelingOfMultigraphColoring_apply {k : ℕ}
    (c : (Graph.ofSimpleGraph G).EdgeColoring (Fin k)) (e : G.edgeSet) :
    edgeLabelingOfMultigraphColoring c e =
      (c ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e)).1 + 1 := (rfl)

/-- Proper edge-`k`-coloring guarantee for `edgeLabelingOfMultigraphColoring`. -/
theorem isEdgeKColoring_edgeLabelingOfMultigraphColoring {k : ℕ}
    (c : (Graph.ofSimpleGraph G).EdgeColoring (Fin k)) :
    G.IsEdgeKColoring k (edgeLabelingOfMultigraphColoring c) := by
  rw [isEdgeKColoring_iff]
  refine ⟨fun e₁ e₂ hadj hcol ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨hne, x, hx₁, hx₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    have he₁_inc : (Graph.ofSimpleGraph G).Inc
        ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e₁).1 x :=
      (Graph.inc_ofSimpleGraph G).mpr ⟨by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact e₁.2, by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact hx₁⟩
    have he₂_inc : (Graph.ofSimpleGraph G).Inc
        ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e₂).1 x :=
      (Graph.inc_ofSimpleGraph G).mpr ⟨by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact e₂.2, by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact hx₂⟩
    rw [edgeLabelingOfMultigraphColoring_apply, edgeLabelingOfMultigraphColoring_apply] at hcol
    exact c.ne_of_inc (fun h ↦ hne ((Graph.ofSimpleGraphEdgeSetEquiv G).symm.injective h))
      he₁_inc he₂_inc (Fin.ext (by omega))
  · rw [edgeLabelingOfMultigraphColoring_apply]
    exact ⟨by omega, (c ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e)).isLt⟩

private lemma ncard_preimage_edgeLabelingOfMultigraphColoring {k : ℕ}
    (c : (Graph.ofSimpleGraph G).EdgeColoring (Fin k)) (t : Fin k) :
    (edgeLabelingOfMultigraphColoring c ⁻¹' {t.1 + 1}).ncard = (c ⁻¹' {t}).ncard := by
  refine Set.ncard_congr (fun e _ ↦ (Graph.ofSimpleGraphEdgeSetEquiv G).symm e)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ (Graph.ofSimpleGraphEdgeSetEquiv G).symm.injective h)
    fun f hf ↦ ⟨Graph.ofSimpleGraphEdgeSetEquiv G f, ?_,
      (Graph.ofSimpleGraphEdgeSetEquiv G).symm_apply_apply f⟩
  · have h : edgeLabelingOfMultigraphColoring c e = t.1 + 1 := he
    rw [edgeLabelingOfMultigraphColoring_apply] at h
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Fin.ext (by omega)))
  · have h : c f = t := hf
    change edgeLabelingOfMultigraphColoring c (Graph.ofSimpleGraphEdgeSetEquiv G f) = t.1 + 1
    rw [edgeLabelingOfMultigraphColoring_apply,
      (Graph.ofSimpleGraphEdgeSetEquiv G).symm_apply_apply, h]

/-- McDiarmid's equitable edge-`k`-coloring theorem: every finite simple graph `G` with
`G.lineGraph.chromaticNumber ≤ k` admits an equitable edge-`k`-coloring. -/
theorem exists_isEquitableEdgeKColoring [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.lineGraph.chromaticNumber ≤ (k : ℕ∞)) :
    ∃ φ : G.EdgeLabeling ℕ, IsEquitableEdgeKColoring G k φ := by
  have hcol : G.lineGraph.Colorable k := chromaticNumber_le_iff_colorable.mp hk
  obtain ⟨φ₀, hφ₀⟩ := exists_isEdgeKColoring_iff_colorable_lineGraph.mpr hcol
  have _ : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph G]; exact Set.Finite.to_subtype (Set.toFinite G.edgeSet)
  let eqv := Graph.ofSimpleGraphEdgeSetEquiv G
  let c₀Fun : E(Graph.ofSimpleGraph G) → Fin k := fun e ↦ ⟨φ₀ (eqv e) - 1, by
    have := hφ₀.one_le (eqv e); have := hφ₀.le (eqv e); omega⟩
  let c₀ : (Graph.ofSimpleGraph G).EdgeColoring (Fin k) :=
    Graph.EdgeColoring.mk c₀Fun fun {e f} {x} hef hex hfx hce ↦ by
      rw [Graph.inc_ofSimpleGraph G] at hex hfx
      have hadj : G.lineGraph.Adj (eqv e) (eqv f) :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨fun h ↦ hef (eqv.injective h), x,
            by rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hex.2,
            by rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hfx.2⟩
      have := hφ₀.one_le (eqv e); have := hφ₀.one_le (eqv f)
      exact hφ₀.isProperEdgeColoring hadj (by
        have := congrArg Fin.val hce; dsimp [c₀Fun] at this; omega)
  obtain ⟨c, hc⟩ := (Graph.ofSimpleGraph G).exists_isEquitableEdgeColoring ⟨c₀⟩
  refine ⟨edgeLabelingOfMultigraphColoring c, isEquitableEdgeKColoring_iff.mpr
    ⟨isEdgeKColoring_edgeLabelingOfMultigraphColoring c, fun i hi j hj ↦ ?_⟩⟩
  let a : Fin k := ⟨i - 1, by obtain ⟨_, _⟩ := hi; omega⟩
  let b : Fin k := ⟨j - 1, by obtain ⟨_, _⟩ := hj; omega⟩
  have ha : a.1 + 1 = i := by obtain ⟨_, _⟩ := hi; dsimp [a]; omega
  have hb : b.1 + 1 = j := by obtain ⟨_, _⟩ := hj; dsimp [b]; omega
  rw [← ha, ← hb, ncard_preimage_edgeLabelingOfMultigraphColoring c a,
    ncard_preimage_edgeLabelingOfMultigraphColoring c b]
  exact hc a b

private lemma card_filter_big_eq_mod [Finite G.edgeSet] {k : ℕ} (hk : 1 ≤ k)
    {φ : G.EdgeLabeling ℕ} (hφ : IsEquitableEdgeKColoring G k φ) :
    ((Finset.Icc 1 k).filter fun i ↦ (φ ⁻¹' {i}).ncard = G.edgeSet.ncard / k + 1).card =
      G.edgeSet.ncard % k := by
  let q := G.edgeSet.ncard / k
  let I := Finset.Icc 1 k
  let Big := I.filter fun i ↦ (φ ⁻¹' {i}).ncard = q + 1
  let Small := I.filter fun i ↦ (φ ⁻¹' {i}).ncard = q
  have hdisj : Disjoint Big Small := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : Big ∪ Small = I := by
    ext i
    simp only [Big, Small, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := div_le_and_le_ceil_of_equitable hφ (Finset.mem_Icc.mp hi)
    have hle : (φ ⁻¹' {i}).ncard ≤ q + 1 := h2.trans h3
    change q ≤ (φ ⁻¹' {i}).ncard at h1
    by_cases heq : (φ ⁻¹' {i}).ncard = q + 1
    · exact Or.inl ⟨hi, heq⟩
    · exact Or.inr ⟨hi, by omega⟩
  have hcards : Big.card + Small.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp [I]
  have hsum : ∑ i ∈ I, (φ ⁻¹' {i}).ncard = Big.card * (q + 1) + Small.card * q := by
    rw [← hunion, Finset.sum_union hdisj]
    have hB : ∑ i ∈ Big, (φ ⁻¹' {i}).ncard = Big.card * (q + 1) := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul]
    have hS : ∑ i ∈ Small, (φ ⁻¹' {i}).ncard = Small.card * q := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul]
    rw [hB, hS]
  have htot := sum_ncard_preimage_eq_edgeSet_ncard hφ.1
  have hdiv := Nat.div_add_mod G.edgeSet.ncard k
  have hmod := Nat.mod_lt G.edgeSet.ncard (by omega : 0 < k)
  have hmul : Big.card * (q + 1) + Small.card * q = k * q + Big.card := by
    calc Big.card * (q + 1) + Small.card * q
        = Big.card * q + Big.card + Small.card * q := by rw [Nat.mul_add_one]
      _ = (Big.card + Small.card) * q + Big.card := by rw [Nat.add_mul]; omega
      _ = k * q + Big.card := by rw [hcards]
  rw [htot] at hsum; dsimp only [q] at hmul hsum
  change Big.card = G.edgeSet.ncard % k; omega

/-- Given two finite simple graphs `G₁` and `G₂` with `G₁.edgeSet.ncard = G₂.edgeSet.ncard` whose
line graphs have chromatic number at most `k`, there exist equitable edge-`k`-colorings `φ₁` of
`G₁` and `φ₂` of `G₂` whose color classes have identical cardinalities for every color
`i ∈ Set.Icc 1 k`. -/
theorem exists_isEquitableEdgeKColoring_ncard_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    (hcard : G₁.edgeSet.ncard = G₂.edgeSet.ncard)
    (hk₁ : G₁.lineGraph.chromaticNumber ≤ (k : ℕ∞))
    (hk₂ : G₂.lineGraph.chromaticNumber ≤ (k : ℕ∞)) :
    ∃ (φ₁ : G₁.EdgeLabeling ℕ) (φ₂ : G₂.EdgeLabeling ℕ),
      IsEquitableEdgeKColoring G₁ k φ₁ ∧
      IsEquitableEdgeKColoring G₂ k φ₂ ∧
      ∀ i ∈ Set.Icc 1 k, (φ₁ ⁻¹' {i}).ncard = (φ₂ ⁻¹' {i}).ncard := by
  classical
  obtain ⟨φ₁, hφ₁⟩ := exists_isEquitableEdgeKColoring hk₁
  obtain ⟨ψ₂, hψ₂⟩ := exists_isEquitableEdgeKColoring hk₂
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨φ₁, ψ₂, hφ₁, hψ₂, fun i hi ↦ False.elim (by simp at hi)⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have _ : Finite G₁.edgeSet := Set.toFinite G₁.edgeSet
  have _ : Finite G₂.edgeSet := Set.toFinite G₂.edgeSet
  let q := G₁.edgeSet.ncard / k
  let I := Finset.Icc 1 k
  let p₁ : ↥I → Prop := fun x ↦ (φ₁ ⁻¹' {x.1}).ncard = q + 1
  let p₂ : ↥I → Prop := fun x ↦ (ψ₂ ⁻¹' {x.1}).ncard = q + 1
  have hbig_eq : Fintype.card {x : ↥I // p₂ x} = Fintype.card {x : ↥I // p₁ x} := by
    have hc1 : Fintype.card {x : ↥I // p₁ x} =
        (I.filter fun i ↦ (φ₁ ⁻¹' {i}).ncard = q + 1).card := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun x _ ↦ x.1.1)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨x.1.2, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        fun i hi ↦ ⟨⟨⟨i, (Finset.mem_filter.mp hi).1⟩, (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_univ _, rfl⟩
    have hc2 : Fintype.card {x : ↥I // p₂ x} =
        (I.filter fun i ↦ (ψ₂ ⁻¹' {i}).ncard = G₂.edgeSet.ncard / k + 1).card := by
      rw [← Finset.card_univ, ← hcard]
      exact Finset.card_bij (fun x _ ↦ x.1.1)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨x.1.2, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        fun i hi ↦ ⟨⟨⟨i, (Finset.mem_filter.mp hi).1⟩, (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_univ _, rfl⟩
    rw [hc1, hc2, card_filter_big_eq_mod hk hφ₁, card_filter_big_eq_mod hk hψ₂, hcard]
  have hsmall_eq : Fintype.card {x : ↥I // ¬ p₂ x} = Fintype.card {x : ↥I // ¬ p₁ x} := by
    have := Fintype.card_subtype_compl p₁; have := Fintype.card_subtype_compl p₂; omega
  let eBig : {x : ↥I // p₂ x} ≃ {x : ↥I // p₁ x} := Fintype.equivOfCardEq hbig_eq
  let eSmall : {x : ↥I // ¬ p₂ x} ≃ {x : ↥I // ¬ p₁ x} := Fintype.equivOfCardEq hsmall_eq
  let τ : ↥I ≃ ↥I :=
    (Equiv.sumCompl p₂).symm.trans ((Equiv.sumCongr eBig eSmall).trans (Equiv.sumCompl p₁))
  have hτ_iff : ∀ x : ↥I, p₁ (τ x) ↔ p₂ x := fun x ↦ by
    by_cases hx : p₂ x
    · rw [show τ x = (eBig ⟨x, hx⟩).1 by simp [τ, hx]]
      exact ⟨fun _ ↦ hx, fun _ ↦ (eBig ⟨x, hx⟩).2⟩
    · rw [show τ x = (eSmall ⟨x, hx⟩).1 by simp [τ, hx]]
      exact ⟨fun hp ↦ False.elim ((eSmall ⟨x, hx⟩).2 hp), fun hp ↦ False.elim (hx hp)⟩
  let f : ℕ → ℕ := fun n ↦ if hn : n ∈ I then (τ ⟨n, hn⟩).1 else n
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (τ.injective (Subtype.ext hab))
    · simp only [f, ha, hb, ↓reduceDIte] at hab; exact False.elim (hb (hab ▸ (τ ⟨a, ha⟩).2))
    · simp only [f, ha, hb, ↓reduceDIte] at hab; exact False.elim (ha (hab.symm ▸ (τ ⟨b, hb⟩).2))
    · simpa [f, ha, hb] using hab
  let φ₂ : G₂.EdgeLabeling ℕ := ψ₂.compRight f
  have hφ₂_kcol : G₂.IsEdgeKColoring k φ₂ := isEdgeKColoring_iff.mpr
    ⟨hψ₂.1.isProperEdgeColoring.compRight_of_injective hf_inj, fun e ↦ by
      have heI : ψ₂ e ∈ I := Finset.mem_Icc.mpr (hψ₂.1.mem_Icc e)
      change f (ψ₂ e) ∈ Set.Icc 1 k; simp only [f, heI, ↓reduceDIte]
      exact Finset.mem_Icc.mp (τ ⟨ψ₂ e, heI⟩).2⟩
  have hncard_eq : ∀ i ∈ Set.Icc 1 k, (φ₁ ⁻¹' {i}).ncard = (φ₂ ⁻¹' {i}).ncard := fun i hi ↦ by
    let x : ↥I := ⟨i, Finset.mem_Icc.mpr hi⟩
    let y : ↥I := τ.symm x
    have hpre : φ₂ ⁻¹' {i} = ψ₂ ⁻¹' {y.1} := by
      ext e
      have heI : ψ₂ e ∈ I := Finset.mem_Icc.mpr (hψ₂.1.mem_Icc e)
      change f (ψ₂ e) = i ↔ ψ₂ e = y.1; simp only [f, heI, ↓reduceDIte]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hτ : τ ⟨ψ₂ e, heI⟩ = x := Subtype.ext h
        exact congrArg Subtype.val (show (⟨ψ₂ e, heI⟩ : ↥I) = y by simp [y, ← hτ])
      · rw [show (⟨ψ₂ e, heI⟩ : ↥I) = y from Subtype.ext h]
        exact congrArg Subtype.val (τ.apply_symm_apply x)
    rw [hpre]
    have hp_iff : p₁ x ↔ p₂ y := by simpa [y] using hτ_iff y
    obtain ⟨h1_lb, h1_m, h1_c⟩ := div_le_and_le_ceil_of_equitable hφ₁ hi
    obtain ⟨h2_lb, h2_m, h2_c⟩ := div_le_and_le_ceil_of_equitable hψ₂ (Finset.mem_Icc.mp y.2)
    have h1_ub : (φ₁ ⁻¹' {i}).ncard ≤ q + 1 := h1_m.trans h1_c
    have h2_ub : (ψ₂ ⁻¹' {y.1}).ncard ≤ G₂.edgeSet.ncard / k + 1 := h2_m.trans h2_c
    rw [← hcard] at h2_lb h2_ub
    change q ≤ (φ₁ ⁻¹' {i}).ncard at h1_lb; change q ≤ (ψ₂ ⁻¹' {y.1}).ncard at h2_lb
    change (ψ₂ ⁻¹' {y.1}).ncard ≤ q + 1 at h2_ub
    by_cases hpx : p₁ x
    · exact hpx.trans (hp_iff.mp hpx).symm
    · have hnpy : ¬ p₂ y := fun hpy ↦ hpx (hp_iff.mpr hpy)
      change (φ₁ ⁻¹' {i}).ncard ≠ q + 1 at hpx; change (ψ₂ ⁻¹' {y.1}).ncard ≠ q + 1 at hnpy
      omega
  refine ⟨φ₁, φ₂, hφ₁, isEquitableEdgeKColoring_iff.mpr ⟨hφ₂_kcol, fun i hi j hj ↦ ?_⟩, hncard_eq⟩
  rw [← hncard_eq i hi, ← hncard_eq j hj]; exact hφ₁.2 i hi j hj

end KonigAndEquitable

end Papers.arxiv_2412_05352
