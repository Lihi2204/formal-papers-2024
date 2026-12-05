module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul M. Falcon, K. Abirami, N. Mohanapriya,
   Dafik, "Enhancing Data Security through Rainbow Antimagic Graph Coloring for Secret-Share
   Distribution and Reconstruction", arXiv:2404.16843, https://arxiv.org/abs/2404.16843.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16843.Defs

/-!
# Rainbow Antimagic Connection Number of the Splitting Graph of a Path Graph

Formalizes the analysis of Theorem 3.2 (`main.tex:284–319`) for the splitting graph
$Spl^{(2)}(P_p)$ (`splittingGraph (pathGraph p)`):

1. **Constructive upper bound (proved in full, `main.tex:297–314`)**:
   `splittingLabeling` ($\varsigma_3$) is a rainbow antimagic labeling using exactly `p + 1`
   colors for all `p ≥ 2`, establishing `rac(Spl^{(2)}(P_p)) ≤ p + 1`.
2. **Exact small cases**: `rac(Spl^{(2)}(P_2)) = 3` (via `Spl^{(2)}(P_2) ≃g P_4`) and
   `rac(Spl^{(2)}(P_3)) = 4` (matching `Δ(Spl^{(2)}(P_3)) = 4`).
3. **Refutation of Theorem 3.2 equality and lower bound (`main.tex:284–296`)**:
   At `p = 4`, an explicit 4-color rainbow antimagic labeling proves the exact value
   `rac(Spl^{(2)}(P_4)) = 4 < 5`, refuting both `Spl^{(2)}_{rac}(P_p) = p + 1` and the claimed
   lower bound `|E(P_p)| + δ(Spl^{(2)}(P_p)) + 1 = p + 1`.
-/

public section

namespace Papers.arxiv_2404_16843

open SimpleGraph

/-! ### 1. Splitting Graph Construction, Embeddings, Vertex Count, and Degrees -/

section StructureHelpers

variable {V : Type*}

/-- The Sampathkumar–Walikar **splitting graph** $Spl^{(2)}(G)$ of a simple graph `G` on `V ⊕ V`:
the left copy (`Sum.inl`) induces `G`, the right copy (`Sum.inr`) is an independent set of shadow
vertices, and `Sum.inr u` is adjacent to `Sum.inl v` iff `G.Adj u v` (`main.tex:292–307`). -/
def splittingGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => G.Adj u v
    | .inr u, .inl v => G.Adj u v
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | u <;> rcases y with v | v
    · exact G.adj_symm h
    · exact G.adj_symm h
    · exact G.adj_symm h
    · exact False.elim h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | u
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- Adjacency in `splittingGraph G` between two original vertices. -/
@[simp]
theorem splittingGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    (splittingGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Adjacency in `splittingGraph G` from an original vertex to a shadow vertex. -/
@[simp]
theorem splittingGraph_adj_inl_inr {G : SimpleGraph V} {u v : V} :
    (splittingGraph G).Adj (.inl u) (.inr v) ↔ G.Adj u v := by
  rfl

/-- Adjacency in `splittingGraph G` from a shadow vertex to an original vertex. -/
@[simp]
theorem splittingGraph_adj_inr_inl {G : SimpleGraph V} {u v : V} :
    (splittingGraph G).Adj (.inr u) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Shadow vertices are non-adjacent in `splittingGraph G`. -/
@[simp]
theorem splittingGraph_adj_inr_inr {G : SimpleGraph V} {u v : V} :
    (splittingGraph G).Adj (.inr u) (.inr v) ↔ False := by
  rfl

/-- Decidable adjacency for `splittingGraph G`. -/
instance instDecidableRelSplittingGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (splittingGraph G).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) splittingGraph_adj_inl_inl.symm
  | .inl u, .inr v => decidable_of_iff (G.Adj u v) splittingGraph_adj_inl_inr.symm
  | .inr u, .inl v => decidable_of_iff (G.Adj u v) splittingGraph_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff False splittingGraph_adj_inr_inr.symm

/-- Canonical embedding of `pathGraph p` onto the original copy (`Sum.inl`, denoted `y_t` in
`main.tex:299–307`) of `splittingGraph (pathGraph p)`. -/
def splittingInlHom (p : ℕ) : pathGraph p →g splittingGraph (pathGraph p) where
  toFun := Sum.inl
  map_rel' h := splittingGraph_adj_inl_inl.mpr h

/-- Evaluation of `splittingInlHom`. -/
@[simp]
theorem splittingInlHom_apply (p : ℕ) (v : Fin p) : splittingInlHom p v = .inl v := by
  rfl

/-- The vertex set of `Spl^{(2)}(P_p)` has cardinality `2 * p` (`main.tex:292`). -/
theorem card_splittingGraph_pathGraph (p : ℕ) :
    Fintype.card (Fin p ⊕ Fin p) = 2 * p := by
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Endpoint shadow vertex `.inr 0` has degree `1` in `splittingGraph (pathGraph p)` for `p ≥ 2`
(`δ(Spl^{(2)}(P_p)) = 1`, `main.tex:295`). -/
theorem degree_splittingGraph_pathGraph_inr_zero {p : ℕ} (hp : 2 ≤ p) :
    (splittingGraph (pathGraph p)).degree (.inr ⟨0, by omega⟩) = 1 := by
  have hnb : (splittingGraph (pathGraph p)).neighborFinset (.inr ⟨0, by omega⟩) =
      {.inl ⟨1, by omega⟩} := by
    ext (v | v)
    · simp only [mem_neighborFinset, splittingGraph_adj_inr_inl, pathGraph_adj,
        Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
      omega
    · simp only [mem_neighborFinset, splittingGraph_adj_inr_inr, Finset.mem_singleton,
        reduceCtorEq]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Interior original vertex `.inl 1` has degree `4` in `splittingGraph (pathGraph p)` for
`p ≥ 3`. -/
theorem degree_splittingGraph_pathGraph_inl_one {p : ℕ} (hp : 3 ≤ p) :
    (splittingGraph (pathGraph p)).degree (.inl ⟨1, by omega⟩) = 4 := by
  have hnb : (splittingGraph (pathGraph p)).neighborFinset (.inl ⟨1, by omega⟩) =
      {.inl ⟨0, by omega⟩, .inl ⟨2, by omega⟩, .inr ⟨0, by omega⟩, .inr ⟨2, by omega⟩} := by
    ext (v | v) <;>
      simp only [mem_neighborFinset, splittingGraph_adj_inl_inl, splittingGraph_adj_inl_inr,
        pathGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or, Fin.ext_iff] <;>
      omega
  rw [← card_neighborFinset_eq_degree, hnb]
  have h1 : (Sum.inl ⟨0, by omega⟩ : Fin p ⊕ Fin p) ∉
      ({.inl ⟨2, by omega⟩, .inr ⟨0, by omega⟩, .inr ⟨2, by omega⟩} : Finset (Fin p ⊕ Fin p)) := by
    simp [Fin.ext_iff]
  have h2 : (Sum.inl ⟨2, by omega⟩ : Fin p ⊕ Fin p) ∉
      ({.inr ⟨0, by omega⟩, .inr ⟨2, by omega⟩} : Finset (Fin p ⊕ Fin p)) := by
    simp
  have h3 : (Sum.inr ⟨0, by omega⟩ : Fin p ⊕ Fin p) ≠ .inr ⟨2, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]

end StructureHelpers

/-! ### 2. Paper's Explicit Labeling `ς₃` and Upper Bound (`main.tex:297–314`) -/

section UpperBound

/-- Paper's explicit antimagic labeling `ς₃ : V(Spl^{(2)}(P_p)) → {1, ..., 2p}`
(`main.tex:299–301`), assigning `2p - t` to the original path vertex `.inl t` (`y_{t+1}`) and
`t + 1` to the shadow vertex `.inr t` (`x_{t+1}`). -/
def splittingLabeling (p : ℕ) : Fin p ⊕ Fin p → ℕ
  | .inl t => 2 * p - t.val
  | .inr t => t.val + 1

/-- Value of `splittingLabeling` on an original vertex `y_{t+1}`. -/
@[simp]
theorem splittingLabeling_inl (p : ℕ) (t : Fin p) :
    splittingLabeling p (.inl t) = 2 * p - t.val := by
  rfl

/-- Value of `splittingLabeling` on a shadow vertex `x_{t+1}`. -/
@[simp]
theorem splittingLabeling_inr (p : ℕ) (t : Fin p) :
    splittingLabeling p (.inr t) = t.val + 1 := by
  rfl

/-- `splittingLabeling p` is a bijective vertex labeling onto `{1, ..., 2p}`. -/
theorem isBijectiveVertexLabeling_splittingLabeling (p : ℕ) :
    IsBijectiveVertexLabeling (splittingLabeling p) := by
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
  · rintro (t | t) <;>
      simp only [splittingLabeling, Nat.card_eq_fintype_card, card_splittingGraph_pathGraph] <;>
      omega
  · rintro (t₁ | t₁) (t₂ | t₂) h <;> simp only [splittingLabeling] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))

/-- Edge weight `W¹_{ς₃}(y_t y_{t+1}) = 4p - 2t - 1` (1-indexed `4p - 2t' + 1`, `main.tex:304`). -/
theorem splittingLabeling_weight_inl_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    splittingLabeling p (.inl ⟨t, by omega⟩) + splittingLabeling p (.inl ⟨t + 1, ht⟩) =
      4 * p - 2 * t - 1 := by
  simp only [splittingLabeling]
  omega

/-- Edge weight `W²_{ς₃}(x_t y_{t+1}) = 2p` (`main.tex:305`). -/
theorem splittingLabeling_weight_inr_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    splittingLabeling p (.inr ⟨t, by omega⟩) + splittingLabeling p (.inl ⟨t + 1, ht⟩) =
      2 * p := by
  simp only [splittingLabeling]
  omega

/-- Edge weight `W³_{ς₃}(y_t x_{t+1}) = 2p + 2` (`main.tex:306`). -/
theorem splittingLabeling_weight_inl_inr {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    splittingLabeling p (.inl ⟨t, by omega⟩) + splittingLabeling p (.inr ⟨t + 1, ht⟩) =
      2 * p + 2 := by
  simp only [splittingLabeling]
  omega

private theorem splittingLabeling_isRainbow_inl {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    IsRainbowWalk (splittingLabeling p) ((pathGraphWalk hij).map (splittingInlHom p)) := by
  refine isRainbowWalk_map_pathGraphWalk (splittingInlHom p) (splittingLabeling p) hij ?_
  intro k₁ k₂ hk₁ hk₂ _ _ _ _ heq
  simp only [splittingInlHom_apply] at heq
  rw [splittingLabeling_weight_inl_inl k₁ hk₁, splittingLabeling_weight_inl_inl k₂ hk₂] at heq
  omega

private theorem splittingLabeling_exists_inr_inl {p : ℕ} (hp : 2 ≤ p) (i j : Fin p) :
    ∃ w : (splittingGraph (pathGraph p)).Walk (.inr i) (.inl j),
      IsRainbowWalk (splittingLabeling p) w := by
  have hbij := isBijectiveVertexLabeling_splittingLabeling p
  by_cases hlt : i.val < j.val
  · let i1 : Fin p := ⟨i.val + 1, by omega⟩
    have hi1j : i1.val ≤ j.val := by simp [i1]; omega
    have hadj : (splittingGraph (pathGraph p)).Adj (.inr i) (.inl i1) :=
      splittingGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
    refine ⟨Walk.cons hadj ((pathGraphWalk hi1j).map (splittingInlHom p)),
      isRainbowWalk_cons hadj ?_ (splittingLabeling_isRainbow_inl hi1j)⟩
    intro hmem
    obtain ⟨k, hk, _, _, heq⟩ :=
      (mem_map_edges_map_pathGraphWalk_iff (splittingInlHom p) (splittingLabeling p) hi1j).mp hmem
    simp only [splittingInlHom_apply] at heq
    rw [splittingLabeling_weight_inl_inl k hk, splittingLabeling_weight_inr_inl i.val (by omega)]
      at heq
    omega
  · by_cases hgt : j.val < i.val
    · let i0 : Fin p := ⟨i.val - 1, by omega⟩
      have hji0 : j.val ≤ i0.val := by simp [i0]; omega
      have hadj : (splittingGraph (pathGraph p)).Adj (.inl i0) (.inr i) := by
        rw [splittingGraph_adj_inl_inr, pathGraph_adj]
        left; simp [i0]; omega
      have hw : IsRainbowWalk (splittingLabeling p)
          (((pathGraphWalk hji0).map (splittingInlHom p)).append (Walk.cons hadj Walk.nil)) := by
        refine isRainbowWalk_append_edge (splittingLabeling_isRainbow_inl hji0) hadj ?_
        intro hmem
        obtain ⟨k, hk, _, _, heq⟩ :=
          (mem_map_edges_map_pathGraphWalk_iff (splittingInlHom p) (splittingLabeling p)
            hji0).mp hmem
        simp only [splittingInlHom_apply] at heq
        rw [splittingLabeling_weight_inl_inl k hk] at heq
        have hiEq : i = ⟨i0.val + 1, by simp [i0]; omega⟩ := Fin.ext (by simp [i0]; omega)
        have hlast : splittingLabeling p (.inl i0) + splittingLabeling p (.inr i) = 2 * p + 2 := by
          rw [hiEq]
          exact splittingLabeling_weight_inl_inr i0.val (by simp [i0]; omega)
        omega
      exact ⟨(((pathGraphWalk hji0).map (splittingInlHom p)).append
        (Walk.cons hadj Walk.nil)).reverse, hw.reverse⟩
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      by_cases hi : i.val + 1 < p
      · let i1 : Fin p := ⟨i.val + 1, hi⟩
        have h1 : (splittingGraph (pathGraph p)).Adj (.inr i) (.inl i1) :=
          splittingGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
        have h2 : (splittingGraph (pathGraph p)).Adj (.inl i1) (.inl i) :=
          splittingGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr rfl))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩
      · let i0 : Fin p := ⟨i.val - 1, by omega⟩
        have h1 : (splittingGraph (pathGraph p)).Adj (.inr i) (.inl i0) :=
          splittingGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
        have h2 : (splittingGraph (pathGraph p)).Adj (.inl i0) (.inl i) :=
          splittingGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl (by simp [i0]; omega)))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩

private theorem splittingLabeling_exists_inr_inr_lt {p : ℕ} {i j : Fin p} (hlt : i.val < j.val) :
    ∃ w : (splittingGraph (pathGraph p)).Walk (.inr i) (.inr j),
      IsRainbowWalk (splittingLabeling p) w := by
  by_cases hstep : i.val + 1 = j.val
  · have h1 : (splittingGraph (pathGraph p)).Adj (.inr i) (.inl j) :=
      splittingGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl hstep))
    have h2 : (splittingGraph (pathGraph p)).Adj (.inl j) (.inl i) :=
      splittingGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr hstep))
    have h3 : (splittingGraph (pathGraph p)).Adj (.inl i) (.inr j) :=
      splittingGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl hstep))
    refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), ?_⟩
    rw [isRainbowWalk_iff]
    simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, edgeWeight_mk,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      splittingLabeling]
    refine ⟨?_, ?_, not_false⟩ <;> omega
  · let i1 : Fin p := ⟨i.val + 1, by omega⟩
    let j0 : Fin p := ⟨j.val - 1, by omega⟩
    have hi1j0 : i1.val ≤ j0.val := by simp [i1, j0]; omega
    have h1 : (splittingGraph (pathGraph p)).Adj (.inr i) (splittingInlHom p i1) :=
      splittingGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have h2 : (splittingGraph (pathGraph p)).Adj (splittingInlHom p j0) (.inr j) := by
      rw [splittingInlHom_apply, splittingGraph_adj_inl_inr, pathGraph_adj]
      left; simp [j0]; omega
    let wmid := (pathGraphWalk hi1j0).map (splittingInlHom p)
    have hwmid : IsRainbowWalk (splittingLabeling p) wmid :=
      splittingLabeling_isRainbow_inl hi1j0
    have hw2 : IsRainbowWalk (splittingLabeling p) (wmid.append (Walk.cons h2 Walk.nil)) := by
      refine isRainbowWalk_append_edge hwmid h2 ?_
      intro hmem
      obtain ⟨k, hk, _, _, heq⟩ :=
        (mem_map_edges_map_pathGraphWalk_iff (splittingInlHom p) (splittingLabeling p)
          hi1j0).mp hmem
      simp only [splittingInlHom_apply] at heq
      rw [splittingLabeling_weight_inl_inl k hk] at heq
      have hjEq : j = ⟨j0.val + 1, by simp [j0]; omega⟩ := Fin.ext (by simp [j0]; omega)
      have hlast : splittingLabeling p (.inl j0) + splittingLabeling p (.inr j) = 2 * p + 2 := by
        rw [hjEq]
        exact splittingLabeling_weight_inl_inr j0.val (by simp [j0]; omega)
      omega
    refine ⟨Walk.cons h1 (wmid.append (Walk.cons h2 Walk.nil)),
      isRainbowWalk_cons h1 ?_ hw2⟩
    intro hmem
    rw [Walk.edges_append, List.map_append, List.mem_append] at hmem
    have hfirst : splittingLabeling p (.inr i) + splittingLabeling p (.inl i1) = 2 * p :=
      splittingLabeling_weight_inr_inl i.val (by omega)
    rcases hmem with hmem1 | hmem2
    · obtain ⟨k, hk, _, _, heq⟩ :=
        (mem_map_edges_map_pathGraphWalk_iff (splittingInlHom p) (splittingLabeling p)
          hi1j0).mp hmem1
      simp only [splittingInlHom_apply] at heq
      rw [splittingLabeling_weight_inl_inl k hk] at heq
      omega
    · simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, edgeWeight_mk,
        List.mem_cons, List.not_mem_nil, or_false, splittingInlHom_apply] at hmem2
      have hjEq : j = ⟨j0.val + 1, by simp [j0]; omega⟩ := Fin.ext (by simp [j0]; omega)
      have hlast : splittingLabeling p (.inl j0) + splittingLabeling p (.inr j) = 2 * p + 2 := by
        rw [hjEq]
        exact splittingLabeling_weight_inl_inr j0.val (by simp [j0]; omega)
      omega

/-- `splittingLabeling p` is a rainbow antimagic labeling of `splittingGraph (pathGraph p)` for
all `p ≥ 2` (`main.tex:297–314`). -/
theorem isRainbowAntimagicLabeling_splittingLabeling {p : ℕ} (hp : 2 ≤ p) :
    IsRainbowAntimagicLabeling (splittingGraph (pathGraph p)) (splittingLabeling p) := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨isBijectiveVertexLabeling_splittingLabeling p, fun u v ↦ ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · by_cases hij : i.val ≤ j.val
    · exact ⟨(pathGraphWalk hij).map (splittingInlHom p), splittingLabeling_isRainbow_inl hij⟩
    · exact ⟨((pathGraphWalk (by omega : j.val ≤ i.val)).map (splittingInlHom p)).reverse,
        (splittingLabeling_isRainbow_inl (by omega : j.val ≤ i.val)).reverse⟩
  · obtain ⟨w, hw⟩ := splittingLabeling_exists_inr_inl hp j i
    exact ⟨w.reverse, hw.reverse⟩
  · exact splittingLabeling_exists_inr_inl hp i j
  · by_cases hlt : i.val < j.val
    · exact splittingLabeling_exists_inr_inr_lt hlt
    · by_cases hgt : j.val < i.val
      · obtain ⟨w, hw⟩ := splittingLabeling_exists_inr_inr_lt hgt
        exact ⟨w.reverse, hw.reverse⟩
      · have heq : i = j := Fin.ext (by omega)
        subst heq
        exact ⟨Walk.nil, isRainbowWalk_nil _ _⟩

/-- Exact color count of `splittingLabeling p`: `p + 1` distinct edge colors (`main.tex:314`). -/
theorem ncard_edgeColorSet_splittingLabeling {p : ℕ} (hp : 2 ≤ p) :
    (edgeColorSet (splittingGraph (pathGraph p)) (splittingLabeling p)).ncard = p + 1 := by
  let S₁ : Finset ℕ := (Finset.range (p - 1)).image (fun t ↦ 4 * p - 2 * t - 1)
  let S₂ : Finset ℕ := {2 * p, 2 * p + 2}
  have hset : edgeColorSet (splittingGraph (pathGraph p)) (splittingLabeling p) =
      ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ) := by
    ext c
    simp only [mem_edgeColorSet_iff, Finset.mem_coe, Finset.mem_union, S₁, S₂, Finset.mem_image,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      rcases u with i | i <;> rcases v with j | j
      · rw [splittingGraph_adj_inl_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · left
          refine ⟨i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, splittingLabeling_weight_inl_inl i.val (by omega)]
        · left
          refine ⟨j.val, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (splittingLabeling p _),
            splittingLabeling_weight_inl_inl j.val (by omega)]
      · rw [splittingGraph_adj_inl_inr, pathGraph_adj] at huv
        rcases huv with h | h
        · right; right
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, splittingLabeling_weight_inl_inr i.val (by omega)]
        · right; left
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (splittingLabeling p _),
            splittingLabeling_weight_inr_inl j.val (by omega)]
      · rw [splittingGraph_adj_inr_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · right; left
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, splittingLabeling_weight_inr_inl i.val (by omega)]
        · right; right
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (splittingLabeling p _),
            splittingLabeling_weight_inl_inr j.val (by omega)]
      · exact False.elim (splittingGraph_adj_inr_inr.mp huv)
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact ⟨.inl ⟨t, by omega⟩, .inl ⟨t + 1, by omega⟩,
          splittingGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          splittingLabeling_weight_inl_inl t (by omega)⟩
      · exact ⟨.inr ⟨0, by omega⟩, .inl ⟨1, by omega⟩,
          splittingGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          splittingLabeling_weight_inr_inl 0 (by omega)⟩
      · exact ⟨.inl ⟨0, by omega⟩, .inr ⟨1, by omega⟩,
          splittingGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          splittingLabeling_weight_inl_inr 0 (by omega)⟩
  rw [hset, Set.ncard_coe_finset]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, Finset.mem_image, Finset.mem_range] at hx1
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx2
    obtain ⟨t, ht, rfl⟩ := hx1
    rcases hx2 with h | h <;> omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard1 : S₁.card = p - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at h
    omega
  have hcard2 : S₂.card = 2 := Finset.card_pair (by omega)
  omega

/-- Proved upper bound of Theorem 3.2 (`main.tex:314`): for all `p ≥ 2`,
`rac(Spl^{(2)}(P_p)) ≤ p + 1`. -/
theorem rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_le {p : ℕ} (hp : 2 ≤ p) :
    rainbowAntimagicConnectionNumber (splittingGraph (pathGraph p)) ≤ ((p + 1 : ℕ) : ℕ∞) := by
  have hle := rainbowAntimagicConnectionNumber_le (isRainbowAntimagicLabeling_splittingLabeling hp)
  rwa [ncard_edgeColorSet_splittingLabeling hp] at hle

end UpperBound

/-! ### 3. Exact Small Cases (`p = 2, 3`) and Refutation at `p = 4` (`main.tex:284–296`) -/

section SmallCasesAndRefutation

/-- Graph isomorphism `splittingGraph (pathGraph 2) ≃g pathGraph 4`. -/
def splittingPathTwoIso : splittingGraph (pathGraph 2) ≃g pathGraph 4 where
  toEquiv :=
    { toFun := fun
        | .inr 0 => 0
        | .inl 1 => 1
        | .inl 0 => 2
        | .inr 1 => 3
      invFun := fun
        | 0 => .inr 0
        | 1 => .inl 1
        | 2 => .inl 0
        | 3 => .inr 1
      left_inv := by rintro (x | x) <;> fin_cases x <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  map_rel_iff' := by decide

/-- Exact value for `p = 2`: `Spl^{(2)}(P_2) ≃g P_4`, so `rac(Spl^{(2)}(P_2)) = 3`. -/
theorem rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_two :
    rainbowAntimagicConnectionNumber (splittingGraph (pathGraph 2)) = 3 := by
  rw [rainbowAntimagicConnectionNumber_congr splittingPathTwoIso,
    rainbowAntimagicConnectionNumber_pathGraph (by omega)]
  rfl

/-- Exact value for `p = 3`: `rac(Spl^{(2)}(P_3)) = 4` (matching `Δ(Spl^{(2)}(P_3)) = 4`). -/
theorem rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_three :
    rainbowAntimagicConnectionNumber (splittingGraph (pathGraph 3)) = 4 := by
  apply le_antisymm
  · exact rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_le (by omega)
  · have hdeg := degree_le_rainbowAntimagicConnectionNumber
      (G := splittingGraph (pathGraph 3)) (.inl ⟨1, by omega⟩)
    rwa [degree_splittingGraph_pathGraph_inl_one (by omega)] at hdeg

/-- Explicit 4-color counterexample labeling for Theorem 3.2 at `p = 4`:
`y = [7, 6, 5, 8]` (`.inl`) and `x = [1, 2, 3, 4]` (`.inr`) induce only the 4 colors
`{7, 9, 11, 13}`. -/
def splittingFourCounterexample : Fin 4 ⊕ Fin 4 → ℕ
  | .inl 0 => 7
  | .inl 1 => 6
  | .inl 2 => 5
  | .inl 3 => 8
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 3
  | .inr 3 => 4

private theorem splittingFourCounterexample_bijective :
    IsBijectiveVertexLabeling splittingFourCounterexample := by
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
  · have hcard : Nat.card (Fin 4 ⊕ Fin 4) = 8 := by simp
    rw [hcard]
    decide
  · decide

private def splittingFourLen3Pair (u v : Fin 4 ⊕ Fin 4) :
    Option ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
  match u, v with
  | .inl 0, .inl 3 => some (.inl 1, .inr 2)
  | .inl 0, .inr 3 => some (.inl 1, .inl 2)
  | .inl 3, .inr 0 => some (.inl 2, .inl 1)
  | .inr 0, .inr 1 => some (.inl 1, .inl 0)
  | .inr 0, .inr 3 => some (.inl 1, .inl 2)
  | .inr 1, .inr 2 => some (.inl 2, .inl 1)
  | .inr 2, .inr 3 => some (.inl 3, .inl 2)
  | .inl 3, .inl 0 => some (.inr 2, .inl 1)
  | .inr 3, .inl 0 => some (.inl 2, .inl 1)
  | .inr 0, .inl 3 => some (.inl 1, .inl 2)
  | .inr 1, .inr 0 => some (.inl 0, .inl 1)
  | .inr 3, .inr 0 => some (.inl 2, .inl 1)
  | .inr 2, .inr 1 => some (.inl 1, .inl 2)
  | .inr 3, .inr 2 => some (.inl 2, .inl 3)
  | _, _ => none

private def splittingFourLen3Ok (u v : Fin 4 ⊕ Fin 4) : Bool :=
  match splittingFourLen3Pair u v with
  | some (a, b) =>
      decide ((splittingGraph (pathGraph 4)).Adj u a) &&
      decide ((splittingGraph (pathGraph 4)).Adj a b) &&
      decide ((splittingGraph (pathGraph 4)).Adj b v) &&
      decide (splittingFourCounterexample u + splittingFourCounterexample a ≠
        splittingFourCounterexample a + splittingFourCounterexample b) &&
      decide (splittingFourCounterexample u + splittingFourCounterexample a ≠
        splittingFourCounterexample b + splittingFourCounterexample v) &&
      decide (splittingFourCounterexample a + splittingFourCounterexample b ≠
        splittingFourCounterexample b + splittingFourCounterexample v)
  | none => false

private theorem splittingFour_rainbow_spec :
    ∀ u v : Fin 4 ⊕ Fin 4,
      u = v ∨
      (splittingGraph (pathGraph 4)).Adj u v ∨
      (∃ w : Fin 4 ⊕ Fin 4,
        (splittingGraph (pathGraph 4)).Adj u w ∧ (splittingGraph (pathGraph 4)).Adj w v) ∨
      splittingFourLen3Ok u v = true := by
  decide

/-- `splittingFourCounterexample` is a rainbow antimagic labeling of
`splittingGraph (pathGraph 4)`. -/
theorem isRainbowAntimagicLabeling_splittingFourCounterexample :
    IsRainbowAntimagicLabeling (splittingGraph (pathGraph 4)) splittingFourCounterexample := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨splittingFourCounterexample_bijective, fun u v ↦ ?_⟩
  rcases splittingFour_rainbow_spec u v with rfl | huv | ⟨w, h1, h2⟩ | h3
  · exact ⟨Walk.nil, isRainbowWalk_nil _ _⟩
  · exact ⟨Walk.cons huv Walk.nil, isRainbowWalk_cons_nil huv _⟩
  · by_cases heq : u = v
    · subst heq; exact ⟨Walk.nil, isRainbowWalk_nil _ _⟩
    · exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
        isRainbowWalk_cons_cons_nil h1 h2 splittingFourCounterexample_bijective.injective heq⟩
  · simp only [splittingFourLen3Ok] at h3
    cases hp3 : splittingFourLen3Pair u v with
    | none => simp [hp3] at h3
    | some p =>
      rcases p with ⟨a, b⟩
      simp only [hp3, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with ⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, hne1⟩, hne2⟩, hne3⟩
      refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3' Walk.nil)), ?_⟩
      rw [isRainbowWalk_iff]
      simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, edgeWeight_mk,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨fun h ↦ h.elim hne1 hne2, hne3, not_false⟩

/-- Exact value at `p = 4`: `rac(Spl^{(2)}(P_4)) = 4` (not `5`). -/
theorem rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_four :
    rainbowAntimagicConnectionNumber (splittingGraph (pathGraph 4)) = 4 := by
  apply le_antisymm
  · have hle := rainbowAntimagicConnectionNumber_le
      isRainbowAntimagicLabeling_splittingFourCounterexample
    have hcard :
        (edgeColorSet (splittingGraph (pathGraph 4)) splittingFourCounterexample).ncard ≤ 4 :=
      ncard_edgeColorSet_le_of_subset (S := {7, 9, 11, 13}) (by decide)
    exact hle.trans (Nat.cast_le.mpr hcard)
  · have hdeg := degree_le_rainbowAntimagicConnectionNumber
      (G := splittingGraph (pathGraph 4)) (.inl ⟨1, by omega⟩)
    rwa [degree_splittingGraph_pathGraph_inl_one (by omega)] at hdeg

/-- **Refutation of Theorem 3.2 (`main.tex:284–289`)**:
the claimed equality `Spl^{(2)}_{rac}(P_p) = p + 1` for all `p ≥ 2` fails at `p = 4`, where
`rac(Spl^{(2)}(P_4)) = 4 ≠ 5`. -/
theorem not_theorem_splitting_path :
    ¬ ∀ p : ℕ, 2 ≤ p →
      rainbowAntimagicConnectionNumber (splittingGraph (pathGraph p)) = ((p + 1 : ℕ) : ℕ∞) := by
  intro h
  have h4 := h 4 (by decide)
  rw [rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_four] at h4
  exact absurd (Nat.cast_injective h4) (by decide)

/-- **Refutation of the claimed lower bound (`main.tex:295`)**:
`Spl^{(2)}_{rac}(P_p) ≥ |E(P_p)| + δ(Spl^{(2)}(P_p)) + 1` fails at `p = 4`, where
`|E(P_4)| = 3`, `δ(Spl^{(2)}(P_4)) = 1`, and `rac(Spl^{(2)}(P_4)) = 4 < 5`. -/
theorem not_lower_bound_splitting_path :
    ¬ (((pathGraph 4).edgeFinset.card +
        (splittingGraph (pathGraph 4)).degree (.inr ⟨0, by omega⟩) + 1 : ℕ) : ℕ∞) ≤
      rainbowAntimagicConnectionNumber (splittingGraph (pathGraph 4)) := by
  rw [card_edgeFinset_pathGraph, degree_splittingGraph_pathGraph_inr_zero (by omega),
    rainbowAntimagicConnectionNumber_splittingGraph_pathGraph_four]
  intro hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

/-- Unconditional standing-hypothesis non-vacuity for Theorem 3.2: the standing hypothesis `2 ≤ p`
is inhabited by non-degenerate splitting graphs (`p = 4`) admitting genuine rainbow antimagic
labelings. -/
theorem standing_hypotheses_nonvacuity_splitting_path :
    ∃ p : ℕ, 2 ≤ p ∧
      ∃ f : Fin p ⊕ Fin p → ℕ,
        IsRainbowAntimagicLabeling (splittingGraph (pathGraph p)) f :=
  ⟨4, by decide, splittingLabeling 4, isRainbowAntimagicLabeling_splittingLabeling (by decide)⟩

end SmallCasesAndRefutation

end Papers.arxiv_2404_16843
