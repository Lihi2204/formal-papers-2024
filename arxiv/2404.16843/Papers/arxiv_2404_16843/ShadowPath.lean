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
# Rainbow Antimagic Connection Number of the Shadow Graph of a Path Graph

Formalizes the analysis of Theorem 3.1 (`main.tex:169–275`) for the 2-shadow graph
$D^{(2)}(P_p)$ (`doubleShadowGraph (pathGraph p)`, canonically isomorphic to
`shadowGraph (pathGraph p) 2` via `shadowGraphTwoIso`):

1. **Constructive upper bounds (proved in full)**:
   - Case 1 (`main.tex:190–223`, even `p ≥ 2`): `shadowEvenLabeling` ($\varsigma_1$) is a rainbow
     antimagic labeling using exactly `p + 1` colors, establishing
     `rac(D^{(2)}(P_p)) ≤ p + 1`.
   - Case 2 (`main.tex:225–260`, odd `p ≥ 3`): `shadowOddLabeling` ($\varsigma_2$) is a rainbow
     antimagic labeling using exactly `p + 3` colors, establishing
     `rac(D^{(2)}(P_p)) ≤ p + 3`.
2. **Exact small case**: `rac(D^{(2)}(P_2)) = 3` (`p = 2` matches the even formula and witnesses
   joint satisfiability of the standing hypotheses).
3. **Refutation of Theorem 3.1 equality and lower bounds (`main.tex:169–186`)**:
   - Odd branch (`p = 3`): an explicit 5-color rainbow antimagic labeling proves
     `rac(D^{(2)}(P_3)) ≤ 5 < 6`, refuting `D^{(2)}_{rac}(P_3) = 6` and the claimed lower bound
     `|E(P_3)| + Δ(D^{(2)}(P_3)) = 6`.
   - Even branch (`p = 6`): an explicit 6-color rainbow antimagic labeling proves
     `rac(D^{(2)}(P_6)) ≤ 6 < 7`, refuting `D^{(2)}_{rac}(P_6) = 7` and the claimed lower bound
     `|E(P_6)| + δ(D^{(2)}(P_6)) = 7`.
-/

public section

namespace Papers.arxiv_2404_16843

open SimpleGraph

/-! ### 1. Shadow Graph Construction, Embeddings, Vertex Count, and Degrees -/

section StructureHelpers

variable {V : Type*}

/-- The **2-shadow graph** $D^{(2)}(G)$ of a simple graph `G : SimpleGraph V` on the disjoint
union `V ⊕ V` of two copies of `V`: two vertices are adjacent iff their projections to `V` are
adjacent in `G` (`main.tex:179`). -/
def doubleShadowGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => G.Adj u v
    | .inr u, .inl v => G.Adj u v
    | .inr u, .inr v => G.Adj u v
  symm := ⟨fun x y h ↦ by
    rcases x with u | u <;> rcases y with v | v <;> exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | u <;> exact G.loopless.irrefl u h⟩

/-- Adjacency in `doubleShadowGraph G` between two left-copy vertices. -/
@[simp]
theorem doubleShadowGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    (doubleShadowGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Adjacency in `doubleShadowGraph G` from left copy to right copy. -/
@[simp]
theorem doubleShadowGraph_adj_inl_inr {G : SimpleGraph V} {u v : V} :
    (doubleShadowGraph G).Adj (.inl u) (.inr v) ↔ G.Adj u v := by
  rfl

/-- Adjacency in `doubleShadowGraph G` from right copy to left copy. -/
@[simp]
theorem doubleShadowGraph_adj_inr_inl {G : SimpleGraph V} {u v : V} :
    (doubleShadowGraph G).Adj (.inr u) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Adjacency in `doubleShadowGraph G` between two right-copy vertices. -/
@[simp]
theorem doubleShadowGraph_adj_inr_inr {G : SimpleGraph V} {u v : V} :
    (doubleShadowGraph G).Adj (.inr u) (.inr v) ↔ G.Adj u v := by
  rfl

/-- Decidable adjacency for `doubleShadowGraph G`. -/
instance instDecidableRelDoubleShadowGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (doubleShadowGraph G).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) doubleShadowGraph_adj_inl_inl.symm
  | .inl u, .inr v => decidable_of_iff (G.Adj u v) doubleShadowGraph_adj_inl_inr.symm
  | .inr u, .inl v => decidable_of_iff (G.Adj u v) doubleShadowGraph_adj_inr_inl.symm
  | .inr u, .inr v => decidable_of_iff (G.Adj u v) doubleShadowGraph_adj_inr_inr.symm

/-- The **$m$-shadow graph** $D^{(m)}(G)$ of `G` on `Fin m × V`. -/
def shadowGraph (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m × V) :=
  G.comap Prod.snd

/-- Canonical graph isomorphism `shadowGraph G 2 ≃g doubleShadowGraph G`. -/
def shadowGraphTwoIso (G : SimpleGraph V) : shadowGraph G 2 ≃g doubleShadowGraph G where
  toEquiv :=
    { toFun := fun ⟨r, v⟩ ↦ if r = 0 then .inl v else .inr v
      invFun := fun
        | .inl v => ⟨0, v⟩
        | .inr v => ⟨1, v⟩
      left_inv := by rintro ⟨r, v⟩; fin_cases r <;> rfl
      right_inv := by rintro (v | v) <;> rfl }
  map_rel_iff' := by
    rintro ⟨r, u⟩ ⟨s, v⟩
    fin_cases r <;> fin_cases s <;> rfl

/-- Canonical embedding of `pathGraph p` into the left copy (`x_t`) of
`doubleShadowGraph (pathGraph p)`. -/
def shadowInlHom (p : ℕ) : pathGraph p →g doubleShadowGraph (pathGraph p) where
  toFun := Sum.inl
  map_rel' h := doubleShadowGraph_adj_inl_inl.mpr h

/-- Evaluation of `shadowInlHom`. -/
@[simp]
theorem shadowInlHom_apply (p : ℕ) (v : Fin p) : shadowInlHom p v = .inl v := by
  rfl

/-- Canonical embedding of `pathGraph p` into the right copy (`y_t`) of
`doubleShadowGraph (pathGraph p)`. -/
def shadowInrHom (p : ℕ) : pathGraph p →g doubleShadowGraph (pathGraph p) where
  toFun := Sum.inr
  map_rel' h := doubleShadowGraph_adj_inr_inr.mpr h

/-- Evaluation of `shadowInrHom`. -/
@[simp]
theorem shadowInrHom_apply (p : ℕ) (v : Fin p) : shadowInrHom p v = .inr v := by
  rfl

/-- The vertex set of `D^{(2)}(P_p)` has cardinality `2 * p` (`main.tex:179`). -/
theorem card_doubleShadowGraph_pathGraph (p : ℕ) :
    Fintype.card (Fin p ⊕ Fin p) = 2 * p := by
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Degree of an endpoint vertex in `doubleShadowGraph (pathGraph p)` is `2` for `p ≥ 2`. -/
theorem degree_doubleShadowGraph_pathGraph_zero {p : ℕ} (hp : 2 ≤ p) :
    (doubleShadowGraph (pathGraph p)).degree (.inl ⟨0, by omega⟩) = 2 := by
  have hnb : (doubleShadowGraph (pathGraph p)).neighborFinset (.inl ⟨0, by omega⟩) =
      {.inl ⟨1, by omega⟩, .inr ⟨1, by omega⟩} := by
    ext (v | v) <;>
      simp only [mem_neighborFinset, doubleShadowGraph_adj_inl_inl, doubleShadowGraph_adj_inl_inr,
        pathGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or, Fin.ext_iff] <;>
      omega
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp)]

/-- Degree of an interior vertex in `doubleShadowGraph (pathGraph p)` is `4` for `p ≥ 3`. -/
theorem degree_doubleShadowGraph_pathGraph_interior {p : ℕ} (hp : 3 ≤ p) :
    (doubleShadowGraph (pathGraph p)).degree (.inl ⟨1, by omega⟩) = 4 := by
  have hnb : (doubleShadowGraph (pathGraph p)).neighborFinset (.inl ⟨1, by omega⟩) =
      {.inl ⟨0, by omega⟩, .inl ⟨2, by omega⟩, .inr ⟨0, by omega⟩, .inr ⟨2, by omega⟩} := by
    ext (v | v) <;>
      simp only [mem_neighborFinset, doubleShadowGraph_adj_inl_inl, doubleShadowGraph_adj_inl_inr,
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

/-! ### 2. Case 1: Explicit Labeling `ς₁` for Even `p ≥ 2` (`main.tex:190–223`) -/

section EvenCase

/-- Paper's explicit antimagic labeling `ς₁ : V(D^{(2)}(P_p)) → {1, ..., 2p}` for even `p ≥ 2`
(`main.tex:195–208`). Index `t : Fin p` corresponds to 1-indexed `t + 1`. -/
def shadowEvenLabeling (p : ℕ) : Fin p ⊕ Fin p → ℕ
  | .inl t => if t.val % 2 = 0 then 2 * t.val + 1 else 2 * t.val + 2
  | .inr t => if t.val % 2 = 0 then 2 * p - 2 * t.val - 1 else 2 * p - 2 * t.val

/-- Value of `shadowEvenLabeling` on a left-copy vertex `x_{t+1}`. -/
@[simp]
theorem shadowEvenLabeling_inl (p : ℕ) (t : Fin p) :
    shadowEvenLabeling p (.inl t) = if t.val % 2 = 0 then 2 * t.val + 1 else 2 * t.val + 2 := by
  rfl

/-- Value of `shadowEvenLabeling` on a right-copy vertex `y_{t+1}`. -/
@[simp]
theorem shadowEvenLabeling_inr (p : ℕ) (t : Fin p) :
    shadowEvenLabeling p (.inr t) =
      if t.val % 2 = 0 then 2 * p - 2 * t.val - 1 else 2 * p - 2 * t.val := by
  rfl

/-- `shadowEvenLabeling p` is a bijective vertex labeling onto `{1, ..., 2p}` for even `p ≥ 2`. -/
theorem isBijectiveVertexLabeling_shadowEvenLabeling {p : ℕ} (hp : 2 ≤ p) (heven : Even p) :
    IsBijectiveVertexLabeling (shadowEvenLabeling p) := by
  obtain ⟨m, rfl⟩ := heven
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
  · rintro (t | t) <;>
      simp only [shadowEvenLabeling, Nat.card_eq_fintype_card, card_doubleShadowGraph_pathGraph] <;>
      split_ifs <;> omega
  · rintro (t₁ | t₁) (t₂ | t₂) h <;> simp only [shadowEvenLabeling] at h
    · split_ifs at h <;> exact congrArg Sum.inl (Fin.ext (by omega))
    · exfalso; split_ifs at h <;> omega
    · exfalso; split_ifs at h <;> omega
    · split_ifs at h <;> exact congrArg Sum.inr (Fin.ext (by omega))

/-- Edge weight `W¹_{ς₁}(x_t x_{t+1}) = 4t + 5` (1-indexed `4t' + 1`, `main.tex:211`). -/
theorem shadowEvenLabeling_weight_inl_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowEvenLabeling p (.inl ⟨t, by omega⟩) + shadowEvenLabeling p (.inl ⟨t + 1, ht⟩) =
      4 * t + 5 := by
  simp only [shadowEvenLabeling]
  split_ifs <;> omega

/-- Edge weight `W²_{ς₁}(y_t y_{t+1}) = 4p - 4t - 3` (1-indexed `4p - 4t' + 1`, `main.tex:212`). -/
theorem shadowEvenLabeling_weight_inr_inr {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowEvenLabeling p (.inr ⟨t, by omega⟩) + shadowEvenLabeling p (.inr ⟨t + 1, ht⟩) =
      4 * p - 4 * t - 3 := by
  simp only [shadowEvenLabeling]
  split_ifs <;> omega

/-- Edge weight `W³_{ς₁}(x_t y_{t+1}) = 2p - 1` (`main.tex:213`). -/
theorem shadowEvenLabeling_weight_inl_inr {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowEvenLabeling p (.inl ⟨t, by omega⟩) + shadowEvenLabeling p (.inr ⟨t + 1, ht⟩) =
      2 * p - 1 := by
  simp only [shadowEvenLabeling]
  split_ifs <;> omega

/-- Edge weight `W⁴_{ς₁}(y_t x_{t+1}) = 2p + 3` (`main.tex:214`). -/
theorem shadowEvenLabeling_weight_inr_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowEvenLabeling p (.inr ⟨t, by omega⟩) + shadowEvenLabeling p (.inl ⟨t + 1, ht⟩) =
      2 * p + 3 := by
  simp only [shadowEvenLabeling]
  split_ifs <;> omega

private theorem shadowEvenLabeling_isRainbow_inl {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    IsRainbowWalk (shadowEvenLabeling p) ((pathGraphWalk hij).map (shadowInlHom p)) := by
  refine isRainbowWalk_map_pathGraphWalk (shadowInlHom p) (shadowEvenLabeling p) hij ?_
  intro k₁ k₂ hk₁ hk₂ _ _ _ _ heq
  simp only [shadowInlHom_apply] at heq
  rw [shadowEvenLabeling_weight_inl_inl k₁ hk₁, shadowEvenLabeling_weight_inl_inl k₂ hk₂] at heq
  omega

private theorem shadowEvenLabeling_isRainbow_inr {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    IsRainbowWalk (shadowEvenLabeling p) ((pathGraphWalk hij).map (shadowInrHom p)) := by
  refine isRainbowWalk_map_pathGraphWalk (shadowInrHom p) (shadowEvenLabeling p) hij ?_
  intro k₁ k₂ hk₁ hk₂ _ _ _ _ heq
  simp only [shadowInrHom_apply] at heq
  rw [shadowEvenLabeling_weight_inr_inr k₁ hk₁, shadowEvenLabeling_weight_inr_inr k₂ hk₂] at heq
  omega

private theorem shadowEvenLabeling_exists_inl_inr {p : ℕ} (hp : 2 ≤ p) (heven : Even p)
    (i j : Fin p) :
    ∃ w : (doubleShadowGraph (pathGraph p)).Walk (.inl i) (.inr j),
      IsRainbowWalk (shadowEvenLabeling p) w := by
  obtain ⟨m, rfl⟩ := heven
  have hbij := isBijectiveVertexLabeling_shadowEvenLabeling hp ⟨m, rfl⟩
  by_cases hlt : i.val < j.val
  · let j' : Fin (m + m) := ⟨j.val - 1, by omega⟩
    have hij' : i.val ≤ j'.val := by simp [j']; omega
    have hadj : (doubleShadowGraph (pathGraph (m + m))).Adj (.inl j') (.inr j) := by
      rw [doubleShadowGraph_adj_inl_inr, pathGraph_adj]
      left; simp [j']; omega
    have hw := shadowEvenLabeling_isRainbow_inl (p := m + m) hij'
    refine ⟨((pathGraphWalk hij').map (shadowInlHom (m + m))).append (Walk.cons hadj Walk.nil),
      isRainbowWalk_append_edge hw hadj ?_⟩
    intro hmem
    obtain ⟨k, hk, _, _, heq⟩ :=
      (mem_map_edges_map_pathGraphWalk_iff (shadowInlHom (m + m)) (shadowEvenLabeling (m + m))
        hij').mp hmem
    simp only [shadowInlHom_apply] at heq
    rw [shadowEvenLabeling_weight_inl_inl k hk] at heq
    have hlast : shadowEvenLabeling (m + m) (.inl j') + shadowEvenLabeling (m + m) (.inr j) =
        2 * (m + m) - 1 := by
      have hjEq : j = ⟨j'.val + 1, by simp [j']; omega⟩ := Fin.ext (by simp [j']; omega)
      rw [hjEq]
      exact shadowEvenLabeling_weight_inl_inr j'.val (by simp [j']; omega)
    omega
  · by_cases hgt : j.val < i.val
    · let j1 : Fin (m + m) := ⟨j.val + 1, by omega⟩
      have hj1i : j1.val ≤ i.val := by simp [j1]; omega
      have hadj : (doubleShadowGraph (pathGraph (m + m))).Adj (.inr j) (.inl j1) := by
        rw [doubleShadowGraph_adj_inr_inl, pathGraph_adj]
        left; simp [j1]
      have hw := shadowEvenLabeling_isRainbow_inl (p := m + m) hj1i
      have hwalk : IsRainbowWalk (shadowEvenLabeling (m + m))
          (Walk.cons hadj ((pathGraphWalk hj1i).map (shadowInlHom (m + m)))) := by
        refine isRainbowWalk_cons hadj ?_ hw
        intro hmem
        obtain ⟨k, hk, _, _, heq⟩ :=
          (mem_map_edges_map_pathGraphWalk_iff (shadowInlHom (m + m)) (shadowEvenLabeling (m + m))
            hj1i).mp hmem
        simp only [shadowInlHom_apply] at heq
        rw [shadowEvenLabeling_weight_inl_inl k hk] at heq
        have hfirst : shadowEvenLabeling (m + m) (.inr j) + shadowEvenLabeling (m + m) (.inl j1) =
            2 * (m + m) + 3 :=
          shadowEvenLabeling_weight_inr_inl j.val (by omega)
        omega
      exact ⟨(Walk.cons hadj ((pathGraphWalk hj1i).map (shadowInlHom (m + m)))).reverse,
        hwalk.reverse⟩
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      by_cases hi : i.val + 1 < m + m
      · let i1 : Fin (m + m) := ⟨i.val + 1, hi⟩
        have h1 : (doubleShadowGraph (pathGraph (m + m))).Adj (.inl i) (.inl i1) :=
          doubleShadowGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
        have h2 : (doubleShadowGraph (pathGraph (m + m))).Adj (.inl i1) (.inr i) :=
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inr rfl))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩
      · let i0 : Fin (m + m) := ⟨i.val - 1, by omega⟩
        have h1 : (doubleShadowGraph (pathGraph (m + m))).Adj (.inl i) (.inl i0) :=
          doubleShadowGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
        have h2 : (doubleShadowGraph (pathGraph (m + m))).Adj (.inl i0) (.inr i) :=
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl (by simp [i0]; omega)))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩

/-- `shadowEvenLabeling p` is a rainbow antimagic labeling of `doubleShadowGraph (pathGraph p)`
for all even `p ≥ 2` (`main.tex:190–223`). -/
theorem isRainbowAntimagicLabeling_shadowEvenLabeling {p : ℕ} (hp : 2 ≤ p) (heven : Even p) :
    IsRainbowAntimagicLabeling (doubleShadowGraph (pathGraph p)) (shadowEvenLabeling p) := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨isBijectiveVertexLabeling_shadowEvenLabeling hp heven, fun u v ↦ ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · by_cases hij : i.val ≤ j.val
    · exact ⟨(pathGraphWalk hij).map (shadowInlHom p), shadowEvenLabeling_isRainbow_inl hij⟩
    · exact ⟨((pathGraphWalk (by omega : j.val ≤ i.val)).map (shadowInlHom p)).reverse,
        (shadowEvenLabeling_isRainbow_inl (by omega : j.val ≤ i.val)).reverse⟩
  · exact shadowEvenLabeling_exists_inl_inr hp heven i j
  · obtain ⟨w, hw⟩ := shadowEvenLabeling_exists_inl_inr hp heven j i
    exact ⟨w.reverse, hw.reverse⟩
  · by_cases hij : i.val ≤ j.val
    · exact ⟨(pathGraphWalk hij).map (shadowInrHom p), shadowEvenLabeling_isRainbow_inr hij⟩
    · exact ⟨((pathGraphWalk (by omega : j.val ≤ i.val)).map (shadowInrHom p)).reverse,
        (shadowEvenLabeling_isRainbow_inr (by omega : j.val ≤ i.val)).reverse⟩

/-- Exact color count of `shadowEvenLabeling p`: `p + 1` distinct edge colors (`main.tex:223`). -/
theorem ncard_edgeColorSet_shadowEvenLabeling {p : ℕ} (hp : 2 ≤ p) (heven : Even p) :
    (edgeColorSet (doubleShadowGraph (pathGraph p)) (shadowEvenLabeling p)).ncard = p + 1 := by
  obtain ⟨m, rfl⟩ := heven
  let S₁ : Finset ℕ := (Finset.range (m + m - 1)).image (fun t ↦ 4 * t + 5)
  let S₂ : Finset ℕ := {2 * (m + m) - 1, 2 * (m + m) + 3}
  have hset : edgeColorSet (doubleShadowGraph (pathGraph (m + m))) (shadowEvenLabeling (m + m)) =
      ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ) := by
    ext c
    simp only [mem_edgeColorSet_iff, Finset.mem_coe, Finset.mem_union, S₁, S₂, Finset.mem_image,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      rcases u with i | i <;> rcases v with j | j
      · rw [doubleShadowGraph_adj_inl_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · left
          refine ⟨i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowEvenLabeling_weight_inl_inl i.val (by omega)]
        · left
          refine ⟨j.val, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowEvenLabeling (m + m) _),
            shadowEvenLabeling_weight_inl_inl j.val (by omega)]
      · rw [doubleShadowGraph_adj_inl_inr, pathGraph_adj] at huv
        rcases huv with h | h
        · right; left
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowEvenLabeling_weight_inl_inr i.val (by omega)]
        · right; right
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowEvenLabeling (m + m) _),
            shadowEvenLabeling_weight_inr_inl j.val (by omega)]
      · rw [doubleShadowGraph_adj_inr_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · right; right
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowEvenLabeling_weight_inr_inl i.val (by omega)]
        · right; left
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowEvenLabeling (m + m) _),
            shadowEvenLabeling_weight_inl_inr j.val (by omega)]
      · rw [doubleShadowGraph_adj_inr_inr, pathGraph_adj] at huv
        rcases huv with h | h
        · left
          refine ⟨m + m - 2 - i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowEvenLabeling_weight_inr_inr i.val (by omega)]
          omega
        · left
          refine ⟨m + m - 2 - j.val, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowEvenLabeling (m + m) _),
            shadowEvenLabeling_weight_inr_inr j.val (by omega)]
          omega
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact ⟨.inl ⟨t, by omega⟩, .inl ⟨t + 1, by omega⟩,
          doubleShadowGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          shadowEvenLabeling_weight_inl_inl t (by omega)⟩
      · exact ⟨.inl ⟨0, by omega⟩, .inr ⟨1, by omega⟩,
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          shadowEvenLabeling_weight_inl_inr 0 (by omega)⟩
      · exact ⟨.inr ⟨0, by omega⟩, .inl ⟨1, by omega⟩,
          doubleShadowGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          shadowEvenLabeling_weight_inr_inl 0 (by omega)⟩
  rw [hset, Set.ncard_coe_finset]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, Finset.mem_image, Finset.mem_range] at hx1
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx2
    obtain ⟨t, _, rfl⟩ := hx1
    rcases hx2 with h | h <;> omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard1 : S₁.card = m + m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcard2 : S₂.card = 2 := Finset.card_pair (by omega)
  omega

/-- Proved upper bound of Theorem 3.1, Case 1 (`main.tex:223`): for even `p ≥ 2`,
`rac(D^{(2)}(P_p)) ≤ p + 1`. -/
theorem rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le_of_even {p : ℕ}
    (hp : 2 ≤ p) (heven : Even p) :
    rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph p)) ≤ ((p + 1 : ℕ) : ℕ∞) := by
  have hle := rainbowAntimagicConnectionNumber_le
    (isRainbowAntimagicLabeling_shadowEvenLabeling hp heven)
  rwa [ncard_edgeColorSet_shadowEvenLabeling hp heven] at hle

end EvenCase

/-! ### 3. Case 2: Explicit Labeling `ς₂` for Odd `p ≥ 3` (`main.tex:225–260`) -/

section OddCase

/-- Paper's explicit antimagic labeling `ς₂ : V(D^{(2)}(P_p)) → {1, ..., 2p}` for odd `p ≥ 3`
(`main.tex:230–243`). Index `t : Fin p` corresponds to 1-indexed `t + 1`. -/
def shadowOddLabeling (p : ℕ) : Fin p ⊕ Fin p → ℕ
  | .inl t => if t.val % 2 = 0 then 2 * t.val + 1 else 2 * t.val + 2
  | .inr t => if t.val % 2 = 0 then 2 * p - 2 * t.val else 2 * p - 2 * t.val - 1

/-- Value of `shadowOddLabeling` on a left-copy vertex `x_{t+1}`. -/
@[simp]
theorem shadowOddLabeling_inl (p : ℕ) (t : Fin p) :
    shadowOddLabeling p (.inl t) = if t.val % 2 = 0 then 2 * t.val + 1 else 2 * t.val + 2 := by
  rfl

/-- Value of `shadowOddLabeling` on a right-copy vertex `y_{t+1}`. -/
@[simp]
theorem shadowOddLabeling_inr (p : ℕ) (t : Fin p) :
    shadowOddLabeling p (.inr t) =
      if t.val % 2 = 0 then 2 * p - 2 * t.val else 2 * p - 2 * t.val - 1 := by
  rfl

/-- `shadowOddLabeling p` is a bijective vertex labeling onto `{1, ..., 2p}` for odd `p ≥ 3`. -/
theorem isBijectiveVertexLabeling_shadowOddLabeling {p : ℕ} (hp : 2 ≤ p) (hodd : Odd p) :
    IsBijectiveVertexLabeling (shadowOddLabeling p) := by
  obtain ⟨m, rfl⟩ := hodd
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
  · rintro (t | t) <;>
      simp only [shadowOddLabeling, Nat.card_eq_fintype_card, card_doubleShadowGraph_pathGraph] <;>
      split_ifs <;> omega
  · rintro (t₁ | t₁) (t₂ | t₂) h <;> simp only [shadowOddLabeling] at h
    · split_ifs at h <;> exact congrArg Sum.inl (Fin.ext (by omega))
    · exfalso; split_ifs at h <;> omega
    · exfalso; split_ifs at h <;> omega
    · split_ifs at h <;> exact congrArg Sum.inr (Fin.ext (by omega))

/-- Edge weight `W¹_{ς₂}(x_t x_{t+1}) = 4t + 5` (1-indexed `4t' + 1`, `main.tex:246`). -/
theorem shadowOddLabeling_weight_inl_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowOddLabeling p (.inl ⟨t, by omega⟩) + shadowOddLabeling p (.inl ⟨t + 1, ht⟩) =
      4 * t + 5 := by
  simp only [shadowOddLabeling]
  split_ifs <;> omega

/-- Edge weight `W²_{ς₂}(y_t y_{t+1}) = 4p - 4t - 3` (1-indexed `4p - 4t' + 1`, `main.tex:247`). -/
theorem shadowOddLabeling_weight_inr_inr {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowOddLabeling p (.inr ⟨t, by omega⟩) + shadowOddLabeling p (.inr ⟨t + 1, ht⟩) =
      4 * p - 4 * t - 3 := by
  simp only [shadowOddLabeling]
  split_ifs <;> omega

/-- Edge weight `W³_{ς₂}` and `W⁴_{ς₂}` on `x_t y_{t+1}` (`main.tex:248–249`). -/
theorem shadowOddLabeling_weight_inl_inr {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowOddLabeling p (.inl ⟨t, by omega⟩) + shadowOddLabeling p (.inr ⟨t + 1, ht⟩) =
      if t % 2 = 0 then 2 * p - 2 else 2 * p := by
  simp only [shadowOddLabeling]
  split_ifs <;> omega

/-- Edge weight `W⁵_{ς₂}` and `W⁶_{ς₂}` on `y_t x_{t+1}` (`main.tex:250–251`). -/
theorem shadowOddLabeling_weight_inr_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    shadowOddLabeling p (.inr ⟨t, by omega⟩) + shadowOddLabeling p (.inl ⟨t + 1, ht⟩) =
      if t % 2 = 0 then 2 * p + 4 else 2 * p + 2 := by
  simp only [shadowOddLabeling]
  split_ifs <;> omega

private theorem shadowOddLabeling_isRainbow_inl {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    IsRainbowWalk (shadowOddLabeling p) ((pathGraphWalk hij).map (shadowInlHom p)) := by
  refine isRainbowWalk_map_pathGraphWalk (shadowInlHom p) (shadowOddLabeling p) hij ?_
  intro k₁ k₂ hk₁ hk₂ _ _ _ _ heq
  simp only [shadowInlHom_apply] at heq
  rw [shadowOddLabeling_weight_inl_inl k₁ hk₁, shadowOddLabeling_weight_inl_inl k₂ hk₂] at heq
  omega

private theorem shadowOddLabeling_isRainbow_inr {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    IsRainbowWalk (shadowOddLabeling p) ((pathGraphWalk hij).map (shadowInrHom p)) := by
  refine isRainbowWalk_map_pathGraphWalk (shadowInrHom p) (shadowOddLabeling p) hij ?_
  intro k₁ k₂ hk₁ hk₂ _ _ _ _ heq
  simp only [shadowInrHom_apply] at heq
  rw [shadowOddLabeling_weight_inr_inr k₁ hk₁, shadowOddLabeling_weight_inr_inr k₂ hk₂] at heq
  omega

private theorem shadowOddLabeling_exists_inl_inr {p : ℕ} (hp : 2 ≤ p) (hodd : Odd p)
    (i j : Fin p) :
    ∃ w : (doubleShadowGraph (pathGraph p)).Walk (.inl i) (.inr j),
      IsRainbowWalk (shadowOddLabeling p) w := by
  have hbij := isBijectiveVertexLabeling_shadowOddLabeling hp hodd
  by_cases hlt : i.val < j.val
  · let j' : Fin p := ⟨j.val - 1, by omega⟩
    have hij' : i.val ≤ j'.val := by simp [j']; omega
    have hadj : (doubleShadowGraph (pathGraph p)).Adj (.inl j') (.inr j) := by
      rw [doubleShadowGraph_adj_inl_inr, pathGraph_adj]
      left; simp [j']; omega
    have hw := shadowOddLabeling_isRainbow_inl (p := p) hij'
    refine ⟨((pathGraphWalk hij').map (shadowInlHom p)).append (Walk.cons hadj Walk.nil),
      isRainbowWalk_append_edge hw hadj ?_⟩
    intro hmem
    obtain ⟨k, hk, _, _, heq⟩ :=
      (mem_map_edges_map_pathGraphWalk_iff (shadowInlHom p) (shadowOddLabeling p) hij').mp hmem
    simp only [shadowInlHom_apply] at heq
    rw [shadowOddLabeling_weight_inl_inl k hk] at heq
    have hlast : shadowOddLabeling p (.inl j') + shadowOddLabeling p (.inr j) =
        if j'.val % 2 = 0 then 2 * p - 2 else 2 * p := by
      have hjEq : j = ⟨j'.val + 1, by simp [j']; omega⟩ := Fin.ext (by simp [j']; omega)
      rw [hjEq]
      exact shadowOddLabeling_weight_inl_inr j'.val (by simp [j']; omega)
    split_ifs at hlast <;> omega
  · by_cases hgt : j.val < i.val
    · let j1 : Fin p := ⟨j.val + 1, by omega⟩
      have hj1i : j1.val ≤ i.val := by simp [j1]; omega
      have hadj : (doubleShadowGraph (pathGraph p)).Adj (.inr j) (.inl j1) := by
        rw [doubleShadowGraph_adj_inr_inl, pathGraph_adj]
        left; simp [j1]
      have hw := shadowOddLabeling_isRainbow_inl (p := p) hj1i
      have hwalk : IsRainbowWalk (shadowOddLabeling p)
          (Walk.cons hadj ((pathGraphWalk hj1i).map (shadowInlHom p))) := by
        refine isRainbowWalk_cons hadj ?_ hw
        intro hmem
        obtain ⟨k, hk, _, _, heq⟩ :=
          (mem_map_edges_map_pathGraphWalk_iff (shadowInlHom p) (shadowOddLabeling p) hj1i).mp hmem
        simp only [shadowInlHom_apply] at heq
        rw [shadowOddLabeling_weight_inl_inl k hk] at heq
        have hfirst : shadowOddLabeling p (.inr j) + shadowOddLabeling p (.inl j1) =
            if j.val % 2 = 0 then 2 * p + 4 else 2 * p + 2 :=
          shadowOddLabeling_weight_inr_inl j.val (by omega)
        split_ifs at hfirst <;> omega
      exact ⟨(Walk.cons hadj ((pathGraphWalk hj1i).map (shadowInlHom p))).reverse, hwalk.reverse⟩
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      by_cases hi : i.val + 1 < p
      · let i1 : Fin p := ⟨i.val + 1, hi⟩
        have h1 : (doubleShadowGraph (pathGraph p)).Adj (.inl i) (.inl i1) :=
          doubleShadowGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
        have h2 : (doubleShadowGraph (pathGraph p)).Adj (.inl i1) (.inr i) :=
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inr rfl))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩
      · let i0 : Fin p := ⟨i.val - 1, by omega⟩
        have h1 : (doubleShadowGraph (pathGraph p)).Adj (.inl i) (.inl i0) :=
          doubleShadowGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
        have h2 : (doubleShadowGraph (pathGraph p)).Adj (.inl i0) (.inr i) :=
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl (by simp [i0]; omega)))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩

/-- `shadowOddLabeling p` is a rainbow antimagic labeling of `doubleShadowGraph (pathGraph p)`
for all odd `p ≥ 3` (`main.tex:225–260`). -/
theorem isRainbowAntimagicLabeling_shadowOddLabeling {p : ℕ} (hp : 2 ≤ p) (hodd : Odd p) :
    IsRainbowAntimagicLabeling (doubleShadowGraph (pathGraph p)) (shadowOddLabeling p) := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨isBijectiveVertexLabeling_shadowOddLabeling hp hodd, fun u v ↦ ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · by_cases hij : i.val ≤ j.val
    · exact ⟨(pathGraphWalk hij).map (shadowInlHom p), shadowOddLabeling_isRainbow_inl hij⟩
    · exact ⟨((pathGraphWalk (by omega : j.val ≤ i.val)).map (shadowInlHom p)).reverse,
        (shadowOddLabeling_isRainbow_inl (by omega : j.val ≤ i.val)).reverse⟩
  · exact shadowOddLabeling_exists_inl_inr hp hodd i j
  · obtain ⟨w, hw⟩ := shadowOddLabeling_exists_inl_inr hp hodd j i
    exact ⟨w.reverse, hw.reverse⟩
  · by_cases hij : i.val ≤ j.val
    · exact ⟨(pathGraphWalk hij).map (shadowInrHom p), shadowOddLabeling_isRainbow_inr hij⟩
    · exact ⟨((pathGraphWalk (by omega : j.val ≤ i.val)).map (shadowInrHom p)).reverse,
        (shadowOddLabeling_isRainbow_inr (by omega : j.val ≤ i.val)).reverse⟩

/-- Exact color count of `shadowOddLabeling p`: `p + 3` distinct edge colors (`main.tex:260`). -/
theorem ncard_edgeColorSet_shadowOddLabeling {p : ℕ} (hp : 2 ≤ p) (hodd : Odd p) :
    (edgeColorSet (doubleShadowGraph (pathGraph p)) (shadowOddLabeling p)).ncard = p + 3 := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  let S₁ : Finset ℕ := (Finset.range (2 * m)).image (fun t ↦ 4 * t + 5)
  let S₂ : Finset ℕ := {4 * m, 4 * m + 2, 4 * m + 4, 4 * m + 6}
  have hset : edgeColorSet (doubleShadowGraph (pathGraph (2 * m + 1)))
      (shadowOddLabeling (2 * m + 1)) = ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ) := by
    ext c
    simp only [mem_edgeColorSet_iff, Finset.mem_coe, Finset.mem_union, S₁, S₂, Finset.mem_image,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      rcases u with i | i <;> rcases v with j | j
      · rw [doubleShadowGraph_adj_inl_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · left
          refine ⟨i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowOddLabeling_weight_inl_inl i.val (by omega)]
        · left
          refine ⟨j.val, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowOddLabeling (2 * m + 1) _),
            shadowOddLabeling_weight_inl_inl j.val (by omega)]
      · rw [doubleShadowGraph_adj_inl_inr, pathGraph_adj] at huv
        rcases huv with h | h
        · right
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowOddLabeling_weight_inl_inr i.val (by omega)]
          split_ifs <;> omega
        · right
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowOddLabeling (2 * m + 1) _),
            shadowOddLabeling_weight_inr_inl j.val (by omega)]
          split_ifs <;> omega
      · rw [doubleShadowGraph_adj_inr_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · right
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowOddLabeling_weight_inr_inl i.val (by omega)]
          split_ifs <;> omega
        · right
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowOddLabeling (2 * m + 1) _),
            shadowOddLabeling_weight_inl_inr j.val (by omega)]
          split_ifs <;> omega
      · rw [doubleShadowGraph_adj_inr_inr, pathGraph_adj] at huv
        rcases huv with h | h
        · left
          refine ⟨2 * m - 1 - i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, shadowOddLabeling_weight_inr_inr i.val (by omega)]
          omega
        · left
          refine ⟨2 * m - 1 - j.val, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (shadowOddLabeling (2 * m + 1) _),
            shadowOddLabeling_weight_inr_inr j.val (by omega)]
          omega
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl)
      · exact ⟨.inl ⟨t, by omega⟩, .inl ⟨t + 1, by omega⟩,
          doubleShadowGraph_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          shadowOddLabeling_weight_inl_inl t (by omega)⟩
      · exact ⟨.inl ⟨0, by omega⟩, .inr ⟨1, by omega⟩,
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl rfl)), by
          rw [shadowOddLabeling_weight_inl_inr 0 (by omega)]; simp; omega⟩
      · exact ⟨.inl ⟨1, by omega⟩, .inr ⟨2, by omega⟩,
          doubleShadowGraph_adj_inl_inr.mpr (pathGraph_adj.mpr (Or.inl rfl)), by
          rw [shadowOddLabeling_weight_inl_inr 1 (by omega)]; simp; omega⟩
      · exact ⟨.inr ⟨1, by omega⟩, .inl ⟨2, by omega⟩,
          doubleShadowGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)), by
          rw [shadowOddLabeling_weight_inr_inl 1 (by omega)]; simp; omega⟩
      · exact ⟨.inr ⟨0, by omega⟩, .inl ⟨1, by omega⟩,
          doubleShadowGraph_adj_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)), by
          rw [shadowOddLabeling_weight_inr_inl 0 (by omega)]; simp; omega⟩
  rw [hset, Set.ncard_coe_finset]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, Finset.mem_image, Finset.mem_range] at hx1
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx2
    obtain ⟨t, _, rfl⟩ := hx1
    rcases hx2 with h | h | h | h <;> omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard1 : S₁.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcard2 : S₂.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by omega)]
  omega

/-- Proved upper bound of Theorem 3.1, Case 2 (`main.tex:260`): for odd `p ≥ 3`,
`rac(D^{(2)}(P_p)) ≤ p + 3`. -/
theorem rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le_of_odd {p : ℕ}
    (hp : 2 ≤ p) (hodd : Odd p) :
    rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph p)) ≤ ((p + 3 : ℕ) : ℕ∞) := by
  have hle := rainbowAntimagicConnectionNumber_le
    (isRainbowAntimagicLabeling_shadowOddLabeling hp hodd)
  rwa [ncard_edgeColorSet_shadowOddLabeling hp hodd] at hle

/-- Combined constructive upper bound of Theorem 3.1 (`main.tex:262–266`) on
`doubleShadowGraph (pathGraph p)`. -/
theorem rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le {p : ℕ} (hp : 2 ≤ p) :
    rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph p)) ≤
      if Even p then ((p + 1 : ℕ) : ℕ∞) else ((p + 3 : ℕ) : ℕ∞) := by
  split_ifs with heven
  · exact rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le_of_even hp heven
  · exact rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le_of_odd hp
      (Nat.not_even_iff_odd.mp heven)

/-- Combined constructive upper bound of Theorem 3.1 (`main.tex:262–266`) on the isomorphic
2-shadow graph `shadowGraph (pathGraph p) 2`. -/
theorem rainbowAntimagicConnectionNumber_shadowGraph_two_pathGraph_le {p : ℕ} (hp : 2 ≤ p) :
    rainbowAntimagicConnectionNumber (shadowGraph (pathGraph p) 2) ≤
      if Even p then ((p + 1 : ℕ) : ℕ∞) else ((p + 3 : ℕ) : ℕ∞) := by
  rw [rainbowAntimagicConnectionNumber_congr (shadowGraphTwoIso (pathGraph p))]
  exact rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le hp

end OddCase

/-! ### 4. Exact Small Case (`p = 2`) and Refutations of Theorem 3.1 (`main.tex:169–186`) -/

section Refutations

/-- Exact value for `p = 2`: `D^{(2)}(P_2) ≃ C_4` has rainbow antimagic connection number `3`. -/
theorem rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_two :
    rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph 2)) = 3 := by
  apply le_antisymm
  · exact rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_le_of_even le_rfl ⟨1, rfl⟩
  · rw [le_rainbowAntimagicConnectionNumber_iff]
    intro f hf
    change ((3 : ℕ) : ℕ∞) ≤ _
    rw [Nat.cast_le, ncard_edgeColorSet_eq_card_image]
    by_contra hlt
    push Not at hlt
    let a : Fin 2 ⊕ Fin 2 := .inl 0
    let b : Fin 2 ⊕ Fin 2 := .inl 1
    let c : Fin 2 ⊕ Fin 2 := .inr 0
    let d : Fin 2 ⊕ Fin 2 := .inr 1
    let C : Finset ℕ := (doubleShadowGraph (pathGraph 2)).edgeFinset.image (edgeWeight f)
    have hmem_ab : f a + f b ∈ C :=
      Finset.mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr (by decide), edgeWeight_mk f a b⟩
    have hmem_ad : f a + f d ∈ C :=
      Finset.mem_image.mpr ⟨s(a, d), mem_edgeFinset.mpr (by decide), edgeWeight_mk f a d⟩
    have hmem_cb : f c + f b ∈ C :=
      Finset.mem_image.mpr ⟨s(c, b), mem_edgeFinset.mpr (by decide), edgeWeight_mk f c b⟩
    have hmem_cd : f c + f d ∈ C :=
      Finset.mem_image.mpr ⟨s(c, d), mem_edgeFinset.mpr (by decide), edgeWeight_mk f c d⟩
    have hinj := (isRainbowAntimagicLabeling_iff_exists_walk.mp hf).1.injective
    have hab_ad : f a + f b ≠ f a + f d := fun h ↦ by
      have : b = d := hinj (by omega)
      simp [b, d] at this
    have hab_cb : f a + f b ≠ f c + f b := fun h ↦ by
      have : a = c := hinj (by omega)
      simp [a, c] at this
    have had_cd : f a + f d ≠ f c + f d := fun h ↦ by
      have : a = c := hinj (by omega)
      simp [a, c] at this
    have hsub : ({f a + f b, f a + f d} : Finset ℕ) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({f a + f b, f a + f d} : Finset ℕ).card = 2 := Finset.card_pair hab_ad
    have hClt : C.card < 3 := hlt
    have hCeq : C = {f a + f b, f a + f d} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hcb_in : f c + f b = f a + f d := by
      have h' : f c + f b ∈ ({f a + f b, f a + f d} : Finset ℕ) := hCeq ▸ hmem_cb
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      exact h'.resolve_left hab_cb.symm
    have hcd_in : f c + f d = f a + f b := by
      have h' : f c + f d ∈ ({f a + f b, f a + f d} : Finset ℕ) := hCeq ▸ hmem_cd
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      exact h'.resolve_right had_cd.symm
    have hac : a = c := hinj (by omega)
    simp [a, c] at hac

/-- Explicit 5-color counterexample labeling for the odd branch `p = 3` of Theorem 3.1
(`main.tex:174`): `x = [1, 5, 2]`, `y = [3, 6, 4]` induces only the 5 colors `{6, 7, 8, 9, 10}`. -/
def shadowThreeCounterexample : Fin 3 ⊕ Fin 3 → ℕ
  | .inl 0 => 1
  | .inl 1 => 5
  | .inl 2 => 2
  | .inr 0 => 3
  | .inr 1 => 6
  | .inr 2 => 4

/-- `shadowThreeCounterexample` is a rainbow antimagic labeling of `doubleShadowGraph (pathGraph 3)`
(automatic from diameter `≤ 2`). -/
theorem isRainbowAntimagicLabeling_shadowThreeCounterexample :
    IsRainbowAntimagicLabeling (doubleShadowGraph (pathGraph 3)) shadowThreeCounterexample := by
  refine isRainbowAntimagicLabeling_of_diam_le_two ?_ ?_
  · refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
    · have hcard : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by simp
      rw [hcard]
      decide
    · decide
  · decide

/-- `shadowThreeCounterexample` uses at most `5` colors (`{6, 7, 8, 9, 10}`), proving
`rac(D^{(2)}(P_3)) ≤ 5`. -/
theorem rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_three_le_five :
    rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph 3)) ≤ 5 := by
  have hle := rainbowAntimagicConnectionNumber_le
    isRainbowAntimagicLabeling_shadowThreeCounterexample
  have hcard :
      (edgeColorSet (doubleShadowGraph (pathGraph 3)) shadowThreeCounterexample).ncard ≤ 5 :=
    ncard_edgeColorSet_le_of_subset (S := {6, 7, 8, 9, 10}) (by decide)
  exact hle.trans (Nat.cast_le.mpr hcard)

/-- **Refutation of Theorem 3.1 (`main.tex:169–177`, odd branch)**:
the claimed equality `D^{(2)}_{rac}(P_p) = p + 3` for odd `p ≥ 2` fails at `p = 3`, where
`rac(D^{(2)}(P_3)) ≤ 5 < 6`. -/
theorem not_theorem_shadow_path_odd :
    ¬ ∀ p : ℕ, 2 ≤ p → Odd p →
      rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph p)) = ((p + 3 : ℕ) : ℕ∞) := by
  intro h
  have h3 := h 3 (by decide) ⟨1, rfl⟩
  have hle := rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_three_le_five
  rw [h3] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

/-- **Refutation of Theorem 3.1 (`main.tex:169–177`, literal combined statement)**:
the claimed equality `D^{(2)}_{rac}(P_p) = if Even p then p + 1 else p + 3` for all `p ≥ 2`
is false (witnessed at `p = 3`). -/
theorem not_theorem_shadow_path :
    ¬ ∀ p : ℕ, 2 ≤ p →
      rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph p)) =
        if Even p then ((p + 1 : ℕ) : ℕ∞) else ((p + 3 : ℕ) : ℕ∞) := by
  intro h
  exact not_theorem_shadow_path_odd fun p hp hodd ↦ by
    have hp' := h p hp
    rwa [ite_eq_right (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd))] at hp'

/-- **Refutation of Theorem 3.1 (`main.tex:169–177`)** stated on
`shadowGraph (pathGraph p) 2`. -/
theorem not_theorem_shadowGraph_two_path :
    ¬ ∀ p : ℕ, 2 ≤ p →
      rainbowAntimagicConnectionNumber (shadowGraph (pathGraph p) 2) =
        if Even p then ((p + 1 : ℕ) : ℕ∞) else ((p + 3 : ℕ) : ℕ∞) := by
  intro h
  exact not_theorem_shadow_path fun p hp ↦ by
    rw [← rainbowAntimagicConnectionNumber_congr (shadowGraphTwoIso (pathGraph p))]
    exact h p hp

/-- **Refutation of the claimed odd lower bound (`main.tex:184`)**:
`D^{(2)}_{rac}(P_p) ≥ |E(P_p)| + Δ(D^{(2)}(P_p))` fails at `p = 3`, where `|E(P_3)| = 2`,
`Δ(D^{(2)}(P_3)) = 4`, and `rac(D^{(2)}(P_3)) ≤ 5 < 6`. -/
theorem not_lower_bound_shadow_path_odd :
    ¬ (((pathGraph 3).edgeFinset.card +
        (doubleShadowGraph (pathGraph 3)).degree (.inl ⟨1, by omega⟩) : ℕ) : ℕ∞) ≤
      rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph 3)) := by
  rw [card_edgeFinset_pathGraph, degree_doubleShadowGraph_pathGraph_interior (by omega)]
  intro hge
  have hle := rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_three_le_five
  have h6 : ((6 : ℕ) : ℕ∞) ≤ ((5 : ℕ) : ℕ∞) := by simpa using hge.trans hle
  exact absurd (Nat.cast_le.mp h6) (by decide)

/-! #### Even-branch counterexample (`p = 6`, 6 colors `< 7`) -/

/-- Explicit 6-color counterexample labeling for the even branch `p = 6` of Theorem 3.1
(`main.tex:173`): `x = [1, 12, 8, 11, 3, 4]`, `y = [7, 6, 2, 5, 9, 10]` induces only the 6 colors
`{7, 8, 13, 14, 19, 20}`. -/
def shadowSixCounterexample : Fin 6 ⊕ Fin 6 → ℕ
  | .inl 0 => 1
  | .inl 1 => 12
  | .inl 2 => 8
  | .inl 3 => 11
  | .inl 4 => 3
  | .inl 5 => 4
  | .inr 0 => 7
  | .inr 1 => 6
  | .inr 2 => 2
  | .inr 3 => 5
  | .inr 4 => 9
  | .inr 5 => 10

private def mkShadowVert {p : ℕ} (side : Bool) (i : Fin p) : Fin p ⊕ Fin p :=
  if side then .inr i else .inl i

private def monotoneShadowWalk {p : ℕ} :
    ∀ (a : Bool) (i : Fin p) (bs : List Bool) (h : i.val + bs.length < p),
      (doubleShadowGraph (pathGraph p)).Walk (mkShadowVert a i)
        (mkShadowVert (bs.getLastD a) ⟨i.val + bs.length, h⟩)
  | _, _, [], _ => Walk.nil
  | a, i, b :: bs, h =>
    let i1 : Fin p := ⟨i.val + 1, by simp only [List.length_cons] at h; omega⟩
    have hadj : (doubleShadowGraph (pathGraph p)).Adj (mkShadowVert a i) (mkShadowVert b i1) := by
      cases a <;> cases b <;>
        simp [mkShadowVert, pathGraph_adj, i1]
    have hrest : i1.val + bs.length < p := by
      simp only [List.length_cons] at h
      simp only [i1]
      omega
    have hEq : (⟨i1.val + bs.length, hrest⟩ : Fin p) = ⟨i.val + (b :: bs).length, h⟩ :=
      Fin.ext (by simp only [i1, List.length_cons]; omega)
    have hlast : bs.getLastD b = (b :: bs).getLastD a := by
      cases bs <;> rfl
    (Walk.cons hadj (monotoneShadowWalk b i1 bs hrest)).copy rfl
      (by rw [hlast, hEq])

private def monotoneShadowWeights {p : ℕ} (f : Fin p ⊕ Fin p → ℕ) :
    Bool → ∀ (i : Fin p) (bs : List Bool), i.val + bs.length < p → List ℕ
  | _, _, [], _ => []
  | a, i, b :: bs, h =>
    let i1 : Fin p := ⟨i.val + 1, by simp only [List.length_cons] at h; omega⟩
    (f (mkShadowVert a i) + f (mkShadowVert b i1)) ::
      monotoneShadowWeights f b i1 bs (by
        simp only [List.length_cons] at h
        simp only [i1]
        omega)

private theorem monotoneShadowWalk_edges_map {p : ℕ} (f : Fin p ⊕ Fin p → ℕ) :
    ∀ (a : Bool) (i : Fin p) (bs : List Bool) (h : i.val + bs.length < p),
      (monotoneShadowWalk a i bs h).edges.map (edgeWeight f) =
        monotoneShadowWeights f a i bs h
  | _, _, [], _ => rfl
  | a, i, b :: bs, h => by
    simp only [monotoneShadowWalk, Walk.edges_copy, Walk.edges_cons, List.map_cons,
      edgeWeight_mk, monotoneShadowWeights]
    exact congrArg _ (monotoneShadowWalk_edges_map f b
      ⟨i.val + 1, by simp only [List.length_cons] at h; omega⟩ bs _)

private def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBoolLists d).map (false :: ·) ++ (allBoolLists d).map (true :: ·)

private theorem length_mem_allBoolLists :
    ∀ {d : ℕ} {bs : List Bool}, bs ∈ allBoolLists d → bs.length = d
  | 0, bs, h => by
    simp only [allBoolLists, List.mem_singleton] at h
    subst h; rfl
  | d + 1, bs, h => by
    simp only [allBoolLists, List.mem_append, List.mem_map] at h
    rcases h with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;> simp [length_mem_allBoolLists hl]

private def hasMonotoneRainbowSix (a b : Bool) (i j : Fin 6) : Bool :=
  if i.val < j.val then
    (allBoolLists (j.val - i.val)).any fun bs ↦
      if hlen : i.val + bs.length < 6 then
        bs.getLastD a == b &&
          decide (monotoneShadowWeights shadowSixCounterexample a i bs hlen).Nodup
      else false
  else true

private theorem hasMonotoneRainbowSix_all :
    ∀ (a b : Bool) (i j : Fin 6), hasMonotoneRainbowSix a b i j = true := by
  decide

private theorem shadowSixCounterexample_bijective :
    IsBijectiveVertexLabeling shadowSixCounterexample := by
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
  · have hcard : Nat.card (Fin 6 ⊕ Fin 6) = 12 := by simp
    rw [hcard]
    decide
  · decide

private theorem shadowSixCounterexample_exists_lt (a b : Bool) (i j : Fin 6) (hij : i.val < j.val) :
    ∃ w : (doubleShadowGraph (pathGraph 6)).Walk (mkShadowVert a i) (mkShadowVert b j),
      IsRainbowWalk shadowSixCounterexample w := by
  have hall := hasMonotoneRainbowSix_all a b i j
  simp only [hasMonotoneRainbowSix, hij, ↓reduceIte, List.any_eq_true] at hall
  obtain ⟨bs, hbs_mem, hbs_ok⟩ := hall
  have hbs_len : bs.length = j.val - i.val := length_mem_allBoolLists hbs_mem
  have hlt6 : i.val + bs.length < 6 := by omega
  simp only [hlt6, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbs_ok
  obtain ⟨hlast, hnodup⟩ := hbs_ok
  have hjEq : (⟨i.val + bs.length, hlt6⟩ : Fin 6) = j := Fin.ext (by dsimp only; omega)
  let w := (monotoneShadowWalk a i bs hlt6).copy rfl (by rw [hlast, hjEq])
  refine ⟨w, ?_⟩
  rw [isRainbowWalk_iff]
  simpa only [w, Walk.edges_copy, monotoneShadowWalk_edges_map] using hnodup

/-- `shadowSixCounterexample` is a rainbow antimagic labeling of `doubleShadowGraph (pathGraph 6)`.
-/
theorem isRainbowAntimagicLabeling_shadowSixCounterexample :
    IsRainbowAntimagicLabeling (doubleShadowGraph (pathGraph 6)) shadowSixCounterexample := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨shadowSixCounterexample_bijective, fun u v ↦ ?_⟩
  have hverts : ∀ x : Fin 6 ⊕ Fin 6, ∃ (a : Bool) (i : Fin 6), x = mkShadowVert a i := by
    rintro (i | i)
    · exact ⟨false, i, rfl⟩
    · exact ⟨true, i, rfl⟩
  obtain ⟨a, i, rfl⟩ := hverts u
  obtain ⟨b, j, rfl⟩ := hverts v
  by_cases hlt : i.val < j.val
  · exact shadowSixCounterexample_exists_lt a b i j hlt
  · by_cases hgt : j.val < i.val
    · obtain ⟨w, hw⟩ := shadowSixCounterexample_exists_lt b a j i hgt
      exact ⟨w.reverse, hw.reverse⟩
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      by_cases hab : a = b
      · subst hab
        exact ⟨Walk.nil, isRainbowWalk_nil _ _⟩
      · by_cases hi : i.val + 1 < 6
        · let i1 : Fin 6 := ⟨i.val + 1, hi⟩
          have h1 : (doubleShadowGraph (pathGraph 6)).Adj (mkShadowVert a i) (.inl i1) := by
            cases a <;> simp [mkShadowVert, pathGraph_adj, i1]
          have h2 : (doubleShadowGraph (pathGraph 6)).Adj (.inl i1) (mkShadowVert b i) := by
            cases b <;> simp [mkShadowVert, pathGraph_adj, i1]
          have hne : mkShadowVert a i ≠ mkShadowVert b i := by
            cases a <;> cases b <;> simp [mkShadowVert] at hab ⊢
          exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
            isRainbowWalk_cons_cons_nil h1 h2 shadowSixCounterexample_bijective.injective hne⟩
        · let i0 : Fin 6 := ⟨i.val - 1, by omega⟩
          have h1 : (doubleShadowGraph (pathGraph 6)).Adj (mkShadowVert a i) (.inl i0) := by
            cases a <;> simp [mkShadowVert, pathGraph_adj, i0] <;> omega
          have h2 : (doubleShadowGraph (pathGraph 6)).Adj (.inl i0) (mkShadowVert b i) := by
            cases b <;> simp [mkShadowVert, pathGraph_adj, i0] <;> omega
          have hne : mkShadowVert a i ≠ mkShadowVert b i := by
            cases a <;> cases b <;> simp [mkShadowVert] at hab ⊢
          exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
            isRainbowWalk_cons_cons_nil h1 h2 shadowSixCounterexample_bijective.injective hne⟩

/-- `shadowSixCounterexample` uses at most `6` colors (`{7, 8, 13, 14, 19, 20}`), proving
`rac(D^{(2)}(P_6)) ≤ 6`. -/
theorem rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_six_le_six :
    rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph 6)) ≤ 6 := by
  have hle := rainbowAntimagicConnectionNumber_le
    isRainbowAntimagicLabeling_shadowSixCounterexample
  have hcard :
      (edgeColorSet (doubleShadowGraph (pathGraph 6)) shadowSixCounterexample).ncard ≤ 6 :=
    ncard_edgeColorSet_le_of_subset (S := {7, 8, 13, 14, 19, 20}) (by decide)
  exact hle.trans (Nat.cast_le.mpr hcard)

/-- **Refutation of Theorem 3.1 (`main.tex:169–177`, even branch)**:
the claimed equality `D^{(2)}_{rac}(P_p) = p + 1` for even `p ≥ 2` fails at `p = 6`, where
`rac(D^{(2)}(P_6)) ≤ 6 < 7`. -/
theorem not_theorem_shadow_path_even :
    ¬ ∀ p : ℕ, 2 ≤ p → Even p →
      rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph p)) = ((p + 1 : ℕ) : ℕ∞) := by
  intro h
  have h6 := h 6 (by decide) ⟨3, rfl⟩
  have hle := rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_six_le_six
  rw [h6] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

/-- **Refutation of the claimed even lower bound (`main.tex:183`)**:
`D^{(2)}_{rac}(P_p) ≥ |E(P_p)| + δ(D^{(2)}(P_p))` fails at `p = 6`, where `|E(P_6)| = 5`,
`δ(D^{(2)}(P_6)) = 2`, and `rac(D^{(2)}(P_6)) ≤ 6 < 7`. -/
theorem not_lower_bound_shadow_path_even :
    ¬ (((pathGraph 6).edgeFinset.card +
        (doubleShadowGraph (pathGraph 6)).degree (.inl ⟨0, by omega⟩) : ℕ) : ℕ∞) ≤
      rainbowAntimagicConnectionNumber (doubleShadowGraph (pathGraph 6)) := by
  rw [card_edgeFinset_pathGraph, degree_doubleShadowGraph_pathGraph_zero (by omega)]
  intro hge
  have hle := rainbowAntimagicConnectionNumber_doubleShadowGraph_pathGraph_six_le_six
  have h7 : ((7 : ℕ) : ℕ∞) ≤ ((6 : ℕ) : ℕ∞) := by simpa using hge.trans hle
  exact absurd (Nat.cast_le.mp h7) (by decide)

/-- Unconditional standing-hypothesis non-vacuity for Theorem 3.1: both the even branch (`p = 4`)
and odd branch (`p = 3`) are inhabited by genuine non-degenerate shadow graphs of path graphs
admitting rainbow antimagic labelings and finite connection numbers. -/
theorem standing_hypotheses_nonvacuity_shadow_path :
    (∃ p : ℕ, 2 ≤ p ∧ Even p ∧
      ∃ f : Fin p ⊕ Fin p → ℕ,
        IsRainbowAntimagicLabeling (doubleShadowGraph (pathGraph p)) f) ∧
    (∃ p : ℕ, 2 ≤ p ∧ Odd p ∧
      ∃ f : Fin p ⊕ Fin p → ℕ,
        IsRainbowAntimagicLabeling (doubleShadowGraph (pathGraph p)) f) :=
  ⟨⟨4, by decide, ⟨2, rfl⟩, shadowEvenLabeling 4,
      isRainbowAntimagicLabeling_shadowEvenLabeling (by decide) ⟨2, rfl⟩⟩,
   ⟨3, by decide, ⟨1, rfl⟩, shadowOddLabeling 3,
      isRainbowAntimagicLabeling_shadowOddLabeling (by decide) ⟨1, rfl⟩⟩⟩

end Refutations

end Papers.arxiv_2404_16843
