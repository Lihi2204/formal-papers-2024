module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.MooreAndPaths

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Foundational Lemmas and Cycle-Component Infrastructure for Section 5 Maximum-Degree Bounds

This module formalizes the foundational neighborhood-exclusion, path-set covering, and
second-neighborhood cycle-component lemmas from Section 5 of Yoshimi Egawa
and Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree
three and large girth* (`arXiv:2404.10996`), proved under standard Lean axioms:

- **Auxiliary distance-layer sets $Y_1, Y_2, Z_1, Z_2, Z_3$**: definitions `maxDegY1`, `maxDegY2`,
  `maxDegZ1`, `maxDegZ2`, `maxDegZ3` for a subset $X \subseteq N_{\ge 2}(w)$ and edge-disjointness
  `DisjointAdj` from $X$ to $N_{\le 1}(a)$ for $a \in N(w) \setminus Y_2$ and to
  $N_{\le 2}(a) \setminus Z_3$ for $a \in N(w) \setminus Z_3$ (`lem_Xunion_i`, `lem_Xunion_ii`,
  `lem_Xunion`).
- **Covering by $M_4^w(x)$ and $M_5^w(x)$ and cardinality bounds**: inclusion of
  $N(X) \cap N_2(w)$ in $\bigcup_{x \in X} M_4^w(x)$ and of $N(X) \cap L(X)$ in
  $\bigcup_{x \in X} M_5^w(x)$ (`lem_Mk_nei`), together with the sum inequalities for connected
  subsets $X \subseteq N_{\ge 2}(w)$ of size $|X| \ge 2$ (`lem_Mk_nei3_i`, `lem_Mk_nei3_ii`,
  `lem_Mk_nei3_iii`, `lem_Mk_nei3`) and uniform-bound corollaries.
- **Second-neighborhood degree dichotomy and $2$-regular cycle components**: unique $N(w)$-neighbor
  extraction on $N_2(w)$, existence of $a_3 \in N_{\ge 2}(w)$ meeting $N_2(w)$ with
  $|N(a_3) \cap N_{\ge 2}(w)| \ge 3$ whenever $N_{\ge 3}(w) \ne \emptyset$ or $G[N_2(w)]$ is not
  $2$-regular (`exists_mem_distExtGE_two_three_le_ncard`), and cyclic enumeration / isomorphism
  with `cycleGraph l` ($l \ge 5$) for components of $G[N_2(w)]$.

## Main declarations

- `maxDegY1`, `maxDegY2`, `maxDegZ1`, `maxDegZ2`, `maxDegZ3`.
- `lem_Xunion_i`, `lem_Xunion_i_cor`, `lem_Xunion_ii`, `lem_Xunion_ii_cor`, `lem_Xunion`.
- `lem_Mk_nei_four`, `lem_Mk_nei_five`, `lem_Mk_nei`.
- `lem_Mk_nei3_i`, `lem_Mk_nei3_ii`, `lem_Mk_nei3_iii`, `lem_Mk_nei3`,
  `ncard_maxDegY2_le_of_bound`, `ncard_maxDegZ1_and_Z3_le_of_bound`.
- `existsUnique_mem_neighborSet_inter_of_mem_distSphere_two`,
  `ncard_neighborSet_inter_eq_one_of_mem_distSphere_two`,
  `exists_mem_distExtGE_two_three_le_ncard`,
  `exists_cycle_enum_of_connected_ncard_neighborSet_eq_two`,
  `exists_cycle_enum_of_distSphere_two_component`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 5:
  - `\label{lem-Xunion}`: `lem_Xunion_i`, `lem_Xunion_i_cor`, `lem_Xunion_ii`, `lem_Xunion_ii_cor`,
    `lem_Xunion`.
  - `\label{lem-Mk-nei}`: `lem_Mk_nei_four`, `lem_Mk_nei_five`, `lem_Mk_nei`.
  - `\label{lem-Mk-nei3}`: `lem_Mk_nei3_i`, `lem_Mk_nei3_ii`, `lem_Mk_nei3_iii`, `lem_Mk_nei3`.
  - Shared structural steps of `\label{cl-prop-M81-2}`, and `\label{cl-prop-M91-2}`:
    `exists_mem_distExtGE_two_three_le_ncard`,
    `exists_cycle_enum_of_distSphere_two_component`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### Auxiliary distance-layer sets $Y_1, Y_2, Z_1, Z_2, Z_3$ and Lemma 5.1 -/

section LemmaXUnion

variable {V : Type*} {G : SimpleGraph V}

/-- The distance-two neighborhood layer $Y_1 = (X \cup N_G(X)) \cap N_2(w)$ associated with `X`. -/
def maxDegY1 (G : SimpleGraph V) (w : V) (X : Set V) : Set V :=
  (X ∪ neighborSetUnion G X) ∩ distSphere G w 2

/-- The first-neighborhood projection $Y_2 = N_G(Y_1) \cap N_G(w)$ associated with `X`. -/
def maxDegY2 (G : SimpleGraph V) (w : V) (X : Set V) : Set V :=
  neighborSetUnion G (maxDegY1 G w X) ∩ G.neighborSet w

/-- The avoiding-four-path boundary $Z_1 = N_G(X) \cap L(X)$ associated with `X`. -/
def maxDegZ1 (G : SimpleGraph V) (w : V) (X : Set V) : Set V :=
  neighborSetUnion G X ∩ avoidingFourPathSet G w X

/-- The expanded distance-two layer $Z_2 = (X \cup N_G(Z_1 \cup X)) \cap N_2(w)$. -/
def maxDegZ2 (G : SimpleGraph V) (w : V) (X : Set V) : Set V :=
  (X ∪ neighborSetUnion G (maxDegZ1 G w X ∪ X)) ∩ distSphere G w 2

/-- The expanded first-neighborhood projection $Z_3 = N_G(Z_2) \cap N_G(w)$. -/
def maxDegZ3 (G : SimpleGraph V) (w : V) (X : Set V) : Set V :=
  neighborSetUnion G (maxDegZ2 G w X) ∩ G.neighborSet w

theorem maxDegY1_def (G : SimpleGraph V) (w : V) (X : Set V) :
    maxDegY1 G w X = (X ∪ neighborSetUnion G X) ∩ distSphere G w 2 := by rfl

theorem maxDegY2_def (G : SimpleGraph V) (w : V) (X : Set V) :
    maxDegY2 G w X = neighborSetUnion G (maxDegY1 G w X) ∩ G.neighborSet w := by rfl

theorem maxDegZ1_def (G : SimpleGraph V) (w : V) (X : Set V) :
    maxDegZ1 G w X = neighborSetUnion G X ∩ avoidingFourPathSet G w X := by rfl

theorem maxDegZ2_def (G : SimpleGraph V) (w : V) (X : Set V) :
    maxDegZ2 G w X = (X ∪ neighborSetUnion G (maxDegZ1 G w X ∪ X)) ∩ distSphere G w 2 := by rfl

theorem maxDegZ3_def (G : SimpleGraph V) (w : V) (X : Set V) :
    maxDegZ3 G w X = neighborSetUnion G (maxDegZ2 G w X) ∩ G.neighborSet w := by rfl

@[simp, grind =]
theorem mem_maxDegY1 {w : V} {X : Set V} {v : V} :
    v ∈ maxDegY1 G w X ↔ (v ∈ X ∨ v ∈ neighborSetUnion G X) ∧ v ∈ distSphere G w 2 := by rfl

@[simp, grind =]
theorem mem_maxDegY2 {w : V} {X : Set V} {v : V} :
    v ∈ maxDegY2 G w X ↔ v ∈ neighborSetUnion G (maxDegY1 G w X) ∧ G.Adj w v := by rfl

@[simp, grind =]
theorem mem_maxDegZ1 {w : V} {X : Set V} {v : V} :
    v ∈ maxDegZ1 G w X ↔ v ∈ neighborSetUnion G X ∧ v ∈ avoidingFourPathSet G w X := by rfl

@[simp, grind =]
theorem mem_maxDegZ2 {w : V} {X : Set V} {v : V} :
    v ∈ maxDegZ2 G w X ↔
      (v ∈ X ∨ v ∈ neighborSetUnion G (maxDegZ1 G w X ∪ X)) ∧ v ∈ distSphere G w 2 := by rfl

@[simp, grind =]
theorem mem_maxDegZ3 {w : V} {X : Set V} {v : V} :
    v ∈ maxDegZ3 G w X ↔ v ∈ neighborSetUnion G (maxDegZ2 G w X) ∧ G.Adj w v := by rfl

theorem maxDegY1_subset_maxDegZ2 {w : V} {X : Set V} :
    maxDegY1 G w X ⊆ maxDegZ2 G w X := by
  rintro v ⟨hvX | hvN, hv2⟩
  · exact ⟨Or.inl hvX, hv2⟩
  · exact ⟨Or.inr (neighborSetUnion_mono Set.subset_union_right hvN), hv2⟩

theorem maxDegY2_subset_maxDegZ3 {w : V} {X : Set V} :
    maxDegY2 G w X ⊆ maxDegZ3 G w X :=
  fun _ ⟨hv, hw⟩ ↦ ⟨neighborSetUnion_mono maxDegY1_subset_maxDegZ2 hv, hw⟩

theorem maxDegZ1_subset_distExtGE_two {w : V} {X : Set V} :
    maxDegZ1 G w X ⊆ distExtGE G w 2 :=
  fun _ hv ↦ avoidingFourPathSet_subset_distExtGE_two hv.2

private lemma neighborSetUnion_inter_neighborSet_subset_maxDegY2 {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) :
    neighborSetUnion G X ∩ G.neighborSet w ⊆ maxDegY2 G w X := by
  rintro a ⟨haX, hwa⟩
  obtain ⟨x, hx, hxa⟩ := mem_neighborSetUnion.mp haX
  have hx2 : x ∈ distSphere G w 2 :=
    (mem_distSphere_two_iff_of_mem_distExtGE_two (hX hx)).mpr ⟨a, hxa, hwa⟩
  exact ⟨mem_neighborSetUnion.mpr ⟨x, ⟨Or.inl hx, hx2⟩, hxa⟩, hwa⟩

private lemma mem_distSphere_two_or_three_of_adj_distSphere_two {w u y : V}
    (hu : u ∈ distSphere G w 2) (huy : G.Adj u y) (hyw : y ≠ w) (hnwy : ¬ G.Adj w y) :
    y ∈ distSphere G w 2 ∪ distSphere G w 3 := by
  have hge2 : (2 : ℕ∞) ≤ G.edist w y := mem_distExtGE_two_iff.mpr ⟨hyw, hnwy⟩
  have hle3 : G.edist w y ≤ (3 : ℕ) := by
    calc G.edist w y
      _ ≤ G.edist w u + G.edist u y := G.edist_triangle
      _ = (2 : ℕ) + 1 := by rw [mem_distSphere.mp hu, edist_eq_one_iff_adj.mpr huy]
      _ = (3 : ℕ) := rfl
  have hball : y ∈ distBallLE G w 3 := hle3
  rw [distBallLE_eq_biUnion] at hball
  obtain ⟨i, hi3, hed⟩ := Set.mem_iUnion₂.mp hball
  rw [mem_distSphere] at hed
  rw [hed] at hge2
  have hi2 : 2 ≤ i := by exact_mod_cast hge2
  have h23 : i = 2 ∨ i = 3 := by omega
  rcases h23 with rfl | rfl
  · exact Or.inl hed
  · exact Or.inr hed

/-- In a $\{C_3, C_4\}$-free graph `G`, for `X ⊆ distExtGE G w 2` and
`a ∈ G.neighborSet w \ maxDegY2 G w X`, no edge of `G` joins `X` to `distBallLE G a 1`. -/
theorem lem_Xunion_i (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2)
    {a : V} (ha : a ∈ G.neighborSet w \ maxDegY2 G w X) :
    DisjointAdj G X (distBallLE G a 1) := by
  intro x hx y hy hxy
  rw [distBallLE_one, Set.mem_insert_iff, mem_neighborSet] at hy
  rcases hy with rfl | hay
  · exact ha.2 (neighborSetUnion_inter_neighborSet_subset_maxDegY2 hX
      ⟨mem_neighborSetUnion.mpr ⟨x, hx, hxy⟩, ha.1⟩)
  · have hyw : y ≠ w := fun h ↦ (mem_distExtGE_two_iff.mp (hX hx)).2 (h ▸ hxy.symm)
    have hnwy : ¬ G.Adj w y := hG.not_adj_of_adj_adj ha.1 hay
    have hy2 : y ∈ distSphere G w 2 := mem_distSphere_two_iff.mpr ⟨hyw, hnwy, a, ha.1, hay⟩
    have hyY1 : y ∈ maxDegY1 G w X := ⟨Or.inr (mem_neighborSetUnion.mpr ⟨x, hx, hxy⟩), hy2⟩
    exact ha.2 ⟨mem_neighborSetUnion.mpr ⟨y, hyY1, hay.symm⟩, ha.1⟩

/-- No edge of `G` joins `X ⊆ distExtGE G w 2` to `G.neighborSet w \ maxDegY2 G w X` in a
$\{C_3, C_4\}$-free graph `G`. -/
theorem lem_Xunion_i_cor (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2) :
    DisjointAdj G X (G.neighborSet w \ maxDegY2 G w X) :=
  fun x hx a ha ↦ lem_Xunion_i hG hX ha x hx a (by simp)

/-- In a $\{C_3, C_4\}$-free graph `G`, for `X ⊆ distExtGE G w 2` and
`a' ∈ G.neighborSet w \ maxDegZ3 G w X`, no edge of `G` joins `X` to
`distBallLE G a' 2 \ maxDegZ3 G w X`. -/
theorem lem_Xunion_ii (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2)
    {a' : V} (ha' : a' ∈ G.neighborSet w \ maxDegZ3 G w X) :
    DisjointAdj G X (distBallLE G a' 2 \ maxDegZ3 G w X) := by
  intro x hx y' hy' hxy'
  have ha'_Y2 : a' ∈ G.neighborSet w \ maxDegY2 G w X :=
    ⟨ha'.1, fun h ↦ ha'.2 (maxDegY2_subset_maxDegZ3 h)⟩
  have hdisj1 : DisjointAdj G X (distBallLE G a' 1) := lem_Xunion_i hG hX ha'_Y2
  have hy'_not1 : y' ∉ distBallLE G a' 1 := fun h1 ↦ hdisj1 x hx y' h1 hxy'
  have hy'_sp2 : y' ∈ distSphere G a' 2 := by
    have hb2 := hy'.1
    rw [distBallLE_two, ← distBallLE_one] at hb2
    exact hb2.resolve_left hy'_not1
  obtain ⟨hy'a', hna'y', a'', ha'a'', ha''y'⟩ := mem_distSphere_two_iff.mp hy'_sp2
  have hy'_not_Nw : y' ∉ G.neighborSet w := fun hwy' ↦
    lem_Xunion_i_cor hG hX x hx y' ⟨hwy', fun h ↦ hy'.2 (maxDegY2_subset_maxDegZ3 h)⟩ hxy'
  have hy'w : y' ≠ w := fun h ↦ (mem_distExtGE_two_iff.mp (hX hx)).2 (h ▸ hxy'.symm)
  have ha''w : a'' ≠ w := fun h ↦ hy'_not_Nw (h ▸ ha''y')
  have hnwa'' : ¬ G.Adj w a'' := hG.not_adj_of_adj_adj ha'.1 ha'a''
  have ha''_sp2 : a'' ∈ distSphere G w 2 :=
    mem_distSphere_two_iff.mpr ⟨ha''w, hnwa'', a', ha'.1, ha'a''⟩
  have hy'_23 : y' ∈ distSphere G w 2 ∪ distSphere G w 3 :=
    mem_distSphere_two_or_three_of_adj_distSphere_two ha''_sp2 ha''y' hy'w hy'_not_Nw
  have ha''_ball1 : a'' ∈ distBallLE G a' 1 := by
    rw [distBallLE_one]; exact Set.mem_insert_of_mem a' ha'a''
  have ha'_ball1 : a' ∈ distBallLE G a' 1 := by simp
  have hy'_notX : y' ∉ X := fun hyX ↦ hdisj1 y' hyX a'' ha''_ball1 ha''y'.symm
  have ha''_notX : a'' ∉ X := fun ha''X ↦ hdisj1 a'' ha''X a' ha'_ball1 ha'a''.symm
  have ha'_notX : a' ∉ X := fun ha'X ↦ (mem_distExtGE_two_iff.mp (hX ha'X)).2 ha'.1
  have hw_notX : w ∉ X := fun hwX ↦ (mem_distExtGE_two_iff.mp (hX hwX)).1 rfl
  have hnodup : List.Nodup [y', a'', a', w] := by
    simp [ha''y'.ne.symm, hy'a', hy'w, ha'a''.ne.symm, ha''w, ha'.1.ne.symm]
  have hy'_L : y' ∈ avoidingFourPathSet G w X :=
    mem_avoidingFourPathSet_iff_exists.mpr ⟨hy'_23, a'', a', hnodup, ha''y'.symm, ha'a''.symm,
      ha'.1.symm, hy'_notX, ha''_notX, ha'_notX, hw_notX⟩
  have hy'_Z1 : y' ∈ maxDegZ1 G w X := ⟨mem_neighborSetUnion.mpr ⟨x, hx, hxy'⟩, hy'_L⟩
  have ha''_Z2 : a'' ∈ maxDegZ2 G w X :=
    ⟨Or.inr (mem_neighborSetUnion.mpr ⟨y', Or.inl hy'_Z1, ha''y'.symm⟩), ha''_sp2⟩
  exact ha'.2 ⟨mem_neighborSetUnion.mpr ⟨a'', ha''_Z2, ha'a''.symm⟩, ha'.1⟩

/-- No edge of `G` joins `X ⊆ distExtGE G w 2` to `G.neighborSet w \ maxDegZ3 G w X` in a
$\{C_3, C_4\}$-free graph `G`. -/
theorem lem_Xunion_ii_cor (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2) :
    DisjointAdj G X (G.neighborSet w \ maxDegZ3 G w X) :=
  fun x hx a ha ↦ lem_Xunion_ii hG hX ha x hx a ⟨by simp, ha.2⟩

/-- Combined neighborhood-exclusion bounds from `X ⊆ distExtGE G w 2` to `distBallLE G a 1`,
`distBallLE G a 2 \ maxDegZ3 G w X`, and `G.neighborSet w \ maxDegZ3 G w X`. -/
theorem lem_Xunion (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2) :
    ((∀ a ∈ G.neighborSet w \ maxDegY2 G w X, DisjointAdj G X (distBallLE G a 1)) ∧
      DisjointAdj G X (G.neighborSet w \ maxDegY2 G w X)) ∧
    ((∀ a ∈ G.neighborSet w \ maxDegZ3 G w X,
        DisjointAdj G X (distBallLE G a 2 \ maxDegZ3 G w X)) ∧
      DisjointAdj G X (G.neighborSet w \ maxDegZ3 G w X)) :=
  ⟨⟨fun _ ha ↦ lem_Xunion_i hG hX ha, lem_Xunion_i_cor hG hX⟩,
    ⟨fun _ ha ↦ lem_Xunion_ii hG hX ha, lem_Xunion_ii_cor hG hX⟩⟩

end LemmaXUnion

/-! ### Covering by $M_4^w(x)$ and $M_5^w(x)$ and cardinality bounds (Lemmas 5.2 and 5.3) -/

section LemmaMkNei

variable {V : Type*} {G : SimpleGraph V}

/-- Inclusion of `neighborSetUnion G X ∩ distSphere G w 2` into the union of `mPathSet G 4 w x`
over `x ∈ X` for any `X ⊆ distExtGE G w 2` in a $\{C_3, C_4\}$-free graph `G`. -/
theorem lem_Mk_nei_four (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2) :
    neighborSetUnion G X ∩ distSphere G w 2 ⊆ ⋃ x ∈ X, mPathSet G 4 w x := by
  rintro a ⟨haX, ha2⟩
  obtain ⟨y, hyX, hya⟩ := mem_neighborSetUnion.mp haX
  obtain ⟨haw, _, a', hwa', ha'a⟩ := mem_distSphere_two_iff.mp ha2
  obtain ⟨_, hnwy⟩ := mem_distExtGE_two_iff.mp (hX hyX)
  have hya' : y ≠ a' := fun h ↦ hnwy (h ▸ hwa')
  refine Set.mem_iUnion₂.mpr ⟨y, hyX, mem_mPathSet_four_iff.mpr ⟨a', ?_⟩⟩
  exact hG.isInducedPathSeq_four_iff.mpr
    ⟨hya, ha'a.symm, hwa'.symm, hya', haw, fun h ↦ hnwy h.symm⟩

/-- Inclusion of `neighborSetUnion G X ∩ avoidingFourPathSet G w X` into the union of
`mPathSet G 5 w x` over `x ∈ X` for any `X ⊆ distExtGE G w 2` in a $\{C_3, C_4\}$-free graph
`G`. -/
theorem lem_Mk_nei_five (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2) :
    neighborSetUnion G X ∩ avoidingFourPathSet G w X ⊆ ⋃ x ∈ X, mPathSet G 5 w x := by
  rintro b ⟨hbX, hbL⟩
  obtain ⟨z, hzX, hzb⟩ := mem_neighborSetUnion.mp hbX
  obtain ⟨_, b', b'', hnodup, hbb', hb'b'', hb''w, _, hb'_notX, _, _⟩ :=
    mem_avoidingFourPathSet_iff_exists.mp hbL
  obtain ⟨_, hnzw⟩ := mem_distExtGE_two_iff.mp (hX hzX)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  have hzb' : z ≠ b' := fun h ↦ hb'_notX (h ▸ hzX)
  refine Set.mem_iUnion₂.mpr ⟨z, hzX, mem_mPathSet_five_iff.mpr ⟨b', b'', ?_⟩⟩
  exact hG.isInducedPathSeq_five_iff.mpr
    ⟨hzb, hbb', hb'b'', hb''w, hzb', hnodup.1.2.1, hnodup.2.1.2, fun h ↦ hnzw h.symm⟩

/-- Path-set covering inclusions for $N_G(X) \cap N_2(w)$ and $N_G(X) \cap L(X)$ over `x ∈ X`
when `X ⊆ distExtGE G w 2` in a $\{C_3, C_4\}$-free graph `G`. -/
theorem lem_Mk_nei (hG : IsC3C4Free G) {w : V} {X : Set V} (hX : X ⊆ distExtGE G w 2) :
    neighborSetUnion G X ∩ distSphere G w 2 ⊆ (⋃ x ∈ X, mPathSet G 4 w x) ∧
      neighborSetUnion G X ∩ avoidingFourPathSet G w X ⊆ (⋃ x ∈ X, mPathSet G 5 w x) :=
  ⟨lem_Mk_nei_four hG hX, lem_Mk_nei_five hG hX⟩

private lemma subset_neighborSetUnion_of_connected {X : Set V} (hcard : 2 ≤ X.ncard)
    (hconn : (G.induce X).Connected) :
    X ⊆ neighborSetUnion G X := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < X.ncard) x
  obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact False.elim (hyx rfl)
  | @cons _ z _ hadj _ =>
    exact mem_neighborSetUnion.mpr ⟨z.1, z.2, hadj.symm⟩

private lemma ncard_le_sum_biUnion [Finite V] {S T : Set V} {F : V → Set V}
    (hsub : T ⊆ ⋃ x ∈ S, F x) :
    T.ncard ≤ ∑ x ∈ (Set.toFinite S).toFinset, (F x).ncard := by
  classical
  let S' := (Set.toFinite S).toFinset
  let F' : V → Finset V := fun x ↦ (Set.toFinite (F x)).toFinset
  have hsub' : (Set.toFinite T).toFinset ⊆ S'.biUnion F' := by
    intro v hv
    have hvT : v ∈ T := (Set.Finite.mem_toFinset _).mp hv
    obtain ⟨x, hxS, hvF⟩ := Set.mem_iUnion₂.mp (hsub hvT)
    exact Finset.mem_biUnion.mpr
      ⟨x, (Set.Finite.mem_toFinset _).mpr hxS, (Set.Finite.mem_toFinset _).mpr hvF⟩
  calc T.ncard
    _ = (Set.toFinite T).toFinset.card := Set.ncard_eq_toFinset_card T (Set.toFinite T)
    _ ≤ (S'.biUnion F').card := Finset.card_le_card hsub'
    _ ≤ ∑ x ∈ S', (F' x).card := Finset.card_biUnion_le
    _ = ∑ x ∈ S', (F x).ncard :=
      Finset.sum_congr rfl fun x _ ↦ (Set.ncard_eq_toFinset_card (F x) (Set.toFinite (F x))).symm

private lemma ncard_neighborSetUnion_inter_neighborSet_le [Finite V] (hG : IsC3C4Free G)
    {w : V} {S : Set V} (hS : S ⊆ distSphere G w 2) :
    (neighborSetUnion G S ∩ G.neighborSet w).ncard ≤ S.ncard := by
  classical
  let f : V → V := fun y ↦
    if hy : y ∈ S then
      (existsUnique_mem_neighborSet_inter_of_mem_distSphere_two_aux (hS hy)).choose
    else y
  have hf_sub : neighborSetUnion G S ∩ G.neighborSet w ⊆ f '' S := by
    rintro a ⟨haS, hwa⟩
    obtain ⟨y, hyS, hya⟩ := mem_neighborSetUnion.mp haS
    have hyw : y ≠ w := (mem_distSphere_two_iff.mp (hS hyS)).1
    have hf_mem :=
      (existsUnique_mem_neighborSet_inter_of_mem_distSphere_two_aux (hS hyS)).choose_spec
    refine ⟨y, hyS, ?_⟩
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hyS)]
    exact hG.eq_of_common_neighbors hyw hf_mem.1 hya hf_mem.2 hwa
  exact (Set.ncard_le_ncard hf_sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite S))
where
  existsUnique_mem_neighborSet_inter_of_mem_distSphere_two_aux
      {w u : V} (hu : u ∈ distSphere G w 2) :
      ∃ a : V, a ∈ G.neighborSet u ∩ G.neighborSet w := by
    obtain ⟨_, _, a, hwa, hau⟩ := mem_distSphere_two_iff.mp hu
    exact ⟨a, hau.symm, hwa⟩

/-- Cardinality bounds on `maxDegY2 G w X` and `maxDegY1 G w X` in terms of `mPathSet G 4 w x`
when `X ⊆ distExtGE G w 2`, `2 ≤ X.ncard`, and `G.induce X` is connected. -/
theorem lem_Mk_nei3_i [Finite V] (hG : IsC3C4Free G) {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) (hcard : 2 ≤ X.ncard) (hconn : (G.induce X).Connected) :
    (maxDegY2 G w X).ncard ≤ (maxDegY1 G w X).ncard ∧
      (maxDegY1 G w X).ncard ≤
        ∑ x ∈ (Set.toFinite X).toFinset, (mPathSet G 4 w x).ncard := by
  have hY1_sp : maxDegY1 G w X ⊆ distSphere G w 2 := Set.inter_subset_right
  have hY1_eq : maxDegY1 G w X = neighborSetUnion G X ∩ distSphere G w 2 := by
    rw [maxDegY1_def, Set.union_eq_self_of_subset_left (subset_neighborSetUnion_of_connected
      hcard hconn)]
  refine ⟨ncard_neighborSetUnion_inter_neighborSet_le hG hY1_sp, ?_⟩
  rw [hY1_eq]
  exact ncard_le_sum_biUnion (lem_Mk_nei_four hG hX)

/-- Cardinality bound on `maxDegZ1 G w X` in terms of `mPathSet G 5 w x` when
`X ⊆ distExtGE G w 2` in a $\{C_3, C_4\}$-free graph `G`. -/
theorem lem_Mk_nei3_ii [Finite V] (hG : IsC3C4Free G) {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) :
    (maxDegZ1 G w X).ncard ≤ ∑ x ∈ (Set.toFinite X).toFinset, (mPathSet G 5 w x).ncard :=
  ncard_le_sum_biUnion (lem_Mk_nei_five hG hX)

/-- Cardinality bounds on `maxDegZ3 G w X` and `maxDegZ2 G w X` in terms of `mPathSet G 4 w x`
over `maxDegZ1 G w X ∪ X` when `X ⊆ distExtGE G w 2`, `2 ≤ X.ncard`, and `G.induce X` is
connected. -/
theorem lem_Mk_nei3_iii [Finite V] (hG : IsC3C4Free G) {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) (hcard : 2 ≤ X.ncard) (hconn : (G.induce X).Connected) :
    (maxDegZ3 G w X).ncard ≤ (maxDegZ2 G w X).ncard ∧
      (maxDegZ2 G w X).ncard ≤
        ∑ x ∈ (Set.toFinite (maxDegZ1 G w X ∪ X)).toFinset, (mPathSet G 4 w x).ncard := by
  have hZ2_sp : maxDegZ2 G w X ⊆ distSphere G w 2 := Set.inter_subset_right
  have hsubX : X ⊆ neighborSetUnion G (maxDegZ1 G w X ∪ X) :=
    (subset_neighborSetUnion_of_connected hcard hconn).trans
      (neighborSetUnion_mono Set.subset_union_right)
  have hZ2_eq :
      maxDegZ2 G w X = neighborSetUnion G (maxDegZ1 G w X ∪ X) ∩ distSphere G w 2 := by
    rw [maxDegZ2_def, Set.union_eq_self_of_subset_left hsubX]
  have hZX : maxDegZ1 G w X ∪ X ⊆ distExtGE G w 2 :=
    Set.union_subset maxDegZ1_subset_distExtGE_two hX
  refine ⟨ncard_neighborSetUnion_inter_neighborSet_le hG hZ2_sp, ?_⟩
  rw [hZ2_eq]
  exact ncard_le_sum_biUnion (lem_Mk_nei_four hG hZX)

/-- Combined cardinality bounds on `maxDegY2`, `maxDegY1`, `maxDegZ1`, `maxDegZ3`, and
`maxDegZ2` for a connected subset `X ⊆ distExtGE G w 2` with `2 ≤ X.ncard`. -/
theorem lem_Mk_nei3 [Finite V] (hG : IsC3C4Free G) {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) (hcard : 2 ≤ X.ncard) (hconn : (G.induce X).Connected) :
    ((maxDegY2 G w X).ncard ≤ (maxDegY1 G w X).ncard ∧
      (maxDegY1 G w X).ncard ≤
        ∑ x ∈ (Set.toFinite X).toFinset, (mPathSet G 4 w x).ncard) ∧
    (maxDegZ1 G w X).ncard ≤
      ∑ x ∈ (Set.toFinite X).toFinset, (mPathSet G 5 w x).ncard ∧
    ((maxDegZ3 G w X).ncard ≤ (maxDegZ2 G w X).ncard ∧
      (maxDegZ2 G w X).ncard ≤
        ∑ x ∈ (Set.toFinite (maxDegZ1 G w X ∪ X)).toFinset, (mPathSet G 4 w x).ncard) :=
  ⟨lem_Mk_nei3_i hG hX hcard hconn, lem_Mk_nei3_ii hG hX, lem_Mk_nei3_iii hG hX hcard hconn⟩

/-- Uniform-bound corollary: if `|M_4^w(x)| ≤ B₄` for all `x ∈ distExtGE G w 2`, then
`|Y_2| ≤ |X| * B₄`. -/
theorem ncard_maxDegY2_le_of_bound [Finite V] (hG : IsC3C4Free G) {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) (hcard : 2 ≤ X.ncard) (hconn : (G.induce X).Connected)
    {B₄ : ℕ} (hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ B₄) :
    (maxDegY2 G w X).ncard ≤ X.ncard * B₄ := by
  obtain ⟨h21, h1sum⟩ := lem_Mk_nei3_i hG hX hcard hconn
  calc (maxDegY2 G w X).ncard
    _ ≤ (maxDegY1 G w X).ncard := h21
    _ ≤ ∑ x ∈ (Set.toFinite X).toFinset, (mPathSet G 4 w x).ncard := h1sum
    _ ≤ ∑ _x ∈ (Set.toFinite X).toFinset, B₄ :=
      Finset.sum_le_sum fun x hx ↦ hB₄ x (hX ((Set.Finite.mem_toFinset _).mp hx))
    _ = X.ncard * B₄ := by
      simp [Set.ncard_eq_toFinset_card X (Set.toFinite X)]

/-- Uniform-bound corollary: if `|M_4^w(x)| ≤ B₄` and `|M_5^w(x)| ≤ B₅` for all
`x ∈ distExtGE G w 2`, then `|Z_1| ≤ |X| * B₅` and `|Z_3| ≤ (|X| * B₅ + |X|) * B₄`. -/
theorem ncard_maxDegZ1_and_Z3_le_of_bound [Finite V] (hG : IsC3C4Free G) {w : V} {X : Set V}
    (hX : X ⊆ distExtGE G w 2) (hcard : 2 ≤ X.ncard) (hconn : (G.induce X).Connected)
    {B₄ B₅ : ℕ} (hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ B₄)
    (hB₅ : ∀ x ∈ distExtGE G w 2, (mPathSet G 5 w x).ncard ≤ B₅) :
    (maxDegZ1 G w X).ncard ≤ X.ncard * B₅ ∧
      (maxDegZ3 G w X).ncard ≤ (X.ncard * B₅ + X.ncard) * B₄ := by
  have hZ1 : (maxDegZ1 G w X).ncard ≤ X.ncard * B₅ := by
    calc (maxDegZ1 G w X).ncard
      _ ≤ ∑ x ∈ (Set.toFinite X).toFinset, (mPathSet G 5 w x).ncard := lem_Mk_nei3_ii hG hX
      _ ≤ ∑ _x ∈ (Set.toFinite X).toFinset, B₅ :=
        Finset.sum_le_sum fun x hx ↦ hB₅ x (hX ((Set.Finite.mem_toFinset _).mp hx))
      _ = X.ncard * B₅ := by simp [Set.ncard_eq_toFinset_card X (Set.toFinite X)]
  obtain ⟨h32, h2sum⟩ := lem_Mk_nei3_iii hG hX hcard hconn
  have hZX : maxDegZ1 G w X ∪ X ⊆ distExtGE G w 2 :=
    Set.union_subset maxDegZ1_subset_distExtGE_two hX
  have hZX_card : (maxDegZ1 G w X ∪ X).ncard ≤ X.ncard * B₅ + X.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right hZ1 X.ncard)
  refine ⟨hZ1, ?_⟩
  calc (maxDegZ3 G w X).ncard
    _ ≤ (maxDegZ2 G w X).ncard := h32
    _ ≤ ∑ x ∈ (Set.toFinite (maxDegZ1 G w X ∪ X)).toFinset, (mPathSet G 4 w x).ncard := h2sum
    _ ≤ ∑ _x ∈ (Set.toFinite (maxDegZ1 G w X ∪ X)).toFinset, B₄ :=
      Finset.sum_le_sum fun x hx ↦ hB₄ x (hZX ((Set.Finite.mem_toFinset _).mp hx))
    _ = (maxDegZ1 G w X ∪ X).ncard * B₄ := by
      simp [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    _ ≤ (X.ncard * B₅ + X.ncard) * B₄ := Nat.mul_le_mul_right B₄ hZX_card

/-- The vertex set `Set.range u` of an induced path sequence `u : Fin k → V` has `Set.ncard = k`
and induces a connected subgraph whenever `1 ≤ k`. -/
theorem ncard_and_connected_range_isInducedPathSeq {k : ℕ} (hk : 1 ≤ k) {u : Fin k → V}
    (hu : IsInducedPathSeq G u) :
    (Set.range u).ncard = k ∧ (G.induce (Set.range u)).Connected := by
  have hncard : (Set.range u).ncard = k := by
    rw [Set.ncard_range_of_injective hu.injective, Nat.card_fin]
  refine ⟨hncard, ?_⟩
  have hreach0 : ∀ m : ℕ, (hm : m < k) →
      (G.induce (Set.range u)).Reachable ⟨u ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
        ⟨u ⟨m, hm⟩, ⟨⟨m, hm⟩, rfl⟩⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : (G.induce (Set.range u)).Adj
          ⟨u ⟨m, by omega⟩, ⟨⟨m, by omega⟩, rfl⟩⟩ ⟨u ⟨m + 1, hm⟩, ⟨⟨m + 1, hm⟩, rfl⟩⟩ :=
        hu.adj_succ hm
      exact (ih (by omega)).trans hadj.reachable
  exact {
    preconnected := fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ↦ (hreach0 i.1 i.2).symm.trans (hreach0 j.1 j.2)
    nonempty := ⟨⟨u ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩⟩
  }

end LemmaMkNei

/-! ### Second-neighborhood degree dichotomy and $2$-regular cycle components -/

section SecondNeighborhoodAndCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex `u ∈ distSphere G w 2` in a $\{C_3, C_4\}$-free graph has a unique neighbor in
`G.neighborSet w`. -/
theorem existsUnique_mem_neighborSet_inter_of_mem_distSphere_two (hG : IsC3C4Free G)
    {w u : V} (hu : u ∈ distSphere G w 2) :
    ∃! a : V, a ∈ G.neighborSet u ∩ G.neighborSet w := by
  obtain ⟨huw, _, a, hwa, hau⟩ := mem_distSphere_two_iff.mp hu
  exact ⟨a, ⟨hau.symm, hwa⟩, fun b hb ↦ hG.eq_of_common_neighbors huw hb.1 hau.symm hb.2 hwa⟩

/-- For `u ∈ distSphere G w 2` in a $\{C_3, C_4\}$-free graph,
`(G.neighborSet u ∩ G.neighborSet w).ncard = 1`. -/
theorem ncard_neighborSet_inter_eq_one_of_mem_distSphere_two (hG : IsC3C4Free G)
    {w u : V} (hu : u ∈ distSphere G w 2) :
    (G.neighborSet u ∩ G.neighborSet w).ncard = 1 := by
  obtain ⟨a, ha, huniq⟩ := existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG hu
  have heq : G.neighborSet u ∩ G.neighborSet w = {a} :=
    Set.ext fun b ↦ ⟨fun hb ↦ Set.mem_singleton_iff.mpr (huniq b hb),
      fun hb ↦ Set.mem_singleton_iff.mp hb ▸ ha⟩
  simp [heq]

/-- If `u ∈ distExtGE G w 3`, then `G.neighborSet u` is disjoint from `G.neighborSet w`. -/
theorem disjoint_neighborSet_of_mem_distExtGE_three {w u : V} (hu : u ∈ distExtGE G w 3) :
    Disjoint (G.neighborSet u) (G.neighborSet w) := by
  rw [Set.disjoint_left]
  intro a hua hwa
  have hle2 : G.edist w u ≤ 2 := by
    calc G.edist w u
      _ ≤ G.edist w a + G.edist a u := G.edist_triangle
      _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr hwa, edist_eq_one_iff_adj.mpr hua.symm]
      _ = 2 := rfl
  have hge3 : (3 : ℕ∞) ≤ G.edist w u := hu
  exact absurd (hge3.trans hle2) (by decide)

/-- Every neighbor of `u ∈ distExtGE G w 3` lies in `distExtGE G w 2`. -/
theorem adj_mem_distExtGE_two_of_mem_distExtGE_three {w u v : V}
    (hu : u ∈ distExtGE G w 3) (huv : G.Adj u v) :
    v ∈ distExtGE G w 2 := by
  refine mem_distExtGE_two_iff.mpr ⟨?_, ?_⟩
  · rintro rfl
    have h1 : G.edist v u = 1 := edist_eq_one_iff_adj.mpr huv.symm
    have hge3 : (3 : ℕ∞) ≤ G.edist v u := hu
    rw [h1] at hge3
    exact absurd hge3 (by decide)
  · exact fun hwv ↦ Set.disjoint_left.mp (disjoint_neighborSet_of_mem_distExtGE_three hu) huv hwv

/-- For any locally finite simple graph `H`, pointwise neighborhood cardinality `d` is equivalent
to `H.IsRegularOfDegree d`. -/
theorem isRegularOfDegree_iff_ncard_neighborSet {α : Type*} {H : SimpleGraph α} [LocallyFinite H]
    {d : ℕ} : H.IsRegularOfDegree d ↔ ∀ x : α, (H.neighborSet x).ncard = d :=
  forall_congr' fun x ↦ by rw [H.ncard_neighborSet x]

/-- In a finite connected $\{C_3, C_4\}$-free graph of minimum degree at least `3`, if
`(distExtGE G w 3).Nonempty` or `G.induce (distSphere G w 2)` is not $2$-regular, then there
exists `a₃ ∈ distExtGE G w 2` with a neighbor in `distSphere G w 2` and at least three neighbors
in `distExtGE G w 2`. -/
theorem exists_mem_distExtGE_two_three_le_ncard [Finite V] {w : V}
    (hconn : G.Connected) (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    (hor : (distExtGE G w 3).Nonempty ∨
      ¬ ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2) :
    ∃ a₃ ∈ distExtGE G w 2,
      (G.neighborSet a₃ ∩ distSphere G w 2).Nonempty ∧
        3 ≤ (G.neighborSet a₃ ∩ distExtGE G w 2).ncard := by
  by_cases hne3 : (distExtGE G w 3).Nonempty
  · obtain ⟨z, hz⟩ := hne3
    have hdz : 3 ≤ G.dist w z := (mem_distExtGE_iff_dist hconn).mp hz
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w z
    have hplen : 3 ≤ p.length := by omega
    let a₂ := p.getVert 2
    let a₃ := p.getVert 3
    have ha₂_dist : G.dist w a₂ = 2 := by
      simpa [p.getVert_zero] using dist_getVert_of_length_eq_dist hp (Nat.zero_le 2) (by omega)
    have ha₃_dist : G.dist w a₃ = 3 := by
      simpa [p.getVert_zero] using dist_getVert_of_length_eq_dist hp (Nat.zero_le 3) hplen
    have ha₂_sp2 : a₂ ∈ distSphere G w 2 := (mem_distSphere_iff_dist hconn).mpr ha₂_dist
    have ha₃_ge3 : a₃ ∈ distExtGE G w 3 :=
      (mem_distExtGE_iff_dist hconn).mpr (by omega)
    have ha₃_ge2 : a₃ ∈ distExtGE G w 2 :=
      (mem_distExtGE_iff_dist hconn).mpr (by omega)
    have hadj23 : G.Adj a₂ a₃ := p.adj_getVert_succ (i := 2) (by omega)
    have hsub : G.neighborSet a₃ ⊆ distExtGE G w 2 :=
      fun v hv ↦ adj_mem_distExtGE_two_of_mem_distExtGE_three ha₃_ge3 hv
    refine ⟨a₃, ha₃_ge2, ⟨a₂, hadj23.symm, ha₂_sp2⟩, ?_⟩
    rw [Set.inter_eq_self_of_subset_left hsub]
    exact hdeg a₃
  · have hnreg := hor.resolve_left hne3
    have heq_sp2 : distExtGE G w 2 = distSphere G w 2 := by
      ext v
      refine ⟨fun hv ↦ ?_, fun hv ↦ distSphere_subset_distExtGE le_rfl hv⟩
      have hd2 : 2 ≤ G.dist w v := (mem_distExtGE_iff_dist hconn).mp hv
      have hlt3 : ¬ 3 ≤ G.dist w v := fun hd3 ↦
        hne3 ⟨v, (mem_distExtGE_iff_dist hconn).mpr hd3⟩
      exact (mem_distSphere_iff_dist hconn).mpr (by omega)
    have hncard_ind : ∀ u : distSphere G w 2,
        ((G.induce (distSphere G w 2)).neighborSet u).ncard =
          (G.neighborSet u.1 ∩ distSphere G w 2).ncard := by
      intro u
      have himg : Subtype.val '' (G.induce (distSphere G w 2)).neighborSet u =
          G.neighborSet u.1 ∩ distSphere G w 2 := by
        ext v
        simp only [Set.mem_image, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right, Set.mem_inter_iff]
        exact ⟨fun ⟨hv, hadj⟩ ↦ ⟨hadj, hv⟩, fun ⟨hadj, hv⟩ ↦ ⟨hv, hadj⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hge2 : ∀ u : distSphere G w 2, 2 ≤ (G.neighborSet u.1 ∩ distSphere G w 2).ncard := by
      intro u
      have huw : u.1 ≠ w ∧ ¬ G.Adj w u.1 := by
        obtain ⟨h1, h2, _⟩ := mem_distSphere_two_iff.mp u.2; exact ⟨h1, h2⟩
      have hpart : G.neighborSet u.1 =
          (G.neighborSet u.1 ∩ G.neighborSet w) ∪ (G.neighborSet u.1 ∩ distSphere G w 2) := by
        ext v
        simp only [Set.mem_union, Set.mem_inter_iff, mem_neighborSet]
        refine ⟨fun huv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases hwv : G.Adj w v
        · exact Or.inl ⟨huv, hwv⟩
        · have hv_ne_w : v ≠ w := fun h ↦ huw.2 (h ▸ huv.symm)
          have hv_ge2 : v ∈ distExtGE G w 2 := mem_distExtGE_two_iff.mpr ⟨hv_ne_w, hwv⟩
          exact Or.inr ⟨huv, heq_sp2 ▸ hv_ge2⟩
      have hdisj : Disjoint (G.neighborSet u.1 ∩ G.neighborSet w)
          (G.neighborSet u.1 ∩ distSphere G w 2) := by
        rw [Set.disjoint_left]
        intro v hv1 hv2
        exact (mem_distSphere_two_iff.mp hv2.2).2.1 hv1.2
      have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [← hpart, ncard_neighborSet_inter_eq_one_of_mem_distSphere_two hG u.2] at hsum
      have h3 := hdeg u.1
      omega
    have hex_ne2 : ∃ u : distSphere G w 2,
        ((G.induce (distSphere G w 2)).neighborSet u).ncard ≠ 2 := by
      by_contra! hall; exact hnreg hall
    obtain ⟨u, hu_ne2⟩ := hex_ne2
    rw [hncard_ind u] at hu_ne2
    have hu_ge2 := hge2 u
    have hu_ge3 : 3 ≤ (G.neighborSet u.1 ∩ distSphere G w 2).ncard := by omega
    have hnonempty : (G.neighborSet u.1 ∩ distSphere G w 2).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    exact ⟨u.1, heq_sp2.symm ▸ u.2, hnonempty, heq_sp2.symm ▸ hu_ge3⟩

/-- Every finite connected simple graph in which every vertex has exactly two neighbors admits a
bijective cyclic vertex enumeration starting at any prescribed vertex `x₀`. -/
theorem exists_cycle_enum_of_connected_ncard_neighborSet_eq_two {α : Type*} [Finite α]
    {H : SimpleGraph α} (hconn : H.Connected)
    (hreg : ∀ x : α, (H.neighborSet x).ncard = 2) (x₀ : α) :
    ∃ (l : ℕ) (hl : 3 ≤ l) (b : Fin l → α),
      l = Nat.card α ∧
      Function.Bijective b ∧
      b ⟨0, by omega⟩ = x₀ ∧
      ∀ i j : Fin l, H.Adj (b i) (b j) ↔ (i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1 := by
  classical
  obtain ⟨x₁, hx01⟩ : (H.neighborSet x₀).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hreg x₀]; decide)
  have hex_next : ∀ (u v : α), H.Adj u v → ∃ w : α, H.Adj v w ∧ w ≠ u :=
    fun u v _ ↦ exists_adj_ne_of_two_le_ncard (by rw [hreg v]) u
  let nextVert : (u v : α) → H.Adj u v → α := fun u v h ↦ (hex_next u v h).choose
  have hnext_adj : ∀ u v h, H.Adj v (nextVert u v h) :=
    fun u v h ↦ (hex_next u v h).choose_spec.1
  have hnext_ne : ∀ u v h, nextVert u v h ≠ u :=
    fun u v h ↦ (hex_next u v h).choose_spec.2
  have hadj_or : ∀ {u v z : α} (h : H.Adj u v), H.Adj v z → z = u ∨ z = nextVert u v h := by
    intro u v z h hvz
    by_contra! hne
    have hsub : ({u, nextVert u v h, z} : Set α) ⊆ H.neighborSet v := by
      rintro t (rfl | rfl | rfl)
      exacts [h.symm, hnext_adj u v h, hvz]
    have hcard3 : ({u, nextVert u v h, z} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · exact Set.notMem_singleton_iff.mpr hne.2.symm
      · simp [(hnext_ne u v h).symm, hne.1.symm]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hcard3, hreg v] at hle
    omega
  let seq : ℕ → {p : α × α // H.Adj p.1 p.2} :=
    Nat.rec ⟨(x₀, x₁), hx01⟩ fun _ s ↦ ⟨(s.1.2, nextVert s.1.1 s.1.2 s.2), hnext_adj _ _ s.2⟩
  let f : ℕ → α := fun n ↦ (seq n).1.1
  have hf_snd : ∀ n : ℕ, (seq n).1.2 = f (n + 1) := fun _ ↦ rfl
  have hf_adj : ∀ n : ℕ, H.Adj (f n) (f (n + 1)) := fun n ↦ by simpa [f, hf_snd] using (seq n).2
  have hf_step_ne : ∀ n : ℕ, f (n + 2) ≠ f n := fun n ↦ hnext_ne _ _ (seq n).2
  have hf_adj_or : ∀ n : ℕ, ∀ z : α, H.Adj (f (n + 1)) z → z = f n ∨ z = f (n + 2) :=
    fun n z hz ↦ hadj_or (seq n).2 hz
  have hseq_succ_inj : ∀ {m n : ℕ}, seq (m + 1) = seq (n + 1) → seq m = seq n := by
    intro m n heq
    have h1 : f (m + 1) = f (n + 1) := congrArg (fun s ↦ s.1.1) heq
    have h2 : f (m + 2) = f (n + 2) := congrArg (fun s ↦ s.1.2) heq
    have hadj_m : H.Adj (f (n + 1)) (f m) := h1 ▸ (hf_adj m).symm
    have hmn : f m = f n := (hf_adj_or n (f m) hadj_m).resolve_right
      fun hm2 ↦ hf_step_ne m (h2.trans hm2.symm)
    exact Subtype.ext (Prod.ext hmn (by simpa [hf_snd] using h1))
  have hseq_cancel : ∀ m d : ℕ, seq m = seq (m + d) → seq 0 = seq d := by
    intro m
    induction m with
    | zero => intro d h; simpa using h
    | succ m ih =>
      intro d h
      exact ih d (hseq_succ_inj (by simpa [Nat.succ_add] using h))
  have hex_ret : ∃ p : ℕ, 0 < p ∧ f p = x₀ := by
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h0 := hseq_cancel m (n - m) (by rw [Nat.add_sub_cancel' hlt.le]; exact heq)
      exact ⟨n - m, Nat.sub_pos_of_lt hlt, (congrArg (fun s ↦ s.1.1) h0).symm⟩
    · have h0 := hseq_cancel n (m - n) (by rw [Nat.add_sub_cancel' hgt.le]; exact heq.symm)
      exact ⟨m - n, Nat.sub_pos_of_lt hgt, (congrArg (fun s ↦ s.1.1) h0).symm⟩
  let l := Nat.find hex_ret
  have hl_spec : 0 < l ∧ f l = x₀ := Nat.find_spec hex_ret
  have hl_min : ∀ p < l, 0 < p → f p ≠ x₀ :=
    fun p hp hpos heq ↦ Nat.find_min hex_ret hp ⟨hpos, heq⟩
  have hl3 : 3 ≤ l := by
    have hne1 : l ≠ 1 := fun h1 ↦ hx01.ne.symm (show x₁ = x₀ by
      change f 1 = x₀; rw [← h1]; exact hl_spec.2)
    have hne2 : l ≠ 2 := fun h2 ↦ hf_step_ne 0 (show f 2 = f 0 by
      change f 2 = x₀; rw [← h2]; exact hl_spec.2)
    omega
  have hf_inj_lt : ∀ j < l, ∀ i < j, f i ≠ f j := by
    intro j
    refine Nat.strongRecOn j fun j ih hj i hij heq ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · exact hl_min j hj (by omega) heq.symm
    rcases eq_or_ne j (i + 1) with rfl | hj1
    · exact (hf_adj i).ne heq
    rcases eq_or_ne j (i + 2) with rfl | hj2
    · exact hf_step_ne i heq.symm
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hadj_j' : H.Adj (f (i' + 1)) (f j') := heq ▸ (hf_adj j').symm
    rcases hf_adj_or i' (f j') hadj_j' with h1 | h2
    · exact ih j' (by omega) (by omega) i' (by omega) h1.symm
    · exact ih j' (by omega) (by omega) (i' + 2) (by omega) h2.symm
  let b : Fin l → α := fun i ↦ f i.1
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (hf_inj_lt j.1 j.2 i.1 hlt hij)
    · exact Fin.ext heq
    · exact False.elim (hf_inj_lt i.1 i.2 j.1 hgt hij.symm)
  have hb_adj_succ : ∀ i : Fin l, H.Adj (b i) (b ⟨(i.1 + 1) % l, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hi : i.1 + 1 < l
    · simp only [b, Nat.mod_eq_of_lt hi]
      exact hf_adj i.1
    · have hi_pred : i.1 = l - 1 := by omega
      have hmod0 : (i.1 + 1) % l = 0 := by rw [show i.1 + 1 = l by omega, Nat.mod_self]
      change H.Adj (f i.1) (f ((i.1 + 1) % l))
      rw [hmod0, hi_pred]
      have hadj_end := hf_adj (l - 1)
      rwa [show l - 1 + 1 = l by omega, hl_spec.2] at hadj_end
  have hprev_succ : ∀ i : Fin l, ((i.1 + l - 1) % l + 1) % l = i.1 := by
    intro i
    have h1 : i.1 + l - 1 + 1 = i.1 + l := by omega
    calc ((i.1 + l - 1) % l + 1) % l
      _ = (i.1 + l - 1 + 1) % l := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.1 + l) % l := by rw [h1]
      _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hb_nset : ∀ i : Fin l, H.neighborSet (b i) =
      {b ⟨(i.1 + l - 1) % l, Nat.mod_lt _ (by omega)⟩,
        b ⟨(i.1 + 1) % l, Nat.mod_lt _ (by omega)⟩} := by
    intro i
    let i_prev : Fin l := ⟨(i.1 + l - 1) % l, Nat.mod_lt _ (by omega)⟩
    let i_next : Fin l := ⟨(i.1 + 1) % l, Nat.mod_lt _ (by omega)⟩
    have hadj_prev : H.Adj (b i) (b i_prev) := by
      have h := hb_adj_succ i_prev
      have heq : (⟨(i_prev.1 + 1) % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = i :=
        Fin.ext (hprev_succ i)
      rw [heq] at h
      exact h.symm
    have hne_idx : i_prev ≠ i_next := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i_prev, i_next] at hv
      by_cases hi0 : i.1 = 0
      · simp [hi0, Nat.mod_eq_of_lt (by omega : l - 1 < l),
          Nat.mod_eq_of_lt (by omega : 1 < l)] at hv
        omega
      · have hp : (i.1 + l - 1) % l = i.1 - 1 := by
          have : i.1 + l - 1 = (i.1 - 1) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hp] at hv
        by_cases hi1 : i.1 + 1 < l
        · rw [Nat.mod_eq_of_lt hi1] at hv; omega
        · have : i.1 + 1 = l := by omega
          rw [this, Nat.mod_self] at hv; omega
    have hsub : ({b i_prev, b i_next} : Set α) ⊆ H.neighborSet (b i) := by
      rintro z (rfl | rfl)
      exacts [hadj_prev, hb_adj_succ i]
    have hpair : ({b i_prev, b i_next} : Set α).ncard = 2 :=
      Set.ncard_pair (hb_inj.ne hne_idx)
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hpair, hreg (b i)]) (Set.toFinite _)).symm
  have hwalk_mem : ∀ {u z : α}, H.Walk u z → u ∈ Set.range b → z ∈ Set.range b := by
    intro u z q
    induction q with
    | nil => exact id
    | @cons u v z huv _ ih =>
      rintro ⟨k, rfl⟩
      rw [← mem_neighborSet, hb_nset k] at huv
      rcases huv with rfl | rfl <;> exact ih ⟨_, rfl⟩
  have hb_surj : Function.Surjective b := fun y ↦
    hwalk_mem (hconn x₀ y).some ⟨⟨0, by omega⟩, rfl⟩
  have hb_bij : Function.Bijective b := ⟨hb_inj, hb_surj⟩
  have hl_card : l = Nat.card α := by
    simpa using Nat.card_congr (Equiv.ofBijective b hb_bij)
  refine ⟨l, hl3, b, hl_card, hb_bij, rfl, fun i j ↦ ?_⟩
  rw [← mem_neighborSet, hb_nset i, Set.mem_insert_iff, Set.mem_singleton_iff,
    hb_inj.eq_iff, hb_inj.eq_iff, Fin.ext_iff, Fin.ext_iff]
  dsimp only
  constructor
  · rintro (hprev | hnext)
    · right
      rw [hprev]
      exact hprev_succ i
    · left; exact hnext.symm
  · rintro (hnext | hprev)
    · right; exact hnext.symm
    · left
      have h1 := congrArg (fun t ↦ (t + l - 1) % l) hprev
      have h2 : ((j.1 + 1) % l + l - 1) % l = j.1 := by
        have : (j.1 + 1) % l + l - 1 = (j.1 + 1) % l + (l - 1) := by omega
        rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.1 + 1 + (l - 1) = j.1 + l := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      rw [h2] at h1
      exact h1

/-- An injective cyclic enumeration `b : Fin l → α` (`3 ≤ l`) with cyclic adjacency induces a
graph isomorphism `cycleGraph l ≃g H` when `b` is bijective. -/
noncomputable def cycleGraphIsoOfBijective {α : Type*} {H : SimpleGraph α} {l : ℕ} (hl : 3 ≤ l)
    {b : Fin l → α} (hb : Function.Bijective b)
    (hadj : ∀ i j : Fin l, H.Adj (b i) (b j) ↔ (i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1) :
    cycleGraph l ≃g H where
  toEquiv := Equiv.ofBijective b hb
  map_rel_iff' := by
    intro i j
    change H.Adj (b i) (b j) ↔ (cycleGraph l).Adj i j
    let _ : NeZero l := ⟨by omega⟩
    rw [hadj i j, cycleGraph_adj']
    have hmod : ∀ u v : Fin l, (v - u).val = 1 ↔ (u.1 + 1) % l = v.1 := by
      intro u v
      have h1 : (1 : Fin l).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [← h1, ← Fin.ext_iff, sub_eq_iff_eq_add', eq_comm, Fin.ext_iff, Fin.val_add, h1]
    rw [hmod j i, hmod i j, or_comm]

/-- Distinct connected components of `G.induce (distSphere G w 2)` have no `G`-edges between their
supports. -/
theorem disjointAdj_supp_connectedComponent_distSphere_two {w : V}
    {C D : (G.induce (distSphere G w 2)).ConnectedComponent} (hne : C ≠ D) :
    DisjointAdj G (Subtype.val '' (C.supp : Set (distSphere G w 2)))
      (Subtype.val '' (D.supp : Set (distSphere G w 2))) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  have hadj : (G.induce (distSphere G w 2)).Adj u v := huv
  exact hne (ConnectedComponent.eq_of_common_vertex (C.mem_supp_of_adj_mem_supp hu hadj) hv)

/-- When `G.induce (distSphere G w 2)` is $2$-regular in a finite $\{C_3, C_4\}$-free graph `G`,
every connected component `C` of `G.induce (distSphere G w 2)` has cardinality `l ≥ 5`, is
isomorphic to `cycleGraph l`, and for any chosen vertex `x₀ ∈ C.supp` admits an injective cyclic
enumeration `b : Fin l → V` starting at `x₀.1` with range `Subtype.val '' C.supp` and cyclic
`G`-adjacency. -/
theorem exists_cycle_enum_of_distSphere_two_component [Finite V] {w : V}
    (hG : IsC3C4Free G)
    (hreg : ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2)
    (C : (G.induce (distSphere G w 2)).ConnectedComponent)
    (x₀ : distSphere G w 2) (hx₀ : x₀ ∈ C.supp) :
    ∃ (l : ℕ) (hl : 5 ≤ l) (b : Fin l → V),
      l = C.supp.ncard ∧
      Nonempty (cycleGraph l ≃g C.toSimpleGraph) ∧
      Function.Injective b ∧
      Set.range b = Subtype.val '' (C.supp : Set (distSphere G w 2)) ∧
      b ⟨0, by omega⟩ = x₀.1 ∧
      ∀ i j : Fin l, G.Adj (b i) (b j) ↔ (i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1 := by
  have hC_reg : ∀ x : C, (C.toSimpleGraph.neighborSet x).ncard = 2 := by
    intro x
    have himg : Subtype.val '' C.toSimpleGraph.neighborSet x =
        (G.induce (distSphere G w 2)).neighborSet x.1 := by
      ext y
      simp only [Set.mem_image, mem_neighborSet, ConnectedComponent.toSimpleGraph, comap_adj,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨C.mem_supp_of_adj_mem_supp x.2 h, h⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hreg x.1
  obtain ⟨l, hl3, b₀, hl_card, hb₀_bij, hb₀_0, hb₀_adj⟩ :=
    exists_cycle_enum_of_connected_ncard_neighborSet_eq_two C.connected_toSimpleGraph hC_reg
      ⟨x₀, hx₀⟩
  let e : cycleGraph l ≃g C.toSimpleGraph := cycleGraphIsoOfBijective hl3 hb₀_bij hb₀_adj
  have hC_free : IsC3C4Free C.toSimpleGraph :=
    (hG.induce (distSphere G w 2)).induce C.supp
  have hcyc_free : IsC3C4Free (cycleGraph l) := (isC3C4Free_iff_of_iso e).mpr hC_free
  have hl5 : 5 ≤ l := by
    have hne3 : l ≠ 3 := fun h3 ↦ (h3 ▸ hcyc_free).1 IsIndContained.rfl
    have hne4 : l ≠ 4 := fun h4 ↦ (h4 ▸ hcyc_free).2 IsIndContained.rfl
    omega
  let b : Fin l → V := fun i ↦ (b₀ i).1.1
  have hb_inj : Function.Injective b :=
    Subtype.val_injective.comp (Subtype.val_injective.comp hb₀_bij.1)
  have hb_range : Set.range b = Subtype.val '' (C.supp : Set (distSphere G w 2)) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(b₀ i).1.1, (b₀ i).1.2, (b₀ i).2, rfl⟩
    · rintro ⟨u, hu2, huC, rfl⟩
      obtain ⟨i, hi⟩ := hb₀_bij.2 ⟨⟨u, hu2⟩, huC⟩
      exact ⟨i, congrArg (fun z : C ↦ z.1.1) hi⟩
  refine ⟨l, hl5, b, ?_, ⟨e⟩, hb_inj, hb_range, congrArg (fun z : C ↦ z.1.1) hb₀_0, fun i j ↦ ?_⟩
  · rw [hl_card, ConnectedComponent.ncard_supp]
  · exact hb₀_adj i j

private lemma mod_add_eq_self_zero {l a c : ℕ} (hl : 0 < l) (hc : c < l)
    (heq : (a + c) % l = a % l) : c = 0 := by
  have h1 : (a % l + c) % l = a % l := by rwa [Nat.mod_add_mod]
  by_cases hlt : a % l + c < l
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have hlt2 : a % l + c - l < l := by
      have := Nat.mod_lt a hl; omega
    have h2 : (a % l + c) % l = a % l + c - l := by
      conv_lhs => rw [show a % l + c = (a % l + c - l) + l by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [h2] at h1; omega

/-- Any `m` consecutive vertices (`m + 1 ≤ l`) along a cycle of length `l` form an induced
`m`-path. -/
theorem isInducedPathSeq_of_cycle {m l : ℕ} (hml : m + 1 ≤ l) {b : Fin l → V}
    (hb_inj : Function.Injective b)
    (hadj : ∀ i j : Fin l, G.Adj (b i) (b j) ↔ (i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1)
    (s : ℕ) :
    IsInducedPathSeq G (fun k : Fin m ↦ b ⟨(s + k.1) % l, Nat.mod_lt _ (by omega)⟩) := by
  let idx : Fin m → Fin l := fun k ↦ ⟨(s + k.1) % l, Nat.mod_lt _ (by omega)⟩
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have hv := congrArg Fin.val hij
    dsimp [idx] at hv
    rcases le_total i.1 j.1 with hle | hle
    · have hd := mod_add_eq_self_zero (l := l) (a := s + i.1) (c := j.1 - i.1) (by omega)
        (by omega) (by rw [show s + i.1 + (j.1 - i.1) = s + j.1 by omega]; exact hv.symm)
      exact Fin.ext (by omega)
    · have hd := mod_add_eq_self_zero (l := l) (a := s + j.1) (c := i.1 - j.1) (by omega)
        (by omega) (by rw [show s + j.1 + (i.1 - j.1) = s + i.1 by omega]; exact hv)
      exact Fin.ext (by omega)
  refine ⟨hb_inj.comp hidx_inj, fun i j ↦ ?_⟩
  change G.Adj (b (idx i)) (b (idx j)) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  rw [hadj (idx i) (idx j)]
  have hstep : ∀ u : Fin m, ((idx u).1 + 1) % l = (s + (u.1 + 1)) % l := by
    intro u
    dsimp [idx]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [hstep i, hstep j]
  constructor
  · rintro (h1 | h1)
    · left
      rcases le_total (i.1 + 1) j.1 with hle | hle
      · have hd := mod_add_eq_self_zero (l := l) (a := s + (i.1 + 1)) (c := j.1 - (i.1 + 1))
          (by omega) (by omega)
          (by rw [show s + (i.1 + 1) + (j.1 - (i.1 + 1)) = s + j.1 by omega]; exact h1.symm)
        omega
      · have hd := mod_add_eq_self_zero (l := l) (a := s + j.1) (c := i.1 + 1 - j.1)
          (by omega) (by omega)
          (by rw [show s + j.1 + (i.1 + 1 - j.1) = s + (i.1 + 1) by omega]; exact h1)
        omega
    · right
      rcases le_total (j.1 + 1) i.1 with hle | hle
      · have hd := mod_add_eq_self_zero (l := l) (a := s + (j.1 + 1)) (c := i.1 - (j.1 + 1))
          (by omega) (by omega)
          (by rw [show s + (j.1 + 1) + (i.1 - (j.1 + 1)) = s + i.1 by omega]; exact h1.symm)
        omega
      · have hd := mod_add_eq_self_zero (l := l) (a := s + i.1) (c := j.1 + 1 - i.1)
          (by omega) (by omega)
          (by rw [show s + i.1 + (j.1 + 1 - i.1) = s + (j.1 + 1) by omega]; exact h1)
        omega
  · rintro (h1 | h1)
    · left; rw [h1]
    · right; rw [h1]

end SecondNeighborhoodAndCycles

end Papers.arxiv_2404_10996
