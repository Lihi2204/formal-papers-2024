module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Zijian Deng, "A simple proof of
   the existence of complete bipartite graph immersion in graphs with independence number two",
   arXiv:2412.04522, https://arxiv.org/abs/2412.04522. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.GraphImmersion.Basic
public import PaperLib.Combinatorics.GraphImmersion.Biclique
public import PaperLib.Combinatorics.GraphImmersion.Clique
public import PaperLib.Combinatorics.GraphImmersion.Conjectures
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Section 1: Edge-Lift Immersions, Order Incomparability, and Conjecture Lattice

Formalizes the Section 1 definitions and preliminary results of Rong Chen and Zijian Deng,
*"A simple proof of the existence of complete bipartite graph immersion in graphs with independence
number two"* (`arXiv:2412.04522`):

1. **Edge-lift immersion equivalence (`Abu-Khzam–Langston`)**:
   - `IsEdgeLiftStep`, `IsLiftOrDeleteSeq`, and `IsEdgeLiftImmersion` defining $G \succeq_i H$ via
     finite sequences of edge lifts and vertex/edge deletions;
   - `isEdgeLiftImmersion_imp_hasImmersion`, `hasImmersion_imp_isEdgeLiftImmersion`, and
     `isEdgeLiftImmersion_iff_hasImmersion` proving equivalence with edge-disjoint path-system
     immersions (`SimpleGraph.HasImmersion`) for finite pattern graphs.
2. **Topological minors and minor vs immersion incomparability**:
   - `isTopologicalMinor_imp_hasImmersion` (topological minors yield immersions);
   - `SimpleGraph.doubleStar 2 2` ($S_{2,2}$) vs $K_{1,4}$
     (`isMinor_completeBipartiteGraph_one_four_doubleStar`,
     `not_hasImmersion_completeBipartiteGraph_one_four_doubleStar`);
   - `SimpleGraph.completeEquipartiteGraph 3 2` ($K_{2,2,2}$) vs $K_5$
     (`hasStrongImmersion_top_five_completeEquipartiteGraph`,
     `not_isMinor_top_five_completeEquipartiteGraph`);
   - `minor_and_immersion_incomparable` showing neither graph order implies the other.
3. **Conjecture equivalence and $\ell = 1$ edge-lift split-biclique verification**:
   - `conjecture1_3_le_two_iff_vergaraNConjecture` (equivalence of the $\alpha(G) \le 2$ and
     $\alpha(G) = 2$ forms of Vergara's $n$-conjecture) and `vergara_chi_le_two_iff_n_le_two`;
   - `isEdgeLiftImmersion_splitBiclique_one_sub_one` verifying the $\ell = 1$ case of the
     split-biclique immersion conjecture in the edge-lift sense.

Closed neighborhoods $N_G[a]$, completeness between subsets, anti-completeness between subsets,
the Woodall–Seymour conjecture, the Lescure–Meyniel / Abu-Khzam–Langston conjectures, Vergara's
conjectures and equivalence, Quiroz's $C_4$-free theorem, the split-biclique conjecture, and the
witness families `doubleStar` / `completeEquipartiteGraph` are reused directly from
`PaperLib.Combinatorics.Domination.Basic`,
`PaperLib.Combinatorics.SimpleGraph.VertexCritical`,
`PaperLib.Combinatorics.Caterpillar.Basic`,
`PaperLib.Combinatorics.GraphImmersion.{Basic,Clique,Conjectures,Biclique}`, and Mathlib.

## Main declarations

* `Papers.arxiv_2412_04522.IsEdgeLiftStep`, `Papers.arxiv_2412_04522.IsLiftOrDeleteSeq`,
  `Papers.arxiv_2412_04522.IsEdgeLiftImmersion`,
  `Papers.arxiv_2412_04522.isEdgeLiftImmersion_iff_hasImmersion`.
* `Papers.arxiv_2412_04522.isTopologicalMinor_imp_hasImmersion`,
  `Papers.arxiv_2412_04522.isMinor_completeBipartiteGraph_one_four_doubleStar`,
  `Papers.arxiv_2412_04522.not_hasImmersion_completeBipartiteGraph_one_four_doubleStar`,
  `Papers.arxiv_2412_04522.hasStrongImmersion_top_five_completeEquipartiteGraph`,
  `Papers.arxiv_2412_04522.not_isMinor_top_five_completeEquipartiteGraph`,
  `Papers.arxiv_2412_04522.minor_and_immersion_incomparable`.
* `Papers.arxiv_2412_04522.conjecture1_3_le_two_iff_vergaraNConjecture`,
  `Papers.arxiv_2412_04522.vergara_chi_le_two_iff_n_le_two`,
  `Papers.arxiv_2412_04522.isEdgeLiftImmersion_splitBiclique_one_sub_one`.

## Source correspondence

Corresponds to `main.tex`, Section 1:
* Lines 112–119 (`Abu-Khzam–Langston` equivalence) — `IsEdgeLiftStep`, `IsLiftOrDeleteSeq`,
  `IsEdgeLiftImmersion`, `isEdgeLiftImmersion_iff_hasImmersion`.
* Line 123 (topological minors and incomparability) — `isTopologicalMinor_imp_hasImmersion`,
  `minor_and_immersion_incomparable`.
* Lines 145–150 (`Conjecture \ref{conj3}` and Vergara's equivalence) —
  `conjecture1_3_le_two_iff_vergaraNConjecture`, `vergara_chi_le_two_iff_n_le_two`.
* Lines 170–171 ($\ell = 1$ split-biclique immersion) —
  `isEdgeLiftImmersion_splitBiclique_one_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04522

open SimpleGraph

/-! ### 1. Edge-Lift Immersion and Path-System Equivalence -/

section EdgeLiftImmersion

variable {V W : Type*}

/-- An **edge lift** in `G` on `V`: replacing two incident edges `s(u, v)` and `s(v, w)` (with
`u ≠ w` and `¬ G.Adj u w`) by the non-edge `s(u, w)`. -/
def IsEdgeLiftStep (G G' : SimpleGraph V) : Prop :=
  ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ ¬ G.Adj u w ∧
    ∀ x y : V, G'.Adj x y ↔
      (s(x, y) = s(u, w)) ∨ (G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w))

lemma isEdgeLiftStep_def (G G' : SimpleGraph V) :
    IsEdgeLiftStep G G' =
      (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ ¬ G.Adj u w ∧
        ∀ x y : V, G'.Adj x y ↔
          (s(x, y) = s(u, w)) ∨ (G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w))) := rfl

@[grind =]
lemma isEdgeLiftStep_iff (G G' : SimpleGraph V) :
    IsEdgeLiftStep G G' ↔
      ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ ¬ G.Adj u w ∧
        ∀ x y : V, G'.Adj x y ↔
          (s(x, y) = s(u, w)) ∨ (G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w)) := Iff.rfl

/-- A finite sequence of edge lifts and edge deletions inside `V`, forming the reflexive–transitive
closure of single edge lifts and single edge deletions on the same vertex type `V`. -/
inductive IsLiftOrDeleteSeq : SimpleGraph V → SimpleGraph V → Prop
  | refl (G : SimpleGraph V) : IsLiftOrDeleteSeq G G
  | lift {G G' G'' : SimpleGraph V} :
      IsEdgeLiftStep G G' → IsLiftOrDeleteSeq G' G'' → IsLiftOrDeleteSeq G G''
  | deleteEdge {G G' G'' : SimpleGraph V} (u v : V) :
      (∀ x y : V, G'.Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v)) →
      IsLiftOrDeleteSeq G' G'' → IsLiftOrDeleteSeq G G''

/-- **Edge-lift immersion order** $G \succeq_i^{\mathrm{lift}} H$: there exists an injective map
`f : W → V` and a sequence of edge lifts and edge deletions from `G` to a graph `G'` containing the
pushed-forward pattern edges (`∀ ⦃u v : W⦄, H.Adj u v → G'.Adj (f u) (f v)`). -/
def IsEdgeLiftImmersion (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : W → V) (G' : SimpleGraph V),
    Function.Injective f ∧ IsLiftOrDeleteSeq G G' ∧ ∀ ⦃u v : W⦄, H.Adj u v → G'.Adj (f u) (f v)

lemma isEdgeLiftImmersion_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEdgeLiftImmersion G H =
      (∃ (f : W → V) (G' : SimpleGraph V),
        Function.Injective f ∧ IsLiftOrDeleteSeq G G' ∧
          ∀ ⦃u v : W⦄, H.Adj u v → G'.Adj (f u) (f v)) := rfl

@[simp, grind =]
lemma isEdgeLiftImmersion_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEdgeLiftImmersion G H ↔
      ∃ (f : W → V) (G' : SimpleGraph V),
        Function.Injective f ∧ IsLiftOrDeleteSeq G G' ∧
          ∀ ⦃u v : W⦄, H.Adj u v → G'.Adj (f u) (f v) := Iff.rfl

/-- Composition of lift/delete sequences. -/
theorem IsLiftOrDeleteSeq.trans {G₁ G₂ G₃ : SimpleGraph V}
    (h₁ : IsLiftOrDeleteSeq G₁ G₂) (h₂ : IsLiftOrDeleteSeq G₂ G₃) :
    IsLiftOrDeleteSeq G₁ G₃ := by
  induction h₁ with
  | refl => exact h₂
  | lift hstep _ ih => exact .lift hstep (ih h₂)
  | deleteEdge u v hdel _ ih => exact .deleteEdge u v hdel (ih h₂)

private noncomputable def expandEdgeWalk {V : Type*} {G G' : SimpleGraph V}
    (convertEdge : ∀ ⦃a b : V⦄, G'.Adj a b → G.Walk a b) :
    ∀ {x y : V}, G'.Walk x y → G.Walk x y
  | _, _, .nil => .nil
  | _, _, .cons h q => (convertEdge h).append (expandEdgeWalk convertEdge q)

private lemma expandEdgeWalk_edges_subset {V : Type*} {G G' : SimpleGraph V}
    (convertEdge : ∀ ⦃a b : V⦄, G'.Adj a b → G.Walk a b) {u v w : V}
    (hconv : ∀ {a b : V} (hab : G'.Adj a b) {e : Sym2 V},
      e ∈ (convertEdge hab).edges →
      (e = s(a, b) ∧ e ≠ s(u, v) ∧ e ≠ s(v, w)) ∨
        (s(a, b) = s(u, w) ∧ (e = s(u, v) ∨ e = s(v, w)))) :
    ∀ {x y : V} (q : G'.Walk x y) {e : Sym2 V},
      e ∈ (expandEdgeWalk convertEdge q).edges →
      (e ∈ q.edges ∧ e ≠ s(u, v) ∧ e ≠ s(v, w)) ∨
        (s(u, w) ∈ q.edges ∧ (e = s(u, v) ∨ e = s(v, w))) := by
  intro x y q e he
  induction q with
  | nil => simp [expandEdgeWalk] at he
  | @cons a b c hab q ih =>
    simp only [expandEdgeWalk, Walk.edges_append, List.mem_append] at he
    rcases he with he | he
    · rcases hconv hab he with ⟨rfl, hne1, hne2⟩ | ⟨heq, huv_vw⟩
      · exact Or.inl ⟨by simp, hne1, hne2⟩
      · exact Or.inr ⟨by simp [heq], huv_vw⟩
    · rcases ih he with ⟨hq, hne1, hne2⟩ | ⟨hq, huv_vw⟩
      · exact Or.inl ⟨by simp [hq], hne1, hne2⟩
      · exact Or.inr ⟨by simp [hq], huv_vw⟩

private lemma sym2_eq_fst_eq {α : Type*} {x y a b : α}
    (h : s(x, y) = s(a, b)) (hx : x = a) (hne : a ≠ b) : y = b := by
  rw [Sym2.eq_iff] at h
  exact h.elim (fun h' ↦ h'.2) (fun h' ↦ (hne (hx ▸ h'.1)).elim)

private lemma sym2_eq_ne_pair {α : Type*} {x y a b : α}
    (h : s(x, y) = s(a, b)) (hx : x ≠ a) : x = b ∧ y = a := by
  rw [Sym2.eq_iff] at h
  exact h.elim (fun h' ↦ (hx h'.1).elim) (fun h' ↦ h')

private noncomputable def isEdgeLiftStep_convertEdge {G G' : SimpleGraph V}
    (u v w : V) (huv : G.Adj u v) (hvw : G.Adj v w) (huw_ne : u ≠ w)
    (hadj : ∀ x y : V, G'.Adj x y ↔
      (s(x, y) = s(u, w)) ∨ (G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w)))
    ⦃a b : V⦄ (hab : G'.Adj a b) : G.Walk a b := by
  classical
  let liftWalk : G.Walk u w := Walk.cons huv (Walk.cons hvw .nil)
  exact if h1 : s(a, b) = s(u, w) then
    if ha : a = u then ha ▸ (sym2_eq_fst_eq h1 ha huw_ne) ▸ liftWalk
    else
      let hba := sym2_eq_ne_pair h1 ha
      hba.1 ▸ hba.2 ▸ liftWalk.reverse
  else
    (((hadj a b).mp hab).resolve_left h1).1.toWalk

private lemma isEdgeLiftStep_convertEdge_edges {G G' : SimpleGraph V}
    (u v w : V) (huv : G.Adj u v) (hvw : G.Adj v w) (huw_ne : u ≠ w)
    (hadj : ∀ x y : V, G'.Adj x y ↔
      (s(x, y) = s(u, w)) ∨ (G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w)))
    {a b : V} (hab : G'.Adj a b) {e : Sym2 V}
    (he : e ∈ (isEdgeLiftStep_convertEdge u v w huv hvw huw_ne hadj hab).edges) :
    (e = s(a, b) ∧ e ≠ s(u, v) ∧ e ≠ s(v, w)) ∨
      (s(a, b) = s(u, w) ∧ (e = s(u, v) ∨ e = s(v, w))) := by
  classical
  dsimp only [isEdgeLiftStep_convertEdge] at he
  split_ifs at he with h1 ha
  · have hb : b = w := sym2_eq_fst_eq h1 ha huw_ne
    subst ha; subst hb
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    exact Or.inr ⟨rfl, he⟩
  · obtain ⟨ha', hb⟩ := sym2_eq_ne_pair h1 ha
    subst ha'; subst hb
    rw [Walk.edges_reverse, List.mem_reverse] at he
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    exact Or.inr ⟨Sym2.eq_swap, he⟩
  · simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    obtain ⟨_, hne1, hne2⟩ := ((hadj a b).mp hab).resolve_left h1
    exact Or.inl ⟨he, he ▸ hne1, he ▸ hne2⟩

private lemma isEdgeLiftStep_preserve_hasImmersion {G G' : SimpleGraph V}
    {H : SimpleGraph W} (hlift : IsEdgeLiftStep G G') (himm : G'.HasImmersion H) :
    G.HasImmersion H := by
  classical
  rcases himm with ⟨f, hinj, P, _, _, hdisj⟩
  rcases hlift with ⟨u, v, w, huv, hvw, huw_ne, _, hadj⟩
  let conv : ⦃a b : V⦄ → G'.Adj a b → G.Walk a b :=
    isEdgeLiftStep_convertEdge u v w huv hvw huw_ne hadj
  let P' : ∀ ⦃a b : W⦄, H.Adj a b → G.Walk (f a) (f b) := fun a b h ↦
    (expandEdgeWalk conv (P h)).toPath
  refine ⟨f, IsImmersion.of_unsymmetrized hinj P'
    (fun _ _ h ↦ (expandEdgeWalk conv (P h)).toPath.2) ?_⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
  have hconv : ∀ {a b : V} (hab : G'.Adj a b) {e : Sym2 V},
      e ∈ (conv hab).edges →
      (e = s(a, b) ∧ e ≠ s(u, v) ∧ e ≠ s(v, w)) ∨
        (s(a, b) = s(u, w) ∧ (e = s(u, v) ∨ e = s(v, w))) := fun {a b} hab {e} he ↦
    isEdgeLiftStep_convertEdge_edges u v w huv hvw huw_ne hadj hab he
  have he₁' := expandEdgeWalk_edges_subset conv hconv (P h₁)
    (Walk.edges_toPath_subset_edges _ he₁)
  have he₂' := expandEdgeWalk_edges_subset conv hconv (P h₂)
    (Walk.edges_toPath_subset_edges _ he₂)
  rcases he₁' with ⟨hq₁, hne₁_uv, hne₁_vw⟩ | ⟨huw₁, huv_vw₁⟩ <;>
    rcases he₂' with ⟨hq₂, hne₂_uv, hne₂_vw⟩ | ⟨huw₂, huv_vw₂⟩
  · exact hdisj h₁ h₂ hne e hq₁ hq₂
  · rcases huv_vw₂ with rfl | rfl <;> contradiction
  · rcases huv_vw₁ with rfl | rfl <;> contradiction
  · exact hdisj h₁ h₂ hne s(u, w) huw₁ huw₂

/-- Every edge-lift immersion of `H` in `G` yields a path-system immersion `G.HasImmersion H`. -/
theorem isEdgeLiftImmersion_imp_hasImmersion {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsEdgeLiftImmersion G H) : G.HasImmersion H := by
  rcases h with ⟨f, G', hinj, hseq, hadj⟩
  induction hseq with
  | refl =>
    exact (Copy.mk ⟨f, fun {u v} huv ↦ hadj huv⟩ hinj).hasStrongTotallyOddImmersion.hasImmersion
  | lift hstep _ ih => exact isEdgeLiftStep_preserve_hasImmersion hstep (ih hadj)
  | deleteEdge u v hdel _ ih => exact (ih hadj).mono (fun _ _ hxy ↦ (hdel _ _).mp hxy |>.1)

private noncomputable def liftGraph (G : SimpleGraph V) (a b c : V)
    (_hab : G.Adj a b) (_hbc : G.Adj b c) (hac_ne : a ≠ c) (_hac_na : ¬ G.Adj a c) :
    SimpleGraph V where
  Adj x y := s(x, y) = s(a, c) ∨ (G.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(b, c))
  symm := ⟨fun {x y} h ↦ by
    rcases h with h | ⟨hxy, h1, h2⟩
    · exact Or.inl (by rwa [Sym2.eq_swap])
    · exact Or.inr ⟨hxy.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hx, _⟩
    · rw [Sym2.eq_iff] at h
      exact h.elim (fun h' ↦ hac_ne (h'.1.symm.trans h'.2))
        (fun h' ↦ hac_ne (h'.2.symm.trans h'.1))
    · exact G.irrefl hx⟩

private lemma isEdgeLiftStep_liftGraph {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac_ne : a ≠ c) (hac_na : ¬ G.Adj a c) :
    IsEdgeLiftStep G (liftGraph G a b c hab hbc hac_ne hac_na) :=
  ⟨a, b, c, hab, hbc, hac_ne, hac_na, fun _ _ ↦ Iff.rfl⟩

private lemma adj_liftGraph_of_ne {G : SimpleGraph V} {a b c : V}
    {hab : G.Adj a b} {hbc : G.Adj b c} {hac_ne : a ≠ c} {hac_na : ¬ G.Adj a c}
    {x y : V} (hxy : G.Adj x y) (h1 : s(x, y) ≠ s(a, b)) (h2 : s(x, y) ≠ s(b, c)) :
    (liftGraph G a b c hab hbc hac_ne hac_na).Adj x y :=
  Or.inr ⟨hxy, h1, h2⟩

private lemma adj_liftGraph_ac {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac_ne : a ≠ c) (hac_na : ¬ G.Adj a c) :
    (liftGraph G a b c hab hbc hac_ne hac_na).Adj a c :=
  Or.inl rfl

private lemma ne_of_sym2_eq_adj {α : Type*} {x y a b : α} (hxy : x ≠ y)
    (h : s(x, y) = s(a, b)) : a ≠ b := by
  intro hab; subst hab; rw [Sym2.eq_iff] at h
  exact hxy (h.elim (fun h' ↦ h'.1.trans h'.2.symm) (fun h' ↦ h'.1.trans h'.2.symm))

private noncomputable def spliceEdge [DecidableEq V] {G₀ G₁ : SimpleGraph V} {a b : V}
    (hle : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : G₁.Walk a b) (r_ba : G₁.Walk b a) : ∀ {x y : V}, G₀.Walk x y → G₁.Walk x y
  | _, _, .nil => .nil
  | u, _, @Walk.cons _ _ _ v _ huv q =>
    if h1 : s(u, v) = s(a, b) then
      if hu : u = a then
        (hu ▸ (sym2_eq_fst_eq h1 hu (ne_of_sym2_eq_adj huv.ne h1)) ▸ r_ab).append
          (spliceEdge hle r_ab r_ba q)
      else
        let hba := sym2_eq_ne_pair h1 hu
        (hba.1 ▸ hba.2 ▸ r_ba).append (spliceEdge hle r_ab r_ba q)
    else
      Walk.cons (hle huv h1) (spliceEdge hle r_ab r_ba q)

private lemma spliceEdge_of_not_mem [DecidableEq V] {G₀ G₁ : SimpleGraph V} {a b : V}
    (hle : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : G₁.Walk a b) (r_ba : G₁.Walk b a) :
    ∀ {x y : V} (p : G₀.Walk x y), s(a, b) ∉ p.edges →
      (spliceEdge hle r_ab r_ba p).length = p.length ∧
        ∀ e ∈ (spliceEdge hle r_ab r_ba p).edges, e ∈ p.edges := by
  intro x y p hp
  induction p with
  | nil => simp [spliceEdge]
  | @cons u v w huv q ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hp
    have hne : s(u, v) ≠ s(a, b) := Ne.symm hp.1
    obtain ⟨hlen, hed⟩ := ih hp.2
    dsimp only [spliceEdge]
    rw [dite_eq_right hne]
    simp only [Walk.length_cons, Walk.edges_cons, List.mem_cons]
    exact ⟨by omega, fun e he ↦ he.elim Or.inl (fun hq ↦ Or.inr (hed e hq))⟩

private lemma spliceEdge_isPath_spec [DecidableEq V] {G₀ G₁ : SimpleGraph V} {a b : V}
    (hle : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : G₁.Walk a b) (r_ba : G₁.Walk b a) (hr : r_ba.length = r_ab.length)
    (hred : ∀ e ∈ r_ba.edges, e ∈ r_ab.edges) :
    ∀ {x y : V} (p : G₀.Walk x y), p.IsPath → s(a, b) ∈ p.edges →
      (spliceEdge hle r_ab r_ba p).length + 1 = p.length + r_ab.length ∧
        ∀ e ∈ (spliceEdge hle r_ab r_ba p).edges, e ∈ p.edges ∨ e ∈ r_ab.edges := by
  intro x y p hp hmem
  induction p with
  | nil => simp at hmem
  | @cons u v w huv q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    by_cases h1 : s(u, v) = s(a, b)
    · have hnot : s(a, b) ∉ q.edges := by
        have hnd := hp.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons] at hnd
        exact h1 ▸ hnd.1
      obtain ⟨hlen, hed⟩ := spliceEdge_of_not_mem hle r_ab r_ba q hnot
      dsimp only [spliceEdge]
      rw [dite_eq_left h1]
      split_ifs with hu
      · have hv : v = b := sym2_eq_fst_eq h1 hu (ne_of_sym2_eq_adj huv.ne h1)
        subst hu; subst hv
        simp only [Walk.length_append, Walk.edges_append, List.mem_append, Walk.length_cons,
          Walk.edges_cons, List.mem_cons]
        exact ⟨by omega, fun e he ↦ he.elim Or.inr (fun hq ↦ Or.inl (Or.inr (hed e hq)))⟩
      · obtain ⟨hu', hv⟩ := sym2_eq_ne_pair h1 hu
        subst hu'; subst hv
        simp only [Walk.length_append, Walk.edges_append, List.mem_append, Walk.length_cons,
          Walk.edges_cons, List.mem_cons]
        exact ⟨by omega, fun e he ↦
          he.elim (fun hba ↦ Or.inr (hred e hba)) (fun hq ↦ Or.inl (Or.inr (hed e hq)))⟩
    · have hqmem : s(a, b) ∈ q.edges := hmem.resolve_left (Ne.symm h1)
      obtain ⟨hlen, hed⟩ := ih hp.of_cons hqmem
      dsimp only [spliceEdge]
      rw [dite_eq_right h1]
      simp only [Walk.length_cons, Walk.edges_cons, List.mem_cons]
      exact ⟨by omega, fun e he ↦ by
        rcases he with rfl | he
        · exact Or.inl (Or.inl rfl)
        · rcases hed e he with hq | hr_ab
          · exact Or.inl (Or.inr hq)
          · exact Or.inr hr_ab⟩

private noncomputable def liftSymmWalk {H : SimpleGraph W} {G' : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    ⦃u v : W⦄ (h : H.Adj u v) : G'.Walk (f u) (f v) := by
  classical
  exact if (Quot.out s(u, v)).1 = u then P h else (P h.symm).reverse

private lemma liftSymmWalk_eq_or {H : SimpleGraph W} {G' : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v)) ⦃u v : W⦄ (h : H.Adj u v) :
    liftSymmWalk P h = P h ∨ liftSymmWalk P h = (P h.symm).reverse := by
  classical
  dsimp only [liftSymmWalk]
  split_ifs <;> simp

private lemma liftSymmWalk_symm {H : SimpleGraph W} {G' : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v)) ⦃u v : W⦄ (h : H.Adj u v) :
    liftSymmWalk P h.symm = (liftSymmWalk P h).reverse := by
  classical
  have hmem : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
  rw [Sym2.mem_iff] at hmem
  have hne : u ≠ v := h.ne
  dsimp only [liftSymmWalk]
  rw [Sym2.eq_swap (a := v)]
  rcases hmem with h1 | h2
  · rw [ite_eq_right (h1.trans_ne hne), ite_eq_left h1]
  · rw [ite_eq_left h2, ite_eq_right (h2.trans_ne hne.symm), Walk.reverse_reverse]

private lemma sum_decrease_of_two_drop {α : Type*} (U : Finset α)
    (fOld fNew : α → ℕ) (S₀ S₁ : Finset α)
    (hS₀_sub : S₀ ⊆ U) (hS₁_sub : S₁ ⊆ U) (hdisj : Disjoint S₀ S₁)
    (hS₀_card : S₀.card = 2) (hS₁_card : S₁.card ≤ 2) (i : ℕ) (hi : 1 ≤ i)
    (h0 : ∀ x ∈ S₀, fNew x + i ≤ fOld x)
    (h1 : ∀ x ∈ S₁, fNew x ≤ fOld x + (i - 1))
    (hrest : ∀ x ∈ U, x ∉ S₀ → x ∉ S₁ → fNew x ≤ fOld x) :
    ∑ x ∈ U, fNew x < ∑ x ∈ U, fOld x := by
  classical
  have hsplit : ∀ g : α → ℕ, ∑ x ∈ U, g x =
      ∑ x ∈ S₀, g x + ∑ x ∈ S₁, g x + ∑ x ∈ U \ (S₀ ∪ S₁), g x := by
    intro g
    have hsub : S₀ ∪ S₁ ⊆ U := Finset.union_subset hS₀_sub hS₁_sub
    rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj]
    ring
  rw [hsplit fNew, hsplit fOld]
  have hsum0 : ∑ x ∈ S₀, fNew x + 2 * i ≤ ∑ x ∈ S₀, fOld x := by
    calc ∑ x ∈ S₀, fNew x + 2 * i
        = ∑ x ∈ S₀, (fNew x + i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hS₀_card, mul_comm]
      _ ≤ ∑ x ∈ S₀, fOld x := Finset.sum_le_sum h0
  have hsum1 : ∑ x ∈ S₁, fNew x ≤ ∑ x ∈ S₁, fOld x + 2 * (i - 1) := by
    calc ∑ x ∈ S₁, fNew x
        ≤ ∑ x ∈ S₁, (fOld x + (i - 1)) := Finset.sum_le_sum h1
      _ = ∑ x ∈ S₁, fOld x + S₁.card * (i - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S₁, fOld x + 2 * (i - 1) := by gcongr
  have hsumR : ∑ x ∈ U \ (S₀ ∪ S₁), fNew x ≤ ∑ x ∈ U \ (S₀ ∪ S₁), fOld x := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    exact hrest x hx.1 hx.2.1 hx.2.2
  omega

private noncomputable def liftReduceWalkDir [DecidableEq V] [DecidableEq W]
    {G' G₁ G₀ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) {a b : V} (q_new : G₁.Walk (f u₀) (f v₀))
    (i : ℕ) (hle_G0_G1 : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : 2 ≤ i → G₁.Walk a b)
    (hother_G0 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet)
    (hother_G1_eq1 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → ¬ (2 ≤ i) →
      ∀ e ∈ (P h).edges, e ∈ G₁.edgeSet)
    ⦃u v : W⦄ (h : H.Adj u v) : G₁.Walk (f u) (f v) :=
  if hs : s(u, v) = s(u₀, v₀) then
    if hu : u = u₀ then
      hu ▸ (sym2_eq_fst_eq hs hu h₀.ne) ▸ q_new
    else
      let hvu := sym2_eq_ne_pair hs hu
      hvu.1 ▸ hvu.2 ▸ q_new.reverse
  else if hi2 : 2 ≤ i then
    (spliceEdge hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse
      ((P h).transfer G₀ (hother_G0 h hs))).toPath
  else
    (P h).transfer G₁ (hother_G1_eq1 h hs hi2)

private lemma liftReduceWalkDir_isPath [DecidableEq V] [DecidableEq W]
    {G' G₁ G₀ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) {a b : V} {q_new : G₁.Walk (f u₀) (f v₀)}
    (hq_new_path : q_new.IsPath)
    (i : ℕ) (hle_G0_G1 : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : 2 ≤ i → G₁.Walk a b)
    (hother_G0 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet)
    (hother_G1_eq1 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → ¬ (2 ≤ i) →
      ∀ e ∈ (P h).edges, e ∈ G₁.edgeSet)
    ⦃u v : W⦄ (h : H.Adj u v) :
    (liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1 h).IsPath := by
  dsimp only [liftReduceWalkDir]
  split_ifs with hs hu hi2
  · have hv : v = v₀ := sym2_eq_fst_eq hs hu h₀.ne
    subst hu; subst hv; exact hq_new_path
  · obtain ⟨hu', hv⟩ := sym2_eq_ne_pair hs hu
    subst hu'; subst hv; exact hq_new_path.reverse
  · exact Walk.bypass_isPath _
  · rw [Walk.isPath_def, Walk.support_transfer]
    exact (hpath h).support_nodup

private lemma liftReduceWalkDir_edges [DecidableEq V] [DecidableEq W]
    {G' G₁ G₀ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) {a b c : V} {i : ℕ}
    {q : G'.Walk (f u₀) (f v₀)} {q_new : G₁.Walk (f u₀) (f v₀)}
    (hq_new_edges : ∀ e ∈ q_new.edges, e = s(a, c) ∨ e ∈ (q.drop (i + 1)).edges)
    (hle_G0_G1 : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : 2 ≤ i → G₁.Walk a b)
    (hr_edges : ∀ hi2 e, e ∈ (r_ab hi2).edges → e ∈ (q.take i).edges)
    (hother_G0 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet)
    (hother_G1_eq1 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → ¬ (2 ≤ i) →
      ∀ e ∈ (P h).edges, e ∈ G₁.edgeSet)
    ⦃u v : W⦄ (h : H.Adj u v) {e : Sym2 V}
    (he : e ∈ (liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1 h).edges) :
    if s(u, v) = s(u₀, v₀) then e = s(a, c) ∨ e ∈ (q.drop (i + 1)).edges
    else e ∈ (P h).edges ∨ (2 ≤ i ∧ s(a, b) ∈ (P h).edges ∧ e ∈ (q.take i).edges) := by
  dsimp only [liftReduceWalkDir] at he
  split_ifs at he with hs hu hi2
  · simp only [hs, ↓reduceIte]
    have hv : v = v₀ := sym2_eq_fst_eq hs hu h₀.ne
    subst hu; subst hv; exact hq_new_edges e he
  · simp only [hs, ↓reduceIte]
    obtain ⟨hu', hv⟩ := sym2_eq_ne_pair hs hu
    subst hu'; subst hv
    rw [Walk.edges_reverse, List.mem_reverse] at he
    exact hq_new_edges e he
  · simp only [hs, ↓reduceIte]
    have he' := Walk.edges_toPath_subset_edges _ he
    have hp0_path : ((P h).transfer G₀ (hother_G0 h hs)).IsPath := by
      rw [Walk.isPath_def, Walk.support_transfer]; exact (hpath h).support_nodup
    by_cases hab_mem : s(a, b) ∈ (P h).edges
    · have hmem0 : s(a, b) ∈ ((P h).transfer G₀ (hother_G0 h hs)).edges := by
        simpa [Walk.edges_transfer] using hab_mem
      have hspec := spliceEdge_isPath_spec hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse
        (Walk.length_reverse (r_ab hi2))
        (fun e' he' ↦ by rwa [Walk.edges_reverse, List.mem_reverse] at he')
        ((P h).transfer G₀ (hother_G0 h hs)) hp0_path hmem0
      rcases hspec.2 e he' with hp0_e | hr_e
      · rw [Walk.edges_transfer] at hp0_e; exact Or.inl hp0_e
      · exact Or.inr ⟨hi2, hab_mem, hr_edges hi2 e hr_e⟩
    · have hnot0 : s(a, b) ∉ ((P h).transfer G₀ (hother_G0 h hs)).edges := by
        simpa [Walk.edges_transfer] using hab_mem
      have hspec := spliceEdge_of_not_mem hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse
        ((P h).transfer G₀ (hother_G0 h hs)) hnot0
      have hp0_e := hspec.2 e he'
      rw [Walk.edges_transfer] at hp0_e
      exact Or.inl hp0_e
  · simp only [hs, ↓reduceIte]
    rw [Walk.edges_transfer] at he
    exact Or.inl he

private lemma liftReduceWalkDir_disj [DecidableEq V] [DecidableEq W]
    {G' G₁ G₀ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges)
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) {a b c : V} {i : ℕ} (hac_na : ¬ G'.Adj a c)
    {q : G'.Walk (f u₀) (f v₀)} {q_new : G₁.Walk (f u₀) (f v₀)}
    (hq_eq : P h₀ = q)
    (hq_new_edges : ∀ e ∈ q_new.edges, e = s(a, c) ∨ e ∈ (q.drop (i + 1)).edges)
    (hq_take_sub : ∀ _ : 2 ≤ i, ∀ e ∈ (q.take i).edges, e ∈ q.edges)
    (hq_drop_sub : ∀ e ∈ (q.drop (i + 1)).edges, e ∈ q.edges)
    (htake_drop_disj : ∀ e ∈ (q.take i).edges, e ∉ (q.drop (i + 1)).edges)
    (hle_G0_G1 : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : 2 ≤ i → G₁.Walk a b)
    (hr_edges : ∀ hi2 e, e ∈ (r_ab hi2).edges → e ∈ (q.take i).edges)
    (hother_G0 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet)
    (hother_G1_eq1 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → ¬ (2 ≤ i) →
      ∀ e ∈ (P h).edges, e ∈ G₁.edgeSet) :
    ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ e, e ∈ (liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1 h₁).edges →
        e ∉ (liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1 h₂).edges := by
  subst hq_eq
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
  have hc₁ := liftReduceWalkDir_edges P hpath h₀ hq_new_edges hle_G0_G1 r_ab hr_edges
    hother_G0 hother_G1_eq1 h₁ he₁
  have hc₂ := liftReduceWalkDir_edges P hpath h₀ hq_new_edges hle_G0_G1 r_ab hr_edges
    hother_G0 hother_G1_eq1 h₂ he₂
  by_cases hs₁ : s(u₁, v₁) = s(u₀, v₀)
  · have hs₂ : s(u₂, v₂) ≠ s(u₀, v₀) := fun h ↦ hne (hs₁.trans h.symm)
    simp only [hs₁, ↓reduceIte] at hc₁
    simp only [hs₂, ↓reduceIte] at hc₂
    rcases hc₁ with rfl | hqdrop
    · rcases hc₂ with hP₂ | ⟨_, _, hqtake⟩
      · exact hac_na ((P h₂).adj_of_mem_edges hP₂)
      · exact hac_na (((P h₀).take i).adj_of_mem_edges hqtake)
    · rcases hc₂ with hP₂ | ⟨_, _, hqtake⟩
      · exact hdisj h₀ h₂ hs₂.symm e (hq_drop_sub e hqdrop) hP₂
      · exact htake_drop_disj e hqtake hqdrop
  · by_cases hs₂ : s(u₂, v₂) = s(u₀, v₀)
    · simp only [hs₁, ↓reduceIte] at hc₁
      simp only [hs₂, ↓reduceIte] at hc₂
      rcases hc₂ with rfl | hqdrop
      · rcases hc₁ with hP₁ | ⟨_, _, hqtake⟩
        · exact hac_na ((P h₁).adj_of_mem_edges hP₁)
        · exact hac_na (((P h₀).take i).adj_of_mem_edges hqtake)
      · rcases hc₁ with hP₁ | ⟨_, _, hqtake⟩
        · exact hdisj h₁ h₀ hs₁ e hP₁ (hq_drop_sub e hqdrop)
        · exact htake_drop_disj e hqtake hqdrop
    · simp only [hs₁, ↓reduceIte] at hc₁
      simp only [hs₂, ↓reduceIte] at hc₂
      rcases hc₁ with hP₁ | ⟨hi₂, hab₁, hqtake₁⟩ <;> rcases hc₂ with hP₂ | ⟨hi₂', hab₂, hqtake₂⟩
      · exact hdisj h₁ h₂ hne e hP₁ hP₂
      · exact hdisj h₁ h₀ hs₁ e hP₁ (hq_take_sub hi₂' e hqtake₂)
      · exact hdisj h₀ h₂ (Ne.symm hs₂) e (hq_take_sub hi₂ e hqtake₁) hP₂
      · exact hdisj h₁ h₂ hne s(a, b) hab₁ hab₂

private lemma liftReduceWalkDir_len [DecidableEq V] [DecidableEq W]
    {G' G₁ G₀ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    (hsymm : ∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse)
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) {a b : V} {i : ℕ}
    {q_new : G₁.Walk (f u₀) (f v₀)} (hq_new_len : q_new.length + i ≤ (P h₀).length)
    (hle_G0_G1 : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y)
    (r_ab : 2 ≤ i → G₁.Walk a b) (hr_len : ∀ hi2 : 2 ≤ i, (r_ab hi2).length = i)
    (hother_G0 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet)
    (hother_G1_eq1 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → ¬ (2 ≤ i) →
      ∀ e ∈ (P h).edges, e ∈ G₁.edgeSet) :
    (∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) = s(u₀, v₀) →
      (liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1 h).length + i ≤
        (P h).length) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      (liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1 h).length ≤
        (P h).length + (if 2 ≤ i ∧ s(a, b) ∈ (P h).edges then i - 1 else 0)) := by
  classical
  refine ⟨fun u v h hs ↦ ?_, fun u v h hs ↦ ?_⟩
  · have hlen_eq : (P h).length = (P h₀).length := by
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simpa using congrArg Walk.length (hsymm h₀)
    dsimp only [liftReduceWalkDir]
    rw [dite_eq_left hs]
    split_ifs with hu
    · have hv : v = v₀ := sym2_eq_fst_eq hs hu h₀.ne
      subst hu; subst hv; omega
    · obtain ⟨hu', hv⟩ := sym2_eq_ne_pair hs hu
      subst hu'; subst hv
      rw [Walk.length_reverse]; omega
  · dsimp only [liftReduceWalkDir]
    rw [dite_eq_right hs]
    by_cases hi2 : 2 ≤ i
    · rw [dite_eq_left hi2]
      have hp0_path : ((P h).transfer G₀ (hother_G0 h hs)).IsPath := by
        rw [Walk.isPath_def, Walk.support_transfer]; exact (hpath h).support_nodup
      by_cases hab_mem : s(a, b) ∈ (P h).edges
      · simp only [hi2, hab_mem, and_self, ↓reduceIte]
        have hmem0 : s(a, b) ∈ ((P h).transfer G₀ (hother_G0 h hs)).edges := by
          simpa [Walk.edges_transfer] using hab_mem
        have hspec := spliceEdge_isPath_spec hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse
          (Walk.length_reverse (r_ab hi2))
          (fun e' he' ↦ by rwa [Walk.edges_reverse, List.mem_reverse] at he')
          ((P h).transfer G₀ (hother_G0 h hs)) hp0_path hmem0
        have hbyp := Walk.length_bypass_le_length
          (spliceEdge hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse ((P h).transfer G₀ (hother_G0 h hs)))
        change (Walk.bypass _).length ≤ _
        rw [Walk.length_transfer, hr_len hi2] at hspec
        omega
      · simp only [hi2, hab_mem, and_false, ↓reduceIte, add_zero]
        have hnot0 : s(a, b) ∉ ((P h).transfer G₀ (hother_G0 h hs)).edges := by
          simpa [Walk.edges_transfer] using hab_mem
        have hspec := spliceEdge_of_not_mem hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse
          ((P h).transfer G₀ (hother_G0 h hs)) hnot0
        have hbyp := Walk.length_bypass_le_length
          (spliceEdge hle_G0_G1 (r_ab hi2) (r_ab hi2).reverse ((P h).transfer G₀ (hother_G0 h hs)))
        change (Walk.bypass _).length ≤ _
        rw [Walk.length_transfer] at hspec
        omega
    · rw [dite_eq_right hi2, Walk.length_transfer]
      exact Nat.le_add_right _ _

private lemma liftReduce_pivot {G' : SimpleGraph V} {H : SimpleGraph W}
    {f : W → V} (hinj : Function.Injective f) {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀)
    (hna₀ : ¬ G'.Adj (f u₀) (f v₀)) {q : G'.Walk (f u₀) (f v₀)} (hq_path : q.IsPath) :
    ∃ (i : ℕ) (b c : V), G'.Adj (f u₀) b ∧ G'.Adj b c ∧
      1 ≤ i ∧ i < q.length ∧ ¬ G'.Adj (f u₀) c ∧ f u₀ ≠ c ∧
        b = q.getVert i ∧ c = q.getVert (i + 1) ∧
        q.edges = q.edges.take i ++ s(b, c) :: q.edges.drop (i + 1) ∧
        (2 ≤ i → s(f u₀, b) ∉ q.edges) ∧ s(f u₀, b) ∉ (q.drop (i + 1)).edges := by
  classical
  have hq_ge2 : 2 ≤ q.length := by
    by_contra hlt
    have hpos : 0 < q.length :=
      Nat.pos_iff_ne_zero.mpr fun hz ↦ hinj.ne h₀.ne (Walk.eq_of_length_eq_zero hz)
    have hlen1 : q.length = 1 := by omega
    have hadj1 := q.adj_getVert_succ (i := 0) (by omega)
    simp only [Walk.getVert_zero, zero_add] at hadj1
    rw [show (1 : ℕ) = q.length from hlen1.symm, Walk.getVert_length] at hadj1
    exact hna₀ hadj1
  have hex_i : ∃ k : ℕ, 1 ≤ k ∧ ¬ G'.Adj (q.getVert 0) (q.getVert (k + 1)) := by
    refine ⟨q.length - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega), Walk.getVert_zero, Walk.getVert_length]
    exact hna₀
  let i := Nat.find hex_i
  have hi_spec := Nat.find_spec hex_i
  have hi_ge1 : 1 ≤ i := hi_spec.1
  have hi_hna : ¬ G'.Adj (q.getVert 0) (q.getVert (i + 1)) := hi_spec.2
  have hi_lt : i < q.length := by
    by_contra hge
    exact Nat.find_min hex_i (by omega : q.length - 1 < i) ⟨by omega, by
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_zero, Walk.getVert_length]; exact hna₀⟩
  have hi_hadj : G'.Adj (q.getVert 0) (q.getVert i) := by
    by_cases hi1 : i = 1
    · rw [hi1]; simpa using q.adj_getVert_succ (i := 0) (by omega)
    · by_contra hna'
      exact Nat.find_min hex_i (by omega : i - 1 < i)
        ⟨by omega, by simpa [Nat.sub_add_cancel (by omega)] using hna'⟩
  let a := f u₀
  let b := q.getVert i
  let c := q.getVert (i + 1)
  have ha_eq : q.getVert 0 = a := Walk.getVert_zero q
  have hab : G'.Adj a b := ha_eq ▸ hi_hadj
  have hbc : G'.Adj b c := q.adj_getVert_succ hi_lt
  have hac_na : ¬ G'.Adj a c := ha_eq ▸ hi_hna
  have hac_ne : a ≠ c := fun heq ↦ by
    have h0eq : (0 : ℕ) = i + 1 :=
      hq_path.getVert_injOn (by simp) (by simp; omega) (ha_eq.symm ▸ heq)
    omega
  have hq_edges_split : q.edges = q.edges.take i ++ s(b, c) :: q.edges.drop (i + 1) := by
    have hi_ed : i < q.edges.length := by simpa [Walk.length_edges] using hi_lt
    have helem : q.edges[i]'hi_ed = s(b, c) := by simpa [b, c] using q.getElem_edges hi_ed
    have h1 := List.take_append_drop i q.edges
    have h2 := List.cons_getElem_drop_succ (h := hi_ed)
    rw [helem] at h2; rw [← h2] at h1; exact h1.symm
  have hab_not_q_of_ge2 : 2 ≤ i → s(a, b) ∉ q.edges := by
    intro hi2 hmem
    rw [← ha_eq, Walk.mk_mem_edges_iff_exists] at hmem
    rcases hmem with ⟨j, hj, heq⟩; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hj0, hj1⟩ | ⟨hji, hj0⟩
    · have := hq_path.getVert_injOn (by simp; omega) (by simp) hj0
      have := hq_path.getVert_injOn (by simp; omega) (by simp; omega) hj1; omega
    · have := hq_path.getVert_injOn (by simp; omega) (by simp) hj0; omega
  have hab_not_drop : s(a, b) ∉ (q.drop (i + 1)).edges := by
    by_cases hi2 : 2 ≤ i
    · intro hmem; apply hab_not_q_of_ge2 hi2
      rw [hq_edges_split, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr (by simpa [Walk.edges_drop] using hmem))
    · have hi1 : i = 1 := by omega
      have h0_lt : 0 < q.edges.length := by rw [Walk.length_edges]; omega
      have h1_lt : 1 < q.edges.length := by rw [Walk.length_edges]; omega
      have he0 : q.edges[0]'h0_lt = s(a, b) := by
        simpa [a, b, hi1, ha_eq] using q.getElem_edges h0_lt
      have he1 : q.edges[1]'h1_lt = s(b, c) := by
        simpa [b, c, hi1] using q.getElem_edges h1_lt
      have hdrop1 : q.edges.drop 1 = s(b, c) :: q.edges.drop 2 := by
        have hd := List.cons_getElem_drop_succ (l := q.edges) (n := 1) (h := h1_lt)
        rw [he1] at hd; exact hd.symm
      have he_split : q.edges = s(a, b) :: s(b, c) :: q.edges.drop 2 := by
        have hd := List.cons_getElem_drop_succ (l := q.edges) (n := 0) (h := h0_lt)
        rw [he0, hdrop1] at hd; exact hd.symm
      have hnd := hq_path.edges_nodup; rw [he_split, List.nodup_cons] at hnd
      rw [hi1, Walk.edges_drop]; exact fun hmem ↦ hnd.1 (List.mem_cons_of_mem s(b, c) hmem)
  exact ⟨i, b, c, hab, hbc, hi_ge1, hi_lt, hac_na, hac_ne, rfl, rfl,
    hq_edges_split, hab_not_q_of_ge2, hab_not_drop⟩

private lemma liftReduce_symm_disj {G₁ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (P_dir : ∀ ⦃u v : W⦄, H.Adj u v → G₁.Walk (f u) (f v))
    (hdisj_dir : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P_dir h₁).edges → e ∉ (P_dir h₂).edges) :
    ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ e, e ∈ (liftSymmWalk P_dir h₁).edges → e ∉ (liftSymmWalk P_dir h₂).edges := by
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
  rcases liftSymmWalk_eq_or P_dir h₁ with hQ₁ | hQ₁ <;>
    rcases liftSymmWalk_eq_or P_dir h₂ with hQ₂ | hQ₂
  · exact hdisj_dir h₁ h₂ hne e (hQ₁ ▸ he₁) (hQ₂ ▸ he₂)
  · rw [hQ₂, Walk.edges_reverse, List.mem_reverse] at he₂
    exact hdisj_dir h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)]) e (hQ₁ ▸ he₁) he₂
  · rw [hQ₁, Walk.edges_reverse, List.mem_reverse] at he₁
    exact hdisj_dir h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)]) e he₁ (hQ₂ ▸ he₂)
  · rw [hQ₁, Walk.edges_reverse, List.mem_reverse] at he₁
    rw [hQ₂, Walk.edges_reverse, List.mem_reverse] at he₂
    exact hdisj_dir h₁.symm h₂.symm
      (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)]) e he₁ he₂

private lemma liftReduce_measure_lt
    {G' G₁ : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    [Fintype {p : W × W // H.Adj p.1 p.2}]
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    (hsymm : ∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges)
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) {a b : V} {i : ℕ} (hi_ge1 : 1 ≤ i)
    (P_dir : ∀ ⦃u v : W⦄, H.Adj u v → G₁.Walk (f u) (f v))
    (hlen0 : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) = s(u₀, v₀) →
      (P_dir h).length + i ≤ (P h).length)
    (hlen1_ge2 : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → 2 ≤ i →
      s(a, b) ∈ (P h).edges → (P_dir h).length ≤ (P h).length + (i - 1))
    (hlen1_le : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      (¬ (2 ≤ i) ∨ s(a, b) ∉ (P h).edges) → (P_dir h).length ≤ (P h).length) :
    (∑ p : {p : W × W // H.Adj p.1 p.2}, (liftSymmWalk P_dir p.2).length) <
      (∑ p : {p : W × W // H.Adj p.1 p.2}, (P p.2).length) := by
  classical
  let E := {p : W × W // H.Adj p.1 p.2}
  let S₀ : Finset E := Finset.univ.filter fun p : E ↦ s(p.1.1, p.1.2) = s(u₀, v₀)
  let S₁ : Finset E := Finset.univ.filter fun p : E ↦
    s(p.1.1, p.1.2) ≠ s(u₀, v₀) ∧ 2 ≤ i ∧ s(a, b) ∈ (P p.2).edges
  have hS₀_card : S₀.card = 2 := by
    let p₁ : E := ⟨(u₀, v₀), h₀⟩
    let p₂ : E := ⟨(v₀, u₀), h₀.symm⟩
    have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ h₀.ne (congrArg (fun p : E ↦ p.1.1) heq)
    have hS₀_eq : S₀ = {p₁, p₂} := by
      ext p
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (Subtype.ext (Prod.ext h'.1 h'.2)))
          (fun h' ↦ Or.inr (Subtype.ext (Prod.ext h'.1 h'.2))),
        fun h ↦ h.elim (fun h' ↦ h' ▸ Or.inl ⟨rfl, rfl⟩) (fun h' ↦ h' ▸ Or.inr ⟨rfl, rfl⟩)⟩
    rw [hS₀_eq, Finset.card_pair hp₁₂]
  have hS₁_card : S₁.card ≤ 2 := by
    by_cases hemp : S₁ = ∅
    · simp [hemp]
    obtain ⟨q₁, hq₁⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁
    have hsub : S₁ ⊆ {q₁, ⟨(q₁.1.2, q₁.1.1), q₁.2.symm⟩} := by
      intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases heq : s(p.1.1, p.1.2) = s(q₁.1.1, q₁.1.2)
      · rw [Sym2.eq_iff] at heq
        exact heq.elim (fun h' ↦ Or.inl (Subtype.ext (Prod.ext h'.1 h'.2)))
          (fun h' ↦ Or.inr (Subtype.ext (Prod.ext h'.1 h'.2)))
      · exact False.elim (hdisj p.2 q₁.2 heq s(a, b) hp.2.2 hq₁.2.2)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hS₀₁_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro p hp₀ hp₁
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp₀ hp₁
    exact hp₁.1 hp₀
  refine sum_decrease_of_two_drop Finset.univ (fun p : E ↦ (P p.2).length)
    (fun p : E ↦ (liftSymmWalk P_dir p.2).length) S₀ S₁ (Finset.subset_univ _)
    (Finset.subset_univ _) hS₀₁_disj hS₀_card hS₁_card i hi_ge1 ?_ ?_ ?_
  · intro p hp
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases liftSymmWalk_eq_or P_dir p.2 with hQ | hQ
    · rw [hQ]; exact hlen0 p.2 hp
    · rw [hQ, Walk.length_reverse, ← show (P p.2.symm).length = (P p.2).length by
        rw [hsymm p.2, Walk.length_reverse]]
      exact hlen0 p.2.symm (by rw [Sym2.eq_swap]; exact hp)
  · intro p hp
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases liftSymmWalk_eq_or P_dir p.2 with hQ | hQ
    · rw [hQ]; exact hlen1_ge2 p.2 hp.1 hp.2.1 hp.2.2
    · rw [hQ, Walk.length_reverse]
      have hsymm_edges : s(a, b) ∈ (P p.2.symm).edges := by
        rw [hsymm p.2, Walk.edges_reverse, List.mem_reverse]; exact hp.2.2
      have hp' : (P p.2.symm).length = (P p.2).length := by rw [hsymm p.2, Walk.length_reverse]
      rw [← hp']
      exact hlen1_ge2 p.2.symm (by rw [Sym2.eq_swap]; exact hp.1) hp.2.1 hsymm_edges
  · intro p _ hp0 hp1
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hp1
    rcases liftSymmWalk_eq_or P_dir p.2 with hQ | hQ
    · rw [hQ]
      refine hlen1_le p.2 hp0 ?_
      by_cases hi2 : 2 ≤ i
      · exact Or.inr fun hm ↦ hp1 hp0 hi2 hm
      · exact Or.inl hi2
    · rw [hQ, Walk.length_reverse]
      have hp' : (P p.2.symm).length = (P p.2).length := by rw [hsymm p.2, Walk.length_reverse]
      rw [← hp']
      refine hlen1_le p.2.symm (by rwa [Sym2.eq_swap]) ?_
      by_cases hi2 : 2 ≤ i
      · exact Or.inr fun hm ↦ by
          rw [hsymm p.2, Walk.edges_reverse, List.mem_reverse] at hm
          exact hp1 hp0 hi2 hm
      · exact Or.inl hi2

private lemma liftReduce_step
    {G' : SimpleGraph V} {H : SimpleGraph W} [Fintype {p : W × W // H.Adj p.1 p.2}]
    {f : W → V} (hinj : Function.Injective f)
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v))
    (hsymm : ∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse)
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges)
    {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀) (hna₀ : ¬ G'.Adj (f u₀) (f v₀)) :
    ∃ G₁ : SimpleGraph V, IsEdgeLiftStep G' G₁ ∧
      ∃ P' : ∀ ⦃u v : W⦄, H.Adj u v → G₁.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P' h.symm = (P' h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P' h).IsPath) ∧
        (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P' h₁).edges → e ∉ (P' h₂).edges) ∧
        (∑ p : {p : W × W // H.Adj p.1 p.2}, (P' p.2).length) <
          (∑ p : {p : W × W // H.Adj p.1 p.2}, (P p.2).length) := by
  classical
  let q := P h₀
  have hq_path : q.IsPath := hpath h₀
  obtain ⟨i, b, c, hab, hbc, hi_ge1, hi_lt, hac_na, hac_ne, hb_eq, hc_eq,
    hq_edges_split, hab_not_q_of_ge2, hab_not_drop⟩ :=
    liftReduce_pivot hinj h₀ hna₀ hq_path
  let a := f u₀
  let G₁ := liftGraph G' a b c hab hbc hac_ne hac_na
  have ha_eq : q.getVert 0 = a := Walk.getVert_zero q
  have hbc_mem_q : s(b, c) ∈ q.edges := by
    rw [hq_edges_split, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl rfl)
  have hbc_not_take : s(b, c) ∉ (q.take i).edges := by
    have hnd := hq_path.edges_nodup; rw [hq_edges_split, List.nodup_append] at hnd
    rw [Walk.edges_take]; exact fun hm ↦ hnd.2.2 s(b, c) hm s(b, c) List.mem_cons_self rfl
  have hbc_not_drop : s(b, c) ∉ (q.drop (i + 1)).edges := by
    have hnd := hq_path.edges_nodup; rw [hq_edges_split, List.nodup_append] at hnd
    rw [Walk.edges_drop]; exact (List.nodup_cons.mp hnd.2.1).1
  have htake_drop_disj : ∀ e ∈ (q.take i).edges, e ∉ (q.drop (i + 1)).edges := by
    have hnd := hq_path.edges_nodup; rw [hq_edges_split, List.nodup_append] at hnd
    intro e he1 he2; rw [Walk.edges_take] at he1; rw [Walk.edges_drop] at he2
    exact hnd.2.2 e he1 e (List.mem_cons_of_mem _ he2) rfl
  have hqdrop_G1 : ∀ e ∈ (q.drop (i + 1)).edges, e ∈ G₁.edgeSet := fun e he ↦ by
    rcases e with ⟨x, y⟩; rw [mem_edgeSet]
    exact adj_liftGraph_of_ne ((q.drop (i + 1)).adj_of_mem_edges he)
      (fun h' ↦ hab_not_drop (h' ▸ he)) (fun h' ↦ hbc_not_drop (h' ▸ he))
  let q_G1 : G₁.Walk (f u₀) (f v₀) :=
    Walk.cons (adj_liftGraph_ac hab hbc hac_ne hac_na)
      (hc_eq ▸ (q.drop (i + 1)).transfer G₁ hqdrop_G1)
  let q_new : G₁.Walk (f u₀) (f v₀) := q_G1.toPath
  have hq_new_len : q_new.length + i ≤ q.length := by
    have h1 := Walk.length_bypass_le_length q_G1
    have h2 : q_G1.length = 1 + (q.length - (i + 1)) := by
      dsimp only [q_G1]
      rw [Walk.length_cons]
      have hd_len : (hc_eq ▸ (q.drop (i + 1)).transfer G₁ hqdrop_G1).length =
          q.length - (i + 1) := by
        cases hc_eq; rw [Walk.length_transfer, Walk.drop_length]
      omega
    change q_G1.bypass.length + i ≤ q.length
    omega
  have hq_new_edges : ∀ e ∈ q_new.edges, e = s(a, c) ∨ e ∈ (q.drop (i + 1)).edges := fun e he ↦ by
    have hs := Walk.edges_toPath_subset_edges q_G1 he
    dsimp only [q_G1] at hs
    rw [Walk.edges_cons, List.mem_cons] at hs
    refine hs.imp id (fun h ↦ ?_)
    cases hc_eq
    simpa [Walk.edges_transfer] using h
  let G₀ := G'.deleteEdges {s(b, c)}
  have hle_G0_G1 : ∀ ⦃x y : V⦄, G₀.Adj x y → s(x, y) ≠ s(a, b) → G₁.Adj x y := by
    intro x y hxy hne_ab; rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    exact adj_liftGraph_of_ne hxy.1 hne_ab hxy.2
  have hother_G0 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet := fun h hne e he ↦ by
    rcases e with ⟨x, y⟩; rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨(P h).adj_of_mem_edges he, fun heq ↦ hdisj h h₀ hne s(x, y) he (heq ▸ hbc_mem_q)⟩
  have hother_G1_eq1 : ∀ {u v : W} (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → ¬ (2 ≤ i) →
      ∀ e ∈ (P h).edges, e ∈ G₁.edgeSet := fun h hne hi2 e he ↦ by
    rcases e with ⟨x, y⟩; rw [mem_edgeSet]
    have hi1 : i = 1 := by omega
    have h0_lt : 0 < q.edges.length := by rw [Walk.length_edges]; omega
    have hab_q : s(a, b) ∈ q.edges := by
      rw [← show q.edges[0]'h0_lt = s(a, b) by
        simpa [a, hb_eq, hi1, ha_eq] using q.getElem_edges h0_lt]
      exact List.getElem_mem h0_lt
    exact adj_liftGraph_of_ne ((P h).adj_of_mem_edges he)
      (fun h' ↦ hdisj h h₀ hne s(x, y) he (h' ▸ hab_q))
      (fun h' ↦ hdisj h h₀ hne s(x, y) he (h' ▸ hbc_mem_q))
  let r_ab (hi2 : 2 ≤ i) : G₁.Walk a b :=
    hb_eq ▸ (q.take i).transfer G₁ fun e he ↦ by
      rcases e with ⟨x, y⟩; rw [mem_edgeSet]
      exact adj_liftGraph_of_ne ((q.take i).adj_of_mem_edges he)
        (fun h' ↦ hab_not_q_of_ge2 hi2 (by
          rw [hq_edges_split, List.mem_append]
          exact Or.inl (by simpa [Walk.edges_take, h'] using he)))
        (fun h' ↦ hbc_not_take (h' ▸ he))
  have hr_edges : ∀ hi2 e, e ∈ (r_ab hi2).edges → e ∈ (q.take i).edges := fun hi2 e he ↦ by
    dsimp only [r_ab] at he
    cases hb_eq
    simpa [Walk.edges_transfer] using he
  have hr_len : ∀ hi2 : 2 ≤ i, (r_ab hi2).length = i := fun hi2 ↦ by
    dsimp only [r_ab]
    cases hb_eq
    rw [Walk.length_transfer, Walk.take_length]
    omega
  let P_dir := liftReduceWalkDir P h₀ q_new i hle_G0_G1 r_ab hother_G0 hother_G1_eq1
  let P' := liftSymmWalk P_dir
  have hP'_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P' h).IsPath := fun u v h ↦ by
    have hdir := liftReduceWalkDir_isPath P hpath h₀ q_G1.toPath.2 i hle_G0_G1 r_ab hother_G0
      hother_G1_eq1
    dsimp only [P']
    rcases liftSymmWalk_eq_or P_dir h with hQ | hQ <;> rw [hQ]
    · exact hdir h
    · exact (hdir h.symm).reverse
  have hdisj_dir := liftReduceWalkDir_disj P hpath hdisj h₀ hac_na rfl hq_new_edges
    (fun _ e he ↦ by
      rw [hq_edges_split, List.mem_append]; exact Or.inl (by simpa [Walk.edges_take] using he))
    (fun e he ↦ by
      rw [hq_edges_split, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr (by simpa [Walk.edges_drop] using he)))
    htake_drop_disj hle_G0_G1 r_ab hr_edges hother_G0 hother_G1_eq1
  have ⟨hlen0, hlen1⟩ := liftReduceWalkDir_len P hsymm hpath h₀ hq_new_len hle_G0_G1 r_ab
    hr_len hother_G0 hother_G1_eq1
  have hlen1_ge2 : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) → 2 ≤ i →
      s(a, b) ∈ (P h).edges → (P_dir h).length ≤ (P h).length + (i - 1) := fun u v h hs hi2 hm ↦ by
    simpa [hi2, hm] using hlen1 h hs
  have hlen1_le : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
      (¬ (2 ≤ i) ∨ s(a, b) ∉ (P h).edges) → (P_dir h).length ≤ (P h).length := fun u v h hs hn ↦ by
    have hle' := hlen1 h hs
    rcases hn with hi2 | hm
    · simpa [hi2] using hle'
    · by_cases hi2 : 2 ≤ i
      · simpa [hi2, hm] using hle'
      · simpa [hi2] using hle'
  exact ⟨G₁, isEdgeLiftStep_liftGraph hab hbc hac_ne hac_na, P', liftSymmWalk_symm P_dir,
    hP'_path, liftReduce_symm_disj P_dir hdisj_dir,
    liftReduce_measure_lt P hsymm hdisj h₀ hi_ge1 P_dir hlen0 hlen1_ge2 hlen1_le⟩

/-- Finite-pattern converse of the edge-lift equivalence (Abu-Khzam–Langston): every path-system
immersion of a finite graph `H` in `G` arises from a sequence of edge lifts and edge deletions. -/
theorem hasImmersion_imp_isEdgeLiftImmersion [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (himm : G.HasImmersion H) : IsEdgeLiftImmersion G H := by
  classical
  have := Fintype.ofFinite W
  have := Classical.decEq V
  have := Classical.decEq W
  have : DecidablePred (fun p : W × W ↦ H.Adj p.1 p.2) := Classical.decPred _
  rcases himm with ⟨f, hinj, P0, hsymm0, hpath0, hdisj0⟩
  let E := {p : W × W // H.Adj p.1 p.2}
  have hind : ∀ N : ℕ, ∀ (G' : SimpleGraph V)
      (P : ∀ ⦃u v : W⦄, H.Adj u v → G'.Walk (f u) (f v)),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) →
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) →
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) →
      (∑ p : E, (P p.2).length) ≤ N →
      ∃ G'' : SimpleGraph V, IsLiftOrDeleteSeq G' G'' ∧
        ∀ ⦃u v : W⦄, H.Adj u v → G''.Adj (f u) (f v) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro G' P hsymm hpath hdisj hmeas
      by_cases hall : ∀ ⦃u v : W⦄, H.Adj u v → G'.Adj (f u) (f v)
      · exact ⟨G', .refl G', hall⟩
      push Not at hall
      rcases hall with ⟨u₀, v₀, h₀, hna₀⟩
      obtain ⟨G₁, hstep, P', hP'_symm, hP'_path, hP'_disj, hmeas_lt⟩ :=
        liftReduce_step hinj P hsymm hpath hdisj h₀ hna₀
      obtain ⟨G'', hseq'', hadj''⟩ := ih (∑ p : E, (P' p.2).length)
        (lt_of_lt_of_le hmeas_lt hmeas) G₁ P' hP'_symm hP'_path hP'_disj le_rfl
      exact ⟨G'', .lift hstep hseq'', hadj''⟩
  obtain ⟨G'', hseq, hadj⟩ := hind (∑ p : E, (P0 p.2).length) G P0 hsymm0 hpath0 hdisj0 le_rfl
  exact ⟨f, G'', hinj, hseq, hadj⟩

/-- **Abu-Khzam–Langston Equivalence**: for every finite graph `H` and any graph `G`, `H` can be
obtained from `G` by a sequence of edge lifts and vertex/edge deletions if and only if `G` contains
an edge-disjoint path-system immersion of `H`. -/
theorem isEdgeLiftImmersion_iff_hasImmersion [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEdgeLiftImmersion G H ↔ G.HasImmersion H :=
  ⟨isEdgeLiftImmersion_imp_hasImmersion, hasImmersion_imp_isEdgeLiftImmersion⟩

end EdgeLiftImmersion

/-! ### 2. Topological Minors and Minor vs Immersion Incomparability -/

section OrderIncomparability

/-- Every topological minor of `G` yields an immersion of `H` in `G`. -/
theorem isTopologicalMinor_imp_hasImmersion {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsTopologicalMinor H G) : G.HasImmersion H :=
  h.hasStrongImmersion.hasImmersion

/-- `K_{1,4}` is a minor of `doubleStar 2 2` (contracting the central edge
`{.inl none, .inr none}`). -/
theorem isMinor_completeBipartiteGraph_one_four_doubleStar :
    IsMinor (completeBipartiteGraph (Fin 1) (Fin 4)) (doubleStar 2 2) := by
  let B : Fin 1 ⊕ Fin 4 → Set (Option (Fin 2) ⊕ Option (Fin 2))
    | .inl _ => {.inl none, .inr none}
    | .inr 0 => {.inl (some 0)}
    | .inr 1 => {.inl (some 1)}
    | .inr 2 => {.inr (some 0)}
    | .inr 3 => {.inr (some 1)}
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (a | b)
    · exact ⟨.inl none, by simp [B]⟩
    · fin_cases b <;> simp [B]
  · rintro (a | b)
    · have hadj : ((doubleStar 2 2).induce (B (.inl a))).Adj ⟨.inl none, by simp [B]⟩
          ⟨.inr none, by simp [B]⟩ :=
        show (doubleStar 2 2).Adj (.inl none) (.inr none) from by simp
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨.inl none, by simp [B]⟩⟩⟩
      rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact .refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact .refl _
    · fin_cases b <;> exact ⟨Preconnected.of_subsingleton⟩
  · rintro (a₁ | b₁) (a₂ | b₂) hne
    · exact False.elim (hne (congrArg Sum.inl (Subsingleton.elim a₁ a₂)))
    · fin_cases b₂ <;> simp [B]
    · fin_cases b₁ <;> simp [B]
    · fin_cases b₁ <;> fin_cases b₂ <;> first | exact False.elim (hne rfl) | simp [B]
  · rintro (a₁ | b₁) (a₂ | b₂) hadj
    · simp at hadj
    · fin_cases b₂
      · exact ⟨.inl none, by simp [B], .inl (some 0), by simp [B], by simp⟩
      · exact ⟨.inl none, by simp [B], .inl (some 1), by simp [B], by simp⟩
      · exact ⟨.inr none, by simp [B], .inr (some 0), by simp [B], by simp⟩
      · exact ⟨.inr none, by simp [B], .inr (some 1), by simp [B], by simp⟩
    · fin_cases b₁
      · exact ⟨.inl (some 0), by simp [B], .inl none, by simp [B], by simp⟩
      · exact ⟨.inl (some 1), by simp [B], .inl none, by simp [B], by simp⟩
      · exact ⟨.inr (some 0), by simp [B], .inr none, by simp [B], by simp⟩
      · exact ⟨.inr (some 1), by simp [B], .inr none, by simp [B], by simp⟩
    · simp at hadj

/-- `doubleStar 2 2` contains no immersion of `K_{1,4}` because its maximum degree is `3 < 4`. -/
theorem not_hasImmersion_completeBipartiteGraph_one_four_doubleStar :
    ¬ (doubleStar 2 2).HasImmersion (completeBipartiteGraph (Fin 1) (Fin 4)) := by
  classical
  rintro ⟨f, hf⟩
  have hdeg := hf.degree_le (.inl 0)
  have hK : (completeBipartiteGraph (Fin 1) (Fin 4)).degree (.inl 0) = 4 := by
    have hset : (completeBipartiteGraph (Fin 1) (Fin 4)).neighborFinset (.inl 0) =
        Finset.univ.image Sum.inr := by
      ext x; cases x <;> simp
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin]
  have hD : (doubleStar 2 2).degree (f (.inl 0)) ≤ 3 := by
    rcases f (.inl 0) with (_ | i) | (_ | j)
    · rw [degree_doubleStar_inl_none]
    · rw [degree_doubleStar_inl_some]; decide
    · rw [degree_doubleStar_inr_none]
    · rw [degree_doubleStar_inr_some]; decide
  omega

/-- `completeEquipartiteGraph 3 2` ($K_{2,2,2}$) contains a strong immersion of `K_5` (routing
two missing edges across the sixth vertex `(2, 1)`). -/
theorem hasStrongImmersion_top_five_completeEquipartiteGraph :
    (completeEquipartiteGraph 3 2).HasStrongImmersion (⊤ : SimpleGraph (Fin 5)) := by
  let f : Fin 5 → Fin 3 × Fin 2
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (2, 0)
  have hf : Function.Injective f := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | cases h
  have h0_6 : (completeEquipartiteGraph 3 2).Adj (0, 0) (2, 1) :=
    completeEquipartiteGraph_adj.mpr (by decide)
  have h6_1 : (completeEquipartiteGraph 3 2).Adj (2, 1) (0, 1) :=
    completeEquipartiteGraph_adj.mpr (by decide)
  have h2_6 : (completeEquipartiteGraph 3 2).Adj (1, 0) (2, 1) :=
    completeEquipartiteGraph_adj.mpr (by decide)
  have h6_3 : (completeEquipartiteGraph 3 2).Adj (2, 1) (1, 1) :=
    completeEquipartiteGraph_adj.mpr (by decide)
  let p01 : (completeEquipartiteGraph 3 2).Walk (0, 0) (0, 1) :=
    Walk.cons h0_6 (Walk.cons h6_1 .nil)
  let p23 : (completeEquipartiteGraph 3 2).Walk (1, 0) (1, 1) :=
    Walk.cons h2_6 (Walk.cons h6_3 .nil)
  have hadj_other : ∀ {u v : Fin 5}, u ≠ v →
      ¬ (u = 0 ∧ v = 1) → ¬ (u = 1 ∧ v = 0) →
      ¬ (u = 2 ∧ v = 3) → ¬ (u = 3 ∧ v = 2) →
      (completeEquipartiteGraph 3 2).Adj (f u) (f v) := by
    intro u v huv h01 h10 h23 h32
    fin_cases u <;> fin_cases v <;> first
      | exact (huv rfl).elim
      | exact (h01 ⟨rfl, rfl⟩).elim
      | exact (h10 ⟨rfl, rfl⟩).elim
      | exact (h23 ⟨rfl, rfl⟩).elim
      | exact (h32 ⟨rfl, rfl⟩).elim
      | exact completeEquipartiteGraph_adj.mpr (by dsimp [f]; decide)
  let P : ∀ ⦃u v : Fin 5⦄, (⊤ : SimpleGraph (Fin 5)).Adj u v →
      (completeEquipartiteGraph 3 2).Walk (f u) (f v) := fun u v h ↦
    if h01 : u = 0 ∧ v = 1 then h01.1 ▸ h01.2 ▸ p01
    else if h10 : u = 1 ∧ v = 0 then h10.1 ▸ h10.2 ▸ p01.reverse
    else if h23 : u = 2 ∧ v = 3 then h23.1 ▸ h23.2 ▸ p23
    else if h32 : u = 3 ∧ v = 2 then h32.1 ▸ h32.2 ▸ p23.reverse
    else (hadj_other h h01 h10 h23 h32).toWalk
  have hp01_path : p01.IsPath := by
    rw [Walk.isPath_def]; simp only [p01, Walk.support_cons, Walk.support_nil]; decide
  have hp23_path : p23.IsPath := by
    rw [Walk.isPath_def]; simp only [p23, Walk.support_cons, Walk.support_nil]; decide
  have hf_ne_21 : ∀ w : Fin 5, f w ≠ (2, 1) := by
    intro w; fin_cases w <;> decide
  refine ⟨f, IsStrongImmersion.of_unsymmetrized hf P ?_ ?_ ?_⟩
  · intro u v h
    dsimp only [P]
    split_ifs with h01 h10 h23 h32
    · rcases h01 with ⟨rfl, rfl⟩; exact hp01_path
    · rcases h10 with ⟨rfl, rfl⟩; exact hp01_path.reverse
    · rcases h23 with ⟨rfl, rfl⟩; exact hp23_path
    · rcases h32 with ⟨rfl, rfl⟩; exact hp23_path.reverse
    · exact Walk.IsPath.of_adj _
  · intro u v h w hw
    dsimp only [P] at hw
    split_ifs at hw with h01 h10 h23 h32
    · rcases h01 with ⟨rfl, rfl⟩
      simp only [p01, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw | hw
      · left; exact hf hw
      · exact False.elim (hf_ne_21 w hw)
      · right; exact hf hw
    · rcases h10 with ⟨rfl, rfl⟩
      rw [Walk.support_reverse, List.mem_reverse] at hw
      simp only [p01, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw | hw
      · right; exact hf hw
      · exact False.elim (hf_ne_21 w hw)
      · left; exact hf hw
    · rcases h23 with ⟨rfl, rfl⟩
      simp only [p23, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw | hw
      · left; exact hf hw
      · exact False.elim (hf_ne_21 w hw)
      · right; exact hf hw
    · rcases h32 with ⟨rfl, rfl⟩
      rw [Walk.support_reverse, List.mem_reverse] at hw
      simp only [p23, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw | hw
      · right; exact hf hw
      · exact False.elim (hf_ne_21 w hw)
      · left; exact hf hw
    · simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      exact hw.imp (fun h' ↦ hf h') (fun h' ↦ hf h')
  · have hclass : ∀ {u v : Fin 5} (h : (⊤ : SimpleGraph (Fin 5)).Adj u v)
        {e : Sym2 (Fin 3 × Fin 2)},
        e ∈ (P h).edges →
          (s(u, v) = s(0, 1) ∧ (e = s((0, 0), (2, 1)) ∨ e = s((0, 1), (2, 1)))) ∨
          (s(u, v) = s(2, 3) ∧ (e = s((1, 0), (2, 1)) ∨ e = s((1, 1), (2, 1)))) ∨
          (e = s(f u, f v) ∧ (2, 1) ∉ e) := by
      intro u v h e he
      dsimp only [P] at he
      split_ifs at he with h01 h10 h23 h32
      · rcases h01 with ⟨rfl, rfl⟩
        simp only [p01, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        exact Or.inl ⟨rfl, he.imp id (fun h' ↦ h'.trans Sym2.eq_swap)⟩
      · rcases h10 with ⟨rfl, rfl⟩
        rw [Walk.edges_reverse, List.mem_reverse] at he
        simp only [p01, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        exact Or.inl ⟨Sym2.eq_swap, he.imp id (fun h' ↦ h'.trans Sym2.eq_swap)⟩
      · rcases h23 with ⟨rfl, rfl⟩
        simp only [p23, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        exact Or.inr (Or.inl ⟨rfl, he.imp id (fun h' ↦ h'.trans Sym2.eq_swap)⟩)
      · rcases h32 with ⟨rfl, rfl⟩
        rw [Walk.edges_reverse, List.mem_reverse] at he
        simp only [p23, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        exact Or.inr (Or.inl ⟨Sym2.eq_swap, he.imp id (fun h' ↦ h'.trans Sym2.eq_swap)⟩)
      · simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        refine Or.inr (Or.inr ⟨he, ?_⟩)
        rw [he, Sym2.mem_iff]
        rintro (h' | h')
        · exact hf_ne_21 u h'.symm
        · exact hf_ne_21 v h'.symm
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
    rcases hclass h₁ he₁ with ⟨hs₁, h21_₁⟩ | ⟨hs₁, h21_₁⟩ | ⟨heq₁, hno₁⟩ <;>
      rcases hclass h₂ he₂ with ⟨hs₂, h21_₂⟩ | ⟨hs₂, h21_₂⟩ | ⟨heq₂, hno₂⟩
    · exact hne (hs₁.trans hs₂.symm)
    · rcases h21_₁ with rfl | rfl <;> rcases h21_₂ with h' | h' <;>
        rw [Sym2.eq_iff] at h' <;> revert h' <;> decide
    · apply hno₂; rcases h21_₁ with rfl | rfl <;> simp
    · rcases h21_₁ with rfl | rfl <;> rcases h21_₂ with h' | h' <;>
        rw [Sym2.eq_iff] at h' <;> revert h' <;> decide
    · exact hne (hs₁.trans hs₂.symm)
    · apply hno₂; rcases h21_₁ with rfl | rfl <;> simp
    · apply hno₁; rcases h21_₂ with rfl | rfl <;> simp
    · apply hno₁; rcases h21_₂ with rfl | rfl <;> simp
    · exact hne (Sym2.map.injective hf (heq₁.symm.trans heq₂))

/-- `K_5` is not a minor of `completeEquipartiteGraph 3 2` ($K_{2,2,2}$): among 5 disjoint
nonempty branch sets in 6 vertices, at least 4 are singletons whose pairwise adjacencies force 4
distinct parts in `Fin 3`. -/
theorem not_isMinor_top_five_completeEquipartiteGraph :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (completeEquipartiteGraph 3 2) := by
  classical
  rintro ⟨B, hB⟩
  let fB : Fin 5 → Finset (Fin 3 × Fin 2) := fun k ↦ Finset.univ.filter (· ∈ B k)
  have hdisj : Pairwise (fun i j ↦ Disjoint (fB i) (fB j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact Set.disjoint_left.mp (hB.disjoint hij) hx₁ hx₂
  have hsum_le : ∑ k : Fin 5, (fB k).card ≤ 6 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    exact (Finset.card_le_univ _).trans (by decide)
  have hge1 : ∀ k : Fin 5, 1 ≤ (fB k).card := fun k ↦ by
    obtain ⟨x, hx⟩ := hB.nonempty k
    exact Finset.card_pos.mpr ⟨x, by simp [fB, hx]⟩
  let S : Finset (Fin 5) := Finset.univ.filter fun k ↦ (fB k).card = 1
  have hS_ge4 : 4 ≤ S.card := by
    by_contra hlt
    have hge2 : 2 ≤ (Finset.univ \ S).card := by
      have : S.card + (Finset.univ \ S).card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        omega
      omega
    have hge2_el : ∀ k ∈ Finset.univ \ S, 2 ≤ (fB k).card := fun k hk ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter] at hk
      have := hge1 k
      omega
    have hsum_ge : 7 ≤ ∑ k : Fin 5, (fB k).card := by
      have hpart := Finset.sum_sdiff (f := fun k ↦ (fB k).card) (Finset.subset_univ S)
      have hs1 : S.card ≤ ∑ k ∈ S, (fB k).card := by
        calc S.card = ∑ _k ∈ S, 1 := by simp
          _ ≤ ∑ k ∈ S, (fB k).card := Finset.sum_le_sum fun k _ ↦ hge1 k
      have hs2 : 2 * (Finset.univ \ S).card ≤ ∑ k ∈ Finset.univ \ S, (fB k).card := by
        calc 2 * (Finset.univ \ S).card = ∑ _k ∈ Finset.univ \ S, 2 := by simp [mul_comm]
          _ ≤ ∑ k ∈ Finset.univ \ S, (fB k).card := Finset.sum_le_sum hge2_el
      have hcard_sum : S.card + (Finset.univ \ S).card = 5 := by
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        omega
      omega
    omega
  have hex_rep : ∀ k : S, ∃! x, x ∈ fB k.1 := fun k ↦ by
    have hk := (Finset.mem_filter.mp k.2).2
    exact Finset.card_eq_one.mp hk |>.elim fun x hx ↦ ⟨x, by simp [hx], fun y hy ↦ by
      simp only [hx, Finset.mem_singleton] at hy; exact hy⟩
  let g : S → Fin 3 := fun k ↦ (hex_rep k).choose.1
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hEq
    by_contra hne
    have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hne_val
    have h1 := (hex_rep k₁).choose_spec
    have h2 := (hex_rep k₂).choose_spec
    have hxk₁ : x = (hex_rep k₁).choose := h1.2 x (by simp [fB, hx])
    have hyk₂ : y = (hex_rep k₂).choose := h2.2 y (by simp [fB, hy])
    rw [hxk₁, hyk₂, completeEquipartiteGraph_adj] at hadj
    exact hadj hEq
  have hle3 : S.card ≤ 3 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
  omega

/-- **Incomparability of the minor and immersion orders**: there exist finite simple graphs
`(G₁, H₁)` with `H₁` a minor of `G₁` but not immersed in `G₁`, and `(G₂, H₂)` with `H₂` immersed
in `G₂` but not a minor of `G₂`. -/
theorem minor_and_immersion_incomparable :
    (∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      IsMinor H G ∧ ¬ G.HasImmersion H) ∧
    (∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.HasImmersion H ∧ ¬ IsMinor H G) :=
  ⟨⟨Option (Fin 2) ⊕ Option (Fin 2), Fin 1 ⊕ Fin 4, inferInstance, inferInstance, doubleStar 2 2,
    completeBipartiteGraph (Fin 1) (Fin 4),
    isMinor_completeBipartiteGraph_one_four_doubleStar,
    not_hasImmersion_completeBipartiteGraph_one_four_doubleStar⟩,
   ⟨Fin 3 × Fin 2, Fin 5, inferInstance, inferInstance, completeEquipartiteGraph 3 2,
    (⊤ : SimpleGraph (Fin 5)),
    hasStrongImmersion_top_five_completeEquipartiteGraph.hasImmersion,
    not_isMinor_top_five_completeEquipartiteGraph⟩⟩

end OrderIncomparability

/-! ### 3. Conjecture Equivalence and $\ell = 1$ Edge-Lift Split-Biclique Verification -/

section ConjectureSpecializations

private lemma eq_top_of_indepNum_le_one_local {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 1) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hna
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have h2 : 2 ≤ G.indepNum := by
    simpa [Finset.card_pair hne] using hind.card_le_indepNum
  omega

/-- Equivalence of the $\alpha(G) \le 2$ form of Vergara's $n$-conjecture with
`SimpleGraph.VergaraNConjecture` ($\alpha(G) = 2$): graphs with $\alpha(G) \le 1$ are complete and
trivially contain $K_n$ and hence $K_{\lceil n/2 \rceil}$. -/
theorem conjecture1_3_le_two_iff_vergaraNConjecture :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum ≤ 2 → G.HasCliqueImmersion ((n + 1) / 2)) ↔
      VergaraNConjecture := by
  refine ⟨fun h n G hα ↦ h n G hα.le, fun h n G hα ↦ ?_⟩
  by_cases h2 : G.indepNum = 2
  · exact h n G h2
  · have htop : G = ⊤ := eq_top_of_indepNum_le_one_local (by omega)
    subst htop
    exact HasCliqueImmersion.of_le_cliqueNum (by simp only [cliqueNum_top, Nat.card_fin]; omega)

/-- Equivalence of Vergara's $\chi$-conjecture and $n$-conjecture in the $\alpha(G) \le 2$
formulation. -/
theorem vergara_chi_le_two_iff_n_le_two :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.indepNum ≤ 2 → G.HasCliqueImmersion G.chromaticNumber.toNat) ↔
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.indepNum ≤ 2 → G.HasCliqueImmersion ((n + 1) / 2)) := by
  rw [conjecture1_3_le_two_iff_vergaraNConjecture, ← vergaraChiConjecture_iff_vergaraNConjecture]
  exact ⟨fun h n G hα ↦ h n G hα.le, fun h n G hα ↦ h.hasCliqueImmersion_of_indepNum_le_two hα⟩

/-- Unconditional $\ell = 1$ edge-lift verification of the split-biclique immersion conjecture:
every finite simple graph with chromatic number at least `2` admits an edge-lift immersion of
`splitBiclique 1 (χ(G).toNat - 1)`. -/
theorem isEdgeLiftImmersion_splitBiclique_one_sub_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (hχ : 2 ≤ G.chromaticNumber.toNat) :
    IsEdgeLiftImmersion G (splitBiclique 1 (G.chromaticNumber.toNat - 1)) :=
  (isEdgeLiftImmersion_iff_hasImmersion G _).mpr
    (hasStrongTotallyOddImmersion_splitBiclique_one_sub_one G hχ).hasImmersion

end ConjectureSpecializations

end Papers.arxiv_2412_04522
