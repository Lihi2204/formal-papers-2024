module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suei-Wen Chen, "A Fuzzy Decomposition
   Method to Establish Functional Inequalities", arXiv:2410.17301,
   https://arxiv.org/abs/2410.17301. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17301.FunctionalInequalities
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Quotient

/-!
# Glued Two-Copy Graph Construction and Simple Random Walk

Formalization of the glued-graph construction and simple random walk from Example 2.1
(Section 2, lines 163–237 and Figure 1) of Suei-Wen Chen, *A Fuzzy Decomposition Method to
Establish Functional Inequalities* (`arXiv:2410.17301`):

- Independent vertex subsets $H \subseteq V$ of a simple graph $G$ (`IsIndepVertexSet`).
- Quotient vertex set $\mathcal{G} = (V \times \mathrm{Fin}\,2) / {\equiv}$ identifying $(h, 0)$
  with $(h, 1)$ for $h \in H$ (`gluedSetoid`, `GluedVertex`, `gluedMk`).
- Glued graph structure `gluedGraph G H` retaining both copies of $G$ and adding cross-edges
  between $(x, 0)$ and $(x, 1)$ for $x \in V \setminus H$.
- Exact vertex degrees $d_{\mathcal{G}}(x) = 2 d_G(x)$ for $x \in H$ and $d_G(x) + 1$ for
  $x \notin H$, total degree $D_{\mathcal{G}} = 2 D_G + 2 |V \setminus H|$, and preservation of
  connectedness.
- Reversible continuous-time simple random walk generator `srwGen` and stationary distribution
  `srwStationaryDist`.
- Concrete 5-vertex graph `fiveVertexGraph` with glued subset `fiveVertexGluedSet = {0, 2}` from
  Figure 1.

## Main declarations

- `Papers.arxiv_2410_17301.IsIndepVertexSet`: independence of $H \subseteq V$ in $G$.
- `Papers.arxiv_2410_17301.GluedVertex`, `Papers.arxiv_2410_17301.gluedMk`,
  `Papers.arxiv_2410_17301.gluedGraph`: quotient vertex type and glued graph.
- `Papers.arxiv_2410_17301.degree_gluedGraph`,
  `Papers.arxiv_2410_17301.sum_degree_gluedGraph`,
  `Papers.arxiv_2410_17301.gluedGraph_connected`: degree formulas and connectivity.
- `Papers.arxiv_2410_17301.srwStationaryDist`, `Papers.arxiv_2410_17301.srwGen`:
  simple random walk stationary distribution and generator.
- `Papers.arxiv_2410_17301.fiveVertexGraph`, `Papers.arxiv_2410_17301.fiveVertexGluedSet`:
  concrete 5-vertex example from Figure 1.

## Source correspondence

`main.tex` (`arXiv:2410.17301`):
- Section 2, Example 2.1 (lines 163–237, Figure 1): `IsIndepVertexSet`, `GluedVertex`,
  `gluedGraph`, `degree_gluedGraph`, `sum_degree_gluedGraph`, `gluedGraph_connected`,
  `srwStationaryDist`, `srwGen`, `fiveVertexGraph`, `fiveVertexGluedSet`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2410_17301

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### 1. Independent Subsets and Quotient Vertex Set -/

section GluedVertexDefs

variable {V : Type*}

/-- A subset $H \subseteq V$ is independent in $G$ if no vertex of $H$ has a neighbor in $H$
(Section 2, Example 2.1, line 164: $N_G(x) \cap H = \varnothing$ for $x \in H$). -/
def IsIndepVertexSet (G : SimpleGraph V) (H : Set V) : Prop :=
  ∀ ⦃x : V⦄, x ∈ H → ∀ ⦃y : V⦄, y ∈ H → ¬G.Adj x y

/-- Definitional unfolding of `IsIndepVertexSet`. -/
lemma isIndepVertexSet_iff {G : SimpleGraph V} {H : Set V} :
    IsIndepVertexSet G H ↔ ∀ ⦃x : V⦄, x ∈ H → ∀ ⦃y : V⦄, y ∈ H → ¬G.Adj x y :=
  Iff.rfl

/-- Equivalence relation on $V \times \mathrm{Fin}\,2$ identifying $(x, 0)$ and $(x, 1)$ when
$x \in H$ (Section 2, Example 2.1, line 164). -/
def gluedRel (H : Set V) (p q : V × Fin 2) : Prop :=
  p = q ∨ (p.1 = q.1 ∧ p.1 ∈ H)

/-- The setoid on $V \times \mathrm{Fin}\,2$ induced by `gluedRel H`. -/
def gluedSetoid (H : Set V) : Setoid (V × Fin 2) where
  r := gluedRel H
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩
      trans := by
        rintro p q r (rfl | ⟨h1, h2⟩) hqr
        · exact hqr
        · rcases hqr with rfl | ⟨h3, _⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1.trans h3, h2⟩ }

/-- Decidability of `gluedSetoid H` when equality on `V` and membership in `H` are decidable. -/
instance decidableRelGluedSetoid [DecidableEq V] (H : Set V) [DecidablePred (· ∈ H)] :
    DecidableRel (gluedSetoid H).r :=
  fun p q ↦ inferInstanceAs (Decidable (p = q ∨ (p.1 = q.1 ∧ p.1 ∈ H)))

/-- Quotient vertex set $\mathcal{G} = (V \times \mathrm{Fin}\,2) / {\equiv}$. -/
def GluedVertex (H : Set V) : Type _ :=
  Quotient (gluedSetoid H)

/-- Finite instance on `GluedVertex H`. -/
noncomputable instance fintypeGluedVertex [Fintype V] (H : Set V) : Fintype (GluedVertex H) := by
  classical
  exact Quotient.fintype (gluedSetoid H)

/-- Decidable equality on `GluedVertex H`. -/
noncomputable instance decidableEqGluedVertex (H : Set V) : DecidableEq (GluedVertex H) := by
  classical
  exact inferInstance

/-- Canonical projection $V \times \mathrm{Fin}\,2 \to \mathrm{GluedVertex}\,H$. -/
def gluedMk (H : Set V) (x : V) (i : Fin 2) : GluedVertex H :=
  Quotient.mk (gluedSetoid H) (x, i)

/-- Equality characterization for `gluedMk H x i = gluedMk H y j`. -/
theorem gluedMk_eq_iff {H : Set V} {x y : V} {i j : Fin 2} :
    gluedMk H x i = gluedMk H y j ↔ (x = y ∧ i = j) ∨ (x = y ∧ x ∈ H) := by
  change Quotient.mk (gluedSetoid H) (x, i) = Quotient.mk (gluedSetoid H) (y, j) ↔ _
  rw [Quotient.eq]
  change gluedRel H (x, i) (y, j) ↔ _
  simp only [gluedRel, Prod.mk.injEq]

/-- Glued vertices $h \in H$ have identical images across both copies. -/
@[simp]
theorem gluedMk_zero_eq_one {H : Set V} {h : V} (hh : h ∈ H) :
    gluedMk H h 0 = gluedMk H h 1 :=
  gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hh⟩)

/-- For $x \notin H$, `gluedMk H x i = gluedMk H y j` implies $x = y$ and $i = j$. -/
theorem gluedMk_inj_of_not_mem {H : Set V} {x y : V} {i j : Fin 2} (hx : x ∉ H) :
    gluedMk H x i = gluedMk H y j ↔ x = y ∧ i = j := by
  rw [gluedMk_eq_iff]
  constructor
  · rintro (h | ⟨_, hmem⟩)
    · exact h
    · exact absurd hmem hx
  · exact Or.inl

/-- Every element of `GluedVertex H` has a representative `(x, i)`. -/
theorem exists_gluedMk {H : Set V} (u : GluedVertex H) :
    ∃ (x : V) (i : Fin 2), u = gluedMk H x i := by
  obtain ⟨⟨x, i⟩⟩ := u
  exact ⟨x, i, rfl⟩

/-- Induction principle for `GluedVertex H`. -/
theorem gluedVertex_ind {H : Set V} {P : GluedVertex H → Prop}
    (mk : ∀ (x : V) (i : Fin 2), P (gluedMk H x i)) (u : GluedVertex H) :
    P u := by
  obtain ⟨x, i, rfl⟩ := exists_gluedMk u
  exact mk x i

/-- Underlying base vertex in $V$ of a quotient vertex (well-defined because `gluedRel`
preserves the first coordinate). -/
def gluedBase (H : Set V) : GluedVertex H → V :=
  Quotient.lift Prod.fst fun _ _ h ↦ by
    rcases h with rfl | ⟨h1, _⟩
    · rfl
    · exact h1

/-- Evaluation of `gluedBase` on `gluedMk`. -/
@[simp]
theorem gluedBase_mk (H : Set V) (x : V) (i : Fin 2) :
    gluedBase H (gluedMk H x i) = x :=
  rfl

end GluedVertexDefs

/-! ### 2. Glued Graph Structure and Degrees -/

section GluedGraphDefs

variable {V : Type*}

/-- Glued graph $\mathcal{G}$ on `GluedVertex H` consisting of two copies of $G$ glued along
$H$, together with edges between $(x, 0)$ and $(x, 1)$ for $x \in V \setminus H$ (Section 2,
Example 2.1, line 164). -/
def gluedGraph (G : SimpleGraph V) (H : Set V) : SimpleGraph (GluedVertex H) where
  Adj u w :=
    u ≠ w ∧ ∃ (x y : V) (i j : Fin 2),
      u = gluedMk H x i ∧ w = gluedMk H y j ∧
        ((i = j ∧ G.Adj x y) ∨ (x = y ∧ x ∉ H ∧ i ≠ j))
  symm := ⟨by
    rintro u w ⟨hne, x, y, i, j, rfl, rfl, hcase⟩
    refine ⟨hne.symm, y, x, j, i, rfl, rfl, ?_⟩
    rcases hcase with ⟨hij, hadj⟩ | ⟨hxy, hxH, hij⟩
    · exact Or.inl ⟨hij.symm, (G.adj_comm x y).mp hadj⟩
    · exact Or.inr ⟨hxy.symm, hxy ▸ hxH, hij.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit adjacency criterion between `gluedMk H x i` and `gluedMk H y j`. -/
theorem gluedGraph_adj_mk_iff (G : SimpleGraph V) (H : Set V) (x y : V) (i j : Fin 2) :
    (gluedGraph G H).Adj (gluedMk H x i) (gluedMk H y j) ↔
      (G.Adj x y ∧ (i = j ∨ x ∈ H ∨ y ∈ H)) ∨ (x = y ∧ x ∉ H ∧ i ≠ j) := by
  constructor
  · rintro ⟨_, x', y', i', j', hx', hy', hcase⟩
    have hxx' : x = x' := congrArg (gluedBase H) hx'
    have hyy' : y = y' := congrArg (gluedBase H) hy'
    subst hxx' hyy'
    rcases hcase with ⟨hij', hadj⟩ | ⟨rfl, hxH, hij'⟩
    · refine Or.inl ⟨hadj, ?_⟩
      rcases gluedMk_eq_iff.mp hx' with ⟨_, rfl⟩ | ⟨_, hxH⟩
      · rcases gluedMk_eq_iff.mp hy' with ⟨_, rfl⟩ | ⟨_, hyH⟩
        · exact Or.inl hij'
        · exact Or.inr (Or.inr hyH)
      · exact Or.inr (Or.inl hxH)
    · have hii' : i = i' := ((gluedMk_inj_of_not_mem hxH).mp hx').2
      have hjj' : j = j' := ((gluedMk_inj_of_not_mem hxH).mp hy').2
      subst hii' hjj'
      exact Or.inr ⟨rfl, hxH, hij'⟩
  · rintro (⟨hadj, hcond⟩ | ⟨rfl, hxH, hij⟩)
    · have hne : gluedMk H x i ≠ gluedMk H y j := by
        intro heq
        have hxy : x = y := congrArg (gluedBase H) heq
        subst hxy
        exact G.loopless.irrefl _ hadj
      refine ⟨hne, ?_⟩
      rcases hcond with rfl | hxH | hyH
      · exact ⟨x, y, i, i, rfl, rfl, Or.inl ⟨rfl, hadj⟩⟩
      · exact ⟨x, y, j, j, gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hxH⟩), rfl, Or.inl ⟨rfl, hadj⟩⟩
      · exact ⟨x, y, i, i, rfl, gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hyH⟩), Or.inl ⟨rfl, hadj⟩⟩
    · have hne : gluedMk H x i ≠ gluedMk H x j := fun heq ↦
        hij ((gluedMk_inj_of_not_mem hxH).mp heq).2
      exact ⟨hne, x, x, i, j, rfl, rfl, Or.inr ⟨rfl, hxH, hij⟩⟩

/-- Decidable adjacency for `gluedGraph G H` when equality on `V`, adjacency in `G`, and
membership in `H` are decidable. -/
instance decidableRelGluedGraphAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Set V) [DecidablePred (· ∈ H)] :
    DecidableRel (gluedGraph G H).Adj :=
  fun u w ↦ Quotient.recOnSubsingleton₂ u w fun p q ↦
    decidable_of_iff' _ (gluedGraph_adj_mk_iff G H p.1 q.1 p.2 q.2)

/-- Adjacency within the same copy $i$ holds iff $G.\mathrm{Adj}\,x\,y$. -/
theorem gluedGraph_adj_same_copy (G : SimpleGraph V) (H : Set V) {x y : V} (i : Fin 2) :
    (gluedGraph G H).Adj (gluedMk H x i) (gluedMk H y i) ↔ G.Adj x y := by
  rw [gluedGraph_adj_mk_iff]
  constructor
  · rintro (⟨hadj, _⟩ | ⟨_, _, hij⟩)
    · exact hadj
    · exact absurd rfl hij
  · intro hadj
    exact Or.inl ⟨hadj, Or.inl rfl⟩

/-- Adjacency across different copies $i \ne j$ holds iff $(x = y \notin H)$ or
$(G.\mathrm{Adj}\,x\,y \land (x \in H \lor y \in H))$. -/
theorem gluedGraph_adj_diff_copy (G : SimpleGraph V) (H : Set V) {x y : V} {i j : Fin 2}
    (hij : i ≠ j) :
    (gluedGraph G H).Adj (gluedMk H x i) (gluedMk H y j) ↔
      (G.Adj x y ∧ (x ∈ H ∨ y ∈ H)) ∨ (x = y ∧ x ∉ H) := by
  rw [gluedGraph_adj_mk_iff]
  constructor
  · rintro (⟨hadj, hcond⟩ | ⟨hxy, hxH, _⟩)
    · rcases hcond with rfl | hxH | hyH
      · exact absurd rfl hij
      · exact Or.inl ⟨hadj, Or.inl hxH⟩
      · exact Or.inl ⟨hadj, Or.inr hyH⟩
    · exact Or.inr ⟨hxy, hxH⟩
  · rintro (⟨hadj, hxH | hyH⟩ | ⟨hxy, hxH⟩)
    · exact Or.inl ⟨hadj, Or.inr (Or.inl hxH)⟩
    · exact Or.inl ⟨hadj, Or.inr (Or.inr hyH)⟩
    · exact Or.inr ⟨hxy, hxH, hij⟩

/-- Connectedness of `G` implies connectedness of `gluedGraph G H`. -/
theorem gluedGraph_connected {G : SimpleGraph V} (hG : G.Connected) (H : Set V) :
    (gluedGraph G H).Connected := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty (GluedVertex H) := ⟨gluedMk H v₀ 0⟩
  have hcopy : ∀ (x : V) (i : Fin 2),
      (gluedGraph G H).Reachable (gluedMk H x 0) (gluedMk H x i) := by
    intro x i
    rcases i with ⟨_ | _ | i, hi⟩
    · exact Reachable.refl _
    · change (gluedGraph G H).Reachable (gluedMk H x 0) (gluedMk H x 1)
      by_cases hxH : x ∈ H
      · rw [gluedMk_zero_eq_one hxH]
      · exact Adj.reachable ((gluedGraph_adj_diff_copy G H (by decide : (0 : Fin 2) ≠ 1)).mpr
          (Or.inr ⟨rfl, hxH⟩))
    · omega
  have hbase : ∀ x y : V, (gluedGraph G H).Reachable (gluedMk H x 0) (gluedMk H y 0) := by
    intro x y
    obtain ⟨p⟩ := hG x y
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hadj _ ih =>
      exact ((gluedGraph_adj_same_copy G H 0).mpr hadj).reachable.trans ih
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨x, i, rfl⟩ := exists_gluedMk u
  obtain ⟨y, j, rfl⟩ := exists_gluedMk w
  exact (hcopy x i).symm.trans ((hbase x y).trans (hcopy y j))

section Degrees

variable [Fintype V] (G : SimpleGraph V) (H : Set V)

/-- Degree formula in `gluedGraph G H` when $H$ is an independent set (Section 2, Example 2.1,
lines 231–236): $d_{\mathcal{G}}(x) = 2 d_G(x)$ if $x \in H$ and $d_G(x) + 1$ otherwise. -/
theorem degree_gluedGraph {H : Set V} (hH : IsIndepVertexSet G H) (x : V) (i : Fin 2) :
    by
      classical
      exact (gluedGraph G H).degree (gluedMk H x i) =
        if x ∈ H then 2 * G.degree x else G.degree x + 1 := by
  classical
  by_cases hxH : x ∈ H
  · simp only [hxH, ↓reduceIte]
    have hbij : ((G.neighborFinset x) ×ˢ (univ : Finset (Fin 2))).image
        (fun p : V × Fin 2 ↦ gluedMk H p.1 p.2) =
        (gluedGraph G H).neighborFinset (gluedMk H x i) := by
      ext u
      simp only [mem_image, mem_product, mem_neighborFinset, mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨y, j, hadj, rfl⟩
        exact (gluedGraph_adj_mk_iff G H x y i j).mpr (Or.inl ⟨hadj, Or.inr (Or.inl hxH)⟩)
      · intro hadj
        obtain ⟨y, j, rfl⟩ := exists_gluedMk u
        rcases (gluedGraph_adj_mk_iff G H x y i j).mp hadj with ⟨hxy, _⟩ | ⟨_, hxnot, _⟩
        · exact ⟨y, j, hxy, rfl⟩
        · exact absurd hxH hxnot
    have hinj : Set.InjOn (fun p : V × Fin 2 ↦ gluedMk H p.1 p.2)
        ((G.neighborFinset x) ×ˢ (univ : Finset (Fin 2))) := by
      rintro ⟨y₁, j₁⟩ hp₁ ⟨y₂, j₂⟩ hp₂ heq
      rw [Set.mem_prod, Finset.mem_coe, mem_neighborFinset] at hp₁ hp₂
      have hy₁H : y₁ ∉ H := fun hy₁ ↦ hH hxH hy₁ hp₁.1
      obtain ⟨rfl, rfl⟩ := (gluedMk_inj_of_not_mem hy₁H).mp heq
      rfl
    rw [← card_neighborFinset_eq_degree, ← hbij,
      card_image_of_injOn (by simpa [Finset.coe_product] using hinj),
      card_product, card_neighborFinset_eq_degree, card_fin]
    ring
  · simp only [hxH, ↓reduceIte]
    have hsub : (G.neighborFinset x).image (fun y : V ↦ gluedMk H y i) =
        ((gluedGraph G H).neighborFinset (gluedMk H x i)).erase (gluedMk H x (1 - i)) := by
      ext u
      simp only [mem_erase, ne_eq, mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨y, hadj, rfl⟩
        refine ⟨?_, (gluedGraph_adj_same_copy G H i).mpr hadj⟩
        intro heq
        have hyx : y = x := congrArg (gluedBase H) heq
        subst hyx
        exact G.loopless.irrefl _ hadj
      · rintro ⟨hne, hadj⟩
        obtain ⟨y, j, rfl⟩ := exists_gluedMk u
        rcases (gluedGraph_adj_mk_iff G H x y i j).mp hadj with ⟨hxy, hcond⟩ | ⟨rfl, _, hij⟩
        · rcases hcond with rfl | hxH' | hyH
          · exact ⟨y, hxy, rfl⟩
          · exact absurd hxH' hxH
          · exact ⟨y, hxy, gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hyH⟩)⟩
        · exfalso
          apply hne
          fin_cases i <;> fin_cases j <;> simp_all
    have hmem_other : gluedMk H x (1 - i) ∈
        (gluedGraph G H).neighborFinset (gluedMk H x i) := by
      rw [mem_neighborFinset]
      refine (gluedGraph_adj_diff_copy G H ?_).mpr (Or.inr ⟨rfl, hxH⟩)
      fin_cases i <;> decide
    have hinj : Set.InjOn (fun y : V ↦ gluedMk H y i) (G.neighborFinset x) := by
      intro y₁ _ y₂ _ heq
      exact congrArg (gluedBase H) heq
    rw [← card_neighborFinset_eq_degree,
      ← card_erase_add_one hmem_other, ← hsub, card_image_of_injOn hinj,
      card_neighborFinset_eq_degree]

/-- Total degree identity $D_{\mathcal{G}} = 2 D_G + 2 |V \setminus H|$ (Section 2, Example 2.1,
line 237). -/
theorem sum_degree_gluedGraph {H : Set V} (hH : IsIndepVertexSet G H) :
    by
      classical
      exact ∑ u : GluedVertex H, (gluedGraph G H).degree u =
        2 * ∑ x : V, G.degree x + 2 * (univ.filter (fun x : V ↦ x ∉ H)).card := by
  classical
  let sH : Finset (GluedVertex H) := (univ.filter (fun x : V ↦ x ∈ H)).image (fun x ↦ gluedMk H x 0)
  let s0 : Finset (GluedVertex H) := (univ.filter (fun x : V ↦ x ∉ H)).image (fun x ↦ gluedMk H x 0)
  let s1 : Finset (GluedVertex H) := (univ.filter (fun x : V ↦ x ∉ H)).image (fun x ↦ gluedMk H x 1)
  have huniv : (univ : Finset (GluedVertex H)) = sH ∪ (s0 ∪ s1) := by
    ext u
    simp only [mem_univ, true_iff, mem_union, mem_image, mem_filter, true_and, sH, s0, s1]
    obtain ⟨x, i, rfl⟩ := exists_gluedMk u
    by_cases hxH : x ∈ H
    · exact Or.inl ⟨x, hxH, gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hxH⟩)⟩
    · fin_cases i
      · exact Or.inr (Or.inl ⟨x, hxH, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hxH, rfl⟩)
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    simp only [mem_image, mem_filter, mem_univ, true_and, s0, s1] at hu0 hu1
    obtain ⟨x, hxH, rfl⟩ := hu0
    obtain ⟨y, _, heq⟩ := hu1
    obtain ⟨_, h01⟩ := (gluedMk_inj_of_not_mem hxH).mp heq.symm
    exact absurd h01 (by decide)
  have hdisjH : Disjoint sH (s0 ∪ s1) := by
    rw [Finset.disjoint_left]
    intro u huH hu01
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, sH, s0, s1] at huH hu01
    obtain ⟨x, hxH, rfl⟩ := huH
    rcases hu01 with ⟨y, hyH, heq⟩ | ⟨y, hyH, heq⟩
    · have hxy : x = y := congrArg (gluedBase H) heq.symm
      exact hyH (hxy ▸ hxH)
    · have hxy : x = y := congrArg (gluedBase H) heq.symm
      exact hyH (hxy ▸ hxH)
  have hinjH : Set.InjOn (fun x : V ↦ gluedMk H x 0) (univ.filter (fun x : V ↦ x ∈ H)) :=
    fun _ _ _ _ h ↦ congrArg (gluedBase H) h
  have hinj0 : Set.InjOn (fun x : V ↦ gluedMk H x 0) (univ.filter (fun x : V ↦ x ∉ H)) :=
    fun _ _ _ _ h ↦ congrArg (gluedBase H) h
  have hinj1 : Set.InjOn (fun x : V ↦ gluedMk H x 1) (univ.filter (fun x : V ↦ x ∉ H)) :=
    fun _ _ _ _ h ↦ congrArg (gluedBase H) h
  rw [huniv, sum_union hdisjH, sum_union hdisj01]
  simp only [sH, s0, s1, sum_image hinjH, sum_image hinj0, sum_image hinj1]
  have hsumH : ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (gluedGraph G H).degree (gluedMk H x 0) =
      ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), 2 * G.degree x := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxH : x ∈ H := (mem_filter.mp hx).2
    have hd := degree_gluedGraph G hH x 0
    simpa [hxH] using hd
  have hsum0 : ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H), (gluedGraph G H).degree (gluedMk H x 0) =
      ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H), (G.degree x + 1) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxH : x ∉ H := (mem_filter.mp hx).2
    have hd := degree_gluedGraph G hH x 0
    simpa [hxH] using hd
  have hsum1 : ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H), (gluedGraph G H).degree (gluedMk H x 1) =
      ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H), (G.degree x + 1) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxH : x ∉ H := (mem_filter.mp hx).2
    have hd := degree_gluedGraph G hH x 1
    simpa [hxH] using hd
  rw [hsumH, hsum0, hsum1, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hsplit : ∑ x : V, G.degree x =
      (∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), G.degree x) +
        ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H), G.degree x :=
    (sum_filter_add_sum_filter_not univ (fun x : V ↦ x ∈ H) _).symm
  rw [hsplit, ← mul_sum]
  ring

end Degrees

end GluedGraphDefs

/-! ### 3. Reversible Simple Random Walk on a Finite Graph -/

section SimpleRandomWalk

variable {W : Type*} [Fintype W]

/-- Stationary distribution $\pi(u) = d_{G'}(u) / \sum_{v} d_{G'}(v)$ of the simple random
walk on a finite simple graph $G'$ (Section 2, Example 2.1, line 230). -/
noncomputable def srwStationaryDist (G' : SimpleGraph W) [DecidableRel G'.Adj] (u : W) : ℝ :=
  (G'.degree u : ℝ) / ∑ v : W, (G'.degree v : ℝ)

/-- Definitional unfolding of `srwStationaryDist`. -/
lemma srwStationaryDist_def (G' : SimpleGraph W) [DecidableRel G'.Adj] (u : W) :
    srwStationaryDist G' u = (G'.degree u : ℝ) / ∑ v : W, (G'.degree v : ℝ) :=
  rfl

/-- Continuous-time simple random walk generator $Q(u, w) = 1 / d_{G'}(u)$ for $u \sim w$ and
$Q(u, u) = -1$ on a finite simple graph $G'$ (Section 2, Example 2.1, line 230). -/
noncomputable def srwGen [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj] :
    Matrix W W ℝ :=
  Matrix.of fun u w ↦ if u = w then -1 else if G'.Adj u w then 1 / (G'.degree u : ℝ) else 0

/-- Off-diagonal entries of `srwGen`. -/
@[simp]
theorem srwGen_apply_of_ne [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    {u w : W} (huw : u ≠ w) :
    srwGen G' u w = if G'.Adj u w then 1 / (G'.degree u : ℝ) else 0 := by
  simp [srwGen, huw]

/-- Diagonal entries of `srwGen`. -/
@[simp]
theorem srwGen_apply_self [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj] (u : W) :
    srwGen G' u u = -1 := by
  simp [srwGen]

/-- `srwStationaryDist G'` is a probability distribution whenever the total degree is positive. -/
theorem isProbDist_srwStationaryDist (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (hD : 0 < ∑ v : W, (G'.degree v : ℝ)) :
    IsProbDist (srwStationaryDist G') :=
  ⟨fun u ↦ div_nonneg (Nat.cast_nonneg _) hD.le, by
    simp only [srwStationaryDist_def, ← sum_div]
    exact div_self hD.ne'⟩

/-- Positivity of `srwStationaryDist G' u` when every vertex has positive degree. -/
theorem srwStationaryDist_pos (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (hdeg : ∀ v : W, 0 < G'.degree v) (u : W) :
    0 < srwStationaryDist G' u := by
  have hD : 0 < ∑ v : W, (G'.degree v : ℝ) :=
    sum_pos (fun v _ ↦ Nat.cast_pos.mpr (hdeg v)) ⟨u, mem_univ u⟩
  exact div_pos (Nat.cast_pos.mpr (hdeg u)) hD

/-- `srwGen G'` is a continuous-time Markov generator when every vertex has positive degree. -/
theorem isMarkovGenerator_srwGen [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (hdeg : ∀ v : W, 0 < G'.degree v) :
    IsMarkovGenerator (srwGen G') where
  left u w huw := by
    rw [srwGen_apply_of_ne G' huw]
    split_ifs
    · positivity
    · exact le_rfl
  right u := by
    rw [← add_sum_erase _ _ (mem_univ u), srwGen_apply_self]
    have hsum : ∑ w ∈ univ.erase u, srwGen G' u w = 1 := by
      have heq : ∑ w ∈ univ.erase u, srwGen G' u w =
          ∑ w ∈ univ.erase u, if G'.Adj u w then (1 / (G'.degree u : ℝ)) else 0 := by
        refine sum_congr rfl fun w hw ↦ ?_
        exact srwGen_apply_of_ne G' (Ne.symm (mem_erase.mp hw).1)
      rw [heq, ← sum_filter]
      have hfilt : (univ.filter (fun w : W ↦ G'.Adj u w)) = G'.neighborFinset u := by
        ext w
        simp [mem_neighborFinset]
      have herase : ((univ.erase u).filter (fun w : W ↦ G'.Adj u w)) = G'.neighborFinset u := by
        rw [← hfilt]
        ext w
        simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hwu ↦ G'.loopless.irrefl u (hwu ▸ h), h⟩⟩
      rw [herase, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hdu : (G'.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u).ne'
      field_simp [hdu]
    linarith

/-- Symmetric edge-weight formula $\pi(u) Q(u, w) = \mathbf{1}_{u \sim w} / D_{G'}$
(Section 2, Example 2.1, line 245). -/
theorem srwStationaryDist_mul_srwGen [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (hdeg : ∀ v : W, 0 < G'.degree v) {u w : W} (huw : u ≠ w) :
    srwStationaryDist G' u * srwGen G' u w =
      if G'.Adj u w then 1 / ∑ v : W, (G'.degree v : ℝ) else 0 := by
  rw [srwStationaryDist_def, srwGen_apply_of_ne G' huw]
  split_ifs with hadj
  · have hdu : (G'.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u).ne'
    field_simp [hdu]
  · simp

/-- Reversibility of `srwGen G'` with respect to `srwStationaryDist G'`. -/
theorem isReversibleMeasure_srwGen [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (hdeg : ∀ v : W, 0 < G'.degree v) :
    IsReversibleMeasure (srwGen G') (srwStationaryDist G') := by
  intro u w
  by_cases huw : u = w
  · subst huw; rfl
  · rw [srwStationaryDist_mul_srwGen G' hdeg huw,
      srwStationaryDist_mul_srwGen G' hdeg (Ne.symm huw)]
    simp only [G'.adj_comm]

end SimpleRandomWalk

/-! ### 4. Concrete 5-Vertex Graph Example (Figure 1) -/

section FiveVertexExample

/-- Concrete 5-vertex graph $G$ on $\{0, 1, 2, 3, 4\}$ (corresponding to $\{a, b, c, d, e\}$)
with edges $0\sim 1, 1\sim 2, 2\sim 3, 3\sim 4, 4\sim 1, 4\sim 0$ (Section 2, Example 2.1,
line 165 and Figure 1a). -/
def fiveVertexGraph : SimpleGraph (Fin 5) where
  Adj u w :=
    (u = 0 ∧ (w = 1 ∨ w = 4)) ∨
    (u = 1 ∧ (w = 0 ∨ w = 2 ∨ w = 4)) ∨
    (u = 2 ∧ (w = 1 ∨ w = 3)) ∨
    (u = 3 ∧ (w = 2 ∨ w = 4)) ∨
    (u = 4 ∧ (w = 0 ∨ w = 1 ∨ w = 3))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `fiveVertexGraph`. -/
instance decidableRelFiveVertexGraph : DecidableRel fiveVertexGraph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ (w = 1 ∨ w = 4)) ∨
     (u = 1 ∧ (w = 0 ∨ w = 2 ∨ w = 4)) ∨
     (u = 2 ∧ (w = 1 ∨ w = 3)) ∨
     (u = 3 ∧ (w = 2 ∨ w = 4)) ∨
     (u = 4 ∧ (w = 0 ∨ w = 1 ∨ w = 3))))

/-- Glued subset $H = \{0, 2\}$ (corresponding to $\{a, c\}$) of `fiveVertexGraph`. -/
def fiveVertexGluedSet : Set (Fin 5) := {0, 2}

/-- Decidable membership in `fiveVertexGluedSet`. -/
instance decidablePredFiveVertexGluedSet : DecidablePred (· ∈ fiveVertexGluedSet) :=
  fun x ↦ inferInstanceAs (Decidable (x = 0 ∨ x = 2))

/-- `fiveVertexGluedSet` is an independent vertex subset of `fiveVertexGraph`. -/
theorem isIndepVertexSet_fiveVertexGluedSet :
    IsIndepVertexSet fiveVertexGraph fiveVertexGluedSet := by
  intro x hx y hy
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd hy (by decide)
    | exact absurd hx (by decide)
    | decide

/-- `fiveVertexGraph` is connected. -/
theorem connected_fiveVertexGraph : fiveVertexGraph.Connected := by
  refine ⟨fun u w ↦ ?_⟩
  have h0 : ∀ x : Fin 5, fiveVertexGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (show fiveVertexGraph.Adj 0 1 by decide)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (show fiveVertexGraph.Adj 0 4 by decide)).trans
        (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 w)

/-- The glued two-copy graph on `fiveVertexGraph` along `fiveVertexGluedSet` has $8$ vertices. -/
theorem card_gluedVertex_fiveVertexGluedSet :
    Fintype.card (GluedVertex fiveVertexGluedSet) = 8 := by
  let toVertex : Fin 8 → GluedVertex fiveVertexGluedSet := ![
    gluedMk fiveVertexGluedSet 0 0,
    gluedMk fiveVertexGluedSet 2 0,
    gluedMk fiveVertexGluedSet 1 0,
    gluedMk fiveVertexGluedSet 1 1,
    gluedMk fiveVertexGluedSet 3 0,
    gluedMk fiveVertexGluedSet 3 1,
    gluedMk fiveVertexGluedSet 4 0,
    gluedMk fiveVertexGluedSet 4 1]
  have hbij : Function.Bijective toVertex := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [toVertex, gluedMk_eq_iff, fiveVertexGluedSet] at hab ⊢
    · intro u
      obtain ⟨x, i, rfl⟩ := exists_gluedMk u
      fin_cases x <;> fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨0, by
          dsimp only [toVertex]
          exact gluedMk_zero_eq_one (by simp [fiveVertexGluedSet])⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, by
          dsimp only [toVertex]
          exact gluedMk_zero_eq_one (by simp [fiveVertexGluedSet])⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective toVertex hbij), Fintype.card_fin]

end FiveVertexExample

end Papers.arxiv_2410_17301
