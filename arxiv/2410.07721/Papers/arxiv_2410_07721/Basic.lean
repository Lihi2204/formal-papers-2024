module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.ThetaGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Definitions, Extremal Book Graph Spectrum, and $\theta_{1,3,3}$-Freeness

This module sets up the canonical graph-theoretic carriers for the formalization of
`arXiv:2410.07721` (Jing Gao and Xueliang Li, "The maximum spectral radius of
$\theta_{1,3,3}$-free graphs with given size"):

1. **The forbidden theta graph $\theta_{1,3,3}$**: `theta133` realized via
   `SimpleGraph.thetaGraph ![1, 3, 3]`, biconnectedness (`theta133_isBiconnected`), vertex-degree
   bounds, explicit 6-vertex path construction `not_theta133_free_of_paths`, and the
   size-2 vertex-cover criterion `theta133_free_of_vertexCover_card_le_two`.
2. **Extremal spectral class predicate**: `IsMaxSpectralRadiusIn` capturing maximal spectral
   radius among `F`-free graphs of size `m` with no isolated vertices, plus universe-polymorphic
   transfer.
3. **The extremal book graph $K_2 \vee k K_1$**: `SimpleGraph.bookGraph`, isolated-vertex
   freeness, $\theta_{1,3,3}$-freeness, connectedness, and exact adjacency spectral radius
   `(1 + √(8k + 1)) / 2` (equivalently `(1 + √(4m - 3)) / 2` for `m = 2k + 1`).
4. **Quadratic spectral bound inequalities**: algebraic lemmas relating `ρ`, `ρ^2 - ρ`, `√m`,
   and `(1 + √(4m - 3)) / 2` for `m ≥ 43`.

## Main declarations

- `Papers.arxiv_2410_07721.Theta133Vert`, `Papers.arxiv_2410_07721.theta133`,
  `Papers.arxiv_2410_07721.theta133_def`, `Papers.arxiv_2410_07721.theta133_isBiconnected`,
  `Papers.arxiv_2410_07721.not_theta133_free_of_paths`,
  `Papers.arxiv_2410_07721.theta133_free_of_vertexCover_card_le_two`.
- `Papers.arxiv_2410_07721.IsMaxSpectralRadiusIn`,
  `Papers.arxiv_2410_07721.isMaxSpectralRadiusIn_iff`,
  `Papers.arxiv_2410_07721.IsMaxSpectralRadiusIn.adjSpectralRadius_le`.
- `Papers.arxiv_2410_07721.bookGraph_hasNoIsolatedVertices`,
  `Papers.arxiv_2410_07721.theta133_free_bookGraph`,
  `Papers.arxiv_2410_07721.adjSpectralRadius_bookGraph`,
  `Papers.arxiv_2410_07721.adjSpectralRadius_bookGraph_of_card_edges`.

## Source correspondence

Formalizes the definitions, notation, and basic properties of $\theta_{1,3,3}$ and
$K_2 \vee \frac{m-1}{2} K_1$ from `main.tex` (Section 1, lines
58--75 and Theorem `\ref{main theorem}`, line 101--103, and Section 3, line 123--126).

## Formalization Notes

None.
-/

namespace SimpleGraph
export PaperLib.SimpleGraph (thetaGraph thetaGraph_adj_inl_inl
  thetaGraph_adj_inl_inr thetaGraph_adj_inr_inl thetaGraph_adj_inr_inr
  instDecidableRelThetaGraphAdj IsThetaParams isThetaParams_iff_of_two_le)
end SimpleGraph

namespace Papers.arxiv_2410_07721

public section

open SimpleGraph
open scoped Matrix

/-! ### 1. The Forbidden Theta Graph $\theta_{1,3,3}$ -/

section Theta133

/-- Canonical vertex type of the theta graph $\theta_{1,3,3}$. -/
abbrev Theta133Vert : Type :=
  Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 3, 3] e - 1)

/-- The theta graph $\theta_{1,3,3}$, realized via `SimpleGraph.thetaGraph ![1, 3, 3]`. -/
@[expose]
def theta133 : SimpleGraph Theta133Vert :=
  SimpleGraph.thetaGraph ![1, 3, 3]

/-- Definitional unfolding of `theta133`. -/
theorem theta133_def : theta133 = SimpleGraph.thetaGraph ![1, 3, 3] := rfl

/-- Decidable adjacency instance for `theta133`. -/
instance instDecidableRelTheta133Adj : DecidableRel theta133.Adj :=
  SimpleGraph.instDecidableRelThetaGraphAdj ![1, 3, 3]

@[simp]
theorem theta133_adj_inl_inl (u v : Fin 2) :
    theta133.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp only [theta133_def, thetaGraph_adj_inl_inl, ne_eq, and_iff_left_iff_imp]
  intro _
  exact ⟨0, rfl⟩

@[simp]
theorem theta133_adj_inl_inr (u : Fin 2) (q : Σ e : Fin 3, Fin (![1, 3, 3] e - 1)) :
    theta133.Adj (.inl u) (.inr q) ↔
      (u = 0 ∧ q.2.1 = 0) ∨ (u = 1 ∧ q.2.1 + 1 = ![1, 3, 3] q.1 - 1) :=
  SimpleGraph.thetaGraph_adj_inl_inr ![1, 3, 3] u q

@[simp]
theorem theta133_adj_inr_inl (q : Σ e : Fin 3, Fin (![1, 3, 3] e - 1)) (u : Fin 2) :
    theta133.Adj (.inr q) (.inl u) ↔
      (u = 0 ∧ q.2.1 = 0) ∨ (u = 1 ∧ q.2.1 + 1 = ![1, 3, 3] q.1 - 1) :=
  SimpleGraph.thetaGraph_adj_inr_inl ![1, 3, 3] q u

@[simp]
theorem theta133_adj_inr_inr (q₁ q₂ : Σ e : Fin 3, Fin (![1, 3, 3] e - 1)) :
    theta133.Adj (.inr q₁) (.inr q₂) ↔
      q₁.1 = q₂.1 ∧ (q₁.2.1 + 1 = q₂.2.1 ∨ q₂.2.1 + 1 = q₁.2.1) :=
  SimpleGraph.thetaGraph_adj_inr_inr ![1, 3, 3] q₁ q₂

/-- The parameter tuple `![1, 3, 3]` satisfies `SimpleGraph.IsThetaParams`. -/
theorem theta133_isThetaParams : SimpleGraph.IsThetaParams ![1, 3, 3] := by
  rw [SimpleGraph.isThetaParams_iff_of_two_le (by omega)]
  refine ⟨?_, by decide, by decide⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `theta133` is connected. -/
theorem theta133_connected : theta133.Connected :=
  theta133_isThetaParams.connected

/-- The vertex set of `theta133` has cardinality `6`. -/
theorem card_theta133Vert : Fintype.card Theta133Vert = 6 := by
  decide

/-- Every vertex of `theta133` has degree at least `2`. -/
theorem two_le_degree_theta133 (v : Theta133Vert) : 2 ≤ theta133.degree v := by
  have hdeg : theta133.degree v = (SimpleGraph.thetaGraph ![1, 3, 3]).degree v := rfl
  rw [hdeg]
  rcases v with b | ⟨e, i⟩
  · rw [theta133_isThetaParams.degree_branch b]
    omega
  · rw [theta133_isThetaParams.degree_internal e i]

/-- `theta133` is biconnected (`2`-connected: connected with no cut vertex). -/
theorem theta133_isBiconnected : theta133.IsBiconnected := by
  refine ⟨theta133_connected, fun v hv ↦ ?_⟩
  rw [theta133_connected.isCutVertex_iff_not_preconnected] at hv
  apply hv
  let H := theta133.induce {v}ᶜ
  have adj_sub : ∀ {x y : Theta133Vert} (hx : x ≠ v) (hy : y ≠ v),
      theta133.Adj x y → H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := fun _ _ h ↦ h
  have h01 : theta133.Adj (.inl 0) (.inl 1) := by simp
  have ha0 : theta133.Adj (.inl 0) (.inr ⟨1, ⟨0, by decide⟩⟩) := by simp
  have ha1 : theta133.Adj (.inr ⟨1, ⟨0, by decide⟩⟩) (.inr ⟨1, ⟨1, by decide⟩⟩) := by simp
  have ha2 : theta133.Adj (.inr ⟨1, ⟨1, by decide⟩⟩) (.inl 1) := by simp
  have hb0 : theta133.Adj (.inl 0) (.inr ⟨2, ⟨0, by decide⟩⟩) := by simp
  have hb1 : theta133.Adj (.inr ⟨2, ⟨0, by decide⟩⟩) (.inr ⟨2, ⟨1, by decide⟩⟩) := by simp
  have hb2 : theta133.Adj (.inr ⟨2, ⟨1, by decide⟩⟩) (.inl 1) := by simp
  by_cases hv0 : v = .inl 0
  · subst hv0
    let target : ({Sum.inl 0}ᶜ : Set Theta133Vert) := ⟨.inl 1, by simp⟩
    have hreach : ∀ a : ({Sum.inl 0}ᶜ : Set Theta133Vert), H.Reachable a target := by
      rintro ⟨a, ha⟩
      rcases a with b | ⟨e, i⟩
      · fin_cases b
        · exact False.elim (ha rfl)
        · rfl
      · fin_cases e
        · exact Fin.elim0 i
        · fin_cases i
          · exact ((adj_sub ha (by decide) ha1).reachable).trans
              (adj_sub (by decide) (by decide) ha2).reachable
          · exact (adj_sub ha (by decide) ha2).reachable
        · fin_cases i
          · exact ((adj_sub ha (by decide) hb1).reachable).trans
              (adj_sub (by decide) (by decide) hb2).reachable
          · exact (adj_sub ha (by decide) hb2).reachable
    exact fun a b ↦ (hreach a).trans (hreach b).symm
  · let target : ({v}ᶜ : Set Theta133Vert) := ⟨.inl 0, fun h ↦ hv0 h.symm⟩
    have hreach : ∀ a : ({v}ᶜ : Set Theta133Vert), H.Reachable a target := by
      rintro ⟨a, ha⟩
      rcases a with b | ⟨e, i⟩
      · fin_cases b
        · rfl
        · exact (adj_sub ha (Ne.symm hv0) h01.symm).reachable
      · fin_cases e
        · exact Fin.elim0 i
        · fin_cases i
          · exact (adj_sub ha (Ne.symm hv0) ha0.symm).reachable
          · by_cases hv1 : v = .inr ⟨1, ⟨0, by decide⟩⟩
            · exact ((adj_sub ha (by simp [hv1]) ha2).reachable).trans
                (adj_sub (by simp [hv1]) (Ne.symm hv0) h01.symm).reachable
            · exact ((adj_sub ha (Ne.symm hv1) ha1.symm).reachable).trans
                (adj_sub (Ne.symm hv1) (Ne.symm hv0) ha0.symm).reachable
        · fin_cases i
          · exact (adj_sub ha (Ne.symm hv0) hb0.symm).reachable
          · by_cases hv2 : v = .inr ⟨2, ⟨0, by decide⟩⟩
            · exact ((adj_sub ha (by simp [hv2]) hb2).reachable).trans
                (adj_sub (by simp [hv2]) (Ne.symm hv0) h01.symm).reachable
            · exact ((adj_sub ha (Ne.symm hv2) hb1.symm).reachable).trans
                (adj_sub (Ne.symm hv2) (Ne.symm hv0) hb0.symm).reachable
    exact fun a b ↦ (hreach a).trans (hreach b).symm

private def theta133Idx : Theta133Vert → Fin 6
  | .inl 0 => 0
  | .inl 1 => 1
  | .inr ⟨1, ⟨0, _⟩⟩ => 2
  | .inr ⟨1, ⟨1, _⟩⟩ => 3
  | .inr ⟨2, ⟨0, _⟩⟩ => 4
  | .inr ⟨2, ⟨1, _⟩⟩ => 5
  | .inr ⟨0, ⟨_, hi⟩⟩ => False.elim (by simp at hi)

private lemma theta133Idx_injective : Function.Injective theta133Idx := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp [theta133Idx] at huv ⊢

/-- Constructive embedding of `theta133` into any graph `G` containing two adjacent vertices
`x, y` joined by two additional internally disjoint paths `x - a₁ - a₂ - y` and
`x - b₁ - b₂ - y`, with all six vertices pairwise distinct. -/
noncomputable def copyTheta133OfPaths {V : Type*} {G : SimpleGraph V}
    (x y a₁ a₂ b₁ b₂ : V) (hnodup : [x, y, a₁, a₂, b₁, b₂].Nodup)
    (hxy : G.Adj x y) (hxa1 : G.Adj x a₁) (ha12 : G.Adj a₁ a₂) (ha2y : G.Adj a₂ y)
    (hxb1 : G.Adj x b₁) (hb12 : G.Adj b₁ b₂) (hb2y : G.Adj b₂ y) :
    theta133.Copy G := by
  let vec : Fin 6 → V := ![x, y, a₁, a₂, b₁, b₂]
  have hvec_inj : Function.Injective vec := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    fin_cases i <;> fin_cases j <;> simp_all [vec]
  let φ : Theta133Vert → V := fun v ↦ vec (theta133Idx v)
  refine ⟨⟨φ, fun {u v} huv ↦ ?_⟩, hvec_inj.comp theta133Idx_injective⟩
  fin_cases u <;> fin_cases v <;>
    simp only [theta133_adj_inl_inl, theta133_adj_inl_inr,
      theta133_adj_inr_inl, theta133_adj_inr_inr] at huv
  all_goals (try exact absurd huv (by decide))
  all_goals simp only [φ, theta133Idx, vec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · exact hxy
  · exact hxa1
  · exact hxb1
  · exact hxy.symm
  · exact ha2y.symm
  · exact hb2y.symm
  · exact hxa1.symm
  · exact ha12
  · exact ha2y
  · exact ha12.symm
  · exact hxb1.symm
  · exact hb12
  · exact hb2y
  · exact hb12.symm

/-- If `G` contains two adjacent vertices `x, y` joined by two additional internally disjoint
paths `x - a₁ - a₂ - y` and `x - b₁ - b₂ - y` with all six vertices distinct, then `G` is not
`theta133`-free. -/
theorem not_theta133_free_of_paths {V : Type*} {G : SimpleGraph V}
    (x y a₁ a₂ b₁ b₂ : V) (hnodup : [x, y, a₁, a₂, b₁, b₂].Nodup)
    (hxy : G.Adj x y) (hxa1 : G.Adj x a₁) (ha12 : G.Adj a₁ a₂) (ha2y : G.Adj a₂ y)
    (hxb1 : G.Adj x b₁) (hb12 : G.Adj b₁ b₂) (hb2y : G.Adj b₂ y) :
    ¬ theta133.Free G :=
  fun hfree ↦ hfree ⟨copyTheta133OfPaths x y a₁ a₂ b₁ b₂ hnodup hxy hxa1 ha12 ha2y hxb1 hb12 hb2y⟩

/-- Any graph `G` admitting a vertex cover `S` of cardinality at most `2` is `theta133`-free,
because `theta133` contains three pairwise vertex-disjoint edges. -/
theorem theta133_free_of_vertexCover_card_le_two {V : Type*}
    {G : SimpleGraph V} (S : Finset V) (hcard : S.card ≤ 2)
    (hcov : ∀ u v : V, G.Adj u v → u ∈ S ∨ v ∈ S) :
    theta133.Free G := by
  rintro ⟨f⟩
  let p0 : Theta133Vert := .inl 0
  let q0 : Theta133Vert := .inl 1
  let p1 : Theta133Vert := .inr ⟨1, ⟨0, by decide⟩⟩
  let q1 : Theta133Vert := .inr ⟨1, ⟨1, by decide⟩⟩
  let p2 : Theta133Vert := .inr ⟨2, ⟨0, by decide⟩⟩
  let q2 : Theta133Vert := .inr ⟨2, ⟨1, by decide⟩⟩
  have hadj0 : theta133.Adj p0 q0 := by simp [p0, q0]
  have hadj1 : theta133.Adj p1 q1 := by simp [p1, q1]
  have hadj2 : theta133.Adj p2 q2 := by simp [p2, q2]
  have hsub : ∀ {a b c : Theta133Vert}, a ≠ b → a ≠ c → b ≠ c →
      f a ∈ S → f b ∈ S → f c ∈ S → False := by
    intro a b c hab hac hbc ha hb hc
    classical
    have hle : ({f a, f b, f c} : Finset V).card ≤ S.card :=
      Finset.card_le_card (Finset.insert_subset ha
        (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hle
    · omega
    · exact Finset.notMem_singleton.mpr (f.injective.ne hbc)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨f.injective.ne hab, f.injective.ne hac⟩
  rcases hcov (f p0) (f q0) (f.toHom.map_adj hadj0) with h0 | h0 <;>
    rcases hcov (f p1) (f q1) (f.toHom.map_adj hadj1) with h1 | h1 <;>
    rcases hcov (f p2) (f q2) (f.toHom.map_adj hadj2) with h2 | h2
  all_goals exact hsub (by decide) (by decide) (by decide) h0 h1 h2

/-- Any finite graph `G` admitting a vertex cover `S` of cardinality at most `3` such that every
vertex outside `S` has degree at most `2` is `theta133`-free, because both branch vertices of
`theta133` have degree `3` and the remaining four vertices form two vertex-disjoint edges. -/
theorem theta133_free_of_vertexCover_card_le_three_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (hcard : S.card ≤ 3)
    (hcov : ∀ u v : V, G.Adj u v → u ∈ S ∨ v ∈ S)
    (hdeg : ∀ v : V, v ∉ S → G.degree v ≤ 2) :
    theta133.Free G := by
  rintro ⟨f⟩
  let b0 : Theta133Vert := .inl 0
  let b1 : Theta133Vert := .inl 1
  let p1 : Theta133Vert := .inr ⟨1, ⟨0, by decide⟩⟩
  let q1 : Theta133Vert := .inr ⟨1, ⟨1, by decide⟩⟩
  let p2 : Theta133Vert := .inr ⟨2, ⟨0, by decide⟩⟩
  let q2 : Theta133Vert := .inr ⟨2, ⟨1, by decide⟩⟩
  have hb0_mem : f b0 ∈ S := by
    by_contra hnot
    have hle := hdeg (f b0) hnot
    have h3 : 3 ≤ theta133.degree b0 := by
      have h' : theta133.degree b0 = (SimpleGraph.thetaGraph ![1, 3, 3]).degree (.inl 0) := rfl
      rw [h', theta133_isThetaParams.degree_branch 0]
    have hle' : theta133.degree b0 ≤ G.degree (f b0) := f.degree_le b0
    omega
  have hb1_mem : f b1 ∈ S := by
    by_contra hnot
    have hle := hdeg (f b1) hnot
    have h3 : 3 ≤ theta133.degree b1 := by
      have h' : theta133.degree b1 = (SimpleGraph.thetaGraph ![1, 3, 3]).degree (.inl 1) := rfl
      rw [h', theta133_isThetaParams.degree_branch 1]
    have hle' : theta133.degree b1 ≤ G.degree (f b1) := f.degree_le b1
    omega
  have hadj1 : theta133.Adj p1 q1 := by simp [p1, q1]
  have hadj2 : theta133.Adj p2 q2 := by simp [p2, q2]
  have hsub : ∀ {c d : Theta133Vert}, c ≠ b0 → c ≠ b1 → d ≠ b0 → d ≠ b1 → c ≠ d →
      f c ∈ S → f d ∈ S → False := by
    intro c d hcb0 hcb1 hdb0 hdb1 hcd hc hd
    classical
    have hle : ({f b0, f b1, f c, f d} : Finset V).card ≤ S.card :=
      Finset.card_le_card (Finset.insert_subset hb0_mem
        (Finset.insert_subset hb1_mem (Finset.insert_subset hc
          (Finset.singleton_subset_iff.mpr hd))))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at hle
    · omega
    · exact Finset.notMem_singleton.mpr (f.injective.ne hcd)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨f.injective.ne hcb1.symm, f.injective.ne hdb1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨f.injective.ne (by decide : b0 ≠ b1), f.injective.ne hcb0.symm,
        f.injective.ne hdb0.symm⟩
  rcases hcov (f p1) (f q1) (f.toHom.map_adj hadj1) with h1 | h1 <;>
    rcases hcov (f p2) (f q2) (f.toHom.map_adj hadj2) with h2 | h2
  all_goals exact hsub (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2

end Theta133

/-! ### 2. Extremal Spectral Graph Class Predicate -/

section ExtremalClass

/-- `IsMaxSpectralRadiusIn m F G` states that `G` belongs to $\mathcal{G}(m, F)$ (finite, no
isolated vertices, `F`-free, and `m` edges) and attains the maximum adjacency spectral radius among
all graphs in $\mathcal{G}(m, F)$. -/
@[expose]
def IsMaxSpectralRadiusIn {W V : Type*} [Fintype V] (m : ℕ) (F : SimpleGraph W)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.HasNoIsolatedVertices ∧ F.Free G ∧ G.edgeFinset.card = m ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.HasNoIsolatedVertices → F.Free H → H.edgeFinset.card = m →
        H.adjSpectralRadius ≤ G.adjSpectralRadius

/-- Definitional unfolding of `IsMaxSpectralRadiusIn`. -/
theorem isMaxSpectralRadiusIn_def {W V : Type*} [Fintype V] (m : ℕ) (F : SimpleGraph W)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMaxSpectralRadiusIn m F G =
      (G.HasNoIsolatedVertices ∧ F.Free G ∧ G.edgeFinset.card = m ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          H.HasNoIsolatedVertices → F.Free H → H.edgeFinset.card = m →
            H.adjSpectralRadius ≤ G.adjSpectralRadius) :=
  rfl

/-- Logical characterization of `IsMaxSpectralRadiusIn`. -/
@[simp]
theorem isMaxSpectralRadiusIn_iff {W V : Type*} [Fintype V] (m : ℕ) (F : SimpleGraph W)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMaxSpectralRadiusIn m F G ↔
      G.HasNoIsolatedVertices ∧ F.Free G ∧ G.edgeFinset.card = m ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          H.HasNoIsolatedVertices → F.Free H → H.edgeFinset.card = m →
            H.adjSpectralRadius ≤ G.adjSpectralRadius :=
  Iff.rfl

/-- Projection: an extremal graph in $\mathcal{G}(m, F)$ has no isolated vertices. -/
theorem IsMaxSpectralRadiusIn.hasNoIsolatedVertices {W V : Type*} [Fintype V] {m : ℕ}
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m F G) : G.HasNoIsolatedVertices :=
  hmax.1

/-- Projection: an extremal graph in $\mathcal{G}(m, F)$ is `F`-free. -/
theorem IsMaxSpectralRadiusIn.free {W V : Type*} [Fintype V] {m : ℕ}
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m F G) : F.Free G :=
  hmax.2.1

/-- Projection: an extremal graph in $\mathcal{G}(m, F)$ has `m` edges. -/
theorem IsMaxSpectralRadiusIn.card_edgeFinset {W V : Type*} [Fintype V] {m : ℕ}
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m F G) : G.edgeFinset.card = m :=
  hmax.2.2.1

/-- Universe-polymorphic maximality transfer: if `IsMaxSpectralRadiusIn m F G`, then every finite
`F`-free graph `H` on any vertex type `V'` with `m` edges and no isolated vertices satisfies
`H.adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem IsMaxSpectralRadiusIn.adjSpectralRadius_le {W V V' : Type*} [Fintype V] [Fintype V']
    {m : ℕ} {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m F G) (H : SimpleGraph V') [DecidableRel H.Adj]
    (hiso : H.HasNoIsolatedVertices) (hfree : F.Free H) (hcard : H.edgeFinset.card = m) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let H' : SimpleGraph (Fin (Fintype.card V')) := H.comap e.symm
  let iso : H ≃g H' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [H'] }
  have hiso' : H'.HasNoIsolatedVertices := fun y ↦ by
    obtain ⟨w, hw⟩ := hiso (e.symm y)
    refine ⟨e w, ?_⟩
    simpa [H'] using hw
  have hfree' : F.Free H' := (SimpleGraph.free_congr_right iso).mp hfree
  have hcard' : H'.edgeFinset.card = m := by
    rw [← iso.card_edgeFinset_eq, hcard]
  have hle := hmax.2.2.2 (Fintype.card V') H' hiso' hfree' hcard'
  rwa [iso.adjSpectralRadius_eq]

end ExtremalClass

/-! ### 3. The Extremal Book Graph $K_2 \vee k K_1$ -/

section BookGraphSpec

/-- Every book graph `SimpleGraph.bookGraph k` has no isolated vertices. -/
theorem bookGraph_hasNoIsolatedVertices (k : ℕ) :
    (SimpleGraph.bookGraph k).HasNoIsolatedVertices := by
  rintro (u | v)
  · refine ⟨.inl (1 - u), ?_⟩
    rw [SimpleGraph.bookGraph_adj_inl]
    fin_cases u <;> decide
  · exact ⟨.inl 0, SimpleGraph.bookGraph_adj_inr_inl v 0⟩

/-- Every book graph `SimpleGraph.bookGraph k` is `theta133`-free. -/
theorem theta133_free_bookGraph (k : ℕ) :
    theta133.Free (SimpleGraph.bookGraph k) := by
  refine theta133_free_of_vertexCover_card_le_two ({.inl 0, .inl 1} : Finset (Fin 2 ⊕ Fin k))
    (by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton])
    fun u v huv ↦ ?_
  rcases u with u | u <;> rcases v with v | v
  · left
    fin_cases u <;> simp
  · left
    fin_cases u <;> simp
  · right
    fin_cases v <;> simp
  · exact False.elim ((SimpleGraph.bookGraph_adj_inr).mp huv)

/-- Every book graph `SimpleGraph.bookGraph k` is connected. -/
theorem bookGraph_connected (k : ℕ) :
    (SimpleGraph.bookGraph k).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases u with u | u <;> rcases v with v | v
  · by_cases huv : u = v
    · subst huv; rfl
    · exact ((SimpleGraph.bookGraph_adj_inl).mpr huv).reachable
  · exact (SimpleGraph.bookGraph_adj_inl_inr u v).reachable
  · exact (SimpleGraph.bookGraph_adj_inr_inl u v).reachable
  · exact ((SimpleGraph.bookGraph_adj_inr_inl u 0).reachable).trans
      ((SimpleGraph.bookGraph_adj_inl_inr 0 v).reachable)

/-- Exact real adjacency spectral radius of `SimpleGraph.bookGraph k`:
`(1 + √(8 * k + 1)) / 2`. -/
theorem adjSpectralRadius_bookGraph (k : ℕ) :
    (SimpleGraph.bookGraph k).adjSpectralRadius = (1 + Real.sqrt (8 * (k : ℝ) + 1)) / 2 := by
  let ρ₀ : ℝ := (1 + Real.sqrt (8 * (k : ℝ) + 1)) / 2
  have hdisc : 0 ≤ 8 * (k : ℝ) + 1 := by positivity
  have hρ₀_pos : 0 < ρ₀ := by
    have hs : 0 ≤ Real.sqrt (8 * (k : ℝ) + 1) := Real.sqrt_nonneg _
    dsimp [ρ₀]
    linarith
  have hρ₀_sq : ρ₀ ^ 2 = ρ₀ + 2 * (k : ℝ) := by
    have hsq : Real.sqrt (8 * (k : ℝ) + 1) ^ 2 = 8 * (k : ℝ) + 1 := Real.sq_sqrt hdisc
    dsimp [ρ₀]
    nlinarith
  let x : Fin 2 ⊕ Fin k → ℝ := Sum.elim (fun _ ↦ ρ₀) (fun _ ↦ 2)
  have hx_nn : ∀ i, 0 ≤ x i := by
    rintro (_ | _)
    · exact hρ₀_pos.le
    · norm_num [x]
  have hx_ne : x ≠ 0 := by
    intro h0
    have := congrFun h0 (.inl 0)
    simp only [x, Sum.elim_inl, Pi.zero_apply] at this
    exact hρ₀_pos.ne' this
  have heig : (SimpleGraph.bookGraph k).adjMatrix ℝ *ᵥ x = ρ₀ • x := by
    ext v
    rcases v with i | j
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply,
        SimpleGraph.bookGraph_adj_inl, SimpleGraph.bookGraph_adj_inl_inr, ↓reduceIte,
        x, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      have hfin2 : (∑ y : Fin 2, (if i ≠ y then (1 : ℝ) else 0) * ρ₀) = ρ₀ := by
        fin_cases i <;> simp [Fin.sum_univ_two]
      rw [hfin2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply,
        SimpleGraph.bookGraph_adj_inr_inl, SimpleGraph.bookGraph_adj_inr, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, add_zero, x, Sum.elim_inl,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
  exact ((bookGraph_connected k).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hx_nn hx_ne heig).symm

/-- When `m = 2 * k + 1`, `(SimpleGraph.bookGraph k).adjSpectralRadius = (1 + √(4m - 3)) / 2`. -/
theorem adjSpectralRadius_bookGraph_of_card_edges {k m : ℕ} (hm : 2 * k + 1 = m) :
    (SimpleGraph.bookGraph k).adjSpectralRadius = (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  rw [adjSpectralRadius_bookGraph]
  have hmR : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm.symm
  rw [hmR]
  ring_nf

end BookGraphSpec

/-! ### 4. Algebraic Bound Lemmas -/

section AlgebraicBounds

/-- If `m ≥ 43`, then `7 ≤ (1 + √(4m - 3)) / 2`. -/
theorem seven_le_extremal_bound {m : ℕ} (hm : 43 ≤ m) :
    (7 : ℝ) ≤ (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  have hmR : (43 : ℝ) ≤ m := by exact_mod_cast hm
  have h169 : (13 : ℝ) ≤ Real.sqrt (4 * (m : ℝ) - 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- For `m ≥ 2`, `√m < (1 + √(4m - 3)) / 2`. -/
theorem sqrt_lt_extremal_bound {m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt (m : ℝ) < (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq_pos : 1 < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have h0 : 0 ≤ 2 * Real.sqrt (m : ℝ) - 1 := by linarith
  have hlt : 2 * Real.sqrt (m : ℝ) - 1 < Real.sqrt (4 * (m : ℝ) - 3) := by
    rw [← Real.sqrt_sq h0]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have hsm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith
  linarith

/-- If `1 ≤ m` and `(1 + √(4m - 3)) / 2 ≤ l`, then `m - 1 ≤ l ^ 2 - l`. -/
theorem sub_one_le_sq_sub_of_extremal_bound_le {m : ℕ} (hm : 1 ≤ m) {l : ℝ}
    (hl : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ l) :
    (m : ℝ) - 1 ≤ l ^ 2 - l := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4m : 0 ≤ 4 * (m : ℝ) - 3 := by linarith
  have h1 : Real.sqrt (4 * (m : ℝ) - 3) ≤ 2 * l - 1 := by linarith
  have h2 : 4 * (m : ℝ) - 3 ≤ (2 * l - 1) ^ 2 := by
    have hsq := Real.sq_sqrt h4m
    nlinarith [Real.sqrt_nonneg (4 * (m : ℝ) - 3)]
  linarith

/-- For `1 ≤ m` and `1 / 2 ≤ l`, `l ^ 2 - l = m - 1` iff `l = (1 + √(4m - 3)) / 2`. -/
theorem sq_sub_eq_sub_one_iff_of_half_le {m : ℕ} (hm : 1 ≤ m) {l : ℝ} (hl : 1 / 2 ≤ l) :
    l ^ 2 - l = (m : ℝ) - 1 ↔ l = (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4m : 0 ≤ 4 * (m : ℝ) - 3 := by linarith
  have h2l : 0 ≤ 2 * l - 1 := by linarith
  constructor
  · intro heq
    have hsq : (2 * l - 1) ^ 2 = 4 * (m : ℝ) - 3 := by linarith
    have hs : 2 * l - 1 = Real.sqrt (4 * (m : ℝ) - 3) := by
      rw [← hsq, Real.sqrt_sq h2l]
    linarith
  · intro heq
    have hs : 2 * l - 1 = Real.sqrt (4 * (m : ℝ) - 3) := by linarith
    have hsq : (2 * l - 1) ^ 2 = 4 * (m : ℝ) - 3 := by
      rw [hs, Real.sq_sqrt h4m]
    linarith

end AlgebraicBounds

end

end Papers.arxiv_2410_07721
