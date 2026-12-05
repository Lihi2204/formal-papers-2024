module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Definitions, Bipartiteness, and Quadrilateral Genus Formula

Foundational definitions and Section 2 basic lemmas for Marietta Galea and John Baptist Gauci,
*"The minimum orientable genus of the repeated Cartesian product of graphs"* (`arXiv:2405.05368v1`):

1. **Repeated Cartesian product graph families** on canonical `Mathlib` / `PaperLib` carriers:
   `repCube` ($Q_i^{(t)} = \Box_{\alpha=1}^i K_{t,t}$), `repCycle`
   ($G_j = \Box_{\alpha=1}^j C_{2m_\alpha}$), `repPath` ($H_j = \Box_{\alpha=1}^j P_{m_\alpha}$),
   and `repEvenPath` ($\Box_{\alpha=1}^j P_{2m_\alpha}$), with vertex counts and edge counts.
2. **Bipartiteness of Cartesian products** (`isBipartite_boxProd_iff`, Sabidussi 1957): for
   nonempty vertex types `V, W`, `(G □ H).IsBipartite ↔ G.IsBipartite ∧ H.IsBipartite`.
3. **Quadrilateral embeddings and orientable genus** (`IsQuadRotation`,
   `graphGenus_eq_of_isQuadRotation`): any connected bipartite graph with at least one edge that
   admits a quadrilateral rotation system has orientable genus
   `g(G) = 1 + |E(G)| / 4 - |V(G)| / 2` (in `ℚ`, and cleared `4 * g + 2 * |V| = 4 + |E|` in `ℕ`).

Note on topological surface conventions (Section 1): topological 2-manifolds, connected sums, and
orientable/nonorientable surfaces $S_g, N_k$ correspond to `IsTopologicalSurface`
(`PaperLib.Topology.Surface.Basic`) and `TauCeti.SurfaceModel.orientableGenus` /
`TauCeti.SurfaceModel.nonorientableCrosscap` (`PaperLib.Topology.Surface.PolygonalModel`), while
minimum orientable graph genus is represented by `SimpleGraph.graphGenus` via rotation systems
(`SimpleGraph.IsGraphRotation`, `SimpleGraph.RotationFace`).

## Main declarations

* `Papers.arxiv_2405_05368.repCube`, `repCycle`, `repPath`, `repEvenPath`: repeated Cartesian
  product graph families and their connectivity, bipartiteness, vertex, and edge formulas.
* `Papers.arxiv_2405_05368.isBipartite_boxProd_iff`: Sabidussi's product bipartiteness lemma.
* `Papers.arxiv_2405_05368.euler_formula`: Euler's generalized formula for connected rotation
  systems (`SimpleGraph.euler_formula_of_isGraphRotation`).
* `Papers.arxiv_2405_05368.IsQuadRotation`, `graphGenus_eq_of_isQuadRotation`: quadrilateral
  rotation systems and the exact bipartite quadrilateral genus formula.

## Source correspondence (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`)

* Section 1 (L165–187): `repCube`, `repCycle`, `repPath`, `repEvenPath`.
* Lemma `\label{thm:prodBip}` (L198–199): `isBipartite_boxProd_iff`.
* Lemma `\label{thm:euler-gen-formula}` (L203–205): `euler_formula`.
* Lemma `\label{thm:genus}` (L209–215): `graphGenus_eq_of_isQuadRotation`.
* Edge/vertex counts (L254, L275, L344): `card_vert_repCube`, `card_edgeFinset_repCube`,
  `card_vert_repCycle`, `card_edgeFinset_repCycle`, `card_vert_repPath`, `card_vert_repEvenPath`,
  `card_edgeFinset_repPath_rat`, `card_edgeFinset_repEvenPath_rat`.

## Formalization Notes

* Lemma `\label{thm:genus}` (L209–211) omits connectedness and non-degeneracy (`Nonempty G.Dart`,
  excluding $K_0, K_1$ and disconnected graphs such as $C_4 \sqcup C_4$).
* Lemma `\label{thm:prodBip}` (L198–199) requires nonempty vertex sets (as empty $G$ makes
  $G \square H$ vacuously bipartite regardless of $H$).
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Bipartiteness of Cartesian Products -/

section Bipartiteness

/-- **Sabidussi's Product Bipartiteness Lemma**:
For graphs `G` and `H` on nonempty vertex sets, `G □ H` is bipartite if and only if both `G` and
`H` are bipartite. -/
theorem isBipartite_boxProd_iff {V W : Type*} [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (G □ H).IsBipartite ↔ G.IsBipartite ∧ H.IsBipartite := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨⟨c.comp (boxProdLeft G H w₀).toHom⟩, ⟨c.comp (boxProdRight G H v₀).toHom⟩⟩
  · rintro ⟨⟨cG⟩, ⟨cH⟩⟩
    refine ⟨Coloring.mk (fun p ↦ cG p.1 + cH p.2) ?_⟩
    intro x y hxy
    rcases boxProd_adj.mp hxy with ⟨hadj, heq⟩ | ⟨hadj, heq⟩
    · intro hcol
      rw [heq] at hcol
      exact cG.valid hadj (add_right_cancel hcol)
    · intro hcol
      rw [heq] at hcol
      exact cH.valid hadj (add_left_cancel hcol)

/-- Any finite indexed Cartesian box product of bipartite graphs is bipartite. -/
theorem isBipartite_piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).IsBipartite) :
    (piBoxProd G).IsBipartite := by
  classical
  have := Fintype.ofFinite ι
  have hc : ∀ i, ∃ c : (G i).Coloring (Fin 2), True := fun i ↦ by
    obtain ⟨c⟩ := hG i; exact ⟨c, trivial⟩
  choose c _ using hc
  refine ⟨Coloring.mk (fun x ↦ ∑ i : ι, c i (x i)) ?_⟩
  rintro x y ⟨i, hadj, heq⟩ hcol
  have hsum : ∑ j ∈ Finset.univ.erase i, c j (x j) = ∑ j ∈ Finset.univ.erase i, c j (y j) :=
    Finset.sum_congr rfl fun j hj ↦ congrArg (c j) (heq j (Finset.ne_of_mem_erase hj))
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j (x j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ c j (y j)) (Finset.mem_univ i), hsum] at hcol
  exact (c i).valid hadj (add_right_cancel hcol)

/-- Any Cartesian box power of a bipartite graph is bipartite. -/
theorem isBipartite_boxPower (d : ℕ) {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) :
    (boxPower d G).IsBipartite :=
  isBipartite_piBoxProd fun _ ↦ hG

private lemma parity_add_one_ne_of_even (k : ℕ) (v : Fin (2 * (k + 1))) :
    (v + 1 : Fin (2 * (k + 1))).val % 2 ≠ v.val % 2 := by
  have hv := v.isLt
  have h1 : (1 : Fin (2 * (k + 1))).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (v + 1 : Fin (2 * (k + 1))).val = (v.val + 1) % (2 * (k + 1)) := by
    rw [Fin.val_add, h1]
  rw [hval]
  by_cases htop : v.val + 1 = 2 * (k + 1)
  · rw [htop, Nat.mod_self]; omega
  · have hlt : v.val + 1 < 2 * (k + 1) := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega

/-- Every even cycle graph `cycleGraph (2 * m)` is bipartite. -/
theorem isBipartite_cycleGraph_even (m : ℕ) : (cycleGraph (2 * m)).IsBipartite := by
  rcases m with _ | k
  · rw [mul_zero, cycleGraph_zero_eq_bot]; exact IsBipartite.bot _
  · refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro u v huv hcol
    rw [Fin.ext_iff] at hcol
    have hadj : u - v = 1 ∨ v - u = 1 := cycleGraph_adj.mp huv
    rcases hadj with h | h
    · have hu : u = v + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      rw [hu] at hcol
      exact parity_add_one_ne_of_even k v hcol
    · have hv : v = u + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      rw [hv] at hcol
      exact parity_add_one_ne_of_even k u hcol.symm

/-- Every path graph `pathGraph n` is bipartite. -/
theorem isBipartite_pathGraph (n : ℕ) : (pathGraph n).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v huv hcol
  simp only [Fin.ext_iff] at hcol
  rcases pathGraph_adj.mp huv with h | h <;> omega

end Bipartiteness

/-! ### 2. Repeated Cartesian Product Graph Families -/

section GraphFamilies

/-- The $t$-cube $Q_i^{(t)} = \Box_{\alpha=1}^i K_{t,t}$ on `Fin i → Fin t ⊕ Fin t`. -/
@[expose] def repCube (i t : ℕ) : SimpleGraph (Fin i → Fin t ⊕ Fin t) :=
  boxPower i (completeBipartiteGraph (Fin t) (Fin t))

theorem repCube_def (i t : ℕ) :
    repCube i t = boxPower i (completeBipartiteGraph (Fin t) (Fin t)) := rfl

@[simp]
theorem repCube_adj {i t : ℕ} {x y : Fin i → Fin t ⊕ Fin t} :
    (repCube i t).Adj x y ↔
      ∃ α : Fin i, (completeBipartiteGraph (Fin t) (Fin t)).Adj (x α) (y α) ∧
        ∀ β : Fin i, β ≠ α → x β = y β :=
  Iff.rfl

/-- Decidable adjacency on `repCube i t`. -/
instance instDecidableRelRepCubeAdj (i t : ℕ) : DecidableRel (repCube i t).Adj :=
  let instK : DecidableRel (completeBipartiteGraph (Fin t) (Fin t)).Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  @instDecidableRelBoxPowerAdj _ _ _ _ instK

/-- Repeated Cartesian product of even cycles $G_j = \Box_{\alpha=1}^j C_{2m_\alpha}$. -/
@[expose] def repCycle (j : ℕ) (m : Fin j → ℕ) :
    SimpleGraph (∀ α : Fin j, Fin (2 * m α)) :=
  piBoxProd fun α ↦ cycleGraph (2 * m α)

theorem repCycle_def (j : ℕ) (m : Fin j → ℕ) :
    repCycle j m = piBoxProd fun α ↦ cycleGraph (2 * m α) := rfl

@[simp]
theorem repCycle_adj {j : ℕ} {m : Fin j → ℕ} {x y : ∀ α : Fin j, Fin (2 * m α)} :
    (repCycle j m).Adj x y ↔
      ∃ α : Fin j, (cycleGraph (2 * m α)).Adj (x α) (y α) ∧
        ∀ β : Fin j, β ≠ α → x β = y β :=
  Iff.rfl

/-- Decidable adjacency on `repCycle j m`. -/
instance instDecidableRelRepCycleAdj (j : ℕ) (m : Fin j → ℕ) :
    DecidableRel (repCycle j m).Adj :=
  instDecidableRelPiBoxProdAdj fun α ↦ cycleGraph (2 * m α)

/-- Repeated Cartesian product of paths $H_j = \Box_{\alpha=1}^j P_{m_\alpha}$. -/
@[expose] def repPath (j : ℕ) (m : Fin j → ℕ) : SimpleGraph (∀ α : Fin j, Fin (m α)) :=
  piBoxProd fun α ↦ pathGraph (m α)

theorem repPath_def (j : ℕ) (m : Fin j → ℕ) :
    repPath j m = piBoxProd fun α ↦ pathGraph (m α) := rfl

@[simp]
theorem repPath_adj {j : ℕ} {m : Fin j → ℕ} {x y : ∀ α : Fin j, Fin (m α)} :
    (repPath j m).Adj x y ↔
      ∃ α : Fin j, (pathGraph (m α)).Adj (x α) (y α) ∧ ∀ β : Fin j, β ≠ α → x β = y β :=
  Iff.rfl

/-- Decidable adjacency on `repPath j m`. -/
instance instDecidableRelRepPathAdj (j : ℕ) (m : Fin j → ℕ) :
    DecidableRel (repPath j m).Adj :=
  instDecidableRelPiBoxProdAdj fun α ↦ pathGraph (m α)

/-- Repeated Cartesian product of even-order paths $\Box_{\alpha=1}^j P_{2m_\alpha}$. -/
@[expose] def repEvenPath (j : ℕ) (m : Fin j → ℕ) :
    SimpleGraph (∀ α : Fin j, Fin (2 * m α)) :=
  repPath j fun α ↦ 2 * m α

theorem repEvenPath_def (j : ℕ) (m : Fin j → ℕ) :
    repEvenPath j m = repPath j (fun α ↦ 2 * m α) := rfl

@[simp]
theorem repEvenPath_adj {j : ℕ} {m : Fin j → ℕ} {x y : ∀ α : Fin j, Fin (2 * m α)} :
    (repEvenPath j m).Adj x y ↔
      ∃ α : Fin j, (pathGraph (2 * m α)).Adj (x α) (y α) ∧
        ∀ β : Fin j, β ≠ α → x β = y β :=
  Iff.rfl

/-- Decidable adjacency on `repEvenPath j m`. -/
instance instDecidableRelRepEvenPathAdj (j : ℕ) (m : Fin j → ℕ) :
    DecidableRel (repEvenPath j m).Adj :=
  instDecidableRelRepPathAdj j fun α ↦ 2 * m α

/-- Every `t`-cube `repCube i t` is bipartite. -/
theorem isBipartite_repCube (i t : ℕ) : (repCube i t).IsBipartite :=
  isBipartite_boxPower i (IsBipartite.completeBipartiteGraph (Fin t) (Fin t))

/-- Every repeated Cartesian product of even cycles `repCycle j m` is bipartite. -/
theorem isBipartite_repCycle (j : ℕ) (m : Fin j → ℕ) : (repCycle j m).IsBipartite :=
  isBipartite_piBoxProd fun α ↦ isBipartite_cycleGraph_even (m α)

/-- Every repeated Cartesian product of paths `repPath j m` is bipartite. -/
theorem isBipartite_repPath (j : ℕ) (m : Fin j → ℕ) : (repPath j m).IsBipartite :=
  isBipartite_piBoxProd fun α ↦ isBipartite_pathGraph (m α)

/-- Every repeated Cartesian product of even-order paths `repEvenPath j m` is bipartite. -/
theorem isBipartite_repEvenPath (j : ℕ) (m : Fin j → ℕ) : (repEvenPath j m).IsBipartite :=
  isBipartite_repPath j fun α ↦ 2 * m α

/-- Every nonempty complete bipartite graph `K_{m,n}` (`1 ≤ m, 1 ≤ n`) is connected. -/
theorem connected_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).Connected := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  refine { nonempty := ⟨Sum.inl i₀⟩, preconnected := fun u v ↦ ?_ }
  rcases u with a | b <;> rcases v with c | d
  · have h1 : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl a) (Sum.inr j₀) := by simp
    have h2 : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inr j₀) (Sum.inl c) := by simp
    exact h1.reachable.trans h2.reachable
  · exact Adj.reachable (by simp)
  · exact Adj.reachable (by simp)
  · have h1 : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inr b) (Sum.inl i₀) := by simp
    have h2 : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl i₀) (Sum.inr d) := by simp
    exact h1.reachable.trans h2.reachable

/-- The `t`-cube `repCube i t` is connected whenever `1 ≤ t`. -/
theorem connected_repCube (i : ℕ) {t : ℕ} (ht : 1 ≤ t) : (repCube i t).Connected :=
  boxPower_connected (connected_completeBipartiteGraph_fin ht ht)

/-- The repeated cycle product `repCycle j m` is connected whenever `∀ α, 1 ≤ m α`. -/
theorem connected_repCycle {j : ℕ} {m : Fin j → ℕ} (hm : ∀ α, 1 ≤ m α) :
    (repCycle j m).Connected :=
  Connected.piBoxProd fun α ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hm α; omega : 2 * m α ≠ 0)
    rw [hk]
    exact connected_cycleGraph_add_one

/-- The repeated path product `repPath j m` is connected whenever `∀ α, 1 ≤ m α`. -/
theorem connected_repPath {j : ℕ} {m : Fin j → ℕ} (hm : ∀ α, 1 ≤ m α) :
    (repPath j m).Connected :=
  Connected.piBoxProd fun α ↦ connected_pathGraph.mpr (by have := hm α; omega)

/-- The repeated even-path product `repEvenPath j m` is connected whenever `∀ α, 1 ≤ m α`. -/
theorem connected_repEvenPath {j : ℕ} {m : Fin j → ℕ} (hm : ∀ α, 1 ≤ m α) :
    (repEvenPath j m).Connected :=
  connected_repPath fun α ↦ by have := hm α; omega

end GraphFamilies

/-! ### 3. Edge Counts and Combinatorial Formulas -/

section EdgeCounts

/-- Edge count of a Cartesian box product `G □ H` of finite graphs:
`|E(G □ H)| = |E(G)| * |W| + |V| * |E(H)|`. -/
theorem card_edgeFinset_boxProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (G □ H).edgeFinset.card =
      G.edgeFinset.card * Fintype.card W + Fintype.card V * H.edgeFinset.card := by
  have hsum := (G □ H).sum_degrees_eq_twice_card_edges
  have hsum2 : ∑ p : V × W, (G.degree p.1 + H.degree p.2) =
      2 * (G □ H).edgeFinset.card := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ by convert (degree_boxProd p).symm
  rw [Finset.sum_add_distrib] at hsum2
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  have hleft : ∑ p : V × W, G.degree p.1 = 2 * (G.edgeFinset.card * Fintype.card W) := by
    rw [Fintype.sum_prod_type]
    have : ∀ x : V, ∑ _y : W, G.degree x = Fintype.card W * G.degree x := fun x ↦ by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp_rw [this, ← Finset.mul_sum, hG]
    ring
  have hright : ∑ p : V × W, H.degree p.2 = 2 * (Fintype.card V * H.edgeFinset.card) := by
    rw [Fintype.sum_prod_type]
    have hsumH : ∑ x : V, ∑ y : W, H.degree (x, y).2 = ∑ _x : V, 2 * H.edgeFinset.card :=
      Finset.sum_congr rfl fun _ _ ↦ by convert hH
    rw [hsumH, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hleft, hright] at hsum2
  omega

/-- Splitting a finite indexed Cartesian product `piBoxProd` over `Fin (j + 1)` into the prefix
over `Fin j` and the last factor `j`. -/
def piBoxProdFinSuccIso {j : ℕ} {V : Fin (j + 1) → Type*}
    (G : ∀ α, SimpleGraph (V α)) :
    piBoxProd G ≃g (piBoxProd (fun α : Fin j ↦ G α.castSucc) □ G (Fin.last j)) where
  toEquiv :=
    { toFun := fun x ↦ (fun α ↦ x α.castSucc, x (Fin.last j))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun p ↦ Prod.ext
        (funext fun α ↦ by simp [Fin.snoc_castSucc])
        (by simp [Fin.snoc_last]) }
  map_rel_iff' {x y} := by
    simp only [boxProd_adj, piBoxProd_adj]
    constructor
    · rintro (⟨⟨α, hadj, heq⟩, hlast⟩ | ⟨hadj, hinit⟩)
      · refine ⟨α.castSucc, hadj, fun β hβ ↦ ?_⟩
        cases β using Fin.lastCases with
        | last => exact hlast
        | cast γ => exact heq γ fun h ↦ hβ (congrArg Fin.castSucc h)
      · refine ⟨Fin.last j, hadj, fun β hβ ↦ ?_⟩
        cases β using Fin.lastCases with
        | last => exact (hβ rfl).elim
        | cast γ => exact congrFun hinit γ
    · rintro ⟨α, hadj, heq⟩
      cases α using Fin.lastCases with
      | last => exact .inr ⟨hadj, funext fun γ ↦ heq γ.castSucc (Fin.castSucc_lt_last γ).ne⟩
      | cast γ =>
        exact .inl ⟨⟨γ, hadj, fun β hβ ↦ heq β.castSucc fun h ↦ hβ (Fin.castSucc_injective j h)⟩,
          heq (Fin.last j) (Fin.castSucc_lt_last γ).ne'⟩

/-- Splitting `repCube (i + 1) t` as `repCube i t □ K_{t,t}`. -/
def repCubeSuccIso (i t : ℕ) :
    repCube (i + 1) t ≃g (repCube i t □ completeBipartiteGraph (Fin t) (Fin t)) :=
  piBoxProdFinSuccIso fun _ : Fin (i + 1) ↦ completeBipartiteGraph (Fin t) (Fin t)

/-- Splitting `repCycle (j + 1) m` as `repCycle j (Fin.init m) □ C_{2 m_j}`. -/
def repCycleSuccIso (j : ℕ) (m : Fin (j + 1) → ℕ) :
    repCycle (j + 1) m ≃g (repCycle j (Fin.init m) □ cycleGraph (2 * m (Fin.last j))) :=
  piBoxProdFinSuccIso fun α ↦ cycleGraph (2 * m α)

/-- Splitting `repPath (j + 1) m` as `repPath j (Fin.init m) □ P_{m_j}`. -/
def repPathSuccIso (j : ℕ) (m : Fin (j + 1) → ℕ) :
    repPath (j + 1) m ≃g (repPath j (Fin.init m) □ pathGraph (m (Fin.last j))) :=
  piBoxProdFinSuccIso fun α ↦ pathGraph (m α)

/-- Splitting `repEvenPath (j + 1) m` as `repEvenPath j (Fin.init m) □ P_{2 m_j}`. -/
def repEvenPathSuccIso (j : ℕ) (m : Fin (j + 1) → ℕ) :
    repEvenPath (j + 1) m ≃g (repEvenPath j (Fin.init m) □ pathGraph (2 * m (Fin.last j))) :=
  repPathSuccIso j fun α ↦ 2 * m α

/-- Edge count of the complete bipartite graph `K_{a, b}`: `a * b`. -/
theorem card_edgeFinset_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.card = a * b := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdegL : ∀ x : Fin a, G.degree (Sum.inl x) = b := fun x ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hs : G.neighborFinset (Sum.inl x) = Finset.univ.image Sum.inr := by
      ext y; rcases y with u | v <;> simp [G]
    rw [hs, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hdegR : ∀ y : Fin b, G.degree (Sum.inr y) = a := fun y ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hs : G.neighborFinset (Sum.inr y) = Finset.univ.image Sum.inl := by
      ext x; rcases x with u | v <;> simp [G]
    rw [hs, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.sum_sum_type] at hsum
  simp only [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [mul_comm b a, ← two_mul] at hsum
  change 2 * (a * b) = 2 * (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.card at hsum
  omega

/-- Edge count of the cycle graph `C_n` for `3 ≤ n`. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (k + 3), (cycleGraph (k + 3)).degree v = 2 :=
    fun _ ↦ cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Edge count of the path graph `P_n` for `1 ≤ n`: `n - 1`. -/
theorem card_edgeFinset_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).edgeFinset.card = n - 1 := by
  classical
  let f : Fin (n - 1) → Sym2 (Fin n) := fun k ↦ s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)
  have hfinj : Function.Injective f := fun k₁ k₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
    · have h1v := congrArg (Fin.val : Fin n → ℕ) h1
      have h2v := congrArg (Fin.val : Fin n → ℕ) h2
      dsimp only at h1v h2v; omega
  have himg : (pathGraph n).edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, Finset.mem_image]
    constructor
    · intro huv
      have huv' : (pathGraph n).Adj u v := by simpa using huv
      rcases pathGraph_adj.mp huv' with h | h
      · refine ⟨⟨u.1, by have := v.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        exact congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext rfl) (Fin.ext h)
      · refine ⟨⟨v.1, by have := u.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext rfl) (Fin.ext h)
    · rintro ⟨k, -, hk⟩
      have hadj : (pathGraph n).Adj ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      have he : (s(u, v) : Sym2 (Fin n)) ∈ (pathGraph n).edgeSet := hk ▸ hadj
      exact he
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- Vertex count of the `2r`-cube `repCube i (2 * r)`: `2^(2i) * r^i`. -/
theorem card_vert_repCube (i r : ℕ) :
    Fintype.card (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) = 2 ^ (2 * i) * r ^ i := by
  simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
  rw [show 2 * r + 2 * r = 2 ^ 2 * r by ring, mul_pow, ← pow_mul]

private lemma card_edgeFinset_repCube_aux (i r : ℕ) :
    (by classical exact (repCube i (2 * r)).edgeFinset.card) =
      i * 2 ^ (2 * i) * r ^ (i + 1) := by
  classical
  induction i with
  | zero =>
    rw [zero_mul, zero_mul]
    have hempty : (repCube 0 (2 * r)).edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e he ↦ by
        induction e using Sym2.ind with | _ x y =>
        rcases (mem_edgeFinset.mp he) with ⟨α, -⟩
        exact α.elim0
    rw [hempty, Finset.card_empty]
  | succ k ih =>
    have heq := (repCubeSuccIso k (2 * r)).card_edgeFinset_eq
    convert heq.trans _ using 1
    rw [card_edgeFinset_boxProd, ih, card_vert_repCube,
      card_edgeFinset_completeBipartiteGraph, Fintype.card_sum, Fintype.card_fin]
    ring

/-- Edge count of the `2r`-cube `repCube i (2 * r)`: `i * 2^(2i) * r^(i + 1)`. -/
theorem card_edgeFinset_repCube (i r : ℕ) [DecidableRel (repCube i (2 * r)).Adj] :
    (repCube i (2 * r)).edgeFinset.card = i * 2 ^ (2 * i) * r ^ (i + 1) := by
  classical
  convert card_edgeFinset_repCube_aux i r

/-- Vertex count of `repCycle j m`: `2^j * ∏ α, m α`. -/
theorem card_vert_repCycle (j : ℕ) (m : Fin j → ℕ) :
    Fintype.card (∀ α : Fin j, Fin (2 * m α)) = 2 ^ j * ∏ α : Fin j, m α := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma card_edgeFinset_repCycle_aux (j : ℕ) (m : Fin j → ℕ) (hm : ∀ α, 2 ≤ m α) :
    (by classical exact (repCycle j m).edgeFinset.card) = j * 2 ^ j * ∏ α : Fin j, m α := by
  classical
  induction j with
  | zero =>
    rw [zero_mul, zero_mul]
    have hempty : (repCycle 0 m).edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e he ↦ by
        induction e using Sym2.ind with | _ x y =>
        rcases (mem_edgeFinset.mp he) with ⟨α, -⟩
        exact α.elim0
    rw [hempty, Finset.card_empty]
  | succ k ih =>
    have heq := (repCycleSuccIso k m).card_edgeFinset_eq
    convert heq.trans _ using 1
    rw [card_edgeFinset_boxProd, ih (Fin.init m) (fun α ↦ hm α.castSucc),
      card_vert_repCycle, card_edgeFinset_cycleGraph (by have := hm (Fin.last k); omega),
      Fintype.card_fin, Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring

/-- Edge count of `repCycle j m` (`∀ α, 2 ≤ m α`): `j * 2^j * ∏ α, m α`. -/
theorem card_edgeFinset_repCycle (j : ℕ) (m : Fin j → ℕ) (hm : ∀ α, 2 ≤ m α)
    [DecidableRel (repCycle j m).Adj] :
    (repCycle j m).edgeFinset.card = j * 2 ^ j * ∏ α : Fin j, m α := by
  classical
  convert card_edgeFinset_repCycle_aux j m hm

/-- Vertex count of `repPath j m`: `∏ α, m α`. -/
theorem card_vert_repPath (j : ℕ) (m : Fin j → ℕ) :
    Fintype.card (∀ α : Fin j, Fin (m α)) = ∏ α : Fin j, m α := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]

/-- Vertex count of `repEvenPath j m`: `2^j * ∏ α, m α`. -/
theorem card_vert_repEvenPath (j : ℕ) (m : Fin j → ℕ) :
    Fintype.card (∀ α : Fin j, Fin (2 * m α)) = 2 ^ j * ∏ α : Fin j, m α :=
  card_vert_repCycle j m

private lemma card_edgeFinset_repPath_rat_aux (j : ℕ) (m : Fin j → ℕ) (hm : ∀ α, 1 ≤ m α) :
    (by classical exact ((repPath j m).edgeFinset.card : ℚ)) =
      ((j : ℚ) - ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) * ∏ α : Fin j, (m α : ℚ) := by
  classical
  induction j with
  | zero =>
    have hempty : (repPath 0 m).edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e he ↦ by
        induction e using Sym2.ind with | _ x y =>
        rcases (mem_edgeFinset.mp he) with ⟨α, -⟩
        exact α.elim0
    simp [hempty]
  | succ k ih =>
    have heq := (repPathSuccIso k m).card_edgeFinset_eq
    have hbox := card_edgeFinset_boxProd (repPath k (Fin.init m)) (pathGraph (m (Fin.last k)))
    have hpath := card_edgeFinset_pathGraph (hm (Fin.last k))
    have hlast_pos : (m (Fin.last k) : ℚ) ≠ 0 := by
      exact_mod_cast (by have := hm (Fin.last k); omega)
    have hlast_cast : ((m (Fin.last k) - 1 : ℕ) : ℚ) = (m (Fin.last k) : ℚ) - 1 := by
      rw [Nat.cast_sub (hm (Fin.last k)), Nat.cast_one]
    have hih := ih (Fin.init m) (fun α ↦ hm α.castSucc)
    have hsub : (by classical exact (repPath (k + 1) m).edgeFinset.card) =
        (by classical exact (repPath k (Fin.init m)).edgeFinset.card) * m (Fin.last k) +
          (∏ α : Fin k, m α.castSucc) * (m (Fin.last k) - 1) := by
      convert heq.trans hbox using 1
      rw [hpath, card_vert_repPath, Fintype.card_fin]
      simp only [Fin.init]
    have hcast : (by classical exact ((repPath (k + 1) m).edgeFinset.card : ℚ)) =
        (by classical exact ((repPath k (Fin.init m)).edgeFinset.card : ℚ)) *
          (m (Fin.last k) : ℚ) +
        (∏ α : Fin k, (m α.castSucc : ℚ)) * ((m (Fin.last k) : ℚ) - 1) := by
      have hq : ((repPath (k + 1) m).edgeFinset.card : ℚ) =
          (((repPath k (Fin.init m)).edgeFinset.card * m (Fin.last k) +
            (∏ α : Fin k, m α.castSucc) * (m (Fin.last k) - 1) : ℕ) : ℚ) :=
        congrArg Nat.cast hsub
      push_cast at hq
      rwa [hlast_cast] at hq
    rw [hcast, hih, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.init]
    push_cast
    field_simp [hlast_pos]
    ring

/-- Rational edge count of `repPath j m` (`∀ α, 1 ≤ m α`). -/
theorem card_edgeFinset_repPath_rat (j : ℕ) (m : Fin j → ℕ) (hm : ∀ α, 1 ≤ m α)
    [DecidableRel (repPath j m).Adj] :
    ((repPath j m).edgeFinset.card : ℚ) =
      ((j : ℚ) - ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) * ∏ α : Fin j, (m α : ℚ) := by
  classical
  convert card_edgeFinset_repPath_rat_aux j m hm

/-- Rational edge count of `repEvenPath j m` (`∀ α, 1 ≤ m α`). -/
theorem card_edgeFinset_repEvenPath_rat (j : ℕ) (m : Fin j → ℕ) (hm : ∀ α, 1 ≤ m α)
    [DecidableRel (repEvenPath j m).Adj] :
    ((repEvenPath j m).edgeFinset.card : ℚ) =
      ((2 : ℚ) ^ j * (∏ α : Fin j, (m α : ℚ))) *
        ((j : ℚ) - (1 / 2 : ℚ) * ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) := by
  classical
  have h' := card_edgeFinset_repPath_rat_aux j (fun α ↦ 2 * m α)
    (fun α ↦ by have := hm α; omega)
  have h : ((repEvenPath j m).edgeFinset.card : ℚ) =
      ((j : ℚ) - ∑ α : Fin j, (1 : ℚ) / ((2 * m α : ℕ) : ℚ)) *
        ∏ α : Fin j, ((2 * m α : ℕ) : ℚ) := by
    convert h'
    exact repEvenPath_def j m
  rw [h]
  have hprod : (∏ α : Fin j, ((2 * m α : ℕ) : ℚ)) = (2 : ℚ) ^ j * ∏ α : Fin j, (m α : ℚ) := by
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ α : Fin j, (1 : ℚ) / ((2 * m α : ℕ) : ℚ)) =
      (1 / 2 : ℚ) * ∑ α : Fin j, (1 : ℚ) / (m α : ℚ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hprod, hsum]
  ring

end EdgeCounts

/-! ### 4. Euler's Formula and Quadrilateral Genus Formula -/

section QuadGenus

/-- Re-export of **Euler's Generalized Formula**:
for a connected finite simple graph `G` with `Nonempty G.Dart` and graph rotation system `ρ`,
`|V| - |E| + |F| = 2 - 2 * rotationGenus G ρ`. -/
theorem euler_formula {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hconn : G.Connected) (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ) :
    (Fintype.card V : ℤ) - G.edgeFinset.card + Fintype.card (RotationFace G ρ) =
      2 - 2 * (rotationGenus G ρ : ℤ) :=
  euler_formula_of_isGraphRotation hconn hd hρ

/-- A **quadrilateral rotation system** on `G`: a graph rotation system `ρ` whose every facial walk
has length `4`. -/
@[expose] def IsQuadRotation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) : Prop :=
  IsGraphRotation G ρ ∧ ∀ f : RotationFace G ρ, rotationFaceDegree G ρ f = 4

theorem isQuadRotation_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) :
    IsQuadRotation G ρ =
      (IsGraphRotation G ρ ∧ ∀ f : RotationFace G ρ, rotationFaceDegree G ρ f = 4) := rfl

@[simp]
theorem isQuadRotation_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) :
    IsQuadRotation G ρ ↔
      IsGraphRotation G ρ ∧ ∀ f : RotationFace G ρ, rotationFaceDegree G ρ f = 4 := Iff.rfl

theorem IsQuadRotation.isGraphRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (h : IsQuadRotation G ρ) :
    IsGraphRotation G ρ := h.1

theorem IsQuadRotation.faceDegree_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (h : IsQuadRotation G ρ)
    (f : RotationFace G ρ) : rotationFaceDegree G ρ f = 4 := h.2 f

/-- Double-counting edges and quadrilateral faces for a quadrilateral rotation system. -/
theorem two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hquad : IsQuadRotation G ρ) :
    2 * G.edgeFinset.card = 4 * Fintype.card (RotationFace G ρ) := by
  have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  have h4 : ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f =
      ∑ _ : RotationFace G ρ, 4 := Finset.sum_congr rfl fun f _ ↦ hquad.faceDegree_eq_four f
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  omega

/-- Any finite graph with at least one dart and a quadrilateral rotation system has at least `3`
vertices. -/
theorem three_le_card_of_isQuadRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hd : Nonempty G.Dart) (hquad : IsQuadRotation G ρ) :
    3 ≤ Fintype.card V := by
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  obtain ⟨d₀⟩ := hd
  have hF_pos : 0 < Fintype.card (RotationFace G ρ) :=
    Fintype.card_pos_iff.mpr ⟨rotationFaceOf G ρ d₀⟩
  have hE_ge2 : 2 ≤ G.edgeFinset.card := by omega
  have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono le_top)
  rw [card_edgeFinset_top_eq_card_choose_two] at hle
  by_contra! hlt
  rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
      h | h | h <;> rw [h] at hle
  · have : Nat.choose 0 2 = 0 := by decide
    omega
  · have : Nat.choose 1 2 = 0 := by decide
    omega
  · have : Nat.choose 2 2 = 1 := by decide
    omega

/-- **Bipartite Quadrilateral Genus Formula**:
If a connected finite bipartite graph `G` with at least one dart admits a quadrilateral rotation
system `ρ`, then `ρ` minimizes genus (`rotationGenus G ρ = G.graphGenus`),
`4 * G.graphGenus + 2 * |V| = 4 + |E|`, and `(G.graphGenus : ℚ) = 1 + |E| / 4 - |V| / 2`. -/
theorem graphGenus_eq_of_isQuadRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hconn : G.Connected) (hd : Nonempty G.Dart) (hbip : G.IsBipartite)
    (hquad : IsQuadRotation G ρ) :
    4 * G.graphGenus + 2 * Fintype.card V = 4 + G.edgeFinset.card ∧
      G.rotationGenus ρ = G.graphGenus ∧
      (G.graphGenus : ℚ) = 1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 := by
  have heul := euler_formula hconn hd hquad.isGraphRotation
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  have hV3 := three_le_card_of_isQuadRotation hd hquad
  have hlow := card_edgeFinset_add_four_le_of_isBipartite_of_graphGenus G hbip hV3
  have hle := graphGenus_le_rotationGenus hquad.isGraphRotation
  have hrot_eq : 4 * rotationGenus G ρ + 2 * Fintype.card V = 4 + G.edgeFinset.card := by omega
  have hgen_eq : rotationGenus G ρ = G.graphGenus := by omega
  have hnat : 4 * G.graphGenus + 2 * Fintype.card V = 4 + G.edgeFinset.card := by omega
  have hq : (G.graphGenus : ℚ) = 1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 := by
    have hnatQ : 4 * (G.graphGenus : ℚ) + 2 * (Fintype.card V : ℚ) =
        4 + (G.edgeFinset.card : ℚ) := by exact_mod_cast hnat
    linarith
  exact ⟨hnat, hgen_eq, hq⟩

end QuadGenus

end Papers.arxiv_2405_05368
