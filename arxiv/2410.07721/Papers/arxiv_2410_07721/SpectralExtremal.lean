module

public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2410_07721.Basic

import PaperLib.Combinatorics.SpectralGraph.CaoHong
import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Spectral Extremal Lemmas and Structural Properties

This module formalizes the spectral extremal preliminaries used in `arXiv:2410.07721` (Jing Gao
and Xueliang Li, "The maximum spectral radius of $\theta_{1,3,3}$-free graphs with given size"):

1. **Nikiforov / Nosal spectral Turán bound**: `cliqueFree_three_iff_completeGraph_free`,
   `lem_nikiforov` (bounding `G.adjSpectralRadius ≤ √m` for `K₃`-free graphs of size `m` with no
   isolated vertices, with equality iff `G` is complete bipartite), and `lem_nikiforov_bipartite`.
2. **Wu–Xiao–Hong edge rotation**: `lem_wu_xiao_2005` (strict increase of spectral radius when
   rotating non-adjacent neighbors from `v` to `u` with `x v ≤ x u`) and
   `rotateEdges_hasNoIsolatedVertices`.
3. **Zhai–Lin–Shu extremal structure and existence**: `two_le_degree_of_isBiconnected`,
   `IsMaxSpectralRadiusIn.connected`, `IsMaxSpectralRadiusIn.two_le_degree_of_not_adj_extremal`,
   `lem_zhai_lin_2021`, `exists_extremal_vertex_of_connected`, and
   `exists_isMaxSpectralRadiusIn_of_witness`.

## Main declarations

- `Papers.arxiv_2410_07721.cliqueFree_three_iff_completeGraph_free`,
  `Papers.arxiv_2410_07721.lem_nikiforov`,
  `Papers.arxiv_2410_07721.lem_nikiforov_bipartite`.
- `Papers.arxiv_2410_07721.lem_wu_xiao_2005`,
  `Papers.arxiv_2410_07721.rotateEdges_hasNoIsolatedVertices`.
- `Papers.arxiv_2410_07721.two_le_degree_of_isBiconnected`,
  `Papers.arxiv_2410_07721.IsMaxSpectralRadiusIn.connected`,
  `Papers.arxiv_2410_07721.IsMaxSpectralRadiusIn.two_le_degree_of_not_adj_extremal`,
  `Papers.arxiv_2410_07721.lem_zhai_lin_2021`,
  `Papers.arxiv_2410_07721.exists_extremal_vertex_of_connected`,
  `Papers.arxiv_2410_07721.exists_isMaxSpectralRadiusIn_of_witness`.

## Source correspondence

Formalizes Section 2 (`\label{lem:Nikiforov}`, lines 106–110; `\label{lem:Wu-Xiao-2005}`,
lines 113–115; `\label{lem:Zhai-Lin-2021}`, lines 118–120) of
`main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_07721

public section

open SimpleGraph
open scoped Matrix

/-! ### 1. Nikiforov / Nosal Spectral Turán Bound -/

section Nikiforov

/-- A graph is `3`-clique-free if and only if it is `(⊤ : SimpleGraph (Fin 3))`-free. -/
theorem cliqueFree_three_iff_completeGraph_free {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ (⊤ : SimpleGraph (Fin 3)).Free G := by
  simpa [SimpleGraph.completeGraph_eq_top] using
    (SimpleGraph.cliqueFree_iff_free_top_fin (G := G))

/-- Nikiforov's theorem (with Nosal's inequality): any `K₃`-free graph `G` of size `m ≥ 1` with no
isolated vertices satisfies `G.adjSpectralRadius ≤ √m`, with equality iff `G` is complete
bipartite. -/
theorem lem_nikiforov {V : Type*} [Fintype V] {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hiso : G.HasNoIsolatedVertices) (hcf : G.CliqueFree 3)
    (hcard : G.edgeFinset.card = m) :
    G.adjSpectralRadius ≤ Real.sqrt (m : ℝ) ∧
      (G.adjSpectralRadius = Real.sqrt (m : ℝ) ↔ G.IsCompleteBipartite) := by
  have hle : G.adjSpectralRadius ≤ Real.sqrt (m : ℝ) := by
    rw [← hcard]
    exact hcf.adjSpectralRadius_le_sqrt_card_edgeFinset
  have hE : 0 < G.edgeFinset.card := by omega
  have hdeg : ∀ v, 0 < G.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := hiso v
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  have heq_iff : G.adjSpectralRadius ^ 2 = (G.edgeFinset.card : ℝ) ↔ G.IsCompleteBipartite :=
    hcf.adjSpectralRadius_sq_eq_card_edgeFinset_iff_isCompleteBipartite hE hdeg
  refine ⟨hle, ?_⟩
  rw [← heq_iff, hcard]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hρ_nonneg : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  constructor
  · intro h
    rw [h, Real.sq_sqrt hm_nonneg]
  · intro h
    have hsq : G.adjSpectralRadius ^ 2 = Real.sqrt (m : ℝ) ^ 2 := by
      rw [h, Real.sq_sqrt hm_nonneg]
    exact (sq_eq_sq₀ hρ_nonneg (Real.sqrt_nonneg _)).mp hsq

/-- Any bipartite graph of size `m ≥ 1` with no isolated vertices satisfies
`G.adjSpectralRadius ≤ √m`. -/
theorem lem_nikiforov_bipartite {V : Type*} [Fintype V] {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hiso : G.HasNoIsolatedVertices) (hbip : G.IsBipartite)
    (hcard : G.edgeFinset.card = m) :
    G.adjSpectralRadius ≤ Real.sqrt (m : ℝ) :=
  (lem_nikiforov hm G hiso (hbip.cliqueFree (by omega)) hcard).1

end Nikiforov

/-! ### 2. Wu–Xiao–Hong Edge Rotation -/

section WuXiao

/-- Rotating a nonempty set `S ⊆ N_G(v) \ N_G[u]` of edges from `v` to `u` strictly increases
the spectral radius whenever `x v ≤ x u` for the Perron vector `x`, while preserving edge count.
-/
theorem lem_wu_xiao_2005 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} {S : Set V} [DecidableRel (G.rotateEdges u v S).Adj]
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius ∧
      (G.rotateEdges u v S).edgeFinset.card = G.edgeFinset.card := by
  have hx_ne : x ≠ 0 := by
    intro h0
    obtain ⟨w⟩ := hconn.nonempty
    exact (hx_pos w).ne' (congrFun h0 w)
  have hlt := hconn.adjSpectralRadius_lt_rotateEdges (u := u) (v := v) (S := S)
    (fun i ↦ (hx_pos i).le) hx_ne hx_eig hvu hS hS_ne
  exact ⟨hlt, G.rotateEdges_card_edgeFinset u v S⟩

/-- Edge rotation preserves `HasNoIsolatedVertices` provided at least one neighbor of `v` is not
rotated away. -/
theorem rotateEdges_hasNoIsolatedVertices {V : Type*} (G : SimpleGraph V)
    (hiso : G.HasNoIsolatedVertices) (u v : V) (S : Set V)
    (hz : ∃ z ∈ G.neighborSet v, z ∉ S ∨ z ∈ insert u (G.neighborSet u)) :
    (G.rotateEdges u v S).HasNoIsolatedVertices := by
  intro w
  by_cases hwv : w = v
  · rw [hwv]
    obtain ⟨z, hzv, hz_keep⟩ := hz
    refine ⟨z, ?_⟩
    change z ∈ (G.rotateEdges u v S).neighborSet v
    rw [SimpleGraph.rotateEdges_neighborSet_v]
    exact ⟨hzv, fun ⟨hzS, _, hznot⟩ ↦ hz_keep.elim (· hzS) hznot⟩
  · by_cases hwu : w = u
    · rw [hwu]
      obtain ⟨y, hy⟩ := hiso u
      refine ⟨y, ?_⟩
      change y ∈ (G.rotateEdges u v S).neighborSet u
      rw [SimpleGraph.rotateEdges_neighborSet_u]
      exact Or.inl hy
    · obtain ⟨y, hy⟩ := hiso w
      by_cases hyv : y = v
      · rw [hyv] at hy
        by_cases hrot : w ∈ S ∧ G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w
        · refine ⟨u, ?_⟩
          have huw : w ∈ (G.rotateEdges u v S).neighborSet u := by
            rw [SimpleGraph.rotateEdges_neighborSet_u]
            exact Or.inr ⟨hrot.1, hrot.2.1, fun hmem ↦ Or.elim hmem hrot.2.2.1 hrot.2.2.2⟩
          exact huw.symm
        · refine ⟨v, ?_⟩
          rw [SimpleGraph.rotateEdges_adj]
          left
          refine ⟨hy, ?_⟩
          rintro (⟨rfl, _⟩ | ⟨_, hS, hadj, hwu', hnu⟩)
          · exact hwv rfl
          · exact hrot ⟨hS, hadj, hwu', hnu⟩
      · refine ⟨y, ?_⟩
        rw [SimpleGraph.rotateEdges_adj]
        left
        refine ⟨hy, ?_⟩
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hwv rfl
        · exact hyv rfl

end WuXiao

/-! ### 3. Zhai–Lin–Shu Extremal Structure and Existence -/

section ZhaiLinShu

/-- Every vertex in a `2`-connected graph on at least `3` vertices has degree at least `2`. -/
theorem two_le_degree_of_isBiconnected {W : Type*} [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] (hcard : 3 ≤ Fintype.card W) (hFb : F.IsBiconnected) (w : W) :
    2 ≤ F.degree w := by
  classical
  by_contra hlt
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < F.degree w := by
    obtain ⟨x, hxw⟩ := exists_ne w
    obtain ⟨p⟩ := hFb.connected w x
    cases p with
    | nil => exact absurd rfl hxw
    | @cons _ y _ hadj _ =>
      exact Finset.card_pos.mpr ⟨y, (F.mem_neighborFinset w y).mpr hadj⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show F.degree w = 1 by omega)
  have hy_adj : F.Adj w y := (F.mem_neighborFinset w y).mp (by rw [hy]; simp)
  have hlt_card : ({w, y} : Finset W).card < (Finset.univ : Finset W).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨z, _, hz_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
  obtain ⟨p⟩ := hFb.preconnected_induce_compl_singleton y ⟨w, hy_adj.ne⟩ ⟨z, fun h ↦ hz_mem.2 h⟩
  cases p with
  | nil => exact hz_mem.1 rfl
  | @cons _ u _ hadj _ =>
    have hu_mem : u.1 ∈ F.neighborFinset w := (F.mem_neighborFinset w u.1).mpr hadj
    rw [hy, Finset.mem_singleton] at hu_mem
    exact u.2 hu_mem

private lemma three_le_card_of_free_of_finite {W V : Type*} [Finite W] [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : 1 ≤ G.edgeFinset.card) (hfree : F.Free G) :
    3 ≤ Nat.card W := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card]
  by_contra hlt
  have hle : Fintype.card W ≤ 2 := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with
  | _ a b =>
    have hab_adj : G.Adj a b := G.mem_edgeFinset.mp he
    let eqv := Fintype.equivFin W
    let φ : W → V := fun w ↦ if (eqv w).1 = 0 then a else b
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      by_cases hx : (eqv x).1 = 0 <;> by_cases hy : (eqv y).1 = 0 <;>
        simp only [φ, hx, hy, ↓reduceIte] at hxy
      · exact eqv.injective (Fin.ext (by omega))
      · exact absurd hxy hab_adj.ne
      · exact absurd hxy.symm hab_adj.ne
      · have h1 := (eqv x).2
        have h2 := (eqv y).2
        exact eqv.injective (Fin.ext (by omega))
    refine hfree ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
    have hne : x ≠ y := hxy.ne
    by_cases hx : (eqv x).1 = 0 <;> by_cases hy : (eqv y).1 = 0 <;>
      simp only [φ, hx, hy, ↓reduceIte]
    · exact absurd (eqv.injective (Fin.ext (by omega))) hne
    · exact hab_adj
    · exact hab_adj.symm
    · have h1 := (eqv x).2
      have h2 := (eqv y).2
      exact absurd (eqv.injective (Fin.ext (by omega))) hne

private lemma mem_supp_of_adj {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {a b : V} (ha : a ∈ c.supp) (hab : G.Adj a b) : b ∈ c.supp := by
  change G.connectedComponentMk b = c
  rw [← ha]
  exact SimpleGraph.ConnectedComponent.eq.mpr hab.reachable.symm

private lemma mem_supp_of_reachable {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {a b : V} (ha : a ∈ c.supp) (hab : G.Reachable a b) : b ∈ c.supp := by
  change G.connectedComponentMk b = c
  rw [← ha]
  exact SimpleGraph.ConnectedComponent.eq.mpr hab.symm

private lemma reachable_induce_supp {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {a b : V} (ha : a ∈ c.supp) (p : G.Walk a b) :
    (G.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, mem_supp_of_reachable ha p.reachable⟩ := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    have hv : v ∈ c.supp := mem_supp_of_adj ha huv
    exact (Adj.reachable (by exact huv)).trans (ih hv)

/-- Any extremal graph in $\mathcal{G}(m, F)$ for a `2`-connected forbidden graph `F` (with
`1 ≤ m`) is connected. -/
theorem IsMaxSpectralRadiusIn.connected {W V : Type*} [Fintype V] {m : ℕ}
    (hm : 1 ≤ m) {F : SimpleGraph W} (hFb : F.IsBiconnected)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaxSpectralRadiusIn m F G) :
    G.Connected := by
  classical
  have hmG : 1 ≤ G.edgeFinset.card := by rw [hmax.card_edgeFinset]; exact hm
  obtain ⟨e, _⟩ := Finset.card_pos.mp hmG
  have hneV : Nonempty V := by induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  by_contra hnot_conn
  obtain ⟨c₁, hc₁⟩ := G.exists_connectedComponent_adjSpectralRadius_eq
  have hnot_univ : c₁.supp ≠ Set.univ := fun huniv ↦ hnot_conn ⟨fun x y ↦ by
    have hx : x ∈ c₁.supp := by rw [huniv]; trivial
    have hy : y ∈ c₁.supp := by rw [huniv]; trivial
    exact SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ c₁.supp := by
    by_contra hforall; push Not at hforall; exact hnot_univ (Set.eq_univ_of_forall hforall)
  obtain ⟨u₀, hu₀⟩ := c₁.nonempty_supp
  have hu₀_ne : u₀ ≠ v₀ := fun h ↦ hv₀ (h ▸ hu₀)
  have hnot_adj_supp : ∀ {x : V}, x ∈ c₁.supp → ¬ G.Adj v₀ x := fun hx hadj ↦
    hv₀ (mem_supp_of_adj hx hadj.symm)
  let V' := {a : V // a ≠ v₀}
  let G' : SimpleGraph V' :=
    { Adj := fun a b ↦
        G.Adj a.1 b.1 ∨ (a.1 = u₀ ∧ G.Adj v₀ b.1) ∨ (b.1 = u₀ ∧ G.Adj v₀ a.1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with h | ⟨ha, h⟩ | ⟨ha, h⟩
        · exact G.loopless.irrefl a.1 h
        · exact hnot_adj_supp (ha ▸ hu₀) h
        · exact hnot_adj_supp (ha ▸ hu₀) h⟩ }
  let u₀' : V' := ⟨u₀, hu₀_ne⟩
  have hG'_iso : G'.HasNoIsolatedVertices := fun a ↦ by
    obtain ⟨y, hy⟩ := hmax.hasNoIsolatedVertices a.1
    by_cases hyv : y = v₀
    · subst hyv; exact ⟨u₀', Or.inr (Or.inr ⟨rfl, hy.symm⟩)⟩
    · exact ⟨⟨y, hyv⟩, Or.inl hy⟩
  let collapse : V → V' := fun x ↦ if hx : x = v₀ then u₀' else ⟨x, hx⟩
  have hcollapse_map : ∀ {x y : V}, G.Adj x y → G'.Adj (collapse x) (collapse y) := by
    intro x y hxy
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · exact absurd (hx.trans hy.symm) hxy.ne
    · subst hx; simp only [collapse, ↓reduceDIte, hy, u₀']; exact Or.inr (Or.inl ⟨rfl, hxy⟩)
    · subst hy; simp only [collapse, ↓reduceDIte, hx, u₀']; exact Or.inr (Or.inr ⟨rfl, hxy.symm⟩)
    · simp only [collapse, hx, hy, ↓reduceDIte]; exact Or.inl hxy
  have hcollapse_pt : ∀ {p q : V}, collapse p = collapse q →
      p = q ∨ (p = u₀ ∧ q = v₀) ∨ (p = v₀ ∧ q = u₀) := by
    intro p q hpq
    by_cases hp : p = v₀ <;> by_cases hq : q = v₀ <;>
      simp only [collapse, hp, hq, ↓reduceDIte, u₀'] at hpq
    · exact Or.inl (hp.trans hq.symm)
    · exact Or.inr (Or.inr ⟨hp, (congrArg Subtype.val hpq).symm⟩)
    · exact Or.inr (Or.inl ⟨congrArg Subtype.val hpq, hq⟩)
    · exact Or.inl (congrArg Subtype.val hpq)
  have hcollapse_left : ∀ {a₁ b₁ a₂ b₂ : V}, G.Adj a₁ b₁ → G.Adj a₂ b₂ →
      collapse a₁ = collapse a₂ → collapse b₁ = collapse b₂ → a₁ = a₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hca hcb
    rcases hcollapse_pt hca with h | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · exact h
    · have hb₁ : b₁ ∈ c₁.supp := mem_supp_of_adj hu₀ (ha1 ▸ ha₁)
      rcases hcollapse_pt hcb with rfl | ⟨hb1, _⟩ | ⟨hb1, _⟩
      · exact absurd hb₁ (fun h ↦ hnot_adj_supp h (ha2 ▸ ha₂))
      · rw [ha1, hb1] at ha₁
        exact absurd ha₁ (G.loopless.irrefl u₀)
      · rw [hb1] at hb₁
        exact absurd hb₁ hv₀
    · have hb₂ : b₂ ∈ c₁.supp := mem_supp_of_adj hu₀ (ha2 ▸ ha₂)
      rcases hcollapse_pt hcb with rfl | ⟨_, hb2⟩ | ⟨_, hb2⟩
      · exact absurd hb₂ (fun h ↦ hnot_adj_supp h (ha1 ▸ ha₁))
      · rw [hb2] at hb₂
        exact absurd hb₂ hv₀
      · rw [ha2, hb2] at ha₂
        exact absurd ha₂ (G.loopless.irrefl u₀)
  have hcollapse_inj : Set.InjOn (Sym2.map collapse) (G.edgeFinset : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    have hadj₁ : G.Adj x₁ y₁ := he₁
    have hadj₂ : G.Adj x₂ y₂ := he₂
    change s(collapse x₁, collapse y₁) = s(collapse x₂, collapse y₂) at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hcollapse_left hadj₁ hadj₂ h1 h2, hcollapse_left hadj₁.symm hadj₂.symm h2 h1]
    · rw [hcollapse_left hadj₁ hadj₂.symm h1 h2, hcollapse_left hadj₁.symm hadj₂ h2 h1,
        Sym2.eq_swap]
  have hcollapse_img : G.edgeFinset.image (Sym2.map collapse) = G'.edgeFinset := by
    ext e
    rw [Finset.mem_image]
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset]
    change (∃ e₀ ∈ G.edgeFinset, Sym2.map collapse e₀ = s(a, b)) ↔ G'.Adj a b
    constructor
    · rintro ⟨e₀, he₀, he₀_eq⟩
      have hmem' : Sym2.map collapse e₀ ∈ G'.edgeFinset := by
        induction e₀ using Sym2.ind with | _ x y =>
        rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢; exact hcollapse_map he₀
      rwa [he₀_eq, SimpleGraph.mem_edgeFinset] at hmem'
    · rintro (h | ⟨ha, h⟩ | ⟨hb, h⟩)
      · refine ⟨s(a.1, b.1), G.mem_edgeFinset.mpr h, ?_⟩
        change s(collapse a.1, collapse b.1) = s(a, b); simp [collapse, a.2, b.2]
      · refine ⟨s(v₀, b.1), G.mem_edgeFinset.mpr h, ?_⟩
        change s(collapse v₀, collapse b.1) = s(a, b)
        simp only [collapse, ↓reduceDIte, b.2, u₀']
        rw [show (⟨u₀, hu₀_ne⟩ : V') = a from Subtype.ext ha.symm]
      · refine ⟨s(a.1, v₀), G.mem_edgeFinset.mpr h.symm, ?_⟩
        change s(collapse a.1, collapse v₀) = s(a, b)
        simp only [collapse, a.2, ↓reduceDIte, u₀']
        rw [show (⟨u₀, hu₀_ne⟩ : V') = b from Subtype.ext hb.symm]
  have hG'_card : G'.edgeFinset.card = m := by
    rw [← hmax.card_edgeFinset, ← hcollapse_img, Finset.card_image_of_injOn hcollapse_inj]
  have hG'_free : F.Free G' := by
    rintro ⟨f⟩
    by_cases hfinW : Finite W
    · have : Fintype W := Fintype.ofFinite W
      have hW3 : 3 ≤ Nat.card W := three_le_card_of_free_of_finite hmG hmax.free
      have : Nontrivial W :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      by_cases hu_range : u₀' ∈ Set.range f
      · obtain ⟨w₀, hw₀⟩ := hu_range
        obtain ⟨w₁, hw₁⟩ := exists_ne w₀
        let cStar := G.connectedComponentMk (f w₁).1
        have hf_adj_compl : ∀ {x y : W}, x ≠ w₀ → y ≠ w₀ → F.Adj x y →
            G.Adj (f x).1 (f y).1 := by
          intro x y hx hy hxy
          have hfx_ne : (f x).1 ≠ u₀ := fun h ↦ hx (f.injective (hw₀ ▸ Subtype.ext h))
          have hfy_ne : (f y).1 ≠ u₀ := fun h ↦ hy (f.injective (hw₀ ▸ Subtype.ext h))
          rcases f.toHom.map_adj hxy with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hfx_ne
          · exact absurd h hfy_ne
        have hmem_cStar : ∀ w : W, w ≠ w₀ → (f w).1 ∈ cStar.supp := by
          intro w hw
          obtain ⟨p⟩ := hFb.preconnected_induce_compl_singleton w₀ ⟨w₁, hw₁⟩ ⟨w, hw⟩
          have hwalk : G.Walk (f w₁).1 (f w).1 :=
            p.map ⟨fun z ↦ (f z.1).1, fun {a b} hab ↦ hf_adj_compl a.2 b.2 hab⟩
          exact mem_supp_of_reachable (rfl : (f w₁).1 ∈ cStar.supp) hwalk.reachable
        let target : V := if u₀ ∈ cStar.supp then u₀ else v₀
        have htarget_ne : ∀ {y : W}, y ≠ w₀ → target ≠ (f y).1 := by
          intro y hy hEq
          by_cases hc : u₀ ∈ cStar.supp
          · simp only [target, hc, ↓reduceIte] at hEq
            exact hy (f.injective (hw₀.trans (Subtype.ext hEq))).symm
          · simp only [target, hc, ↓reduceIte] at hEq
            exact (f y).2 hEq.symm
        let φ : W → V := fun w ↦ if w = w₀ then target else (f w).1
        have hφ_inj : Function.Injective φ := by
          intro x y hxy
          by_cases hx : x = w₀ <;> by_cases hy : y = w₀ <;>
            simp only [φ, hx, hy, ↓reduceIte] at hxy
          · exact hx.trans hy.symm
          · exact absurd hxy (htarget_ne hy)
          · exact absurd hxy.symm (htarget_ne hx)
          · exact f.injective (Subtype.ext hxy)
        have hφ_w₀ : ∀ {y : W}, y ≠ w₀ → F.Adj w₀ y → G.Adj target (f y).1 := by
          intro y hy hxy
          have hadj' : G'.Adj u₀' (f y) := hw₀ ▸ f.toHom.map_adj hxy
          have hfy_ne : (f y).1 ≠ u₀ := fun h ↦ hy (f.injective (hw₀ ▸ Subtype.ext h))
          by_cases hc : u₀ ∈ cStar.supp
          · simp only [target, hc, ↓reduceIte]
            rcases hadj' with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · have hvx : G.Reachable u₀ v₀ := (SimpleGraph.ConnectedComponent.eq.mp
                (hc.trans (hmem_cStar y hy).symm)).trans h.symm.reachable
              exact absurd (mem_supp_of_reachable hu₀ hvx) hv₀
            · exact absurd h hfy_ne
          · simp only [target, hc, ↓reduceIte]
            rcases hadj' with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd (mem_supp_of_adj (hmem_cStar y hy) h.symm) hc
            · exact h
            · exact absurd h hfy_ne
        refine hmax.free ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
        by_cases hx : x = w₀
        · have hy : y ≠ w₀ := hx ▸ hxy.ne.symm
          simp only [φ, hx, hy, ↓reduceIte]
          exact hφ_w₀ hy (hx ▸ hxy)
        · by_cases hy : y = w₀
          · simp only [φ, hx, hy, ↓reduceIte]
            exact (hφ_w₀ hx (hy ▸ hxy.symm)).symm
          · simp only [φ, hx, hy, ↓reduceIte]
            exact hf_adj_compl hx hy hxy
      · refine hmax.free ⟨⟨⟨fun w ↦ (f w).1, fun {x y} hxy ↦ ?_⟩,
            Subtype.val_injective.comp f.injective⟩⟩
        have hfx_ne : (f x).1 ≠ u₀ := fun h ↦ hu_range ⟨x, Subtype.ext h⟩
        have hfy_ne : (f y).1 ≠ u₀ := fun h ↦ hu_range ⟨y, Subtype.ext h⟩
        rcases f.toHom.map_adj hxy with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hfx_ne
        · exact absurd h hfy_ne
    · exact hfinW (Finite.of_injective f f.injective)
  have hG'_le : G'.adjSpectralRadius ≤ G.adjSpectralRadius :=
    hmax.adjSpectralRadius_le G' hG'_iso hG'_free hG'_card
  let S : Set V' := {a : V' | a.1 ∈ c₁.supp}
  let c' : G'.ConnectedComponent := G'.connectedComponentMk u₀'
  have hS_sub : S ⊆ c'.supp := fun a ha ↦ by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hu₀.trans ha.symm)
    let fWalk : G.induce c₁.supp →g G' :=
      ⟨fun z ↦ ⟨z.1, fun h ↦ hv₀ (h ▸ z.2)⟩, fun {x y} hxy ↦ Or.inl hxy⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr ((reachable_induce_supp hu₀ p).map fWalk).symm
  obtain ⟨z, hz⟩ := hmax.hasNoIsolatedVertices v₀
  let z' : V' := ⟨z, hz.ne.symm⟩
  have hz'_c' : z' ∈ c'.supp :=
    mem_supp_of_adj (rfl : u₀' ∈ c'.supp) (Or.inr (Or.inl ⟨rfl, hz⟩))
  let S' : Set c'.supp := {a : c'.supp | a.1 ∈ S}
  have : Nonempty c'.supp := ⟨⟨u₀', rfl⟩⟩
  have hc'_conn : (G'.induce c'.supp).Connected := ⟨fun a b ↦ by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (a.2.trans b.2.symm)
    exact reachable_induce_supp a.2 p⟩
  have hS'_ne_univ : S' ≠ Set.univ := fun huniv ↦
    hnot_adj_supp (by
      have : (⟨z', hz'_c'⟩ : c'.supp) ∈ S' := by rw [huniv]; trivial
      exact this) hz
  have hlt_ind := hc'_conn.adjSpectralRadius_induce_lt_of_ssubset ⟨⟨u₀', rfl⟩, hu₀⟩ hS'_ne_univ
  let iso_sub : (G.induce c₁.supp) ≃g ((G'.induce c'.supp).induce S') :=
    { toFun := fun x ↦ ⟨⟨⟨x.1, fun h ↦ hv₀ (h ▸ x.2)⟩, hS_sub x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1.1, y.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj]
        refine ⟨fun h ↦ ?_, Or.inl⟩
        rcases h with h | ⟨_, hadj⟩ | ⟨_, hadj⟩
        · exact h
        · exact absurd hadj (hnot_adj_supp y.2)
        · exact absurd hadj (hnot_adj_supp x.2) }
  have hlt_G' : G.adjSpectralRadius < G'.adjSpectralRadius := by
    rw [← hc₁, iso_sub.adjSpectralRadius_eq]
    exact hlt_ind.trans_le (G'.adjSpectralRadius_induce_le c'.supp)
  exact absurd (hlt_G'.trans_le hG'_le) (lt_irrefl _)

/-- In any extremal graph in $\mathcal{G}(m, F)$ for a `2`-connected forbidden graph `F` (with
`1 ≤ m`), every vertex not adjacent to an extremal vertex `uStar` (and distinct from `uStar`) has
degree at least `2`. -/
theorem IsMaxSpectralRadiusIn.two_le_degree_of_not_adj_extremal {W V : Type*}
    [Fintype V] {m : ℕ} (hm : 1 ≤ m) {F : SimpleGraph W} (hFb : F.IsBiconnected)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaxSpectralRadiusIn m F G)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar)
    {u : V} (hu_ne : u ≠ uStar) (hu_not_adj : ¬ G.Adj uStar u) :
    2 ≤ G.degree u := by
  classical
  have hconn : G.Connected := hmax.connected hm hFb
  have hmG : 1 ≤ G.edgeFinset.card := by rw [hmax.card_edgeFinset]; exact hm
  by_contra hlt
  have hpos_u : 0 < G.degree u := by
    obtain ⟨w, hw⟩ := hmax.hasNoIsolatedVertices u
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hw⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show G.degree u = 1 by omega)
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (by rw [hv]; simp)
  have hvu : G.Adj v u := huv.symm
  have hvuStar_ne : v ≠ uStar := fun h ↦ hu_not_adj (h ▸ hvu)
  have hdeg_v : 2 ≤ G.degree v := by
    by_contra hltv
    have hpos_v : 0 < G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show G.degree v = 1 by omega)
    have hwu : w = u :=
      (Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset v u).mpr hvu)).symm
    rw [hwu] at hw
    have hclosed : ∀ {a b : V}, (a = u ∨ a = v) → G.Adj a b → b = u ∨ b = v := by
      rintro a b (rfl | rfl) hab
      · exact Or.inr (Finset.mem_singleton.mp (hv ▸ (G.mem_neighborFinset a b).mpr hab))
      · exact Or.inl (Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset a b).mpr hab))
    have hmem : ∀ {a b : V} (q : G.Walk a b), (a = u ∨ a = v) → b = u ∨ b = v := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons p₁ p₂ _ hp₁₂ _ ih => exact ih (hclosed ha hp₁₂)
    obtain ⟨p⟩ := hconn u uStar
    rcases hmem p (Or.inl rfl) with h | h <;> [exact hu_ne h.symm; exact hvuStar_ne h.symm]
  let G' := G.rotateEdges uStar v {u}
  have hG'_card : G'.edgeFinset.card = m := by
    rw [SimpleGraph.rotateEdges_card_edgeFinset, hmax.card_edgeFinset]
  have hz_keep : ∃ z ∈ G.neighborSet v,
      z ∉ ({u} : Set V) ∨ z ∈ insert uStar (G.neighborSet uStar) := by
    have hcard_lt : ({u} : Finset V).card < (G.neighborFinset v).card := by
      rw [Finset.card_singleton]; exact hdeg_v
    obtain ⟨z, hz_mem, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    rw [Finset.mem_singleton] at hz_not
    exact ⟨z, (G.mem_neighborFinset v z).mp hz_mem, Or.inl hz_not⟩
  have hG'_iso : G'.HasNoIsolatedVertices :=
    rotateEdges_hasNoIsolatedVertices G hmax.hasNoIsolatedVertices uStar v {u} hz_keep
  have hS_sub : ({u} : Set V) ⊆ G.neighborSet v \ insert uStar (G.neighborSet uStar) := by
    rintro z rfl
    refine ⟨hvu, ?_⟩
    simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, not_or]
    exact ⟨hu_ne, hu_not_adj⟩
  have hlt_rot : G.adjSpectralRadius < G'.adjSpectralRadius :=
    (lem_wu_xiao_2005 hconn hx_pos hx_eig (hx_ext v) hS_sub ⟨u, rfl⟩).1
  have hG'_free : F.Free G' := by
    rintro ⟨f⟩
    by_cases hfinW : Finite W
    · have : Fintype W := Fintype.ofFinite W
      have hW3 : 3 ≤ Fintype.card W := by
        rw [← Nat.card_eq_fintype_card]; exact three_le_card_of_free_of_finite hmG hmax.free
      by_cases hu_range : u ∈ Set.range f
      · obtain ⟨w₀, hw₀⟩ := hu_range
        have hdeg_le : F.degree w₀ ≤ G'.degree u := hw₀ ▸ f.degree_le w₀
        have hnb : G'.neighborFinset u = {uStar} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.rotateEdges_adj]
          refine ⟨?_, fun h ↦
            Or.inr (Or.inr ⟨h, Set.mem_singleton u, hvu, hu_ne, hu_not_adj⟩)⟩
          rintro (⟨huy, hnot⟩ | ⟨huu, _⟩ | ⟨hyu, _⟩)
          · have hy : y = v :=
              Finset.mem_singleton.mp (hv ▸ (G.mem_neighborFinset u y).mpr huy)
            exact absurd (Or.inr ⟨hy, Set.mem_singleton u, hvu, hu_ne, hu_not_adj⟩) hnot
          · exact absurd huu hu_ne
          · exact hyu
        have h2 : 2 ≤ F.degree w₀ := two_le_degree_of_isBiconnected hW3 hFb w₀
        have hG'_deg_u : G'.degree u = 1 := by rw [SimpleGraph.degree, hnb, Finset.card_singleton]
        omega
      · refine hmax.free ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, f.injective⟩⟩
        have hadj' := f.toHom.map_adj hab
        rw [SimpleGraph.rotateEdges_adj] at hadj'
        rcases hadj' with ⟨h, _⟩ | ⟨_, hmem, _⟩ | ⟨_, hmem, _⟩
        · exact h
        · exact absurd hmem fun h ↦ hu_range ⟨b, h⟩
        · exact absurd hmem fun h ↦ hu_range ⟨a, h⟩
    · exact hfinW (Finite.of_injective f f.injective)
  have hle_max := hmax.adjSpectralRadius_le G' hG'_iso hG'_free hG'_card
  exact absurd (hlt_rot.trans_le hle_max) (lt_irrefl _)

/-- Zhai–Lin–Shu extremal structure lemma: if `G ∈ 𝒢(m, F)` has maximum spectral radius among
`F`-free graphs of size `m ≥ 1` with no isolated vertices, and `F` is `2`-connected, then `G` is
connected and every vertex `u ∉ N_G[uStar]` for an extremal vertex `uStar` satisfies
`2 ≤ G.degree u`. -/
theorem lem_zhai_lin_2021 {W V : Type*} [Fintype V] {m : ℕ} (hm : 1 ≤ m)
    {F : SimpleGraph W} (hFb : F.IsBiconnected) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m F G) :
    G.Connected ∧
      ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v) → x ≠ 0 →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ {uStar : V}, (∀ v, x v ≤ x uStar) →
          ∀ {u : V}, u ≠ uStar → ¬ G.Adj uStar u → 2 ≤ G.degree u := by
  have hconn := hmax.connected hm hFb
  refine ⟨hconn, fun {x} hx_nn hx_ne hx_eig {uStar} hx_ext {u} hu_ne hu_not ↦ ?_⟩
  have hx_pos : ∀ v, 0 < x v := fun v ↦
    hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne hx_eig v
  exact hmax.two_le_degree_of_not_adj_extremal hm hFb hx_pos hx_eig hx_ext hu_ne hu_not

/-- Every finite connected graph admits a strictly positive unit Perron eigenvector and an
extremal vertex maximizing its entries. -/
theorem exists_extremal_vertex_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ (x : V → ℝ) (uStar : V), (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧ ∀ v, x v ≤ x uStar := by
  obtain ⟨x, hx_pos, hx_unit, hx_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  have : Nonempty V := hconn.nonempty
  obtain ⟨uStar, _, huStar⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
  exact ⟨x, uStar, hx_pos, hx_unit, hx_eig, fun v ↦ huStar v (Finset.mem_univ v)⟩

private lemma card_le_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : G.HasNoIsolatedVertices) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  calc Fintype.card V
      = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ by
        obtain ⟨w, hw⟩ := hiso v
        exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_eq_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]

/-- Given any witness graph `H` in `𝒢(m, F)`, there exists an extremal graph `G` on `Fin n`
attaining the maximum spectral radius in `𝒢(m, F)` with
`H.adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem exists_isMaxSpectralRadiusIn_of_witness {W V : Type*} [Fintype V] {m : ℕ}
    {F : SimpleGraph W} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hiso : H.HasNoIsolatedVertices) (hfree : F.Free H)
    (hcard : H.edgeFinset.card = m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsMaxSpectralRadiusIn m F G ∧ H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let Cand := Σ k : Fin (2 * m + 1),
    { G : SimpleGraph (Fin k.1) // G.HasNoIsolatedVertices ∧ F.Free G ∧ G.edgeSet.ncard = m }
  have : ∀ n : ℕ, Finite (SimpleGraph (Fin n)) := fun n ↦
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) (fun _ _ h ↦ SimpleGraph.ext h)
  have : Finite Cand := inferInstance
  have : Fintype Cand := Fintype.ofFinite Cand
  let eH : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : SimpleGraph (Fin (Fintype.card V)) := H.comap eH.symm
  let isoH : H ≃g H' := { toEquiv := eH, map_rel_iff' := fun {a b} ↦ by simp [H'] }
  have hH'_iso : H'.HasNoIsolatedVertices := fun y ↦ by
    obtain ⟨w, hw⟩ := hiso (eH.symm y)
    exact ⟨eH w, by simpa [H'] using hw⟩
  have hH'_free : F.Free H' := (SimpleGraph.free_congr_right isoH).mp hfree
  have hH'_card : H'.edgeFinset.card = m := by rw [← isoH.card_edgeFinset_eq, hcard]
  have hcardV_le : Fintype.card V ≤ 2 * m := by
    have := card_le_two_mul_card_edgeFinset H hiso; omega
  let cH : Cand := ⟨⟨Fintype.card V, Nat.lt_succ_of_le hcardV_le⟩,
    ⟨H', hH'_iso, hH'_free, (card_edgeFinset_eq_ncard H').symm.trans hH'_card⟩⟩
  let radius : Cand → ℝ := fun c ↦ c.2.1.adjSpectralRadius
  obtain ⟨cMax, _, hcMax⟩ := Finset.univ.exists_max_image radius ⟨cH, Finset.mem_univ cH⟩
  have hcMax_card : cMax.2.1.edgeFinset.card = m :=
    (card_edgeFinset_eq_ncard cMax.2.1).trans cMax.2.2.2.2
  have hmax_mem : ∀ {n : ℕ} (K : SimpleGraph (Fin n)) (dK : DecidableRel K.Adj),
      K.HasNoIsolatedVertices → F.Free K → K.edgeFinset.card = m →
      @SimpleGraph.adjSpectralRadius (Fin n) _ K dK ≤ cMax.2.1.adjSpectralRadius := by
    intro n K dK hK_iso hK_free hK_card
    have hn_le : n ≤ 2 * m := by
      have := card_le_two_mul_card_edgeFinset K hK_iso
      simp only [Fintype.card_fin] at this
      omega
    let cK : Cand := ⟨⟨n, Nat.lt_succ_of_le hn_le⟩,
      ⟨K, hK_iso, hK_free, (card_edgeFinset_eq_ncard K).symm.trans hK_card⟩⟩
    rw [SimpleGraph.adjSpectralRadius_congr dK (Classical.decRel K.Adj)]
    simpa [radius] using hcMax cK (Finset.mem_univ cK)
  refine ⟨cMax.1.1, cMax.2.1, inferInstance,
    ⟨cMax.2.2.1, cMax.2.2.2.1, hcMax_card, fun n K dK ↦ hmax_mem K dK⟩, ?_⟩
  rw [isoH.adjSpectralRadius_eq]
  exact hmax_mem H' inferInstance hH'_iso hH'_free hH'_card

end ZhaiLinShu

end

end Papers.arxiv_2410_07721
