module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.WeightedFissionTree
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Untwisted Fission Graphs, Stokes Quivers, and Complete Multipartite Graphs

This module formalizes the graph-theoretic characterization of untwisted fission trees from §1.2
(`lines 341–420`), §2.3 (`lines 979–992`), §3 Remark 6 (`lines 1120–1129`), and Appendix A
Proposition 17 (`lines 1817–1821`) of Philip Boalch, *Counting the fission trees and nonabelian
Hodge graphs* (`arXiv:2410.23358v3`):

1. **Symmetric loopless multigraphs (`FissionGraph`)**: finite vertex set $V$ with symmetric
   edge multiplicities $m(u, v) = m(v, u) \in \mathbb{N}$ and $m(v, v) = 0$, underlying support
   `SimpleGraph V`, connectedness, and ultrametricity.
2. **Fission graph of a tree (`fissionGraphOfTree`, `branchHeight`)**: for distinct leaves
   $i \ne j$ with branching height $h_{ij} = \min\{h \ge 1 \mid \mathrm{anc}_h(i) =
   \mathrm{anc}_h(j)\}$, sets edge multiplicity $m(i, j) = h_{ij} - 2$ (and
   $m_{\mathrm{Stokes}}(i, j) = h_{ij} - 1 = m(i, j) + 1$ for the Stokes quiver of Remark 1),
   proves the ultrametric inequality $h_{il} \ge \min(h_{ij}, h_{jl})$, and proves connectedness
   when $\mathrm{slope}(T) \ge 2$.
3. **Slope-$2$ complete multipartite characterization
   (`isCompleteMultipartite_support_of_slope_two`)**:
   for $k = 2$, the support graph is a connected `SimpleGraph.IsCompleteMultipartite` graph.
4. **Equipped fission graphs (`EquippedFissionGraph`, Remark 6)**: vertex-weighted fission graphs
   counted by $\psi(k, n)$ for $k \ge 2$, and the $4$-node count $k^2$ (Proposition 17).
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Symmetric loopless multigraphs (`FissionGraph`) -/

/-- A finite symmetric multigraph without self-loops (`counting.tex:341–348`). -/
structure FissionGraph where
  /-- Finite set of vertices. -/
  V : Type
  finiteV : Finite V
  /-- Edge multiplicity $m(u, v) \in \mathbb{N}$ between vertices. -/
  mult : V → V → ℕ
  /-- Symmetry of edge multiplicities. -/
  symm : ∀ u v : V, mult u v = mult v u
  /-- Absence of self-loops ($m(v, v) = 0$). -/
  loopless : ∀ v : V, mult v v = 0

attribute [instance] FissionGraph.finiteV

namespace FissionGraph

/-- Underlying simple graph of positive-multiplicity edges (`m u v > 0`). -/
def supportSimpleGraph (G : FissionGraph) : SimpleGraph G.V where
  Adj u v := 0 < G.mult u v
  symm := ⟨fun u v h ↦ by rwa [G.symm]⟩
  loopless := ⟨fun v h ↦ by simp [G.loopless] at h⟩

/-- A fission graph is connected if `G.V` is nonempty and its support graph is connected. -/
def IsConnected (G : FissionGraph) : Prop :=
  Nonempty G.V ∧ G.supportSimpleGraph.Connected

/-- Ultrametric condition on edge multiplicities: for all $u, v, w$,
$m(u, w) \le \max(m(u, v), m(v, w))$ (`counting.tex:341–348`). -/
def IsUltrametric (G : FissionGraph) : Prop :=
  ∀ u v w : G.V, G.mult u w ≤ max (G.mult u v) (G.mult v w)

/-- Maximum edge multiplicity of a fission graph ($0$ if no positive edges). -/
noncomputable def maxMult (G : FissionGraph) : ℕ :=
  let _ := Fintype.ofFinite G.V
  (Finset.univ ×ˢ Finset.univ).sup fun p : G.V × G.V ↦ G.mult p.1 p.2

theorem mult_le_maxMult (G : FissionGraph) (u v : G.V) : G.mult u v ≤ G.maxMult := by
  let _ := Fintype.ofFinite G.V
  unfold maxMult
  exact Finset.le_sup (f := fun p : G.V × G.V ↦ G.mult p.1 p.2) (Finset.mem_univ (u, v))

theorem maxMult_le_iff (G : FissionGraph) (k : ℕ) :
    G.maxMult ≤ k ↔ ∀ u v : G.V, G.mult u v ≤ k := by
  let _ := Fintype.ofFinite G.V
  unfold maxMult
  simp only [Finset.sup_le_iff, Finset.mem_product, Finset.mem_univ, and_self, forall_const,
    Prod.forall]

/-- Isomorphism of fission graphs: a bijection of vertices preserving edge multiplicities. -/
structure Iso (G₁ G₂ : FissionGraph) where
  /-- Bijection of vertex sets. -/
  equiv : G₁.V ≃ G₂.V
  mult_comm : ∀ u v : G₁.V, G₂.mult (equiv u) (equiv v) = G₁.mult u v

/-- Identity isomorphism of a fission graph. -/
def Iso.refl (G : FissionGraph) : Iso G G where
  equiv := Equiv.refl _
  mult_comm _ _ := rfl

/-- Symmetry of fission graph isomorphisms. -/
def Iso.symm {G₁ G₂ : FissionGraph} (e : Iso G₁ G₂) : Iso G₂ G₁ where
  equiv := e.equiv.symm
  mult_comm u v := by
    have h := e.mult_comm (e.equiv.symm u) (e.equiv.symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of fission graph isomorphisms. -/
def Iso.trans {G₁ G₂ G₃ : FissionGraph} (e₁ : Iso G₁ G₂) (e₂ : Iso G₂ G₃) : Iso G₁ G₃ where
  equiv := e₁.equiv.trans e₂.equiv
  mult_comm u v := (e₂.mult_comm (e₁.equiv u) (e₁.equiv v)).trans (e₁.mult_comm u v)

theorem Iso.maxMult_eq {G₁ G₂ : FissionGraph} (e : Iso G₁ G₂) : G₁.maxMult = G₂.maxMult := by
  apply le_antisymm
  · rw [maxMult_le_iff]
    intro u v
    rw [← e.mult_comm u v]
    exact G₂.mult_le_maxMult _ _
  · rw [maxMult_le_iff]
    intro u v
    rw [← e.symm.mult_comm u v]
    exact G₁.mult_le_maxMult _ _

theorem Iso.isUltrametric_iff {G₁ G₂ : FissionGraph} (e : Iso G₁ G₂) :
    G₁.IsUltrametric ↔ G₂.IsUltrametric := by
  refine ⟨fun h u v w ↦ ?_, fun h u v w ↦ ?_⟩
  · have h' := h (e.equiv.symm u) (e.equiv.symm v) (e.equiv.symm w)
    rw [← e.mult_comm, ← e.mult_comm, ← e.mult_comm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    exact h'
  · have h' := h (e.equiv u) (e.equiv v) (e.equiv w)
    rwa [e.mult_comm, e.mult_comm, e.mult_comm] at h'

theorem Iso.isConnected_iff {G₁ G₂ : FissionGraph} (e : Iso G₁ G₂) :
    G₁.IsConnected ↔ G₂.IsConnected := by
  have giso : G₁.supportSimpleGraph ≃g G₂.supportSimpleGraph :=
    { toEquiv := e.equiv
      map_rel_iff' := by
        intro u v
        simp only [supportSimpleGraph, e.mult_comm] }
  exact ⟨fun ⟨hne, hc⟩ ↦ ⟨hne.map e.equiv, giso.connected_iff.mp hc⟩,
    fun ⟨hne, hc⟩ ↦ ⟨hne.map e.equiv.symm, giso.connected_iff.mpr hc⟩⟩

end FissionGraph

/-! ### Branching height $h_{ij}$ and the fission graph of a tree (§1.2) -/

/-- Ancestor of leaf `i : T.J 1` at height `h : ℕ+`. -/
def leafAncestor (T : FissionTree) (h : ℕ+) (i : T.J 1) : T.J h :=
  T.ancestor (Subtype.mk_le_mk.mpr h.pos) i

private theorem leafAncestor_eq_of_le (T : FissionTree) {h₁ h₂ : ℕ+} (hle : h₁ ≤ h₂)
    {i j : T.J 1} (heq : leafAncestor T h₁ i = leafAncestor T h₁ j) :
    leafAncestor T h₂ i = leafAncestor T h₂ j := by
  have haux : ∀ (d : ℕ) (h : ℕ+), (h₁ : ℕ) + d = (h : ℕ) →
      leafAncestor T h i = leafAncestor T h j := by
    intro d
    induction d with
    | zero =>
      intro h hd
      have heqH : h₁ = h := Subtype.ext (by change (h₁ : ℕ) = (h : ℕ); omega)
      subst heqH
      exact heq
    | succ d ih =>
      intro h hd
      rcases h with ⟨hval, hpos⟩
      have hval_eq : hval = (h₁ : ℕ) + d + 1 := hd.symm
      subst hval_eq
      let hm : ℕ+ := ⟨(h₁ : ℕ) + d, by have := h₁.pos; omega⟩
      have hih := ih hm rfl
      have h1 := T.ancestor_step_right (h₂ := hm) (Subtype.mk_le_mk.mpr hm.pos) i
      have h2 := T.ancestor_step_right (h₂ := hm) (Subtype.mk_le_mk.mpr hm.pos) j
      exact h1.trans ((congrArg (T.π hm) hih).trans h2.symm)
  have hle' : (h₁ : ℕ) ≤ (h₂ : ℕ) := hle
  exact haux ((h₂ : ℕ) - (h₁ : ℕ)) h₂ (by omega)

/-- Existence of a height $h \ge 1$ where two leaves `i, j : T.J 1` share an ancestor. -/
theorem exists_ancestor_eq (T : FissionTree) (i j : T.J 1) :
    ∃ h : ℕ, ∃ hp : 0 < h, leafAncestor T ⟨h, hp⟩ i = leafAncestor T ⟨h, hp⟩ j := by
  obtain ⟨N, hN⟩ := T.eventually_card_one
  have h1 := hN N le_rfl
  let _ : Subsingleton (T.J N) := (Nat.card_eq_one_iff_unique.mp h1).1
  have hsub : leafAncestor T N i = leafAncestor T N j := Subsingleton.elim _ _
  exact ⟨(N : ℕ), N.pos, hsub⟩

/-- Branching height $h_{ij} = \min \{ h \in \mathbb{N}_+ \mid \mathrm{anc}_h(i) =
\mathrm{anc}_h(j) \}$ of two leaves `i, j : T.J 1` (`counting.tex:460–464`). -/
noncomputable def branchHeight (T : FissionTree) (i j : T.J 1) : ℕ :=
  by classical exact Nat.find (exists_ancestor_eq T i j)

theorem branchHeight_pos (T : FissionTree) (i j : T.J 1) :
    0 < branchHeight T i j := by
  classical exact (Nat.find_spec (exists_ancestor_eq T i j)).1

theorem ancestor_branchHeight (T : FissionTree) (i j : T.J 1) :
    leafAncestor T ⟨branchHeight T i j, branchHeight_pos T i j⟩ i =
      leafAncestor T ⟨branchHeight T i j, branchHeight_pos T i j⟩ j := by
  classical
  exact (Nat.find_spec (exists_ancestor_eq T i j)).2

theorem branchHeight_le_iff (T : FissionTree) (i j : T.J 1) (h : ℕ) (hp : 0 < h) :
    branchHeight T i j ≤ h ↔ leafAncestor T ⟨h, hp⟩ i = leafAncestor T ⟨h, hp⟩ j := by
  classical
  refine ⟨fun hle ↦ ?_, fun heq ↦ ?_⟩
  · let h₀ : ℕ+ := ⟨branchHeight T i j, branchHeight_pos T i j⟩
    have hle' : h₀ ≤ ⟨h, hp⟩ := Subtype.mk_le_mk.mpr hle
    exact leafAncestor_eq_of_le T hle' (ancestor_branchHeight T i j)
  · exact Nat.find_min' (exists_ancestor_eq T i j) (m := h) ⟨hp, heq⟩

theorem branchHeight_symm (T : FissionTree) (i j : T.J 1) :
    branchHeight T i j = branchHeight T j i := by
  apply le_antisymm
  · rw [branchHeight_le_iff T i j (branchHeight T j i) (branchHeight_pos T j i)]
    exact (ancestor_branchHeight T j i).symm
  · rw [branchHeight_le_iff T j i (branchHeight T i j) (branchHeight_pos T i j)]
    exact (ancestor_branchHeight T i j).symm

theorem branchHeight_self (T : FissionTree) (i : T.J 1) :
    branchHeight T i i = 1 := by
  apply le_antisymm
  · exact (branchHeight_le_iff T i i 1 Nat.one_pos).mpr rfl
  · exact branchHeight_pos T i i

theorem two_le_branchHeight (T : FissionTree) {i j : T.J 1} (hij : i ≠ j) :
    2 ≤ branchHeight T i j := by
  have hpos : 1 ≤ branchHeight T i j := branchHeight_pos T i j
  by_contra hlt
  have heq1 : branchHeight T i j = 1 := by omega
  have hanc : leafAncestor T 1 i = leafAncestor T 1 j :=
    (branchHeight_le_iff T i j 1 Nat.one_pos).mp (by omega)
  exact hij ((T.ancestor_rec_zero 1 i).symm.trans (hanc.trans (T.ancestor_rec_zero 1 j)))

theorem branchHeight_le_slope_succ (T : FissionTree) (i j : T.J 1) :
    branchHeight T i j ≤ T.slope + 1 := by
  refine (branchHeight_le_iff T i j (T.slope + 1) (Nat.succ_pos _)).mpr ?_
  have h1 : Nat.card (T.J ⟨T.slope + 1, Nat.succ_pos _⟩) = 1 :=
    (T.slope_le_iff T.slope).mp le_rfl
  let _ : Subsingleton (T.J ⟨T.slope + 1, Nat.succ_pos _⟩) :=
    (Nat.card_eq_one_iff_unique.mp h1).1
  exact Subsingleton.elim _ _

/-- **Ultrametric inequality (`counting.tex:466–468`)**: for all leaves $i, j, l \in J_1$,
$h_{il} \le \max(h_{ij}, h_{jl})$. -/
theorem branchHeight_le_max (T : FissionTree) (i j l : T.J 1) :
    branchHeight T i l ≤ max (branchHeight T i j) (branchHeight T j l) := by
  let m := max (branchHeight T i j) (branchHeight T j l)
  have hm_pos : 0 < m := lt_of_lt_of_le (branchHeight_pos T i j) (Nat.le_max_left _ _)
  have hij : leafAncestor T ⟨m, hm_pos⟩ i = leafAncestor T ⟨m, hm_pos⟩ j :=
    (branchHeight_le_iff T i j m hm_pos).mp (Nat.le_max_left _ _)
  have hjl : leafAncestor T ⟨m, hm_pos⟩ j = leafAncestor T ⟨m, hm_pos⟩ l :=
    (branchHeight_le_iff T j l m hm_pos).mp (Nat.le_max_right _ _)
  exact (branchHeight_le_iff T i l m hm_pos).mpr (hij.trans hjl)

/-- Edge multiplicity $m(i, j) = h_{ij} - 2$ for $i \ne j$ and $0$ for $i = j$. -/
noncomputable def treeEdgeMult (T : FissionTree) (i j : T.J 1) : ℕ :=
  by classical exact if i = j then 0 else branchHeight T i j - 2

theorem treeEdgeMult_def (T : FissionTree) [DecidableEq (T.J 1)] (i j : T.J 1) :
    treeEdgeMult T i j = if i = j then 0 else branchHeight T i j - 2 := by
  classical
  unfold treeEdgeMult
  split_ifs <;> rfl

theorem treeEdgeMult_self (T : FissionTree) (i : T.J 1) :
    treeEdgeMult T i i = 0 := by
  unfold treeEdgeMult
  classical
  simp

theorem treeEdgeMult_of_ne (T : FissionTree) {i j : T.J 1} (hij : i ≠ j) :
    treeEdgeMult T i j = branchHeight T i j - 2 := by
  unfold treeEdgeMult
  classical
  simp [hij]

/-- The **fission graph** $\Gamma(\mathcal{T})$ of an untwisted fission tree $\mathcal{T}$
(`counting.tex:460–468`), with vertex set $J_1$ and edge multiplicities $m(i, j) = h_{ij} - 2$
for $i \ne j$. -/
noncomputable def fissionGraphOfTree (T : FissionTree) : FissionGraph where
  V := T.J 1
  finiteV := T.finiteJ 1
  mult := treeEdgeMult T
  symm i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · rw [treeEdgeMult_of_ne T hij, treeEdgeMult_of_ne T (Ne.symm hij), branchHeight_symm]
  loopless := treeEdgeMult_self T

/-- **Remark 1 (`counting.tex:477–482`)**: the Stokes quiver edge multiplicity
$m_{\mathrm{Stokes}}(i, j) = h_{ij} - 1 = m(i, j) + 1$ for $i \ne j$ (and $0$ on diagonal). -/
noncomputable def stokesQuiverMult (T : FissionTree) (i j : T.J 1) : ℕ :=
  by classical exact if i = j then 0 else branchHeight T i j - 1

theorem stokesQuiverMult_eq_succ {T : FissionTree} {i j : T.J 1} (hij : i ≠ j) :
    stokesQuiverMult T i j = (fissionGraphOfTree T).mult i j + 1 := by
  have h2 := two_le_branchHeight T hij
  have hm : (fissionGraphOfTree T).mult i j = branchHeight T i j - 2 := treeEdgeMult_of_ne T hij
  have hs : stokesQuiverMult T i j = branchHeight T i j - 1 := by
    unfold stokesQuiverMult; classical simp [hij]
  omega

theorem isUltrametric_fissionGraphOfTree (T : FissionTree) :
    (fissionGraphOfTree T).IsUltrametric := by
  intro (u : T.J 1) (v : T.J 1) (w : T.J 1)
  change treeEdgeMult T u w ≤ max (treeEdgeMult T u v) (treeEdgeMult T v w)
  by_cases huw : u = w
  · subst huw
    rw [treeEdgeMult_self]
    exact Nat.zero_le _
  · by_cases huv : u = v
    · subst huv; rw [treeEdgeMult_self]; exact Nat.le_max_right _ _
    · by_cases hvw : v = w
      · subst hvw; rw [treeEdgeMult_self]; exact Nat.le_max_left _ _
      · rw [treeEdgeMult_of_ne T huv, treeEdgeMult_of_ne T hvw, treeEdgeMult_of_ne T huw]
        have hm := branchHeight_le_max T u v w
        omega

theorem maxMult_fissionGraphOfTree_le (T : FissionTree) :
    (fissionGraphOfTree T).maxMult ≤ T.slope - 1 := by
  rw [FissionGraph.maxMult_le_iff]
  intro (u : T.J 1) (v : T.J 1)
  change treeEdgeMult T u v ≤ T.slope - 1
  by_cases huv : u = v
  · subst huv; rw [treeEdgeMult_self]; omega
  · rw [treeEdgeMult_of_ne T huv]
    have hle := branchHeight_le_slope_succ T u v
    omega

/-- **Connectedness (`counting.tex:469–472`)**: if $T.\mathrm{slope} \ge 2$, then
`fissionGraphOfTree T` is connected (`(fissionGraphOfTree T).IsConnected`). -/
theorem isConnected_fissionGraphOfTree_of_two_le_slope {T : FissionTree} (hs : 2 ≤ T.slope) :
    (fissionGraphOfTree T).IsConnected := by
  have hpos : 0 < Nat.card (T.J 1) := T.one_le_numLeaves
  have hne1 : Nonempty (fissionGraphOfTree T).V := (Nat.card_pos_iff.mp hpos).1
  refine ⟨hne1, SimpleGraph.Connected.mk fun (u : T.J 1) (v : T.J 1) ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_cases hgt2 : 2 < branchHeight T u v
    · refine SimpleGraph.Adj.reachable ?_
      change 0 < treeEdgeMult T u v
      rw [treeEdgeMult_of_ne T huv]
      omega
    · have heq2 : branchHeight T u v = 2 := by
        have h2 := two_le_branchHeight T huv; omega
      have hcard2 : 2 ≤ Nat.card (T.J 2) :=
        T.two_le_card_J_of_le_slope (h := 2) (by change 2 ≤ T.slope; omega)
      let _ := Fintype.ofFinite (T.J 2)
      rw [Nat.card_eq_fintype_card] at hcard2
      obtain ⟨y₁, y₂, hy12⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard2)
      have hanc2 : leafAncestor T ⟨2, by omega⟩ u = leafAncestor T ⟨2, by omega⟩ v :=
        (branchHeight_le_iff T u v 2 (by omega)).mp (by omega)
      have hex : ∃ y : T.J ⟨2, by omega⟩, y ≠ leafAncestor T ⟨2, by omega⟩ u := by
        by_cases h1 : y₁ = leafAncestor T ⟨2, by omega⟩ u
        · exact ⟨y₂, fun h2 ↦ hy12 (h1.trans h2.symm)⟩
        · exact ⟨y₁, h1⟩
      obtain ⟨y, hy⟩ := hex
      obtain ⟨w, hw⟩ := T.surjective_π 1 y
      have hancw : leafAncestor T ⟨2, by omega⟩ w = y := hw
      have huw : 2 < branchHeight T u w := by
        by_contra hle
        have hanc := (branchHeight_le_iff T u w 2 (by omega)).mp (Nat.not_lt.mp hle)
        exact hy (hancw.symm.trans hanc.symm)
      have hvw : 2 < branchHeight T v w := by
        by_contra hle
        have hanc := (branchHeight_le_iff T v w 2 (by omega)).mp (Nat.not_lt.mp hle)
        exact hy (hancw.symm.trans (hanc.symm.trans hanc2.symm))
      have hadj1 : (fissionGraphOfTree T).supportSimpleGraph.Adj u w := by
        have hne : u ≠ w := fun h ↦ by subst h; rw [branchHeight_self] at huw; omega
        change 0 < treeEdgeMult T u w
        rw [treeEdgeMult_of_ne T hne]
        omega
      have hadj2 : (fissionGraphOfTree T).supportSimpleGraph.Adj w v := by
        have hne : w ≠ v := fun h ↦ by subst h; rw [branchHeight_self] at hvw; omega
        change 0 < treeEdgeMult T w v
        rw [treeEdgeMult_of_ne T hne, branchHeight_symm]
        omega
      exact hadj1.reachable.trans hadj2.reachable

/-! ### §2.3: Slope-$2$ fission graphs are connected complete multipartite graphs -/

/-- **§2.3 (`counting.tex:962–973`)**: for any fission tree $T$ of slope $2$, the support graph
of $\Gamma(T)$ is a connected complete multipartite graph (`SimpleGraph.IsCompleteMultipartite`),
whose independent parts are the fibers of $T.\pi_1 : J_1 \twoheadrightarrow J_2$. -/
theorem isCompleteMultipartite_support_of_slope_two {T : FissionTree} (hs : T.slope = 2) :
    (fissionGraphOfTree T).IsConnected ∧
      (fissionGraphOfTree T).supportSimpleGraph.IsCompleteMultipartite := by
  refine ⟨isConnected_fissionGraphOfTree_of_two_le_slope (by omega), ?_⟩
  rw [SimpleGraph.isCompleteMultipartite_iff]
  refine ⟨T.J 2, fun y ↦ {i : T.J 1 // T.π 1 i = y}, fun y ↦ ?_, ⟨?_⟩⟩
  · obtain ⟨i, hi⟩ := T.surjective_π 1 y
    exact ⟨⟨i, hi⟩⟩
  · refine
      { toFun := fun (i : T.J 1) ↦ ⟨T.π 1 i, ⟨i, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨y, ⟨i, hi⟩⟩ ↦ by subst hi; rfl
        map_rel_iff' := by
          intro (i : T.J 1) (j : T.J 1)
          change (T.π 1 i ≠ T.π 1 j) ↔ 0 < treeEdgeMult T i j
          by_cases hij : i = j
          · subst hij; rw [treeEdgeMult_self]; simp
          · have hle3 : branchHeight T i j ≤ 3 := by
              have h := branchHeight_le_slope_succ T i j; omega
            have h2 := two_le_branchHeight T hij
            have hanc2 : leafAncestor T ⟨2, by omega⟩ i = T.π 1 i := rfl
            have hanc2' : leafAncestor T ⟨2, by omega⟩ j = T.π 1 j := rfl
            rw [treeEdgeMult_of_ne T hij]
            constructor
            · intro hne
              have hnot2 : ¬ branchHeight T i j ≤ 2 := by
                rw [branchHeight_le_iff T i j 2 (by omega), hanc2, hanc2']
                exact hne
              omega
            · intro hpos heq
              have hle2 : branchHeight T i j ≤ 2 :=
                (branchHeight_le_iff T i j 2 (by omega)).mpr (hanc2.trans (heq.trans hanc2'.symm))
              omega }

private def mpSlopeTwoJ (a b : ℕ) (h : ℕ+) : Type :=
  match h.val with
  | 1 => Fin a
  | 2 => Fin b
  | _ => PUnit

private def mpSlopeTwoPi {a b : ℕ} (p : Fin a → Fin b) :
    (h : ℕ+) → mpSlopeTwoJ a b h → mpSlopeTwoJ a b (h + 1)
  | ⟨1, _⟩ => p
  | ⟨_ + 2, _⟩ => fun _ ↦ PUnit.unit

private def mpSlopeTwoTree {a b : ℕ} (hb : 0 < b) (p : Fin a → Fin b)
    (hp : Function.Surjective p) : FissionTree where
  J := mpSlopeTwoJ a b
  finiteJ
    | ⟨1, _⟩ => inferInstanceAs (Finite (Fin a))
    | ⟨2, _⟩ => inferInstanceAs (Finite (Fin b))
    | ⟨_ + 3, _⟩ => inferInstanceAs (Finite PUnit)
  π := mpSlopeTwoPi p
  surjective_π
    | ⟨1, _⟩ => hp
    | ⟨2, _⟩ => fun ⟨⟩ ↦ ⟨⟨0, hb⟩, rfl⟩
    | ⟨_ + 3, _⟩ => fun ⟨⟩ ↦ ⟨PUnit.unit, rfl⟩
  eventually_card_one := ⟨3, fun ⟨k, hk⟩ hh ↦ by
    change 3 ≤ k at hh
    rcases k with _ | _ | _ | k'
    · omega
    · omega
    · omega
    · change Nat.card PUnit = 1; exact Nat.card_unique⟩

/-- **§2.3 converse (`counting.tex:979–990`)**: every finite connected complete multipartite simple
graph on at least $2$ vertices arises, up to graph isomorphism, as the support graph of a slope-$2$
untwisted fission tree $T$ (with maximum edge multiplicity $1$). -/
theorem exists_slope_two_tree_of_isCompleteMultipartite {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 2 ≤ Nat.card V)
    (hmp : G.IsCompleteMultipartite) :
    ∃ T : FissionTree, T.slope = 2 ∧
      Nonempty (G ≃g (fissionGraphOfTree T).supportSimpleGraph) := by
  classical
  rw [SimpleGraph.isCompleteMultipartite_iff] at hmp
  obtain ⟨ι, P, hneP, ⟨eG⟩⟩ := hmp
  have : Finite (Σ i : ι, P i) := Finite.of_equiv V eG.toEquiv
  have : Finite ι := Finite.of_surjective Sigma.fst fun i ↦ ⟨⟨i, (hneP i).some⟩, rfl⟩
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite ι
  have hcardV : 2 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨wlk⟩ := hconn u v
  have hex_edge : ∃ a b : V, G.Adj a b := by
    rcases wlk with _ | @⟨_, b, _, hadj, _⟩
    · exact absurd rfl huv
    · exact ⟨u, b, hadj⟩
  obtain ⟨u₀, v₀, hadj₀⟩ := hex_edge
  have hne_ι : (eG u₀).1 ≠ (eG v₀).1 := eG.map_rel_iff.mpr hadj₀
  have hcard_ι : 2 ≤ Fintype.card ι :=
    Fintype.one_lt_card_iff.mpr ⟨(eG u₀).1, (eG v₀).1, hne_ι⟩
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p : Fin (Fintype.card V) → Fin (Fintype.card ι) := fun a ↦ eι (eG (eV.symm a)).1
  have hp : Function.Surjective p := fun b ↦ by
    let y : Σ i : ι, P i := ⟨eι.symm b, (hneP (eι.symm b)).some⟩
    refine ⟨eV (eG.symm y), ?_⟩
    dsimp only [p]
    simp [y]
  let T : FissionTree := mpSlopeTwoTree (by omega) p hp
  have hsT : T.slope = 2 := by
    apply le_antisymm
    · rw [T.slope_le_iff 2]
      change Nat.card PUnit = 1
      exact Nat.card_unique
    · by_contra hlt
      have hs1 : T.slope ≤ 1 := by omega
      have hc := (T.slope_le_iff 1).mp hs1
      change Nat.card (Fin (Fintype.card ι)) = 1 at hc
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
      omega
  refine ⟨T, hsT, ⟨{
    toEquiv := eV
    map_rel_iff' := fun {x y} ↦ by
      change 0 < treeEdgeMult T (eV x) (eV y) ↔ G.Adj x y
      rw [← eG.map_rel_iff]
      change 0 < treeEdgeMult T (eV x) (eV y) ↔ (eG x).1 ≠ (eG y).1
      by_cases hxy : x = y
      · subst hxy
        rw [treeEdgeMult_self T (eV x)]
        simp
      · have hexy : (eV x : T.J 1) ≠ (eV y : T.J 1) := fun h ↦ hxy (eV.injective h)
        have hle3 : branchHeight T (eV x) (eV y) ≤ 3 := by
          have h := branchHeight_le_slope_succ T (eV x) (eV y); omega
        have h2 := two_le_branchHeight T hexy
        rw [treeEdgeMult_of_ne T hexy]
        have hp_eq : ∀ z : V, T.π 1 (eV z) = eι (eG z).1 := fun z ↦ by
          change p (eV z) = eι (eG z).1
          dsimp only [p]
          rw [Equiv.symm_apply_apply]
        constructor
        · intro hpos heq
          have hle2 : branchHeight T (eV x) (eV y) ≤ 2 :=
            (branchHeight_le_iff T (eV x) (eV y) 2 (by omega)).mpr (by
              change T.π 1 (eV x) = T.π 1 (eV y)
              rw [hp_eq x, hp_eq y, heq])
          omega
        · intro hne
          have hnot2 : ¬ branchHeight T (eV x) (eV y) ≤ 2 := by
            rw [branchHeight_le_iff T (eV x) (eV y) 2 (by omega)]
            change T.π 1 (eV x) ≠ T.π 1 (eV y)
            rw [hp_eq x, hp_eq y]
            exact fun h ↦ hne (eι.injective h)
          omega }⟩⟩

/-! ### §3 Remark 6: Equipped fission graphs -/

/-- **Remark 6 (`counting.tex:1120–1129`)**: an equipped fission graph is a fission graph with
positive integer vertex weights $n : V \to \mathbb{Z}_{\ge 1}$ of rank $\sum_{v \in V} n(v)$. -/
structure EquippedFissionGraph extends FissionGraph where
  /-- Positive integer multiplicity assigned to each vertex. -/
  weight : V → ℕ+

/-- Rank $\sum_{v \in V} n(v)$ of an equipped fission graph. -/
noncomputable def EquippedFissionGraph.rank (G : EquippedFissionGraph) : ℕ :=
  let _ := Fintype.ofFinite G.V
  ∑ v : G.V, (G.weight v : ℕ)

theorem EquippedFissionGraph.rank_eq_sum (G : EquippedFissionGraph) [Fintype G.V] :
    G.rank = ∑ v : G.V, (G.weight v : ℕ) := by
  unfold EquippedFissionGraph.rank
  convert rfl

/-- Equip the fission graph of a weighted fission tree `W` with its leaf multiplicities. -/
noncomputable def equippedFissionGraphOfWeightedTree (W : WeightedFissionTree) :
    EquippedFissionGraph where
  toFissionGraph := fissionGraphOfTree W.toFissionTree
  weight := W.mult

theorem rank_equippedFissionGraphOfWeightedTree (W : WeightedFissionTree) :
    (equippedFissionGraphOfWeightedTree W).rank = W.rank := by
  let _ := Fintype.ofFinite (W.J 1)
  rw [EquippedFissionGraph.rank, W.rank_eq_sum]
  rfl

end Papers.arxiv_2410_23358
