module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Euijun Song, "Quantum walk on simplicial
   complexes for simplicial community detection", arXiv:2401.00699 (v3),
   https://arxiv.org/abs/2401.00699v3, DOI: https://doi.org/10.1007/s11128-024-04415-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00699.HodgeLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic

/-!
# Simplicial Communities, Up/Down Duality, and Simplicial Modularity

This module formalizes Section 3 of Euijun Song (arXiv:2401.00699v3): higher-order walks and
connectivity on simplicial complexes, `n`-up and `n`-down simplicial communities, the canonical
duality equivalence `\zeta : \Pi_{n+1}^d \simeq \hat{\Pi}_n^u`, the nonzero-eigenvalue spectral
correspondence between `L_n^{up}` and `L_{n+1}^{down}`, and simplicial modularity `Q_n` with its
basic properties (symmetry, zero row sums, trace-sum formula, triviality on the indiscrete or
all-but-one-isolated partitions, and `Q_n \le 1`).

## Main declarations

* `Papers.arxiv_2401_00699.UpperWalk`, `Papers.arxiv_2401_00699.UpperConnected`,
  `Papers.arxiv_2401_00699.LowerWalk`, `Papers.arxiv_2401_00699.LowerConnected`:
  higher-order walks and connectivity, with sequence characterizations
  `upperConnected_iff_exists_seq` and `lowerConnected_iff_exists_seq`.
* `Papers.arxiv_2401_00699.UpCommunity`, `Papers.arxiv_2401_00699.DownCommunity`,
  `Papers.arxiv_2401_00699.NonIsolatedUpCommunity`: connected-component communities and
  non-isolated `n`-up communities.
* `Papers.arxiv_2401_00699.upDownCommunityEquiv`,
  `Papers.arxiv_2401_00699.upDownCommunityEquiv_supp`: the canonical bijection between
  `(n + 1)`-down communities and non-isolated `n`-up communities.
* `Papers.arxiv_2401_00699.hodgeUpMatrix_eigenvector_to_hodgeDownMatrix`,
  `Papers.arxiv_2401_00699.hodgeDownMatrix_eigenvector_to_hodgeUpMatrix`: spectral and support
  correspondence for nonzero eigenvalues of `L_n^{up}` and `L_{n+1}^{down}`.
* `Papers.arxiv_2401_00699.downCommunityFinpartition`,
  `Papers.arxiv_2401_00699.communityIndicatorMatrix`,
  `Papers.arxiv_2401_00699.modularityMatrix`,
  `Papers.arxiv_2401_00699.simplicialModularity`: simplicial modularity and its bounds.

## Source correspondence

* `Manuscript_QW.tex` (arXiv:2401.00699v3), Section 3 (`secsimsomm`, lines 129-171) and
  Section 5 (line 286, zero modularity when all communities except one are isolated).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00699

open AbstractSimplicialComplex Finset
open scoped Matrix

section Walks

variable {ι : Type*}

/-- An `n`-upper-walk between two `n`-simplices of `K`. -/
abbrev UpperWalk (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) : Type _ := (upperAdjGraph K n).Walk σ σ'

/-- Two `n`-simplices are `n`-upper-connected if an `n`-upper-walk connects them. -/
def UpperConnected (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) : Prop := (upperAdjGraph K n).Reachable σ σ'

theorem upperConnected_def (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    UpperConnected K n σ σ' ↔ (upperAdjGraph K n).Reachable σ σ' := Iff.rfl

@[simp]
theorem upperConnected_iff {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} :
    UpperConnected K n σ σ' ↔ (upperAdjGraph K n).Reachable σ σ' := Iff.rfl

theorem upperConnected_refl (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ : K.RealizationCell n) : UpperConnected K n σ σ := SimpleGraph.Reachable.refl σ

theorem upperConnected_symm {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} (h : UpperConnected K n σ σ') :
    UpperConnected K n σ' σ := SimpleGraph.Reachable.symm h

theorem upperConnected_trans {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' σ'' : K.RealizationCell n} (h1 : UpperConnected K n σ σ')
    (h2 : UpperConnected K n σ' σ'') : UpperConnected K n σ σ'' :=
  SimpleGraph.Reachable.trans h1 h2

/-- An `n`-lower-walk between two `n`-simplices of `K`. -/
abbrev LowerWalk (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) : Type _ := (lowerAdjGraph K n).Walk σ σ'

/-- Two `n`-simplices are `n`-lower-connected if an `n`-lower-walk connects them. -/
def LowerConnected (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) : Prop := (lowerAdjGraph K n).Reachable σ σ'

theorem lowerConnected_def (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    LowerConnected K n σ σ' ↔ (lowerAdjGraph K n).Reachable σ σ' := Iff.rfl

@[simp]
theorem lowerConnected_iff {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} :
    LowerConnected K n σ σ' ↔ (lowerAdjGraph K n).Reachable σ σ' := Iff.rfl

theorem lowerConnected_refl (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ : K.RealizationCell n) : LowerConnected K n σ σ := SimpleGraph.Reachable.refl σ

theorem lowerConnected_symm {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} (h : LowerConnected K n σ σ') :
    LowerConnected K n σ' σ := SimpleGraph.Reachable.symm h

theorem lowerConnected_trans {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' σ'' : K.RealizationCell n} (h1 : LowerConnected K n σ σ')
    (h2 : LowerConnected K n σ' σ'') : LowerConnected K n σ σ'' :=
  SimpleGraph.Reachable.trans h1 h2

private theorem reachable_iff_exists_seq {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.Reachable u v ↔
      ∃ (p : ℕ) (s : Fin (p + 1) → V),
        s 0 = u ∧ s (Fin.last p) = v ∧ ∀ i : Fin p, G.Adj (s i.castSucc) (s i.succ) := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.length, fun i ↦ w.getVert i, w.getVert_zero, w.getVert_length, fun i ↦ ?_⟩
    simpa [Fin.val_castSucc, Fin.val_succ] using w.adj_getVert_succ i.isLt
  · rintro ⟨p, s, hs0, hsp, hadj⟩
    revert s
    induction p generalizing u with
    | zero =>
      intro s hs0 hsp _
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [show u = v from by rw [← hs0, h0, hsp]]
    | succ q ih =>
      intro s hs0 hsp hadj
      have h0 : (0 : Fin (q + 1)).castSucc = 0 := Fin.ext rfl
      have hadj0 : G.Adj u (s (Fin.succ 0)) := by rw [← hs0, ← h0]; exact hadj 0
      refine hadj0.reachable.trans (ih (s (Fin.succ 0)) (s ∘ Fin.succ) rfl ?_ fun i ↦ ?_)
      · have hlast : Fin.succ (Fin.last q) = Fin.last (q + 1) := Fin.ext rfl
        rw [Function.comp_apply, hlast, hsp]
      · have hi1 : Fin.succ i.castSucc = i.succ.castSucc := Fin.ext rfl
        have hi2 : Fin.succ i.succ = i.succ.succ := Fin.ext rfl
        rw [Function.comp_apply, Function.comp_apply, hi1, hi2]; exact hadj i.succ

/-- Two `n`-simplices are `n`-upper-connected if and only if there is a finite sequence of
`n`-simplices joining them whose consecutive pairs are upper adjacent. -/
theorem upperConnected_iff_exists_seq (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    UpperConnected K n σ σ' ↔
      ∃ (p : ℕ) (s : Fin (p + 1) → K.RealizationCell n),
        s 0 = σ ∧ s (Fin.last p) = σ' ∧
          ∀ i : Fin p, UpperAdj K n (s i.castSucc) (s i.succ) := by
  rw [upperConnected_iff, reachable_iff_exists_seq]; simp only [upperAdjGraph_adj]

/-- Two `n`-simplices are `n`-lower-connected if and only if there is a finite sequence of
`n`-simplices joining them whose consecutive pairs are lower adjacent. -/
theorem lowerConnected_iff_exists_seq (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    LowerConnected K n σ σ' ↔
      ∃ (p : ℕ) (s : Fin (p + 1) → K.RealizationCell n),
        s 0 = σ ∧ s (Fin.last p) = σ' ∧
          ∀ i : Fin p, LowerAdj K (s i.castSucc) (s i.succ) := by
  rw [lowerConnected_iff, reachable_iff_exists_seq]; simp only [lowerAdjGraph_adj]

/-- In dimension `0`, lower connectivity collapses to equality. -/
theorem lowerConnected_zero_iff (K : AbstractSimplicialComplex ι)
    (σ σ' : K.RealizationCell 0) :
    LowerConnected K 0 σ σ' ↔ σ = σ' := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun h ↦ h ▸ lowerConnected_refl K 0 σ⟩
  cases w with
  | nil => rfl
  | cons h _ => rw [lowerAdjGraph_adj, lowerAdj_zero] at h; exact False.elim h

/-- For `n > 0`, upper connectivity implies lower connectivity. -/
theorem upperConnected_imp_lowerConnected {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ σ' : K.RealizationCell (m + 1)} (h : UpperConnected K (m + 1) σ σ') :
    LowerConnected K (m + 1) σ σ' := by
  rcases (upperConnected_iff_exists_seq K (m + 1) σ σ').mp h with ⟨p, s, h0, hp, hadj⟩
  exact (lowerConnected_iff_exists_seq K (m + 1) σ σ').mpr
    ⟨p, s, h0, hp, fun i ↦ upperAdj_imp_lowerAdj (hadj i)⟩

end Walks

section Communities

variable {ι : Type*}

/-- An `n`-up community is a connected component of the `n`-upper-adjacency graph. -/
abbrev UpCommunity (K : AbstractSimplicialComplex ι) (n : ℕ) :=
  (upperAdjGraph K n).ConnectedComponent

/-- An `n`-down community is a connected component of the `n`-lower-adjacency graph. -/
abbrev DownCommunity (K : AbstractSimplicialComplex ι) (n : ℕ) :=
  (lowerAdjGraph K n).ConnectedComponent

/-- A non-isolated `n`-up community is an `n`-up community with at least two `n`-simplices. -/
abbrev NonIsolatedUpCommunity (K : AbstractSimplicialComplex ι) (n : ℕ) :=
  { c : UpCommunity K n // c.supp.Nontrivial }

/-- On a finite simplicial complex, non-isolation of an `n`-up community is equivalent to
having cardinality strictly greater than `1`. -/
theorem nonIsolatedUpCommunity_iff_one_lt_ncard (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (c : UpCommunity K n) :
    c.supp.Nontrivial ↔ 1 < c.supp.ncard := by
  have hc : c.supp.Finite := Set.toFinite c.supp
  exact Set.one_lt_ncard_iff_nontrivial.symm

/-- Distinct `n`-up communities have disjoint supports. -/
theorem upCommunity_supp_disjoint {K : AbstractSimplicialComplex ι} {n : ℕ}
    {c₁ c₂ : UpCommunity K n} (h : c₁ ≠ c₂) :
    Disjoint c₁.supp c₂.supp :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    h (SimpleGraph.ConnectedComponent.eq_of_common_vertex h1 h2)

/-- The supports of `n`-up communities form a pairwise disjoint family. -/
theorem upCommunity_pairwiseDisjoint (K : AbstractSimplicialComplex ι) (n : ℕ) :
    (Set.univ : Set (UpCommunity K n)).PairwiseDisjoint
      SimpleGraph.ConnectedComponent.supp :=
  fun _ _ _ _ h ↦ upCommunity_supp_disjoint h

/-- Every `n`-simplex belongs to a unique `n`-up community. -/
theorem existsUnique_upCommunity (K : AbstractSimplicialComplex ι) {n : ℕ}
    (σ : K.RealizationCell n) :
    ∃! c : UpCommunity K n, σ ∈ c.supp :=
  ⟨(upperAdjGraph K n).connectedComponentMk σ, rfl,
    fun _ hc ↦ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hc |>.symm⟩

/-- Distinct `n`-down communities have disjoint supports. -/
theorem downCommunity_supp_disjoint {K : AbstractSimplicialComplex ι} {n : ℕ}
    {π₁ π₂ : DownCommunity K n} (h : π₁ ≠ π₂) :
    Disjoint π₁.supp π₂.supp :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    h (SimpleGraph.ConnectedComponent.eq_of_common_vertex h1 h2)

/-- The supports of `n`-down communities form a pairwise disjoint family. -/
theorem downCommunity_pairwiseDisjoint (K : AbstractSimplicialComplex ι) (n : ℕ) :
    (Set.univ : Set (DownCommunity K n)).PairwiseDisjoint
      SimpleGraph.ConnectedComponent.supp :=
  fun _ _ _ _ h ↦ downCommunity_supp_disjoint h

/-- Every `n`-simplex belongs to a unique `n`-down community. -/
theorem existsUnique_downCommunity (K : AbstractSimplicialComplex ι) {n : ℕ}
    (σ : K.RealizationCell n) :
    ∃! π : DownCommunity K n, σ ∈ π.supp :=
  ⟨(lowerAdjGraph K n).connectedComponentMk σ, rfl,
    fun _ hπ ↦ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hπ |>.symm⟩

private theorem mem_supp_of_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : G.ConnectedComponent} (huv : G.Reachable u v) (hv : v ∈ c.supp) : u ∈ c.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
  exact (SimpleGraph.ConnectedComponent.sound huv).trans hv

private theorem exists_two_faces_subset {K : AbstractSimplicialComplex ι} {n : ℕ}
    (σ : K.RealizationCell (n + 1)) :
    ∃ τ₁ τ₂ : K.RealizationCell n, τ₁ ≠ τ₂ ∧ τ₁.1.1 ⊆ σ.1.1 ∧ τ₂.1.1 ⊆ σ.1.1 := by
  classical
  have hlt : 1 < σ.1.1.card := by rw [σ.2]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  have h1c : (σ.1.1.erase a).card = n + 1 := by rw [Finset.card_erase_of_mem ha, σ.2]; omega
  have h2c : (σ.1.1.erase b).card = n + 1 := by rw [Finset.card_erase_of_mem hb, σ.2]; omega
  have h1ne : (σ.1.1.erase a).Nonempty := Finset.card_pos.mp (by omega)
  have h2ne : (σ.1.1.erase b).Nonempty := Finset.card_pos.mp (by omega)
  let τ₁ : K.RealizationCell n :=
    ⟨⟨σ.1.1.erase a, K.isRelLowerSet_faces.mem_of_le σ.1.2 (Finset.erase_subset _ _) h1ne⟩,
      h1c⟩
  let τ₂ : K.RealizationCell n :=
    ⟨⟨σ.1.1.erase b, K.isRelLowerSet_faces.mem_of_le σ.1.2 (Finset.erase_subset _ _) h2ne⟩,
      h2c⟩
  refine ⟨τ₁, τ₂, fun heq ↦ ?_, Finset.erase_subset _ _, Finset.erase_subset _ _⟩
  have hset : σ.1.1.erase a = σ.1.1.erase b := congrArg (fun x ↦ x.1.1) heq
  exact Finset.notMem_erase b σ.1.1 (hset ▸ Finset.mem_erase.mpr ⟨hab.symm, hb⟩)

private theorem upperConnected_of_subset_same {K : AbstractSimplicialComplex ι} {n : ℕ}
    (σ : K.RealizationCell (n + 1)) {τ₁ τ₂ : K.RealizationCell n}
    (h1 : τ₁.1.1 ⊆ σ.1.1) (h2 : τ₂.1.1 ⊆ σ.1.1) : UpperConnected K n τ₁ τ₂ := by
  by_cases heq : τ₁ = τ₂
  · subst heq; exact upperConnected_refl K n τ₁
  · exact SimpleGraph.Adj.reachable ((upperAdjGraph_adj K n τ₁ τ₂).mpr ⟨heq, σ, h1, h2⟩)

private theorem lowerConnected_of_subset_same {K : AbstractSimplicialComplex ι} {n : ℕ}
    (τ : K.RealizationCell n) {σ₁ σ₂ : K.RealizationCell (n + 1)}
    (h1 : τ.1.1 ⊆ σ₁.1.1) (h2 : τ.1.1 ⊆ σ₂.1.1) : LowerConnected K (n + 1) σ₁ σ₂ := by
  by_cases heq : σ₁ = σ₂
  · subst heq; exact lowerConnected_refl K (n + 1) σ₁
  · exact SimpleGraph.Adj.reachable
      ((lowerAdjGraph_adj K (n + 1) σ₁ σ₂).mpr (lowerAdj_succ.mpr ⟨heq, τ, h1, h2⟩))

private theorem lowerConnected_of_face_upperWalk {K : AbstractSimplicialComplex ι} {n : ℕ} :
    ∀ {τ τ' : K.RealizationCell n}, UpperWalk K n τ τ' →
      ∀ {σ σ' : K.RealizationCell (n + 1)}, τ.1.1 ⊆ σ.1.1 → τ'.1.1 ⊆ σ'.1.1 →
        LowerConnected K (n + 1) σ σ'
  | τ, _, .nil, _, _, h1, h2 => lowerConnected_of_subset_same τ h1 h2
  | τ, _, .cons hadj w, _, _, h1, h2 => by
    rcases (upperAdjGraph_adj K n _ _).mp hadj with ⟨_, γ, hτγ, h1γ⟩
    exact lowerConnected_trans (lowerConnected_of_subset_same τ h1 hτγ)
      (lowerConnected_of_face_upperWalk w h1γ h2)

private theorem upperConnected_of_coface_lowerWalk {K : AbstractSimplicialComplex ι} {n : ℕ} :
    ∀ {σ σ' : K.RealizationCell (n + 1)}, LowerWalk K (n + 1) σ σ' →
      ∀ {τ τ' : K.RealizationCell n}, τ.1.1 ⊆ σ.1.1 → τ'.1.1 ⊆ σ'.1.1 →
        UpperConnected K n τ τ'
  | σ, _, .nil, _, _, h1, h2 => upperConnected_of_subset_same σ h1 h2
  | σ, _, .cons hadj w, _, _, h1, h2 => by
    rcases lowerAdj_succ.mp ((lowerAdjGraph_adj K (n + 1) _ _).mp hadj) with
      ⟨_, γ, hγ1, hγ2⟩
    exact upperConnected_trans (upperConnected_of_subset_same σ h1 hγ1)
      (upperConnected_of_coface_lowerWalk w hγ2 h2)

private def upCommunityOfDown (K : AbstractSimplicialComplex ι) (n : ℕ)
    (π : DownCommunity K (n + 1)) : NonIsolatedUpCommunity K n :=
  let h := exists_two_faces_subset π.out
  ⟨(upperAdjGraph K n).connectedComponentMk h.choose, by
    have hs := h.choose_spec.choose_spec
    exact ⟨h.choose, rfl, h.choose_spec.choose,
      mem_supp_of_reachable (upperConnected_of_subset_same π.out hs.2.1 hs.2.2).symm rfl, hs.1⟩⟩

private theorem upCommunityOfDown_supp_mem (K : AbstractSimplicialComplex ι) (n : ℕ)
    (π : DownCommunity K (n + 1)) {σ : K.RealizationCell (n + 1)} (hσ : σ ∈ π.supp)
    {τ : K.RealizationCell n} (hτ : τ.1.1 ⊆ σ.1.1) :
    τ ∈ (upCommunityOfDown K n π).1.supp := by
  rcases SimpleGraph.ConnectedComponent.reachable_of_mem_supp π π.out_eq hσ with ⟨w⟩
  have hspec := (exists_two_faces_subset π.out).choose_spec.choose_spec
  exact SimpleGraph.ConnectedComponent.sound
    (upperConnected_of_coface_lowerWalk w hspec.2.1 hτ).symm

private theorem exists_coface_of_nonIsolated (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : NonIsolatedUpCommunity K n) :
    ∃ (τ : K.RealizationCell n) (σ : K.RealizationCell (n + 1)),
      τ ∈ c.1.supp ∧ τ.1.1 ⊆ σ.1.1 := by
  rcases c.2 with ⟨τ₁, hτ₁, τ₂, hτ₂, hne⟩
  rcases SimpleGraph.ConnectedComponent.reachable_of_mem_supp c.1 hτ₁ hτ₂ with ⟨w⟩
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons hadj _ =>
    rcases (upperAdjGraph_adj K n _ _).mp hadj with ⟨_, σ, h1, _⟩
    exact ⟨τ₁, σ, hτ₁, h1⟩

private def downCommunityOfUp (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : NonIsolatedUpCommunity K n) : DownCommunity K (n + 1) :=
  (lowerAdjGraph K (n + 1)).connectedComponentMk
    (exists_coface_of_nonIsolated K n c).choose_spec.choose

/-- The canonical duality isomorphism `\zeta : \Pi_{n+1}^d \simeq \hat{\Pi}_n^u` between
`(n + 1)`-down communities and non-isolated `n`-up communities. -/
def upDownCommunityEquiv (K : AbstractSimplicialComplex ι) (n : ℕ) :
    DownCommunity K (n + 1) ≃ NonIsolatedUpCommunity K n where
  toFun := upCommunityOfDown K n
  invFun := downCommunityOfUp K n
  left_inv π := by
    let c := upCommunityOfDown K n π
    let h := exists_coface_of_nonIsolated K n c
    let h2 := exists_two_faces_subset π.out
    rcases SimpleGraph.ConnectedComponent.reachable_of_mem_supp c.1
      h.choose_spec.choose_spec.1 (rfl : h2.choose ∈ c.1.supp) with ⟨w⟩
    exact (SimpleGraph.ConnectedComponent.sound
      (lowerConnected_of_face_upperWalk w h.choose_spec.choose_spec.2
        h2.choose_spec.choose_spec.2.1)).trans π.out_eq
  right_inv c := by
    apply Subtype.ext
    let h := exists_coface_of_nonIsolated K n c
    have hτmem := upCommunityOfDown_supp_mem K n (downCommunityOfUp K n c) rfl
      h.choose_spec.choose_spec.2
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hτmem h.choose_spec.choose_spec.1

/-- Any `n`-face of a simplex in an `(n + 1)`-down community `π` lies in the image
`(upDownCommunityEquiv K n π).1`. -/
theorem upDownCommunityEquiv_apply_mem_supp (K : AbstractSimplicialComplex ι) (n : ℕ)
    (π : DownCommunity K (n + 1)) {σ : K.RealizationCell (n + 1)} (hσ : σ ∈ π.supp)
    {τ : K.RealizationCell n} (hτ : τ.1.1 ⊆ σ.1.1) :
    τ ∈ ((upDownCommunityEquiv K n π).1).supp :=
  upCommunityOfDown_supp_mem K n π hσ hτ

/-- The support of the `n`-up community `(upDownCommunityEquiv K n π).1` consists precisely of
the `n`-faces of `(n + 1)`-simplices belonging to `π`. -/
theorem upDownCommunityEquiv_supp (K : AbstractSimplicialComplex ι) (n : ℕ)
    (π : DownCommunity K (n + 1)) :
    ((upDownCommunityEquiv K n π).1).supp =
      { τ : K.RealizationCell n | ∃ σ ∈ π.supp, τ.1.1 ⊆ σ.1.1 } := by
  ext τ
  refine ⟨fun hτ ↦ ?_, fun ⟨σ, hσ, hτ⟩ ↦ upDownCommunityEquiv_apply_mem_supp K n π hσ hτ⟩
  obtain ⟨τ₀, -, -, hτ₀σ₀, -⟩ := exists_two_faces_subset π.out
  have hτ₀mem := upDownCommunityEquiv_apply_mem_supp K n π π.out_eq hτ₀σ₀
  rcases SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ hτ hτ₀mem with ⟨w⟩
  cases w with
  | nil => exact ⟨π.out, π.out_eq, hτ₀σ₀⟩
  | cons hadj w' =>
    rcases (upperAdjGraph_adj K n _ _).mp hadj with ⟨_, σ, h1, h2⟩
    exact ⟨σ, mem_supp_of_reachable (lowerConnected_of_face_upperWalk w' h2 hτ₀σ₀) π.out_eq, h1⟩

/-- An `(n + 1)`-simplex lies in `(upDownCommunityEquiv K n).symm c` if and only if some
`n`-face of it lies in `c`. -/
theorem mem_supp_upDownCommunityEquiv_symm_iff (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : NonIsolatedUpCommunity K n) (σ : K.RealizationCell (n + 1)) :
    σ ∈ ((upDownCommunityEquiv K n).symm c).supp ↔
      ∃ τ ∈ c.1.supp, τ.1.1 ⊆ σ.1.1 := by
  let π := (upDownCommunityEquiv K n).symm c
  have hc : (upDownCommunityEquiv K n π).1 = c.1 := by rw [Equiv.apply_symm_apply]
  constructor
  · intro hσ
    obtain ⟨τ, -, -, hτσ, -⟩ := exists_two_faces_subset σ
    have hτmem := upDownCommunityEquiv_apply_mem_supp K n π hσ hτσ
    rw [hc] at hτmem
    exact ⟨τ, hτmem, hτσ⟩
  · rintro ⟨τ, hτ, hτσ⟩
    rw [← hc, upDownCommunityEquiv_supp] at hτ
    rcases hτ with ⟨σ', hσ', hτσ'⟩
    exact mem_supp_of_reachable (lowerConnected_of_subset_same τ hτσ hτσ') hσ'

end Communities

section SpectralCorrespondence

variable {ι : Type*} [LinearOrder ι]

private theorem subset_of_boundaryMatrix_ne_zero {K : AbstractSimplicialComplex ι} {n : ℕ}
    {τ : K.RealizationCell n} {σ : K.RealizationCell (n + 1)}
    (h : boundaryMatrix K ℝ n τ σ ≠ 0) : τ.1.1 ⊆ σ.1.1 := by
  by_contra hnot
  exact h (boundaryMatrix_apply_of_not_subset K ℝ n σ τ hnot)

/-- Entries of `L_n^{up}` vanish between simplices that are not `n`-upper-connected. -/
theorem hodgeUpMatrix_eq_zero_of_not_upperConnected (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    {σ σ' : K.RealizationCell n} (h : ¬ UpperConnected K n σ σ') :
    hodgeUpMatrix K n σ σ' = 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
  rw [hodgeUpMatrix_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases h1 : σ.1.1 ⊆ γ.1.1
  · have hne : σ ≠ σ' := fun heq ↦ h (heq ▸ upperConnected_refl K n σ)
    have h2 : ¬ σ'.1.1 ⊆ γ.1.1 := fun h2 ↦
      h (SimpleGraph.Adj.reachable ((upperAdjGraph_adj K n σ σ').mpr ⟨hne, γ, h1, h2⟩))
    rw [boundaryMatrix_apply_of_not_subset K ℝ n γ σ' h2, mul_zero]
  · rw [boundaryMatrix_apply_of_not_subset K ℝ n γ σ h1, zero_mul]

/-- Entries of `L_{n+1}^{down}` vanish between simplices that are not
`(n + 1)`-lower-connected. -/
theorem hodgeDownMatrix_eq_zero_of_not_lowerConnected (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    {γ γ' : K.RealizationCell (n + 1)} (h : ¬ LowerConnected K (n + 1) γ γ') :
    hodgeDownMatrix K (n + 1) γ γ' = 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell n)
  rw [hodgeDownMatrix_succ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases h1 : τ.1.1 ⊆ γ.1.1
  · have hne : γ ≠ γ' := fun heq ↦ h (heq ▸ lowerConnected_refl K (n + 1) γ)
    have h2 : ¬ τ.1.1 ⊆ γ'.1.1 := fun h2 ↦ h (SimpleGraph.Adj.reachable
      ((lowerAdjGraph_adj K (n + 1) γ γ').mpr (lowerAdj_succ.mpr ⟨hne, τ, h1, h2⟩)))
    rw [boundaryMatrix_apply_of_not_subset K ℝ n γ' τ h2, mul_zero]
  · rw [boundaryMatrix_apply_of_not_subset K ℝ n γ τ h1, zero_mul]

/-- Multiplying by `L_n^{up}` preserves support inside an `n`-up community. -/
theorem hodgeUpMatrix_mulVec_support_subset (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] (c : UpCommunity K n)
    {v : K.RealizationCell n → ℝ} (hv : Function.support v ⊆ c.supp) :
    Function.support ((hodgeUpMatrix K n).mulVec v) ⊆ c.supp := by
  intro σ hσ
  rw [Function.mem_support] at hσ
  dsimp only [Matrix.mulVec, dotProduct] at hσ
  obtain ⟨σ', -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hconn : UpperConnected K n σ σ' := by
    by_contra hnot
    exact left_ne_zero_of_mul hterm (hodgeUpMatrix_eq_zero_of_not_upperConnected K n hnot)
  exact mem_supp_of_reachable hconn (hv (right_ne_zero_of_mul hterm))

/-- Multiplying by `L_{n+1}^{down}` preserves support inside an `(n + 1)`-down community. -/
theorem hodgeDownMatrix_mulVec_support_subset (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell (n + 1))] (π : DownCommunity K (n + 1))
    {w : K.RealizationCell (n + 1) → ℝ} (hw : Function.support w ⊆ π.supp) :
    Function.support ((hodgeDownMatrix K (n + 1)).mulVec w) ⊆ π.supp := by
  intro γ hγ
  rw [Function.mem_support] at hγ
  dsimp only [Matrix.mulVec, dotProduct] at hγ
  obtain ⟨γ', -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hconn : LowerConnected K (n + 1) γ γ' := by
    by_contra hnot
    exact left_ne_zero_of_mul hterm (hodgeDownMatrix_eq_zero_of_not_lowerConnected K n hnot)
  exact mem_supp_of_reachable hconn (hw (right_ne_zero_of_mul hterm))

/-- `B_{n+1}^T` maps vectors supported in `(ζ π).1` to vectors supported in `π`. -/
theorem support_boundaryMatrix_transpose_mulVec_subset (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] (π : DownCommunity K (n + 1))
    {v : K.RealizationCell n → ℝ}
    (hv : Function.support v ⊆ ((upDownCommunityEquiv K n π).1).supp) :
    Function.support ((boundaryMatrix K ℝ n)ᵀ.mulVec v) ⊆ π.supp := by
  intro σ hσ
  rw [Function.mem_support] at hσ
  dsimp only [Matrix.mulVec, dotProduct] at hσ
  obtain ⟨τ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  rw [Matrix.transpose_apply] at hterm
  have hτσ := subset_of_boundaryMatrix_ne_zero (left_ne_zero_of_mul hterm)
  have hτmem := hv (right_ne_zero_of_mul hterm)
  rw [upDownCommunityEquiv_supp] at hτmem
  rcases hτmem with ⟨σ', hσ', hτσ'⟩
  exact mem_supp_of_reachable (lowerConnected_of_subset_same τ hτσ hτσ') hσ'

/-- `B_{n+1}` maps vectors supported in `π` to vectors supported in `(ζ π).1`. -/
theorem support_boundaryMatrix_mulVec_subset (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell (n + 1))] (π : DownCommunity K (n + 1))
    {w : K.RealizationCell (n + 1) → ℝ} (hw : Function.support w ⊆ π.supp) :
    Function.support ((boundaryMatrix K ℝ n).mulVec w) ⊆
      ((upDownCommunityEquiv K n π).1).supp := by
  intro τ hτ
  rw [Function.mem_support] at hτ
  dsimp only [Matrix.mulVec, dotProduct] at hτ
  obtain ⟨σ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  have hτσ := subset_of_boundaryMatrix_ne_zero (left_ne_zero_of_mul hterm)
  exact upDownCommunityEquiv_apply_mem_supp K n π (hw (right_ne_zero_of_mul hterm)) hτσ

/-- Nonzero-eigenvalue eigenvector map from `L_n^{up}` to `L_{n+1}^{down}` via `B_{n+1}^T`,
preserving support correspondence along `upDownCommunityEquiv`. -/
theorem hodgeUpMatrix_eigenvector_to_hodgeDownMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [Fintype (K.RealizationCell (n + 1))]
    {v : K.RealizationCell n → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hv : (hodgeUpMatrix K n).mulVec v = μ • v) :
    let w := (boundaryMatrix K ℝ n)ᵀ.mulVec v
    (hodgeDownMatrix K (n + 1)).mulVec w = μ • w ∧ (v ≠ 0 → w ≠ 0) ∧
      ∀ π : DownCommunity K (n + 1),
        Function.support v ⊆ ((upDownCommunityEquiv K n π).1).supp ↔
          Function.support w ⊆ π.supp := by
  dsimp only
  have hBw : (boundaryMatrix K ℝ n).mulVec ((boundaryMatrix K ℝ n)ᵀ.mulVec v) = μ • v := by
    rw [Matrix.mulVec_mulVec, ← hodgeUpMatrix_def, hv]
  refine ⟨?_, ?_, fun π ↦ ⟨support_boundaryMatrix_transpose_mulVec_subset K n π, ?_⟩⟩
  · rw [hodgeDownMatrix_succ, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_smul]
  · intro hvne hw0
    exact hvne ((smul_eq_zero.mp (by rw [← hBw, hw0, Matrix.mulVec_zero])).resolve_left hμ)
  · intro hw τ hτ
    have hμv : (μ • v) τ ≠ 0 := mul_ne_zero hμ (Function.mem_support.mp hτ)
    rw [← hBw] at hμv
    dsimp only [Matrix.mulVec, dotProduct] at hμv
    obtain ⟨σ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμv
    have hτσ := subset_of_boundaryMatrix_ne_zero (left_ne_zero_of_mul hterm)
    exact upDownCommunityEquiv_apply_mem_supp K n π (hw (right_ne_zero_of_mul hterm)) hτσ

/-- Nonzero-eigenvalue eigenvector map from `L_{n+1}^{down}` to `L_n^{up}` via `B_{n+1}`,
preserving support correspondence along `upDownCommunityEquiv`. -/
theorem hodgeDownMatrix_eigenvector_to_hodgeUpMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [Fintype (K.RealizationCell (n + 1))]
    {w : K.RealizationCell (n + 1) → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hw : (hodgeDownMatrix K (n + 1)).mulVec w = μ • w) :
    let v := (boundaryMatrix K ℝ n).mulVec w
    (hodgeUpMatrix K n).mulVec v = μ • v ∧ (w ≠ 0 → v ≠ 0) ∧
      ∀ π : DownCommunity K (n + 1),
        Function.support w ⊆ π.supp ↔
          Function.support v ⊆ ((upDownCommunityEquiv K n π).1).supp := by
  dsimp only
  have hBtv : (boundaryMatrix K ℝ n)ᵀ.mulVec ((boundaryMatrix K ℝ n).mulVec w) = μ • w := by
    rw [Matrix.mulVec_mulVec, ← hodgeDownMatrix_succ, hw]
  refine ⟨?_, ?_, fun π ↦ ⟨support_boundaryMatrix_mulVec_subset K n π, ?_⟩⟩
  · rw [hodgeUpMatrix_def, ← Matrix.mulVec_mulVec, hBtv, Matrix.mulVec_smul]
  · intro hwne hv0
    exact hwne ((smul_eq_zero.mp (by rw [← hBtv, hv0, Matrix.mulVec_zero])).resolve_left hμ)
  · intro hv σ hσ
    have hμw : (μ • w) σ ≠ 0 := mul_ne_zero hμ (Function.mem_support.mp hσ)
    rw [← hBtv] at hμw
    dsimp only [Matrix.mulVec, dotProduct] at hμw
    obtain ⟨τ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμw
    rw [Matrix.transpose_apply] at hterm
    have hτσ := subset_of_boundaryMatrix_ne_zero (left_ne_zero_of_mul hterm)
    have hτmem := hv (right_ne_zero_of_mul hterm)
    rw [upDownCommunityEquiv_supp] at hτmem
    rcases hτmem with ⟨σ', hσ', hτσ'⟩
    exact mem_supp_of_reachable (lowerConnected_of_subset_same τ hτσ hτσ') hσ'

/-- An isolated `n`-up community cannot support a nonzero-eigenvalue eigenvector of `L_n^{up}`. -/
theorem eq_zero_of_hodgeUpMatrix_eigenvector_isolated (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)]
    {c : UpCommunity K n} (hiso : ¬ c.supp.Nontrivial)
    {v : K.RealizationCell n → ℝ} (hsupp : Function.support v ⊆ c.supp)
    {μ : ℝ} (hμ : μ ≠ 0) (hv : (hodgeUpMatrix K n).mulVec v = μ • v) :
    v = 0 := by
  let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
  ext τ
  by_cases hτ : v τ = 0
  · exact hτ
  · exfalso
    have hτc : τ ∈ c.supp := hsupp hτ
    have hμv : ((hodgeUpMatrix K n).mulVec v) τ = μ * v τ := by
      rw [hv, Pi.smul_apply, smul_eq_mul]
    rw [hodgeUpMatrix_def, ← Matrix.mulVec_mulVec] at hμv
    have hne0 : (∑ γ : K.RealizationCell (n + 1),
        boundaryMatrix K ℝ n τ γ * ((boundaryMatrix K ℝ n)ᵀ.mulVec v) γ) ≠ 0 := by
      change ((boundaryMatrix K ℝ n).mulVec ((boundaryMatrix K ℝ n)ᵀ.mulVec v)) τ ≠ 0
      rw [hμv]; exact mul_ne_zero hμ hτ
    obtain ⟨γ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hτγ := subset_of_boundaryMatrix_ne_zero (left_ne_zero_of_mul hterm)
    obtain ⟨τ₁, τ₂, h12, h1, h2⟩ := exists_two_faces_subset γ
    exact hiso ⟨τ₁, mem_supp_of_reachable (upperConnected_of_subset_same γ hτγ h1).symm hτc,
      τ₂, mem_supp_of_reachable (upperConnected_of_subset_same γ hτγ h2).symm hτc, h12⟩

end SpectralCorrespondence

section Modularity

variable {ι : Type*}

/-- Canonical partition of the `n`-simplices of `K` into `n`-down communities. -/
def downCommunityFinpartition (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)] :
    Finpartition (Finset.univ : Finset (K.RealizationCell n)) :=
  let _ : DecidableRel (lowerAdjGraph K n).reachableSetoid.r := Classical.decRel _
  Finpartition.ofSetoid (lowerAdjGraph K n).reachableSetoid

/-- Membership in a part of `downCommunityFinpartition` characterizes `n`-lower connectivity. -/
theorem mem_part_downCommunityFinpartition_iff (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (σ σ' : K.RealizationCell n) :
    σ' ∈ (downCommunityFinpartition K n).part σ ↔ LowerConnected K n σ σ' := by
  let _ : DecidableRel (lowerAdjGraph K n).reachableSetoid.r := Classical.decRel _
  change σ' ∈ (Finpartition.ofSetoid (lowerAdjGraph K n).reachableSetoid).part σ ↔
    LowerConnected K n σ σ'
  rw [Finpartition.mem_part_ofSetoid_iff_rel]; rfl

/-- The parts of `downCommunityFinpartition K n` are the supports of `n`-down communities. -/
theorem mem_parts_downCommunityFinpartition_iff (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (s : Finset (K.RealizationCell n)) :
    s ∈ (downCommunityFinpartition K n).parts ↔
      ∃ π : DownCommunity K n, (s : Set (K.RealizationCell n)) = π.supp := by
  constructor
  · intro hs
    obtain ⟨σ, hσ⟩ := (downCommunityFinpartition K n).nonempty_of_mem_parts hs
    refine ⟨(lowerAdjGraph K n).connectedComponentMk σ, ?_⟩
    have hpart := (downCommunityFinpartition K n).part_eq_of_mem hs hσ
    ext σ'
    rw [Finset.mem_coe, ← hpart, mem_part_downCommunityFinpartition_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  · rintro ⟨π, hπ⟩
    obtain ⟨σ, hσ⟩ := π.nonempty_supp
    have hmem : (downCommunityFinpartition K n).part σ ∈ (downCommunityFinpartition K n).parts :=
      (downCommunityFinpartition K n).part_mem.mpr (Finset.mem_univ σ)
    suffices h : (downCommunityFinpartition K n).part σ = s by rwa [← h]
    apply Finset.coe_injective; rw [hπ]; ext σ'
    rw [Finset.mem_coe, mem_part_downCommunityFinpartition_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hσ
    rw [← hσ, SimpleGraph.ConnectedComponent.eq]; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Community assignment indicator matrix `W_n(σ, π) = 1` if `σ ∈ π` and `0` otherwise. -/
def communityIndicatorMatrix (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n))) :
    Matrix (K.RealizationCell n) P.parts ℝ :=
  Matrix.of fun σ π ↦ if σ ∈ π.1 then 1 else 0

theorem communityIndicatorMatrix_def (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n))) :
    communityIndicatorMatrix K n P = Matrix.of fun σ π ↦ if σ ∈ π.1 then 1 else 0 := by rfl

@[simp]
theorem communityIndicatorMatrix_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n)))
    (σ : K.RealizationCell n) (π : P.parts) :
    communityIndicatorMatrix K n P σ π = if σ ∈ π.1 then 1 else 0 := by rfl

/-- Simplicial modularity matrix `M_n(σ, σ') = A_n^l(σ, σ') - |N^l(σ)| · |N^l(σ')| / m_n`. -/
def modularityMatrix (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) : Matrix (K.RealizationCell n) (K.RealizationCell n) ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun σ σ' ↦
    lowerAdjMatrix K n σ σ' -
      ((lowerNeighborhood K n σ).card * (lowerNeighborhood K n σ').card : ℝ) /
        (totalLowerDegree K n : ℝ)

theorem modularityMatrix_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) [DecidableRel (LowerAdj K (n := n))] :
    modularityMatrix K n = Matrix.of fun σ σ' ↦ lowerAdjMatrix K n σ σ' -
      ((lowerNeighborhood K n σ).card * (lowerNeighborhood K n σ').card : ℝ) /
        (totalLowerDegree K n : ℝ) := by
  ext σ σ'
  change (let _ := Classical.propDecidable; lowerAdjMatrix K n σ σ' - _) = _
  simp only [Matrix.of_apply, lowerAdjMatrix_apply]
  split_ifs <;> rfl

theorem modularityMatrix_apply (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) [DecidableRel (LowerAdj K (n := n))] (σ σ' : K.RealizationCell n) :
    modularityMatrix K n σ σ' = lowerAdjMatrix K n σ σ' -
      ((lowerNeighborhood K n σ).card * (lowerNeighborhood K n σ').card : ℝ) /
        (totalLowerDegree K n : ℝ) := by rw [modularityMatrix_def, Matrix.of_apply]

theorem modularityMatrix_apply_ite (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (σ σ' : K.RealizationCell n) :
    let _ := Classical.propDecidable
    modularityMatrix K n σ σ' = (if LowerAdj K σ σ' then (1 : ℝ) else 0) -
      ((lowerNeighborhood K n σ).card * (lowerNeighborhood K n σ').card : ℝ) /
        (totalLowerDegree K n : ℝ) := by
  classical
  rw [modularityMatrix_apply, lowerAdjMatrix_apply]

/-- Simplicial modularity `Q_n = m_n⁻¹ · Tr(W_n^T M_n W_n)` for a partition `P` of
`n`-simplices. -/
def simplicialModularity (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n))) : ℝ :=
  (totalLowerDegree K n : ℝ)⁻¹ *
    ((communityIndicatorMatrix K n P)ᵀ * modularityMatrix K n *
      communityIndicatorMatrix K n P).trace

theorem simplicialModularity_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n))) :
    simplicialModularity K n P = (totalLowerDegree K n : ℝ)⁻¹ *
      ((communityIndicatorMatrix K n P)ᵀ * modularityMatrix K n *
        communityIndicatorMatrix K n P).trace := by rfl

/-- The simplicial modularity matrix `M_n` is symmetric. -/
theorem modularityMatrix_isSymm (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) : (modularityMatrix K n).IsSymm := by
  classical
  refine Matrix.IsSymm.ext fun σ σ' ↦ ?_
  rw [modularityMatrix_apply_ite, modularityMatrix_apply_ite]
  have hadj : LowerAdj K σ' σ ↔ LowerAdj K σ σ' := ⟨lowerAdj_symm, lowerAdj_symm⟩
  simp only [hadj]; ring

private theorem sum_lowerAdj_ite (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)]
    (σ : K.RealizationCell n) :
    let _ := Classical.propDecidable
    ∑ σ' : K.RealizationCell n, (if LowerAdj K σ σ' then (1 : ℝ) else 0) =
      ((lowerNeighborhood K n σ).card : ℝ) := by
  classical
  dsimp only
  have hfilt : (Finset.univ.filter fun σ' ↦ LowerAdj K σ σ') = lowerNeighborhood K n σ := by
    ext σ'; simp [mem_lowerNeighborhood_iff]
  rw [Finset.sum_boole, hfilt]

/-- When `m_n > 0`, every row sum of `M_n` is zero. -/
theorem sum_modularityMatrix_row_eq_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)]
    (hm : 0 < totalLowerDegree K n) (σ : K.RealizationCell n) :
    ∑ σ' : K.RealizationCell n, modularityMatrix K n σ σ' = 0 := by
  classical
  simp_rw [modularityMatrix_apply_ite]
  rw [Finset.sum_sub_distrib, sum_lowerAdj_ite]
  have htot : (totalLowerDegree K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ σ' : K.RealizationCell n, ((lowerNeighborhood K n σ').card : ℝ) =
      (totalLowerDegree K n : ℝ) := by rw [← Nat.cast_sum, totalLowerDegree_def]
  have h2 : ∑ σ' : K.RealizationCell n,
      ((lowerNeighborhood K n σ).card * (lowerNeighborhood K n σ').card : ℝ) /
        (totalLowerDegree K n : ℝ) = ((lowerNeighborhood K n σ).card : ℝ) := by
    simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, mul_inv_cancel₀ htot, mul_one]
  rw [h2, sub_self]

/-- When `m_n > 0`, every column sum of `M_n` is zero. -/
theorem sum_modularityMatrix_col_eq_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)]
    (hm : 0 < totalLowerDegree K n) (σ' : K.RealizationCell n) :
    ∑ σ : K.RealizationCell n, modularityMatrix K n σ σ' = 0 := by
  simp_rw [fun σ ↦ (modularityMatrix_isSymm K n).apply σ' σ]
  exact sum_modularityMatrix_row_eq_zero K n hm σ'

/-- Trace-sum identity for simplicial modularity:
`Q_n = m_n⁻¹ ∑_{π ∈ P} ∑_{σ ∈ π} ∑_{σ' ∈ π} M_n(σ, σ')`. -/
theorem simplicialModularity_eq_sum (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n))) :
    simplicialModularity K n P = (totalLowerDegree K n : ℝ)⁻¹ *
      ∑ π ∈ P.parts, ∑ σ ∈ π, ∑ σ' ∈ π, modularityMatrix K n σ σ' := by
  rw [simplicialModularity_def]; congr 1; rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    communityIndicatorMatrix_apply]
  have hpart : ∀ π : P.parts,
      ∑ σ' : K.RealizationCell n,
        (∑ σ : K.RealizationCell n,
          (if σ ∈ π.1 then (1 : ℝ) else 0) * modularityMatrix K n σ σ') *
          (if σ' ∈ π.1 then (1 : ℝ) else 0) =
      ∑ σ ∈ π.1, ∑ σ' ∈ π.1, modularityMatrix K n σ σ' := by
    intro π
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_comm
  simp_rw [hpart]
  exact Finset.sum_coe_sort P.parts fun π ↦ ∑ σ ∈ π, ∑ σ' ∈ π, modularityMatrix K n σ σ'

/-- The indiscrete (single-community) partition has zero simplicial modularity when `m_n > 0`. -/
theorem simplicialModularity_indiscrete (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (hne : (Finset.univ : Finset (K.RealizationCell n)) ≠ ∅)
    (hm : 0 < totalLowerDegree K n) :
    simplicialModularity K n (Finpartition.indiscrete hne) = 0 := by
  rw [simplicialModularity_eq_sum, Finpartition.indiscrete_parts, Finset.sum_singleton]
  have hzero : ∑ σ : K.RealizationCell n,
      ∑ σ' : K.RealizationCell n, modularityMatrix K n σ σ' = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ sum_modularityMatrix_row_eq_zero K n hm σ
  rw [hzero, mul_zero]

/-- If `m_n > 0` and every community in `P` except at most one `π₀` consists entirely of isolated
simplices (`|N^l(σ)| = 0` outside `π₀`), then the simplicial modularity `Q_n` vanishes. -/
theorem simplicialModularity_eq_zero_of_all_but_one_isolated (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n)))
    (hm : 0 < totalLowerDegree K n)
    (hiso : ∃ π₀ ∈ P.parts, ∀ σ ∉ π₀, (lowerNeighborhood K n σ).card = 0) :
    simplicialModularity K n P = 0 := by
  rcases hiso with ⟨π₀, hπ₀, hcard0⟩
  have hM_left : ∀ {σ : K.RealizationCell n}, σ ∉ π₀ →
      ∀ σ' : K.RealizationCell n, modularityMatrix K n σ σ' = 0 := by
    intro σ hσ σ'
    have hnb : lowerNeighborhood K n σ = ∅ := Finset.card_eq_zero.mp (hcard0 σ hσ)
    have hnot : ¬ LowerAdj K σ σ' := fun hadj ↦
      Finset.notMem_empty σ' (hnb ▸ (mem_lowerNeighborhood_iff K n σ σ').mpr hadj)
    classical
    rw [modularityMatrix_apply_ite, hcard0 σ hσ, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  have hM_right : ∀ (σ : K.RealizationCell n) {σ' : K.RealizationCell n},
      σ' ∉ π₀ → modularityMatrix K n σ σ' = 0 := fun σ σ' hσ' ↦ by
    rw [(modularityMatrix_isSymm K n).apply σ' σ]; exact hM_left hσ' σ
  have hother : ∀ π ∈ P.parts, π ≠ π₀ →
      ∑ σ ∈ π, ∑ σ' ∈ π, modularityMatrix K n σ σ' = 0 := fun π hπ hne ↦
    Finset.sum_eq_zero fun σ hσ ↦ Finset.sum_eq_zero fun σ' _ ↦
      hM_left (Finset.disjoint_left.mp (P.disjoint hπ hπ₀ hne) hσ) σ'
  have hmain : ∑ σ ∈ π₀, ∑ σ' ∈ π₀, modularityMatrix K n σ σ' = 0 := by
    have hsplit : ∑ σ : K.RealizationCell n, ∑ σ' : K.RealizationCell n,
        modularityMatrix K n σ σ' = ∑ σ ∈ π₀, ∑ σ' ∈ π₀, modularityMatrix K n σ σ' := by
      rw [← Finset.sum_subset (Finset.subset_univ π₀)]
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ π₀)]
        exact fun σ' _ hσ' ↦ hM_right σ hσ'
      · exact fun σ _ hσ ↦ Finset.sum_eq_zero fun σ' _ ↦ hM_left hσ σ'
    rw [← hsplit]
    exact Finset.sum_eq_zero fun σ _ ↦ sum_modularityMatrix_row_eq_zero K n hm σ
  rw [simplicialModularity_eq_sum, Finset.sum_eq_single_of_mem π₀ hπ₀ hother, hmain, mul_zero]

/-- When `m_n > 0`, simplicial modularity satisfies `Q_n ≤ 1`. -/
theorem simplicialModularity_le_one (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [DecidableEq (K.RealizationCell n)]
    (P : Finpartition (Finset.univ : Finset (K.RealizationCell n)))
    (hm : 0 < totalLowerDegree K n) : simplicialModularity K n P ≤ 1 := by
  classical
  have hM_le : ∀ σ σ' : K.RealizationCell n,
      modularityMatrix K n σ σ' ≤ (if LowerAdj K σ σ' then (1 : ℝ) else 0) := by
    intro σ σ'; rw [modularityMatrix_apply_ite]
    have hnonneg : 0 ≤ ((lowerNeighborhood K n σ).card * (lowerNeighborhood K n σ').card : ℝ) /
        (totalLowerDegree K n : ℝ) := by positivity
    linarith
  have hsum_part : ∀ π ∈ P.parts,
      ∑ σ ∈ π, ∑ σ' ∈ π, modularityMatrix K n σ σ' ≤
        ∑ σ ∈ π, ((lowerNeighborhood K n σ).card : ℝ) := fun π _ ↦
    Finset.sum_le_sum fun σ _ ↦ calc
      ∑ σ' ∈ π, modularityMatrix K n σ σ'
          ≤ ∑ σ' ∈ π, (if LowerAdj K σ σ' then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun σ' _ ↦ hM_le σ σ'
      _ ≤ ∑ σ' : K.RealizationCell n, (if LowerAdj K σ σ' then (1 : ℝ) else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun σ' ↦ by split_ifs <;> norm_num
      _ = ((lowerNeighborhood K n σ).card : ℝ) := sum_lowerAdj_ite K n σ
  have hsum_all : ∑ π ∈ P.parts, ∑ σ ∈ π, ∑ σ' ∈ π, modularityMatrix K n σ σ' ≤
      (totalLowerDegree K n : ℝ) :=
    (Finset.sum_le_sum fun π hπ ↦ hsum_part π hπ).trans_eq <| by
      have hbi : ∑ π ∈ P.parts, ∑ σ ∈ π, ((lowerNeighborhood K n σ).card : ℝ) =
          ∑ σ ∈ P.parts.biUnion id, ((lowerNeighborhood K n σ).card : ℝ) :=
        (Finset.sum_biUnion P.supIndep.pairwiseDisjoint).symm
      rw [hbi, P.biUnion_parts, ← Nat.cast_sum, totalLowerDegree_def]
  have htot : (totalLowerDegree K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [simplicialModularity_eq_sum]
  exact (mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans_eq
    (inv_mul_cancel₀ htot)

end Modularity

end Papers.arxiv_2401_00699
