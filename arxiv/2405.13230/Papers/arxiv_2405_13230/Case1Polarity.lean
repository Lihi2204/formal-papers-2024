module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.SplitCayleyGeometry
public import Papers.arxiv_2405_13230.HyperplaneConfig

import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.NullPolarity
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.FinCases

/-!
# Case 1 Hyperplane Polarity and Symplectic Witt Basis

Given a $(6, 2, 1, 0; 2)$ $q$-Deza graph $\mathcal{E}$ on a $6$-dimensional $\mathbb{F}_2$-space
$W$ in which every hyperplane $H$ satisfies $\mathcal{S}_H \subseteq \pi_P$ for some point $P$,
this module establishes $\mathcal{S}_H = \pi_P$ (`case1_of_forall_hyperplane_subset`), excludes
triangles of $\mathcal{E}$-lines inside $\pi_P$ (`vertex_le_of_edge_le_nhdSubspace`), characterizes
points of $H$ via $\pi_P \cap \pi_Q \ne \bot$, constructs the hyperplane null polarity
(`exists_nullPolarity_hyperplane_of_case1`), extracts a nondegenerate alternating bilinear form $B$
making every $\pi_X$ Lagrangian (`exists_symplecticForm_of_case1`), and builds a symplectic Witt
coordinate equivalence (`exists_witt_equiv_of_case1`).
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section MembershipInstance

/-- Natural incidence membership of projective points on edges of a subspace graph. -/
scoped instance (priority := low) instMembershipSubspaceEdge
    {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {E : Set (Submodule K W)} :
    Membership (Vertex K W) {e : Submodule K W // e ∈ E} :=
  ⟨fun e X ↦ X.1 ≤ e.1⟩

/-- Point-line incidence in a subspace graph holds iff `X.1 ≤ e.1`. -/
lemma mem_subspaceEdge_iff
    {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {E : Set (Submodule K W)} {X : Vertex K W} {e : {e : Submodule K W // e ∈ E}} :
    X ∈ e ↔ X.1 ≤ e.1 :=
  Iff.rfl

end MembershipInstance

section Case1Polarity

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Evaluation of the Gaussian binomial coefficient `qBinom 2 c 1 = 2 ^ c - 1`. -/
lemma qBinom_two_right' (c : ℕ) : qBinom 2 c 1 = 2 ^ c - 1 := by
  simpa using qBinom_one_right_mul_sub_one 2 c

/-- Every $2$-dimensional $\mathbb{F}_2$-subspace contains `3` projective points. -/
lemma ncard_vertex_finrank_two' (hW : Module.finrank (ZMod 2) W = 6)
    {e : Submodule (ZMod 2) W} (he : Module.finrank (ZMod 2) e = 2) :
    ({P : Vertex (ZMod 2) W | P.1 ≤ e}).ncard = 3 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  rw [ncard_vertex_le, ZMod.card, he, qBinom_two_right']
  decide

/-- Any $2$-dimensional subspace of a $6$-dimensional $\mathbb{F}_2$-space contains three
pairwise distinct projective points. -/
lemma three_distinct_vertices_of_finrank_two (hW : Module.finrank (ZMod 2) W = 6)
    {e : Submodule (ZMod 2) W} (he : Module.finrank (ZMod 2) e = 2) :
    ∃ X₁ X₂ X₃ : Vertex (ZMod 2) W,
      X₁ ≠ X₂ ∧ X₁ ≠ X₃ ∧ X₂ ≠ X₃ ∧ X₁.1 ≤ e ∧ X₂.1 ≤ e ∧ X₃.1 ≤ e := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  let S : Set (Vertex (ZMod 2) W) := {X | X.1 ≤ e}
  have hS : S.ncard = 3 := ncard_vertex_finrank_two' hW he
  obtain ⟨X₁, hX₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have hS1 : (S \ {X₁}).ncard = 2 := by
    have := Set.ncard_sdiff_singleton_of_mem hX₁
    omega
  obtain ⟨X₂, hX₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {X₁}).ncard ≠ 0)
  have hS2 : ((S \ {X₁}) \ {X₂}).ncard = 1 := by
    have := Set.ncard_sdiff_singleton_of_mem hX₂
    omega
  obtain ⟨X₃, hX₃⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {X₁}) \ {X₂}).ncard ≠ 0)
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, S] at hX₁ hX₂ hX₃
  exact ⟨X₁, X₂, X₃, Ne.symm hX₂.2, Ne.symm hX₃.1.2, Ne.symm hX₃.2,
    hX₁, hX₂.1, hX₃.1.1⟩

/-- Any edge of a subspace graph containing two distinct vertices `X ≠ Y` equals `X.1 ⊔ Y.1`. -/
lemma line_eq_sup_of_mem {E : Set (Submodule (ZMod 2) W)} (hsub : IsSubspaceGraph E)
    {X Y : Vertex (ZMod 2) W} {e : Submodule (ZMod 2) W}
    (he : e ∈ E) (hne : X ≠ Y) (hXe : X.1 ≤ e) (hYe : Y.1 ≤ e) :
    e = X.1 ⊔ Y.1 := by
  have he2 := hsub.finrank_eq he
  have : FiniteDimensional (ZMod 2) e := Module.finite_of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hXe hYe)
    ((finrank_sup_vertex hne).trans he2.symm)).symm

/-- Two distinct vertices lying on a common edge of a subspace graph are adjacent. -/
lemma adj_of_mem_edge {E : Set (Submodule (ZMod 2) W)} (hsub : IsSubspaceGraph E)
    {X Y : Vertex (ZMod 2) W} {e : Submodule (ZMod 2) W}
    (he : e ∈ E) (hne : X ≠ Y) (hXe : X.1 ≤ e) (hYe : Y.1 ≤ e) :
    Adj E X Y :=
  adj_iff.mpr ⟨hne, (line_eq_sup_of_mem hsub he hne hXe hYe) ▸ he⟩

/-- If for every hyperplane $H$ there exists a point $P$ with $\mathcal{S}_H \subseteq \pi_P$,
then $\mathcal{S}_H = \pi_P$ with $P \in \mathcal{S}_H$ for every hyperplane $H$. -/
theorem case1_of_forall_hyperplane_subset (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hsub : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular H ⊆
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P ∈ hyperplaneSpecialPts hE.isRegular H,
        hyperplaneSpecialPts hE.isRegular H =
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P} := by
  intro H hH
  obtain ⟨P, hsubP⟩ := hsub H hH
  have heq := hyperplaneSpecialPts_eq_nhdSubspace_of_subset hW hE hH hsubP
  refine ⟨P, ?_, heq⟩
  rw [heq]
  exact hE.isRegular.le_nhdSubspace_self P

/-- No line of $\mathcal{E}$ contained in $\pi_P$ misses $P$ (so $\pi_P$ contains no
triangles of $\mathcal{E}$-lines). -/
theorem vertex_le_of_edge_le_nhdSubspace (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {P : Vertex (ZMod 2) W} {e : Submodule (ZMod 2) W}
    (he : e ∈ E) (hle : e ≤ hE.isRegular.nhdSubspace P) :
    P.1 ≤ e := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  by_contra hPe
  obtain ⟨X₁, X₂, X₃, h12, h13, h23, hX₁, hX₂, hX₃⟩ :=
    three_distinct_vertices_of_finrank_two hW (hE.isSubspaceGraph.finrank_eq he)
  have hPX₁ : P ≠ X₁ := fun h ↦ hPe (h ▸ hX₁)
  have hPX₂ : P ≠ X₂ := fun h ↦ hPe (h ▸ hX₂)
  have hPX₃ : P ≠ X₃ := fun h ↦ hPe (h ▸ hX₃)
  have hadj12 : Adj E X₁ X₂ := adj_of_mem_edge hE.isSubspaceGraph he h12 hX₁ hX₂
  have hadj13 : Adj E X₁ X₃ := adj_of_mem_edge hE.isSubspaceGraph he h13 hX₁ hX₃
  have hadj23 : Adj E X₂ X₃ := adj_of_mem_edge hE.isSubspaceGraph he h23 hX₂ hX₃
  have hadj1P : Adj E X₁ P :=
    hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mpr
      ⟨hPX₁.symm, hE.isRegular.le_nhdSubspace_comm.mp (hX₁.trans hle)⟩
  have hadj2P : Adj E X₂ P :=
    hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mpr
      ⟨hPX₂.symm, hE.isRegular.le_nhdSubspace_comm.mp (hX₂.trans hle)⟩
  have hsub : ({P, X₃} : Set (Vertex (ZMod 2) W)) ⊆
      (simpleGraph E).commonNeighbors X₁ X₂ := by
    intro Z hZ
    rcases hZ with rfl | rfl
    · exact ⟨simpleGraph_adj.mpr hadj1P, simpleGraph_adj.mpr hadj2P⟩
    · exact ⟨simpleGraph_adj.mpr hadj13, simpleGraph_adj.mpr hadj23⟩
  have hle_cn := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hPX₃, ncard_commonNeighbors_eq_one_of_adj hW hE hadj12] at hle_cn
  omega

/-- If $\mathcal{S}_H = \pi_P$, then every point $Q \in H \setminus \pi_P$ satisfies
$\dim(\pi_P \cap \pi_Q) = 1$. -/
theorem finrank_nhdSubspace_inf_eq_one_of_mem_hyperplane
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P Q : Vertex (ZMod 2) W}
    (hSH : hyperplaneSpecialPts hE.isRegular H =
      {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P})
    (hQH : Q.1 ≤ H) (hQn : ¬ Q.1 ≤ hE.isRegular.nhdSubspace P) :
    Module.finrank (ZMod 2)
      ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) = 1 := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  cases nonempty_fintype W
  have hQS : Q ∉ hyperplaneSpecialPts hE.isRegular H := by
    rw [hSH]; exact hQn
  have hdegQ : ({e ∈ hyperplaneLines E H | Q.1 ≤ e}).ncard = 1 := by
    rcases ncard_hyperplaneLines_through_eq_one_or_three hW hE hH hQH with h1 | h3
    · exact h1
    · exact absurd ((ncard_hyperplaneLines_through_eq_three_iff hW hE hH hQH).mp h3) hQS
  obtain ⟨e, heEH, hQe⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ({e ∈ hyperplaneLines E H | Q.1 ≤ e}).ncard ≠ 0)
  rw [mem_hyperplaneLines_iff] at heEH
  let Ef : Finset (Submodule (ZMod 2) W) := (Set.toFinite (hyperplaneLines E H)).toFinset
  let Af : Finset (Vertex (ZMod 2) W) :=
    Finset.univ.filter (fun X ↦ X.1 ≤ hE.isRegular.nhdSubspace P ∧ X ≠ P)
  let Lp : Finset (Submodule (ZMod 2) W) := Ef.filter (fun l ↦ P.1 ≤ l)
  let Lx : Vertex (ZMod 2) W → Finset (Submodule (ZMod 2) W) :=
    fun X ↦ Ef.filter (fun l ↦ X.1 ≤ l ∧ ¬ P.1 ≤ l)
  have hPS : P ∈ hyperplaneSpecialPts hE.isRegular H := by
    rw [hSH]; exact hE.isRegular.le_nhdSubspace_self P
  have hLp_card : Lp.card = 3 := by
    rw [← Set.ncard_coe_finset, show (Lp : Set (Submodule (ZMod 2) W)) =
        {l ∈ E | P.1 ≤ l} from by
      ext l
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        mem_hyperplaneLines_iff, Set.mem_ofPred_eq, Lp, Ef]
      refine ⟨fun ⟨⟨hlE, _⟩, hPl⟩ ↦ ⟨hlE, hPl⟩, fun ⟨hlE, hPl⟩ ↦ ⟨⟨hlE, ?_⟩, hPl⟩⟩
      exact (le_nhdSubspace_of_mem_of_le hE.isRegular hlE hPl).trans
        (mem_hyperplaneSpecialPts_iff.mp hPS)]
    exact ncard_lines_through_of_isQDeza_six hW hE P
  have hAf_card : Af.card = 6 := by
    have hsub : ({P} : Set (Vertex (ZMod 2) W)) ⊆
        {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P} :=
      Set.singleton_subset_iff.mpr (hE.isRegular.le_nhdSubspace_self P)
    have hdiff : {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P} \ {P} =
        (Af : Set (Vertex (ZMod 2) W)) := by
      ext X; simp [Af]
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [hdiff, Set.ncard_coe_finset, Set.ncard_singleton, ncard_vertex_le, ZMod.card,
      hE.isRegular.finrank_nhdSubspace P, qBinom_two_right'] at hsum
    omega
  have hLx_card : ∀ X ∈ Af, (Lx X).card = 2 := by
    intro X hX
    rw [Finset.mem_filter] at hX
    have hXS : X ∈ hyperplaneSpecialPts hE.isRegular H := by
      rw [hSH]; exact hX.2.1
    have hPX_mem : P.1 ⊔ X.1 ∈ Ef.filter (fun l ↦ X.1 ≤ l) := by
      rw [Finset.mem_filter]
      refine ⟨(Set.toFinite _).mem_toFinset.mpr (mem_hyperplaneLines_iff.mpr
        ⟨(nhdSubspace_inf_eq_sup_of_adj hW hE hX.2.2 hX.2.1).2, ?_⟩), le_sup_right⟩
      exact sup_le (hyperplaneSpecialPts_subset_le hPS) (hyperplaneSpecialPts_subset_le hXS)
    have h3 : (Ef.filter (fun l ↦ X.1 ≤ l)).card = 3 := by
      rw [← Set.ncard_coe_finset, show (Ef.filter (fun l ↦ X.1 ≤ l) :
          Set (Submodule (ZMod 2) W)) = {l ∈ E | X.1 ≤ l} from by
        ext l
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
          mem_hyperplaneLines_iff, Set.mem_ofPred_eq, Ef]
        refine ⟨fun ⟨⟨hlE, _⟩, hXl⟩ ↦ ⟨hlE, hXl⟩, fun ⟨hlE, hXl⟩ ↦ ⟨⟨hlE, ?_⟩, hXl⟩⟩
        exact (le_nhdSubspace_of_mem_of_le hE.isRegular hlE hXl).trans
          (mem_hyperplaneSpecialPts_iff.mp hXS)]
      exact ncard_lines_through_of_isQDeza_six hW hE X
    have hdiff : (Ef.filter (fun l ↦ X.1 ≤ l)) \ {P.1 ⊔ X.1} = Lx X := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton,
        Set.Finite.mem_toFinset, mem_hyperplaneLines_iff, Lx, Ef]
      refine ⟨fun ⟨⟨hl, hXl⟩, hne⟩ ↦ ⟨hl, hXl, fun hPl ↦ hne ?_⟩,
        fun ⟨hl, hXl, hPl⟩ ↦ ⟨⟨hl, hXl⟩, fun heq ↦ hPl (heq ▸ le_sup_left)⟩⟩
      exact line_eq_sup_of_mem hE.isSubspaceGraph hl.1 hX.2.2.symm hPl hXl
    rw [← hdiff, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hPX_mem),
      Finset.card_singleton, h3]
  have hdisj_Lx : (Af : Set (Vertex (ZMod 2) W)).PairwiseDisjoint Lx := by
    intro X₁ hX₁ X₂ hX₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_coe, Finset.mem_filter] at hX₁ hX₂
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_hyperplaneLines_iff] at hl₁ hl₂
    have hle_sup : X₁.1 ⊔ X₂.1 ≤ hE.isRegular.nhdSubspace P :=
      sup_le hX₁.2.1 hX₂.2.1
    have hl_eq : l = X₁.1 ⊔ X₂.1 :=
      line_eq_sup_of_mem hE.isSubspaceGraph hl₁.1.1 hne hl₁.2.1 hl₂.2.1
    exact hl₁.2.2 (vertex_le_of_edge_le_nhdSubspace hW hE hl₁.1.1 (hl_eq ▸ hle_sup))
  have hdisj_p : Disjoint Lp (Af.biUnion Lx) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_filter] at hl₁
    rw [Finset.mem_biUnion] at hl₂
    obtain ⟨X, -, hXl⟩ := hl₂
    rw [Finset.mem_filter] at hXl
    exact hXl.2.2 hl₁.2
  have hunion_sub : Lp ∪ Af.biUnion Lx ⊆ Ef := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl₁ | hl₂
    · exact (Finset.mem_filter.mp hl₁).1
    · obtain ⟨X, -, hXl⟩ := Finset.mem_biUnion.mp hl₂
      exact (Finset.mem_filter.mp hXl).1
  have hunion_card : (Lp ∪ Af.biUnion Lx).card = 15 := by
    rw [Finset.card_union_of_disjoint hdisj_p, Finset.card_biUnion hdisj_Lx,
      Finset.sum_congr rfl hLx_card, Finset.sum_const, smul_eq_mul, hAf_card, hLp_card]
  have hEf_card : Ef.card = 15 := by
    rw [← Set.ncard_coe_finset, (Set.toFinite (hyperplaneLines E H)).coe_toFinset]
    exact ncard_hyperplaneLines hW hE hH
  have hunion_eq : Lp ∪ Af.biUnion Lx = Ef :=
    Finset.eq_of_subset_of_card_le hunion_sub (by omega)
  have he_mem : e ∈ Lp ∪ Af.biUnion Lx := by
    rw [hunion_eq]
    exact (Set.toFinite (hyperplaneLines E H)).mem_toFinset.mpr
      (mem_hyperplaneLines_iff.mpr heEH)
  have hnot_Lp : e ∉ Lp := by
    intro hle_p
    rw [Finset.mem_filter] at hle_p
    have he_nhd := le_nhdSubspace_of_mem_of_le hE.isRegular heEH.1 hle_p.2
    exact hQn (hQe.trans he_nhd)
  obtain ⟨X, hXA, hXe⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp he_mem).resolve_left hnot_Lp)
  rw [Finset.mem_filter] at hXA hXe
  have hXQ : X ≠ Q := fun h ↦ hQn (h ▸ hXA.2.1)
  have hPX : Adj E P X :=
    hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hXA.2.2.symm, hXA.2.1⟩
  have hQX : Adj E Q X :=
    adj_of_mem_edge hE.isSubspaceGraph heEH.1 hXQ.symm hQe hXe.2.1
  have hPQ : P ≠ Q := fun h ↦ hQn (h ▸ hE.isRegular.le_nhdSubspace_self P)
  have hnadj : ¬ Adj E P Q := fun hadj ↦
    hQn (hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mp hadj).2
  have hcn_pos : 0 < ((simpleGraph E).commonNeighbors P Q).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨X, simpleGraph_adj.mpr hPX, simpleGraph_adj.mpr hQX⟩
  have hcn_one : ((simpleGraph E).commonNeighbors P Q).ncard = 1 := by
    rcases hE.commonNeighbors_eq hPQ with h0 | h1
    · omega
    · exact h1
  have hqb := hE.isRegular.ncard_commonNeighbors_of_not_adj hPQ hnadj
  rw [hcn_one, ZMod.card, qBinom_two_right'] at hqb
  have hge : 1 ≤ 2 ^ Module.finrank (ZMod 2)
      ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) :=
    Nat.one_le_pow _ 2 (by decide)
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (by omega : 2 ^ _ = 2 ^ 1)

/-- Characterization of points in a hyperplane $H$ satisfying $\mathcal{S}_H = \pi_P$. -/
theorem le_hyperplane_iff_of_hyperplaneSpecialPts_eq
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Vertex (ZMod 2) W}
    (hSH : hyperplaneSpecialPts hE.isRegular H =
      {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P})
    (Q : Vertex (ZMod 2) W) :
    Q.1 ≤ H ↔ Q.1 ≤ hE.isRegular.nhdSubspace P ∨
      Module.finrank (ZMod 2)
        ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) = 1 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have hPS : P ∈ hyperplaneSpecialPts hE.isRegular H := by
    rw [hSH]; exact hE.isRegular.le_nhdSubspace_self P
  let S₁ : Set (Vertex (ZMod 2) W) := {X | X.1 ≤ H ∧ ¬ X.1 ≤ hE.isRegular.nhdSubspace P}
  let S₂ : Set (Vertex (ZMod 2) W) := {X | ¬ X.1 ≤ hE.isRegular.nhdSubspace P ∧
    Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace X) = 1}
  have hsub12 : S₁ ⊆ S₂ := fun X hX ↦
    ⟨hX.2, finrank_nhdSubspace_inf_eq_one_of_mem_hyperplane hW hE hH hSH hX.1 hX.2⟩
  have hS1_card : S₁.ncard = 24 := by
    have hsub_pi : {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P} ⊆
        {X : Vertex (ZMod 2) W | X.1 ≤ H} := fun X hX ↦
      hX.trans (mem_hyperplaneSpecialPts_iff.mp hPS)
    have hdiff : {X : Vertex (ZMod 2) W | X.1 ≤ H} \
        {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P} = S₁ := by
      ext X; rfl
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub_pi (Set.toFinite _)
    rw [hdiff, ncard_vertex_le, ncard_vertex_le, ZMod.card, hH,
      hE.isRegular.finrank_nhdSubspace P, qBinom_two_right', qBinom_two_right'] at hsum
    have h31 : 2 ^ 5 - 1 = 31 := by decide
    have h7 : 2 ^ 3 - 1 = 7 := by decide
    omega
  have hS2_card : S₂.ncard = 24 :=
    ncard_not_le_nhdSubspace_finrank_inf_one hW hE P
  have heq_S : S₁ = S₂ :=
    Set.eq_of_subset_of_ncard_le hsub12 (by omega) (Set.toFinite _)
  constructor
  · intro hQH
    by_cases hQp : Q.1 ≤ hE.isRegular.nhdSubspace P
    · exact Or.inl hQp
    · exact Or.inr (finrank_nhdSubspace_inf_eq_one_of_mem_hyperplane hW hE hH hSH hQH hQp)
  · rintro (hQp | hdim1)
    · exact hQp.trans (mem_hyperplaneSpecialPts_iff.mp hPS)
    · by_cases hQp : Q.1 ≤ hE.isRegular.nhdSubspace P
      · exact hQp.trans (mem_hyperplaneSpecialPts_iff.mp hPS)
      · have hQ2 : Q ∈ S₂ := ⟨hQp, hdim1⟩
        rw [← heq_S] at hQ2
        exact hQ2.1

/-- Equivalently, $Q \in H$ iff $\pi_P \cap \pi_Q \neq \bot$ when $\mathcal{S}_H = \pi_P$. -/
theorem le_hyperplane_iff_inf_ne_bot_of_hyperplaneSpecialPts_eq
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Vertex (ZMod 2) W}
    (hSH : hyperplaneSpecialPts hE.isRegular H =
      {X : Vertex (ZMod 2) W | X.1 ≤ hE.isRegular.nhdSubspace P})
    (Q : Vertex (ZMod 2) W) :
    Q.1 ≤ H ↔ hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q ≠ ⊥ := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  rw [le_hyperplane_iff_of_hyperplaneSpecialPts_eq hW hE hH hSH Q]
  constructor
  · rintro (hQp | h1)
    · intro hbot
      have hPQ : Q.1 ≤ hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q :=
        le_inf hQp (hE.isRegular.le_nhdSubspace_self Q)
      rw [hbot, le_bot_iff] at hPQ
      exact vertex_ne_bot Q hPQ
    · intro hbot
      rw [hbot, finrank_bot] at h1
      omega
  · intro hne
    by_cases hQp : Q.1 ≤ hE.isRegular.nhdSubspace P
    · exact Or.inl hQp
    · right
      have hPQ : P ≠ Q := fun h ↦ hQp (h ▸ hE.isRegular.le_nhdSubspace_self P)
      have hnadj : ¬ Adj E P Q := fun hadj ↦
        hQp (hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mp hadj).2
      have hqb := hE.isRegular.ncard_commonNeighbors_of_not_adj hPQ hnadj
      rw [ZMod.card, qBinom_two_right'] at hqb
      have hpos : 0 < Module.finrank (ZMod 2)
          ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      rcases hE.commonNeighbors_eq hPQ with h0 | h1
      · rw [h0] at hqb
        have h2 : 2 ≤ 2 ^ Module.finrank (ZMod 2)
            ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) :=
          (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hpos)
        omega
      · rw [h1] at hqb
        have hge : 1 ≤ 2 ^ Module.finrank (ZMod 2)
            ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) :=
          Nat.one_le_pow _ 2 (by decide)
        exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (by omega : 2 ^ _ = 2 ^ 1)

/-- In Case 1, there is a canonical hyperplane polarity $X \mapsto H_X$ on points of
$\mathrm{PG}(5, 2)$ with $\mathcal{S}_{H_X} = \pi_X$. -/
theorem exists_nullPolarity_hyperplane_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P ∈ hyperplaneSpecialPts hE.isRegular H,
        hyperplaneSpecialPts hE.isRegular H =
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ∃ H : Vertex (ZMod 2) W → Submodule (ZMod 2) W,
      (∀ X, Module.finrank (ZMod 2) (H X) = 5) ∧
      (∀ X, X.1 ≤ H X) ∧
      (∀ X Y, X.1 ≤ H Y ↔ Y.1 ≤ H X) ∧
      (∀ X, hyperplaneSpecialPts hE.isRegular (H X) =
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace X}) ∧
      (∀ X Y, Y.1 ≤ H X ↔
        hE.isRegular.nhdSubspace X ⊓ hE.isRegular.nhdSubspace Y ≠ ⊥) := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  let Hyp := {H : Submodule (ZMod 2) W // Module.finrank (ZMod 2) H = 5}
  let center : Hyp → Vertex (ZMod 2) W := fun H ↦ (hcase1 H.1 H.2).choose
  have hcenter_spec : ∀ H : Hyp, hyperplaneSpecialPts hE.isRegular H.1 =
      {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace (center H)} :=
    fun H ↦ (hcase1 H.1 H.2).choose_spec.2
  have hcenter_inj : Function.Injective center := by
    intro H₁ H₂ hceq
    apply Subtype.ext
    ext v
    by_cases hv : v = 0
    · subst hv; simp
    · let Q := lineVertex (ZMod 2) hv
      have hmem : ∀ (K : Submodule (ZMod 2) W), v ∈ K ↔ Q.1 ≤ K := fun K ↦ by
        rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      rw [hmem H₁.1, hmem H₂.1,
        le_hyperplane_iff_inf_ne_bot_of_hyperplaneSpecialPts_eq hW hE H₁.2 (hcenter_spec H₁) Q,
        le_hyperplane_iff_inf_ne_bot_of_hyperplaneSpecialPts_eq hW hE H₂.2 (hcenter_spec H₂) Q,
        hceq]
  have hcard_eq : Nat.card Hyp = Nat.card (Vertex (ZMod 2) W) := by
    rw [Submodule.natCard_finrank_eq (F := ZMod 2) (V := W) 5,
      natCard_vertex, Nat.card_zmod, ZMod.card, hW]
    decide
  let _ : Fintype Hyp := Fintype.ofFinite Hyp
  let _ : Fintype (Vertex (ZMod 2) W) := Fintype.ofFinite _
  have hfintype_eq : Fintype.card Hyp = Fintype.card (Vertex (ZMod 2) W) := by
    simpa [Nat.card_eq_fintype_card] using hcard_eq
  have hbij : Function.Bijective center :=
    (Fintype.bijective_iff_injective_and_card center).mpr ⟨hcenter_inj, hfintype_eq⟩
  let e : Hyp ≃ Vertex (ZMod 2) W := Equiv.ofBijective center hbij
  let H : Vertex (ZMod 2) W → Submodule (ZMod 2) W := fun X ↦ (e.symm X).1
  have hH_dim : ∀ X, Module.finrank (ZMod 2) (H X) = 5 := fun X ↦ (e.symm X).2
  have hH_spec : ∀ X, hyperplaneSpecialPts hE.isRegular (H X) =
      {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace X} := fun X ↦ by
    have heq := hcenter_spec (e.symm X)
    have hce : center (e.symm X) = X := e.apply_symm_apply X
    rwa [hce] at heq
  have hH_inf : ∀ X Y, Y.1 ≤ H X ↔
      hE.isRegular.nhdSubspace X ⊓ hE.isRegular.nhdSubspace Y ≠ ⊥ := fun X Y ↦
    le_hyperplane_iff_inf_ne_bot_of_hyperplaneSpecialPts_eq hW hE (hH_dim X) (hH_spec X) Y
  refine ⟨H, hH_dim, ?_, ?_, hH_spec, hH_inf⟩
  · intro X
    have hX : X ∈ hyperplaneSpecialPts hE.isRegular (H X) := by
      rw [hH_spec X]; exact hE.isRegular.le_nhdSubspace_self X
    exact hyperplaneSpecialPts_subset_le hX
  · intro X Y
    rw [hH_inf Y X, hH_inf X Y, inf_comm]

/-- In Case 1, there is a nondegenerate alternating bilinear form $B$ on $W$ representing the
hyperplane polarity, such that every closed neighborhood subspace $\pi_X$ is $B$-Lagrangian. -/
theorem exists_symplecticForm_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P ∈ hyperplaneSpecialPts hE.isRegular H,
        hyperplaneSpecialPts hE.isRegular H =
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ∃ B : LinearMap.BilinForm (ZMod 2) W,
      B.IsAlt ∧ B.Nondegenerate ∧
      (∀ X : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular (B.orthogonal X.1) =
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace X}) ∧
      (∀ X Y : Vertex (ZMod 2) W, Y.1 ≤ B.orthogonal X.1 ↔
        hE.isRegular.nhdSubspace X ⊓ hE.isRegular.nhdSubspace Y ≠ ⊥) ∧
      (∀ X : Vertex (ZMod 2) W, ∀ x ∈ hE.isRegular.nhdSubspace X,
        ∀ y ∈ hE.isRegular.nhdSubspace X, B x y = 0) ∧
      (∀ X : Vertex (ZMod 2) W,
        B.orthogonal (hE.isRegular.nhdSubspace X) = hE.isRegular.nhdSubspace X) := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨H, hdim, hself, hsymm, hSH, hinf⟩ :=
    exists_nullPolarity_hyperplane_of_case1 hW hE hcase1
  obtain ⟨-, B, hBalt, hBndeg, hBorth⟩ :=
    exists_alternating_nondegenerate_of_nullPolarity (by omega : 2 ≤ Module.finrank (ZMod 2) W)
      H (fun X ↦ by rw [hdim X, hW]) hself hsymm
  have hiso : ∀ X : Vertex (ZMod 2) W, ∀ x ∈ hE.isRegular.nhdSubspace X,
      ∀ y ∈ hE.isRegular.nhdSubspace X, B x y = 0 := by
    intro X x hx y hy
    by_cases hx0 : x = 0
    · subst hx0; simp
    · let P := lineVertex (ZMod 2) hx0
      have hPX : P.1 ≤ hE.isRegular.nhdSubspace X := by
        rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        exact hx
      have hXP : X.1 ≤ hE.isRegular.nhdSubspace P :=
        hE.isRegular.le_nhdSubspace_comm.mp hPX
      have hXS : X ∈ hyperplaneSpecialPts hE.isRegular (H P) := by
        rw [hSH P]; exact hXP
      have hyB : y ∈ B.orthogonal P.1 := by
        rw [← hBorth P]
        exact mem_hyperplaneSpecialPts_iff.mp hXS hy
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hyB x
        (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self x)
  have horth_eq : ∀ X : Vertex (ZMod 2) W,
      B.orthogonal (hE.isRegular.nhdSubspace X) = hE.isRegular.nhdSubspace X := by
    intro X
    have hle : hE.isRegular.nhdSubspace X ≤ B.orthogonal (hE.isRegular.nhdSubspace X) :=
      fun y hy x hx ↦ hiso X x hx y hy
    have hdim_orth := B.finrank_orthogonal hBndeg (hE.isRegular.nhdSubspace X)
    rw [hW, hE.isRegular.finrank_nhdSubspace X] at hdim_orth
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((hE.isRegular.finrank_nhdSubspace X).trans hdim_orth.symm)).symm
  refine ⟨B, hBalt, hBndeg, ?_, ?_, hiso, horth_eq⟩
  · intro X; rw [← hBorth X]; exact hSH X
  · intro X Y; rw [← hBorth X]; exact hinf X Y

end Case1Polarity

section SplitCayleyEquiv

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Transport of `IsQDeza` along a linear equivalence. -/
lemma isQDeza_map {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (ZMod 2) W₁]
    [AddCommGroup W₂] [Module (ZMod 2) W₂]
    {E₁ : Set (Submodule (ZMod 2) W₁)} {a b c : ℕ} (hE₁ : IsQDeza E₁ a b c)
    (e : W₁ ≃ₗ[ZMod 2] W₂) :
    IsQDeza ((Submodule.map e.toLinearMap) '' E₁) a b c :=
  hE₁.map e rfl

/-- Standard basis vector `Pi.single i 1` in $\mathbb{F}_2^6$. -/
@[expose] def eVec6 (i : Fin 6) : Fin 6 → ZMod 2 := Pi.single i 1

/-- Definitional unfolding of `eVec6`. -/
lemma eVec6_def (i : Fin 6) : eVec6 i = Pi.single i 1 := rfl

/-- Coordinate evaluation of `eVec6`. -/
@[simp, grind =] lemma eVec6_apply (i j : Fin 6) : eVec6 i j = if j = i then 1 else 0 := by
  simp [eVec6, Pi.single_apply]

/-- Every standard basis vector `eVec6 i` in $\mathbb{F}_2^6$ is nonzero. -/
lemma eVec6_ne_zero (i : Fin 6) : eVec6 i ≠ 0 := fun h ↦ by
  have := congrFun h i
  simp at this

/-- In Case 1, there exists a Witt basis equivalence mapping $\mathcal{E}$ to a graph `E'`
sharing the standard symplectic form and incidence frame of $\mathcal{H}(2)$. -/
theorem exists_witt_equiv_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P ∈ hyperplaneSpecialPts hE.isRegular H,
        hyperplaneSpecialPts hE.isRegular H =
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ∃ φ : W ≃ₗ[ZMod 2] (Fin 6 → ZMod 2),
      let hE' := isQDeza_map hE φ
      (∀ X : Vertex (ZMod 2) (Fin 6 → ZMod 2),
        ∀ z ∈ hE'.isRegular.nhdSubspace X, ∀ w ∈ hE'.isRegular.nhdSubspace X,
          splitCayleySympVec z w = 0) ∧
      (∀ x y : Fin 6 → ZMod 2, ∀ (hx : x ≠ 0) (hy : y ≠ 0),
        splitCayleySympVec x y = 0 ↔
          hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hx) ⊓
            hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hy) ≠ ⊥) ∧
      eVec6 4 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 0)) ∧
      eVec6 5 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 0)) ∧
      eVec6 1 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 3)) ∧
      eVec6 2 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 3)) ∧
      eVec6 2 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 4)) ∧
      eVec6 1 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 5)) := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  obtain ⟨B, hBalt, hBndeg, hSH_orth, hinf_orth, hiso, horth_eq⟩ :=
    exists_symplecticForm_of_case1 hW hE hcase1
  have hB_symm : ∀ x y : W, B x y = B y x := by
    intro x y
    have h0 : B (x + y) (x + y) = 0 := hBalt (x + y)
    have hsum : B x y + B y x = 0 := by
      simpa [hBalt x, hBalt y] using h0
    have h1 := add_eq_zero_iff_eq_neg.mp hsum
    simpa [CharTwo.neg_eq] using h1
  obtain ⟨e₀', he₀'_ne⟩ := exists_ne (0 : W)
  let E₀ : Vertex (ZMod 2) W := lineVertex (ZMod 2) he₀'_ne
  obtain ⟨e₀, he₀_ne, he₀_span⟩ := exists_span_singleton_eq E₀
  have hH_E₀_dim : Module.finrank (ZMod 2) (B.orthogonal E₀.1) = 5 := by
    have hd := B.finrank_orthogonal hBndeg E₀.1
    rw [hW, E₀.2] at hd
    omega
  have hH_E₀_ne_top : B.orthogonal E₀.1 ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, hW] at hH_E₀_dim
    omega
  obtain ⟨f₀, -, hf₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp
    (show ¬ (⊤ : Submodule (ZMod 2) W) ≤ B.orthogonal E₀.1 from
      fun h ↦ hH_E₀_ne_top (top_le_iff.mp h))
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf₀_not (h ▸ Submodule.zero_mem _)
  let F₀ : Vertex (ZMod 2) W := lineVertex (ZMod 2) hf₀_ne
  have hBe₀f₀ : B e₀ f₀ = 1 := by
    apply zmod_two_eq_one_of_ne_zero
    intro h0
    apply hf₀_not
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    rw [← he₀_span] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [h0]
  have hF₀_not_le : ¬ F₀.1 ≤ B.orthogonal E₀.1 := fun hle ↦
    hf₀_not (hle (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self f₀))
  have hE₀_not_le : ¬ E₀.1 ≤ B.orthogonal F₀.1 := fun hle ↦ by
    have hmem : e₀ ∈ B.orthogonal F₀.1 :=
      hle (by rw [← he₀_span]; exact Submodule.mem_span_singleton_self e₀)
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hmem f₀
      (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self f₀)
    rw [hB_symm f₀ e₀, hBe₀f₀] at h0
    exact one_ne_zero h0
  have hH_F₀_dim : Module.finrank (ZMod 2) (B.orthogonal F₀.1) = 5 := by
    have hd := B.finrank_orthogonal hBndeg F₀.1
    rw [hW, F₀.2] at hd
    omega
  let L₀ : Submodule (ZMod 2) W := hE.isRegular.nhdSubspace E₀ ⊓ B.orthogonal F₀.1
  have hL₀_dim : Module.finrank (ZMod 2) L₀ = 2 := by
    have hlt : B.orthogonal F₀.1 < hE.isRegular.nhdSubspace E₀ ⊔ B.orthogonal F₀.1 :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hE₀_not_le
        ((hE.isRegular.le_nhdSubspace_self E₀).trans (heq ▸ le_sup_left))
    have hlt_dim := Submodule.finrank_strictMono hlt
    dsimp only at hlt_dim
    rw [hH_F₀_dim] at hlt_dim
    have hle_dim : Module.finrank (ZMod 2)
        ↥(hE.isRegular.nhdSubspace E₀ ⊔ B.orthogonal F₀.1) ≤ 6 := by
      simpa [hW] using Submodule.finrank_le (hE.isRegular.nhdSubspace E₀ ⊔ B.orthogonal F₀.1)
    have hsup6 : Module.finrank (ZMod 2)
        ↥(hE.isRegular.nhdSubspace E₀ ⊔ B.orthogonal F₀.1) = 6 := by omega
    have hid := Submodule.finrank_sup_add_finrank_inf_eq
      (hE.isRegular.nhdSubspace E₀) (B.orthogonal F₀.1)
    change _ + Module.finrank (ZMod 2) L₀ = _ at hid
    rw [hsup6, hE.isRegular.finrank_nhdSubspace E₀, hH_F₀_dim] at hid
    omega
  obtain ⟨F₁, F₂, -, hF₁₂, -, -, hF₁_le, hF₂_le, -⟩ :=
    three_distinct_vertices_of_finrank_two hW hL₀_dim
  have hE₀F₀_bot : hE.isRegular.nhdSubspace E₀ ⊓ hE.isRegular.nhdSubspace F₀ = ⊥ := by
    by_contra hne
    exact hF₀_not_le ((hinf_orth E₀ F₀).mpr hne)
  have hF₁_not : ¬ F₁.1 ≤ hE.isRegular.nhdSubspace F₀ := fun hle ↦ by
    have hsub : F₁.1 ≤ hE.isRegular.nhdSubspace E₀ ⊓ hE.isRegular.nhdSubspace F₀ :=
      le_inf (hF₁_le.trans inf_le_left) hle
    rw [hE₀F₀_bot, le_bot_iff] at hsub
    exact vertex_ne_bot F₁ hsub
  have hF₂_not : ¬ F₂.1 ≤ hE.isRegular.nhdSubspace F₀ := fun hle ↦ by
    have hsub : F₂.1 ≤ hE.isRegular.nhdSubspace E₀ ⊓ hE.isRegular.nhdSubspace F₀ :=
      le_inf (hF₂_le.trans inf_le_left) hle
    rw [hE₀F₀_bot, le_bot_iff] at hsub
    exact vertex_ne_bot F₂ hsub
  have hE₂_dim : Module.finrank (ZMod 2)
      ↥(hE.isRegular.nhdSubspace F₀ ⊓ hE.isRegular.nhdSubspace F₁) = 1 :=
    finrank_nhdSubspace_inf_eq_one_of_mem_hyperplane hW hE hH_F₀_dim (hSH_orth F₀)
      (hF₁_le.trans inf_le_right) hF₁_not
  have hE₁_dim : Module.finrank (ZMod 2)
      ↥(hE.isRegular.nhdSubspace F₀ ⊓ hE.isRegular.nhdSubspace F₂) = 1 :=
    finrank_nhdSubspace_inf_eq_one_of_mem_hyperplane hW hE hH_F₀_dim (hSH_orth F₀)
      (hF₂_le.trans inf_le_right) hF₂_not
  let E₂ : Vertex (ZMod 2) W := ⟨hE.isRegular.nhdSubspace F₀ ⊓ hE.isRegular.nhdSubspace F₁, hE₂_dim⟩
  let E₁ : Vertex (ZMod 2) W := ⟨hE.isRegular.nhdSubspace F₀ ⊓ hE.isRegular.nhdSubspace F₂, hE₁_dim⟩
  obtain ⟨e₁, he₁_ne, he₁_span⟩ := exists_span_singleton_eq E₁
  obtain ⟨e₂, he₂_ne, he₂_span⟩ := exists_span_singleton_eq E₂
  obtain ⟨f₁, hf₁_ne, hf₁_span⟩ := exists_span_singleton_eq F₁
  obtain ⟨f₂, hf₂_ne, hf₂_span⟩ := exists_span_singleton_eq F₂
  have he₀_E₀ : e₀ ∈ E₀.1 := by rw [← he₀_span]; exact Submodule.mem_span_singleton_self e₀
  have he₁_E₁ : e₁ ∈ E₁.1 := by rw [← he₁_span]; exact Submodule.mem_span_singleton_self e₁
  have he₂_E₂ : e₂ ∈ E₂.1 := by rw [← he₂_span]; exact Submodule.mem_span_singleton_self e₂
  have hf₁_F₁ : f₁ ∈ F₁.1 := by rw [← hf₁_span]; exact Submodule.mem_span_singleton_self f₁
  have hf₂_F₂ : f₂ ∈ F₂.1 := by rw [← hf₂_span]; exact Submodule.mem_span_singleton_self f₂
  have he₀_mem : e₀ ∈ hE.isRegular.nhdSubspace E₀ :=
    (hE.isRegular.le_nhdSubspace_self E₀) he₀_E₀
  have hf₁_mem0 : f₁ ∈ hE.isRegular.nhdSubspace E₀ :=
    (hF₁_le.trans inf_le_left) hf₁_F₁
  have hf₂_mem0 : f₂ ∈ hE.isRegular.nhdSubspace E₀ :=
    (hF₂_le.trans inf_le_left) hf₂_F₂
  have hf₀_mem : f₀ ∈ hE.isRegular.nhdSubspace F₀ :=
    (hE.isRegular.le_nhdSubspace_self F₀)
      (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self f₀)
  have he₁_mem0 : e₁ ∈ hE.isRegular.nhdSubspace F₀ :=
    (inf_le_left : E₁.1 ≤ hE.isRegular.nhdSubspace F₀) he₁_E₁
  have he₂_mem0 : e₂ ∈ hE.isRegular.nhdSubspace F₀ :=
    (inf_le_left : E₂.1 ≤ hE.isRegular.nhdSubspace F₀) he₂_E₂
  have hf₁_mem1 : f₁ ∈ hE.isRegular.nhdSubspace F₁ :=
    (hE.isRegular.le_nhdSubspace_self F₁) hf₁_F₁
  have he₂_mem1 : e₂ ∈ hE.isRegular.nhdSubspace F₁ :=
    (inf_le_right : E₂.1 ≤ hE.isRegular.nhdSubspace F₁) he₂_E₂
  have hf₂_mem2 : f₂ ∈ hE.isRegular.nhdSubspace F₂ :=
    (hE.isRegular.le_nhdSubspace_self F₂) hf₂_F₂
  have he₁_mem2 : e₁ ∈ hE.isRegular.nhdSubspace F₂ :=
    (inf_le_right : E₁.1 ≤ hE.isRegular.nhdSubspace F₂) he₁_E₁
  have hBe₀e₁ : B e₀ e₁ = 0 := by
    have hF₂E₁ : F₂.1 ≤ hE.isRegular.nhdSubspace E₁ :=
      hE.isRegular.le_nhdSubspace_comm.mp (inf_le_right : E₁.1 ≤ hE.isRegular.nhdSubspace F₂)
    have hne_bot : hE.isRegular.nhdSubspace E₀ ⊓ hE.isRegular.nhdSubspace E₁ ≠ ⊥ := by
      intro hbot
      have hle := le_inf (hF₂_le.trans inf_le_left) hF₂E₁
      rw [hbot, le_bot_iff] at hle
      exact vertex_ne_bot F₂ hle
    have hleB : E₁.1 ≤ B.orthogonal E₀.1 := (hinf_orth E₀ E₁).mpr hne_bot
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hleB he₁_E₁) e₀ he₀_E₀
  have hBe₀e₂ : B e₀ e₂ = 0 := by
    have hF₁E₂ : F₁.1 ≤ hE.isRegular.nhdSubspace E₂ :=
      hE.isRegular.le_nhdSubspace_comm.mp (inf_le_right : E₂.1 ≤ hE.isRegular.nhdSubspace F₁)
    have hne_bot : hE.isRegular.nhdSubspace E₀ ⊓ hE.isRegular.nhdSubspace E₂ ≠ ⊥ := by
      intro hbot
      have hle := le_inf (hF₁_le.trans inf_le_left) hF₁E₂
      rw [hbot, le_bot_iff] at hle
      exact vertex_ne_bot F₁ hle
    have hleB : E₂.1 ≤ B.orthogonal E₀.1 := (hinf_orth E₀ E₂).mpr hne_bot
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hleB he₂_E₂) e₀ he₀_E₀
  have hL₀_eq : F₁.1 ⊔ F₂.1 = L₀ := by
    have : FiniteDimensional (ZMod 2) L₀ := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hF₁_le hF₂_le)
      ((finrank_sup_vertex hF₁₂).trans hL₀_dim.symm)
  have hnhdE₀_eq : E₀.1 ⊔ L₀ = hE.isRegular.nhdSubspace E₀ := by
    have : FiniteDimensional (ZMod 2) (hE.isRegular.nhdSubspace E₀) :=
      Module.finite_of_finrank_pos (by rw [hE.isRegular.finrank_nhdSubspace E₀]; decide)
    have hlt : L₀ < E₀.1 ⊔ L₀ :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hE₀_not_le
        ((heq ▸ le_sup_left : E₀.1 ≤ L₀).trans inf_le_right)
    have hlt_dim := Submodule.finrank_strictMono hlt
    dsimp only at hlt_dim
    have hL₀_le : L₀ ≤ hE.isRegular.nhdSubspace E₀ := inf_le_left
    have hle_dim := Submodule.finrank_mono (sup_le (hE.isRegular.le_nhdSubspace_self E₀) hL₀_le)
    rw [hL₀_dim] at hlt_dim
    rw [hE.isRegular.finrank_nhdSubspace E₀] at hle_dim
    exact Submodule.eq_of_le_of_finrank_eq
      (sup_le (hE.isRegular.le_nhdSubspace_self E₀) hL₀_le)
      (by rw [hE.isRegular.finrank_nhdSubspace E₀]; omega)
  have hBe₁f₁ : B e₁ f₁ = 1 := by
    apply zmod_two_eq_one_of_ne_zero
    intro h0
    have he₁_orth : e₁ ∈ B.orthogonal (hE.isRegular.nhdSubspace E₀) := by
      rw [← hnhdE₀_eq, ← hL₀_eq, ← he₀_span, ← hf₁_span, ← hf₂_span]
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro z hz
      rw [Submodule.mem_sup] at hz
      obtain ⟨z₀, hz₀, z₁₂, hz₁₂, rfl⟩ := hz
      rw [Submodule.mem_sup] at hz₁₂
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz₁₂
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz₀
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
      have h1 : B e₀ e₁ = 0 := hBe₀e₁
      have h2 : B f₁ e₁ = 0 := (hB_symm f₁ e₁).trans h0
      have h3 : B f₂ e₁ = 0 := (hB_symm f₂ e₁).trans (hiso F₂ e₁ he₁_mem2 f₂ hf₂_mem2)
      simp [h1, h2, h3]
    rw [horth_eq E₀] at he₁_orth
    have he₁_E₀ : E₁.1 ≤ hE.isRegular.nhdSubspace E₀ := by
      rw [← he₁_span, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact he₁_orth
    have hle := le_inf he₁_E₀ (inf_le_left : E₁.1 ≤ hE.isRegular.nhdSubspace F₀)
    rw [hE₀F₀_bot, le_bot_iff] at hle
    exact vertex_ne_bot E₁ hle
  have hBe₂f₂ : B e₂ f₂ = 1 := by
    apply zmod_two_eq_one_of_ne_zero
    intro h0
    have he₂_orth : e₂ ∈ B.orthogonal (hE.isRegular.nhdSubspace E₀) := by
      rw [← hnhdE₀_eq, ← hL₀_eq, ← he₀_span, ← hf₁_span, ← hf₂_span]
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro z hz
      rw [Submodule.mem_sup] at hz
      obtain ⟨z₀, hz₀, z₁₂, hz₁₂, rfl⟩ := hz
      rw [Submodule.mem_sup] at hz₁₂
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz₁₂
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz₀
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
      have h1 : B e₀ e₂ = 0 := hBe₀e₂
      have h2 : B f₁ e₂ = 0 := (hB_symm f₁ e₂).trans (hiso F₁ e₂ he₂_mem1 f₁ hf₁_mem1)
      have h3 : B f₂ e₂ = 0 := (hB_symm f₂ e₂).trans h0
      simp [h1, h2, h3]
    rw [horth_eq E₀] at he₂_orth
    have he₂_E₀ : E₂.1 ≤ hE.isRegular.nhdSubspace E₀ := by
      rw [← he₂_span, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact he₂_orth
    have hle := le_inf he₂_E₀ (inf_le_left : E₂.1 ≤ hE.isRegular.nhdSubspace F₀)
    rw [hE₀F₀_bot, le_bot_iff] at hle
    exact vertex_ne_bot E₂ hle
  have hBf₀f₁ : B f₀ f₁ = 0 := by
    have hf₁B : f₁ ∈ B.orthogonal F₀.1 :=
      (hF₁_le.trans inf_le_right)
        (by rw [← hf₁_span]; exact Submodule.mem_span_singleton_self f₁)
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hf₁B f₀
      (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self f₀)
  have hBf₀f₂ : B f₀ f₂ = 0 := by
    have hf₂B : f₂ ∈ B.orthogonal F₀.1 :=
      (hF₂_le.trans inf_le_right)
        (by rw [← hf₂_span]; exact Submodule.mem_span_singleton_self f₂)
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hf₂B f₀
      (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self f₀)
  let v : Fin 6 → W := ![e₀, e₁, e₂, f₀, f₁, f₂]
  have hv_pair : ∀ i j : Fin 6, B (v i) (v j) =
      splitCayleySympVec (eVec6 i) (eVec6 j) := by
    have h01 := hiso E₀ e₀ he₀_mem f₁ hf₁_mem0
    have h02 := hiso E₀ e₀ he₀_mem f₂ hf₂_mem0
    have h12f := hiso E₀ f₁ hf₁_mem0 f₂ hf₂_mem0
    have h31 := hiso F₀ f₀ hf₀_mem e₁ he₁_mem0
    have h32 := hiso F₀ f₀ hf₀_mem e₂ he₂_mem0
    have h12e := hiso F₀ e₁ he₁_mem0 e₂ he₂_mem0
    have h24 := hiso F₁ e₂ he₂_mem1 f₁ hf₁_mem1
    have h15 := hiso F₂ e₁ he₁_mem2 f₂ hf₂_mem2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [v, eVec6_def, splitCayleySympVec_expand, Pi.single_apply, Fin.isValue]
    · simp [hBalt e₀]
    · simp [hBe₀e₁]
    · simp [hBe₀e₂]
    · simp [hBe₀f₀]
    · simp [h01]
    · simp [h02]
    · simp [hB_symm e₁ e₀, hBe₀e₁]
    · simp [hBalt e₁]
    · simp [h12e]
    · simp [hB_symm e₁ f₀, h31]
    · simp [hBe₁f₁]
    · simp [h15]
    · simp [hB_symm e₂ e₀, hBe₀e₂]
    · simp [hB_symm e₂ e₁, h12e]
    · simp [hBalt e₂]
    · simp [hB_symm e₂ f₀, h32]
    · simp [h24]
    · simp [hBe₂f₂]
    · simp [hB_symm f₀ e₀, hBe₀f₀]
    · simp [h31]
    · simp [h32]
    · simp [hBalt f₀]
    · simp [hBf₀f₁]
    · simp [hBf₀f₂]
    · simp [hB_symm f₁ e₀, h01]
    · simp [hB_symm f₁ e₁, hBe₁f₁]
    · simp [hB_symm f₁ e₂, h24]
    · simp [hB_symm f₁ f₀, hBf₀f₁]
    · simp [hBalt f₁]
    · simp [h12f]
    · simp [hB_symm f₂ e₀, h02]
    · simp [hB_symm f₂ e₁, h15]
    · simp [hB_symm f₂ e₂, hBe₂f₂]
    · simp [hB_symm f₂ f₀, hBf₀f₂]
    · simp [hB_symm f₂ f₁, h12f]
    · simp [hBalt f₂]
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpair : ∀ j : Fin 6, B (v j) (∑ k : Fin 6, c k • v k) = 0 := fun j ↦ by
      rw [hc, map_zero]
    have hcomp : ∀ j : Fin 6,
        ∑ k : Fin 6, c k * splitCayleySympVec (eVec6 j) (eVec6 k) = 0 := fun j ↦ by
      have hs := hpair j
      simp only [map_sum, map_smul, smul_eq_mul] at hs
      simpa [hv_pair] using hs
    fin_cases i
    · simpa [eVec6_def, splitCayleySympVec_expand, Fin.sum_univ_six] using hcomp 3
    · simpa [eVec6_def, splitCayleySympVec_expand, Fin.sum_univ_six] using hcomp 4
    · simpa [eVec6_def, splitCayleySympVec_expand, Fin.sum_univ_six] using hcomp 5
    · simpa [eVec6_def, splitCayleySympVec_expand, Fin.sum_univ_six] using hcomp 0
    · simpa [eVec6_def, splitCayleySympVec_expand, Fin.sum_univ_six] using hcomp 1
    · simpa [eVec6_def, splitCayleySympVec_expand, Fin.sum_univ_six] using hcomp 2
  let b : Module.Basis (Fin 6) (ZMod 2) W :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hW])
  let φ : W ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) := b.equivFun
  have hφ_v : ∀ i : Fin 6, φ (v i) = eVec6 i := fun i ↦ by
    have hb : b i = v i := by simp [b]
    rw [← hb]
    ext j
    rw [b.equivFun_self, eVec6_apply]
    simp [eq_comm]
  have hφ_symm_e : ∀ i : Fin 6, φ.symm (eVec6 i) = v i := fun i ↦
    φ.symm_apply_eq.mpr (hφ_v i).symm
  have hB_symm_eq : ∀ x y : Fin 6 → ZMod 2,
      B (φ.symm x) (φ.symm y) = splitCayleySympVec x y := by
    intro x y
    have hdecomp : ∀ z : Fin 6 → ZMod 2, φ.symm z = ∑ i : Fin 6, z i • v i := fun z ↦ by
      have hz : z = ∑ i : Fin 6, z i • eVec6 i := by
        ext j; simp [eVec6_def, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hφ_symm_e i]
    rw [hdecomp x, hdecomp y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_pair]
    have hsplit_inner : ∀ (j : Fin 6),
        ∑ i : Fin 6, x i * splitCayleySympVec (eVec6 i) (eVec6 j) =
          ![x 3, x 4, x 5, x 0, x 1, x 2] j := fun j ↦ by
      fin_cases j <;> simp [splitCayleySympVec_expand, eVec6_apply]
    simp_rw [hsplit_inner]
    rw [Fin.sum_univ_six, splitCayleySympVec_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  let hE' := isQDeza_map hE φ
  have hnhd_eq : ∀ X' : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      hE'.isRegular.nhdSubspace X' =
        (hE.isRegular.nhdSubspace ((mapVertex φ).symm X')).map φ.toLinearMap := fun X' ↦ by
    have h := hE.isRegular.nhdSubspace_map hE'.isRegular φ rfl ((mapVertex φ).symm X')
    simpa using h
  have hiso' : ∀ X' : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      ∀ z ∈ hE'.isRegular.nhdSubspace X', ∀ w ∈ hE'.isRegular.nhdSubspace X',
        splitCayleySympVec z w = 0 := by
    intro X' z hz w hw
    rw [hnhd_eq X'] at hz hw
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨w', hw', rfl⟩ := hw
    rw [← hB_symm_eq]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hiso _ z' hz' w' hw'
  have hperp' : ∀ x y : Fin 6 → ZMod 2, ∀ (hx : x ≠ 0) (hy : y ≠ 0),
      splitCayleySympVec x y = 0 ↔
        hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hx) ⊓
          hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hy) ≠ ⊥ := by
    intro x y hx hy
    let X' := lineVertex (ZMod 2) hx
    let Y' := lineVertex (ZMod 2) hy
    let X := (mapVertex φ).symm X'
    let Y := (mapVertex φ).symm Y'
    have hX_span : X.1 = (ZMod 2) ∙ φ.symm x := by
      rw [coe_mapVertex_symm, coe_lineVertex, Submodule.map_span, Set.image_singleton]
      rfl
    have hY_span : Y.1 = (ZMod 2) ∙ φ.symm y := by
      rw [coe_mapVertex_symm, coe_lineVertex, Submodule.map_span, Set.image_singleton]
      rfl
    have hsymp_iff : splitCayleySympVec x y = 0 ↔ Y.1 ≤ B.orthogonal X.1 := by
      rw [← hB_symm_eq x y, hX_span, hY_span, Submodule.span_le, Set.singleton_subset_iff,
        SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
      refine ⟨fun h0 z hz ↦ ?_, fun h ↦ h (φ.symm x) (Submodule.mem_span_singleton_self _)⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp [h0]
    rw [hsymp_iff, hinf_orth X Y, hnhd_eq X', hnhd_eq Y', ne_eq, ne_eq]
    have hmap_inf :
        (hE.isRegular.nhdSubspace X).map φ.toLinearMap ⊓
          (hE.isRegular.nhdSubspace Y).map φ.toLinearMap =
          (hE.isRegular.nhdSubspace X ⊓ hE.isRegular.nhdSubspace Y).map φ.toLinearMap :=
      (Submodule.map_inf φ.toLinearMap φ.injective).symm
    rw [hmap_inf]
    simp only [Submodule.map_eq_bot_iff]
  have hmem_nhd : ∀ (X : Vertex (ZMod 2) W),
      ∀ (w : W), w ∈ hE.isRegular.nhdSubspace X →
      ∀ (u : W) (hu_span : (ZMod 2) ∙ u = X.1) (j : Fin 6),
      φ u = eVec6 j →
        φ w ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero j)) := by
    intro X w hw u hu_span j hφu
    have hmapX : mapVertex φ X = lineVertex (ZMod 2) (eVec6_ne_zero j) := by
      apply Subtype.ext
      rw [coe_mapVertex, coe_lineVertex, ← hu_span, Submodule.map_span, Set.image_singleton,
        LinearEquiv.coe_coe, hφu]
    rw [← hmapX, hE.isRegular.nhdSubspace_map hE'.isRegular φ rfl X]
    exact Submodule.mem_map_of_mem hw
  refine ⟨φ, hiso', hperp', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← (hφ_v 4 : φ f₁ = eVec6 4)]
    exact hmem_nhd E₀ f₁ hf₁_mem0 e₀ he₀_span 0 (hφ_v 0)
  · rw [← (hφ_v 5 : φ f₂ = eVec6 5)]
    exact hmem_nhd E₀ f₂ hf₂_mem0 e₀ he₀_span 0 (hφ_v 0)
  · rw [← (hφ_v 1 : φ e₁ = eVec6 1)]
    exact hmem_nhd F₀ e₁ he₁_mem0 f₀ (coe_lineVertex (K := ZMod 2) _).symm 3 (hφ_v 3)
  · rw [← (hφ_v 2 : φ e₂ = eVec6 2)]
    exact hmem_nhd F₀ e₂ he₂_mem0 f₀ (coe_lineVertex (K := ZMod 2) _).symm 3 (hφ_v 3)
  · rw [← (hφ_v 2 : φ e₂ = eVec6 2)]
    exact hmem_nhd F₁ e₂ he₂_mem1 f₁ hf₁_span 4 (hφ_v 4)
  · rw [← (hφ_v 1 : φ e₁ = eVec6 1)]
    exact hmem_nhd F₂ e₁ he₁_mem2 f₂ hf₂_span 5 (hφ_v 5)

end SplitCayleyEquiv

end Papers.arxiv_2405_13230
