module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.PlanarCutDuality
public import PaperLib.Combinatorics.TrianglePacking.Fractional
public import PaperLib.MeasureTheory.SetAlgebra.Compactness
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2406_04728.AlternatingDiff
public import Papers.arxiv_2406_04728.CutUpperBound
public import Papers.arxiv_2406_04728.WeaklyInfAlt

/-!
# Conclusions, Open Problems, and Joint Intended-Domain Witnesses

Formalization of Section 8 (`\label{sec:open}`, lines 1098–1115) of *Monotonic Decompositions of
Submodular Set Functions* (`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`, under
standard Lean axioms:

1. **Open Problem 1 (Monotonicity conjecture)**: `CutSumDecompMonotonicityConjecture`, proving
   that it implies the triangle-cover sandwich `w(E) - τ_w(G) ≤ ‖d_w‖_+ ≤ w(E) - ν*_w(G)`
   (`cutSumDecompMonotonicityConjecture_implies_triCover_sandwich` and integer specialization).
2. **Open Problem 2 (Planar graphs)**: the open problem for arbitrary planar graphs alongside the
   verified planar triangulation witness (`exists_planar_triangulation_cut_and_sumDecompMin`, `K₄`,
   `‖d‖ = ‖d‖_+ = 4 = 2|E|/3`, `1`-bounded) and triangle-free planar/non-bipartite cycle instances
   `cycleGraph 4` and `cycleGraph 5`.
3. **Open Problem 3 (Difference of two bounded submodular functions)**: boundedness of monotone
   functions (`isBoundedOn_of_monotoneOn`), `BoundedVariationDiffSubmodularConjecture`, and its
   finite-domain resolution via Theorem 4.18 (`exists_isInfAlternatingOn_diff_eq`).
4. **Section 7.1 cut-bound note**: `graphCut_one_le_card_edgeFinset` confirming `max d_1 ≤ |E|`.
5. **Joint intended-domain non-vacuity witnesses**: `joint_intended_domain_witnesses`.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset

universe u

/-! ### 1. Open Problem 1: Monotonicity Conjecture and Triangle-Cover Sandwich -/

section MonotonicityConjecture

/-- **Open Problem 1 (`sec:open`, lines 1105–1107)**: monotonicity of `‖d_{G, w}‖_+` under
nonnegative edge-weight domination `0 ≤ w' ≤ w` on every finite simple graph `G`. -/
def CutSumDecompMonotonicityConjecture : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w w' : Sym2 V → ℝ), (∀ e ∈ G.edgeFinset, 0 ≤ w' e ∧ w' e ≤ w e) →
      sumDecompMin Set.univ (graphCut G w') ≤ sumDecompMin Set.univ (graphCut G w)

/-- Definitional unfolding of `CutSumDecompMonotonicityConjecture`. -/
theorem cutSumDecompMonotonicityConjecture_def :
    CutSumDecompMonotonicityConjecture.{u} =
      (∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (w w' : Sym2 V → ℝ), (∀ e ∈ G.edgeFinset, 0 ≤ w' e ∧ w' e ≤ w e) →
          sumDecompMin Set.univ (graphCut G w') ≤ sumDecompMin Set.univ (graphCut G w)) := by
  rfl

/-- Logical equivalence unfolding of `CutSumDecompMonotonicityConjecture`. -/
@[simp] theorem cutSumDecompMonotonicityConjecture_iff :
    CutSumDecompMonotonicityConjecture.{u} ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (w w' : Sym2 V → ℝ), (∀ e ∈ G.edgeFinset, 0 ≤ w' e ∧ w' e ≤ w e) →
          sumDecompMin Set.univ (graphCut G w') ≤ sumDecompMin Set.univ (graphCut G w) := by
  rfl

private def deleteEdgesByCover {V : Type*} (G : SimpleGraph V) (y : Sym2 V → ℕ) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ y s(u, v) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private lemma deleteEdgesByCover_cliqueFree {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {y : Sym2 V → ℕ} (hy : G.IsIntTriCover y) :
    (deleteEdgesByCover G y).CliqueFree 3 := by
  intro T hT
  have hTG : T ∈ G.cliqueFinset 3 :=
    SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨hT.isClique.mono fun {a b} (h : (deleteEdgesByCover G y).Adj a b) ↦ h.1, hT.card_eq⟩
  have hsum := hy.one_le_sum hTG
  have hpos : 0 < ∑ e ∈ G.edgeFinset with e ∈ T.sym2, y e := by omega
  obtain ⟨e, he, hne0⟩ := Finset.sum_pos_iff.mp hpos
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mk_mem_sym2_iff] at he
  have hne : u ≠ v := he.1.ne
  have hy0 : y s(u, v) = 0 := (hT.isClique he.2.1 he.2.2 hne).2
  omega

/-- Conditional lower and upper sandwich for `‖d_w‖_+` assuming Open Problem 1:
`w(E) - τ_w(G) ≤ ‖d_w‖_+ ≤ w(E) - ν*_w(G)` for any nonnegative edge weights `w`. -/
theorem cutSumDecompMonotonicityConjecture_implies_triCover_sandwich
    (hconj : CutSumDecompMonotonicityConjecture.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    G.totalEdgeWeight w - G.weightedRealTriCoverNum w ≤ sumDecompMin Set.univ (graphCut G w) ∧
      sumDecompMin Set.univ (graphCut G w) ≤ G.totalEdgeWeight w - G.fracTriPackingNum w := by
  classical
  obtain ⟨y, hy_cov, hy_le1, hy_opt⟩ := G.exists_optimal_isIntTriCover_real hw
  let G' := deleteEdgesByCover G y
  let w' : Sym2 V → ℝ := fun e ↦ if y e = 0 then w e else 0
  have hG'_sub : ∀ e, e ∈ G'.edgeFinset ↔ e ∈ G.edgeFinset ∧ y e = 0 := fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    rfl
  have hw'_dom : ∀ e ∈ G.edgeFinset, 0 ≤ w' e ∧ w' e ≤ w e := fun e he ↦ by
    dsimp only [w']; split_ifs with hy0
    · exact ⟨hw e he, le_rfl⟩
    · exact ⟨le_rfl, hw e he⟩
  have hw'_nn : ∀ e ∈ G'.edgeFinset, 0 ≤ w' e := fun e he ↦
    (hw'_dom e (hG'_sub e |>.mp he).1).1
  have hcut_eq : graphCut G w' = graphCut G' w' := by
    ext X; rw [graphCut_apply, graphCut_apply]
    have hG'_filt : G'.edgeFinset = G.edgeFinset.filter (fun e ↦ y e = 0) := by
      ext e; simp [hG'_sub]
    rw [hG'_filt, Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hy0 : y e = 0 <;> simp [w', hy0]
  have htot_eq : G'.totalEdgeWeight w' =
      G.totalEdgeWeight w - G.triCoverWeight w (fun e ↦ (y e : ℝ)) := by
    rw [SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset,
      SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset, SimpleGraph.triCoverWeight_def,
      ← Finset.sum_sub_distrib]
    have hG'_filt : G'.edgeFinset = G.edgeFinset.filter (fun e ↦ y e = 0) := by
      ext e; simp [hG'_sub]
    rw [hG'_filt, Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hy01 : y e = 0 ∨ y e = 1 := by have := hy_le1 e; omega
    rcases hy01 with hy0 | hy0 <;> simp [w', hy0]
  have htf := sumDecompMin_graphCut_eq_totalEdgeWeight_of_cliqueFree_three G'
    (deleteEdgesByCover_cliqueFree G hy_cov) hw'_nn
  have hmono := hconj V G w w' hw'_dom
  rw [hcut_eq, htf, htot_eq, hy_opt] at hmono
  exact ⟨hmono, sumDecompMin_graphCut_le_sub_fracTriPackingNum G hw⟩

/-- Integer-weight / unweighted specialization of the conditional triangle-cover sandwich. -/
theorem cutSumDecompMonotonicityConjecture_implies_intTriCover_sandwich
    (hconj : CutSumDecompMonotonicityConjecture.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) :
    G.totalEdgeWeight (fun e ↦ (w e : ℝ)) - (G.weightedTriCoverNum w : ℝ) ≤
        sumDecompMin Set.univ (graphCut G (fun e ↦ (w e : ℝ))) ∧
      sumDecompMin Set.univ (graphCut G (fun e ↦ (w e : ℝ))) ≤
        G.totalEdgeWeight (fun e ↦ (w e : ℝ)) -
          G.fracTriPackingNum (fun e ↦ (w e : ℝ)) := by
  have h := cutSumDecompMonotonicityConjecture_implies_triCover_sandwich hconj G
    (w := fun e ↦ (w e : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  rwa [G.weightedTriCoverNum_cast_eq_weightedRealTriCoverNum w]

end MonotonicityConjecture

/-! ### 2. Open Problem 2: Planar Graph Instances (Planar Triangulation `K₄`, `C₄`, `C₅`) -/

section PlanarGraphs

private lemma isCBoundedSumDecompOn_one_of_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {φ₁ φ₂ : Set V → ℝ}
    (hdec : IsSumDecompOn Set.univ (graphCut G (fun _ ↦ 1)) φ₁ φ₂)
    (heq : φ₁ Set.univ = supNormOn Set.univ (graphCut G (fun _ ↦ 1))) :
    IsCBoundedSumDecompOn Set.univ 1 (graphCut G (fun _ ↦ 1)) φ₁ φ₂ := by
  have h1 : supNormOn Set.univ φ₁ ≤ 1 * supNormOn Set.univ (graphCut G (fun _ ↦ 1)) := by
    rw [one_mul, ← heq]
    refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    rw [abs_of_nonneg (hdec.monotoneOn_fst.nonneg_of_empty_eq_zero (Set.mem_univ ∅)
      hdec.fst_empty (Set.mem_univ X))]
    exact hdec.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X)
  have h2_univ : φ₂ Set.univ = -φ₁ Set.univ := by
    have hU := hdec.apply (Set.mem_univ Set.univ)
    rw [graphCut_univ] at hU; linarith
  have h2 : supNormOn Set.univ φ₂ ≤ 1 * supNormOn Set.univ (graphCut G (fun _ ↦ 1)) := by
    rw [one_mul, ← heq]
    refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    rw [abs_of_nonpos (hdec.antitoneOn_snd.nonpos_of_empty_eq_zero (Set.mem_univ ∅)
      hdec.snd_empty (Set.mem_univ X)), neg_le]
    exact (h2_univ ▸ hdec.antitoneOn_snd (Set.mem_univ X) (Set.mem_univ Set.univ)
      (Set.subset_univ X))
  exact ⟨hdec, isBoundedOn_univ_of_finite _, isBoundedOn_univ_of_finite _, h1, h2⟩

/-- Explicit planar triangulation witness (`K₄`): there exists a simple planar triangulation `M`
with `Nontrivial M.D`, `‖d‖ = 4`, `‖d‖_+ = 4 = 2 * |E| / 3`, and a `1`-bounded monotonic
sum-decomposition of `d_1`. -/
theorem exists_planar_triangulation_cut_and_sumDecompMin :
    ∃ M : PaperLib.RibbonGraph.{0},
      Nontrivial M.D ∧ M.IsPlanar ∧ M.IsSimple ∧ M.IsTriangulation ∧
        supNormOn Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) = 4 ∧
        sumDecompMin Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) = 4 ∧
        ∃ φ₁ φ₂ : Set M.Vertex → ℝ,
          IsCBoundedSumDecompOn Set.univ 1 (graphCut M.toSimpleGraph (fun _ ↦ 1)) φ₁ φ₂ := by
  classical
  obtain ⟨M, hnt, hplan, hsimp, htri, -, hed, -, -, hpack, hbd⟩ :=
    PaperLib.RibbonGraph.exists_nontrivial_planar_triangulation_witness
  let G := M.toSimpleGraph
  refine ⟨M, hnt, hplan, hsimp, htri, ?_⟩
  have hcardE : #G.edgeFinset = 6 := by
    rw [hsimp.card_edgeFinset_toSimpleGraph, hed]
  have hsup : supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = 4 := by
    rw [supNormOn_graphCut_one_eq_bipartiteDensity_mul G, hbd, hcardE]; norm_num
  have htot : G.totalEdgeWeight (fun _ ↦ 1) = 6 := by
    rw [SimpleGraph.totalEdgeWeight_one, hcardE]; norm_num
  have hle_sup : sumDecompMin Set.univ (graphCut G (fun _ ↦ 1)) ≤ 4 := by
    have h := sumDecompMin_graphCut_le_sub_fracTriPackingNum G (w := fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one)
    rw [htot, hpack] at h; linarith
  obtain ⟨x, hx, hx_opt⟩ := G.exists_optimal_isFracTriPacking (w := fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one)
  let rem : Sym2 M.Vertex → ℝ := fun e ↦ 1 - ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T
  let z : Finset M.Vertex → ℝ := fun K ↦
    (if K.card = 3 then x K else 0) +
      if K.card = 2 then ∑ e ∈ G.edgeFinset with e.toFinset = K, rem e else 0
  have hcl3 : (cliqueFinset G).filter (·.card = 3) = G.cliqueFinset 3 := by
    ext K; simp only [Finset.mem_filter, mem_cliqueFinset_iff, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff]
    exact ⟨fun ⟨⟨_, hcl⟩, hc⟩ ↦ ⟨hcl, hc⟩,
      fun ⟨hcl, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hcl⟩, hc⟩⟩
  have hz0 : ∀ K ∈ cliqueFinset G, 0 ≤ z K := fun K hK ↦ by
    refine add_nonneg ?_ ?_
    · split_ifs with h3
      · exact hx.nonneg (SimpleGraph.mem_cliqueFinset_iff.mpr ⟨(mem_cliqueFinset_iff.mp hK).2, h3⟩)
      · exact le_rfl
    · split_ifs with h2
      · exact Finset.sum_nonneg fun e he ↦
          sub_nonneg.mpr (hx.sum_le (Finset.mem_filter.mp he).1)
      · exact le_rfl
  have hze : ∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = 1 := by
    intro e he
    have hcl_e : e.toFinset ∈ cliqueFinset G ∧ e.toFinset.card = 2 ∧ e ∈ e.toFinset.sym2 := by
      induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he; rw [Sym2.toFinset_mk_eq]
      exact ⟨mem_cliqueFinset_iff.mpr ⟨⟨u, Finset.mem_insert_self u {v}⟩, by
          simpa using SimpleGraph.isClique_pair.mpr fun _ ↦ hadj⟩,
        Finset.card_pair hadj.ne, Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_insert_self u {v},
          Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩⟩
    have h1 : (∑ K ∈ cliqueFinset G with e ∈ K.sym2, if K.card = 3 then x K else 0) =
        ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T := by
      rw [← Finset.sum_filter, Finset.filter_comm, hcl3]
    have h2 : (∑ K ∈ cliqueFinset G with e ∈ K.sym2,
          if K.card = 2 then ∑ e' ∈ G.edgeFinset with e'.toFinset = K, rem e' else 0) =
        rem e := by
      have hsingle : ∀ K ∈ (cliqueFinset G).filter (e ∈ ·.sym2), K ≠ e.toFinset →
          (if K.card = 2 then ∑ e' ∈ G.edgeFinset with e'.toFinset = K, rem e' else 0) = 0 := by
        intro K hK hne
        split_ifs with hc2
        · refine Finset.sum_eq_zero fun e' he' ↦ ?_
          have hK_mem : e ∈ K.sym2 := (Finset.mem_filter.mp hK).2
          have hsub : e.toFinset ⊆ K := by
            intro z hz; rw [Sym2.mem_toFinset] at hz; exact Finset.mem_sym2_iff.mp hK_mem z hz
          have hcard : e.toFinset.card = K.card := by rw [hcl_e.2.1, hc2]
          exact (hne (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm).elim
        · rfl
      rw [Finset.sum_eq_single_of_mem e.toFinset (Finset.mem_filter.mpr ⟨hcl_e.1, hcl_e.2.2⟩)
        hsingle, ite_eq_left_iff.mpr fun h ↦ (h hcl_e.2.1).elim]
      refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.mpr ⟨he, rfl⟩)
        fun e' he' hne ↦ False.elim (hne ?_)
      have he'eq := (Finset.mem_filter.mp he').2
      induction e using Sym2.ind with | _ a b =>
      induction e' using Sym2.ind with | _ c d =>
      have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he).ne
      have hcd : c ≠ d := (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he').1).ne
      simp only [Sym2.toFinset_mk_eq, Finset.ext_iff, Finset.mem_insert,
        Finset.mem_singleton] at he'eq
      rcases (he'eq c).mp (Or.inl rfl) with rfl | rfl <;>
        rcases (he'eq d).mp (Or.inr rfl) with rfl | rfl
      · exact (hcd rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hcd rfl).elim
    rw [Finset.sum_add_distrib, h1, h2]; dsimp [rem]; ring
  obtain ⟨φ₁, φ₂, hdec, hobj⟩ := exists_isSumDecompOn_graphCut_cliqueDecomp G hz0 hze
  have hobj_val : φ₁ Set.univ = 4 := by
    have hdouble : ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T = 6 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      calc
        ∑ T ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset, (if e ∈ T.sym2 then x T else 0)
          = ∑ T ∈ G.cliqueFinset 3, 3 * x T := Finset.sum_congr rfl fun T hT ↦ by
            rw [← Finset.sum_filter, Finset.sum_const,
              G.card_filter_edgeFinset_mem_sym2_eq_three hT, nsmul_eq_mul]; simp [mul_comm]
        _ = 3 * ∑ T ∈ G.cliqueFinset 3, x T := by rw [← Finset.mul_sum]
        _ = 3 * 2 := by rw [← SimpleGraph.triPackingTotal_def, hx_opt, hpack]
        _ = 6 := by norm_num
    have hcard2_lift : ∑ K ∈ cliqueFinset G with K.card = 2,
          ∑ e ∈ G.edgeFinset with e.toFinset = K, rem e = ∑ e ∈ G.edgeFinset, rem e := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ h1 p₂ h2 heq ↦ ?_)
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)
      · exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
      · obtain ⟨K₁, e₁⟩ := p₁; obtain ⟨K₂, e₂⟩ := p₂; dsimp only at heq; subst heq
        have h1' := Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2
        have h2' := Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2
        cases h1'.2.symm.trans h2'.2; rfl
      · induction e using Sym2.ind with | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hK : ({u, v} : Finset M.Vertex) ∈ cliqueFinset G :=
          mem_cliqueFinset_iff.mpr ⟨⟨u, Finset.mem_insert_self u {v}⟩, by
            simpa using SimpleGraph.isClique_pair.mpr fun _ ↦ hadj⟩
        refine ⟨⟨{u, v}, s(u, v)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨hK, Finset.card_pair hadj.ne⟩, Finset.mem_filter.mpr
          ⟨he, Sym2.toFinset_mk_eq⟩⟩, rfl⟩
    have h1 : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * (if K.card = 3 then x K else 0) =
        4 := by
      have heq : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * (if K.card = 3 then x K else 0) =
          ∑ K ∈ cliqueFinset G, if K.card = 3 then cliqueDecompUpperObj K * x K else 0 :=
        Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> ring
      rw [heq, ← Finset.sum_filter, hcl3]
      calc
        ∑ T ∈ G.cliqueFinset 3, cliqueDecompUpperObj T * x T
          = ∑ T ∈ G.cliqueFinset 3, 2 * x T := Finset.sum_congr rfl fun T hT ↦ by
            simp [cliqueDecompUpperObj_def, (SimpleGraph.mem_cliqueFinset_iff.mp hT).2]
        _ = 2 * G.triPackingTotal x := by rw [← Finset.mul_sum, SimpleGraph.triPackingTotal_def]
        _ = 4 := by rw [hx_opt, hpack]; norm_num
    have h2 : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K *
          (if K.card = 2 then ∑ e ∈ G.edgeFinset with e.toFinset = K, rem e else 0) = 0 := by
      have heq : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K *
            (if K.card = 2 then ∑ e ∈ G.edgeFinset with e.toFinset = K, rem e else 0) =
          ∑ K ∈ cliqueFinset G, if K.card = 2 then
            ∑ e ∈ G.edgeFinset with e.toFinset = K, rem e else 0 :=
        Finset.sum_congr rfl fun K _ ↦ by
          by_cases hc2 : K.card = 2 <;> simp [hc2, cliqueDecompUpperObj_def]
      rw [heq, ← Finset.sum_filter, hcard2_lift]
      simp_rw [rem, Finset.sum_sub_distrib, hdouble, Finset.sum_const, hcardE, nsmul_eq_mul]
      norm_num
    rw [hobj]; simp_rw [z, mul_add, Finset.sum_add_distrib]; rw [h1, h2, add_zero]
  have hcbd := isCBoundedSumDecompOn_one_of_eq G hdec (hobj_val.trans hsup.symm)
  have hge : 4 ≤ sumDecompMin Set.univ (graphCut G (fun _ ↦ 1)) := by
    rw [← hsup]
    exact le_sumDecompMin_of_forall ⟨φ₁, φ₂, hdec⟩ fun ψ₁ ψ₂ hψ ↦
      (supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ by
        rw [abs_of_nonneg (by
          rw [graphCut_apply]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
        exact (hψ.le_fst (Set.mem_univ ∅) (Set.mem_univ X)).trans
          (hψ.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X)))
  exact ⟨hsup, le_antisymm hle_sup hge, ⟨φ₁, φ₂, hcbd⟩⟩

/-- Concrete non-triangulation planar bipartite witness `C₄`: `‖d‖ = ‖d‖_+ = 4`. -/
theorem cycleGraph_four_cut_and_sumDecompMin :
    let G := SimpleGraph.cycleGraph 4
    G.CliqueFree 3 ∧
      supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = 4 ∧
      sumDecompMin Set.univ (graphCut G (fun _ ↦ 1)) = 4 ∧
      ∃ φ₁ φ₂ : Set (Fin 4) → ℝ,
        IsCBoundedSumDecompOn Set.univ 1 (graphCut G (fun _ ↦ 1)) φ₁ φ₂ := by
  dsimp only
  let G := SimpleGraph.cycleGraph 4
  have hcf : G.CliqueFree 3 := by
    intro T hT
    revert T hT
    decide
  have hcard : #G.edgeFinset = 4 := by decide
  have htot : G.totalEdgeWeight (fun _ ↦ 1) = 4 := by
    rw [SimpleGraph.totalEdgeWeight_one, hcard]; norm_num
  have hsum := sumDecompMin_graphCut_eq_totalEdgeWeight_of_cliqueFree_three G hcf
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  rw [htot] at hsum
  have hcut02 : graphCut G (fun _ ↦ 1) ({0, 2} : Set (Fin 4)) = 4 := by
    have hedges : ∀ e ∈ G.edgeFinset,
        e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) := by decide
    have hcut_e : ∀ e ∈ G.edgeFinset, isCutEdge ({0, 2} : Set (Fin 4)) e := by
      intro e he
      rcases hedges e he with rfl | rfl | rfl | rfl <;>
        simp [isCutEdge_mk_iff]
    rw [graphCut_apply]
    convert (by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num :
      (∑ _e ∈ G.edgeFinset, (1 : ℝ)) = 4) using 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    split_ifs with hc
    · rfl
    · exact (hc (hcut_e e he)).elim
  have hsup : supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = 4 := by
    refine le_antisymm (supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_) ?_
    · rw [abs_of_nonneg (by
        rw [graphCut_apply]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
      have hm := isSumDecompOn_graphCut G (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      exact ((hm.le_fst (Set.mem_univ ∅) (Set.mem_univ X)).trans
        (hm.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X))).trans_eq
        (by rw [graphIncident_univ, htot])
    · exact hcut02 ▸ (le_abs_self _).trans
        (abs_le_supNormOn (isBoundedOn_univ_of_finite _) (Set.mem_univ ({0, 2} : Set (Fin 4))))
  have hcbd := isCBoundedSumDecompOn_one_of_eq G
    (isSumDecompOn_graphCut G (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one))
    (by rw [graphIncident_univ, htot, hsup])
  exact ⟨hcf, hsup, hsum, _, _, hcbd⟩

/-- Concrete triangle-free planar non-bipartite witness `C₅`: `b(C₅) = 4/5`, `‖d‖ = 4`,
`‖d‖_+ = 5`, admitting a `(5/4)`-bounded monotonic sum-decomposition. -/
theorem cycleGraph_five_cut_and_sumDecompMin :
    let G := SimpleGraph.cycleGraph 5
    G.CliqueFree 3 ∧
      G.bipartiteDensity = 4 / 5 ∧
      supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = 4 ∧
      sumDecompMin Set.univ (graphCut G (fun _ ↦ 1)) = 5 ∧
      ∃ φ₁ φ₂ : Set (Fin 5) → ℝ,
        IsCBoundedSumDecompOn Set.univ (5 / 4) (graphCut G (fun _ ↦ 1)) φ₁ φ₂ := by
  classical
  dsimp only
  let G := SimpleGraph.cycleGraph 5
  have hcf := SimpleGraph.cycleGraph5_cliqueFree3
  have hbd := SimpleGraph.bipartiteDensity_cycleGraph_five
  have hcard : #G.edgeFinset = 5 := by decide
  have htot : G.totalEdgeWeight (fun _ ↦ 1) = 5 := by
    rw [SimpleGraph.totalEdgeWeight_one, hcard]; norm_num
  have hsup : supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = 4 := by
    rw [supNormOn_graphCut_one_eq_bipartiteDensity_mul G, hbd, hcard]; norm_num
  have hsum := sumDecompMin_graphCut_eq_totalEdgeWeight_of_cliqueFree_three G hcf
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  rw [htot] at hsum
  have hcbd := isCBoundedSumDecompOn_inv_bipartiteDensity G
    (by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]; decide)
  rw [hbd, show (1 : ℝ) / (4 / 5 : ℝ) = 5 / 4 by norm_num] at hcbd
  exact ⟨hcf, hbd, hsup, hsum, _, _, hcbd⟩

end PlanarGraphs

/-! ### 3. Open Problem 3: Bounded Variation and Differences of Bounded Submodular Functions -/

section BoundedVariationDiffSubmodular

/-- Every increasing real-valued set function on a set algebra `(J, ℬ)` is bounded on `ℬ`. -/
theorem isBoundedOn_of_monotoneOn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {f : Set J → ℝ} (hf : MonotoneOn f ℬ) : IsBoundedOn ℬ f := by
  refine ⟨max |f ∅| |f Set.univ|, fun X hX ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hf hℬ.empty_mem hX (Set.empty_subset X)
    linarith [neg_abs_le (f ∅), le_max_left |f ∅| |f Set.univ|]
  · have h2 := hf hX hℬ.univ_mem (Set.subset_univ X)
    linarith [le_abs_self (f Set.univ), le_max_right |f ∅| |f Set.univ|]

/-- Every difference `f₁ - f₂` of two increasing set functions on `ℬ` is bounded on `ℬ`. -/
theorem isBoundedOn_sub_of_monotoneOn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {f₁ f₂ : Set J → ℝ} (hf₁ : MonotoneOn f₁ ℬ) (hf₂ : MonotoneOn f₂ ℬ) :
    IsBoundedOn ℬ (f₁ - f₂) :=
  (isBoundedOn_of_monotoneOn hℬ hf₁).sub (isBoundedOn_of_monotoneOn hℬ hf₂)

/-- **Open Problem 3 (`sec:open`, line 1114)**: whether every set function `f₁ - f₂` of bounded
variation on a set algebra `(J, ℬ)` can be written as the difference `ψ₁ - ψ₂` of two bounded
submodular set functions on `ℬ`. -/
def BoundedVariationDiffSubmodularConjecture : Prop :=
  ∀ (J : Type u) (ℬ : Set (Set J)), IsSetAlgebra ℬ →
    ∀ (f₁ f₂ : Set J → ℝ), MonotoneOn f₁ ℬ → MonotoneOn f₂ ℬ →
      ∃ ψ₁ ψ₂ : Set J → ℝ,
        IsSubmodularOn ℬ ψ₁ ∧ IsSubmodularOn ℬ ψ₂ ∧
          IsBoundedOn ℬ ψ₁ ∧ IsBoundedOn ℬ ψ₂ ∧
          ∀ X ∈ ℬ, f₁ X - f₂ X = ψ₁ X - ψ₂ X

/-- Definitional unfolding of `BoundedVariationDiffSubmodularConjecture`. -/
theorem boundedVariationDiffSubmodularConjecture_def :
    BoundedVariationDiffSubmodularConjecture.{u} =
      (∀ (J : Type u) (ℬ : Set (Set J)), IsSetAlgebra ℬ →
        ∀ (f₁ f₂ : Set J → ℝ), MonotoneOn f₁ ℬ → MonotoneOn f₂ ℬ →
          ∃ ψ₁ ψ₂ : Set J → ℝ,
            IsSubmodularOn ℬ ψ₁ ∧ IsSubmodularOn ℬ ψ₂ ∧
              IsBoundedOn ℬ ψ₁ ∧ IsBoundedOn ℬ ψ₂ ∧
              ∀ X ∈ ℬ, f₁ X - f₂ X = ψ₁ X - ψ₂ X) := by
  rfl

/-- Logical equivalence unfolding of `BoundedVariationDiffSubmodularConjecture`. -/
@[simp] theorem boundedVariationDiffSubmodularConjecture_iff :
    BoundedVariationDiffSubmodularConjecture.{u} ↔
      ∀ (J : Type u) (ℬ : Set (Set J)), IsSetAlgebra ℬ →
        ∀ (f₁ f₂ : Set J → ℝ), MonotoneOn f₁ ℬ → MonotoneOn f₂ ℬ →
          ∃ ψ₁ ψ₂ : Set J → ℝ,
            IsSubmodularOn ℬ ψ₁ ∧ IsSubmodularOn ℬ ψ₂ ∧
              IsBoundedOn ℬ ψ₁ ∧ IsBoundedOn ℬ ψ₂ ∧
              ∀ X ∈ ℬ, f₁ X - f₂ X = ψ₁ X - ψ₂ X := by
  rfl

/-- Contrast with the finite case (Theorem 4.18): on a finite ground set `J`, any difference
`f₁ - f₂` (indeed any set function vanishing at `∅`, or up to constant shift) is a difference of
two $\infty$-alternating (hence increasing, bounded, and submodular) set functions on `Set.univ`. -/
theorem boundedVariationDiffSubmodular_of_finite {J : Type*} [Finite J] {f₁ f₂ : Set J → ℝ}
    (h0 : f₁ ∅ = f₂ ∅) :
    ∃ ψ₁ ψ₂ : Set J → ℝ,
      IsInfAlternatingOn Set.univ ψ₁ ∧ IsInfAlternatingOn Set.univ ψ₂ ∧
        IsSubmodularOn Set.univ ψ₁ ∧ IsSubmodularOn Set.univ ψ₂ ∧
        IsBoundedOn Set.univ ψ₁ ∧ IsBoundedOn Set.univ ψ₂ ∧
        ∀ X : Set J, f₁ X - f₂ X = ψ₁ X - ψ₂ X := by
  obtain ⟨ψ₁, ψ₂, h1, h2, hdiff, -⟩ :=
    exists_isInfAlternatingOn_diff_eq (J := J) (φ := f₁ - f₂) (sub_eq_zero.mpr h0)
  exact ⟨ψ₁, ψ₂, h1, h2, h1.isSubmodularOn isSetAlgebra_univ, h2.isSubmodularOn isSetAlgebra_univ,
    isBoundedOn_univ_of_finite ψ₁, isBoundedOn_univ_of_finite ψ₂, hdiff⟩

end BoundedVariationDiffSubmodular

/-! ### 4. Section 7.1 Bounded-Cut Upper Bound and Joint Intended-Domain Witnesses -/

section JointWitnesses

/-- Every unweighted graph cut satisfies `d_1(X) ≤ |E|` (`‖d_1‖ ≤ |E|`), confirming that the
line-1003 bridge in `decomposition.tex` (`max d(X) > c |E|` for `c < 2`) is false for `1 ≤ c` and
stands for the intended inequality `c * ‖d_1‖ < |E|` proved in
`exists_cliqueFree_three_mul_supNormOn_graphCut_one_lt`. -/
theorem graphCut_one_le_card_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (X : Set V) :
    graphCut G (fun _ ↦ 1) X ≤ (#G.edgeFinset : ℝ) := by
  classical
  rw [graphCut_apply]
  calc
    ∑ e ∈ G.edgeFinset, (if isCutEdge X e then (1 : ℝ) else 0)
      ≤ ∑ _e ∈ G.edgeFinset, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (#G.edgeFinset : ℝ) := by simp

/-- No nonempty finite simple graph can satisfy `c * |E| < ‖d_1‖` when `1 ≤ c`. -/
theorem not_mul_card_edgeFinset_lt_supNormOn_graphCut_one {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {c : ℝ} (hc : 1 ≤ c) :
    ¬ c * (#G.edgeFinset : ℝ) < supNormOn Set.univ (graphCut G (fun _ ↦ 1)) := by
  have hsup : supNormOn Set.univ (graphCut G (fun _ ↦ 1)) ≤ (#G.edgeFinset : ℝ) := by
    refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    rw [abs_of_nonneg (by
      rw [graphCut_apply]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
    exact graphCut_one_le_card_edgeFinset G X
  nlinarith [show (0 : ℝ) ≤ (#G.edgeFinset : ℝ) by exact Nat.cast_nonneg _]

/-- Joint intended-domain non-vacuity witness suite across all main regimes of the paper:
1. Strongly bounded non-modular submodular function (`natTwoPlusOne`);
2. Weakly $\infty$-alternating non-monotone non-charge function (`natAltMinusChargeWitness`)
   decomposing as `φ - μ` with `φ` $\infty$-alternating and `μ` a nonnegative charge;
3. Triangle-free non-bipartite graph (`cycleGraph 5`, `b = 4/5`, `‖d‖ = 4`, `‖d‖_+ = 5`);
4. Planar triangulation (`M : PaperLib.RibbonGraph.{0}`, `Nontrivial`, `‖d‖ = ‖d‖_+ = 4 = 2|E|/3`,
   `1`-bounded).
-/
theorem joint_intended_domain_witnesses :
    (IsSubmodularOn Set.univ natTwoPlusOne ∧
        MonotoneOn natTwoPlusOne Set.univ ∧
        IsStronglyBoundedOn Set.univ natTwoPlusOne ∧
        ¬ IsModularOn Set.univ natTwoPlusOne) ∧
      (IsBoundedOn (Set.univ : Set (Set ℕ)) natAltMinusChargeWitness ∧
        ¬ MonotoneOn natAltMinusChargeWitness Set.univ ∧
        ∃ φ μ : Set ℕ → ℝ, IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧
          ∀ X : Set ℕ, natAltMinusChargeWitness X = φ X - μ X) ∧
      ((SimpleGraph.cycleGraph 5).CliqueFree 3 ∧
        (SimpleGraph.cycleGraph 5).bipartiteDensity = 4 / 5 ∧
        sumDecompMin Set.univ (graphCut (SimpleGraph.cycleGraph 5) (fun _ ↦ 1)) = 5) ∧
      (∃ M : PaperLib.RibbonGraph.{0},
        Nontrivial M.D ∧ M.IsPlanar ∧ M.IsSimple ∧ M.IsTriangulation ∧
          sumDecompMin Set.univ (graphCut M.toSimpleGraph (fun _ ↦ 1)) = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hsub, hmono, _, hsb, hnot, -⟩ := natTwoPlusOne_witness
    exact ⟨hsub, hmono, hsb, hnot⟩
  · obtain ⟨hbdd, hnm, _, _, _, φ, μ, hφ, hμ, hdec⟩ := natAltMinusChargeWitness_spec
    exact ⟨hbdd, hnm, φ, μ, hφ, hμ, fun X ↦ hdec X (Set.mem_univ X)⟩
  · obtain ⟨hcf, -, -, hsum, -⟩ := cycleGraph_five_cut_and_sumDecompMin
    exact ⟨hcf, SimpleGraph.bipartiteDensity_cycleGraph_five, hsum⟩
  · obtain ⟨M, hnt, hplan, hsimp, htri, -, hsum, -⟩ :=
      exists_planar_triangulation_cut_and_sumDecompMin
    exact ⟨M, hnt, hplan, hsimp, htri, hsum⟩

end JointWitnesses

end Papers.arxiv_2406_04728
