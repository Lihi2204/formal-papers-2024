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

public import PaperLib.Combinatorics.TrianglePacking.Fractional
public import PaperLib.Probability.Combinatorics.ExtremalGraph.BipartiteDensity
public import Papers.arxiv_2406_04728.AlternatingTheory
public import Papers.arxiv_2406_04728.CutFunctions

import Papers.arxiv_2406_04728.GeneralSubmodular

/-!
# Weighted Cut Functions: Greedy Max-Cut, Bipartite Density, and Triangle-Free Bounds

Formalization of Section 7 (`\label{sec:cut}`, lines 936–953) and Section 7.1
(`\label{sec:triangle_free}`, lines 954–1007) of *Monotonic Decompositions of Submodular Set
Functions* (`arXiv:2406.04728`) in `namespace Papers.«arxiv-2406.04728»`, under standard Lean
axioms: greedy max-cut termination and `w(E) / 2 ≤ ‖d_w‖`, explicit `2`-bounded sum- and
`4`-bounded diff-decompositions, the bipartite density ratio bridge
(`erdos_half_le_bipartiteDensity`) and Erdős's Proposition 7.1 (`\label{prop:erdos}`,
`prop_erdos_triangleFree_bipartiteDensity_le`),
`cliqueHypergraph G`, Lemma 7.2 (`\label{lem:clique}`) with its
alternating-sum and sign remark, Lemma 7.3 (`\label{lem:9}`), Theorem 7.4
(`\label{thm:triangle-free}`), and Corollary 7.5 (`exists_graphCut_no_cBoundedSumDecomp_of_lt_two`).

## Formalization notes

In Section 7.1 (line 1003 of `decomposition.tex`), the bridge from Proposition 7.1 (`prop:erdos`)
to Corollary 7.5 writes `max_{X ⊆ V} d(X) > c · |E|` for `c < 2`; since `d(X) ≤ |E|` in every
simple graph, the intended inequality is `c · max_{X ⊆ V} d(X) < |E|`, proved in
`exists_cliqueFree_three_mul_supNormOn_graphCut_one_lt` and used for Corollary 7.5.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Hypergraph

/-! ### 1. Greedy Max-Cut Local Search, `2`/`4`-Bounded Decompositions, and Ratio Bounds -/

section GreedyAndExplicitBounds

private lemma isCutEdge_symmDiff_singleton_iff {V : Type*} {v : V} {X : Set V}
    {a b : V} (hab : a ≠ b) :
    isCutEdge (symmDiff {v} X) s(a, b) ↔
      by classical exact if v ∈ s(a, b) then ¬ isCutEdge X s(a, b) else isCutEdge X s(a, b) := by
  classical
  have hmem (z : V) : z ∈ symmDiff {v} X ↔ (if z = v then z ∉ X else z ∈ X) := by
    by_cases hzv : z = v <;> simp [hzv, Set.mem_symmDiff]
  simp only [isCutEdge_mk_iff, hmem]
  rcases eq_or_ne v a with rfl | hva <;> rcases eq_or_ne v b with rfl | hvb
  · exact (hab rfl).elim
  · simp [Sym2.mem_iff, hvb.symm]; tauto
  · simp [Sym2.mem_iff, hva.symm]; tauto
  · simp [Sym2.mem_iff, hva, hvb, hva.symm, hvb.symm]

/-- Moving `v` across `(X, Xᶜ)` changes `graphCut G w` by same-side minus cut incident weight. -/
theorem graphCut_symmDiff_singleton_sub {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (X : Set V) (v : V) :
    graphCut G w (symmDiff {v} X) - graphCut G w X =
      (by classical exact ∑ e ∈ G.edgeFinset with v ∈ e ∧ ¬ isCutEdge X e, w e) -
      (by classical exact ∑ e ∈ G.edgeFinset with v ∈ e ∧ isCutEdge X e, w e) := by
  classical
  rw [graphCut_apply, graphCut_apply, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  rw [isCutEdge_symmDiff_singleton_iff (SimpleGraph.mem_edgeFinset.mp he).ne]
  by_cases hv : v ∈ s(a, b) <;> by_cases hcut : isCutEdge X s(a, b) <;> simp [hv, hcut]

/-- At a locally optimal cut `X`, incident cut weight ≥ incident same-side weight at every `v`. -/
theorem sum_own_le_sum_other_of_localMax {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) {X : Set V}
    (hopt : ∀ v : V, graphCut G w (symmDiff {v} X) ≤ graphCut G w X) (v : V) :
    ((by classical exact ∑ e ∈ G.edgeFinset with v ∈ e ∧ ¬ isCutEdge X e, w e) : ℝ) ≤
      (by classical exact ∑ e ∈ G.edgeFinset with v ∈ e ∧ isCutEdge X e, w e) := by
  have h := sub_nonpos.mpr (hopt v)
  rw [graphCut_symmDiff_singleton_sub, sub_nonpos] at h; exact h

/-- Sum of single-vertex flip gains: `∑ v, (d_w(X △ {v}) - d_w(X)) = 2 * w(E) - 4 * d_w(X)`. -/
theorem sum_graphCut_symmDiff_singleton_sub {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (X : Set V) :
    ∑ v : V, (graphCut G w (symmDiff {v} X) - graphCut G w X) =
      2 * G.totalEdgeWeight w - 4 * graphCut G w X := by
  classical
  simp_rw [graphCut_symmDiff_singleton_sub]; simp only [Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := G.edgeFinset)]
  have hsum_e (P : Sym2 V → Prop) [DecidablePred P] :
      ∑ e ∈ G.edgeFinset, ∑ v : V, (if v ∈ e ∧ P e then w e else 0) =
        2 * ∑ e ∈ G.edgeFinset, if P e then w e else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    by_cases hP : P s(a, b)
    · have h2 : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      simp only [hP, and_true, ↓reduceIte, ← Finset.sum_filter]
      rw [h2, Finset.sum_pair (SimpleGraph.mem_edgeFinset.mp he).ne]; ring
    · simp [hP]
  rw [hsum_e (fun e ↦ ¬ isCutEdge X e), hsum_e (isCutEdge X),
    SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset, graphCut_apply]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

/-- Any locally optimal cut `X` satisfies `w(E) ≤ 2 * d_w(X)`. -/
theorem totalEdgeWeight_le_two_mul_graphCut_of_localMax {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → ℝ) (X : Set V)
    (hopt : ∀ v : V, graphCut G w (symmDiff {v} X) ≤ graphCut G w X) :
    G.totalEdgeWeight w ≤ 2 * graphCut G w X := by
  linarith [Finset.sum_nonpos (s := Finset.univ) fun v _ ↦ sub_nonpos.mpr (hopt v),
    sum_graphCut_symmDiff_singleton_sub G w X]

/-- Greedy single-vertex flip search from `X₀` terminates at a locally optimal cut `X` with
`d_w(X₀) ≤ d_w(X)`. -/
theorem exists_localMax_graphCut_of_init {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (X₀ : Set V) :
    ∃ X : Set V, graphCut G w X₀ ≤ graphCut G w X ∧
      ∀ v : V, graphCut G w (symmDiff {v} X) ≤ graphCut G w X := by
  classical
  let above (Y : Finset V) : Finset (Finset V) :=
    Finset.univ.filter fun Z ↦ graphCut G w (Y : Set V) < graphCut G w (Z : Set V)
  have hrec : ∀ n : ℕ, ∀ Y : Finset V, (above Y).card = n →
      ∃ X : Finset V, graphCut G w (Y : Set V) ≤ graphCut G w (X : Set V) ∧
        ∀ v : V, graphCut G w (symmDiff {v} (X : Set V)) ≤ graphCut G w (X : Set V) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro Y hn
    by_cases hopt : ∀ v : V, graphCut G w (symmDiff {v} (Y : Set V)) ≤ graphCut G w (Y : Set V)
    · exact ⟨Y, le_rfl, hopt⟩
    · push Not at hopt; obtain ⟨v, hv⟩ := hopt
      have hlt : graphCut G w (Y : Set V) < graphCut G w ((symmDiff {v} Y : Finset V) : Set V) := by
        simpa [Finset.coe_symmDiff] using hv
      have hss : above (symmDiff {v} Y) ⊂ above Y := lt_iff_le_not_ge.mpr
        ⟨fun Z hZ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt.trans (Finset.mem_filter.mp hZ).2⟩,
         fun hsub ↦ lt_irrefl _ (Finset.mem_filter.mp
          (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))).2⟩
      obtain ⟨X, hXY', hoptX⟩ := ih _ (hn ▸ Finset.card_lt_card hss) (symmDiff {v} Y) rfl
      exact ⟨X, hlt.le.trans hXY', hoptX⟩
  obtain ⟨X, hle, hopt⟩ := hrec _ (Set.toFinite X₀).toFinset rfl
  exact ⟨(X : Set V), (Set.Finite.coe_toFinset (Set.toFinite X₀)) ▸ hle, hopt⟩

/-- Existence of a cut of weight at least `w(E) / 2`. -/
theorem exists_graphCut_ge_half_totalEdgeWeight {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ X : Set V, G.totalEdgeWeight w / 2 ≤ graphCut G w X := by
  obtain ⟨X, -, hopt⟩ := exists_localMax_graphCut_of_init G w ∅
  exact ⟨X, by linarith [totalEdgeWeight_le_two_mul_graphCut_of_localMax G w X hopt]⟩

/-- The maximum cut sup-norm satisfies `w(E) / 2 ≤ ‖d_w‖`. -/
theorem half_totalEdgeWeight_le_supNormOn_graphCut {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    G.totalEdgeWeight w / 2 ≤ supNormOn Set.univ (graphCut G w) := by
  obtain ⟨X, hX⟩ := exists_graphCut_ge_half_totalEdgeWeight G w
  exact hX.trans ((le_abs_self _).trans
    (abs_le_supNormOn (isBoundedOn_univ_of_finite (graphCut G w)) (Set.mem_univ X)))

private lemma maxCut_approx_core {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {c : ℝ}
    {φ₁ : Set V → ℝ} (hmono : MonotoneOn φ₁ Set.univ) (h0 : φ₁ ∅ = 0)
    (hbdd : IsBoundedOn Set.univ φ₁) (hle : ∀ X : Set V, graphCut G w X ≤ φ₁ X)
    (hc : supNormOn Set.univ φ₁ ≤ c * supNormOn Set.univ (graphCut G w)) :
    0 ≤ φ₁ Set.univ ∧ supNormOn Set.univ (graphCut G w) ≤ φ₁ Set.univ ∧
      φ₁ Set.univ ≤ c * supNormOn Set.univ (graphCut G w) := by
  classical
  have h1_nn := hmono.nonneg_of_empty_eq_zero (Set.mem_univ ∅) h0 (Set.mem_univ Set.univ)
  refine ⟨h1_nn, supNormOn_le_of_nonneg h1_nn fun X _ ↦ ?_,
    ((le_abs_self _).trans (abs_le_supNormOn hbdd (Set.mem_univ Set.univ))).trans hc⟩
  have hcut_nn : 0 ≤ graphCut G w X := by
    rw [graphCut_apply]; exact Finset.sum_nonneg fun e he ↦ by split_ifs; exacts [hw e he, le_rfl]
  rw [abs_of_nonneg hcut_nn]
  exact (hle X).trans (hmono (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X))

/-- A `c`-bounded monotonic sum-decomposition gives `‖d_w‖ ≤ φ₁(V) = |φ₂(V)| ≤ c ‖d_w‖`. -/
theorem maxCut_approx_of_isCBoundedSumDecompOn {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {c : ℝ}
    {φ₁ φ₂ : Set V → ℝ} (hcbd : IsCBoundedSumDecompOn Set.univ c (graphCut G w) φ₁ φ₂) :
    |φ₂ Set.univ| = φ₁ Set.univ ∧ supNormOn Set.univ (graphCut G w) ≤ φ₁ Set.univ ∧
      φ₁ Set.univ ≤ c * supNormOn Set.univ (graphCut G w) := by
  obtain ⟨h1_nn, h2, h3⟩ := maxCut_approx_core G hw hcbd.1.monotoneOn_fst hcbd.1.fst_empty
    hcbd.2.1 (fun X ↦ hcbd.1.le_fst (Set.mem_univ ∅) (Set.mem_univ X)) hcbd.2.2.2.1
  have huniv : φ₁ Set.univ + φ₂ Set.univ = 0 := by
    rw [← hcbd.1.apply (Set.mem_univ Set.univ), graphCut_univ]
  exact ⟨by rw [show φ₂ Set.univ = -φ₁ Set.univ by linarith, abs_neg, abs_of_nonneg h1_nn], h2, h3⟩

/-- A `c`-bounded monotonic diff-decomposition gives `‖d_w‖ ≤ φ₁(V) = |φ₂(V)| ≤ c ‖d_w‖`. -/
theorem maxCut_approx_of_isCBoundedDiffDecompOn {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {c : ℝ}
    {φ₁ φ₂ : Set V → ℝ} (hcbd : IsCBoundedDiffDecompOn Set.univ c (graphCut G w) φ₁ φ₂) :
    |φ₂ Set.univ| = φ₁ Set.univ ∧ supNormOn Set.univ (graphCut G w) ≤ φ₁ Set.univ ∧
      φ₁ Set.univ ≤ c * supNormOn Set.univ (graphCut G w) := by
  obtain ⟨h1_nn, h2, h3⟩ := maxCut_approx_core G hw hcbd.1.monotoneOn_fst hcbd.1.fst_empty
    hcbd.2.1 (fun X ↦ hcbd.1.le_fst (Set.mem_univ ∅) (Set.mem_univ X)) hcbd.2.2.2.1
  have huniv : φ₁ Set.univ - φ₂ Set.univ = 0 := by
    rw [← hcbd.1.apply (Set.mem_univ Set.univ), graphCut_univ]
  exact ⟨by rw [show φ₂ Set.univ = φ₁ Set.univ by linarith, abs_of_nonneg h1_nn], h2, h3⟩

/-- Monotonic sum-decomposition `d_w = e_w + (-i_w)` for nonnegative edge weights. -/
theorem isSumDecompOn_graphCut {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsSumDecompOn Set.univ (graphCut G w) (graphIncident G w) (-graphInduced G w) :=
  ⟨isSubmodularOn_graphIncident G hw,
    (isSubmodularOn_neg_iff Set.univ (graphInduced G w)).mpr (isSupermodularOn_graphInduced G hw),
    monotoneOn_graphIncident G hw,
    (antitoneOn_neg_iff (graphInduced G w) Set.univ).mpr (monotoneOn_graphInduced G hw),
    graphIncident_empty G w, by simp only [Pi.neg_apply, graphInduced_empty, neg_zero],
    fun X _ ↦ by simp only [Pi.neg_apply, graphCut_eq_incident_sub_induced, sub_eq_add_neg]⟩

/-- Monotonic diff-decomposition `d_w = 2 • e_w - (e_w + i_w)` for nonnegative edge weights. -/
theorem isDiffDecompOn_graphCut {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsDiffDecompOn Set.univ (graphCut G w) (2 • graphIncident G w)
      (graphIncident G w + graphInduced G w) := by
  have h2eq : (2 • graphIncident G w : Set V → ℝ) = (2 : ℝ) • graphIncident G w := by
    ext X; simp only [Pi.smul_apply, two_smul, smul_eq_mul]; ring
  have hchg := isNonnegChargeOn_graphIncident_add_graphInduced G hw
  refine ⟨h2eq ▸ (isSubmodularOn_graphIncident G hw).smul (by norm_num),
    hchg.isSubmodularOn isSetAlgebra_univ,
    h2eq ▸ monotoneOn_smul_of_nonneg (by norm_num) (monotoneOn_graphIncident G hw),
    hchg.monotoneOn isSetAlgebra_univ,
    by simp only [Pi.smul_apply, two_smul, graphIncident_empty, add_zero],
    hchg.isChargeOn.empty_eq_zero, fun X _ ↦ by
      simp only [Pi.smul_apply, Pi.add_apply, two_smul, graphCut_eq_incident_sub_induced]; ring⟩

private lemma supNormOn_le_of_monotoneOn {α : Type*} {f : Set α → ℝ} {M : ℝ}
    (hmono : MonotoneOn f Set.univ) (h0 : f ∅ = 0) (hle : f Set.univ ≤ M) :
    supNormOn Set.univ f ≤ M := by
  refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
  rw [abs_of_nonneg (hmono.nonneg_of_empty_eq_zero (Set.mem_univ ∅) h0 (Set.mem_univ X))]
  exact (hmono (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X)).trans hle

/-- If `w(E) ≤ c * ‖d_w‖`, then `e_w + (-i_w)` is a `c`-bounded monotonic sum-decomposition. -/
theorem isCBoundedSumDecompOn_of_totalEdgeWeight_le {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {c : ℝ}
    (hc : G.totalEdgeWeight w ≤ c * supNormOn Set.univ (graphCut G w)) :
    IsCBoundedSumDecompOn Set.univ c (graphCut G w) (graphIncident G w) (-graphInduced G w) :=
  ⟨isSumDecompOn_graphCut G hw, isBoundedOn_univ_of_finite _, isBoundedOn_univ_of_finite _,
    (supNormOn_le_of_monotoneOn (monotoneOn_graphIncident G hw) (graphIncident_empty G w)
      (graphIncident_univ G w).le).trans hc,
    by rw [supNormOn_neg]; exact (supNormOn_le_of_monotoneOn (monotoneOn_graphInduced G hw)
      (graphInduced_empty G w) (graphInduced_univ G w).le).trans hc⟩

/-- If `w(E) ≤ c * ‖d_w‖`, `2 • e_w - (e_w + i_w)` is `(2 * c)`-bounded monotonic diff-decomp. -/
theorem isCBoundedDiffDecompOn_of_totalEdgeWeight_le {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {c : ℝ}
    (hc : G.totalEdgeWeight w ≤ c * supNormOn Set.univ (graphCut G w)) :
    IsCBoundedDiffDecompOn Set.univ (2 * c) (graphCut G w) (2 • graphIncident G w)
      (graphIncident G w + graphInduced G w) := by
  have h2eq : (2 • graphIncident G w : Set V → ℝ) = (2 : ℝ) • graphIncident G w := by
    ext X; simp only [Pi.smul_apply, two_smul, smul_eq_mul]; ring
  have hinc := supNormOn_le_of_monotoneOn (monotoneOn_graphIncident G hw) (graphIncident_empty G w)
    (graphIncident_univ G w).le
  refine ⟨isDiffDecompOn_graphCut G hw, isBoundedOn_univ_of_finite _,
    isBoundedOn_univ_of_finite _, ?_, ?_⟩
  · rw [h2eq, supNormOn_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · linarith [supNormOn_add_le (isBoundedOn_univ_of_finite (graphIncident G w))
      (isBoundedOn_univ_of_finite (graphInduced G w)), supNormOn_le_of_monotoneOn
      (monotoneOn_graphInduced G hw) (graphInduced_empty G w) (graphInduced_univ G w).le]

/-- Explicit `2`-bounded monotonic sum-decomposition `d_w = e_w + (-i_w)`. -/
theorem isCBoundedSumDecompOn_two_graphCut {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsCBoundedSumDecompOn Set.univ 2 (graphCut G w) (graphIncident G w) (-graphInduced G w) :=
  isCBoundedSumDecompOn_of_totalEdgeWeight_le G hw
    (by linarith [half_totalEdgeWeight_le_supNormOn_graphCut G w])

/-- Explicit `4`-bounded monotonic diff-decomposition `d_w = 2 • e_w - (e_w + i_w)`. -/
theorem isCBoundedDiffDecompOn_four_graphCut {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsCBoundedDiffDecompOn Set.univ 4 (graphCut G w) (2 • graphIncident G w)
      (graphIncident G w + graphInduced G w) := by
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using isCBoundedDiffDecompOn_of_totalEdgeWeight_le G hw
    (c := 2) (by linarith [half_totalEdgeWeight_le_supNormOn_graphCut G w])

end GreedyAndExplicitBounds

/-! ### 2. Unweighted Bipartite Density Bridge and Erdős's 1967 Proposition (`prop:erdos`) -/

section BipartiteDensityBridge

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset :=
  G.coe_edgeFinset ▸ Set.ncard_coe_finset G.edgeFinset

/-- For unit weights, `‖d_1‖ = b(G) * G.edgeSet.ncard`. -/
theorem supNormOn_graphCut_one_eq_bipartiteDensity_mul_ncard {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] :
    supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = G.bipartiteDensity * (G.edgeSet.ncard : ℝ) := by
  by_cases h0 : G.edgeSet.ncard = 0
  · have hcut0 (X : Set V) : graphCut G (fun _ ↦ 1) X = 0 := by
      have hle : (G.between X Xᶜ).edgeSet.ncard ≤ G.edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono G.between_le) (Set.toFinite _)
      rw [graphCut_one_eq_between_ncard]; simp [Nat.le_zero.mp (h0 ▸ hle)]
    rw [(supNormOn_eq_zero_iff (isBoundedOn_univ_of_finite _)).mpr fun X _ ↦ hcut0 X,
      G.bipartiteDensity_eq_zero_of_ncard_eq_zero h0, h0, Nat.cast_zero, mul_zero]
  · have hpos : 0 < G.edgeSet.ncard := Nat.pos_of_ne_zero h0
    refine le_antisymm (supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_) ?_
    · rw [graphCut_one_eq_between_ncard, abs_of_nonneg (Nat.cast_nonneg _)]
      exact G.ncard_edgeSet_between_compl_le_bipartiteDensity_mul X
    · obtain ⟨S, hS⟩ := G.exists_ncard_edgeSet_between_compl_div_eq_bipartiteDensity hpos
      have hval : graphCut G (fun _ ↦ 1) S = G.bipartiteDensity * (G.edgeSet.ncard : ℝ) := by
        rw [graphCut_one_eq_between_ncard, ← hS, div_mul_cancel₀ _ (Nat.cast_pos.mpr hpos).ne']
      exact hval ▸ (le_abs_self _).trans
        (abs_le_supNormOn (isBoundedOn_univ_of_finite _) (Set.mem_univ S))

/-- For unit weights, `‖d_1‖ = b(G) * #G.edgeFinset`. -/
theorem supNormOn_graphCut_one_eq_bipartiteDensity_mul {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] :
    supNormOn Set.univ (graphCut G (fun _ ↦ 1)) = G.bipartiteDensity * (#G.edgeFinset : ℝ) := by
  rw [supNormOn_graphCut_one_eq_bipartiteDensity_mul_ncard, ncard_edgeSet_eq_card_edgeFinset]

private lemma totalEdgeWeight_one_le_inv_bipartiteDensity {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hG : 0 < G.edgeSet.ncard) :
    G.totalEdgeWeight (fun _ ↦ 1) ≤
      (1 / G.bipartiteDensity) * supNormOn Set.univ (graphCut G (fun _ ↦ 1)) := by
  have hb_pos : 0 < G.bipartiteDensity :=
    lt_of_lt_of_le (by norm_num) (G.half_le_bipartiteDensity hG)
  rw [SimpleGraph.totalEdgeWeight_one, supNormOn_graphCut_one_eq_bipartiteDensity_mul,
    one_div, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]

/-- If `0 < G.edgeSet.ncard`, `d_1` admits a `(1 / b(G))`-bounded monotonic sum-decomposition. -/
theorem isCBoundedSumDecompOn_inv_bipartiteDensity {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hG : 0 < G.edgeSet.ncard) :
    IsCBoundedSumDecompOn Set.univ (1 / G.bipartiteDensity) (graphCut G (fun _ ↦ 1))
      (graphIncident G (fun _ ↦ 1)) (-graphInduced G (fun _ ↦ 1)) :=
  isCBoundedSumDecompOn_of_totalEdgeWeight_le G (fun _ _ ↦ zero_le_one)
    (totalEdgeWeight_one_le_inv_bipartiteDensity G hG)

/-- If `0 < G.edgeSet.ncard`, `d_1` admits a `(2 / b(G))`-bounded monotonic diff-decomposition. -/
theorem isCBoundedDiffDecompOn_two_div_bipartiteDensity {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hG : 0 < G.edgeSet.ncard) :
    IsCBoundedDiffDecompOn Set.univ (2 / G.bipartiteDensity) (graphCut G (fun _ ↦ 1))
      (2 • graphIncident G (fun _ ↦ 1))
      (graphIncident G (fun _ ↦ 1) + graphInduced G (fun _ ↦ 1)) := by
  have h := isCBoundedDiffDecompOn_of_totalEdgeWeight_le G (fun _ _ ↦ zero_le_one)
    (totalEdgeWeight_one_le_inv_bipartiteDensity G hG)
  rwa [show 2 * (1 / G.bipartiteDensity) = 2 / G.bipartiteDensity by ring] at h

/-- Every finite graph with at least one edge satisfies `1 / 2 ≤ b(G)`. -/
theorem erdos_half_le_bipartiteDensity {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : 0 < G.edgeSet.ncard) : 1 / 2 ≤ G.bipartiteDensity :=
  SimpleGraph.half_le_bipartiteDensity hG

/-- For `ε > 0`, there exist `n : ℕ` and a triangle-free `G : SimpleGraph (Fin n)` with
`0 < G.edgeSet.ncard` and `b(G) ≤ 1 / 2 + ε`. -/
theorem prop_erdos_triangleFree_bipartiteDensity_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < G.edgeSet.ncard ∧ G.CliqueFree 3 ∧ G.bipartiteDensity ≤ 1 / 2 + ε :=
  SimpleGraph.exists_cliqueFree_three_bipartiteDensity_le hε

private lemma exists_cliqueFree_three_bipartiteDensity_lt {c : ℝ} (hc : c < 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < G.edgeSet.ncard ∧ G.CliqueFree 3 ∧
      c * (G.bipartiteDensity * (G.edgeSet.ncard : ℝ)) < (G.edgeSet.ncard : ℝ) := by
  by_cases hc0 : 0 < c
  · have hlt : 1 / 2 < 1 / c := one_div_lt_one_div_of_lt hc0 hc
    obtain ⟨n, G, hpos, hcf, hb⟩ :=
      prop_erdos_triangleFree_bipartiteDensity_le (by linarith : 0 < (1 / c - 1 / 2) / 2)
    have hbd : G.bipartiteDensity < 1 / c := hb.trans_lt (by linarith)
    exact ⟨n, G, hpos, hcf, (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hbd
      (Nat.cast_pos.mpr hpos)) hc0).trans_eq (by field_simp [hc0.ne'])⟩
  · obtain ⟨n, G, hpos, hcf, _⟩ := prop_erdos_triangleFree_bipartiteDensity_le one_pos
    exact ⟨n, G, hpos, hcf, (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc0)
      (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (erdos_half_le_bipartiteDensity hpos))
        (Nat.cast_nonneg _))).trans_lt (Nat.cast_pos.mpr hpos)⟩

/-- For every `c < 2`, there exist `n : ℕ` and a triangle-free `G : SimpleGraph (Fin n)` with
at least one edge and `c * ‖d_1‖ < #G.edgeFinset`. -/
theorem exists_cliqueFree_three_mul_supNormOn_graphCut_one_lt {c : ℝ} (hc : c < 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      0 < #G.edgeFinset ∧ G.CliqueFree 3 ∧
        c * supNormOn Set.univ (graphCut G (fun _ ↦ 1)) < (#G.edgeFinset : ℝ) := by
  classical
  obtain ⟨n, G, hpos, hcf, hlt⟩ := exists_cliqueFree_three_bipartiteDensity_lt hc
  exact ⟨n, G, Classical.decRel G.Adj, by rwa [← ncard_edgeSet_eq_card_edgeFinset], hcf, by
    rwa [supNormOn_graphCut_one_eq_bipartiteDensity_mul_ncard, ← ncard_edgeSet_eq_card_edgeFinset]⟩

end BipartiteDensityBridge

/-! ### 3. Section 7.1: Clique Hypergraph, Lemmas 7.2–7.3, Theorem 7.4, and Corollary 7.5 -/

section TriangleFree

/-- The clique hypergraph `H = (V, 𝒦)` of `G` with vertex set `Set.univ` and nonempty finite
clique hyperedges. -/
def cliqueHypergraph {V : Type*} (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {K : Set V | K.Finite ∧ K.Nonempty ∧ G.IsClique K}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `cliqueHypergraph G` is `Set.univ`. -/
@[simp] theorem cliqueHypergraph_vertexSet {V : Type*} (G : SimpleGraph V) :
    V(cliqueHypergraph G) = Set.univ := by rfl

/-- Definitional unfolding of `E(cliqueHypergraph G)`. -/
theorem cliqueHypergraph_edgeSet {V : Type*} (G : SimpleGraph V) :
    E(cliqueHypergraph G) = {K : Set V | K.Finite ∧ K.Nonempty ∧ G.IsClique K} := by rfl

/-- Membership characterization for `E(cliqueHypergraph G)`. -/
@[simp, grind =] theorem mem_cliqueHypergraph_edgeSet_iff {V : Type*} {G : SimpleGraph V}
    {K : Set V} : K ∈ E(cliqueHypergraph G) ↔ K.Finite ∧ K.Nonempty ∧ G.IsClique K := by rfl

/-- Every hyperedge of `cliqueHypergraph G` is nonempty. -/
theorem hasNonemptyEdges_cliqueHypergraph {V : Type*} (G : SimpleGraph V) :
    (cliqueHypergraph G).HasNonemptyEdges := fun _ hK ↦ hK.2.1

/-- On a finite vertex type, `E(cliqueHypergraph G)` is finite. -/
theorem finite_edgeSet_cliqueHypergraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    E(cliqueHypergraph G).Finite :=
  (cliqueHypergraph G).finite_edgeSet_of_finite_vertexSet Set.finite_univ

/-- Every vertex singleton `{v}` belongs to `E(cliqueHypergraph G)`. -/
theorem singleton_mem_cliqueHypergraph_edgeSet {V : Type*} (G : SimpleGraph V) (v : V) :
    ({v} : Set V) ∈ E(cliqueHypergraph G) :=
  ⟨Set.finite_singleton v, Set.singleton_nonempty v, G.isClique_singleton v⟩

/-- Every pair `{u, v}` of adjacent vertices belongs to `E(cliqueHypergraph G)`. -/
theorem pair_mem_cliqueHypergraph_edgeSet {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : ({u, v} : Set V) ∈ E(cliqueHypergraph G) :=
  ⟨Set.toFinite _, Set.insert_nonempty u {v}, SimpleGraph.isClique_pair.mpr fun _ ↦ huv⟩

private lemma finsum_mem_subset_cliqueEdgeSet {V : Type*} [Finite V] (G : SimpleGraph V)
    {S : Set (Set V)} [DecidablePred (· ∈ S)] (hS : S ⊆ E(cliqueHypergraph G))
    (w' : Set V → ℝ) :
    (∑ᶠ F ∈ S, w' F) =
      ∑ F ∈ (finite_edgeSet_cliqueHypergraph G).toFinset, if F ∈ S then w' F else 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ ((finite_edgeSet_cliqueHypergraph G).subset hS),
    ← Finset.sum_filter]
  refine Finset.sum_congr (by
    ext F; simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun hF ↦ ⟨hS hF, hF⟩, fun hF ↦ hF.2⟩) (fun _ _ ↦ rfl)

private noncomputable def cliqueWeightFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ₁ : Set V → ℝ) (S : Finset V) : ℝ :=
  if S.Nonempty ∧ G.IsClique (S : Set V) then
    φ₁ (S : Set V) -
      ∑ F ∈ (Finset.univ.filter fun F : Finset V ↦
        F.Nonempty ∧ G.IsClique (F : Set V) ∧ F ⊂ S).attach,
        cliqueWeightFinset G φ₁ F.1
  else 0
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.mem_filter.mp F.2).2.2.2

private lemma sdiff_singleton_union_inter {V : Type*} (X : Set V) {u v : V} (huv : u ≠ v) :
    (X \ {u}) ∪ (X \ {v}) = X ∧ (X \ {u}) ∩ (X \ {v}) = X \ {u, v} := by
  classical
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ by simp; tauto⟩
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ if hxu : x = u then
    Or.inr ⟨hx, fun hxv ↦ huv (hxu ▸ hxv)⟩ else Or.inl ⟨hx, hxu⟩⟩

private lemma isCutEdge_sdiff_of_not_mem {V : Type*} (Z : Set V) {u a b : V}
    (hu : u ∉ s(a, b)) : isCutEdge (Z \ {u}) s(a, b) ↔ isCutEdge Z s(a, b) := by
  simp [isCutEdge_mk_iff, show a ∈ Z \ {u} ↔ a ∈ Z from ⟨And.left, fun h ↦ ⟨h, fun e ↦
    hu (e ▸ Sym2.mem_mk_left a b)⟩⟩, show b ∈ Z \ {u} ↔ b ∈ Z from ⟨And.left, fun h ↦ ⟨h, fun e ↦
    hu (e ▸ Sym2.mem_mk_right a b)⟩⟩]

private lemma isModularPair_graphCut_of_not_adj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) {X : Set V} {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    IsModularPair (graphCut G w) (X \ {u}) (X \ {v}) := by
  classical
  obtain ⟨hU, hI⟩ := sdiff_singleton_union_inter X huv
  rw [isModularPair_iff, hU, hI, graphCut_apply, graphCut_apply, graphCut_apply, graphCut_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hnot_both : u ∉ s(a, b) ∨ v ∉ s(a, b) := by
    by_contra! hb
    rcases Sym2.mem_iff.mp hb.1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hb.2 with h1 | h2
    exacts [huv h1.symm, hnadj (h2 ▸ SimpleGraph.mem_edgeFinset.mp he),
      hnadj (h1 ▸ (SimpleGraph.mem_edgeFinset.mp he).symm), huv h2.symm]
  rcases hnot_both with hu_not | hv_not
  · simp [isCutEdge_sdiff_of_not_mem X hu_not,
      show X \ {u, v} = (X \ {v}) \ {u} by ext z; simp; tauto,
      isCutEdge_sdiff_of_not_mem (X \ {v}) hu_not]
  · simp [isCutEdge_sdiff_of_not_mem X hv_not,
      show X \ {u, v} = (X \ {u}) \ {v} by ext z; simp; tauto,
      isCutEdge_sdiff_of_not_mem (X \ {u}) hv_not]; ring

private lemma isModularPair_hypergraphInduced_clique_of_not_adj {V : Type*} (G : SimpleGraph V)
    [Finite V] (w' : Set V → ℝ) {X : Set V} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    IsModularPair (hypergraphInduced (cliqueHypergraph G) w') (X \ {u}) (X \ {v}) := by
  classical
  obtain ⟨hU, hI⟩ := sdiff_singleton_union_inter X huv
  rw [isModularPair_iff, hU, hI]; simp only [hypergraphInduced_apply,
    finsum_mem_subset_cliqueEdgeSet G (hypergraphIndEdges_subset_edgeSet _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFE := (finite_edgeSet_cliqueHypergraph G).mem_toFinset.mp hF
  have hnot_both : u ∉ F ∨ v ∉ F := by by_contra! hb; exact hnadj (hFE.2.2 hb.1 hb.2 huv)
  have hs : ∀ (Z : Set V) {z : V}, z ∉ F → (F ⊆ Z \ {z} ↔ F ⊆ Z) := fun Z z hz ↦
    ⟨fun h ↦ h.trans Set.sdiff_subset, fun h x hx ↦ ⟨h hx, fun e ↦ hz (e ▸ hx)⟩⟩
  simp only [mem_hypergraphIndEdges_iff, hFE, true_and]
  rcases hnot_both with hu_not | hv_not
  · simp [hs X hu_not, show X \ {u, v} = (X \ {v}) \ {u} by ext z; simp; tauto,
      hs (X \ {v}) hu_not]
  · simp [hs X hv_not, show X \ {u, v} = (X \ {u}) \ {v} by ext z; simp; tauto,
      hs (X \ {u}) hv_not]; ring

/-- For any monotonic sum-decomposition `d_w = φ₁ + φ₂`, there exists `w'` supported on
`E(cliqueHypergraph G)` satisfying `φ₁ = i_{cliqueHypergraph G, w'}` and the Möbius inversion
recursion over proper sub-cliques. -/
theorem exists_cliqueWeight_hypergraphInduced_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {φ₁ φ₂ : Set V → ℝ}
    (hdec : IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂) :
    ∃ w' : Set V → ℝ,
      (∀ K : Set V, K ∉ E(cliqueHypergraph G) → w' K = 0) ∧
      (∀ X : Set V, φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X) ∧
      (∀ K ∈ E(cliqueHypergraph G), w' K =
        φ₁ K - ∑ᶠ F ∈ {F ∈ E(cliqueHypergraph G) | F ⊂ K}, w' F) := by
  classical
  let w' : Set V → ℝ := fun K ↦ cliqueWeightFinset G φ₁ (Set.toFinite K).toFinset
  have hw'_coe (S : Finset V) : w' (S : Set V) = cliqueWeightFinset G φ₁ S := by
    dsimp only [w']; rw [show (Set.toFinite (S : Set V)).toFinset = S by ext x; simp]
  have hw'_zero (K : Set V) (hK : K ∉ E(cliqueHypergraph G)) : w' K = 0 := by
    dsimp only [w']; rw [cliqueWeightFinset, ite_eq_right_iff]; rintro ⟨⟨x, hx⟩, hcl⟩
    exact False.elim (hK ⟨Set.toFinite K, ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩,
      by simpa [Set.Finite.coe_toFinset] using hcl⟩)
  have hw'_rec : ∀ K ∈ E(cliqueHypergraph G),
      w' K = φ₁ K - ∑ᶠ F ∈ {F ∈ E(cliqueHypergraph G) | F ⊂ K}, w' F := by
    intro K hK; let S : Finset V := (Set.toFinite K).toFinset
    have hSK : (S : Set V) = K := Set.Finite.coe_toFinset _
    have hsum_eq : ∑ᶠ F ∈ {F ∈ E(cliqueHypergraph G) | F ⊂ K}, w' F =
        ∑ F ∈ Finset.univ.filter (fun F : Finset V ↦
          F.Nonempty ∧ G.IsClique (F : Set V) ∧ F ⊂ S), cliqueWeightFinset G φ₁ F := by
      rw [finsum_mem_subset_cliqueEdgeSet G (S := {F ∈ E(cliqueHypergraph G) | F ⊂ K})
          (fun _ h ↦ h.1), ← Finset.sum_filter (s := (finite_edgeSet_cliqueHypergraph G).toFinset)]
      refine Finset.sum_bij (fun F _ ↦ (Set.toFinite F).toFinset) (fun F hF ↦ ?_)
        (fun F₁ _ F₂ _ heq ↦ by rw [← Set.Finite.coe_toFinset (Set.toFinite F₁),
          ← Set.Finite.coe_toFinset (Set.toFinite F₂), heq]) (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hFE, hFss⟩ := (Finset.mem_filter.mp hF).2
        have hF_coe : ((Set.toFinite F).toFinset : Set V) = F := Set.Finite.coe_toFinset _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hFE.2.1.some, (Set.Finite.mem_toFinset _).mpr hFE.2.1.some_mem⟩,
          by simpa [hF_coe] using hFE.2.2,
          Finset.coe_ssubset.mp (by simpa [hF_coe, hSK] using hFss)⟩
      · obtain ⟨⟨x, hx⟩, hFcl, hFss⟩ := (Finset.mem_filter.mp hF).2
        have hFE : (F : Set V) ∈ E(cliqueHypergraph G) := ⟨Set.toFinite _, ⟨x, hx⟩, hFcl⟩
        exact ⟨(F : Set V), Finset.mem_filter.mpr
          ⟨(finite_edgeSet_cliqueHypergraph G).mem_toFinset.mpr hFE, hFE,
            hSK ▸ Finset.coe_ssubset.mpr hFss⟩, by ext z; simp⟩
    have hSne : S.Nonempty := ⟨hK.2.1.some, (Set.Finite.mem_toFinset _).mpr hK.2.1.some_mem⟩
    rw [hsum_eq, ← hSK, hw'_coe S]; conv_lhs => rw [cliqueWeightFinset]
    simp [hSne, show G.IsClique (S : Set V) by simpa [hSK] using hK.2.2, Finset.sum_attach]
  have hw'_ind : ∀ X : Set V, φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X := by
    suffices hcard : ∀ n : ℕ, ∀ X : Set V, (Set.toFinite X).toFinset.card = n →
        φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X from fun X ↦ hcard _ X rfl
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro X hXn
    by_cases hX0 : X = ∅
    · subst hX0; rw [hdec.fst_empty,
        hypergraphInduced_empty_of_hasNonemptyEdges (hasNonemptyEdges_cliqueHypergraph G) w']
    · by_cases hXK : X ∈ E(cliqueHypergraph G)
      · have hset : hypergraphIndEdges (cliqueHypergraph G) X =
            insert X {F ∈ E(cliqueHypergraph G) | F ⊂ X} := by
          ext F; simp only [mem_hypergraphIndEdges_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hFE, hFX⟩ ↦ if heq : F = X then Or.inl heq
            else Or.inr ⟨hFE, ssubset_iff_subset_ne.mpr ⟨hFX, heq⟩⟩, by
            rintro (rfl | ⟨hFE, hss⟩); exacts [⟨hXK, Subset.rfl⟩, ⟨hFE, hss.subset⟩]⟩
        rw [hypergraphInduced_apply, hset, finsum_mem_insert (s := {F ∈ E(cliqueHypergraph G) |
            F ⊂ X}) _ (fun h ↦ lt_irrefl X h.2)
          ((finite_edgeSet_cliqueHypergraph G).subset fun _ h ↦ h.1), hw'_rec X hXK]; ring
      · obtain ⟨⟨u, huX⟩, ⟨v, hvX⟩, huv_sub, hnadj⟩ := G.not_isClique_iff.mp
          fun hcl ↦ hXK ⟨Set.toFinite X, Set.nonempty_iff_ne_empty.mpr hX0, hcl⟩
        have huv : u ≠ v := fun h ↦ huv_sub (Subtype.ext h)
        let A : Set V := X \ {u}; let B : Set V := X \ {v}
        have hφ_sub (Z : Set V) (hZX : Z ⊆ X) {z : V} (hzX : z ∈ X) (hzZ : z ∉ Z) :
            φ₁ Z = hypergraphInduced (cliqueHypergraph G) w' Z :=
          ih _ (hXn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (hZX ((Set.Finite.mem_toFinset _).mp hx)),
             fun heq ↦ hzZ ((Set.Finite.mem_toFinset _).mp
              (heq ▸ (Set.Finite.mem_toFinset _).mpr hzX))⟩)) Z rfl
        have hmod1 := (isModularPair_of_isSumDecompOn_univ hdec
          (isModularPair_graphCut_of_not_adj G w (X := X) huv hnadj)).1
        have hmod2 := isModularPair_hypergraphInduced_clique_of_not_adj G w' (X := X) huv hnadj
        rw [isModularPair_iff, (sdiff_singleton_union_inter X huv).1] at hmod1 hmod2
        linarith [hφ_sub A Set.sdiff_subset huX (fun h ↦ h.2 rfl),
          hφ_sub B Set.sdiff_subset hvX (fun h ↦ h.2 rfl),
          hφ_sub (A ∩ B) (Set.inter_subset_left.trans Set.sdiff_subset) huX (fun h ↦ h.1.2 rfl)]
  exact ⟨w', hw'_zero, hw'_ind, hw'_rec⟩

private lemma alternatingSum_subset_indicator_singleton_emb {V : Type*} (F : Set V) {k : ℕ}
    (v : Fin k ↪ V) :
    alternatingSum (fun X ↦ by classical exact if F ⊆ X then (1 : ℝ) else 0) ∅
        (fun i ↦ {v i}) =
      by classical exact if F = Set.range v then (-1 : ℝ) ^ k else 0 := by
  classical
  rw [alternatingSum_def]; simp only [Set.empty_union, mul_ite, mul_one, mul_zero]
  by_cases hFr : F = Set.range v
  · subst hFr
    have hiff (K : Finset (Fin k)) :
        Set.range v ⊆ (⋃ i ∈ K, ({v i} : Set V)) ↔ K = Finset.univ :=
      ⟨fun hs ↦ Finset.eq_univ_iff_forall.mpr fun i ↦ by
        obtain ⟨j, hjK, hij⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_range_self i))
        exact v.injective (Set.mem_singleton_iff.mp hij) ▸ hjK,
       fun hK ↦ hK ▸ fun x ⟨i, hx⟩ ↦ hx ▸ Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    simp [hiff]
  · simp only [hFr, ↓reduceIte]
    by_cases hsub : F ⊆ Set.range v
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v i₀ ∉ F := by
        by_contra! hall; exact hFr (Set.Subset.antisymm hsub (Set.range_subset_iff.mpr hall))
      have hiff (K : Finset (Fin k)) :
          (F ⊆ ⋃ i ∈ K, ({v i} : Set V)) ↔ (F ⊆ ⋃ i ∈ K.erase i₀, ({v i} : Set V)) :=
        ⟨fun h x hxF ↦ (Set.mem_iUnion₂.mp (h hxF)).elim fun j ⟨hjK, hxj⟩ ↦
          Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨fun e ↦ hi₀ (e ▸ hxj ▸ hxF), hjK⟩, hxj⟩,
          fun h ↦ h.trans (Set.biUnion_mono (Finset.erase_subset i₀ K) fun _ _ ↦ Subset.rfl)⟩
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun K : Finset (Fin k) ↦ i₀ ∉ K),
        add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun K _ ↦ insert i₀ K) (fun _ _ ↦ by simp)
        (fun K₁ hK₁ K₂ hK₂ heq ↦ by simpa [(Finset.mem_filter.mp hK₁).2,
          (Finset.mem_filter.mp hK₂).2] using congrArg (fun S ↦ S.erase i₀) heq)
        (fun K hK ↦ ⟨K.erase i₀, by simp, Finset.insert_erase (by simpa using hK)⟩)
        fun K hK ↦ ?_
      have hK' := (Finset.mem_filter.mp hK).2
      rw [Finset.card_insert_of_notMem hK', pow_succ]
      simp only [show (F ⊆ ⋃ i ∈ insert i₀ K, ({v i} : Set V)) ↔
        (F ⊆ ⋃ i ∈ K, ({v i} : Set V)) by rw [hiff (insert i₀ K), Finset.erase_insert hK']]
      split_ifs <;> ring
    · exact Finset.sum_eq_zero fun K _ ↦ by simp [show ¬ F ⊆ ⋃ i ∈ K, ({v i} : Set V) from
        fun h ↦ hsub (h.trans fun x hx ↦ (Set.mem_iUnion₂.mp hx).elim fun i hxi ↦ ⟨i, hxi.2.symm⟩)]

/-- Alternating-sum formula `w'(K) = (-1)^k * V_{φ₁}(∅; {v₁}, ..., {v_k})` on cliques. -/
theorem cliqueWeight_eq_alternatingSum {V : Type*} [Finite V] {G : SimpleGraph V}
    {φ₁ w' : Set V → ℝ} (hw' : ∀ X : Set V, φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X)
    {k : ℕ} (v : Fin k ↪ V) (hv : Set.range v ∈ E(cliqueHypergraph G)) :
    w' (Set.range v) = (-1 : ℝ) ^ k * alternatingSum φ₁ ∅ (fun i ↦ {v i}) := by
  classical
  have hfun : φ₁ = fun X ↦ ∑ F ∈ (finite_edgeSet_cliqueHypergraph G).toFinset,
      w' F * (if F ⊆ X then (1 : ℝ) else 0) := funext fun X ↦ by
    rw [hw' X, hypergraphInduced_apply,
      finsum_mem_subset_cliqueEdgeSet G (hypergraphIndEdges_subset_edgeSet _ _)]
    exact Finset.sum_congr rfl fun F hF ↦ by
      simp [(finite_edgeSet_cliqueHypergraph G).mem_toFinset.mp hF]
  rw [hfun, alternatingSum_sum, Finset.sum_congr rfl fun F _ ↦ by
      change alternatingSum (w' F • fun X ↦ if F ⊆ X then (1 : ℝ) else 0) ∅ (fun i ↦ {v i}) =
        if F = Set.range v then (-1 : ℝ) ^ k * w' (Set.range v) else 0
      rw [alternatingSum_smul, alternatingSum_subset_indicator_singleton_emb]
      split_ifs with hF <;> [rw [hF]; skip] <;> ring, Finset.sum_ite_eq']
  simp only [(finite_edgeSet_cliqueHypergraph G).mem_toFinset.mpr hv, ↓reduceIte]
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- Vertex weights satisfy `0 ≤ w' {v}` for any monotonic sum-decomposition `d_w = φ₁ + φ₂`. -/
theorem cliqueWeight_singleton_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {φ₁ φ₂ w' : Set V → ℝ}
    (hdec : IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂)
    (hw' : ∀ X : Set V, φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X) (v : V) :
    0 ≤ w' {v} := by
  let emb : Fin 1 ↪ V := ⟨fun _ ↦ v, fun i j _ ↦ Subsingleton.elim i j⟩
  have hr : Set.range emb = {v} := Set.range_const
  have heq := cliqueWeight_eq_alternatingSum hw' emb
    (hr ▸ singleton_mem_cliqueHypergraph_edgeSet G v)
  rw [hr, alternatingSum_one, pow_one, hdec.fst_empty, show emb 0 = v from rfl,
    Set.empty_union] at heq
  linarith [hdec.monotoneOn_fst.nonneg_of_empty_eq_zero (Set.mem_univ ∅) hdec.fst_empty
    (Set.mem_univ ({v} : Set V))]

/-- Edge weights satisfy `w' {u, v} ≤ 0` for any monotonic sum-decomposition `d_w = φ₁ + φ₂`. -/
theorem cliqueWeight_adj_nonpos {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} {φ₁ φ₂ w' : Set V → ℝ}
    (hdec : IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂)
    (hw' : ∀ X : Set V, φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X)
    {u v : V} (huv : G.Adj u v) : w' {u, v} ≤ 0 := by
  let emb : Fin 2 ↪ V :=
    ⟨![u, v], fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [huv.ne.symm]⟩
  have hr : Set.range emb = {u, v} := by
    ext x; simp [emb, Set.mem_insert_iff, Fin.exists_fin_two]; tauto
  have heq := cliqueWeight_eq_alternatingSum hw' emb (hr ▸ pair_mem_cliqueHypergraph_edgeSet huv)
  rw [hr, alternatingSum_two, show emb 0 = u from rfl, show emb 1 = v from rfl, Set.empty_union,
    Set.empty_union, show ({u} ∪ {v} : Set V) = {u, v} by rfl, hdec.fst_empty] at heq
  have hsub := hdec.isSubmodularOn_fst (Set.mem_univ ({u} : Set V)) (Set.mem_univ ({v} : Set V))
  rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr huv.ne),
    show ({u} : Set V) ∪ {v} = {u, v} by rfl, hdec.fst_empty] at hsub; linarith

/-- Vertex-degree bound `d_w({v}) ≤ w'({v}) + ∑ᶠ K ∈ {K ∈ 𝒦 | v ∈ K}, w' K` for a monotonic
sum-decomposition `d_w = φ₁ + φ₂` represented by `w'`. -/
theorem graphCut_singleton_le_cliqueWeight_sum {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {φ₁ φ₂ w' : Set V → ℝ}
    (hdec : IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂)
    (hw' : ∀ X : Set V, φ₁ X = hypergraphInduced (cliqueHypergraph G) w' X) (v : V) :
    graphCut G w {v} ≤
      w' {v} + ∑ᶠ K ∈ {K ∈ E(cliqueHypergraph G) | v ∈ K}, w' K := by
  classical
  have hφ₁_sing : φ₁ {v} = w' {v} := by
    have hset : hypergraphIndEdges (cliqueHypergraph G) {v} = {{v}} := by
      ext K; simp only [mem_hypergraphIndEdges_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hKE, hKv⟩ ↦ Set.Subset.antisymm hKv
          (Set.singleton_subset_iff.mpr ((hKv hKE.2.1.some_mem) ▸ hKE.2.1.some_mem)),
        by rintro rfl; exact ⟨singleton_mem_cliqueHypergraph_edgeSet G v, Subset.rfl⟩⟩
    rw [hw' {v}, hypergraphInduced_apply, hset, finsum_mem_singleton]
  have hdiff : φ₁ Set.univ - φ₁ ({v}ᶜ) = ∑ᶠ K ∈ {K ∈ E(cliqueHypergraph G) | v ∈ K}, w' K := by
    rw [hw' Set.univ, hw' ({v}ᶜ), hypergraphInduced_apply, hypergraphInduced_apply,
      finsum_mem_subset_cliqueEdgeSet G (hypergraphIndEdges_subset_edgeSet _ _),
      finsum_mem_subset_cliqueEdgeSet G (hypergraphIndEdges_subset_edgeSet _ _),
      finsum_mem_subset_cliqueEdgeSet G (S := {K ∈ E(cliqueHypergraph G) | v ∈ K}) (fun _ h ↦ h.1),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKE := (finite_edgeSet_cliqueHypergraph G).mem_toFinset.mp hK
    by_cases hvK : v ∈ K <;> simp only [mem_hypergraphIndEdges_iff, Set.mem_ofPred_eq, hKE,
      true_and, Set.subset_univ, Set.subset_compl_singleton_iff, hvK, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, sub_zero, sub_self]
  linarith [hdec.apply (Set.mem_univ ({v} : Set V)),
    hdec.antitoneOn_snd.nonpos_of_empty_eq_zero (Set.mem_univ ∅) hdec.snd_empty
      (Set.mem_univ ({v} : Set V)),
    hdec.monotoneOn_fst (Set.mem_univ ({v}ᶜ)) (Set.mem_univ Set.univ) (Set.subset_univ _)]

/-- For every finite triangle-free graph `G` and nonnegative weights `w`, `‖d_w‖_+ = w(E)`. -/
theorem sumDecompMin_graphCut_eq_totalEdgeWeight_of_cliqueFree_three {V : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    sumDecompMin Set.univ (graphCut G w) = G.totalEdgeWeight w := by
  classical
  have hdec0 := isSumDecompOn_graphCut G hw
  refine le_antisymm
    ((sumDecompMin_le_of_isSumDecompOn isSetAlgebra_univ hdec0).trans_eq (graphIncident_univ G w))
    (le_sumDecompMin_of_forall ⟨graphIncident G w, -graphInduced G w, hdec0⟩ fun φ₁ φ₂ hdec ↦ ?_)
  obtain ⟨w', _, hw', _⟩ := exists_cliqueWeight_hypergraphInduced_eq G hdec
  have hE := finite_edgeSet_cliqueHypergraph G
  have hsum_le : 2 * G.totalEdgeWeight w ≤ (∑ v : V, w' {v}) +
      ∑ v : V, ∑ᶠ K ∈ {K ∈ E(cliqueHypergraph G) | v ∈ K}, w' K := by
    rw [← sum_graphCut_singleton G w, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ graphCut_singleton_le_cliqueWeight_sum G hdec hw' v
  let s : Set V → Finset V := fun K ↦ (Set.toFinite K).toFinset
  have hcard_range : ∀ K ∈ hE.toFinset, (s K).card = 1 ∨ (s K).card = 2 := fun K hK ↦ by
    have hKE := hE.mem_toFinset.mp hK
    have hpos : 1 ≤ (s K).card := Finset.card_pos.mpr
      ⟨hKE.2.1.some, (Set.Finite.mem_toFinset _).mpr hKE.2.1.some_mem⟩
    have hle2 : (s K).card ≤ 2 := by
      by_contra! h3
      obtain ⟨T, hTK, hTc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h3)
      exact hcf T ⟨hKE.2.2.subset fun x hx ↦ (Set.Finite.mem_toFinset _).mp (hTK hx), hTc⟩
    omega
  have hdouble : ∑ v : V, ∑ᶠ K ∈ {K ∈ E(cliqueHypergraph G) | v ∈ K}, w' K =
      ∑ K ∈ hE.toFinset, ((s K).card : ℝ) * w' K := by
    have hrew (v : V) : (∑ᶠ K ∈ {K ∈ E(cliqueHypergraph G) | v ∈ K}, w' K) =
        ∑ K ∈ hE.toFinset, if v ∈ K then w' K else 0 := by
      rw [finsum_mem_subset_cliqueEdgeSet G (S := {K ∈ E(cliqueHypergraph G) | v ∈ K})
        (fun _ h ↦ h.1)]
      exact Finset.sum_congr rfl fun K hK ↦ by
        simp only [Set.mem_ofPred_eq, hE.mem_toFinset.mp hK, true_and]
    simp_rw [hrew]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.univ.filter fun v : V ↦ v ∈ K) = s K by
      ext v; simp [s], Finset.sum_const, nsmul_eq_mul]
  have hsing : ∑ v : V, w' {v} = ∑ K ∈ hE.toFinset, (2 - ((s K).card : ℝ)) * w' K := by
    have h1 : ∑ v : V, w' {v} = ∑ K ∈ hE.toFinset.filter (fun K ↦ (s K).card = 1), w' K := by
      refine Finset.sum_bij (fun v _ ↦ ({v} : Set V)) (fun v _ ↦ Finset.mem_filter.mpr
          ⟨hE.mem_toFinset.mpr (singleton_mem_cliqueHypergraph_edgeSet G v),
            by rw [show s {v} = {v} by ext x; simp [s], Finset.card_singleton]⟩)
        (fun _ _ _ _ heq ↦ Set.singleton_eq_singleton_iff.mp heq) (fun K hK ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hK).2
      have hcoe : ((s K : Finset V) : Set V) = K := Set.Finite.coe_toFinset _
      exact ⟨v, Finset.mem_univ v, by rw [← hcoe, hv, Finset.coe_singleton]⟩
    rw [h1, Finset.sum_filter]; refine Finset.sum_congr rfl fun K hK ↦ ?_
    rcases hcard_range K hK with hc1 | hc2 <;> [exact (by simp [hc1]; ring); simp [hc2]]
  have htot : (∑ v : V, w' {v}) +
      ∑ v : V, ∑ᶠ K ∈ {K ∈ E(cliqueHypergraph G) | v ∈ K}, w' K = 2 * φ₁ Set.univ := by
    rw [hsing, hdouble, ← Finset.sum_add_distrib, hw' Set.univ, hypergraphInduced_apply,
      finsum_mem_subset_cliqueEdgeSet G (hypergraphIndEdges_subset_edgeSet _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    simp only [mem_hypergraphIndEdges_iff, hE.mem_toFinset.mp hK, Set.subset_univ, and_self,
      ↓reduceIte]; ring
  linarith

/-- Universal decidability form: for every `c < 2`, some finite graph `G` on `Fin n` has no
`c`-bounded monotonic sum-decomposition of `d_1` for any `DecidableRel G.Adj`. -/
theorem exists_graphCut_no_cBoundedSumDecomp_of_lt_two_forall {c : ℝ} (hc : c < 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ∀ [DecidableRel G.Adj],
      ¬ ∃ φ₁ φ₂ : Set (Fin n) → ℝ,
        IsCBoundedSumDecompOn Set.univ c (graphCut G (fun _ ↦ 1)) φ₁ φ₂ := by
  obtain ⟨n, G, _, hcf, hlt⟩ := exists_cliqueFree_three_bipartiteDensity_lt hc
  refine ⟨n, G, fun [DecidableRel G.Adj] ⟨φ₁, φ₂, hcbd⟩ ↦ ?_⟩
  have hsum_eq := sumDecompMin_graphCut_eq_totalEdgeWeight_of_cliqueFree_three G hcf
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  rw [SimpleGraph.totalEdgeWeight_one, ← ncard_edgeSet_eq_card_edgeFinset] at hsum_eq
  have h1_le_c : φ₁ Set.univ ≤ c * supNormOn Set.univ (graphCut G (fun _ ↦ 1)) :=
    ((le_abs_self _).trans (abs_le_supNormOn hcbd.2.1 (Set.mem_univ Set.univ))).trans hcbd.2.2.2.1
  rw [supNormOn_graphCut_one_eq_bipartiteDensity_mul_ncard] at h1_le_c
  linarith [sumDecompMin_le_of_isSumDecompOn isSetAlgebra_univ hcbd.1]

/-- For every `c < 2`, there exists a finite graph `G` whose unweighted cut function `d_1` admits
no `c`-bounded monotonic sum-decomposition. -/
theorem exists_graphCut_no_cBoundedSumDecomp_of_lt_two {c : ℝ} (hc : c < 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ¬ ∃ φ₁ φ₂ : Set (Fin n) → ℝ,
        IsCBoundedSumDecompOn Set.univ c (graphCut G (fun _ ↦ 1)) φ₁ φ₂ := by
  classical exact let ⟨n, G, hno⟩ := exists_graphCut_no_cBoundedSumDecomp_of_lt_two_forall hc
    ⟨n, G, inferInstance, hno⟩

end TriangleFree

end Papers.arxiv_2406_04728
