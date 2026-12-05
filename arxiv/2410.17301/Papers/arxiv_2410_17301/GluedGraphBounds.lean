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

public import Papers.arxiv_2410_17301.FuzzyDecomposition
public import Papers.arxiv_2410_17301.GluedGraph

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Functional Inequality Bounds on Glued Two-Copy Graphs (Example 2.1)

Application of the fuzzy decomposition theorem (`fuzzy_partition`) to the simple random walk on
the glued two-copy graph $\mathcal{G} = (G \times \{0, 1\}) / {\equiv}$ from Example 2.1
(Section 2, lines 228–264) of Suei-Wen Chen, *A Fuzzy Decomposition Method to Establish Functional
Inequalities* (`arXiv:2410.17301`):

- Symmetric two-class fuzzy partition `gluedFuzzyPart H` assigning weights $(1/2, 1/2)$ on $H$,
  $(1, 0)$ on $G_0$, and $(0, 1)$ on $G_1$, with projected stationary measure
  $\hat{\pi} = \mathrm{uniformFinTwo}$.
- Explicit block coupling `gluedBlockCoupling G H` of $(\pi_0, \pi_1)$ matching glued vertices
  diagonally and unglued twin vertices $(v, 0) \leftrightarrow (v, 1)$.
- Exact projection transition rate
  $\hat{Q}(0, 1) = \hat{Q}(1, 0) = \frac{2}{D_{\mathcal{G}}}
    (\sum_{x \in H} d_G(x) + |V \setminus H|)$
  and coupling quality
  $\chi = \frac{1}{\hat{Q}(0, 1)(\max_{v \in V \setminus H} d_G(v) + 1)}$.
- Lower bounds on the Poincaré constant $\lambda(Q)$, modified log-Sobolev constant $\alpha(Q)$,
  and log-Sobolev constant $\rho(Q)$ of the glued simple random walk (concrete instantiations
  on `fiveVertexGraph` and $K_{120}$ live in `GluedGraphExamples.lean`).

## Main declarations

- `Papers.arxiv_2410_17301.gluedFuzzyPart`,
  `Papers.arxiv_2410_17301.isFuzzyPartition_gluedFuzzyPart`: fuzzy partition of $\mathcal{G}$.
- `Papers.arxiv_2410_17301.fuzzyProjMeasure_gluedGraph`: $\hat{\pi} = \mathrm{uniformFinTwo}$.
- `Papers.arxiv_2410_17301.gluedBlockCoupling`,
  `Papers.arxiv_2410_17301.isBlockCoupling_gluedBlockCoupling`: coupling of $(\pi_0, \pi_1)$.
- `Papers.arxiv_2410_17301.fuzzyProjGen_gluedGraph_eq_twoStateGen`,
  `Papers.arxiv_2410_17301.couplingQuality_gluedBlockCoupling`: exact $\hat{Q}$ and $\chi$.
- `Papers.arxiv_2410_17301.gluedGraph_poincare_bound`,
  `Papers.arxiv_2410_17301.gluedGraph_mlsi_bound`,
  `Papers.arxiv_2410_17301.gluedGraph_lsi_bound`: functional inequality bounds on $\mathcal{G}$.

## Source correspondence

`main.tex` (`arXiv:2410.17301`):
- Section 2, Example 2.1 (lines 237–264): `gluedFuzzyPart`, `fuzzyProjMeasure_gluedGraph`,
  `gluedBlockCoupling`, `fuzzyProjGen_gluedGraph_eq_twoStateGen`,
  `couplingQuality_gluedBlockCoupling`, `gluedGraph_poincare_bound`, `gluedGraph_mlsi_bound`,
  `gluedGraph_lsi_bound`.

## Formalization Notes

In `main.tex` lines 257–261, the paper states
$\lambda(Q) \ge \min\{\frac{2}{\max_{v \in G \setminus H} d_G(v) + 1}, \lambda(Q_i)\}$
"and similarly for $\alpha(Q)$ and $\rho(Q)$." Because $\lambda(\hat{Q}) = 2\hat{Q}(0, 1)$ and
$\alpha(\hat{Q}) = 4\hat{Q}(0, 1)$ whereas $\rho(\hat{Q}) = \hat{Q}(0, 1)$, the true
projection threshold for $\rho(Q)$ is $\frac{1}{\max_{v \in V \setminus H} d_G(v) + 1}$
(`gluedGraph_lsi_bound`), and the factor-of-$2$ bound fails for $G = K_{120}$, $H = \{0\}$
(`erratum_lsi_factor_two_counterexample` in `GluedGraphExamples.lean`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_17301

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### 1. Symmetric Two-Class Fuzzy Partition on `GluedVertex H` -/

section GluedFuzzyPartition

variable {V : Type*}

/-- Symmetric two-class fuzzy partition on `GluedVertex H` (Example 2.1, line 237):
$a(x) = (1/2, 1/2)$ for $x \in H$, $a((v, 0)) = (1, 0)$, and $a((v, 1)) = (0, 1)$ for
$v \in V \setminus H$. -/
noncomputable def gluedFuzzyPart (H : Set V) [DecidablePred (· ∈ H)]
    (u : GluedVertex H) (i : Fin 2) : ℝ :=
  Quotient.liftOn u
    (fun p : V × Fin 2 ↦ if p.1 ∈ H then (1 / 2 : ℝ) else if p.2 = i then 1 else 0)
    (by
      rintro p q (rfl | ⟨h1, h2⟩)
      · rfl
      · simp only [h2, ↓reduceIte, h1 ▸ h2])

/-- Evaluation of `gluedFuzzyPart` on a glued vertex $h \in H$. -/
@[simp]
theorem gluedFuzzyPart_mk_mem {H : Set V} [DecidablePred (· ∈ H)]
    {h : V} (hh : h ∈ H) (j i : Fin 2) :
    gluedFuzzyPart H (gluedMk H h j) i = 1 / 2 := by
  change (if h ∈ H then (1 / 2 : ℝ) else if j = i then 1 else 0) = 1 / 2
  exact ite_eq_left_iff.mpr fun h0 ↦ absurd hh h0

/-- Evaluation of `gluedFuzzyPart` on an unglued vertex $x \notin H$. -/
@[simp]
theorem gluedFuzzyPart_mk_not_mem {H : Set V} [DecidablePred (· ∈ H)]
    {x : V} (hx : x ∉ H) (j i : Fin 2) :
    gluedFuzzyPart H (gluedMk H x j) i = if j = i then 1 else 0 := by
  change (if x ∈ H then (1 / 2 : ℝ) else if j = i then 1 else 0) = if j = i then 1 else 0
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx

/-- `gluedFuzzyPart H` is a valid fuzzy partition whenever `V` is nonempty. -/
theorem isFuzzyPartition_gluedFuzzyPart [Nonempty V] (H : Set V) [DecidablePred (· ∈ H)] :
    IsFuzzyPartition (gluedFuzzyPart H) := by
  refine ⟨fun u i ↦ ?_, fun u ↦ ?_, fun i ↦ ?_⟩
  · induction u using gluedVertex_ind with
    | mk x j =>
      by_cases hxH : x ∈ H
      · rw [gluedFuzzyPart_mk_mem hxH]; norm_num
      · rw [gluedFuzzyPart_mk_not_mem hxH]; split_ifs <;> norm_num
  · induction u using gluedVertex_ind with
    | mk x j =>
      rw [Fin.sum_univ_two]
      by_cases hxH : x ∈ H
      · simp only [gluedFuzzyPart_mk_mem hxH]; norm_num
      · fin_cases j <;> simp [gluedFuzzyPart_mk_not_mem hxH]
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    refine ⟨gluedMk H x₀ i, ?_⟩
    by_cases hxH : x₀ ∈ H
    · rw [gluedFuzzyPart_mk_mem hxH]; norm_num
    · simp [gluedFuzzyPart_mk_not_mem hxH]

/-- Copy-swap involution $(x, j) \mapsto (x, 1 - j)$ on `GluedVertex H`. -/
def swapGluedCopy (H : Set V) : GluedVertex H ≃ GluedVertex H where
  toFun u := Quotient.liftOn u (fun p ↦ gluedMk H p.1 (1 - p.2)) (by
    rintro p q (rfl | ⟨h1, h2⟩)
    · rfl
    · rw [gluedMk_eq_iff]; exact Or.inr ⟨h1, h2⟩)
  invFun u := Quotient.liftOn u (fun p ↦ gluedMk H p.1 (1 - p.2)) (by
    rintro p q (rfl | ⟨h1, h2⟩)
    · rfl
    · rw [gluedMk_eq_iff]; exact Or.inr ⟨h1, h2⟩)
  left_inv u := by
    induction u using gluedVertex_ind with
    | mk x j =>
      change gluedMk H x (1 - (1 - j)) = gluedMk H x j
      congr 1; fin_cases j <;> rfl
  right_inv u := by
    induction u using gluedVertex_ind with
    | mk x j =>
      change gluedMk H x (1 - (1 - j)) = gluedMk H x j
      congr 1; fin_cases j <;> rfl

/-- Evaluation of `swapGluedCopy` on `gluedMk`. -/
@[simp]
theorem swapGluedCopy_mk (H : Set V) (x : V) (j : Fin 2) :
    swapGluedCopy H (gluedMk H x j) = gluedMk H x (1 - j) :=
  rfl

/-- `swapGluedCopy` swaps the two partition weights `gluedFuzzyPart H · 0` and
`gluedFuzzyPart H · 1`. -/
theorem gluedFuzzyPart_swapGluedCopy (H : Set V) [DecidablePred (· ∈ H)]
    (u : GluedVertex H) :
    gluedFuzzyPart H (swapGluedCopy H u) 0 = gluedFuzzyPart H u 1 := by
  induction u using gluedVertex_ind with
  | mk x j =>
    rw [swapGluedCopy_mk]
    by_cases hxH : x ∈ H
    · simp [hxH]
    · fin_cases j <;> simp [hxH]

end GluedFuzzyPartition

/-! ### 2. Projected Measure $\hat{\pi}$, Block Measures $\pi_i$, and Coupling $\kappa$ -/

section GluedChainAndCoupling

variable {V : Type*} [Fintype V]

/-- `swapGluedCopy` preserves vertex degree in `gluedGraph G H` when $H$ is independent. -/
theorem degree_gluedGraph_swapGluedCopy (G : SimpleGraph V) {H : Set V}
    (hH : IsIndepVertexSet G H) [DecidableRel (gluedGraph G H).Adj]
    (u : GluedVertex H) :
    (gluedGraph G H).degree (swapGluedCopy H u) = (gluedGraph G H).degree u := by
  induction u using gluedVertex_ind with
  | mk x j =>
    rw [swapGluedCopy_mk]
    have hd1 := degree_gluedGraph G hH x (1 - j)
    have hd2 := degree_gluedGraph G hH x j
    convert hd1.trans hd2.symm

/-- `swapGluedCopy` preserves `srwStationaryDist (gluedGraph G H)`. -/
theorem srwStationaryDist_swapGluedCopy (G : SimpleGraph V) {H : Set V}
    (hH : IsIndepVertexSet G H) [DecidableRel (gluedGraph G H).Adj]
    (u : GluedVertex H) :
    srwStationaryDist (gluedGraph G H) (swapGluedCopy H u) =
      srwStationaryDist (gluedGraph G H) u := by
  simp only [srwStationaryDist_def, degree_gluedGraph_swapGluedCopy G hH]

/-- Helper: in any nontrivial connected simple graph, every vertex has positive degree. -/
private lemma connected_nontrivial_degree_pos {W : Type*} [Fintype W] [Nontrivial W]
    {G : SimpleGraph W} (hG : G.Connected) [DecidableRel G.Adj] (u : W) :
    0 < G.degree u := by
  obtain ⟨w, huw⟩ := exists_ne u
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact absurd rfl huw
  | @cons _ b _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, by rw [mem_neighborFinset]; exact hadj⟩

/-- The projected stationary measure $\hat{\pi}$ on `Fin 2` is uniform (`uniformFinTwo`)
(Example 2.1, line 237). -/
theorem fuzzyProjMeasure_gluedGraph (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [Nontrivial (GluedVertex H)]
    [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj] :
    fuzzyProjMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) =
      uniformFinTwo := by
  have : Nonempty V := hG.nonempty
  have ha := isFuzzyPartition_gluedFuzzyPart (V := V) H
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hD : 0 < ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ) :=
    sum_pos (fun u _ ↦ Nat.cast_pos.mpr (hdeg u)) univ_nonempty
  have hπ := isProbDist_srwStationaryDist (gluedGraph G H) hD
  have hproj := isProbDist_fuzzyProjMeasure hπ ha
  have hsym : fuzzyProjMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) 0 =
      fuzzyProjMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) 1 := by
    simp only [fuzzyProjMeasure_def]
    rw [← Equiv.sum_comp (swapGluedCopy H)]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [gluedFuzzyPart_swapGluedCopy, srwStationaryDist_swapGluedCopy G hH]
  have hsum : fuzzyProjMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) 0 +
      fuzzyProjMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) 1 = 1 := by
    simpa [Fin.sum_univ_two] using hproj.sum_eq_one
  funext i
  fin_cases i <;> simp [uniformFinTwo_apply] <;> linarith

/-- Explicit block coupling $\kappa_{ij}$ on $\Lambda_i \times \Lambda_j$ for `gluedGraph G H`
(Example 2.1, lines 238–244): $\kappa_{ij}(u, u) = \pi(u)$ for $u \in H$ and
$\kappa_{ij}((v, i), (v, j)) = 2\pi(v, i)$ for $v \in V \setminus H$ and $i \ne j$. -/
noncomputable def gluedBlockCoupling (G : SimpleGraph V) (H : Set V)
    [DecidableEq V] [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj]
    (i j : Fin 2)
    (u : FuzzyBlock (gluedFuzzyPart H) i) (w : FuzzyBlock (gluedFuzzyPart H) j) : ℝ :=
  let π := srwStationaryDist (gluedGraph G H)
  if u.1 = w.1 ∧ gluedBase H u.1 ∈ H then π u.1
  else if gluedBase H u.1 = gluedBase H w.1 ∧ gluedBase H u.1 ∉ H ∧ i ≠ j then 2 * π u.1
  else 0

/-- Symmetry $\kappa_{ij}(u, w) = \kappa_{ji}(w, u)$ of `gluedBlockCoupling`. -/
theorem gluedBlockCoupling_symm (G : SimpleGraph V) {H : Set V}
    (hH : IsIndepVertexSet G H) [DecidableEq V] [DecidablePred (· ∈ H)]
    [DecidableRel (gluedGraph G H).Adj]
    (i j : Fin 2)
    (u : FuzzyBlock (gluedFuzzyPart H) i) (w : FuzzyBlock (gluedFuzzyPart H) j) :
    gluedBlockCoupling G H i j u w = gluedBlockCoupling G H j i w u := by
  dsimp only [gluedBlockCoupling]
  by_cases h1 : u.1 = w.1 ∧ gluedBase H u.1 ∈ H
  · have h1' : w.1 = u.1 ∧ gluedBase H w.1 ∈ H := ⟨h1.1.symm, h1.1 ▸ h1.2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1' h), h1.1]
  · have h1' : ¬(w.1 = u.1 ∧ gluedBase H w.1 ∈ H) :=
      fun h ↦ h1 ⟨h.1.symm, h.1 ▸ h.2⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h1')]
    by_cases h2 : gluedBase H u.1 = gluedBase H w.1 ∧ gluedBase H u.1 ∉ H ∧ i ≠ j
    · have h2' : gluedBase H w.1 = gluedBase H u.1 ∧ gluedBase H w.1 ∉ H ∧ j ≠ i :=
        ⟨h2.1.symm, h2.1 ▸ h2.2.1, h2.2.2.symm⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2' h)]
      congr 1
      obtain ⟨x, a, hux⟩ := exists_gluedMk u.1
      obtain ⟨y, b, hwy⟩ := exists_gluedMk w.1
      have hxy : x = y := by
        have hb := h2.1
        rw [hux, hwy, gluedBase_mk, gluedBase_mk] at hb
        exact hb
      subst hxy
      simp only [srwStationaryDist_def]
      congr 1
      have hd1 := degree_gluedGraph G hH x a
      have hd2 := degree_gluedGraph G hH x b
      rw [hux, hwy]
      have hd_eq : (gluedGraph G H).degree (gluedMk H x a) =
          (gluedGraph G H).degree (gluedMk H x b) := by
        convert hd1.trans hd2.symm
      exact congrArg Nat.cast hd_eq
    · have h2' : ¬(gluedBase H w.1 = gluedBase H u.1 ∧ gluedBase H w.1 ∉ H ∧ j ≠ i) :=
        fun h ↦ h2 ⟨h.1.symm, h.1 ▸ h.2.1, h.2.2.symm⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_right_iff.mpr (fun h ↦ absurd h h2')]

/-- `gluedBlockCoupling` satisfies `IsBlockCoupling` (Example 2.1, line 245). -/
theorem isBlockCoupling_gluedBlockCoupling (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [Nontrivial (GluedVertex H)]
    [DecidableEq V] [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj] :
    IsBlockCoupling (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
      (gluedFuzzyPart H) (gluedBlockCoupling G H) := by
  have hproj := fuzzyProjMeasure_gluedGraph G hG hH
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hπ_nn : ∀ u, 0 ≤ srwStationaryDist (gluedGraph G H) u :=
    fun u ↦ (srwStationaryDist_pos (gluedGraph G H) hdeg u).le
  have hmarg1 : ∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ u : FuzzyBlock (gluedFuzzyPart H) i,
      ∑ w : FuzzyBlock (gluedFuzzyPart H) j, gluedBlockCoupling G H i j u w =
        fuzzyBlockMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) i u := by
    intro i j hij u
    obtain ⟨x, k, hux⟩ := exists_gluedMk u.1
    have hbase_u : gluedBase H u.1 = x := by rw [hux, gluedBase_mk]
    by_cases hxH : x ∈ H
    · have hu_eq : u.1 = gluedMk H x 0 := by
        rw [hux]; fin_cases k
        · rfl
        · exact (gluedMk_zero_eq_one hxH).symm
      let w₀ : FuzzyBlock (gluedFuzzyPart H) j :=
        ⟨gluedMk H x 0, by simp [mem_fuzzyClass, hxH]⟩
      have hsum : ∑ w : FuzzyBlock (gluedFuzzyPart H) j, gluedBlockCoupling G H i j u w =
          gluedBlockCoupling G H i j u w₀ := by
        refine Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun hw₀ ↦ absurd (mem_univ _) hw₀)
        dsimp only [gluedBlockCoupling]
        have hne1 : ¬(u.1 = w.1 ∧ gluedBase H u.1 ∈ H) := by
          rintro ⟨heq, _⟩
          apply hw
          apply Subtype.ext
          dsimp only [w₀]
          rw [← hu_eq, heq]
        have hne2 : ¬(gluedBase H u.1 = gluedBase H w.1 ∧ gluedBase H u.1 ∉ H ∧ i ≠ j) := by
          rintro ⟨_, hnot, _⟩
          exact hnot (hbase_u ▸ hxH)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      rw [hsum]
      have hw₀_val : gluedBlockCoupling G H i j u w₀ =
          srwStationaryDist (gluedGraph G H) u.1 := by
        dsimp only [gluedBlockCoupling, w₀]
        have hcond : u.1 = gluedMk H x 0 ∧ gluedBase H u.1 ∈ H := ⟨hu_eq, hbase_u ▸ hxH⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      rw [hw₀_val, fuzzyBlockMeasure_def, hproj]
      have ha_u : gluedFuzzyPart H u.1 i = 1 / 2 := by
        rw [hu_eq, gluedFuzzyPart_mk_mem hxH]
      rw [ha_u]
      simp only [uniformFinTwo_apply]
      ring
    · have hk_eq : k = i := by
        have hmem := u.2
        rw [mem_fuzzyClass, hux, gluedFuzzyPart_mk_not_mem hxH] at hmem
        by_contra hki
        simp [hki] at hmem
      have hu_eq : u.1 = gluedMk H x i := by rw [hux, hk_eq]
      let w₀ : FuzzyBlock (gluedFuzzyPart H) j :=
        ⟨gluedMk H x j, by simp [mem_fuzzyClass, hxH]⟩
      have hsum : ∑ w : FuzzyBlock (gluedFuzzyPart H) j, gluedBlockCoupling G H i j u w =
          gluedBlockCoupling G H i j u w₀ := by
        refine Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun hw₀ ↦ absurd (mem_univ _) hw₀)
        dsimp only [gluedBlockCoupling]
        have hne1 : ¬(u.1 = w.1 ∧ gluedBase H u.1 ∈ H) :=
          fun h ↦ hxH (hbase_u ▸ h.2)
        have hne2 : ¬(gluedBase H u.1 = gluedBase H w.1 ∧ gluedBase H u.1 ∉ H ∧ i ≠ j) := by
          rintro ⟨hbase_eq, _, _⟩
          apply hw
          apply Subtype.ext
          obtain ⟨y, m, hwy⟩ := exists_gluedMk w.1
          have hxy : x = y := by
            rw [hbase_u, hwy, gluedBase_mk] at hbase_eq
            exact hbase_eq
          subst hxy
          have hm_eq : m = j := by
            have hmem := w.2
            rw [mem_fuzzyClass, hwy, gluedFuzzyPart_mk_not_mem hxH] at hmem
            by_contra hmj
            simp [hmj] at hmem
          dsimp only [w₀]
          rw [hwy, hm_eq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      rw [hsum]
      have hw₀_val : gluedBlockCoupling G H i j u w₀ =
          2 * srwStationaryDist (gluedGraph G H) u.1 := by
        dsimp only [gluedBlockCoupling, w₀]
        have hne1 : ¬(u.1 = gluedMk H x j ∧ gluedBase H u.1 ∈ H) :=
          fun h ↦ hxH (hbase_u ▸ h.2)
        have hcond2 : gluedBase H u.1 = gluedBase H (gluedMk H x j) ∧
            gluedBase H u.1 ∉ H ∧ i ≠ j :=
          ⟨by rw [hbase_u, gluedBase_mk], hbase_u ▸ hxH, hij⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h)]
      rw [hw₀_val, fuzzyBlockMeasure_def, hproj]
      have ha_u : gluedFuzzyPart H u.1 i = 1 := by
        rw [hu_eq, gluedFuzzyPart_mk_not_mem hxH]
        simp
      rw [ha_u]
      simp only [uniformFinTwo_apply]
      ring
  intro i j hij _
  refine ⟨fun u w ↦ ?_, hmarg1 hij, fun w ↦ ?_⟩
  · dsimp only [gluedBlockCoupling]
    split_ifs
    · exact hπ_nn u.1
    · exact mul_nonneg (by norm_num) (hπ_nn u.1)
    · exact le_rfl
  · simp_rw [gluedBlockCoupling_symm G hH i j _ w]
    exact hmarg1 hij.symm w

end GluedChainAndCoupling

/-! ### 3. Exact Projected Generator $\hat{Q}$ and Coupling Quality $\chi$ -/

section ProjectedGenAndQuality

variable {V : Type*} [Fintype V]

/-- Exact off-diagonal transition rate of $\hat{Q}$ (Example 2.1, lines 246–248):
$\hat{Q}(0, 1) = \hat{Q}(1, 0) =
  \frac{2}{D_{\mathcal{G}}} \left(\sum_{x \in H} d_G(x) + |V \setminus H|\right)$. -/
theorem fuzzyProjGen_gluedGraph_off_diag (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [Nontrivial (GluedVertex H)]
    [DecidableRel G.Adj] [DecidablePred (· ∈ H)]
    [DecidableRel (gluedGraph G H).Adj] {i j : Fin 2} (hij : i ≠ j) :
    fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
      (gluedFuzzyPart H) i j =
      (2 / ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)) *
        ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
          ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ)) := by
  have : DecidableEq V := Classical.decEq V
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hproj := fuzzyProjMeasure_gluedGraph G hG hH
  rw [fuzzyProjGen_apply_of_ne _ _ _ hij, hproj]
  simp only [uniformFinTwo_apply, one_div, inv_inv]
  set D : ℝ := ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)
  have hsum_reduce : ∀ i' j' : Fin 2, i' ≠ j' →
      ∑ u : GluedVertex H, ∑ w ∈ univ.erase u,
        gluedFuzzyPart H u i' * gluedFuzzyPart H w j' *
          srwStationaryDist (gluedGraph G H) u * srwGen (gluedGraph G H) u w =
      (1 / D) *
        ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
          ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ)) := by
    intro i' j' hi'j'
    have hterm : ∀ u : GluedVertex H,
        ∑ w ∈ univ.erase u,
          gluedFuzzyPart H u i' * gluedFuzzyPart H w j' *
            srwStationaryDist (gluedGraph G H) u * srwGen (gluedGraph G H) u w =
        (1 / D) * ∑ w : GluedVertex H,
          if (gluedGraph G H).Adj u w then
            gluedFuzzyPart H u i' * gluedFuzzyPart H w j' else 0 := by
      intro u
      rw [mul_sum, ← add_sum_erase _ _ (mem_univ u)]
      have hself : (if (gluedGraph G H).Adj u u then
          gluedFuzzyPart H u i' * gluedFuzzyPart H u j' else 0) = 0 := by
        simp
      rw [hself, mul_zero, zero_add]
      refine sum_congr rfl fun w hw ↦ ?_
      have huw : u ≠ w := Ne.symm (mem_erase.mp hw).1
      rw [mul_assoc (gluedFuzzyPart H u i' * gluedFuzzyPart H w j'),
        srwStationaryDist_mul_srwGen (gluedGraph G H) hdeg huw]
      dsimp only [D]
      split_ifs <;> ring
    simp only [hterm, ← mul_sum]
    congr 1
    let sH : Finset (GluedVertex H) :=
      (univ.filter (fun x : V ↦ x ∈ H)).image (fun x ↦ gluedMk H x 0)
    let s0 : Finset (GluedVertex H) :=
      (univ.filter (fun x : V ↦ x ∉ H)).image (fun x ↦ gluedMk H x i')
    let s1 : Finset (GluedVertex H) :=
      (univ.filter (fun x : V ↦ x ∉ H)).image (fun x ↦ gluedMk H x j')
    have huniv : (univ : Finset (GluedVertex H)) = sH ∪ (s0 ∪ s1) := by
      ext u
      simp only [mem_univ, true_iff, mem_union, mem_image, mem_filter, true_and, sH, s0, s1]
      obtain ⟨x, k, rfl⟩ := exists_gluedMk u
      by_cases hxH : x ∈ H
      · exact Or.inl ⟨x, hxH, gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hxH⟩)⟩
      · have hcases : k = i' ∨ k = j' := by
          fin_cases i' <;> fin_cases j' <;> fin_cases k <;> simp_all
        rcases hcases with rfl | rfl
        · exact Or.inr (Or.inl ⟨x, hxH, rfl⟩)
        · exact Or.inr (Or.inr ⟨x, hxH, rfl⟩)
    have hdisj01 : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      simp only [mem_image, mem_filter, mem_univ, true_and, s0, s1] at hu0 hu1
      obtain ⟨x, hxH, rfl⟩ := hu0
      obtain ⟨y, _, heq⟩ := hu1
      obtain ⟨_, heq_ij⟩ := (gluedMk_inj_of_not_mem hxH).mp heq.symm
      exact hi'j' heq_ij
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
    have hinj0 : Set.InjOn (fun x : V ↦ gluedMk H x i') (univ.filter (fun x : V ↦ x ∉ H)) :=
      fun _ _ _ _ h ↦ congrArg (gluedBase H) h
    have hinj1 : Set.InjOn (fun x : V ↦ gluedMk H x j') (univ.filter (fun x : V ↦ x ∉ H)) :=
      fun _ _ _ _ h ↦ congrArg (gluedBase H) h
    have hsum_univ : (∑ u : GluedVertex H,
        ∑ w : GluedVertex H, (if (gluedGraph G H).Adj u w then
          gluedFuzzyPart H u i' * gluedFuzzyPart H w j' else 0)) =
        ∑ u ∈ sH ∪ (s0 ∪ s1),
          ∑ w : GluedVertex H, (if (gluedGraph G H).Adj u w then
            gluedFuzzyPart H u i' * gluedFuzzyPart H w j' else 0) := by
      rw [← huniv]
    rw [hsum_univ, sum_union hdisjH, sum_union hdisj01]
    simp only [sH, s0, s1, sum_image hinjH, sum_image hinj0, sum_image hinj1]
    have hs1_zero : ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H),
        ∑ w : GluedVertex H, (if (gluedGraph G H).Adj (gluedMk H x j') w then
          gluedFuzzyPart H (gluedMk H x j') i' * gluedFuzzyPart H w j' else 0) = 0 := by
      refine sum_eq_zero fun x hx ↦ sum_eq_zero fun w _ ↦ ?_
      have hxH : x ∉ H := (mem_filter.mp hx).2
      simp [gluedFuzzyPart_mk_not_mem hxH, hi'j'.symm]
    have hsH_val : ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H),
        ∑ w : GluedVertex H, (if (gluedGraph G H).Adj (gluedMk H x 0) w then
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H w j' else 0) =
        (1 / 2 : ℝ) * ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      have hxH : x ∈ H := (mem_filter.mp hx).2
      rw [← sum_filter]
      have hfilt : (univ.filter fun w : GluedVertex H ↦ (gluedGraph G H).Adj (gluedMk H x 0) w) =
          (G.neighborFinset x ×ˢ (univ : Finset (Fin 2))).image
            (fun p : V × Fin 2 ↦ gluedMk H p.1 p.2) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, mem_neighborFinset,
          and_true, Prod.exists]
        constructor
        · intro hadj
          obtain ⟨y, k, rfl⟩ := exists_gluedMk w
          rcases (gluedGraph_adj_mk_iff G H x y 0 k).mp hadj with ⟨hxy, _⟩ | ⟨_, hxnot, _⟩
          · exact ⟨y, k, hxy, rfl⟩
          · exact absurd hxH hxnot
        · rintro ⟨y, k, hxy, rfl⟩
          exact (gluedGraph_adj_mk_iff G H x y 0 k).mpr (Or.inl ⟨hxy, Or.inr (Or.inl hxH)⟩)
      have hinj_nb : Set.InjOn (fun p : V × Fin 2 ↦ gluedMk H p.1 p.2)
          (G.neighborFinset x ×ˢ (univ : Finset (Fin 2))) := by
        rintro ⟨y₁, k₁⟩ hp₁ ⟨y₂, k₂⟩ hp₂ heq
        rw [Set.mem_prod, Finset.mem_coe, mem_neighborFinset] at hp₁ hp₂
        have hy₁H : y₁ ∉ H := fun hy₁ ↦ hH hxH hy₁ hp₁.1
        obtain ⟨rfl, rfl⟩ := (gluedMk_inj_of_not_mem hy₁H).mp heq
        rfl
      rw [hfilt, sum_image (by simpa [Finset.coe_product] using hinj_nb), sum_product]
      dsimp only
      simp_rw [Fin.sum_univ_two]
      have hnb_sum : ∀ y ∈ G.neighborFinset x,
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H (gluedMk H y i') j' +
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H (gluedMk H y j') j' = 1 / 2 := by
        intro y hy
        have hyH : y ∉ H := fun hy' ↦ hH hxH hy' (by rw [mem_neighborFinset] at hy; exact hy)
        rw [gluedFuzzyPart_mk_mem hxH, gluedFuzzyPart_mk_not_mem hyH,
          gluedFuzzyPart_mk_not_mem hyH, ite_eq_right_iff.mpr (fun h ↦ absurd h hi'j'),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        ring
      have hswap_fin2 : ∀ y : V,
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H (gluedMk H y 0) j' +
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H (gluedMk H y 1) j' =
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H (gluedMk H y i') j' +
          gluedFuzzyPart H (gluedMk H x 0) i' * gluedFuzzyPart H (gluedMk H y j') j' := by
        intro y
        fin_cases i' <;> fin_cases j'
        · exact absurd rfl hi'j'
        · rfl
        · exact add_comm _ _
        · exact absurd rfl hi'j'
      simp_rw [hswap_fin2]
      rw [sum_congr rfl hnb_sum, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      ring
    have hs0_val : ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H),
        ∑ w : GluedVertex H, (if (gluedGraph G H).Adj (gluedMk H x i') w then
          gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H w j' else 0) =
        ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ) +
          (1 / 2 : ℝ) * ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ) := by
      have hrow : ∀ x ∈ univ.filter (fun x : V ↦ x ∉ H),
          ∑ w : GluedVertex H, (if (gluedGraph G H).Adj (gluedMk H x i') w then
            gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H w j' else 0) =
          1 + (1 / 2 : ℝ) * ((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)).card := by
        intro x hx
        have hxH : x ∉ H := (mem_filter.mp hx).2
        rw [← sum_filter]
        let f_nb : V → GluedVertex H := fun h ↦ gluedMk H h 0
        have hsub :
            ((univ.filter fun w : GluedVertex H ↦
              (gluedGraph G H).Adj (gluedMk H x i') w).filter
              fun w : GluedVertex H ↦
                gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H w j' ≠ 0) =
            insert (gluedMk H x j')
              (((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)).image f_nb) := by
          ext w
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_neighborFinset,
            f_nb]
          constructor
          · rintro ⟨hadj, hnz⟩
            obtain ⟨y, k, rfl⟩ := exists_gluedMk w
            rcases (gluedGraph_adj_mk_iff G H x y i' k).mp hadj with ⟨hxy, hcond⟩ | ⟨rfl, _, hik⟩
            · by_cases hyH : y ∈ H
              · exact Or.inr ⟨y, ⟨hxy, hyH⟩, gluedMk_eq_iff.mpr (Or.inr ⟨rfl, hyH⟩)⟩
              · exfalso
                apply hnz
                rcases hcond with rfl | hxH' | hyH'
                · simp [gluedFuzzyPart_mk_not_mem hyH, hi'j']
                · exact absurd hxH' hxH
                · exact absurd hyH' hyH
            · have hkj : k = j' := by
                fin_cases i' <;> fin_cases j' <;> fin_cases k <;> simp_all
              subst hkj
              exact Or.inl rfl
          · rintro (rfl | ⟨h, ⟨hxy, hhH⟩, rfl⟩)
            · refine ⟨(gluedGraph_adj_diff_copy G H hi'j').mpr (Or.inr ⟨rfl, hxH⟩), ?_⟩
              simp [gluedFuzzyPart_mk_not_mem hxH]
            · refine ⟨(gluedGraph_adj_mk_iff G H x h i' 0).mpr
                (Or.inl ⟨hxy, Or.inr (Or.inr hhH)⟩), ?_⟩
              rw [gluedFuzzyPart_mk_not_mem hxH, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
                gluedFuzzyPart_mk_mem hhH]
              norm_num
        have hsum_nz : ∑ w ∈ univ.filter (fun w : GluedVertex H ↦
            (gluedGraph G H).Adj (gluedMk H x i') w),
            gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H w j' =
            ∑ w ∈ (univ.filter fun w : GluedVertex H ↦
              (gluedGraph G H).Adj (gluedMk H x i') w).filter
              (fun w : GluedVertex H ↦
                gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H w j' ≠ 0),
              gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H w j' := by
          symm
          refine sum_subset (filter_subset _ _) fun w _ hw ↦ ?_
          rw [mem_filter, not_and, not_not] at hw
          exact hw ‹_›
        rw [hsum_nz, hsub]
        have hnotmem : gluedMk H x j' ∉
            ((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)).image f_nb := by
          simp only [mem_image, mem_filter, mem_neighborFinset, f_nb]
          rintro ⟨h, ⟨_, hhH⟩, heq⟩
          have hxh : x = h := congrArg (gluedBase H) heq.symm
          exact hxH (hxh ▸ hhH)
        have hinj_f : Set.InjOn f_nb ((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)) :=
          fun _ _ _ _ h ↦ congrArg (gluedBase H) h
        rw [sum_insert hnotmem, sum_image hinj_f]
        have h1 :
            gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H (gluedMk H x j') j' = 1 := by
          simp [gluedFuzzyPart_mk_not_mem hxH]
        have h2 : ∑ h ∈ (G.neighborFinset x).filter (fun h : V ↦ h ∈ H),
            gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H (f_nb h) j' =
            (1 / 2 : ℝ) * (((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)).card : ℝ) := by
          have hterm_h : ∀ h ∈ (G.neighborFinset x).filter (fun h : V ↦ h ∈ H),
              gluedFuzzyPart H (gluedMk H x i') i' * gluedFuzzyPart H (f_nb h) j' = 1 / 2 := by
            intro h hh
            have hhH : h ∈ H := (mem_filter.mp hh).2
            dsimp only [f_nb]
            rw [gluedFuzzyPart_mk_not_mem hxH, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
              gluedFuzzyPart_mk_mem hhH]
            ring
          rw [sum_congr rfl hterm_h, sum_const, nsmul_eq_mul]
          ring
        rw [h1, h2]
      rw [sum_congr rfl hrow, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
      congr 1
      congr 1
      have hdouble : ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H),
          (((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)).card : ℝ) =
          ∑ h ∈ univ.filter (fun h : V ↦ h ∈ H), (G.degree h : ℝ) := by
        norm_cast
        have hcard_nb : ∀ x : V,
            ((G.neighborFinset x).filter (fun h : V ↦ h ∈ H)).card =
            ∑ y : V, if y ∈ G.neighborFinset x ∧ y ∈ H then 1 else 0 := by
          intro x
          rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
          congr 1
          ext y
          simp [and_comm]
        simp_rw [hcard_nb]
        rw [sum_comm]
        have hswap_sum : ∑ y : V, ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H),
            (if y ∈ G.neighborFinset x ∧ y ∈ H then 1 else 0) =
            ∑ h ∈ univ.filter (fun h : V ↦ h ∈ H), G.degree h := by
          rw [← sum_filter_add_sum_filter_not univ (fun y : V ↦ y ∈ H)]
          have hnotH_zero : ∑ y ∈ univ.filter (fun y : V ↦ y ∉ H),
              ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H),
                (if y ∈ G.neighborFinset x ∧ y ∈ H then 1 else 0) = 0 := by
            refine sum_eq_zero fun y hy ↦ sum_eq_zero fun x _ ↦ ?_
            have hyH : y ∉ H := (mem_filter.mp hy).2
            simp [hyH]
          rw [hnotH_zero, add_zero]
          refine sum_congr rfl fun h hh ↦ ?_
          have hhH : h ∈ H := (mem_filter.mp hh).2
          have hcnt : ∑ x ∈ univ.filter (fun x : V ↦ x ∉ H),
              (if h ∈ G.neighborFinset x ∧ h ∈ H then 1 else 0) =
              (G.neighborFinset h).card := by
            simp only [hhH, and_true, ← sum_filter]
            rw [Finset.card_eq_sum_ones]
            congr 1
            ext x
            simp only [mem_filter, mem_univ, true_and, mem_neighborFinset, G.adj_comm]
            exact ⟨fun hx' ↦ hx'.2, fun hadj ↦ ⟨fun hxH' ↦ hH hhH hxH' hadj, hadj⟩⟩
          rw [hcnt, card_neighborFinset_eq_degree]
        exact hswap_sum
      rw [hdouble]
    rw [hsH_val, hs0_val, hs1_zero]
    ring
  rw [hsum_reduce i j hij]
  ring

/-- The projected generator $\hat{Q}$ on `Fin 2` equals `twoStateGen q_hat` where
$q_{\mathrm{hat}} = \frac{2}{D_{\mathcal{G}}} (\sum_{x \in H} d_G(x) + |V \setminus H|)$. -/
theorem fuzzyProjGen_gluedGraph_eq_twoStateGen (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [Nontrivial (GluedVertex H)]
    [DecidableRel G.Adj] [DecidablePred (· ∈ H)]
    [DecidableRel (gluedGraph G H).Adj] :
    fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
      (gluedFuzzyPart H) =
      twoStateGen ((2 / ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)) *
        ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
          ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ))) := by
  funext i j
  by_cases hij : i = j
  · subst hij
    rw [fuzzyProjGen_apply_self]
    fin_cases i
    · have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
      change -∑ k ∈ univ.erase (0 : Fin 2),
          fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
            (gluedFuzzyPart H) 0 k = _
      rw [herase, sum_singleton, fuzzyProjGen_gluedGraph_off_diag G hG hH (by decide)]
      simp
    · have herase : (univ.erase (1 : Fin 2)) = {0} := by decide
      change -∑ k ∈ univ.erase (1 : Fin 2),
          fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
            (gluedFuzzyPart H) 1 k = _
      rw [herase, sum_singleton, fuzzyProjGen_gluedGraph_off_diag G hG hH (by decide)]
      simp
  · rw [fuzzyProjGen_gluedGraph_off_diag G hG hH hij]
    simp [hij]

/-- Existence of positive functions with strictly positive variance and entropy on any finite
probability space with two distinct points. -/
private lemma exists_pos_var_and_ent {W : Type*} [Fintype W]
    {π : W → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u₀ u₁ : W} (hu01 : u₀ ≠ u₁) :
    (∃ f : W → ℝ, (∀ x, 0 < f x) ∧ 0 < variance π f) ∧
    (∃ f : W → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f) := by
  have : DecidableEq W := Classical.decEq W
  let f : W → ℝ := fun x ↦ if x = u₀ then 2 else 1
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  refine ⟨⟨f, hf_pos, ?_⟩, ⟨f, hf_pos, ?_⟩⟩
  · rw [variance_eq_half_sum hπ]
    refine mul_pos (by norm_num) ?_
    have hterm_nn : ∀ x y : W, 0 ≤ π x * π y * (f x - f y) ^ 2 :=
      fun x y ↦ mul_nonneg (mul_nonneg (hπ_pos x).le (hπ_pos y).le) (sq_nonneg _)
    have hpos_pair : 0 < π u₀ * π u₁ * (f u₀ - f u₁) ^ 2 := by
      have hf0 : f u₀ = 2 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hf1 : f u₁ = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hu01.symm
      rw [hf0, hf1]
      exact mul_pos (mul_pos (hπ_pos u₀) (hπ_pos u₁)) (by norm_num)
    exact lt_of_lt_of_le hpos_pair
      ((single_le_sum (fun y _ ↦ hterm_nn u₀ y) (mem_univ u₁)).trans
        (single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ hterm_nn x y) (mem_univ u₀)))
  · set m : ℝ := expectation π f
    have hm_pos : 0 < m := expectation_pos hπ hπ_pos hf_pos
    have hm_lt_two : m < 2 := by
      have hle : ∀ x : W, π x * f x ≤ π x * 2 := by
        intro x
        refine mul_le_mul_of_nonneg_left ?_ (hπ_pos x).le
        dsimp only [f]; split_ifs <;> norm_num
      have hlt : π u₁ * f u₁ < π u₁ * 2 := by
        have hf1 : f u₁ = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hu01.symm
        rw [hf1]
        exact mul_lt_mul_of_pos_left (by norm_num) (hπ_pos u₁)
      have hsum_lt := Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨u₁, mem_univ u₁, hlt⟩
      change ∑ x : W, π x * f x < ∑ x : W, π x * 2 at hsum_lt
      rw [← sum_mul, hπ.sum_eq_one, one_mul] at hsum_lt
      exact hsum_lt
    have hent_eq : entropy π f =
        ∑ x : W, π x * m * ((f x / m) * Real.log (f x / m) - (f x / m - 1)) := by
      rw [entropy_def, expectation_def, expectation_def]
      have hid : ∑ x : W, π x * m * ((f x / m) * Real.log (f x / m) - (f x / m - 1)) =
          ∑ x : W, (π x * (f x * Real.log (f x)) - π x * f x * Real.log m -
            (π x * f x - π x * m)) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [Real.log_div (hf_pos x).ne' hm_pos.ne']
        field_simp [hm_pos.ne']
      rw [hid]
      simp only [sum_sub_distrib, ← sum_mul, hπ.sum_eq_one, one_mul]
      change (∑ x : W, π x * (f x * Real.log (f x))) - m * Real.log m =
        (∑ x : W, π x * (f x * Real.log (f x))) - m * Real.log m - (m - m)
      ring
    rw [hent_eq]
    have hterm_nn : ∀ x : W,
        0 ≤ π x * m * ((f x / m) * Real.log (f x / m) - (f x / m - 1)) := by
      intro x
      refine mul_nonneg (mul_nonneg (hπ_pos x).le hm_pos.le) ?_
      set r : ℝ := f x / m
      have hr : 0 < r := div_pos (hf_pos x) hm_pos
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
      rw [one_div, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) hr.le
      have hcancel : r * -(r⁻¹ - 1) = r - 1 := by field_simp [hr.ne']; ring
      linarith
    have hpos_u0 : 0 < π u₀ * m * ((f u₀ / m) * Real.log (f u₀ / m) - (f u₀ / m - 1)) := by
      refine mul_pos (mul_pos (hπ_pos u₀) hm_pos) ?_
      have hf0 : f u₀ = 2 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hf0]
      set r : ℝ := 2 / m
      have hr : 1 < r := (one_lt_div hm_pos).mpr hm_lt_two
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hinv_ne : r⁻¹ ≠ 1 := inv_ne_one.mpr hr.ne'
      have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hr_pos) hinv_ne
      rw [Real.log_inv] at hlog
      have hmul := mul_lt_mul_of_pos_left (neg_lt.mp hlog) hr_pos
      have hcancel : r * -(r⁻¹ - 1) = r - 1 := by field_simp [hr_pos.ne']; ring
      linarith
    exact lt_of_lt_of_le hpos_u0 (single_le_sum (fun x _ ↦ hterm_nn x) (mem_univ u₀))

/-- Shared setup bundle for the simple random walk and two-class fuzzy decomposition on
`gluedGraph G H` when `V \ H` is nonempty. -/
private lemma gluedGraph_walk_bundle (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} [DecidableRel G.Adj]
    [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) :
    have : Nonempty V := hG.nonempty
    IsMarkovGenerator (srwGen (gluedGraph G H)) ∧
    IsReversibleMeasure (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H)) ∧
    IsProbDist (srwStationaryDist (gluedGraph G H)) ∧
    (∀ u : GluedVertex H, 0 < srwStationaryDist (gluedGraph G H) u) ∧
    IsFuzzyPartition (gluedFuzzyPart H) ∧
    (∃ f : GluedVertex H → ℝ, (∀ u, 0 < f u) ∧
      0 < variance (srwStationaryDist (gluedGraph G H)) f) ∧
    (∃ f : GluedVertex H → ℝ, (∀ u, 0 < f u) ∧
      0 < entropy (srwStationaryDist (gluedGraph G H)) f) ∧
    0 ≤ (2 / ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)) *
      ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
        ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ)) ∧
    (2 / ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)) *
      ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
        ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ)) ≠ 0 ∧
    (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ) ≠ 0 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀, hv₀⟩ := id hne
  have hv₀H : v₀ ∉ H := (mem_filter.mp hv₀).2
  have hu01 : gluedMk H v₀ 0 ≠ gluedMk H v₀ 1 := fun heq ↦
    absurd ((gluedMk_inj_of_not_mem hv₀H).mp heq).2 (by decide)
  have : Nonempty (GluedVertex H) := ⟨gluedMk H v₀ 0⟩
  have : Nontrivial (GluedVertex H) := ⟨⟨gluedMk H v₀ 0, gluedMk H v₀ 1, hu01⟩⟩
  have ha := isFuzzyPartition_gluedFuzzyPart (V := V) H
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hπ_pos : ∀ u, 0 < srwStationaryDist (gluedGraph G H) u :=
    srwStationaryDist_pos (gluedGraph G H) hdeg
  have hD : 0 < ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ) :=
    sum_pos (fun u _ ↦ Nat.cast_pos.mpr (hdeg u)) univ_nonempty
  have hπ := isProbDist_srwStationaryDist (gluedGraph G H) hD
  have hQ := isMarkovGenerator_srwGen (gluedGraph G H) hdeg
  have hrev := isReversibleMeasure_srwGen (gluedGraph G H) hdeg
  obtain ⟨hex_var, hex_ent⟩ := exists_pos_var_and_ent hπ hπ_pos hu01
  set qhat : ℝ := (2 / ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)) *
    ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
      ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ))
  have hqhat_nn : 0 ≤ qhat := by dsimp only [qhat]; positivity
  have hqhat_ne : qhat ≠ 0 := by
    dsimp only [qhat]
    have hcard : 0 < ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
    have hsum_nn : 0 ≤ ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ) :=
      sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    positivity
  set M : ℝ := Nat.cast ((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1))
  have hM_ne : M ≠ 0 := by
    dsimp only [M]
    have hle : G.degree v₀ + 1 ≤
        (univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) :=
      Finset.le_sup' (fun v ↦ G.degree v + 1) hv₀
    exact Nat.cast_ne_zero.mpr (by omega)
  exact ⟨hQ, hrev, hπ, hπ_pos, ha, hex_var, hex_ent, hqhat_nn, hqhat_ne, hM_ne⟩

private lemma nontrivial_gluedVertex_of_filter_nonempty {H : Set V}
    [DecidablePred fun x ↦ x ∉ H]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) :
    Nontrivial (GluedVertex H) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀H : v₀ ∉ H := (mem_filter.mp hv₀).2
  exact ⟨⟨gluedMk H v₀ 0, gluedMk H v₀ 1, fun h ↦
    absurd ((gluedMk_inj_of_not_mem hv₀H).mp h).2 (by decide)⟩⟩

/-- Exact coupling quality $\chi$ of `gluedBlockCoupling G H` (Example 2.1, lines 250–256):
$\chi = \frac{1}{\hat{Q}(0, 1) (\max_{v \in V \setminus H} d_G(v) + 1)}$ whenever
$V \setminus H$ is nonempty. -/
theorem couplingQuality_gluedBlockCoupling (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [DecidableEq V] [DecidableRel G.Adj]
    [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) :
    couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
      (gluedFuzzyPart H) (gluedBlockCoupling G H) =
      1 / (fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) 0 1 *
        (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ)) := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial (GluedVertex H) := nontrivial_gluedVertex_of_filter_nonempty (H := H) hne
  obtain ⟨hQ, _, _, hπ_pos, ha, _, _, _, _, _⟩ := gluedGraph_walk_bundle G hG hne
  obtain ⟨v₀, hv₀⟩ := id hne
  have hv₀H : v₀ ∉ H := (mem_filter.mp hv₀).2
  have hκ := isBlockCoupling_gluedBlockCoupling G hG hH
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hproj := fuzzyProjMeasure_gluedGraph G hG hH
  set D : ℝ := ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)
  have hD_pos : 0 < D := sum_pos (fun u _ ↦ Nat.cast_pos.mpr (hdeg u)) univ_nonempty
  set qhat : ℝ := fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
    (gluedFuzzyPart H) 0 1
  have hqhat_pos : 0 < qhat := by
    dsimp only [qhat]
    rw [fuzzyProjGen_gluedGraph_off_diag G hG hH (by decide)]
    have hcard : 0 < ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
    have hsum_nn : 0 ≤ ∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ) :=
      sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    positivity
  set M : ℕ := (univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1)
  have hM_pos : 0 < (M : ℝ) := by
    have hle : G.degree v₀ + 1 ≤ M := Finset.le_sup' (fun v ↦ G.degree v + 1) hv₀
    exact Nat.cast_pos.mpr (by omega)
  have hQ_symm : ∀ {i j : Fin 2}, i ≠ j →
      fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) i j = qhat := by
    intro i j hij
    dsimp only [qhat]
    rw [fuzzyProjGen_gluedGraph_off_diag G hG hH hij,
      fuzzyProjGen_gluedGraph_off_diag G hG hH (by decide)]
  have hge : 1 / (qhat * (M : ℝ)) ≤
      couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) (gluedBlockCoupling G H) := by
    let u₀ : FuzzyBlock (gluedFuzzyPart H) 0 :=
      ⟨gluedMk H v₀ 0, by simp [mem_fuzzyClass, hv₀H]⟩
    let w₀ : FuzzyBlock (gluedFuzzyPart H) 1 :=
      ⟨gluedMk H v₀ 1, by simp [mem_fuzzyClass, hv₀H]⟩
    have hex : ∃ (i j : Fin 2) (u : FuzzyBlock (gluedFuzzyPart H) i)
        (w : FuzzyBlock (gluedFuzzyPart H) j),
        i ≠ j ∧ 0 < fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
          (gluedFuzzyPart H) i j ∧ u.1 ≠ w.1 ∧ 0 < gluedBlockCoupling G H i j u w := by
      refine ⟨0, 1, u₀, w₀, by decide, hqhat_pos, ?_, ?_⟩
      · intro heq
        exact absurd ((gluedMk_inj_of_not_mem hv₀H).mp heq).2 (by decide)
      · dsimp only [gluedBlockCoupling, u₀, w₀]
        have hne1 : ¬(gluedMk H v₀ 0 = gluedMk H v₀ 1 ∧ gluedBase H (gluedMk H v₀ 0) ∈ H) :=
          fun h ↦ hv₀H (by simpa using h.2)
        have hc2 : gluedBase H (gluedMk H v₀ 0) = gluedBase H (gluedMk H v₀ 1) ∧
            gluedBase H (gluedMk H v₀ 0) ∉ H ∧ (0 : Fin 2) ≠ 1 :=
          ⟨rfl, hv₀H, by decide⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
        exact mul_pos (by norm_num) (hπ_pos _)
    refine le_couplingQuality hπ_pos ha hex fun i j u w hij _hQij huw hkuw ↦ ?_
    have hcond : gluedBase H u.1 = gluedBase H w.1 ∧ gluedBase H u.1 ∉ H ∧ i ≠ j := by
      dsimp only [gluedBlockCoupling] at hkuw
      by_cases h1 : u.1 = w.1 ∧ gluedBase H u.1 ∈ H
      · exact absurd h1.1 huw
      · simp only [h1, ↓reduceIte] at hkuw
        split_ifs at hkuw with hc2
        · exact hc2
        · linarith
    obtain ⟨v, k, hux⟩ := exists_gluedMk u.1
    have hvH : v ∉ H := by
      have hb := hcond.2.1
      rwa [hux, gluedBase_mk] at hb
    have hk_eq : k = i := by
      have hmem := u.2
      rw [mem_fuzzyClass, hux, gluedFuzzyPart_mk_not_mem hvH] at hmem
      by_contra hki; simp [hki] at hmem
    have hu_eq : u.1 = gluedMk H v i := by rw [hux, hk_eq]
    obtain ⟨v', m, hwy⟩ := exists_gluedMk w.1
    have hvv' : v = v' := by
      have hb := hcond.1
      rw [hux, hwy, gluedBase_mk, gluedBase_mk] at hb
      exact hb
    subst hvv'
    have hm_eq : m = j := by
      have hmem := w.2
      rw [mem_fuzzyClass, hwy, gluedFuzzyPart_mk_not_mem hvH] at hmem
      by_contra hmi; simp [hmi] at hmem
    have hw_eq : w.1 = gluedMk H v j := by rw [hwy, hm_eq]
    have ha_u : gluedFuzzyPart H u.1 i = 1 := by
      rw [hu_eq, gluedFuzzyPart_mk_not_mem hvH]; simp
    have ha_w : gluedFuzzyPart H w.1 j = 1 := by
      rw [hw_eq, gluedFuzzyPart_mk_not_mem hvH]; simp
    have hadj : (gluedGraph G H).Adj u.1 w.1 := by
      rw [hu_eq, hw_eq]
      exact (gluedGraph_adj_diff_copy G H hij).mpr (Or.inr ⟨rfl, hvH⟩)
    have hπQ : srwStationaryDist (gluedGraph G H) u.1 * srwGen (gluedGraph G H) u.1 w.1 =
        1 / D := by
      rw [srwStationaryDist_mul_srwGen (gluedGraph G H) hdeg huw,
        ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    have hκ_val : gluedBlockCoupling G H i j u w =
        2 * srwStationaryDist (gluedGraph G H) u.1 := by
      dsimp only [gluedBlockCoupling]
      have hne1 : ¬(u.1 = w.1 ∧ gluedBase H u.1 ∈ H) := fun h ↦ huw h.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hdeg_u : ((gluedGraph G H).degree u.1 : ℝ) = (G.degree v : ℝ) + 1 := by
      rw [hu_eq]
      have hd := degree_gluedGraph G hH v i
      simp only [hvH, ↓reduceIte] at hd
      have hd' : (gluedGraph G H).degree (gluedMk H v i) = G.degree v + 1 := by convert hd
      exact_mod_cast hd'
    have hle_M : (G.degree v : ℝ) + 1 ≤ (M : ℝ) := by
      have hv_mem : v ∈ univ.filter (fun x : V ↦ x ∉ H) := mem_filter.mpr ⟨mem_univ v, hvH⟩
      exact_mod_cast Finset.le_sup' (fun x ↦ G.degree x + 1) hv_mem
    rw [ha_u, ha_w, one_mul, one_mul, hπQ, hproj, hQ_symm hij, hκ_val]
    simp only [uniformFinTwo_apply, srwStationaryDist_def, hdeg_u]
    change 1 / (qhat * (M : ℝ)) * (1 / 2) * qhat * (2 * (((G.degree v : ℝ) + 1) / D)) ≤ 1 / D
    have hcancel : 1 / (qhat * (M : ℝ)) * (1 / 2) * qhat *
        (2 * (((G.degree v : ℝ) + 1) / D)) =
        ((G.degree v : ℝ) + 1) / ((M : ℝ) * D) := by
      field_simp [hqhat_pos.ne', hM_pos.ne', hD_pos.ne']
    rw [hcancel, div_le_div_iff₀ (mul_pos hM_pos hD_pos) hD_pos]
    nlinarith
  have hle : couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
      (gluedFuzzyPart H) (gluedBlockCoupling G H) ≤ 1 / (qhat * (M : ℝ)) := by
    obtain ⟨v_max, hv_mem, hv_eq⟩ :=
      Finset.exists_mem_eq_sup' hne (fun v ↦ G.degree v + 1)
    have hvH : v_max ∉ H := (mem_filter.mp hv_mem).2
    let u_max : FuzzyBlock (gluedFuzzyPart H) 0 :=
      ⟨gluedMk H v_max 0, by simp [mem_fuzzyClass, hvH]⟩
    let w_max : FuzzyBlock (gluedFuzzyPart H) 1 :=
      ⟨gluedMk H v_max 1, by simp [mem_fuzzyClass, hvH]⟩
    have huw : u_max.1 ≠ w_max.1 := fun heq ↦
      absurd ((gluedMk_inj_of_not_mem hvH).mp heq).2 (by decide)
    have hspec := couplingQuality_spec hQ hπ_pos ha hκ (by decide : (0 : Fin 2) ≠ 1)
      hqhat_pos u_max w_max huw
    have ha_u : gluedFuzzyPart H u_max.1 0 = 1 := by
      simp [u_max, gluedFuzzyPart_mk_not_mem hvH]
    have ha_w : gluedFuzzyPart H w_max.1 1 = 1 := by
      simp [w_max, gluedFuzzyPart_mk_not_mem hvH]
    have hadj : (gluedGraph G H).Adj u_max.1 w_max.1 :=
      (gluedGraph_adj_diff_copy G H (by decide : (0 : Fin 2) ≠ 1)).mpr (Or.inr ⟨rfl, hvH⟩)
    have hπQ : srwStationaryDist (gluedGraph G H) u_max.1 *
        srwGen (gluedGraph G H) u_max.1 w_max.1 = 1 / D := by
      rw [srwStationaryDist_mul_srwGen (gluedGraph G H) hdeg huw,
        ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    have hκ_val : gluedBlockCoupling G H 0 1 u_max w_max =
        2 * srwStationaryDist (gluedGraph G H) u_max.1 := by
      dsimp only [gluedBlockCoupling, u_max, w_max]
      have hne1 : ¬(gluedMk H v_max 0 = gluedMk H v_max 1 ∧
          gluedBase H (gluedMk H v_max 0) ∈ H) :=
        fun h ↦ hvH (by simpa using h.2)
      have hc2 : gluedBase H (gluedMk H v_max 0) = gluedBase H (gluedMk H v_max 1) ∧
          gluedBase H (gluedMk H v_max 0) ∉ H ∧ (0 : Fin 2) ≠ 1 :=
        ⟨rfl, hvH, by decide⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
    have hdeg_max : ((gluedGraph G H).degree u_max.1 : ℝ) = (M : ℝ) := by
      dsimp only [u_max, M]
      have hd := degree_gluedGraph G hH v_max 0
      simp only [hvH, ↓reduceIte] at hd
      have hd' : (gluedGraph G H).degree (gluedMk H v_max 0) = G.degree v_max + 1 := by
        convert hd
      exact congrArg Nat.cast (hd'.trans hv_eq.symm)
    rw [ha_u, ha_w, one_mul, one_mul, hπQ, hproj, hκ_val] at hspec
    simp only [uniformFinTwo_apply, srwStationaryDist_def, hdeg_max] at hspec
    change couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
      (gluedFuzzyPart H) (gluedBlockCoupling G H) * (1 / 2) * qhat * (2 * ((M : ℝ) / D)) ≤
      1 / D at hspec
    rw [le_div_iff₀ (mul_pos hqhat_pos hM_pos)]
    have hcancel : couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) (gluedBlockCoupling G H) * (1 / 2) * qhat * (2 * ((M : ℝ) / D)) =
        (couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
          (gluedFuzzyPart H) (gluedBlockCoupling G H) * (qhat * (M : ℝ))) / D := by
      ring
    rw [hcancel, div_le_div_iff₀ hD_pos hD_pos] at hspec
    nlinarith
  exact le_antisymm hle hge

end ProjectedGenAndQuality

/-! ### 4. Functional Inequality Lower Bounds for Glued Graphs (Example 2.1) -/

section GluedGraphInequalities

variable {V : Type*} [Fintype V]

private lemma gluedGraph_proj_quality_mul (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [DecidableEq V] [DecidableRel G.Adj]
    [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) (c : ℝ) :
    couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) (gluedBlockCoupling G H) *
      (c * fuzzyProjGen (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) 0 1) =
      c / (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ) := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial (GluedVertex H) := nontrivial_gluedVertex_of_filter_nonempty (H := H) hne
  obtain ⟨_, _, _, _, _, _, _, _, hqhat_ne, hM_ne⟩ := gluedGraph_walk_bundle G hG hne
  rw [couplingQuality_gluedBlockCoupling G hG hH hne,
    fuzzyProjGen_gluedGraph_off_diag G hG hH (by decide)]
  set qhat : ℝ := (2 / ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ)) *
    ((∑ x ∈ univ.filter (fun x : V ↦ x ∈ H), (G.degree x : ℝ)) +
      ((univ.filter (fun x : V ↦ x ∉ H)).card : ℝ))
  set M : ℝ := Nat.cast ((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1))
  field_simp [hqhat_ne, hM_ne]

private lemma gluedGraph_proj_min_le (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [DecidableEq V] [DecidableRel G.Adj]
    [DecidablePred (· ∈ H)] [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty)
    {c cProj cWalk : ℝ} {cBlock : Fin 2 → ℝ}
    (hproj_eq : cProj = c * fuzzyProjGen (srwGen (gluedGraph G H))
      (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) 0 1)
    (hdecomp : min
      (couplingQuality (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H))
        (gluedFuzzyPart H) (gluedBlockCoupling G H) * cProj)
      (univ.inf' univ_nonempty cBlock) ≤ cWalk) :
    min (c / (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ))
      (univ.inf' univ_nonempty cBlock) ≤ cWalk := by
  rw [hproj_eq, gluedGraph_proj_quality_mul G hG hH hne c] at hdecomp
  exact hdecomp

/-- Lower bound on the Poincaré constant $\lambda(Q)$ of the simple random walk on `gluedGraph G H`
(Example 2.1, line 259):
$\lambda(Q) \ge \min \left\{ \frac{2}{\max_{v \in V \setminus H} d_G(v) + 1},
  \min_{i \in \mathrm{Fin}\,2} \lambda(Q_i) \right\}$. -/
theorem gluedGraph_poincare_bound (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [DecidableRel G.Adj] [DecidablePred (· ∈ H)]
    [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) :
    min (2 / (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ))
      (univ.inf' univ_nonempty fun i : Fin 2 ↦
        poincareConstant (fuzzyRestrGen (srwGen (gluedGraph G H)) (gluedFuzzyPart H) i)
          (fuzzyBlockMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) i)) ≤
      poincareConstant (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H)) := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nontrivial (GluedVertex H) := nontrivial_gluedVertex_of_filter_nonempty (H := H) hne
  obtain ⟨hQ, hrev, hπ, hπ_pos, ha, hex_var, _, hqhat_nn, _, _⟩ := gluedGraph_walk_bundle G hG hne
  exact gluedGraph_proj_min_le G hG hH hne
    (by rw [fuzzyProjMeasure_gluedGraph G hG hH, fuzzyProjGen_gluedGraph_eq_twoStateGen G hG hH,
      poincareConstant_twoStateGen hqhat_nn]; simp)
    (fuzzy_decomposition_poincare hQ hrev hπ hπ_pos ha
      (isBlockCoupling_gluedBlockCoupling G hG hH) hex_var)

/-- Lower bound on the modified log-Sobolev constant $\alpha(Q)$ of the simple random walk on
`gluedGraph G H` (Example 2.1, line 261):
$\alpha(Q) \ge \min \left\{ \frac{4}{\max_{v \in V \setminus H} d_G(v) + 1},
  \min_{i \in \mathrm{Fin}\,2} \alpha(Q_i) \right\} \ge
  \min \left\{ \frac{2}{\max_{v \in V \setminus H} d_G(v) + 1},
  \min_{i \in \mathrm{Fin}\,2} \alpha(Q_i) \right\}$. -/
theorem gluedGraph_mlsi_bound (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [DecidableRel G.Adj] [DecidablePred (· ∈ H)]
    [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) :
    min (4 / (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ))
      (univ.inf' univ_nonempty fun i : Fin 2 ↦
        mlsiConstant (fuzzyRestrGen (srwGen (gluedGraph G H)) (gluedFuzzyPart H) i)
          (fuzzyBlockMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) i)) ≤
      mlsiConstant (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H)) := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nontrivial (GluedVertex H) := nontrivial_gluedVertex_of_filter_nonempty (H := H) hne
  obtain ⟨hQ, hrev, hπ, hπ_pos, ha, _, hex_ent, hqhat_nn, _, _⟩ := gluedGraph_walk_bundle G hG hne
  exact gluedGraph_proj_min_le G hG hH hne
    (by rw [fuzzyProjMeasure_gluedGraph G hG hH, fuzzyProjGen_gluedGraph_eq_twoStateGen G hG hH,
      mlsiConstant_twoStateGen hqhat_nn]; simp)
    (fuzzy_decomposition_mlsi hQ hrev hπ hπ_pos ha
      (isBlockCoupling_gluedBlockCoupling G hG hH) hex_ent)

/-- Corrected lower bound on the log-Sobolev constant $\rho(Q)$ of the simple random walk on
`gluedGraph G H` (repairing Example 2.1, line 261):
$\rho(Q) \ge \min \left\{ \frac{1}{\max_{v \in V \setminus H} d_G(v) + 1},
  \min_{i \in \mathrm{Fin}\,2} \rho(Q_i) \right\}$. -/
theorem gluedGraph_lsi_bound (G : SimpleGraph V) (hG : G.Connected)
    {H : Set V} (hH : IsIndepVertexSet G H) [DecidableRel G.Adj] [DecidablePred (· ∈ H)]
    [DecidableRel (gluedGraph G H).Adj]
    (hne : (univ.filter (fun x : V ↦ x ∉ H)).Nonempty) :
    min (1 / (((univ.filter (fun x : V ↦ x ∉ H)).sup' hne (fun v ↦ G.degree v + 1) : ℕ) : ℝ))
      (univ.inf' univ_nonempty fun i : Fin 2 ↦
        lsiConstant (fuzzyRestrGen (srwGen (gluedGraph G H)) (gluedFuzzyPart H) i)
          (fuzzyBlockMeasure (srwStationaryDist (gluedGraph G H)) (gluedFuzzyPart H) i)) ≤
      lsiConstant (srwGen (gluedGraph G H)) (srwStationaryDist (gluedGraph G H)) := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nontrivial (GluedVertex H) := nontrivial_gluedVertex_of_filter_nonempty (H := H) hne
  obtain ⟨hQ, hrev, hπ, hπ_pos, ha, _, hex_ent, hqhat_nn, _, _⟩ := gluedGraph_walk_bundle G hG hne
  exact gluedGraph_proj_min_le G hG hH hne
    (by rw [fuzzyProjMeasure_gluedGraph G hG hH, fuzzyProjGen_gluedGraph_eq_twoStateGen G hG hH,
      lsiConstant_twoStateGen hqhat_nn]; simp)
    (fuzzy_decomposition_lsi hQ hrev hπ hπ_pos ha
      (isBlockCoupling_gluedBlockCoupling G hG hH) hex_ent)

end GluedGraphInequalities

end Papers.arxiv_2410_17301
