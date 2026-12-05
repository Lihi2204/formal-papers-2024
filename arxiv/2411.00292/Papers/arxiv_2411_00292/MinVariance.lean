module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.SimpleGraph.LineGraphInvariants
public import PaperLib.Combinatorics.TopologicalIndex.Ratio
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2411_00292.Defs
public import Papers.arxiv_2411_00292.TridiagonalInv

import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.OneSubdivision
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Minimum Variance of Laplacian Eigenvalues and De Caen Tree Bounds

Formalization of Section 4 (main part) of Fallat, Gupta, and Lin (`arXiv:2411.00292`, `IEPL.tex`
lines 875–1161): trace variance identities (`rem:varformula`), $p_2(A) = w^\top M_2 w$
(`prop:m2formula`), unconstrained quadratic minimization and eligibility (`prop:mvsol`), exact
minimum variance for line-regular (`prop:linereg`), regular ($K_n, C_n$), and semiregular
bipartite ($K_{1, n-1}$) graphs, eligibility and $\mathrm{mv}(P_n) \to 2$ (`thm:pathamv`),
combinatorial Laplacian variance (`prop:onemv`), de Caen's inequality, and unique star/path
extremality over trees.

## Formalization notes

This module builds directly on canonical `PaperLib` carriers: line-graph degree and regularity
identities `SimpleGraph.degree_lineGraph_eq` and
`SimpleGraph.isRegularOfDegree_lineGraph_of_isRegularOfDegree`, the path-line-graph isomorphism
`SimpleGraph.lineGraphPathGraphIso` (`PaperLib.Combinatorics.SimpleGraph.LineGraphInvariants`),
semiregular bipartite graphs `SimpleGraph.IsSemiregularBipartite`
(`PaperLib.Combinatorics.TopologicalIndex.Ratio`), and `1`-subdivisions
`SimpleGraph.oneSubdivision` / `SimpleGraph.OneSubdivVertex`
(`PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph` and
`PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.OneSubdivision`).

In `IEPL.tex` (`arXiv:2411.00292`, Section 4, biregular-graph corollary and proof, lines 1039 and
1044), the edge count of a $(p, q)$-semiregular bipartite graph on $n$ vertices is written as
$m = \frac{pq}{(p+q)^2} n^2$ (matching $|E(G)|$ only when $p + q = n$, as in complete bipartite
graphs). For a general $(p, q)$-semiregular bipartite graph with $ap = bq = m$ and $a + b = n$,
the edge count is $m = \frac{pq}{p+q} n$ (`card_edgeFinset_of_isSemiregularBipartite`), with which
the stated formula for $\mathrm{mv}(G)$ holds (`minVariance_of_isSemiregularBipartite`,
`minVariance_of_isSemiregularBipartite_eq`). The `1`-subdivision of $K_4$ (`k4OneSubdivision`,
defined as `(⊤ : SimpleGraph (Fin 4)).oneSubdivision`) provides a connected $(3, 2)$-semiregular
bipartite graph on $10$ vertices with $12$ edges rather than $24$
(`k4OneSubdivision_edge_formula_counterexample`), and minimum variance `20 / 9` rather than
`-88 / 9` (`k4OneSubdivision_minVariance_formula_counterexample`).
-/

public section

namespace Papers.arxiv_2411_00292

open Filter Finset Matrix SimpleGraph
open scoped Topology

/-! ### Trace variance formulas (`rem:varformula`) and basic upper bound -/

section VarianceFormulas

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma multiset_erase_zero_sum (s : Multiset ℝ) : (s.erase 0).sum = s.sum := by
  by_cases h0 : (0 : ℝ) ∈ s
  · simpa using congrArg Multiset.sum (Multiset.cons_erase h0)
  · rw [Multiset.erase_of_notMem h0]

private lemma multiset_erase_zero_sum_sq (s : Multiset ℝ) :
    ((s.erase 0).map (· ^ 2)).sum = (s.map (· ^ 2)).sum := by
  by_cases h0 : (0 : ℝ) ∈ s
  · have h := congrArg (fun m : Multiset ℝ ↦ (m.map (· ^ 2)).sum) (Multiset.cons_erase h0)
    simp only [Multiset.map_cons, Multiset.sum_cons, zero_pow two_ne_zero, zero_add] at h; exact h
  · rw [Multiset.erase_of_notMem h0]

/-- For any `A ∈ S_L(G)`, `lapMean A = A.trace / (n - 1)`. -/
theorem lapMean_eq_trace_div {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : MemGenLaplacian G A) :
    lapMean A = A.trace / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [lapMean_def, multiset_erase_zero_sum, sum_charpoly_roots hA.isHermitian]

/-- For any `A ∈ S_L(G)`, `lapP2 A = (A ^ 2).trace`. -/
theorem lapP2_eq_trace_sq {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : MemGenLaplacian G A) :
    lapP2 A = (A ^ 2).trace := by
  rw [lapP2_def, multiset_erase_zero_sum_sq, sum_sq_charpoly_roots hA.isHermitian]

/-- Remark `rem:varformula` (first part): `Var(A) = p_2(A) / (n - 1) - E(A)^2`. -/
theorem lapVar_eq_lapP2_div_sub_sq {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hn : 2 ≤ Fintype.card V) (hA : MemGenLaplacian G A) :
    lapVar A = lapP2 A / ((Fintype.card V - 1 : ℕ) : ℝ) - (lapMean A) ^ 2 := by
  have h0mem : (0 : ℝ) ∈ A.charpoly.roots := Multiset.count_pos.mp <| by
    rw [hA.count_zero_charpoly_roots]
    have : Nonempty G.ConnectedComponent :=
      ⟨G.connectedComponentMk (Classical.choice (Fintype.card_pos_iff.mp (by omega)))⟩
    exact Nat.card_pos
  set s := A.charpoly.roots.erase 0; set μ := lapMean A; set d := ((Fintype.card V - 1 : ℕ) : ℝ)
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : s.card = Fintype.card V - 1 := by
    rw [Multiset.card_erase_of_mem h0mem, card_charpoly_roots hA.isHermitian, Nat.pred_eq_sub_one]
  have hsum : s.sum = d * μ := by
    rw [show μ = s.sum / d from lapMean_def A, mul_div_cancel₀ _ hd_ne]
  have hexp : (s.map (fun r ↦ (r - μ) ^ 2)).sum =
      (s.map (· ^ 2)).sum - 2 * μ * s.sum + (s.card : ℝ) * μ ^ 2 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, ih]; ring
  rw [lapVar_def, lapP2_def]
  change (s.map (fun r ↦ (r - μ) ^ 2)).sum / d = (s.map (· ^ 2)).sum / d - μ ^ 2
  rw [hexp, hcard, show ((Fintype.card V - 1 : ℕ) : ℝ) = d from rfl, hsum]; field_simp; ring

/-- Remark `rem:varformula` (second part): for `A ∈ S_L^s(G)`,
`Var(A) = tr(A^2) / (n - 1) - (2m / (n - 1))^2`. -/
theorem lapVar_eq_trace_sq_div_sub_of_memSizeNorm {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Matrix V V ℝ} (hn : 2 ≤ Fintype.card V) (hA : MemSizeNormGenLaplacian G A) :
    lapVar A =
      (A ^ 2).trace / ((Fintype.card V - 1 : ℕ) : ℝ) -
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨hgen, htr⟩ := memSizeNormGenLaplacian_iff.mp hA
  rw [lapVar_eq_lapP2_div_sub_sq hn hgen, lapP2_eq_trace_sq hgen, lapMean_eq_trace_div hgen, htr]

/-- The combinatorial Laplacian `G.lapMatrix ℝ` belongs to $\mathcal{S}_L^s(G)$. -/
theorem lapMatrix_memSizeNormGenLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    MemSizeNormGenLaplacian G (G.lapMatrix ℝ) :=
  memSizeNormGenLaplacian_iff.mpr ⟨lapMatrix_memGenLaplacian G, by
    rw [← weightedLaplacian_one, trace_weightedLaplacian]; simp [SimpleGraph.edgeFinset_card]⟩

/-- A weighted Laplacian with positive edge weights summing to `|E(G)|` lies in
$\mathcal{S}_L^s(G)$. -/
theorem weightedLaplacian_memSizeNormGenLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 < w e)
    (hsum : ∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)) :
    MemSizeNormGenLaplacian G (weightedLaplacian G w) :=
  memSizeNormGenLaplacian_iff.mpr ⟨weightedLaplacian_memGenLaplacian G hw,
    by rw [trace_weightedLaplacian, hsum]⟩

/-- Basic inequality `mv(G) ≤ var_1(G)` (`IEPL.tex:917`). -/
theorem minVariance_le_combLapVar (G : SimpleGraph V) [DecidableRel G.Adj] :
    minVariance G ≤ combLapVar G :=
  minVariance_def G ▸ combLapVar_def G ▸ csInf_le ⟨0, fun _ ⟨A, _, h⟩ ↦ h ▸ lapVar_nonneg A⟩
    ⟨G.lapMatrix ℝ, lapMatrix_memSizeNormGenLaplacian G, rfl⟩

/-- A graph with no edges has minimum variance `0`. -/
theorem minVariance_eq_zero_of_edgeFinset_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hE : G.edgeFinset = ∅) :
    minVariance G = 0 := by
  have hge : 0 ≤ minVariance G := minVariance_def G ▸ le_csInf
    ⟨lapVar (G.lapMatrix ℝ), G.lapMatrix ℝ, lapMatrix_memSizeNormGenLaplacian G, rfl⟩
    (by rintro _ ⟨A, _, rfl⟩; exact lapVar_nonneg A)
  have hzero : G.lapMatrix ℝ = 0 := by
    rw [← weightedLaplacian_one]
    have hno : ∀ i j : V, ¬G.Adj i j := fun i j h ↦ by
      have hmem : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h
      rw [hE] at hmem; exact Finset.notMem_empty _ hmem
    ext i j; by_cases hij : i = j
    · subst hij; rw [weightedLaplacian_apply_diag]; simp [hno]
    · rw [weightedLaplacian_apply_of_not_adj G 1 hij (hno i j)]; rfl
  have hcomb : combLapVar G = 0 := by
    rw [combLapVar_def, lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn
      (lapMatrix_memSizeNormGenLaplacian G), hzero, hE]; simp
  linarith [minVariance_le_combLapVar G]

end VarianceFormulas

/-! ### Quadratic form formula $p_2(A) = w^\top M_2 w$ (`prop:m2formula`) -/

section M2Formula

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isSymm_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) : (weightedLaplacian G w).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj j i
    · rw [weightedLaplacian_apply_of_adj G w hadj, weightedLaplacian_apply_of_adj G w hadj.symm,
        show (⟨s(j, i), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) =
          ⟨s(i, j), G.mem_edgeSet.mpr hadj.symm⟩ from Subtype.ext Sym2.eq_swap]
    · rw [weightedLaplacian_apply_of_not_adj G w (Ne.symm hij) hadj,
        weightedLaplacian_apply_of_not_adj G w hij (fun h ↦ hadj h.symm)]

private lemma weightedLaplacian_diag_eq_sum_incident (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (i : V) :
    weightedLaplacian G w i i = ∑ e : G.edgeSet, if i ∈ (e : Sym2 V) then w e else 0 := by
  classical
  rw [weightedLaplacian_apply_diag, ← Finset.sum_filter,
    show (∑ k : V, if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ G.Adj i k),
          if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0 by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : G.Adj i k <;> simp [h]]
  refine Finset.sum_bij (fun k hk ↦ ⟨s(i, k), G.mem_edgeSet.mpr (Finset.mem_filter.mp hk).2⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left i k⟩)
    (fun k₁ hk₁ k₂ _ heq ↦ (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (·.2)
      fun ⟨_, h2⟩ ↦ absurd h2.symm (G.ne_of_adj (Finset.mem_filter.mp hk₁).2))
    (fun ⟨e, hemem⟩ he ↦ by
      obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_edgeSet.mp hemem⟩, rfl⟩)
    (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])

private lemma lineGraphM2_quadForm_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) :
    w ⬝ᵥ (lineGraphM2 G *ᵥ w) =
      2 * (w ⬝ᵥ w) + ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then w e else 0) ^ 2 := by
  classical
  have hsq : ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then w e else 0) ^ 2 =
      ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, w e₁ * w e₂ *
        (∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : ℝ) else 0) := by
    simp_rw [sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;> simp [h1, h2]
  have hcnt : ∀ e₁ e₂ : G.edgeSet,
      (∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : ℝ) else 0) =
        (if e₁ = e₂ then 2 else 0) + (if G.lineGraph.Adj e₁ e₂ then 1 else 0) := fun e₁ e₂ ↦ by
    by_cases heq : e₁ = e₂
    · subst heq; simp only [↓reduceIte, G.lineGraph.loopless.irrefl e₁, add_zero, and_self]
      rcases e₁ with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      rw [← Finset.sum_filter, show Finset.univ.filter (fun x : V ↦ x ∈ s(u, v)) = {u, v} by
        ext x; simp [Sym2.mem_iff], Finset.sum_pair (G.ne_of_adj (G.mem_edgeSet.mp he))]; norm_num
    · simp only [heq, ↓reduceIte, zero_add]
      by_cases hadj : G.lineGraph.Adj e₁ e₂
      · obtain ⟨_, v₀, hv1, hv2⟩ := G.lineGraph_adj_iff_exists.mp hadj
        simp only [hadj, ↓reduceIte]
        exact (Finset.sum_eq_single v₀ (fun v _ hv ↦ by
          simp [show ¬(v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) from fun ⟨h1, h2⟩ ↦
            heq (Subtype.ext (Sym2.eq_of_ne_mem hv h1 hv1 h2 hv2))])
          (fun h ↦ absurd (Finset.mem_univ v₀) h)).trans (by simp [hv1, hv2])
      · simp only [hadj, ↓reduceIte]
        exact Finset.sum_eq_zero fun v _ ↦ by
          simp [show ¬(v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) from fun ⟨h1, h2⟩ ↦
            hadj (G.lineGraph_adj_iff_exists.mpr ⟨heq, v, h1, h2⟩)]
  rw [hsq]; simp_rw [hcnt, dotProduct, mulVec, dotProduct, Finset.mul_sum, lineGraphM2_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e₁ _ ↦ by
    rw [show 2 * (w e₁ * w e₁) = ∑ e₂ : G.edgeSet, if e₁ = e₂ then 2 * (w e₁ * w e₂) else 0 by simp,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e₂ _ ↦ by
      by_cases h1 : e₁ = e₂ <;> by_cases h2 : G.lineGraph.Adj e₁ e₂ <;> simp [h1, h2] <;> ring

/-- For any edge-weight vector `w : G.edgeSet → ℝ`,
`tr((weightedLaplacian G w)^2) = wᵀ M_2 w`. -/
theorem trace_weightedLaplacian_sq (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) :
    ((weightedLaplacian G w) ^ 2).trace = w ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
  have hsymm := isSymm_weightedLaplacian G w
  have htr : ((weightedLaplacian G w) ^ 2).trace =
      (∑ i : V, (weightedLaplacian G w i i) ^ 2) +
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, (weightedLaplacian G w i j) ^ 2 := by
    rw [sq, Matrix.trace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_apply]; rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by rw [hsymm.apply j i, sq])
  have hoff : (∑ i : V, ∑ j ∈ Finset.univ.erase i, (weightedLaplacian G w i j) ^ 2) =
      2 * (w ⬝ᵥ w) := by
    have htr2 : (weightedLaplacian G (fun e ↦ w e ^ 2)).trace =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, (weightedLaplacian G w i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, weightedLaplacian_apply_diag]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase _ _ (mem_univ i)]; simp only [G.loopless.irrefl i, ↓reduceDIte,
          zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ by
          by_cases hadj : G.Adj i j
          · simp [weightedLaplacian_apply_of_adj G w hadj, hadj]
          · simp [weightedLaplacian_apply_of_not_adj G w (Finset.mem_erase.mp hj).1.symm hadj, hadj]
    rw [← htr2, trace_weightedLaplacian]; simp [dotProduct, sq]
  rw [htr, hoff, lineGraphM2_quadForm_eq, add_comm]
  exact congrArg (2 * (w ⬝ᵥ w) + ·)
    (Finset.sum_congr rfl fun i _ ↦ by rw [weightedLaplacian_diag_eq_sum_incident])

/-- Proposition `prop:m2formula`: `p_2(weightedLaplacian G w) = wᵀ M_2 w`. -/
theorem lapP2_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) :
    lapP2 (weightedLaplacian G w) = w ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedLaplacian G w)
  rw [lapP2_def, multiset_erase_zero_sum_sq, sum_sq_charpoly_roots hH, trace_weightedLaplacian_sq]

end M2Formula

/-! ### Unconstrained quadratic minimization and eligibility (`prop:mvsol`) -/

section UnconstrainedMin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unconstrained minimizer $w_0 = k M_2^{-1} \mathbf{1}$ with
$k = m / (\mathbf{1}^\top M_2^{-1} \mathbf{1})$ of Proposition `prop:mvsol`. -/
noncomputable def approxMinWeight (G : SimpleGraph V) [DecidableRel G.Adj] : G.edgeSet → ℝ :=
  ((G.edgeFinset.card : ℝ) / ((1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ 1))) •
    ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ))

/-- Definitional equation for `approxMinWeight`. -/
theorem approxMinWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    approxMinWeight G =
      ((G.edgeFinset.card : ℝ) / ((1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ 1))) •
        ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) := by rfl

private lemma lineGraphM2_mulVec_approxMinWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    lineGraphM2 G *ᵥ approxMinWeight G =
      ((G.edgeFinset.card : ℝ) / ((1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ 1))) •
        (1 : G.edgeSet → ℝ) := by
  rw [approxMinWeight_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2 G)),
    Matrix.one_mulVec]

/-- The sum of the entries of `approxMinWeight G` equals `|E(G)|`. -/
theorem sum_approxMinWeight (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    ∑ e : G.edgeSet, approxMinWeight G e = (G.edgeFinset.card : ℝ) := by
  rw [approxMinWeight_def]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [show ∑ e : G.edgeSet, ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) e =
      (1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) by simp [dotProduct],
    div_mul_cancel₀ _ (one_dotProduct_inv_lineGraphM2_pos G hE).ne']

/-- Value of the quadratic form at `approxMinWeight G`: `w₀ᵀ M_2 w₀ = m^2 / (1ᵀ M_2⁻¹ 1)`. -/
theorem quadForm_approxMinWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    approxMinWeight G ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) =
      (G.edgeFinset.card : ℝ) ^ 2 /
        ((1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ))) := by
  rw [lineGraphM2_mulVec_approxMinWeight, dotProduct_smul, smul_eq_mul,
    show approxMinWeight G ⬝ᵥ (1 : G.edgeSet → ℝ) = (G.edgeFinset.card : ℝ) by
      simpa [dotProduct] using sum_approxMinWeight G hE]; ring

/-- Completing-the-square identity for `w` with `∑ e, w e = |E(G)|`. -/
theorem quadForm_sub_approxMinWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {w : G.edgeSet → ℝ}
    (hw : ∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)) :
    w ⬝ᵥ (lineGraphM2 G *ᵥ w) - approxMinWeight G ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) =
      (w - approxMinWeight G) ⬝ᵥ (lineGraphM2 G *ᵥ (w - approxMinWeight G)) := by
  have hcross1 : w ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) =
      approxMinWeight G ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) := by
    rw [lineGraphM2_mulVec_approxMinWeight, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, show w ⬝ᵥ (1 : G.edgeSet → ℝ) = (G.edgeFinset.card : ℝ) by
        simpa [dotProduct] using hw,
      show approxMinWeight G ⬝ᵥ (1 : G.edgeSet → ℝ) = (G.edgeFinset.card : ℝ) by
        simpa [dotProduct] using sum_approxMinWeight G hE]
  have hcross2 : approxMinWeight G ⬝ᵥ (lineGraphM2 G *ᵥ w) =
      w ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [(isSymm_lineGraphM2 G).apply j i]; ring
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross2, hcross1]; ring

/-- Proposition `prop:mvsol` (minimum): `approxMinWeight G` minimizes `wᵀ M_2 w` subject to
`∑ e, w e = |E(G)|`. -/
theorem quadForm_approxMinWeight_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {w : G.edgeSet → ℝ}
    (hw : ∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)) :
    approxMinWeight G ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) ≤ w ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
  have hnn : 0 ≤ (w - approxMinWeight G) ⬝ᵥ (lineGraphM2 G *ᵥ (w - approxMinWeight G)) := by
    simpa using (posDef_lineGraphM2 G).posSemidef.dotProduct_mulVec_nonneg (w - approxMinWeight G)
  linarith [quadForm_sub_approxMinWeight G hE hw]

/-- Proposition `prop:mvsol` (uniqueness): equality holds iff `w = approxMinWeight G`. -/
theorem quadForm_eq_approxMinWeight_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {w : G.edgeSet → ℝ}
    (hw : ∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)) :
    w ⬝ᵥ (lineGraphM2 G *ᵥ w) = approxMinWeight G ⬝ᵥ (lineGraphM2 G *ᵥ approxMinWeight G) ↔
      w = approxMinWeight G := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpos : 0 < (w - approxMinWeight G) ⬝ᵥ (lineGraphM2 G *ᵥ (w - approxMinWeight G)) := by
    simpa using (posDef_lineGraphM2 G).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith [quadForm_sub_approxMinWeight G hE hw]

/-- Proposition `prop:mvsol` (lower bound): `amv(G) ≤ mv(G)`. -/
theorem approxMinVariance_le_minVariance (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hE : G.edgeFinset.Nonempty) :
    approxMinVariance G ≤ minVariance G := by
  refine minVariance_def G ▸ le_csInf ⟨lapVar (G.lapMatrix ℝ), G.lapMatrix ℝ,
    lapMatrix_memSizeNormGenLaplacian G, rfl⟩ fun _ ⟨A, hA, hEq⟩ ↦ ?_
  subst hEq; obtain ⟨hgen, htr⟩ := memSizeNormGenLaplacian_iff.mp hA
  obtain ⟨w, _, rfl⟩ := (memGenLaplacian_iff_exists_pos_weight G A).mp hgen
  have hsum : ∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ) := by
    rw [trace_weightedLaplacian] at htr; linarith
  have hquad := (quadForm_approxMinWeight G hE).symm ▸ quadForm_approxMinWeight_le G hE hsum
  rw [lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn hA, trace_weightedLaplacian_sq,
    approxMinVariance_def, mul_comm ((Fintype.card V - 1 : ℕ) : ℝ), ← div_div]
  linarith [div_le_div_of_nonneg_right hquad (Nat.cast_nonneg (Fintype.card V - 1))]

/-- Proposition `prop:mvsol` (equality): if `M_2⁻¹ 1` is entrywise nonnegative, then
`mv(G) = amv(G)`. -/
theorem minVariance_eq_approxMinVariance_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hE : G.edgeFinset.Nonempty)
    (hnn : ∀ e : G.edgeSet, 0 ≤ ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) e) :
    minVariance G = approxMinVariance G := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (approxMinVariance_le_minVariance G hn hE)
  set w₀ := approxMinWeight G
  have hw0_nn : ∀ e : G.edgeSet, 0 ≤ w₀ e := fun e ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _)
    (one_dotProduct_inv_lineGraphM2_pos G hE).le) (hnn e)
  set C : ℝ := ((1 - w₀) ⬝ᵥ (lineGraphM2 G *ᵥ (1 - w₀))) / ((Fintype.card V - 1 : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := div_nonneg (by simpa using
    (posDef_lineGraphM2 G).posSemidef.dotProduct_mulVec_nonneg (1 - w₀)) (Nat.cast_nonneg _)
  set ε : ℝ := min (1 / 2 : ℝ) (δ / (C + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε * (C + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  let wε : G.edgeSet → ℝ := (1 - ε) • w₀ + ε • (1 : G.edgeSet → ℝ)
  have hwε_pos : ∀ e : G.edgeSet, 0 < wε e := fun e ↦ by
    simp only [wε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    nlinarith [hw0_nn e]
  have hwε_sum : ∑ e : G.edgeSet, wε e = (G.edgeFinset.card : ℝ) := by
    simp only [wε, w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_approxMinWeight G hE, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← SimpleGraph.edgeFinset_card]; ring
  have hAε := weightedLaplacian_memSizeNormGenLaplacian G hwε_pos hwε_sum
  have hmv_le : minVariance G ≤ lapVar (weightedLaplacian G wε) := minVariance_def G ▸
    csInf_le ⟨0, fun _ ⟨A, _, h⟩ ↦ h ▸ lapVar_nonneg A⟩ ⟨_, hAε, rfl⟩
  have hquad_diff : wε ⬝ᵥ (lineGraphM2 G *ᵥ wε) - w₀ ⬝ᵥ (lineGraphM2 G *ᵥ w₀) =
      ε ^ 2 * ((1 - w₀) ⬝ᵥ (lineGraphM2 G *ᵥ (1 - w₀))) := by
    rw [quadForm_sub_approxMinWeight G hE hwε_sum, show wε - w₀ = ε • ((1 : G.edgeSet → ℝ) - w₀) by
        ext e; simp only [wε, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        ring,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hvar_diff : lapVar (weightedLaplacian G wε) - approxMinVariance G = ε ^ 2 * C := by
    rw [lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn hAε, trace_weightedLaplacian_sq,
      approxMinVariance_def, mul_comm ((Fintype.card V - 1 : ℕ) : ℝ), ← div_div,
      ← quadForm_approxMinWeight G hE]
    dsimp only [C]; linear_combination hquad_diff / ((Fintype.card V - 1 : ℕ) : ℝ)
  nlinarith

/-- Corollary of Proposition `prop:mvsol`: every eligible graph with at least one edge satisfies
`mv(G) = amv(G)`. -/
theorem minVariance_eq_approxMinVariance_of_isEligible (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hE : G.edgeFinset.Nonempty) (hel : IsEligible G) :
    minVariance G = approxMinVariance G :=
  minVariance_eq_approxMinVariance_of_nonneg G hn hE fun e ↦ ((isEligible_iff G).mp hel e).le

end UnconstrainedMin

/-! ### Line-regular, regular, and biregular graphs (`prop:linereg` & corollaries) -/

section LineRegularAndCorollaries

variable {V : Type*} [Fintype V]

private lemma lineGraphM2_inv_mulVec_one_of_lineGraph_regular [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.lineGraph.LocallyFinite] {r : ℕ}
    (hreg : G.lineGraph.IsRegularOfDegree r) :
    (lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ) = ((4 + (r : ℝ))⁻¹) • (1 : G.edgeSet → ℝ) := by
  classical
  have hmul : lineGraphM2 G *ᵥ (1 : G.edgeSet → ℝ) = (4 + (r : ℝ)) • (1 : G.edgeSet → ℝ) := by
    ext e
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul,
      lineGraphM2_apply, Finset.sum_add_distrib]
    rw [show (∑ e' : G.edgeSet, if e = e' then (4 : ℝ) else 0) = 4 by simp, Finset.sum_boole,
      show Finset.univ.filter (fun e' : G.edgeSet ↦ G.lineGraph.Adj e e') =
        G.lineGraph.neighborFinset e by ext e'; simp [SimpleGraph.mem_neighborFinset],
      SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq e]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2 G)
  have hmul' : (4 + (r : ℝ)) • ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) = (1 : G.edgeSet → ℝ) :=
    by rw [← Matrix.mulVec_smul, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  simpa [smul_smul, inv_mul_cancel₀ (by positivity : (4 : ℝ) + r ≠ 0)] using
    congrArg (((4 + (r : ℝ))⁻¹) • ·) hmul'

/-- Proposition `prop:linereg` (eligibility): a graph with `r`-regular line graph is eligible. -/
theorem isEligible_of_lineGraph_isRegularOfDegree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.lineGraph.LocallyFinite] {r : ℕ}
    (hreg : G.lineGraph.IsRegularOfDegree r) : IsEligible G := by
  rw [isEligible_iff]; intro e; rw [lineGraphM2_inv_mulVec_one_of_lineGraph_regular hreg]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]; positivity

/-- Proposition `prop:linereg`: exact minimum variance of a graph with `r`-regular line graph. -/
theorem minVariance_of_lineGraph_isRegularOfDegree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.lineGraph.LocallyFinite] (hn : 2 ≤ Fintype.card V) {r : ℕ}
    (hreg : G.lineGraph.IsRegularOfDegree r) :
    minVariance G =
      (G.edgeFinset.card : ℝ) * (4 + (r : ℝ)) / ((Fintype.card V - 1 : ℕ) : ℝ) -
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hE | hE
  · rw [minVariance_eq_zero_of_edgeFinset_empty hn hE, hE]; simp
  · rw [minVariance_eq_approxMinVariance_of_isEligible G hn hE
      (isEligible_of_lineGraph_isRegularOfDegree G hreg), approxMinVariance_def,
      lineGraphM2_inv_mulVec_one_of_lineGraph_regular hreg,
      show (1 : G.edgeSet → ℝ) ⬝ᵥ (((4 + (r : ℝ))⁻¹) • (1 : G.edgeSet → ℝ)) =
        (G.edgeFinset.card : ℝ) / (4 + (r : ℝ)) by
          simp [dotProduct, SimpleGraph.edgeFinset_card, div_eq_mul_inv]]
    have hm : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
    have hd : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4r : (4 : ℝ) + r ≠ 0 := by positivity
    field_simp

/-- Every `k`-regular graph is eligible (`IEPL.tex:1020-1030`). -/
theorem isEligible_of_isRegularOfDegree [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) : IsEligible G := by
  classical
  exact isEligible_of_lineGraph_isRegularOfDegree G
    (SimpleGraph.isRegularOfDegree_lineGraph_of_isRegularOfDegree G hreg)

/-- Regular-graph corollary (`IEPL.tex:1020-1030`): exact minimum variance of a `k`-regular
graph. -/
theorem minVariance_of_isRegularOfDegree [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    minVariance G =
      ((Fintype.card V : ℝ) * (k : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) *
        (1 - (k : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  classical
  have hm_nat : 2 * G.edgeFinset.card = Fintype.card V * k := by
    rw [← G.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [minVariance_eq_zero_of_edgeFinset_empty hn (Finset.card_eq_zero.mp (by omega))]; simp
  · have hlinereg : G.lineGraph.IsRegularOfDegree (2 * (k - 1)) :=
      SimpleGraph.isRegularOfDegree_lineGraph_of_isRegularOfDegree G hreg
    rw [minVariance_of_lineGraph_isRegularOfDegree G hn hlinereg,
      show (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) / 2 by
        have : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
          exact_mod_cast hm_nat
        linarith,
      show (4 : ℝ) + ((2 * (k - 1) : ℕ) : ℝ) = 2 * (k : ℝ) + 2 by
        rw [show 2 * (k - 1) = 2 * k - 2 by omega, Nat.cast_sub (by omega)]
        push_cast; ring]
    have hd : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 by
      rw [Nat.cast_sub (by omega)]; norm_num] at hd ⊢; field_simp; ring

/-- Minimum variance of the complete graph $K_n$ (`n ≥ 2`): $\mathrm{mv}(K_n) = 0$. -/
theorem minVariance_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    minVariance (⊤ : SimpleGraph (Fin n)) = 0 := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa [Fintype.card_fin] using (SimpleGraph.IsRegularOfDegree.top (V := Fin n))
  rw [minVariance_of_isRegularOfDegree (by simpa [Fintype.card_fin] using hn) hreg]
  simp [Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr (by omega) : ((n - 1 : ℕ) : ℝ) ≠ 0)]

/-- Minimum variance of the cycle graph $C_n$ (`n ≥ 3`):
$\mathrm{mv}(C_n) = \frac{2n}{n-1}(1 - \frac{2}{n-1})$. -/
theorem minVariance_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    minVariance (SimpleGraph.cycleGraph n) =
      (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (1 - 2 / ((n - 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [minVariance_of_isRegularOfDegree (by simp)
    (fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := m))]
  simp only [Fintype.card_fin, Nat.cast_ofNat]; ring

/-- Edge-count formula for a `(p, q)`-semiregular bipartite graph (`1 ≤ p`, `1 ≤ q`):
$|E(G)| = \frac{pq}{p+q} n$ (in `IEPL.tex:1039, 1044`, the formula is stated as
$\frac{pq}{(p+q)^2} n^2$; see `k4OneSubdivision_edge_formula_counterexample`). -/
theorem card_edgeFinset_of_isSemiregularBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hb : G.IsSemiregularBipartite p q) :
    (G.edgeFinset.card : ℝ) = (p * q : ℝ) / ((p : ℝ) + q) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨U, W, huniv, hbip, hU, hW⟩ := (SimpleGraph.isSemiregularBipartite_iff G p q).mp hb
  let A : Finset V := U.toFinset
  let B : Finset V := W.toFinset
  have hdisj : Disjoint A B := Set.disjoint_toFinset.mpr hbip.disjoint
  have huniv' : A ∪ B = Finset.univ := by
    ext x; simp [A, B, ← Set.mem_union, huniv]
  have hbip' : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    simpa [A, B] using hbip
  have hA : ∀ v ∈ A, G.degree v = p := fun v hv ↦ hU v (Set.mem_toFinset.mp hv)
  have hB : ∀ v ∈ B, G.degree v = q := fun v hv ↦ hW v (Set.mem_toFinset.mp hv)
  have hab' : (A.card : ℝ) + B.card = Fintype.card V := by exact_mod_cast
    (by rw [← Finset.card_union_of_disjoint hdisj, huniv', Finset.card_univ] :
      A.card + B.card = Fintype.card V)
  have hmA' : (G.edgeFinset.card : ℝ) = A.card * p := by exact_mod_cast
    (by rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip',
      Finset.sum_congr rfl hA]; simp : G.edgeFinset.card = A.card * p)
  have hmB' : (G.edgeFinset.card : ℝ) = B.card * q := by exact_mod_cast
    (by rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip',
      Finset.sum_congr rfl hB]; simp : G.edgeFinset.card = B.card * q)
  have hpq : (p : ℝ) + q ≠ 0 := by positivity
  have hmul : (G.edgeFinset.card : ℝ) * ((p : ℝ) + q) = (p * q : ℝ) * (Fintype.card V : ℝ) := by
    linear_combination (q : ℝ) * hmA' + (p : ℝ) * hmB' + (p * q : ℝ) * hab'
  field_simp; linarith

private lemma lineGraph_isRegularOfDegree_of_isSemiregularBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] [G.lineGraph.LocallyFinite] {p q : ℕ}
    (hb : G.IsSemiregularBipartite p q) :
    G.lineGraph.IsRegularOfDegree (p + q - 2) := by
  classical
  intro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  rw [show G.lineGraph.degree ⟨s(u, v), he⟩ = G.degree u + G.degree v - 2 from by
    convert SimpleGraph.degree_lineGraph_eq G huv]
  rcases hb.edge_degree_pair huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv]
  · rw [hu, hv, add_comm]

/-- Every `(p, q)`-semiregular bipartite graph is eligible (`IEPL.tex:1035-1042`). -/
theorem isEligible_of_isSemiregularBipartite [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hb : G.IsSemiregularBipartite p q) : IsEligible G := by
  classical
  exact isEligible_of_lineGraph_isRegularOfDegree G
    (lineGraph_isRegularOfDegree_of_isSemiregularBipartite hb)

/-- Biregular-graph corollary (`IEPL.tex:1035-1042`): exact minimum variance of a
`(p, q)`-semiregular bipartite graph (`1 ≤ p`, `1 ≤ q`). -/
theorem minVariance_of_isSemiregularBipartite [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hb : G.IsSemiregularBipartite p q) :
    minVariance G =
      (G.edgeFinset.card : ℝ) * ((p : ℝ) + q + 2) / ((Fintype.card V - 1 : ℕ) : ℝ) -
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  classical
  rw [minVariance_of_lineGraph_isRegularOfDegree G hn
      (lineGraph_isRegularOfDegree_of_isSemiregularBipartite hb),
    show (4 : ℝ) + ((p + q - 2 : ℕ) : ℝ) = (p : ℝ) + q + 2 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]

/-- Biregular-graph corollary in terms of vertex count (`IEPL.tex:1035-1042`, using the exact edge
count $m = \frac{pq}{p+q} n$): exact minimum variance of a `(p, q)`-semiregular bipartite graph
(`1 ≤ p`, `1 ≤ q`). -/
theorem minVariance_of_isSemiregularBipartite_eq [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hb : G.IsSemiregularBipartite p q) :
    minVariance G =
      (p : ℝ) * q * (Fintype.card V : ℝ) * ((p : ℝ) + q + 2) /
          (((p : ℝ) + q) * ((Fintype.card V - 1 : ℕ) : ℝ)) -
        (2 * (p : ℝ) * q * (Fintype.card V : ℝ) /
          (((p : ℝ) + q) * ((Fintype.card V - 1 : ℕ) : ℝ))) ^ 2 := by
  rw [minVariance_of_isSemiregularBipartite hn hp hq hb,
    card_edgeFinset_of_isSemiregularBipartite hp hq hb]
  have hpq : (p : ℝ) + q ≠ 0 := by positivity
  have hd : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Minimum variance of Mathlib's star graph `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)`
($K_{1, n-1}$, `n ≥ 2`): `mv(K_{1, n-1}) = n - 2`. -/
theorem minVariance_starGraph {n : ℕ} (hn : 2 ≤ n) :
    minVariance (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) = (n : ℝ) - 2 := by
  let v0 : Fin n := ⟨0, by omega⟩
  have hb : (SimpleGraph.starGraph v0).IsSemiregularBipartite (n - 1) 1 := by
    classical
    have hcb := SimpleGraph.completeBipartiteGraph_isSemiregularBipartite
      (V := Fin 1) (W := Fin (n - 1))
    rw [Fintype.card_fin, Fintype.card_fin] at hcb
    convert ((starGraphIsoCompleteBipartite n (by omega)).isSemiregularBipartite_iff
      (n - 1) 1).mpr hcb
  rw [minVariance_of_isSemiregularBipartite (by simpa [Fintype.card_fin] using hn)
      (by omega) le_rfl hb,
    show ((SimpleGraph.starGraph v0).edgeFinset.card : ℝ) = ((n - 1 : ℕ) : ℝ) by
      rw [card_edgeFinset_of_isSemiregularBipartite (by omega) le_rfl hb, Fintype.card_fin,
        Nat.cast_one, mul_one,
        show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))], Fintype.card_fin]
  have hd : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num]
  ring

/-- Minimum variance of Mathlib's star graph `completeBipartiteGraph (Fin 1) (Fin (n - 1))`
(`n ≥ 2`): `mv(K_{1, n-1}) = n - 2`. -/
theorem minVariance_star {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] :
    minVariance (completeBipartiteGraph (Fin 1) (Fin (n - 1))) = (n : ℝ) - 2 :=
  minVariance_iso (starGraphIsoCompleteBipartite n (by omega)) ▸ minVariance_starGraph hn

/-- The 1-subdivision of $K_4$, built on `SimpleGraph.oneSubdivision`: a connected
$(3, 2)$-semiregular bipartite graph on $10$ vertices with $12$ edges. -/
abbrev k4OneSubdivision :
    SimpleGraph (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin 4))) :=
  (⊤ : SimpleGraph (Fin 4)).oneSubdivision

private lemma card_k4OneSubdivVertex :
    Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin 4))) = 10 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_coe_set_eq,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- `k4OneSubdivision` is connected, $(3, 2)$-semiregular bipartite, has $12$ edges (matching
$\frac{pq}{p+q}n = 12$), and shows that the edge-count expression $\frac{pq}{(p+q)^2}n^2 = 24$ in
`IEPL.tex:1039, 1044` does not match general semiregular bipartite graphs. -/
theorem k4OneSubdivision_edge_formula_counterexample :
    k4OneSubdivision.Connected ∧ k4OneSubdivision.IsSemiregularBipartite 3 2 ∧
      k4OneSubdivision.edgeFinset.card = 12 ∧
      (k4OneSubdivision.edgeFinset.card : ℝ) ≠
        (3 * 2 : ℝ) / ((3 : ℝ) + 2) ^ 2 *
          (Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin 4))) : ℝ) ^ 2 := by
  classical
  have hconn : k4OneSubdivision.Connected :=
    SimpleGraph.Connected.oneSubdivision (SimpleGraph.connected_top)
  have hb : k4OneSubdivision.IsSemiregularBipartite 3 2 := by
    refine ⟨Set.range Sum.inl, Set.range Sum.inr, Set.ext fun x ↦ by cases x <;> simp,
      ⟨Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h),
        fun u v huv ↦ by cases u <;> cases v <;> simp at huv ⊢⟩,
      ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, SimpleGraph.ncard_neighborSet_oneSubdivision_inl,
        ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      simp [Fintype.card_fin]
    · rintro _ ⟨e, rfl⟩
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, SimpleGraph.ncard_neighborSet_oneSubdivision_inr]
  have hm : k4OneSubdivision.edgeFinset.card = 12 := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
      SimpleGraph.ncard_edgeSet_oneSubdivision, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨hconn, hb, hm, ?_⟩
  rw [hm, card_k4OneSubdivVertex]
  norm_num

/-- `k4OneSubdivision` also refutes substituting $m = \frac{pq}{(p+q)^2} n^2$ into
$\mathrm{mv}(G) = \frac{m(p+q+2)}{n-1} - \left(\frac{2m}{n-1}\right)^2$ (`IEPL.tex:1038-1039`):
its true minimum variance is `20 / 9`, whereas substituting $m = 24$ yields `-88 / 9`. -/
theorem k4OneSubdivision_minVariance_formula_counterexample :
    let n : ℝ := (Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin 4))) : ℝ)
    let mWrong : ℝ := (3 * 2 : ℝ) / ((3 : ℝ) + 2) ^ 2 * n ^ 2
    k4OneSubdivision.Connected ∧ k4OneSubdivision.IsSemiregularBipartite 3 2 ∧
      minVariance k4OneSubdivision = 20 / 9 ∧
      minVariance k4OneSubdivision ≠
        mWrong * ((3 : ℝ) + 2 + 2) / (n - 1) - (2 * mWrong / (n - 1)) ^ 2 := by
  obtain ⟨hconn, hb, _, _⟩ := k4OneSubdivision_edge_formula_counterexample
  have hmv : minVariance k4OneSubdivision = 20 / 9 := by
    rw [minVariance_of_isSemiregularBipartite_eq (by rw [card_k4OneSubdivVertex]; decide)
        (by omega) (by omega) hb, card_k4OneSubdivVertex]
    norm_num
  refine ⟨hconn, hb, hmv, ?_⟩
  rw [hmv, card_k4OneSubdivVertex]
  norm_num

end LineRegularAndCorollaries

/-! ### Path graph eligibility and asymptotic variance limit (`thm:pathamv`) -/

section PathAsymptotics

/-- Reindexing `lineGraphM2 (pathGraph (m + 1))` along `SimpleGraph.lineGraphPathGraphIso m`
produces `pathM2Matrix m`. -/
theorem lineGraphM2_pathGraph_reindex (m : ℕ) :
    (lineGraphM2 (SimpleGraph.pathGraph (m + 1))).reindex
        (SimpleGraph.lineGraphPathGraphIso m).toEquiv
        (SimpleGraph.lineGraphPathGraphIso m).toEquiv =
      pathM2Matrix m := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, lineGraphM2_apply, pathM2Matrix_apply]
  have heq : ((SimpleGraph.lineGraphPathGraphIso m).toEquiv.symm i =
      (SimpleGraph.lineGraphPathGraphIso m).toEquiv.symm j) ↔ i = j :=
    (SimpleGraph.lineGraphPathGraphIso m).toEquiv.symm.injective.eq_iff
  have hadj : (SimpleGraph.pathGraph (m + 1)).lineGraph.Adj
      ((SimpleGraph.lineGraphPathGraphIso m).toEquiv.symm i)
      ((SimpleGraph.lineGraphPathGraphIso m).toEquiv.symm j) ↔
      (SimpleGraph.pathGraph m).Adj i j :=
    (SimpleGraph.lineGraphPathGraphIso m).symm.map_adj_iff
  simp only [heq, hadj, SimpleGraph.pathGraph_adj]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  · have hiff : ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ↔
        ((i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1) := by omega
    by_cases h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_left h, ite_eq_left (hiff.mp h), zero_add]
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right h, ite_eq_right (mt hiff.mpr h),
        zero_add]

private lemma inv_lineGraphM2_pathGraph_reindex (m : ℕ) :
    ((lineGraphM2 (SimpleGraph.pathGraph (m + 1)))⁻¹).reindex
        (SimpleGraph.lineGraphPathGraphIso m).toEquiv
        (SimpleGraph.lineGraphPathGraphIso m).toEquiv =
      (pathM2Matrix m)⁻¹ := by
  let e := (SimpleGraph.lineGraphPathGraphIso m).toEquiv
  set M := lineGraphM2 (SimpleGraph.pathGraph (m + 1))
  have hunitG := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_lineGraphM2 (SimpleGraph.pathGraph (m + 1)))
  have hunitP := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pathM2Matrix m)
  have hmul : M⁻¹.reindex e e * pathM2Matrix m = 1 := by
    rw [← lineGraphM2_pathGraph_reindex m, show M⁻¹.reindex e e * M.reindex e e =
        (M⁻¹ * M).reindex e e by
      ext a b; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm fun k ↦ M⁻¹ (e.symm a) k * M k (e.symm b),
      Matrix.nonsing_inv_mul _ hunitG]
    ext a b
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  simpa [mul_assoc, Matrix.mul_nonsing_inv _ hunitP] using congrArg (· * (pathM2Matrix m)⁻¹) hmul

/-- Theorem `thm:pathamv` (eligibility): every path graph `P_n` (`n ≥ 2`) is eligible. -/
theorem isEligible_pathGraph {n : ℕ} (hn : 2 ≤ n) : IsEligible (SimpleGraph.pathGraph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [isEligible_iff]; intro edge; let e := (SimpleGraph.lineGraphPathGraphIso m).toEquiv
  have hrow : ((lineGraphM2 (SimpleGraph.pathGraph (m + 1)))⁻¹ *ᵥ
        (1 : (SimpleGraph.pathGraph (m + 1)).edgeSet → ℝ)) edge =
      ∑ j : Fin m, (pathM2Matrix m)⁻¹ (e edge) j := by
    rw [← inv_lineGraphM2_pathGraph_reindex m]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    have heq : (SimpleGraph.lineGraphPathGraphIso m).toEquiv.symm (e edge) = edge :=
      Equiv.symm_apply_apply e _
    simp_rw [heq]; exact (Equiv.sum_comp e.symm (fun x ↦ _)).symm
  rw [hrow]; exact sum_inv_pathM2Matrix_row_pos (e edge)

/-- Theorem `thm:pathamv` (asymptotic limit): `mv(P_n) → 2` as `n → ∞`. -/
theorem tendsto_minVariance_pathGraph :
    Tendsto (fun n ↦ minVariance (SimpleGraph.pathGraph n)) atTop (𝓝 2) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hcard_edge : ∀ m : ℕ, (SimpleGraph.pathGraph (m + 1)).edgeFinset.card = m := fun m ↦ by
    rw [SimpleGraph.edgeFinset_card]
    simpa [Fintype.card_fin] using
      Fintype.card_congr (SimpleGraph.lineGraphPathGraphIso m).toEquiv
  have hsum_inv : ∀ m : ℕ,
      (1 : (SimpleGraph.pathGraph (m + 1)).edgeSet → ℝ) ⬝ᵥ
          ((lineGraphM2 (SimpleGraph.pathGraph (m + 1)))⁻¹ *ᵥ
            (1 : (SimpleGraph.pathGraph (m + 1)).edgeSet → ℝ)) =
        ∑ i : Fin m, ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j := fun m ↦ by
    let e := (SimpleGraph.lineGraphPathGraphIso m).toEquiv
    rw [← inv_lineGraphM2_pathGraph_reindex m]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm (fun u ↦ ∑ x, (lineGraphM2 (SimpleGraph.pathGraph (m + 1)))⁻¹ u x)]
    exact Finset.sum_congr rfl fun i _ ↦ (Equiv.sum_comp e.symm fun v ↦ _).symm
  have hmv_eq : ∀ᶠ m in atTop, minVariance (SimpleGraph.pathGraph (m + 1)) =
      1 / ((∑ i : Fin m, ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j) / (m : ℝ)) - 4 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [minVariance_eq_approxMinVariance_of_isEligible _ (by simp; omega)
        (Finset.card_pos.mp (by rw [hcard_edge m]; omega)) (isEligible_pathGraph (by omega)),
      approxMinVariance_def, hcard_edge m, hsum_inv m]
    simp only [Fintype.card_fin, Nat.add_sub_cancel]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; norm_num
  have hdet_ge_one : ∀ k : ℕ, 1 ≤ pathM2Det k := fun k ↦ by
    induction k with | zero => simp | succ k ih => linarith [three_mul_pathM2Det_lt_succ k]
  have hbound : ∀ m : ℕ, 1 ≤ m →
      0 ≤ (∑ i : Fin m, ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j) / (m : ℝ) - 1 / 6 ∧
      (∑ i : Fin m, ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j) / (m : ℝ) - 1 / 6 ≤ 1 / (m : ℝ) := by
    intro m hm; rw [sum_inv_pathM2Matrix_entries hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos := pathM2Det_pos m; have hd1 := hdet_ge_one m; have hdp := pathM2Det_pos (m - 1)
    have h3 : 3 * pathM2Det (m - 1) < pathM2Det m := by
      have := three_mul_pathM2Det_lt_succ (m - 1); rwa [Nat.sub_add_cancel hm] at this
    have hs : (-1 : ℝ) ≤ (-1 : ℝ) ^ (m - 1) ∧ (-1 : ℝ) ^ (m - 1) ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ (m - 1) with h | h <;> constructor <;> linarith
    rw [show ((1 / 6 : ℝ) * (m : ℝ) + 1 / 18 + pathM2Det (m - 1) / (18 * pathM2Det m) +
          (-1 : ℝ) ^ (m - 1) / (18 * pathM2Det m)) / (m : ℝ) - 1 / 6 =
        (pathM2Det m + pathM2Det (m - 1) + (-1 : ℝ) ^ (m - 1)) / (18 * pathM2Det m) / (m : ℝ) by
          field_simp; ring]
    exact ⟨div_nonneg (div_nonneg (by linarith) (by positivity)) hm_pos.le,
      div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hm_pos.le⟩
  have hSdiv : Tendsto
      (fun m : ℕ ↦ (∑ i : Fin m, ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j) / (m : ℝ))
      atTop (𝓝 (1 / 6 : ℝ)) := by
    simpa using (tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      tendsto_one_div_atTop_nhds_zero_nat
      (eventually_ge_atTop 1 |>.mono fun m hm ↦ (hbound m hm).1)
      (eventually_ge_atTop 1 |>.mono fun m hm ↦ (hbound m hm).2)).add
      (tendsto_const_nhds (x := (1 / 6 : ℝ)))
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).div hSdiv (by norm_num)).sub
    (tendsto_const_nhds (x := (4 : ℝ)))
  rw [show (1 : ℝ) / (1 / 6 : ℝ) - 4 = 2 by norm_num] at h2
  exact h2.congr' (hmv_eq.mono fun _ h ↦ h.symm)

end PathAsymptotics

/-! ### Combinatorial Laplacian variance (`prop:onemv`), de Caen's inequality, and trees -/

section CombLapVarAndDeCaen

variable {V : Type*} [Fintype V]

/-- Proposition `prop:onemv`: exact formula for the combinatorial Laplacian variance
$\mathrm{var}_{\mathbf{1}}(G)$ in terms of $|E(G)|$ and $\sum_v d_v^2$. -/
theorem combLapVar_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    combLapVar G =
      (2 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.degree v : ℝ) ^ 2) /
          ((Fintype.card V - 1 : ℕ) : ℝ) -
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  rw [combLapVar_def,
    lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn (lapMatrix_memSizeNormGenLaplacian G),
    ← weightedLaplacian_one, trace_weightedLaplacian_sq, lineGraphM2_quadForm_eq,
    show (1 : G.edgeSet → ℝ) ⬝ᵥ (1 : G.edgeSet → ℝ) = (G.edgeFinset.card : ℝ) by
      simp [dotProduct, SimpleGraph.edgeFinset_card]]
  have hdeg : ∀ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) =
      (G.degree v : ℝ) := fun v ↦ by
    have h1 := weightedLaplacian_diag_eq_sum_incident G (1 : G.edgeSet → ℝ) v
    rw [weightedLaplacian_one] at h1; simp only [Pi.one_apply] at h1
    rw [← h1, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.of_apply,
      ite_eq_right (G.loopless.irrefl v), sub_zero]
  simp_rw [Pi.one_apply, hdeg]

/-- De Caen's inequality (1998): for any finite simple graph `G` on `n ≥ 2` vertices with `m`
edges, $\sum_{v} d_v^2 \le m \left(\frac{2m}{n-1} + n - 2\right)$. -/
theorem sum_sq_degree_le_deCaen (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      (G.edgeFinset.card : ℝ) *
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) +
          ((Fintype.card V - 2 : ℕ) : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V; set m : ℕ := G.edgeFinset.card; set mc : ℕ := Gᶜ.edgeFinset.card
  set I : ℕ := ∑ v : V, G.degree v * Gᶜ.degree v
  have hdeg_sum : ∀ v : V, G.degree v + Gᶜ.degree v = n - 1 := fun v ↦ by
    rw [G.degree_compl]; have := G.degree_lt_card_verts v; omega
  have hmmc : 2 * m + 2 * mc = n * (n - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Gᶜ.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_distrib]; simp_rw [hdeg_sum]; simp [n]
  have hmain_nat : 2 * (m * mc) ≤ (n - 1) * I := by
    by_cases hn2 : n = 2
    · rw [hn2] at hmmc; rcases (by omega : m = 0 ∨ mc = 0) with h | h <;> simp [h]
    · have hn3 : 3 ≤ n := by omega
      let T := Finset.univ.filter fun t : V × V × V ↦ G.Adj t.1 t.2.1 ∧ Gᶜ.Adj t.2.1 t.2.2
      have hT_card : T.card = I := by
        rw [Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [show (∑ u : V, ∑ w : V, if G.Adj u v ∧ Gᶜ.Adj v w then 1 else 0) =
                (∑ u : V, if G.Adj v u then 1 else 0) * (∑ w : V, if Gᶜ.Adj v w then 1 else 0) by
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
                by_cases h1 : G.Adj u v <;> by_cases h2 : Gᶜ.Adj v w <;>
                  simp [h1, h2, G.adj_comm v u],
            ← Finset.card_filter, ← Finset.card_filter, ← G.neighborFinset_eq_filter,
            ← Gᶜ.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree]
      have hE_card : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          (Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2).card = 2 * H.edgeFinset.card :=
        fun H _ ↦ by
          rw [Finset.card_filter, Fintype.sum_prod_type, ← H.sum_degrees_eq_twice_card_edges]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.card_filter, ← H.neighborFinset_eq_filter,
              SimpleGraph.card_neighborFinset_eq_degree]
      let E1 := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
      let E2 := Finset.univ.filter fun p : V × V ↦ Gᶜ.Adj p.1 p.2
      let S := E1 ×ˢ E2
      let SI := S.filter fun q ↦ q.1.1 = q.2.1 ∨ q.1.1 = q.2.2 ∨ q.1.2 = q.2.1 ∨ q.1.2 = q.2.2
      let SD := S.filter fun q ↦ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2
      have hS_split : S.card = SI.card + SD.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
          simp only [SI, SD, Finset.mem_filter] at h1 h2; tauto)]
        congr 1; ext q; simp only [SI, SD, Finset.mem_union, Finset.mem_filter]; tauto
      have hSI_le : SI.card ≤ 4 * I := by
        let fI : ((V × V) × (V × V)) → Fin 4 × (V × V × V) := fun q ↦
          if q.1.1 = q.2.1 then (0, (q.1.2, q.1.1, q.2.2))
          else if q.1.1 = q.2.2 then (1, (q.1.2, q.1.1, q.2.1))
          else if q.1.2 = q.2.1 then (2, (q.1.1, q.1.2, q.2.2)) else (3, (q.1.1, q.1.2, q.2.1))
        have hle := Finset.card_le_card_of_injOn fI (s := SI) (t := Finset.univ ×ˢ T)
          (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
            simp only [SI, S, E1, E2, T, fI, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and] at hq ⊢
            rcases hq with ⟨⟨hab, hcd⟩, hor⟩; split_ifs with h1 h2 h3
            · subst h1; exact ⟨hab.symm, hcd⟩
            · subst h2; exact ⟨hab.symm, hcd.symm⟩
            · subst h3; exact ⟨hab, hcd⟩
            · obtain rfl : b = d := (by tauto); exact ⟨hab, hcd.symm⟩)
          (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ hq1 ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ hq2 heq ↦ by
            simp only [SI, S, Finset.mem_coe, Finset.mem_filter] at hq1 hq2; dsimp [fI] at heq
            split_ifs at heq with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
            all_goals simp only [Prod.mk.injEq, Fin.reduceEq, false_and, true_and] at heq
            · rcases heq with ⟨rfl, rfl, rfl⟩; rw [← h1, ← h2]
            · rcases heq with ⟨rfl, rfl, rfl⟩; rw [← h5, ← h7]
            · rcases heq with ⟨rfl, rfl, rfl⟩; rw [← h9, ← h12]
            · have hq1' : b₁ = d₁ := by tauto
              have hq2' : b₂ = d₂ := by tauto
              rcases heq with ⟨rfl, rfl, rfl⟩; rw [← hq1', ← hq2'])
        rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin, hT_card] at hle
      have hSD_le : SD.card ≤ 2 * (n - 3) * I := by
        let R0 := T.biUnion fun t ↦
          ({t} : Finset _) ×ˢ (Finset.univ \ ({t.1, t.2.1, t.2.2} : Finset V))
        let R := (Finset.univ : Finset Bool) ×ˢ R0
        have hR_card : R.card = 2 * (n - 3) * I := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
            Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
              hne (by simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
                      exact h1.1.symm.trans h2.1))]
          have hfib : ∀ t ∈ T, (({t} : Finset _) ×ˢ
              (Finset.univ \ ({t.1, t.2.1, t.2.2} : Finset V))).card = n - 3 := by
            rintro ⟨u, v, w⟩ ht; have ht' := (Finset.mem_filter.mp ht).2
            have huv := G.ne_of_adj ht'.1; have hvw := Gᶜ.ne_of_adj ht'.2
            have huw : u ≠ w := fun h ↦ ht'.2.2 (h ▸ ht'.1.symm)
            rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_sdiff,
              Finset.inter_univ, Finset.card_univ,
              Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hT_card]; ring
        let fD : ((V × V) × (V × V)) → Bool × (V × V × V) × V := fun q ↦
          if G.Adj q.1.2 q.2.1 then (true, (q.1.2, q.2.1, q.2.2), q.1.1)
          else (false, (q.1.1, q.1.2, q.2.1), q.2.2)
        have hle := Finset.card_le_card_of_injOn fD (s := SD) (t := R)
          (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
            simp only [SD, S, E1, E2, R, R0, T, fD, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert, not_or] at hq ⊢
            rcases hq with ⟨⟨hab, hcd⟩, hac, had, hbc, hbd⟩; split_ifs with hbc_adj
            · exact ⟨(b, c, d), ⟨hbc_adj, hcd⟩, rfl, G.ne_of_adj hab, hac, had⟩
            · exact ⟨(a, b, c), ⟨hab, ⟨hbc, hbc_adj⟩⟩, rfl, had.symm, hbd.symm,
                (Gᶜ.ne_of_adj hcd).symm⟩)
          (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ _ heq ↦ by
            dsimp [fD] at heq
            split_ifs at heq <;> simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
              false_and, true_and] at heq <;> rcases heq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;> rfl)
        rwa [hR_card] at hle
      have hS_card : S.card = 4 * (m * mc) := by rw [card_product, hE_card G, hE_card Gᶜ]; ring
      have hfactor : 4 * I + 2 * (n - 3) * I = 2 * ((n - 1) * I) := by
        rw [show 4 * I + 2 * (n - 3) * I = 2 * ((2 + (n - 3)) * I) by ring,
          show 2 + (n - 3) = n - 1 by omega]
      omega
  have hnat_ineq : (n - 1) * ∑ v : V, G.degree v ^ 2 ≤ 2 * m ^ 2 + (n - 1) * (n - 2) * m := by
    have hI : ∑ v : V, G.degree v ^ 2 + I = (n - 1) * (2 * m) := by
      rw [← G.sum_degrees_eq_twice_card_edges, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [show G.degree v ^ 2 + G.degree v * Gᶜ.degree v =
          G.degree v * (G.degree v + Gᶜ.degree v) by ring, hdeg_sum v, mul_comm]
    zify [hn, show 1 ≤ n by omega] at hmmc hmain_nat hI ⊢; nlinarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (Fintype.card V - 1 : ℕ) = n - 1 from rfl,
    show (Fintype.card V - 2 : ℕ) = n - 2 from rfl,
    show (G.edgeFinset.card : ℝ) = (m : ℝ) from rfl, ← mul_le_mul_iff_right₀ hn1_pos,
    show ((n - 1 : ℕ) : ℝ) * ((m : ℝ) * (2 * (m : ℝ) / ((n - 1 : ℕ) : ℝ) + ((n - 2 : ℕ) : ℝ))) =
      2 * (m : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (m : ℝ) by
        have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'; field_simp]
  exact_mod_cast hnat_ineq

/-- General graph upper bound (`IEPL.tex:1147`):
$\mathrm{var}_{\mathbf{1}}(G) \le \frac{m}{n-1}\left(n - \frac{2m}{n-1}\right)$. -/
theorem combLapVar_le_deCaen [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    combLapVar G ≤
      (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) *
        ((Fintype.card V : ℝ) - 2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [combLapVar_eq G hn]
  have hd_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep := div_le_div_of_nonneg_right
    (add_le_add (le_refl (2 * (G.edgeFinset.card : ℝ))) (sum_sq_degree_le_deCaen G hn)) hd_pos.le
  have hn2 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  have hne : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := hd_pos.ne'
  refine (sub_le_sub_right hstep _).trans_eq ?_; rw [hn2]; field_simp; ring

/-- For any tree `T` on `n ≥ 2` vertices,
$\mathrm{var}_{\mathbf{1}}(T) = \frac{1}{n-1}\sum_v d_v^2 - 2$. -/
theorem combLapVar_of_isTree [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    combLapVar T = (∑ v : V, (T.degree v : ℝ) ^ 2) / ((Fintype.card V - 1 : ℕ) : ℝ) - 2 := by
  rw [combLapVar_eq T hn, show T.edgeFinset.card = Fintype.card V - 1 by
    have := hT.card_edgeFinset; omega]
  have hd : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring

/-- Tree upper bound (`IEPL.tex:1145`): $\mathrm{var}_{\mathbf{1}}(T) \le n - 2$ for every tree
`T` on `n ≥ 2` vertices. -/
theorem combLapVar_le_of_isTree [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) : combLapVar T ≤ (Fintype.card V : ℝ) - 2 := by
  have hle := combLapVar_le_deCaen T hn
  rw [show T.edgeFinset.card = Fintype.card V - 1 by have := hT.card_edgeFinset; omega] at hle
  have hd : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hle.trans_eq (by field_simp)

private lemma tree_sum_sq_degree_le_nat {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) :
    ∑ v : V, T.degree v ^ 2 ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  have h1 := combLapVar_le_of_isTree hT hn; rw [combLapVar_of_isTree hT hn] at h1
  have hreal : (∑ v : V, (T.degree v : ℝ) ^ 2) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mp (by linarith)
  exact_mod_cast hreal

/-- Tree maximum uniqueness (`IEPL.tex:1145`): a tree `T` on `n ≥ 2` vertices attains
$\mathrm{var}_{\mathbf{1}}(T) = n - 2$ iff `T` is isomorphic to the star $K_{1, n-1}$. -/
theorem combLapVar_eq_max_iff_iso_star_of_isTree [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    combLapVar T = (Fintype.card V : ℝ) - 2 ↔
      Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hsum_nat : ∑ x : V, T.degree x ^ 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [combLapVar_of_isTree hT hn] at heq
      have hreal : (∑ x : V, (T.degree x : ℝ) ^ 2) =
          (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) :=
        (div_eq_iff (Nat.cast_ne_zero.mpr (by omega))).mp (by linarith)
      exact_mod_cast hreal
    have hcenter : ∃ c : V, T.degree c = Fintype.card V - 1 := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, huv, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      by_cases hn2 : Fintype.card V = 2
      · have h1 : 1 ≤ T.degree u := T.card_neighborFinset_eq_degree u ▸
          Finset.card_pos.mpr ⟨v, (T.mem_neighborFinset u v).mpr huv.symm⟩
        have h2 : T.degree u < 2 := hn2 ▸ T.degree_lt_card_verts u; exact ⟨u, by omega⟩
      · let V' := {x : V // x ∈ ({v}ᶜ : Set V)}; let T' : SimpleGraph V' := T.induce ({v}ᶜ : Set V)
        have hcard' : Fintype.card V' = Fintype.card V - 1 := by
          rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff),
            Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hbound' : ∑ x : V', T'.degree x ^ 2 ≤ Fintype.card V' * (Fintype.card V' - 1) :=
          tree_sum_sq_degree_le_nat
            ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
            (by omega)
        let u' : V' := ⟨u, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj huv).symm⟩
        have hdeg_ind : ∀ x : V', T'.degree x = ((T.neighborFinset x.1).erase v).card := fun x ↦
          T'.card_neighborFinset_eq_degree x ▸ Finset.card_bij (fun y _ ↦ y.1)
            (fun y hy ↦ Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp y.2,
              (T.mem_neighborFinset x.1 y.1).mpr ((T'.mem_neighborFinset x y).mp hy)⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ by
              obtain ⟨hwne, hwadj⟩ := Finset.mem_erase.mp hw
              exact ⟨⟨w, Set.mem_compl_singleton_iff.mpr hwne⟩,
                (T'.mem_neighborFinset x _).mpr ((T.mem_neighborFinset x.1 w).mp hwadj), rfl⟩)
        have hdeg_u : T.degree u = T'.degree u' + 1 := by
          rw [hdeg_ind u', Finset.card_erase_add_one ((T.mem_neighborFinset u v).mpr huv.symm),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hdeg_ne : ∀ x : V', x ≠ u' → T.degree x.1 = T'.degree x := fun x hx ↦ by
          rw [hdeg_ind x, Finset.erase_eq_of_notMem fun h ↦
            hx (Subtype.ext (hu_uniq x.1 ((T.mem_neighborFinset x.1 v).mp h).symm)),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hsplit : ∑ x : V, T.degree x ^ 2 =
            (∑ x : V', T'.degree x ^ 2) + 2 * T'.degree u' + 2 := by
          have hbij : ∑ x ∈ Finset.univ.erase v, T.degree x ^ 2 = ∑ x : V', T.degree x.1 ^ 2 :=
            Finset.sum_bij
              (fun x hx ↦ ⟨x, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hx).1⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr
                ⟨Set.mem_compl_singleton_iff.mp x.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv, hbij,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ u'),
            ← Finset.add_sum_erase Finset.univ (fun x : V' ↦ T'.degree x ^ 2) (Finset.mem_univ u'),
            Finset.sum_congr rfl fun x hx ↦ by rw [hdeg_ne x (Finset.mem_erase.mp hx).1], hdeg_u]
          ring
        have hdu'_le : T'.degree u' ≤ Fintype.card V' - 1 := by
          have := T'.degree_lt_card_verts u'; omega
        have hexp : Fintype.card V * (Fintype.card V - 1) =
            Fintype.card V' * (Fintype.card V' - 1) + 2 * (Fintype.card V' - 1) + 2 := by
          zify [show 1 ≤ Fintype.card V by omega, show 1 ≤ Fintype.card V' by omega] at hcard' ⊢
          nlinarith
        exact ⟨u, by omega⟩
    obtain ⟨c, hc⟩ := hcenter
    have hc_adj : ∀ x : V, x ≠ c → T.Adj c x := fun x hx ↦ by
      have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun y hy ↦
        Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset c y).mp hy)).symm, mem_univ y⟩
      have hcard_eq : (T.neighborFinset c).card = (Finset.univ.erase c).card := by
        rw [card_neighborFinset_eq_degree, hc, card_erase_of_mem (mem_univ c), card_univ]
      exact (T.mem_neighborFinset c x).mp ((Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm ▸
        Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    have hno_other : ∀ x y : V, x ≠ c → y ≠ c → ¬T.Adj x y := fun x y hx hy hxy ↦ by
      let S : Finset (Sym2 V) := (Finset.univ.erase c).image (fun w ↦ s(c, w))
      have hS_sub : S ⊆ T.edgeFinset := fun e he ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        exact T.mem_edgeFinset.mpr (hc_adj w (Finset.mem_erase.mp hw).1)
      have hS_card : S.card = T.edgeFinset.card := by
        rw [Finset.card_image_of_injOn (fun a ha b _ h ↦ (Sym2.eq_iff.mp h).elim (·.2)
              fun ⟨_, hca⟩ ↦ absurd hca (Finset.mem_erase.mp ha).1),
          Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
        have := hT.card_edgeFinset; omega
      have hmem : s(x, y) ∈ S := (Finset.eq_of_subset_of_card_le hS_sub hS_card.ge).symm ▸
        T.mem_edgeFinset.mpr hxy
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
      rcases Sym2.eq_iff.mp hw with ⟨hcx, _⟩ | ⟨hcy, _⟩ <;> [exact hx hcx.symm; exact hy hcy.symm]
    let eB : {x : V // x ≠ c} ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq])
    let eV : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) :=
      { toFun := fun x ↦ if hx : x = c then Sum.inl 0 else Sum.inr (eB ⟨x, hx⟩)
        invFun := fun s ↦ match s with | Sum.inl _ => c | Sum.inr j => (eB.symm j).1
        left_inv := fun x ↦ by by_cases hx : x = c <;> simp [hx]
        right_inv := fun s ↦ by cases s with
          | inl a => obtain rfl : a = 0 := Subsingleton.elim a 0; simp
          | inr j => simp [(eB.symm j).2] }
    refine ⟨⟨eV, fun {x y} ↦ ?_⟩⟩
    by_cases hx : x = c <;> by_cases hy : y = c
    · simp [eV, hx, hy, completeBipartiteGraph]
    · simp [eV, hx, hy, completeBipartiteGraph, hc_adj y hy]
    · simp [eV, hx, hy, completeBipartiteGraph, (hc_adj x hx).symm]
    · simp [eV, hx, hy, completeBipartiteGraph, hno_other x y hx hy]
  · let S := SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))
    have hiso : T ≃g S :=
      e.trans (starGraphIsoCompleteBipartite (Fintype.card V) (by omega)).symm
    rw [combLapVar_iso hiso]
    have hle : combLapVar S ≤ (Fintype.card V : ℝ) - 2 := by
      simpa [Fintype.card_fin] using
        combLapVar_le_of_isTree (hiso.isTree_iff.mp hT) (by simpa [Fintype.card_fin] using hn)
    linarith [minVariance_le_combLapVar S, minVariance_starGraph hn]

private lemma sum_sq_degree_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, ((SimpleGraph.pathGraph n).degree i : ℤ) ^ 2 = 4 * (n : ℤ) - 6 := by
  have hdeg : ∀ i : Fin n, (SimpleGraph.pathGraph n).degree i =
      if i.val = 0 ∨ i.val + 1 = n then 1 else 2 := fun i ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h0 : i.val = 0
    · rw [show (SimpleGraph.pathGraph n).neighborFinset i = {⟨1, by omega⟩} by
            ext j; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Fin.ext_iff]
            omega, Finset.card_singleton, ite_eq_left (Or.inl h0)]
    · by_cases hlast : i.val + 1 = n
      · rw [show (SimpleGraph.pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} by
              ext j; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Fin.ext_iff]
              omega, Finset.card_singleton, ite_eq_left (Or.inr hlast)]
      · rw [show (SimpleGraph.pathGraph n).neighborFinset i =
              {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} by
              ext j; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Fin.ext_iff]
              omega, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
          ite_eq_right (by push Not; exact ⟨h0, hlast⟩)]
  let v0 : Fin n := ⟨0, by omega⟩; let vl : Fin n := ⟨n - 1, by omega⟩
  have hne : v0 ≠ vl := by simp [v0, vl, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ vl⟩),
    show (SimpleGraph.pathGraph n).degree v0 = 1 by simp [hdeg, v0],
    show (SimpleGraph.pathGraph n).degree vl = 1 by
      rw [hdeg, ite_eq_left (Or.inr (by change n - 1 + 1 = n; omega))],
    Finset.sum_congr rfl fun i hi ↦ show ((SimpleGraph.pathGraph n).degree i : ℤ) ^ 2 = 4 by
      have h0' : i.val ≠ 0 := by
        simpa [v0, Fin.ext_iff] using (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hl' : i.val + 1 ≠ n := fun h ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by change i.val = n - 1; omega))
      rw [hdeg i, ite_eq_right (by push Not; exact ⟨h0', hl'⟩)]; norm_num,
    Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ vl⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  have hn2 : ((n - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  simp only [nsmul_eq_mul, hn2]; ring

private lemma tree_sum_sq_degree_sub_two {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) :
    ∑ v : V, ((T.degree v : ℤ) - 2) ^ 2 =
      (∑ v : V, (T.degree v : ℤ) ^ 2) - (4 * (Fintype.card V : ℤ) - 8) := by
  have hsum : ∑ v : V, (T.degree v : ℤ) = 2 * ((Fintype.card V : ℤ) - 1) := by
    have hm := hT.card_edgeFinset; have hd := T.sum_degrees_eq_twice_card_edges
    have hcast : ((∑ v : V, T.degree v : ℕ) : ℤ) = ((2 * (Fintype.card V - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast (by omega)
    push_cast at hcast; omega
  rw [Finset.sum_congr rfl fun v _ ↦ show ((T.degree v : ℤ) - 2) ^ 2 =
        (T.degree v : ℤ) ^ 2 - 4 * (T.degree v : ℤ) + 4 by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; simp; ring

/-- Tree lower bound (`IEPL.tex:1145`): $\mathrm{var}_{\mathbf{1}}(P_n) \le
\mathrm{var}_{\mathbf{1}}(T)$ for every tree `T` on `n ≥ 2` vertices. -/
theorem combLapVar_pathGraph_le_of_isTree [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    combLapVar (SimpleGraph.pathGraph (Fintype.card V)) ≤ combLapVar T := by
  rw [combLapVar_of_isTree hT hn,
    combLapVar_of_isTree (SimpleGraph.isTree_pathGraph.mpr (by omega))
      (by simpa [Fintype.card_fin] using hn), Fintype.card_fin]
  suffices hsum : ∑ i : Fin (Fintype.card V),
        ((SimpleGraph.pathGraph (Fintype.card V)).degree i : ℤ) ^ 2 ≤
      ∑ v : V, (T.degree v : ℤ) ^ 2 by
    have hreal : ∑ i : Fin (Fintype.card V),
          ((SimpleGraph.pathGraph (Fintype.card V)).degree i : ℝ) ^ 2 ≤
        ∑ v : V, (T.degree v : ℝ) ^ 2 := by exact_mod_cast hsum
    linarith [div_le_div_of_nonneg_right hreal (Nat.cast_nonneg (Fintype.card V - 1))]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hdu, hdv⟩ := hT.exists_ne_and_degree_eq_one
  have hge2 : (2 : ℤ) ≤ ∑ x : V, ((T.degree x : ℤ) - 2) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), hdu, hdv]
    norm_num
    linarith [Finset.sum_nonneg (s := (Finset.univ.erase u).erase v)
      fun x _ ↦ sq_nonneg ((T.degree x : ℤ) - 2)]
  rw [sum_sq_degree_pathGraph hn]; linarith [tree_sum_sq_degree_sub_two hT hn]

/-- Tree minimum uniqueness (`IEPL.tex:1145`): a tree `T` on `n ≥ 2` vertices attains
$\mathrm{var}_{\mathbf{1}}(T) = \mathrm{var}_{\mathbf{1}}(P_n)$ iff `T` is isomorphic to the
path $P_n$. -/
theorem combLapVar_eq_min_iff_iso_pathGraph_of_isTree [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    combLapVar T = combLapVar (SimpleGraph.pathGraph (Fintype.card V)) ↔
      Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ combLapVar_iso e⟩
  rw [combLapVar_of_isTree hT hn,
    combLapVar_of_isTree (SimpleGraph.isTree_pathGraph.mpr (by omega))
      (by simpa [Fintype.card_fin] using hn), Fintype.card_fin] at heq
  have hsum_real : ∑ v : V, (T.degree v : ℝ) ^ 2 =
      ∑ i : Fin (Fintype.card V), ((SimpleGraph.pathGraph (Fintype.card V)).degree i : ℝ) ^ 2 :=
    (div_left_inj₀ (Nat.cast_ne_zero.mpr (by omega : Fintype.card V - 1 ≠ 0))).mp (by linarith)
  have hsum_int : ∑ v : V, (T.degree v : ℤ) ^ 2 = 4 * (Fintype.card V : ℤ) - 6 := by
    rw [← sum_sq_degree_pathGraph hn]; exact_mod_cast hsum_real
  have hdiff2 : ∑ x : V, ((T.degree x : ℤ) - 2) ^ 2 = 2 := by
    linarith [tree_sum_sq_degree_sub_two hT hn]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hdu, hdv⟩ := hT.exists_ne_and_degree_eq_one
  have hdeg_mid : ∀ x : V, x ≠ u → x ≠ v → T.degree x = 2 := fun x hxu hxv ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      hdu, hdv] at hdiff2
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ sq_nonneg _)).mp
      (show ∑ y ∈ (Finset.univ.erase u).erase v, ((T.degree y : ℤ) - 2) ^ 2 = 0 by
        norm_num at hdiff2; linarith)
      x (Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩)
    have hsub0 : (T.degree x : ℤ) - 2 = 0 := sq_eq_zero_iff.mp hx0; omega
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v; set L : ℕ := p.length
  have hL_pos : 1 ≤ L := by
    by_contra h0; exact huv (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0))
  have hinj_get : Function.Injective (fun i : Fin (L + 1) ↦ p.getVert i.val) := fun i j hij ↦
    Fin.ext <| Fin.mk.inj <| List.nodup_iff_injective_getElem.mp hp.support_nodup
      (a₁ := ⟨i.1, p.length_support.symm ▸ i.isLt⟩) (a₂ := ⟨j.1, p.length_support.symm ▸ j.isLt⟩)
      (by simpa [SimpleGraph.Walk.support_getElem_eq_getVert] using hij)
  have hinj_nat : ∀ a b : ℕ, a ≤ L → b ≤ L → p.getVert a = p.getVert b → a = b := fun a b ha hb h ↦
    by simpa using congrArg Fin.val (hinj_get (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) h)
  have hnb_adj : ∀ (i : ℕ) (_ : i ≤ L) (b : V), T.Adj (p.getVert i) b →
      (i + 1 ≤ L ∧ b = p.getVert (i + 1)) ∨ (0 < i ∧ b = p.getVert (i - 1)) := fun i hi b hab ↦ by
    by_cases hi0 : i = 0
    · subst hi0; obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
        (p.getVert_zero.symm ▸ hdu)
      exact Or.inl ⟨by omega, (hw b hab).trans (hw _ (p.adj_getVert_succ (by omega))).symm⟩
    · by_cases hiL : i = L
      · subst hiL; obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
          (p.getVert_length.symm ▸ hdv)
        have hadjl : T.Adj (p.getVert L) (p.getVert (L - 1)) := by
          have := p.adj_getVert_succ (i := L - 1) (by omega)
          rw [Nat.sub_add_cancel hL_pos] at this; exact this.symm
        exact Or.inr ⟨by omega, (hw b hab).trans (hw _ hadjl).symm⟩
      · have hprev : T.Adj (p.getVert (i - 1)) (p.getVert i) := by
          have := p.adj_getVert_succ (i := i - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        have hne_u : p.getVert i ≠ u := fun h ↦
          by have := hinj_nat i 0 hi (by omega) (h.trans p.getVert_zero.symm); omega
        have hne_v : p.getVert i ≠ v := fun h ↦
          by have := hinj_nat i L hi le_rfl (h.trans p.getVert_length.symm); omega
        have hne_nb : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦
          by have := hinj_nat (i - 1) (i + 1) (by omega) (by omega) h; omega
        have hset : T.neighborFinset (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} :=
          (Finset.eq_of_subset_of_card_le (fun w hw ↦ (Finset.mem_insert.mp hw).elim
              (fun h ↦ h ▸ (T.mem_neighborFinset _ _).mpr hprev.symm)
              (fun hw' ↦ Finset.mem_singleton.mp hw' ▸
                (T.mem_neighborFinset _ _).mpr (p.adj_getVert_succ (by omega))))
            (by rw [card_neighborFinset_eq_degree, hdeg_mid _ hne_u hne_v,
              Finset.card_pair hne_nb])).symm
        have hb_mem := (T.mem_neighborFinset _ _).mpr hab
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at hb_mem
        exact hb_mem.elim (fun h ↦ Or.inr ⟨by omega, h⟩) (fun h ↦ Or.inl ⟨by omega, h⟩)
  have hwalk_mem : ∀ {a b : V} (w : T.Walk a b), a ∈ p.support → b ∈ p.support := by
    intro a b w; induction w with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hx ↦ ih (by
        obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
        rcases hnb_adj i hle y (hi ▸ hxy) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact p.getVert_mem_support _)
  have hsurj_get : Function.Surjective (fun i : Fin (L + 1) ↦ p.getVert i.val) := fun x ↦ by
    obtain ⟨w⟩ := hT.connected u x
    obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      (hwalk_mem w p.start_mem_support)
    exact ⟨⟨i, by omega⟩, hi⟩
  let eP : Fin (L + 1) ≃ V := Equiv.ofBijective _ ⟨hinj_get, hsurj_get⟩
  have hLcard : L + 1 = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr eP
  have hisoL : SimpleGraph.pathGraph (L + 1) ≃g T := ⟨eP, fun {i j} ↦ by
    change T.Adj (p.getVert i.val) (p.getVert j.val) ↔ (SimpleGraph.pathGraph (L + 1)).Adj i j
    rw [SimpleGraph.pathGraph_adj]
    refine ⟨fun hadj ↦ ?_, ?_⟩
    · rcases hnb_adj i.val (by omega) _ hadj with ⟨h1, hb⟩ | ⟨h1, hb⟩
      · have := hinj_nat j.val (i.val + 1) (by omega) h1 hb; omega
      · have := hinj_nat j.val (i.val - 1) (by omega) (by omega) hb; omega
    · rintro (h | h)
      · have := p.adj_getVert_succ (i := i.val) (by omega); rwa [h] at this
      · have := p.adj_getVert_succ (i := j.val) (by omega); rw [h] at this; exact this.symm⟩
  exact ⟨hisoL.symm.trans ⟨finCongr hLcard, fun {_ _} ↦ by simp [SimpleGraph.pathGraph_adj]⟩⟩

end CombLapVarAndDeCaen

end Papers.arxiv_2411_00292
