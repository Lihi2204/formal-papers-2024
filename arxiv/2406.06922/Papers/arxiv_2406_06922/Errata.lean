module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2406_06922.Defs
public import Papers.arxiv_2406_06922.Determinant
public import Papers.arxiv_2406_06922.PosSemidef
public import Papers.arxiv_2406_06922.SmallestEigenvalue
public import Papers.arxiv_2406_06922.SpectraFamilies

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Source-Discrepancy Counterexamples for $B_\alpha$-Matrix Bounds and Coefficients

This module formalizes concrete counterexamples on `SimpleGraph` carriers for all five statement
discrepancies identified in `arXiv:2406.06922v1` (documented in `README.md#formalization-notes`):

1. **Unconditional Laplacian maximum-degree lower bound (Corollary 4.2, `main.tex:567-570`)**:
   On edgeless graphs (`⊥` on `Fin 1` and `Fin 2`), $\mu_1(G) = 0 < \Delta(G) + 1 = 1$, and on
   `Fin 1` the graph is connected with $\Delta(G) = n - 1 = 0$ yet $\mu_1(G) \ne \Delta(G) + 1$.
2. **Connected bipartite $B_\alpha$-spectral-radius equality (Theorem 4.5, Eq. (12),
   `main.tex:661-749`)**:
   At $\alpha = 1 / 2$, the 4-vertex path `bipartitePathFour` on `Fin 2 ⊕ Fin 2` is a connected
   bipartite subgraph of $K_{2, 2}$ not isomorphic to $K_{2, 2}$, yet
   $\lambda_1(B_{1/2}(G)) = 1 = f_{1/2}(2, 2)$. At $a = 1, b = 0, \alpha = 0$,
   `completeBipartiteGraph (Fin 1) Empty` is connected yet $\lambda_1(B_0) = 0 < 1 = f_0(1, 0)$.
3. **Bipartite smallest-eigenvalue equality (Theorem 4.7, Eq. (17), `main.tex:800-806`)**:
   On the edgeless bipartite graph `⊥ : SimpleGraph (Fin 2)` ($m = 0$) at $\alpha = 0$,
   $\lambda_n(B_0) = 0 = \frac{2m}{n}(2 - 3\alpha)$ holds even though $\alpha \ne 2 / 3$ and
   $\alpha < 1 / 2$.
4. **Eigenvalue multiplicity in the class $\Lambda$ (Theorem 4.9, `main.tex:909-911`)**:
   The $3 \times 3$ rook's graph $K_3 \square K_3$ (`rooksGraphThree`) is a `4`-regular
   `3`-partite graph in $\Lambda$ (with chromatic number `3`, `3` vertices per color class, `2`
   neighbors in each other color class, and `18` edges), yet for every
   $\alpha \in [0, 1] \setminus \{1 / 2\}$ the eigenvalue
   $\frac{2m}{n}\frac{\chi(1 - \alpha) - \alpha}{\chi - 1} = 6 - 8\alpha$ of $B_\alpha(G)$ has
   multiplicity `4`, strictly exceeding $\chi - 1 = 2$.
5. **Sachs-type characteristic-polynomial coefficient exponent (Corollary 5.1,
   `main.tex:1004-1010`)**:
   For $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) at $k = 1$ and $\alpha = 0$, the linear coefficient
   $a_1$ of $\phi(B_0(K_2); x) = x(x - 2)$ equals `-2`, whereas the printed sum with exponent
   $(2\alpha - 1)^{n - c_2(H)}$ evaluates to `+2`.

## Main declarations

- **Laplacian lower-bound counterexamples (`Papers.arxiv_2406_06922`)**:
  `cor42_counterexample_fin_one`, `cor42_counterexample_fin_two`.
- **Connected bipartite spectral-radius counterexamples (`Papers.arxiv_2406_06922`)**:
  `bipartitePathFour`, `bipartitePathFour_def`, `bipartitePathFour_adj`,
  `bipartitePathFour_iso_pathGraph_four`, `thm45_counterexample_path_four_half`,
  `thm45_counterexample_empty_right`.
- **Bipartite smallest-eigenvalue counterexample (`Papers.arxiv_2406_06922`)**:
  `thm47_counterexample_bot_fin_two_zero`.
- **Rook's-graph $\Lambda$-multiplicity counterexample (`Papers.arxiv_2406_06922`)**:
  `rooksGraphThree`, `rooksGraphThree_def`, `rooksGraphThree_adj`, `rooksGraphThreeColoring`,
  `rooksGraphThreeColoring_def`, `rooksGraphThreeColoring_apply`,
  `isInLambdaClass_rooksGraphThree`, `thm49_counterexample_rooks_three`.
- **Sachs-coefficient exponent counterexample (`Papers.arxiv_2406_06922`)**:
  `cor51_counterexample_top_fin_two`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`:
- Section 4.2, Corollary 4.2 (`main.tex:567-570`): `cor42_counterexample_fin_one`,
  `cor42_counterexample_fin_two`.
- Section 4.2, Theorem 4.5, Eq. (12) (`main.tex:661-749`): `bipartitePathFour`,
  `bipartitePathFour_iso_pathGraph_four`, `thm45_counterexample_path_four_half`,
  `thm45_counterexample_empty_right`.
- Section 4.3, Theorem 4.7, Eq. (17) (`main.tex:800-806`): `thm47_counterexample_bot_fin_two_zero`.
- Section 4.3, Theorem 4.9 (`main.tex:837, 909-911`): `rooksGraphThree`, `rooksGraphThreeColoring`,
  `isInLambdaClass_rooksGraphThree`, `thm49_counterexample_rooks_three`.
- Section 5, Corollary 5.1 (`main.tex:1004-1010`): `cor51_counterexample_top_fin_two`.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Finset Matrix Polynomial

/-! ### 1. Counterexamples for the Unconditional Laplacian Bound -/

section LaplacianLowerBound

private lemma lapMatrixEigenvalues_bot_zero_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [← bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues]
  have hmem : bAlphaEigenvalues (⊥ : SimpleGraph V) 0 ⟨0, Fintype.card_pos⟩ ∈
      bAlphaSpectrum (⊥ : SimpleGraph V) 0 :=
    (mem_range_bAlphaEigenvalues_iff (⊥ : SimpleGraph V) 0 _).mp ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  rw [bAlphaSpectrum_def, bAlphaCharpoly_def, bAlphaMatrix_bot, Matrix.charpoly_zero,
    Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton,
    Multiset.mem_replicate] at hmem
  exact hmem.2

/-- On the 1-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)`, the graph is connected and satisfies
`maxDegree = Fintype.card (Fin 1) - 1 = 0`, yet its largest Laplacian eigenvalue is `0 < 1`. -/
theorem cor42_counterexample_fin_one :
    let G : SimpleGraph (Fin 1) := ⊥
    G.Connected ∧ G.maxDegree = Fintype.card (Fin 1) - 1 ∧
      G.lapMatrixEigenvalues ⟨0, by decide⟩ < (G.maxDegree : ℝ) + 1 := by
  intro G
  have hconn : G.Connected := ⟨fun u v ↦ by fin_cases u; fin_cases v; exact Reachable.refl _⟩
  have hmax : G.maxDegree = 0 := by simp [G]
  refine ⟨hconn, by rw [hmax]; decide, ?_⟩
  have heig : G.lapMatrixEigenvalues ⟨0, by decide⟩ = 0 := lapMatrixEigenvalues_bot_zero_eq_zero
  rw [heig, hmax]
  norm_num

/-- On the 2-vertex edgeless graph `⊥ : SimpleGraph (Fin 2)`, the largest Laplacian eigenvalue is
`0`, which is strictly less than `maxDegree + 1 = 1`. -/
theorem cor42_counterexample_fin_two :
    let G : SimpleGraph (Fin 2) := ⊥
    G.lapMatrixEigenvalues ⟨0, by decide⟩ < (G.maxDegree : ℝ) + 1 := by
  intro G
  have hmax : G.maxDegree = 0 := by simp [G]
  have heig : G.lapMatrixEigenvalues ⟨0, by decide⟩ = 0 := lapMatrixEigenvalues_bot_zero_eq_zero
  rw [heig, hmax]
  norm_num

end LaplacianLowerBound

/-! ### 2. Counterexamples for Connected Bipartite Spectral-Radius Equality -/

section BipartiteLargestEigenvalue

/-- A 4-vertex path graph realized as a spanning subgraph of
`completeBipartiteGraph (Fin 2) (Fin 2)` with edges `inl 0 ~ inr 0`, `inr 0 ~ inl 1`, and
`inl 1 ~ inr 1` (omitting the edge `inl 0 ~ inr 1`). -/
def bipartitePathFour : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj u v :=
    (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) ∨
      (u = Sum.inr 0 ∧ v = Sum.inl 1) ∨ (u = Sum.inl 1 ∧ v = Sum.inr 0) ∨
      (u = Sum.inl 1 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl 1)
  symm := ⟨by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp⟩
  loopless := ⟨by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      exact nomatch h1.symm.trans h2⟩

/-- Definitional expansion of `bipartitePathFour`. -/
theorem bipartitePathFour_def :
    bipartitePathFour.Adj =
      fun u v : Fin 2 ⊕ Fin 2 ↦
        (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) ∨
          (u = Sum.inr 0 ∧ v = Sum.inl 1) ∨ (u = Sum.inl 1 ∧ v = Sum.inr 0) ∨
          (u = Sum.inl 1 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl 1) := by
  rfl

@[simp, grind =]
theorem bipartitePathFour_adj (u v : Fin 2 ⊕ Fin 2) :
    bipartitePathFour.Adj u v ↔
      (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) ∨
        (u = Sum.inr 0 ∧ v = Sum.inl 1) ∨ (u = Sum.inl 1 ∧ v = Sum.inr 0) ∨
        (u = Sum.inl 1 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl 1) := by
  exact Iff.rfl

/-- Decidable adjacency instance for `bipartitePathFour`. -/
instance instDecidableRelBipartitePathFourAdj : DecidableRel bipartitePathFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (bipartitePathFour_adj u v)

/-- Local decidable adjacency instance for `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdj (U W : Type*) :
    DecidableRel (completeBipartiteGraph U W).Adj :=
  fun u v ↦ decidable_of_iff' (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft)
    (iff_of_eq (completeBipartiteGraph_adj U W u v))

/-- `bipartitePathFour` is isomorphic to `pathGraph 4`. -/
def bipartitePathFour_iso_pathGraph_four : bipartitePathFour ≃g pathGraph 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inr 0 => 1
    | Sum.inl 1 => 2
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> decide

private lemma connected_bipartitePathFour : bipartitePathFour.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : bipartitePathFour.Adj (Sum.inl 0) (Sum.inr 0) := by simp
  have h12 : bipartitePathFour.Adj (Sum.inr 0) (Sum.inl 1) := by simp
  have h23 : bipartitePathFour.Adj (Sum.inl 1) (Sum.inr 1) := by simp
  have hr : ∀ x : Fin 2 ⊕ Fin 2, bipartitePathFour.Reachable (Sum.inl 0) x := by
    rintro (i | j)
    · fin_cases i
      · exact Reachable.refl _
      · exact h01.reachable.trans h12.reachable
    · fin_cases j
      · exact h01.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  exact (hr u).symm.trans (hr v)

/-- Counterexample at `α = 1 / 2`: `bipartitePathFour` is a connected bipartite subgraph of
`completeBipartiteGraph (Fin 2) (Fin 2)` that is not isomorphic to
`completeBipartiteGraph (Fin 2) (Fin 2)`, yet its largest $B_{1 / 2}$-eigenvalue equals
`fAlpha (1 / 2) 2 2 = 1`. -/
theorem thm45_counterexample_path_four_half :
    bipartitePathFour ≤ completeBipartiteGraph (Fin 2) (Fin 2) ∧
      bipartitePathFour.Connected ∧
      ¬ Nonempty (bipartitePathFour ≃g completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      bAlphaEigenvalues bipartitePathFour (1 / 2) ⟨0, Fintype.card_pos⟩ =
        fAlpha (1 / 2) 2 2 := by
  have hle : bipartitePathFour ≤ completeBipartiteGraph (Fin 2) (Fin 2) := by
    intro u v huv
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp_all [completeBipartiteGraph_adj]
  have hnot_iso : ¬ Nonempty (bipartitePathFour ≃g completeBipartiteGraph (Fin 2) (Fin 2)) := by
    rintro ⟨e⟩
    have h1 : bipartitePathFour.degree (Sum.inl 0) = 1 := by decide
    have h2 : (completeBipartiteGraph (Fin 2) (Fin 2)).degree (e (Sum.inl 0)) = 2 := by
      rcases h : e (Sum.inl 0) with i | j
      · fin_cases i <;> decide
      · fin_cases j <;> decide
    have heq := e.degree_eq (Sum.inl 0)
    omega
  have hf : fAlpha (1 / 2) 2 2 = 1 := by
    simp [fAlpha_apply]
    norm_num
  have heig : bAlphaEigenvalues bipartitePathFour (1 / 2) ⟨0, Fintype.card_pos⟩ = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv_dot, hv_eig⟩ :=
        exists_unit_eigenvector_bAlphaEigenvalues_zero bipartitePathFour (1 / 2)
      have hquad : v ⬝ᵥ (bAlphaMatrix bipartitePathFour (1 / 2) *ᵥ v) =
          bAlphaEigenvalues bipartitePathFour (1 / 2) ⟨0, Fintype.card_pos⟩ := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
      rw [← hquad, bAlphaMatrix_half, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        bipartitePathFour.dotProduct_mulVec_degMatrix]
      have hdeg_le : ∀ u : Fin 2 ⊕ Fin 2, (bipartitePathFour.degree u : ℝ) ≤ 2 := by
        intro u
        have hu : bipartitePathFour.degree u ≤ 2 := by
          rcases u with i | j
          · fin_cases i <;> decide
          · fin_cases j <;> decide
        exact_mod_cast hu
      have hsum_le : ∑ u : Fin 2 ⊕ Fin 2, (bipartitePathFour.degree u : ℝ) * v u * v u ≤
          ∑ u : Fin 2 ⊕ Fin 2, 2 * (v u * v u) :=
        Finset.sum_le_sum fun u _ ↦ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hdeg_le u) (mul_self_nonneg _)
      have hsum_two : ∑ u : Fin 2 ⊕ Fin 2, 2 * (v u * v u) = 2 := by
        rw [← Finset.mul_sum, show ∑ u : Fin 2 ⊕ Fin 2, v u * v u = v ⬝ᵥ v from rfl, hv_dot,
          mul_one]
      linarith
    · let e₀ : Fin 2 ⊕ Fin 2 → ℝ := Pi.single (Sum.inr 0) 1
      have hray := dotProduct_bAlphaMatrix_mulVec_le bipartitePathFour (1 / 2) e₀
      have he₀_dot : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
      have hdeg_inr0 : bipartitePathFour.degree (Sum.inr 0) = 2 := by decide
      have he₀_quad : e₀ ⬝ᵥ (bAlphaMatrix bipartitePathFour (1 / 2) *ᵥ e₀) = 1 := by
        rw [bAlphaMatrix_half, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          bipartitePathFour.dotProduct_mulVec_degMatrix]
        simp [e₀, hdeg_inr0]
      rw [he₀_dot, mul_one, he₀_quad] at hray
      exact hray
  exact ⟨hle, connected_bipartitePathFour, hnot_iso, heig.trans hf.symm⟩

/-- Counterexample for degenerate part size `b = 0`: `completeBipartiteGraph (Fin 1) Empty` has
`|U| = 1`, `|W| = 0`, and is connected, yet at `α = 0` its largest $B_0$-eigenvalue is `0` while
`fAlpha 0 1 0 = 1`. -/
theorem thm45_counterexample_empty_right :
    (completeBipartiteGraph (Fin 1) Empty).Connected ∧
      bAlphaEigenvalues (completeBipartiteGraph (Fin 1) Empty) 0 ⟨0, Fintype.card_pos⟩ <
        fAlpha 0 1 0 := by
  let G := completeBipartiteGraph (Fin 1) Empty
  have hbot : G = ⊥ := by
    ext u v
    rcases u with i | e
    · rcases v with j | e
      · simp [G]
      · exact e.elim
    · exact e.elim
  have hconn : G.Connected :=
    ⟨fun u v ↦ by
      rcases u with i | e
      · rcases v with j | e
        · fin_cases i; fin_cases j; exact Reachable.refl _
        · exact e.elim
      · exact e.elim⟩
  have heig : bAlphaEigenvalues G 0 ⟨0, Fintype.card_pos⟩ = 0 := by
    have hmem : bAlphaEigenvalues G 0 ⟨0, Fintype.card_pos⟩ ∈ bAlphaSpectrum G 0 :=
      (mem_range_bAlphaEigenvalues_iff G 0 _).mp ⟨⟨0, Fintype.card_pos⟩, rfl⟩
    have hmat0 : bAlphaMatrix G (0 : ℝ) = 0 := by
      ext u v
      by_cases huv : u = v
      · subst huv
        have hdeg0 : G.degree u = 0 := by
          rw [← G.card_neighborFinset_eq_degree]
          have hemp : G.neighborFinset u = ∅ := by
            ext w; simp [hbot]
          rw [hemp, Finset.card_empty]
        rw [bAlphaMatrix_apply_self, hdeg0]
        simp
      · have hnadj : ¬ G.Adj u v := by simp [hbot]
        exact bAlphaMatrix_apply_of_ne_not_adj 0 huv hnadj
    rw [bAlphaSpectrum_def, bAlphaCharpoly_def, hmat0, Matrix.charpoly_zero,
      Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton,
      Multiset.mem_replicate] at hmem
    exact hmem.2
  have hf : fAlpha 0 1 0 = 1 := by
    simp [fAlpha_apply]
  refine ⟨hconn, ?_⟩
  rw [heig, hf]
  norm_num

end BipartiteLargestEigenvalue

/-! ### 3. Counterexample for Bipartite Smallest-Eigenvalue Equality at $m = 0$ -/

section BipartiteSmallestEigenvalue

/-- On the edgeless bipartite graph `⊥ : SimpleGraph (Fin 2)` (`m = 0`) at `α = 0`, equality
`λ_n(B_0) = (2 * m / n) * (2 - 3 * α) = 0` holds, even though `α ≠ 2 / 3` and `α < 1 / 2`. -/
theorem thm47_counterexample_bot_fin_two_zero :
    let G : SimpleGraph (Fin 2) := ⊥
    G.IsBipartite ∧
      bAlphaEigenvalues G 0 ⟨Fintype.card (Fin 2) - 1, by decide⟩ =
        (2 * (G.edgeFinset.card : ℝ) / (Fintype.card (Fin 2) : ℝ)) * (2 - 3 * (0 : ℝ)) ∧
      ¬ ((0 : ℝ) = 2 / 3 ∨ ((∃ r : ℕ, G.IsRegularOfDegree r) ∧ (1 / 2 : ℝ) ≤ 0)) := by
  intro G
  have hbip : G.IsBipartite :=
    ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) (by intro u v huv; cases huv)⟩
  have heig : bAlphaEigenvalues G 0 ⟨Fintype.card (Fin 2) - 1, by decide⟩ = 0 := by
    rw [bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues]
    exact G.last_lapEigenvalue_eq_zero
  have hrhs :
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card (Fin 2) : ℝ)) * (2 - 3 * (0 : ℝ)) = 0 := by
    simp [G]
  refine ⟨hbip, heig.trans hrhs.symm, ?_⟩
  rintro (h1 | ⟨_, h2⟩)
  · norm_num at h1
  · norm_num at h2

end BipartiteSmallestEigenvalue

/-! ### 4. Counterexample for Eigenvalue Multiplicity in Class $\Lambda$ ($K_3 \square K_3$) -/

section RooksGraphMultiplicity

/-- The $3 \times 3$ rook's graph $K_3 \square K_3$, realized as the Cartesian product
`(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` on `Fin 3 × Fin 3`. -/
def rooksGraphThree : SimpleGraph (Fin 3 × Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))

/-- Definitional expansion of `rooksGraphThree`. -/
theorem rooksGraphThree_def :
    rooksGraphThree = (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) := by
  rfl

@[simp, grind =]
theorem rooksGraphThree_adj (p q : Fin 3 × Fin 3) :
    rooksGraphThree.Adj p q ↔ (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1) := by
  simp [rooksGraphThree_def]

/-- Decidable adjacency instance for `rooksGraphThree`. -/
instance instDecidableRelRooksGraphThreeAdj : DecidableRel rooksGraphThree.Adj :=
  fun p q ↦ decidable_of_iff' _ (rooksGraphThree_adj p q)

/-- Explicit proper `3`-coloring `(i, j) ↦ i + j` of `rooksGraphThree`. -/
def rooksGraphThreeColoring : rooksGraphThree.Coloring (Fin 3) :=
  Coloring.mk (fun p : Fin 3 × Fin 3 ↦ p.1 + p.2) (by
    intro p q hpq
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      revert hpq <;> decide)

/-- Definitional expansion of `rooksGraphThreeColoring`. -/
theorem rooksGraphThreeColoring_def :
    (rooksGraphThreeColoring : Fin 3 × Fin 3 → Fin 3) = fun p ↦ p.1 + p.2 := by
  rfl

@[simp, grind =]
theorem rooksGraphThreeColoring_apply (p : Fin 3 × Fin 3) :
    rooksGraphThreeColoring p = p.1 + p.2 := by
  rfl

private lemma chromaticNumber_rooksGraphThree : rooksGraphThree.chromaticNumber = 3 := by
  refine le_antisymm rooksGraphThreeColoring.colorable.chromaticNumber_le ?_
  let s : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2)}
  have hs_clique : rooksGraphThree.IsClique (s : Set (Fin 3 × Fin 3)) := by
    intro x hx y hy hne
    rcases x with ⟨i₁, j₁⟩
    rcases y with ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      revert hx hy hne <;> decide
  have hs_card : s.card = 3 := by decide
  have hle := hs_clique.card_le_chromaticNumber
  rwa [hs_card, Nat.cast_ofNat] at hle

private lemma isRegularOfDegree_rooksGraphThree : rooksGraphThree.IsRegularOfDegree 4 := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

private lemma card_edgeFinset_rooksGraphThree : rooksGraphThree.edgeFinset.card = 18 := by
  have hsum : ∑ v : Fin 3 × Fin 3, rooksGraphThree.degree v =
      2 * rooksGraphThree.edgeFinset.card :=
    rooksGraphThree.sum_degrees_eq_twice_card_edges
  have hreg : ∑ v : Fin 3 × Fin 3, rooksGraphThree.degree v = 36 := by
    rw [Finset.sum_congr rfl fun v _ ↦ isRegularOfDegree_rooksGraphThree v,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rfl
  rw [hreg] at hsum
  omega

private lemma charpoly_adjMatrix_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
  have h := bAlphaCharpoly_top (V := Fin 3) (1 : ℝ)
  rw [bAlphaCharpoly_def, bAlphaMatrix_one, Fintype.card_fin] at h
  convert h using 2 <;> norm_num

private lemma charpoly_adjMatrix_rooksGraphThree :
    (rooksGraphThree.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 1) ^ 4 *
        (Polynomial.X - Polynomial.C (-2)) ^ 4 := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
  change (rooksGraphThree.adjMatrix ℝ).charpoly.eval t = _
  rw [Matrix.eval_charpoly]
  have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hneg : (Matrix.scalar (Fin 3 × Fin 3) t - rooksGraphThree.adjMatrix ℝ).det =
      -(rooksGraphThree.adjMatrix ℝ -
        t • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)).det := by
    have hmat : Matrix.scalar (Fin 3 × Fin 3) t - rooksGraphThree.adjMatrix ℝ =
        -(rooksGraphThree.adjMatrix ℝ -
          t • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)) := by
      ext p q
      by_cases hpq : p = q <;> simp [hpq]
    rw [hmat, Matrix.det_neg, hcard]
    norm_num
  have hksum : rooksGraphThree.adjMatrix ℝ - t • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) =
      Matrix.kroneckerSum ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ - t • 1)
        ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.kroneckerSum_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, Prod.ext_iff]
  let lam1 : Fin 3 → ℝ := ![2 - t, -1 - t, -1 - t]
  let lam2 : Fin 3 → ℝ := ![2, -1, -1]
  have hchar2 : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (lam2 i)) := by
    rw [charpoly_adjMatrix_top_fin_three, Fin.prod_univ_three]
    simp [lam2, sq, mul_assoc]
  have hchar1 : (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ - t • 1).charpoly) =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (lam1 i)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun s _ ↦ ?_)
    change (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ - t • 1).charpoly).eval s = _
    rw [Matrix.eval_charpoly]
    have hsh : Matrix.scalar (Fin 3) s - ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ - t • 1) =
        Matrix.scalar (Fin 3) (s + t) - (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsh, ← Matrix.eval_charpoly, hchar2, Polynomial.eval_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    fin_cases i <;> simp [lam1, lam2] <;> ring
  rw [hneg, hksum, Matrix.det_kroneckerSum_eq_prod_add _ _ lam1 lam2 hchar1 hchar2]
  simp only [Fin.prod_univ_three, lam1, lam2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma bAlphaCharpoly_rooksGraphThree (α : ℝ) :
    bAlphaCharpoly rooksGraphThree α =
      (Polynomial.X - Polynomial.C (4 * α)) *
        (Polynomial.X - Polynomial.C (3 - 2 * α)) ^ 4 *
        (Polynomial.X - Polynomial.C (6 - 8 * α)) ^ 4 := by
  have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by rw [Fintype.card_prod, Fintype.card_fin]
  by_cases hα : α = 1 / 2
  · subst hα
    have hB : bAlphaMatrix rooksGraphThree (1 / 2 : ℝ) =
        Matrix.diagonal fun _ : Fin 3 × Fin 3 ↦ (2 : ℝ) := by
      ext u v
      by_cases huv : u = v
      · subst huv
        rw [bAlphaMatrix_apply_self, isRegularOfDegree_rooksGraphThree u,
          Matrix.diagonal_apply_eq]
        norm_num
      · rw [bAlphaMatrix_apply_ne _ _ huv, Matrix.diagonal_apply_ne _ huv]
        split_ifs <;> norm_num
    rw [bAlphaCharpoly_def, hB, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
      hcard, show (4 * (1 / 2 : ℝ)) = 2 by norm_num,
      show (3 - 2 * (1 / 2 : ℝ)) = 2 by norm_num, show (6 - 8 * (1 / 2 : ℝ)) = 2 by norm_num]
    ring
  · refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    change (bAlphaCharpoly rooksGraphThree α).eval t = _
    rw [bAlphaCharpoly_def, Matrix.eval_charpoly]
    have hc : 2 * α - 1 ≠ 0 := by intro h; apply hα; linarith
    let s : ℝ := (t - 4 * (1 - α)) / (2 * α - 1)
    have hmat : Matrix.scalar (Fin 3 × Fin 3) t - bAlphaMatrix rooksGraphThree α =
        (2 * α - 1) • (Matrix.scalar (Fin 3 × Fin 3) s - rooksGraphThree.adjMatrix ℝ) := by
      ext u v
      by_cases huv : u = v
      · subst huv
        rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          bAlphaMatrix_apply_self, isRegularOfDegree_rooksGraphThree u,
          Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply_eq, adjMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ (rooksGraphThree.irrefl h).elim]
        dsimp only [s]; push_cast
        rw [sub_zero, mul_div_cancel₀ _ hc]; ring
      · rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ huv,
          bAlphaMatrix_apply_ne _ _ huv, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply_ne _ huv, adjMatrix_apply]
        split_ifs <;> ring
    have hev := Matrix.eval_charpoly (rooksGraphThree.adjMatrix ℝ) s
    rw [hmat, Matrix.det_smul, hcard, ← hev, charpoly_adjMatrix_rooksGraphThree]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    dsimp only [s]; field_simp [hc]; ring

private lemma bAlphaSpectrum_rooksGraphThree (α : ℝ) :
    bAlphaSpectrum rooksGraphThree α =
      {4 * α} + Multiset.replicate 4 (3 - 2 * α) + Multiset.replicate 4 (6 - 8 * α) := by
  have h1 := Polynomial.X_sub_C_ne_zero (4 * α)
  have h2 : (Polynomial.X - Polynomial.C (3 - 2 * α)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (Polynomial.X_sub_C_ne_zero _)
  have h3 : (Polynomial.X - Polynomial.C (6 - 8 * α)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (Polynomial.X_sub_C_ne_zero _)
  rw [bAlphaSpectrum_def, bAlphaCharpoly_rooksGraphThree α,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- The $3 \times 3$ rook's graph `rooksGraphThree` ($K_3 \square K_3$) belongs to the class
`IsInLambdaClass` ($\Lambda$) with chromatic number `3`, color-class size `3`, regularity `4`,
inter-part neighbor count `2`, and proper coloring `rooksGraphThreeColoring`. -/
theorem isInLambdaClass_rooksGraphThree : IsInLambdaClass rooksGraphThree := by
  rw [isInLambdaClass_iff]
  refine ⟨3, 3, 4, 2, rooksGraphThreeColoring, chromaticNumber_rooksGraphThree, by decide,
    isRegularOfDegree_rooksGraphThree, by decide, by decide, ?_, ?_⟩
  · intro k
    fin_cases k <;> decide
  · rintro ⟨i, j⟩ k hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> revert hk <;> decide

/-- The $3 \times 3$ rook's graph `rooksGraphThree` belongs to `IsInLambdaClass` with chromatic
number `3`, regularity `4`, and `18` edges, yet for every `α ∈ [0, 1]` with `α ≠ 1 / 2` the
chromatic ratio `μ = (2 * m / n) * ((χ * (1 - α) - α) / (χ - 1)) = 6 - 8 * α` has both algebraic
and geometric multiplicity `4 ≠ χ - 1` as an eigenvalue of `bAlphaMatrix rooksGraphThree α`. -/
theorem thm49_counterexample_rooks_three :
    IsInLambdaClass rooksGraphThree ∧
      rooksGraphThree.chromaticNumber = 3 ∧
      rooksGraphThree.IsRegularOfDegree 4 ∧
      rooksGraphThree.edgeFinset.card = 18 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ 1 / 2 →
        let χ := rooksGraphThree.chromaticNumber.toNat
        let μ := (2 * (rooksGraphThree.edgeFinset.card : ℝ) /
            (Fintype.card (Fin 3 × Fin 3) : ℝ)) * (((χ : ℝ) * (1 - α) - α) / ((χ : ℝ) - 1))
        (bAlphaSpectrum rooksGraphThree α).count μ = 4 ∧
          Module.finrank ℝ
              (LinearMap.ker ((bAlphaMatrix rooksGraphThree α).mulVecLin - μ • LinearMap.id)) =
            4 ∧
          (bAlphaSpectrum rooksGraphThree α).count μ ≠ χ - 1 := by
  refine ⟨isInLambdaClass_rooksGraphThree, chromaticNumber_rooksGraphThree,
    isRegularOfDegree_rooksGraphThree, card_edgeFinset_rooksGraphThree, ?_⟩
  intro α _ hα χ μ
  have hχ_val : χ = 3 := by
    dsimp only [χ]
    rw [chromaticNumber_rooksGraphThree]
    rfl
  have hμ_eq : μ = 6 - 8 * α := by
    dsimp only [μ]
    have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [card_edgeFinset_rooksGraphThree, hcard, hχ_val]
    push_cast
    ring
  have hne1 : 6 - 8 * α ≠ 4 * α := by
    intro h; apply hα; linarith
  have hne2 : 3 - 2 * α ≠ 6 - 8 * α := by
    intro h; apply hα; linarith
  have hcount : (bAlphaSpectrum rooksGraphThree α).count μ = 4 := by
    rw [hμ_eq, bAlphaSpectrum_rooksGraphThree α, Multiset.count_add, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_replicate, Multiset.count_replicate]
    simp [hne1, hne2]
  have hgeom : Module.finrank ℝ
      (LinearMap.ker ((bAlphaMatrix rooksGraphThree α).mulVecLin - μ • LinearMap.id)) = 4 := by
    rw [finrank_ker_bAlphaMatrix_sub_eq_count, hcount]
  exact ⟨hcount, hgeom, by omega⟩

end RooksGraphMultiplicity

/-! ### 5. Counterexample for the Printed Sachs-Coefficient Exponent on $K_2$ -/

section SachsCoefficientCounterexample

/-- On $K_2$ (`⊤ : SimpleGraph (Fin 2)`) at `k = 1` and `α = 0`, the linear coefficient of
`bAlphaCharpoly (⊤ : SimpleGraph (Fin 2)) 0` equals `-2`, whereas the printed Sachs-type sum using
the exponent `(2 * α - 1) ^ (n - c_2(H))` instead of `(2 * α - 1) ^ (k - c_2(H))` evaluates to
`2`, so the two expressions are unequal. -/
theorem cor51_counterexample_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let printedSum : ℝ :=
      ∑ H ∈ kModElemSubgraphs G 1,
        (-1 : ℝ) ^ modElemCompCount H * (2 : ℝ) ^ modElemCycleCount H *
          (1 - (0 : ℝ)) ^ modElemVertCount H *
          (2 * (0 : ℝ) - 1) ^ (Fintype.card (Fin 2) - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℝ)
    (bAlphaCharpoly G (0 : ℝ)).coeff (Fintype.card (Fin 2) - 1) = -2 ∧
      printedSum = 2 ∧
      (bAlphaCharpoly G (0 : ℝ)).coeff (Fintype.card (Fin 2) - 1) ≠ printedSum := by
  intro G printedSum
  have hcoeff : (bAlphaCharpoly G (0 : ℝ)).coeff (Fintype.card (Fin 2) - 1) = -2 := by
    rw [show Fintype.card (Fin 2) - 1 = 1 by decide, bAlphaCharpoly_completeGraph_fin_two]
    have hpoly : (Polynomial.X - Polynomial.C (0 : ℝ)) *
        (Polynomial.X - Polynomial.C (2 - 3 * (0 : ℝ))) =
        Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X := by
      simp [map_ofNat]
      ring
    rw [hpoly]
    simp [Polynomial.coeff_X_pow]
  have htrue := coeff_bAlphaCharpoly_eq G (0 : ℝ) (k := 1) (by decide)
  rw [hcoeff] at htrue
  have hrel : printedSum =
      -(∑ H ∈ kModElemSubgraphs G 1,
        (-1 : ℝ) ^ modElemCompCount H * (2 : ℝ) ^ modElemCycleCount H *
          (1 - (0 : ℝ)) ^ modElemVertCount H *
          (2 * (0 : ℝ) - 1) ^ (1 - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℝ)) := by
    dsimp only [printedSum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    obtain ⟨hncard, _⟩ := mem_kModElemSubgraphs_iff.mp hH
    have hiso_eq : modElemIsoVerts H = H.verts := by
      ext v
      simp only [mem_modElemIsoVerts_iff, and_iff_left_iff_imp]
      intro hv
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      have hvw : v ≠ w := hadj.ne
      have hsub : ({v, w} : Set (Fin 2)) ⊆ H.verts := Set.pair_subset hv hadj.snd_mem
      have h2 := (Set.ncard_pair hvw).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
      omega
    have hc2 : modElemVertCount H = 1 := by
      rw [modElemVertCount_def, hiso_eq, hncard]
    rw [hc2, show Fintype.card (Fin 2) = 2 by decide]
    norm_num
  have hprinted : printedSum = 2 := by linarith
  exact ⟨hcoeff, hprinted, by linarith⟩

end SachsCoefficientCounterexample

end Papers.arxiv_2406_06922
