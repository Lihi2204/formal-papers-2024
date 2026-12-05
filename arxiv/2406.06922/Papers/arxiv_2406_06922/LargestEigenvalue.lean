module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_06922.PosSemidef
public import Papers.arxiv_2406_06922.SpectraFamilies

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Bounds on the Largest $B_\alpha$-Eigenvalue

This module formalizes Subsection 4.2 of `arXiv:2406.06922v1`, establishing lower and upper bounds
on `bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩`, classical specializations to $A(G)$, $L(G)$,
and $Q(G)$, and the extremal characterization for connected bipartite graphs:

1. **Minimum-degree lower bound**: $\lambda_1(B_\alpha) \ge \alpha \delta(G)$ for nonempty finite
   simple graphs and $\alpha \ge 0$, plus the connected-graph specialization.
2. **Neighborhood-partition lower bound**: edge-partition counts `edgeCountIn`,
   `edgeCountOut`, `edgeCountBetween`, auxiliary polynomials `th43P`, `th43Q`, `th43Y`, `th43Z`,
   positivity `0 < th43Z`, $Y / Z \le \lambda_1(B_\alpha)$ for $\alpha \in [0, 1] \setminus
   \{1 / 2\}$, and Rayleigh equality via `th43TestVec`.
3. **Classical corollaries**: $\rho_1(G) \ge 2m / n$ and
   $q_1(G) \ge 4m / n$ with equality iff $G$ is regular, and the non-edgeless guarded Laplacian
   bound $\mu_1(G) \ge \Delta + 1$ with equality for connected graphs iff $\Delta = n - 1$.
4. **Piecewise maximum-degree upper bound**: $(2 - 3\alpha)\Delta$ on $[0, 1 / 2]$ and
   $\alpha\Delta$ on $(1 / 2, 1]$.
5. **Connected bipartite upper bound**: $\lambda_1(B_\alpha(G)) \le f_\alpha(a, b)$
   on $[0, 1]$, with equality for `[Nonempty U] [Nonempty W]` and $\alpha \ne 1 / 2$ iff
   $G = K_{U, W}$ (equivalently `Nonempty (G ≃g completeBipartiteGraph U W)`).

## Main declarations

- **Min-degree lower bound**: `alpha_mul_minDegree_le_bAlphaEigenvalues_zero`,
  `Connected.alpha_mul_minDegree_le_bAlphaEigenvalues_zero`.
- **Neighborhood-partition bound**: `edgeCountIn`, `edgeCountIn_def`, `edgeCountOut`,
  `edgeCountOut_def`, `edgeCountBetween`, `edgeCountBetween_def`,
  `edgeFinset_card_eq_degree_add_partition`, `th43P`, `th43P_def`, `th43P_apply`, `th43Q`,
  `th43Q_def`, `th43Q_apply`, `th43Y`, `th43Y_def`, `th43Y_apply`, `th43Z`, `th43Z_def`,
  `th43Z_apply`, `th43TestVec`, `th43TestVec_def`, `th43Q_pos_of_two_thirds_lt`, `th43Z_pos`,
  `bAlphaEigenvalues_zero_ge_th43_div`, `bAlphaEigenvalues_zero_eq_th43_div_iff`.
- **Classical corollaries**: `two_mul_edges_div_card_le_adjEigenvalues_zero`,
  `two_mul_edges_div_card_eq_adjEigenvalues_zero_iff`,
  `maxDegree_add_one_le_lapMatrixEigenvalues_zero`,
  `Connected.lapMatrixEigenvalues_zero_eq_maxDegree_add_one_iff`,
  `four_mul_edges_div_card_le_signlessLapEigenvalues_zero`,
  `four_mul_edges_div_card_eq_signlessLapEigenvalues_zero_iff`.
- **Piecewise max-degree upper bound**: `bAlphaEigenvalues_zero_le_maxDegree_piecewise`,
  `Connected.bAlphaEigenvalues_zero_le_maxDegree_piecewise`.
- **Connected bipartite upper bound**: `bAlphaEigenvalues_zero_le_fAlpha`,
  `bAlphaEigenvalues_zero_eq_fAlpha_iff`, `bAlphaEigenvalues_zero_eq_fAlpha_iff_nonempty_iso`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Subsection 4.2 (`\label{1d1}`, `\label{FG1}`–`\label{FG3}`).

## Formalization Notes

1. In the Laplacian specialization (`main.tex` lines 567–570), $\mu_1(G) \ge \Delta + 1$ requires
   `G.edgeFinset.Nonempty` (for edgeless graphs $\mu_1 = 0 < 1 = \Delta + 1$).
2. In the connected bipartite upper bound (`\label{1dh1}`, `main.tex` lines 661–665), the equality
   characterization requires `[Nonempty U] [Nonempty W]` (excluding $K_{1, 0}$ at $\alpha = 0$) and
   $\alpha \ne 1 / 2$ (at $\alpha = 1 / 2$, $B_{1 / 2}(G) = \frac{1}{2} D(G)$ attains
   $\frac{1}{2}\max(a, b) = f_{1/2}(a, b)$ whenever $\Delta(G) = \max(a, b)$, e.g. $P_4 \subset
   K_{2, 2}$).
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Matrix Polynomial

/-! ### 1. Minimum-Degree Lower Bound -/

section MinDegreeLowerBound

/-- For any nonempty finite simple graph `G` and any `α ≥ 0`, the largest $B_\alpha$-eigenvalue is
at least `α * G.minDegree`. -/
theorem alpha_mul_minDegree_le_bAlphaEigenvalues_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 ≤ α) :
    α * (G.minDegree : ℝ) ≤ bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ := by
  have hray := dotProduct_bAlphaMatrix_mulVec_le G α (1 : V → ℝ)
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have hquad : (1 : V → ℝ) ⬝ᵥ (bAlphaMatrix G α *ᵥ (1 : V → ℝ)) =
      α * ∑ i : V, (G.degree i : ℝ) := by rw [dotProduct_bAlphaMatrix_mulVec]; simp
  rw [h11, hquad] at hray
  have hdeg : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ ∑ i : V, (G.degree i : ℝ) :=
    calc (Fintype.card V : ℝ) * (G.minDegree : ℝ)
        = ∑ _i : V, (G.minDegree : ℝ) := by simp
      _ ≤ ∑ i : V, (G.degree i : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree i)
  have hmul : α * (G.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
      bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * (Fintype.card V : ℝ) :=
    calc α * (G.minDegree : ℝ) * (Fintype.card V : ℝ)
        = α * ((Fintype.card V : ℝ) * (G.minDegree : ℝ)) := by ring
      _ ≤ α * ∑ i : V, (G.degree i : ℝ) := mul_le_mul_of_nonneg_left hdeg hα
      _ ≤ bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * (Fintype.card V : ℝ) := hray
  exact le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr Fintype.card_pos)

/-- Connected-graph specialization of `alpha_mul_minDegree_le_bAlphaEigenvalues_zero`: for any
connected finite simple graph `G` and `α ∈ [0, 1]`, `α * G.minDegree ≤ λ₁(B_α(G))`. -/
theorem Connected.alpha_mul_minDegree_le_bAlphaEigenvalues_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * (G.minDegree : ℝ) ≤
      bAlphaEigenvalues G α ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ := by
  have : Nonempty V := hG.nonempty
  exact Papers.arxiv_2406_06922.alpha_mul_minDegree_le_bAlphaEigenvalues_zero G hα.1

end MinDegreeLowerBound

/-! ### 2. Maximum-Degree Neighborhood-Partition Lower Bound -/

section NeighborhoodPartitionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges $m_1 = |E(N_G(v_1))|$ with both endpoints in `G.neighborFinset v₁`. -/
def edgeCountIn (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ G.neighborFinset v₁).card

/-- Definitional expansion of `edgeCountIn`. -/
theorem edgeCountIn_def (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    edgeCountIn G v₁ =
      (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ G.neighborFinset v₁).card := by rfl

/-- Number of edges $m_2 = |E(V(G) \setminus N_G[v_1])|$ with both endpoints outside
$\{v_1\} \cup N_G(v_1)$. -/
def edgeCountOut (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ≠ v₁ ∧ u ∉ G.neighborFinset v₁).card

/-- Definitional expansion of `edgeCountOut`. -/
theorem edgeCountOut_def (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    edgeCountOut G v₁ =
      (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ≠ v₁ ∧ u ∉ G.neighborFinset v₁).card := by rfl

/-- Number of edges $m_3$ connecting `G.neighborFinset v₁` to $V(G) \setminus N_G[v_1]$. -/
def edgeCountBetween (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) : ℕ :=
  (G.edgeFinset.filter fun e ↦
    (∃ u ∈ e, u ∈ G.neighborFinset v₁) ∧
      ∃ w ∈ e, w ≠ v₁ ∧ w ∉ G.neighborFinset v₁).card

/-- Definitional expansion of `edgeCountBetween`. -/
theorem edgeCountBetween_def (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    edgeCountBetween G v₁ =
      (G.edgeFinset.filter fun e ↦
        (∃ u ∈ e, u ∈ G.neighborFinset v₁) ∧
          ∃ w ∈ e, w ≠ v₁ ∧ w ∉ G.neighborFinset v₁).card := by rfl

private lemma two_mul_card_edgeFinset_filter_all (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : V → Prop) [DecidablePred Q] :
    2 * ((G.edgeFinset.filter fun e ↦ ∀ u ∈ e, Q u).card : ℝ) =
      ∑ i : V, ∑ j : V, if G.Adj i j ∧ Q i ∧ Q j then (1 : ℝ) else 0 := by
  let S := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, Q u
  let P := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ Q p.1 ∧ Q p.2
  have hsum : (∑ i : V, ∑ j : V, if G.Adj i j ∧ Q i ∧ Q j then (1 : ℝ) else 0) = (P.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hsum]
  suffices hcard : P.card = 2 * S.card by exact_mod_cast hcard.symm
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ S := fun p hp ↦ by
    rcases (Finset.mem_filter.mp hp).2 with ⟨hadj, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun u hu ↦ ?_⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
  have hfib : ∀ e ∈ S, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨heG, heQ⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeFinset.mp heG
      have hu := heQ u (Sym2.mem_mk_left u w); have hw := heQ w (Sym2.mem_mk_right u w)
      have hset : P.filter (fun p ↦ s(p.1, p.2) = s(u, w)) = {(u, w), (w, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ ⟨hadj, hu, hw⟩,
          Or.inl ⟨h1, h2⟩⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ ⟨hadj.symm, hw, hu⟩, Or.inr ⟨h1, h2⟩⟩)⟩
      rw [hset, Finset.card_pair fun h ↦ G.ne_of_adj hadj (Prod.mk.inj h).1]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma edgeCountBetween_eq_ordered (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    (edgeCountBetween G v₁ : ℝ) =
      ∑ i : V, ∑ j : V,
        if G.Adj i j ∧ i ∈ G.neighborFinset v₁ ∧ (j ≠ v₁ ∧ j ∉ G.neighborFinset v₁)
        then (1 : ℝ) else 0 := by
  let S := G.edgeFinset.filter fun e ↦
    (∃ u ∈ e, u ∈ G.neighborFinset v₁) ∧ ∃ w ∈ e, w ≠ v₁ ∧ w ∉ G.neighborFinset v₁
  let P := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    G.Adj p.1 p.2 ∧ p.1 ∈ G.neighborFinset v₁ ∧ (p.2 ≠ v₁ ∧ p.2 ∉ G.neighborFinset v₁)
  have hsum : (∑ i : V, ∑ j : V,
      if G.Adj i j ∧ i ∈ G.neighborFinset v₁ ∧ (j ≠ v₁ ∧ j ∉ G.neighborFinset v₁)
      then (1 : ℝ) else 0) = (P.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hsum, edgeCountBetween_def]
  suffices hcard : P.card = S.card by exact_mod_cast hcard.symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
  · rcases (Finset.mem_filter.mp hp).2 with ⟨hadj, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj,
      ⟨p.1, Sym2.mem_mk_left _ _, h1⟩, ⟨p.2, Sym2.mem_mk_right _ _, h2⟩⟩
  · rcases (Finset.mem_filter.mp hp₁).2 with ⟨_, h1N, _⟩
    rcases (Finset.mem_filter.mp hp₂).2 with ⟨_, _, _, h2notN⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ h1N) h2notN
  · rcases Finset.mem_filter.mp he with ⟨heG, ⟨u, hu_mem, huN⟩, ⟨w, hw_mem, hwO⟩⟩
    have he_eq : e = s(u, w) :=
      (Sym2.mem_and_mem_iff (fun (h : u = w) ↦ hwO.2 (h ▸ huN))).mp ⟨hu_mem, hw_mem⟩
    subst he_eq
    exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, G.mem_edgeFinset.mp heG, huN, hwO⟩, rfl⟩

private lemma edgeCountBetween_eq_ordered_symm (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    (edgeCountBetween G v₁ : ℝ) =
      ∑ i : V, ∑ j : V,
        if G.Adj i j ∧ (i ≠ v₁ ∧ i ∉ G.neighborFinset v₁) ∧ j ∈ G.neighborFinset v₁
        then (1 : ℝ) else 0 := by
  rw [edgeCountBetween_eq_ordered, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    if_congr ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩, fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩ rfl rfl

private lemma sum_eq_mul_degree_left (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (r : ℝ) :
    (∑ i : V, ∑ j : V, if i = v₁ ∧ G.Adj v₁ j then r else 0) = r * (G.degree v₁ : ℝ) := by
  rw [G.degree_eq_sum_if_adj (R := ℝ) v₁, Finset.mul_sum, Finset.sum_eq_single v₁
    (fun b _ hb ↦ by simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]) (by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [true_and]; split_ifs <;> ring

private lemma sum_eq_mul_degree_right (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (r : ℝ) :
    (∑ i : V, ∑ j : V, if j = v₁ ∧ G.Adj i v₁ then r else 0) = r * (G.degree v₁ : ℝ) := by
  rw [Finset.sum_comm]
  have hswap : (∑ j : V, ∑ i : V, if j = v₁ ∧ G.Adj i v₁ then r else 0) =
      ∑ j : V, ∑ i : V, if j = v₁ ∧ G.Adj v₁ i then r else 0 :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      if_congr (and_congr_right fun _ ↦ G.adj_comm i v₁) rfl rfl
  rw [hswap, sum_eq_mul_degree_left]

private lemma sum_adj_weight_three_class (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (w : V → V → ℝ) (w01 w11 w22 w12 : ℝ)
    (h01 : ∀ j, G.Adj v₁ j → w v₁ j = w01 ∧ w j v₁ = w01)
    (h11 : ∀ i j, G.Adj i j → i ∈ G.neighborFinset v₁ → j ∈ G.neighborFinset v₁ → w i j = w11)
    (h22 : ∀ i j, G.Adj i j → (i ≠ v₁ ∧ i ∉ G.neighborFinset v₁) →
      (j ≠ v₁ ∧ j ∉ G.neighborFinset v₁) → w i j = w22)
    (h12 : ∀ i j, G.Adj i j → i ∈ G.neighborFinset v₁ → (j ≠ v₁ ∧ j ∉ G.neighborFinset v₁) →
      w i j = w12 ∧ w j i = w12) :
    (∑ i : V, ∑ j : V, if G.Adj i j then w i j else 0) =
      2 * (w01 * (G.degree v₁ : ℝ) + w11 * (edgeCountIn G v₁ : ℝ) +
        w22 * (edgeCountOut G v₁ : ℝ) + w12 * (edgeCountBetween G v₁ : ℝ)) := by
  have hv₁_notN : v₁ ∉ G.neighborFinset v₁ := G.notMem_neighborFinset_self v₁
  have hpt : ∀ i j : V,
      (if G.Adj i j then w i j else 0) =
        (if i = v₁ ∧ G.Adj v₁ j then w01 else 0) + (if j = v₁ ∧ G.Adj i v₁ then w01 else 0) +
        w11 * (if G.Adj i j ∧ i ∈ G.neighborFinset v₁ ∧ j ∈ G.neighborFinset v₁ then 1 else 0) +
        w22 * (if G.Adj i j ∧ (i ≠ v₁ ∧ i ∉ G.neighborFinset v₁) ∧
            (j ≠ v₁ ∧ j ∉ G.neighborFinset v₁) then 1 else 0) +
        w12 * (if G.Adj i j ∧ i ∈ G.neighborFinset v₁ ∧ (j ≠ v₁ ∧ j ∉ G.neighborFinset v₁)
            then 1 else 0) +
        w12 * (if G.Adj i j ∧ (i ≠ v₁ ∧ i ∉ G.neighborFinset v₁) ∧ j ∈ G.neighborFinset v₁
            then 1 else 0) := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · have hij : i ≠ j := G.ne_of_adj hadj
      by_cases hi1 : i = v₁
      · subst hi1; have hj1 : j ≠ i := hij.symm
        rw [ite_eq_left hadj, (h01 j hadj).1, ite_eq_left ⟨rfl, hadj⟩,
          ite_eq_right (fun h ↦ hj1 h.1), ite_eq_right (fun h ↦ hv₁_notN h.2.1),
          ite_eq_right (fun h ↦ h.2.1.1 rfl), ite_eq_right (fun h ↦ hv₁_notN h.2.1),
          ite_eq_right (fun h ↦ h.2.1.1 rfl)]; ring
      · by_cases hj1 : j = v₁
        · subst hj1
          rw [ite_eq_left hadj, (h01 i hadj.symm).2, ite_eq_right (fun h ↦ hi1 h.1),
            ite_eq_left ⟨rfl, hadj⟩, ite_eq_right (fun h ↦ hv₁_notN h.2.2),
            ite_eq_right (fun h ↦ h.2.2.1 rfl), ite_eq_right (fun h ↦ h.2.2.1 rfl),
            ite_eq_right (fun h ↦ hv₁_notN h.2.2)]; ring
        · by_cases hiN : i ∈ G.neighborFinset v₁ <;> by_cases hjN : j ∈ G.neighborFinset v₁
          · rw [ite_eq_left hadj, h11 i j hadj hiN hjN, ite_eq_right (fun h ↦ hi1 h.1),
              ite_eq_right (fun h ↦ hj1 h.1), ite_eq_left ⟨hadj, hiN, hjN⟩,
              ite_eq_right (fun h ↦ h.2.1.2 hiN), ite_eq_right (fun h ↦ h.2.2.2 hjN),
              ite_eq_right (fun h ↦ h.2.1.2 hiN)]; ring
          · rw [ite_eq_left hadj, (h12 i j hadj hiN ⟨hj1, hjN⟩).1, ite_eq_right (fun h ↦ hi1 h.1),
              ite_eq_right (fun h ↦ hj1 h.1), ite_eq_right (fun h ↦ hjN h.2.2),
              ite_eq_right (fun h ↦ h.2.1.2 hiN), ite_eq_left ⟨hadj, hiN, hj1, hjN⟩,
              ite_eq_right (fun h ↦ hjN h.2.2)]; ring
          · rw [ite_eq_left hadj, (h12 j i hadj.symm hjN ⟨hi1, hiN⟩).2,
              ite_eq_right (fun h ↦ hi1 h.1), ite_eq_right (fun h ↦ hj1 h.1),
              ite_eq_right (fun h ↦ hiN h.2.1), ite_eq_right (fun h ↦ h.2.2.2 hjN),
              ite_eq_right (fun h ↦ hiN h.2.1), ite_eq_left ⟨hadj, ⟨hi1, hiN⟩, hjN⟩]; ring
          · rw [ite_eq_left hadj, h22 i j hadj ⟨hi1, hiN⟩ ⟨hj1, hjN⟩,
              ite_eq_right (fun h ↦ hi1 h.1), ite_eq_right (fun h ↦ hj1 h.1),
              ite_eq_right (fun h ↦ hiN h.2.1), ite_eq_left ⟨hadj, ⟨hi1, hiN⟩, ⟨hj1, hjN⟩⟩,
              ite_eq_right (fun h ↦ hiN h.2.1), ite_eq_right (fun h ↦ hjN h.2.2)]; ring
    · have h1 : ¬ (i = v₁ ∧ G.Adj v₁ j) := fun ⟨h, ha⟩ ↦ hadj (h ▸ ha)
      have h2 : ¬ (j = v₁ ∧ G.Adj i v₁) := fun ⟨h, ha⟩ ↦ hadj (h ▸ ha)
      simp only [hadj, h1, h2, ↓reduceIte, false_and, mul_zero, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_eq_mul_degree_left, sum_eq_mul_degree_right,
    ← two_mul_card_edgeFinset_filter_all G (fun u ↦ u ∈ G.neighborFinset v₁), ← edgeCountIn_def,
    ← two_mul_card_edgeFinset_filter_all G (fun u ↦ u ≠ v₁ ∧ u ∉ G.neighborFinset v₁),
    ← edgeCountOut_def, ← edgeCountBetween_eq_ordered, ← edgeCountBetween_eq_ordered_symm]
  ring

/-- Three-way edge-partition identity around a vertex `v₁`:
`|E(G)| = d_G(v₁) + m₁ + m₂ + m₃`. -/
theorem edgeFinset_card_eq_degree_add_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ : V) :
    G.edgeFinset.card =
      G.degree v₁ + edgeCountIn G v₁ + edgeCountOut G v₁ + edgeCountBetween G v₁ := by
  have h1 := sum_adj_weight_three_class G v₁ (fun _ _ ↦ (1 : ℝ)) 1 1 1 1
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩)
  have htot : (∑ i : V, ∑ j : V, if G.Adj i j then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    have hdeg := congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hdeg
    rw [← hdeg]
    exact Finset.sum_congr rfl fun i _ ↦ (G.degree_eq_sum_if_adj (R := ℝ) i).symm
  rw [htot] at h1
  have hR : (G.edgeFinset.card : ℝ) =
      ((G.degree v₁ + edgeCountIn G v₁ + edgeCountOut G v₁ + edgeCountBetween G v₁ : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR

private lemma three_class_quadratic_forms (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (a b c : ℝ) :
    let x : V → ℝ := fun u ↦ if u = v₁ then a else if u ∈ G.neighborFinset v₁ then b else c
    let restCard : ℝ := (Fintype.card V : ℝ) - (G.degree v₁ : ℝ) - 1
    (x ⬝ᵥ x = a ^ 2 + (G.degree v₁ : ℝ) * b ^ 2 + restCard * c ^ 2) ∧
    ((∑ i : V, ∑ j : V, if G.Adj i j then x i * x j else 0) =
      2 * (a * b * (G.degree v₁ : ℝ) + b ^ 2 * (edgeCountIn G v₁ : ℝ) +
        c ^ 2 * (edgeCountOut G v₁ : ℝ) + b * c * (edgeCountBetween G v₁ : ℝ))) ∧
    ((∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 =
      (a - b) ^ 2 * (G.degree v₁ : ℝ) + (b - c) ^ 2 * (edgeCountBetween G v₁ : ℝ)) := by
  intro x restCard
  have hv₁_notN : v₁ ∉ G.neighborFinset v₁ := G.notMem_neighborFinset_self v₁
  have hx1 : x v₁ = a := by simp only [x, ↓reduceIte]
  have hxN : ∀ u ∈ G.neighborFinset v₁, x u = b := fun u hu ↦ by
    have huv : u ≠ v₁ := fun h ↦ hv₁_notN (h ▸ hu)
    simp only [x, huv, hu, ↓reduceIte]
  have hxO : ∀ u, u ≠ v₁ ∧ u ∉ G.neighborFinset v₁ → x u = c := fun u ⟨huv, hu⟩ ↦ by
    simp only [x, huv, hu, ↓reduceIte]
  let O : Finset V := (Finset.univ.erase v₁) \ G.neighborFinset v₁
  have hN_sub : G.neighborFinset v₁ ⊆ Finset.univ.erase v₁ := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hv₁_notN (h ▸ hu), Finset.mem_univ u⟩
  have hO_card : (O.card : ℝ) = restCard := by
    have hc : (G.neighborFinset v₁).card + O.card = (Finset.univ.erase v₁).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hN_sub]
    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v₁),
      Finset.card_univ] at hc
    have hcR := congrArg (Nat.cast (R := ℝ)) hc
    rw [Nat.cast_add, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v₁⟩), Nat.cast_one] at hcR
    dsimp only [restCard]; linarith
  have hxx : x ⬝ᵥ x = a ^ 2 + (G.degree v₁ : ℝ) * b ^ 2 + restCard * c ^ 2 := by
    change ∑ u : V, x u * x u = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
      ← Finset.union_sdiff_of_subset hN_sub, Finset.sum_union Finset.disjoint_sdiff]
    have hsN : ∑ u ∈ G.neighborFinset v₁, x u * x u = (G.degree v₁ : ℝ) * b ^ 2 := by
      have h : ∀ u ∈ G.neighborFinset v₁, x u * x u = b ^ 2 := fun u hu ↦ by
        rw [hxN u hu, sq]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hsO : ∑ u ∈ O, x u * x u = restCard * c ^ 2 := by
      have h : ∀ u ∈ O, x u * x u = c ^ 2 := fun u hu ↦ by
        rcases Finset.mem_sdiff.mp hu with ⟨he, hn⟩
        rw [hxO u ⟨(Finset.mem_erase.mp he).1, hn⟩, sq]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, hO_card]
    rw [hx1, ← sq, hsN, hsO, add_assoc]
  have hadj := sum_adj_weight_three_class G v₁ (fun i j ↦ x i * x j) (a * b) (b ^ 2) (c ^ 2) (b * c)
    (fun j hj ↦ by
      rw [hx1, hxN j ((G.mem_neighborFinset v₁ j).mpr hj)]; exact ⟨rfl, mul_comm b a⟩)
    (fun i j _ hi hj ↦ by rw [hxN i hi, hxN j hj, sq])
    (fun i j _ hi hj ↦ by rw [hxO i hi, hxO j hj, sq])
    (fun i j _ hi hj ↦ by rw [hxN i hi, hxO j hj]; exact ⟨rfl, mul_comm c b⟩)
  have hlap_raw := sum_adj_weight_three_class G v₁ (fun i j ↦ (x i - x j) ^ 2)
    ((a - b) ^ 2) 0 0 ((b - c) ^ 2)
    (fun j hj ↦ by
      rw [hx1, hxN j ((G.mem_neighborFinset v₁ j).mpr hj)]; exact ⟨rfl, by ring⟩)
    (fun i j _ hi hj ↦ by rw [hxN i hi, hxN j hj]; ring)
    (fun i j _ hi hj ↦ by rw [hxO i hi, hxO j hj]; ring)
    (fun i j _ hi hj ↦ by rw [hxN i hi, hxO j hj]; exact ⟨rfl, by ring⟩)
  exact ⟨hxx, hadj, by rw [hlap_raw]; ring⟩

/-- Auxiliary polynomial $P(\alpha, \Delta) = (2\alpha - 1)((\alpha - 1)(3\alpha - 2)\Delta + 2)$
from `\label{FG3}`. -/
def th43P (α : ℝ) (Δ : ℕ) : ℝ :=
  (2 * α - 1) * ((α - 1) * (3 * α - 2) * (Δ : ℝ) + 2)

/-- Definitional expansion of `th43P`. -/
theorem th43P_def (α : ℝ) (Δ : ℕ) :
    th43P α Δ = (2 * α - 1) * ((α - 1) * (3 * α - 2) * (Δ : ℝ) + 2) := by rfl

/-- Evaluation formula for `th43P`. -/
@[simp, grind =]
theorem th43P_apply (α : ℝ) (Δ : ℕ) :
    th43P α Δ = (2 * α - 1) * ((α - 1) * (3 * α - 2) * (Δ : ℝ) + 2) := by rfl

/-- Auxiliary cubic polynomial $Q(\alpha) = 16\alpha^2 - 6\alpha^3 - 10\alpha + 2$ from
`\label{FG3}`. -/
def th43Q (α : ℝ) : ℝ := 16 * α ^ 2 - 6 * α ^ 3 - 10 * α + 2

/-- Definitional expansion of `th43Q`. -/
theorem th43Q_def (α : ℝ) : th43Q α = 16 * α ^ 2 - 6 * α ^ 3 - 10 * α + 2 := by rfl

/-- Evaluation formula for `th43Q`. -/
@[simp, grind =]
theorem th43Q_apply (α : ℝ) : th43Q α = 16 * α ^ 2 - 6 * α ^ 3 - 10 * α + 2 := by rfl

/-- Numerator $Y$ of the neighborhood-partition lower bound `\label{FG1}`. -/
def th43Y (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (α : ℝ) : ℝ :=
  let Δ : ℝ := (G.maxDegree : ℝ); let m₁ : ℝ := (edgeCountIn G v₁ : ℝ)
  let m₂ : ℝ := (edgeCountOut G v₁ : ℝ); let m₃ : ℝ := (edgeCountBetween G v₁ : ℝ)
  let P : ℝ := th43P α G.maxDegree; let Q : ℝ := th43Q α
  (α ^ 2 * (3 * α - 1) ^ 2 * (Δ + 1) ^ 2 * (2 * α * m₂ + (1 - α) * m₃) +
      (1 - α) * (2 * α - 1) ^ 2 * (2 * Δ + 5 * α - 3 * α ^ 2) ^ 2 * Δ) * P ^ 2 +
    4 * (2 * α - 1) ^ 2 * (Δ + 1) *
      ((2 * α - 1) * Δ * (2 * Δ + 5 * α - 3 * α ^ 2) + α * (3 * α - 1) * (Δ + 1) * m₃) * P * Q +
    4 * (2 * α - 1) ^ 2 * (Δ + 1) ^ 2 * (2 * α * m₁ + (1 - α) * (Δ + m₃)) * Q ^ 2

/-- Definitional expansion of `th43Y`. -/
theorem th43Y_def (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (α : ℝ) :
    th43Y G v₁ α =
      ((α ^ 2 * (3 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
          (2 * α * (edgeCountOut G v₁ : ℝ) + (1 - α) * (edgeCountBetween G v₁ : ℝ)) +
        (1 - α) * (2 * α - 1) ^ 2 *
          (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) ^ 2 * (G.maxDegree : ℝ)) *
          (th43P α G.maxDegree) ^ 2 +
      4 * (2 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) *
        ((2 * α - 1) * (G.maxDegree : ℝ) * (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) +
          α * (3 * α - 1) * ((G.maxDegree : ℝ) + 1) * (edgeCountBetween G v₁ : ℝ)) *
        th43P α G.maxDegree * th43Q α +
      4 * (2 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
        (2 * α * (edgeCountIn G v₁ : ℝ) +
          (1 - α) * ((G.maxDegree : ℝ) + (edgeCountBetween G v₁ : ℝ))) * (th43Q α) ^ 2) := by rfl

/-- Evaluation formula for `th43Y`. -/
@[simp, grind =]
theorem th43Y_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (α : ℝ) :
    th43Y G v₁ α =
      ((α ^ 2 * (3 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
          (2 * α * (edgeCountOut G v₁ : ℝ) + (1 - α) * (edgeCountBetween G v₁ : ℝ)) +
        (1 - α) * (2 * α - 1) ^ 2 *
          (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) ^ 2 * (G.maxDegree : ℝ)) *
          (th43P α G.maxDegree) ^ 2 +
      4 * (2 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) *
        ((2 * α - 1) * (G.maxDegree : ℝ) * (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) +
          α * (3 * α - 1) * ((G.maxDegree : ℝ) + 1) * (edgeCountBetween G v₁ : ℝ)) *
        th43P α G.maxDegree * th43Q α +
      4 * (2 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
        (2 * α * (edgeCountIn G v₁ : ℝ) +
          (1 - α) * ((G.maxDegree : ℝ) + (edgeCountBetween G v₁ : ℝ))) * (th43Q α) ^ 2) := by rfl

/-- Rayleigh test vector `x` from `\label{1w2}` (Case 1, when `th43P α G.maxDegree ≠ 0`) and
Case 2 (`1_{N_G(v₁)}` when `th43P α G.maxDegree = 0`). -/
noncomputable def th43TestVec (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (α : ℝ) : V → ℝ :=
  if th43P α G.maxDegree ≠ 0 then
    fun u ↦
      if u = v₁ then 1 - (2 - 5 * α + 3 * α ^ 2) / (2 * ((G.maxDegree : ℝ) + 1))
      else if u ∈ G.neighborFinset v₁ then th43Q α / th43P α G.maxDegree
      else α * (3 * α - 1) / (2 * (2 * α - 1))
  else fun u ↦ if u = v₁ then 0 else if u ∈ G.neighborFinset v₁ then 1 else 0

/-- Definitional expansion of `th43TestVec`. -/
theorem th43TestVec_def (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (α : ℝ) :
    th43TestVec G v₁ α =
      if th43P α G.maxDegree ≠ 0 then
        fun u ↦
          if u = v₁ then 1 - (2 - 5 * α + 3 * α ^ 2) / (2 * ((G.maxDegree : ℝ) + 1))
          else if u ∈ G.neighborFinset v₁ then th43Q α / th43P α G.maxDegree
          else α * (3 * α - 1) / (2 * (2 * α - 1))
      else fun u ↦ if u = v₁ then 0 else if u ∈ G.neighborFinset v₁ then 1 else 0 := by rfl

/-- On `(2 / 3, 1)`, the cubic `th43Q α` is strictly positive. -/
theorem th43Q_pos_of_two_thirds_lt {α : ℝ} (h1 : 2 / 3 < α) (h2 : α < 1) : 0 < th43Q α := by
  have hid : th43Q α = 2 / 3 + (α - 2 / 3) * (4 - 6 * (α - 1) ^ 2) := by rw [th43Q_def]; ring
  rw [hid]; have hsq : (α - 1) ^ 2 < 1 / 9 := by nlinarith
  nlinarith

end NeighborhoodPartitionDefs

section NeighborhoodPartitionDenom

variable {V : Type*} [Fintype V]

/-- Denominator $Z$ of the neighborhood-partition lower bound `\label{FG2}`. -/
def th43Z (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  let Δ : ℝ := (G.maxDegree : ℝ); let P : ℝ := th43P α G.maxDegree; let Q : ℝ := th43Q α
  ((2 * α - 1) ^ 2 * (2 * Δ + 5 * α - 3 * α ^ 2) ^ 2 +
      α ^ 2 * (3 * α - 1) ^ 2 * (Δ + 1) ^ 2 * ((Fintype.card V : ℝ) - Δ - 1)) * P ^ 2 +
    4 * Δ * (Δ + 1) ^ 2 * (2 * α - 1) ^ 2 * Q ^ 2

/-- Definitional expansion of `th43Z`. -/
theorem th43Z_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    th43Z G α =
      (((2 * α - 1) ^ 2 * (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) ^ 2 +
          α ^ 2 * (3 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
            ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) - 1)) * (th43P α G.maxDegree) ^ 2 +
      4 * (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) ^ 2 * (2 * α - 1) ^ 2 * (th43Q α) ^ 2) := by
  rfl

/-- Evaluation formula for `th43Z`. -/
@[simp, grind =]
theorem th43Z_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    th43Z G α =
      (((2 * α - 1) ^ 2 * (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) ^ 2 +
          α ^ 2 * (3 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
            ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) - 1)) * (th43P α G.maxDegree) ^ 2 +
      4 * (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) ^ 2 * (2 * α - 1) ^ 2 * (th43Q α) ^ 2) := by
  rfl

private lemma th43Q_pos_of_th43P_eq_zero {Δ : ℕ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hne : α ≠ 1 / 2) (hP : th43P α Δ = 0) : 0 < th43Q α := by
  have hfac0 : (α - 1) * (3 * α - 2) * (Δ : ℝ) + 2 = 0 :=
    (mul_eq_zero.mp hP).resolve_left fun h ↦ hne (by linarith)
  have hα_lt1 : α < 1 := lt_of_le_of_ne hα.2 fun h1 ↦ by rw [h1] at hfac0; norm_num at hfac0
  have hα_gt23 : 2 / 3 < α := by
    by_contra hle; push Not at hle
    have h1 : 0 ≤ (α - 1) * (3 * α - 2) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (α - 1) * (3 * α - 2) * (Δ : ℝ) := mul_nonneg h1 (Nat.cast_nonneg _)
    linarith
  exact th43Q_pos_of_two_thirds_lt hα_gt23 hα_lt1

/-- For any finite simple graph `G` with at least one edge and any `α ∈ [0, 1]` with `α ≠ 1 / 2`,
the denominator `th43Z G α` is strictly positive. -/
theorem th43Z_pos [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hne : α ≠ 1 / 2) :
    0 < th43Z G α := by
  have hΔ_pos_nat : 0 < G.maxDegree :=
    Nat.pos_of_ne_zero (G.maxDegree_eq_zero_iff.not.mpr (G.edgeFinset_nonempty.mp he))
  have hΔ_ge1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.one_le_cast.mpr hΔ_pos_nat
  have h2α_sq : 0 < (2 * α - 1) ^ 2 := sq_pos_of_ne_zero fun h ↦ hne (by linarith)
  have hrest_nn : 0 ≤ (Fintype.card V : ℝ) - (G.maxDegree : ℝ) - 1 := by
    have hc : ((G.maxDegree + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr G.maxDegree_lt_card_verts
    push_cast at hc; linarith
  rw [th43Z_def]
  by_cases hP : th43P α G.maxDegree = 0
  · have hQ_pos : 0 < th43Q α := th43Q_pos_of_th43P_eq_zero hα hne hP
    rw [hP]
    have : 0 < 4 * (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) ^ 2 *
        (2 * α - 1) ^ 2 * (th43Q α) ^ 2 := by positivity
    linarith
  · have hP2_pos : 0 < (th43P α G.maxDegree) ^ 2 := sq_pos_of_ne_zero hP
    have hquad_pos : 0 < 2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2 := by
      have : 0 ≤ 5 * α - 3 * α ^ 2 := by nlinarith [hα.1, hα.2]
      linarith
    have h1_pos : 0 < ((2 * α - 1) ^ 2 * (2 * (G.maxDegree : ℝ) + 5 * α - 3 * α ^ 2) ^ 2 +
        α ^ 2 * (3 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 *
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) - 1)) * (th43P α G.maxDegree) ^ 2 :=
      mul_pos (add_pos_of_pos_of_nonneg (mul_pos h2α_sq (sq_pos_of_pos hquad_pos))
        (by positivity)) hP2_pos
    have h2_nn : 0 ≤ 4 * (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) ^ 2 *
        (2 * α - 1) ^ 2 * (th43Q α) ^ 2 := by positivity
    linarith

end NeighborhoodPartitionDenom

section NeighborhoodPartitionMain

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma th43TestVec_quad_and_norm {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) {v₁ : V} (hv₁ : G.degree v₁ = G.maxDegree) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hne : α ≠ 1 / 2) :
    ∃ s : ℝ, 0 < s ∧
      th43TestVec G v₁ α ⬝ᵥ (bAlphaMatrix G α *ᵥ th43TestVec G v₁ α) = s * th43Y G v₁ α ∧
      th43TestVec G v₁ α ⬝ᵥ th43TestVec G v₁ α = s * th43Z G α := by
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (G.maxDegree_eq_zero_iff.not.mpr (G.edgeFinset_nonempty.mp he)))
  have h2α_ne : 2 * α - 1 ≠ 0 := fun h ↦ hne (by linarith)
  by_cases hP : th43P α G.maxDegree ≠ 0
  · let Δ : ℝ := (G.maxDegree : ℝ); let P : ℝ := th43P α G.maxDegree; let Q : ℝ := th43Q α
    let m₁ : ℝ := (edgeCountIn G v₁ : ℝ); let m₂ : ℝ := (edgeCountOut G v₁ : ℝ)
    let m₃ : ℝ := (edgeCountBetween G v₁ : ℝ); let A : ℝ := 2 * Δ + 5 * α - 3 * α ^ 2
    let K : ℝ := α * (3 * α - 1)
    let a : ℝ := 1 - (2 - 5 * α + 3 * α ^ 2) / (2 * (Δ + 1))
    let b : ℝ := Q / P; let c : ℝ := K / (2 * (2 * α - 1))
    let D : ℝ := 4 * (2 * α - 1) ^ 2 * (Δ + 1) ^ 2 * P ^ 2
    have hD_pos : 0 < D := by
      have := sq_pos_of_ne_zero h2α_ne; have := sq_pos_of_ne_zero hP; positivity
    have haD : a * (2 * (Δ + 1)) = A := by
      dsimp only [a, A]; rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]; ring
    have hbP : b * P = Q := div_mul_cancel₀ Q hP
    have hc2 : c * (2 * (2 * α - 1)) = K := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h2α_ne)
    have hvec : th43TestVec G v₁ α =
        fun u ↦ if u = v₁ then a else if u ∈ G.neighborFinset v₁ then b else c := by
      rw [th43TestVec_def, ite_eq_left hP]
    obtain ⟨hxx, hadj, hlap⟩ := three_class_quadratic_forms G v₁ a b c
    refine ⟨1 / D, one_div_pos.mpr hD_pos, ?_, ?_⟩
    · rw [hvec, dotProduct_bAlphaMatrix_mulVec_eq_adj_add_lap, hadj, hlap, hv₁, one_div_mul_eq_div]
      refine (eq_div_iff hD_pos.ne').mpr ?_; rw [th43Y_def]
      dsimp only [D, K, A, m₁, m₂, m₃, Δ, P, Q] at haD hbP hc2 ⊢
      linear_combination
        ((1 - α) * (a * (2 * (Δ + 1)) + A) + 4 * (2 * α - 1) * (Δ + 1) * b) *
          Δ * (2 * α - 1) ^ 2 * P ^ 2 * haD +
        (4 * (2 * α - 1) * Δ * A * P + 4 * (Δ + 1) * ((2 * α * m₁ + (1 - α) * (Δ + m₃)) *
          (b * P + Q) + m₃ * K * P)) * (Δ + 1) * (2 * α - 1) ^ 2 * hbP +
        ((2 * α * m₂ + (1 - α) * m₃) * (c * (2 * (2 * α - 1)) + K) +
          4 * (2 * α - 1) ^ 2 * m₃ * b) * (Δ + 1) ^ 2 * P ^ 2 * hc2
    · rw [hvec, hxx, hv₁, one_div_mul_eq_div]
      refine (eq_div_iff hD_pos.ne').mpr ?_; rw [th43Z_def]
      dsimp only [D, K, A, Δ, P, Q] at haD hbP hc2 ⊢
      linear_combination
        (2 * α - 1) ^ 2 * P ^ 2 * (a * (2 * (Δ + 1)) + A) * haD +
        4 * Δ * (Δ + 1) ^ 2 * (2 * α - 1) ^ 2 * (b * P + Q) * hbP +
        ((Fintype.card V : ℝ) - Δ - 1) * (Δ + 1) ^ 2 * P ^ 2 * (c * (2 * (2 * α - 1)) + K) * hc2
  · push Not at hP
    have hQ_pos : 0 < th43Q α := th43Q_pos_of_th43P_eq_zero hα hne hP
    let D : ℝ := 4 * (2 * α - 1) ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 * (th43Q α) ^ 2
    have hD_pos : 0 < D := by
      have : 0 < (2 * α - 1) ^ 2 := sq_pos_of_ne_zero h2α_ne
      positivity
    have hvec : th43TestVec G v₁ α =
        fun u ↦ if u = v₁ then (0 : ℝ) else if u ∈ G.neighborFinset v₁ then 1 else 0 := by
      rw [th43TestVec_def, ite_eq_right (not_not.mpr hP)]
    obtain ⟨hxx, hadj, hlap⟩ := three_class_quadratic_forms G v₁ 0 1 0
    refine ⟨1 / D, one_div_pos.mpr hD_pos, ?_, ?_⟩
    · rw [hvec, dotProduct_bAlphaMatrix_mulVec_eq_adj_add_lap, hadj, hlap, hv₁, th43Y_def, hP,
        one_div_mul_eq_div]
      refine (eq_div_iff hD_pos.ne').mpr ?_; dsimp only [D]; ring
    · rw [hvec, hxx, hv₁, th43Z_def, hP, one_div_mul_eq_div]
      refine (eq_div_iff hD_pos.ne').mpr ?_; dsimp only [D]; ring

/-- **Maximum-degree neighborhood-partition lower bound**: for any finite simple
graph `G` with at least one edge, any vertex `v₁` attaining `G.degree v₁ = G.maxDegree`, and any
`α ∈ [0, 1]` with `α ≠ 1 / 2`, `th43Y G v₁ α / th43Z G α ≤ λ₁(B_α(G))`. -/
theorem bAlphaEigenvalues_zero_ge_th43_div [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) {v₁ : V} (hv₁ : G.degree v₁ = G.maxDegree) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hne : α ≠ 1 / 2) :
    th43Y G v₁ α / th43Z G α ≤ bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ := by
  have hZ_pos : 0 < th43Z G α := th43Z_pos he hα hne
  obtain ⟨s, hs_pos, hY, hZ⟩ := th43TestVec_quad_and_norm he hv₁ hα hne
  have hray := dotProduct_bAlphaMatrix_mulVec_le G α (th43TestVec G v₁ α)
  rw [hY, hZ] at hray; rw [div_le_iff₀ hZ_pos]
  exact le_of_mul_le_mul_left (by linarith :
    s * th43Y G v₁ α ≤ s * (bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * th43Z G α)) hs_pos

/-- Equality in the neighborhood-partition lower bound `th43Y G v₁ α / th43Z G α ≤ λ₁(B_α(G))`
holds if and only if `th43TestVec G v₁ α` is an eigenvector of `bAlphaMatrix G α` for
`λ₁(B_α(G))`. -/
theorem bAlphaEigenvalues_zero_eq_th43_div_iff [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) {v₁ : V} (hv₁ : G.degree v₁ = G.maxDegree)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hne : α ≠ 1 / 2) :
    bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ = th43Y G v₁ α / th43Z G α ↔
      bAlphaMatrix G α *ᵥ th43TestVec G v₁ α =
        bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ • th43TestVec G v₁ α := by
  have hZ_pos : 0 < th43Z G α := th43Z_pos he hα hne
  obtain ⟨s, hs_pos, hY, hZ⟩ := th43TestVec_quad_and_norm he hv₁ hα hne
  constructor
  · intro heq
    refine bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_zero G α ?_
    rw [hY, hZ, heq]; field_simp [hZ_pos.ne']
  · intro heig
    have hdot : th43TestVec G v₁ α ⬝ᵥ (bAlphaMatrix G α *ᵥ th43TestVec G v₁ α) =
        bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ *
          (th43TestVec G v₁ α ⬝ᵥ th43TestVec G v₁ α) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    rw [hY, hZ] at hdot
    exact eq_div_of_mul_eq hZ_pos.ne' (mul_left_cancel₀ hs_pos.ne' (by linarith)).symm

end NeighborhoodPartitionMain

/-! ### 3. Classical Degree and Edge Bounds (Corollaries for $A(G)$, $L(G)$, and $Q(G)$) -/

section ClassicalCorollaries

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma th43_div_zero_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) (v₁ : V) :
    th43Y G v₁ 0 / th43Z G 0 =
      (G.maxDegree : ℝ) + 1 +
        (edgeCountBetween G v₁ : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) := by
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (G.maxDegree_eq_zero_iff.not.mpr (G.edgeFinset_nonempty.mp he)))
  have hΔ1_pos : 0 < (G.maxDegree : ℝ) + 1 := by linarith
  have hP0 : th43P 0 G.maxDegree = -2 * ((G.maxDegree : ℝ) + 1) := by rw [th43P_def]; ring
  have hQ0 : th43Q 0 = 2 := by rw [th43Q_def]; norm_num
  have hY0 : th43Y G v₁ 0 =
      16 * ((G.maxDegree : ℝ) + 1) ^ 2 *
        ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) ^ 2 + (edgeCountBetween G v₁ : ℝ)) := by
    rw [th43Y_def, hP0, hQ0]; ring
  have hZ0 : th43Z G 0 = 16 * (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) ^ 3 := by
    rw [th43Z_def, hP0, hQ0]; ring
  rw [hY0, hZ0]; field_simp [hΔ_pos.ne', hΔ1_pos.ne']

/-- **Average-degree lower bound on the largest adjacency eigenvalue**: for any
nonempty finite simple graph `G`, `2 * |E(G)| / |V| ≤ ρ₁(G)`. -/
theorem two_mul_edges_div_card_le_adjEigenvalues_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ≤
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases he : G.edgeFinset.Nonempty
  · obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
    have hth := bAlphaEigenvalues_zero_ge_th43_div he hv₁.symm
      ⟨zero_le_one, le_rfl⟩ (by norm_num : (1 : ℝ) ≠ 1 / 2)
    rw [bAlphaEigenvalues_one_eq_adjEigenvalues] at hth
    have hP1 : th43P 1 G.maxDegree = 2 := by rw [th43P_def]; ring
    have hQ1 : th43Q 1 = 2 := by rw [th43Q_def]; norm_num
    have hm : (G.edgeFinset.card : ℝ) =
        (G.maxDegree : ℝ) + (edgeCountIn G v₁ : ℝ) + (edgeCountOut G v₁ : ℝ) +
          (edgeCountBetween G v₁ : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) (edgeFinset_card_eq_degree_add_partition G v₁)
      simpa [hv₁, Nat.cast_add] using hc
    have hY1 : th43Y G v₁ 1 = 32 * ((G.maxDegree : ℝ) + 1) ^ 2 * (G.edgeFinset.card : ℝ) := by
      rw [th43Y_def, hP1, hQ1, hm]; ring
    have hZ1 : th43Z G 1 = 16 * ((G.maxDegree : ℝ) + 1) ^ 2 * (Fintype.card V : ℝ) := by
      rw [th43Z_def, hP1, hQ1]; ring
    have hdiv : th43Y G v₁ 1 / th43Z G 1 =
        (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
      have hΔ1_ne : (G.maxDegree : ℝ) + 1 ≠ 0 := by positivity
      rw [hY1, hZ1]; field_simp [hΔ1_ne, hcard_pos.ne']; ring
    rwa [← hdiv]
  · have hcard0 : G.edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    rw [hcard0, Nat.cast_zero, mul_zero, zero_div, ← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.adjSpectralRadius_nonneg

/-- Equality `(2 * |E(G)|) / |V| = ρ₁(G)` holds if and only if `G` is regular. -/
theorem two_mul_edges_div_card_eq_adjEigenvalues_zero_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) =
        G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ↔
      ∃ r : ℕ, G.IsRegularOfDegree r := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have hquad : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    have hsum := congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hsum
    simpa [dotProduct, G.adjMatrix_mulVec_apply, G.card_neighborFinset_eq_degree] using hsum
  constructor
  · intro heq
    have hdot : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) =
        G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
      rw [hquad, h11, ← adjEigenvalues_def, ← heq, div_mul_cancel₀ _ hcard_pos.ne']
    have heig := mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_zero G.isHermitian_adjMatrix_real hdot
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    have hv := congrFun heig v; have hv₀ := congrFun heig v₀
    simp only [G.adjMatrix_mulVec_apply, Pi.one_apply, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul] at hv hv₀
    exact Nat.cast_injective (R := ℝ) (hv.trans hv₀.symm)
  · rintro ⟨r, hreg⟩
    have h2m : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
      have h := G.sum_degrees_eq_twice_card_edges
      simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
      exact_mod_cast h.symm
    have hmul : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (r : ℝ) • (1 : V → ℝ) := by
      ext v; simp [G.adjMatrix_mulVec_apply, G.card_neighborFinset_eq_degree, hreg.degree_eq v]
    have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
      simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have hρ : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
      rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, G.adjSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hmul
    rw [h2m, mul_div_cancel_left₀ _ hcard_pos.ne', hρ]

private lemma lapMatrixEigenvalues_zero_le_card [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ ≤ (Fintype.card V : ℝ) := by
  classical
  by_cases hV2 : 2 ≤ Fintype.card V
  · obtain ⟨x, hx1, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀_zero (G.isHermitian_lapMatrix ℝ)
    have hquad_G : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one, lapMatrixEigenvalues_def]
    have hle_top : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x) := by
      rw [← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply',
        G.lapMatrix_toLinearMap₂' ℝ x, (⊤ : SimpleGraph V).lapMatrix_toLinearMap₂' ℝ x]
      refine div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) zero_le_two
      by_cases hadj : G.Adj i j
      · simp [hadj, (top_adj i j).mpr (G.ne_of_adj hadj)]
      · simp only [hadj, ↓reduceIte]; split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    have htop_ray := dotProduct_mulVec_le_eigenvalues₀_zero
      ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ) x
    have htop_val : ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) := by
      rw [← lapMatrixEigenvalues_def, ← bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues,
        bAlphaEigenvalues_top_zero_of_le_half hV2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [htop_val, hx1, mul_one] at htop_ray; linarith
  · have hV1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    have h0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := Fin.ext (by simp [hV1])
    rw [h0, G.last_lapEigenvalue_eq_zero]; positivity

/-- **Maximum-degree lower bound on the largest Laplacian eigenvalue** (guarded by
`G.edgeFinset.Nonempty`): `G.maxDegree + 1 ≤ μ₁(G)`. -/
theorem maxDegree_add_one_le_lapMatrixEigenvalues_zero [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    (G.maxDegree : ℝ) + 1 ≤ G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
  have hth := bAlphaEigenvalues_zero_ge_th43_div he hv₁.symm
    ⟨le_rfl, zero_le_one⟩ (by norm_num : (0 : ℝ) ≠ 1 / 2)
  rw [bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues, th43_div_zero_eq he v₁] at hth
  have hm3_nn : 0 ≤ (edgeCountBetween G v₁ : ℝ) /
      ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) := by positivity
  linarith

/-- For a connected finite simple graph `G` with at least one edge, equality
`μ₁(G) = G.maxDegree + 1` holds if and only if `G.maxDegree = Fintype.card V - 1`. -/
theorem Connected.lapMatrixEigenvalues_zero_eq_maxDegree_add_one_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (he : G.edgeFinset.Nonempty) :
    G.lapMatrixEigenvalues ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ =
        (G.maxDegree : ℝ) + 1 ↔
      G.maxDegree = Fintype.card V - 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (G.maxDegree_eq_zero_iff.not.mpr (G.edgeFinset_nonempty.mp he)))
  have hΔ1_pos : 0 < (G.maxDegree : ℝ) + 1 := by linarith
  constructor
  · intro heq
    have hth := bAlphaEigenvalues_zero_ge_th43_div he hv₁.symm
      ⟨le_rfl, zero_le_one⟩ (by norm_num : (0 : ℝ) ≠ 1 / 2)
    rw [bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues, heq, th43_div_zero_eq he v₁] at hth
    have hm3_div0 : (edgeCountBetween G v₁ : ℝ) /
        ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) = 0 :=
      le_antisymm (by linarith) (by positivity)
    have hm3_0 : edgeCountBetween G v₁ = 0 := by
      have h0 : (edgeCountBetween G v₁ : ℝ) = 0 :=
        (div_eq_zero_iff.mp hm3_div0).resolve_right (mul_pos hΔ_pos hΔ1_pos).ne'
      exact_mod_cast h0
    let S : Set V := {u : V | u = v₁ ∨ u ∈ G.neighborFinset v₁}
    have hcut : ∀ i ∈ S, ∀ j ∉ S, G.adjMatrix ℝ i j = 0 := fun i hi j hj ↦ by
      have hij_not : ¬ G.Adj i j := by
        intro hadj; rcases hi with rfl | hiN
        · exact hj (Or.inr ((G.mem_neighborFinset i j).mpr hadj))
        · have hmem : s(i, j) ∈ G.edgeFinset.filter fun e ↦
              (∃ u ∈ e, u ∈ G.neighborFinset v₁) ∧
                ∃ w ∈ e, w ≠ v₁ ∧ w ∉ G.neighborFinset v₁ :=
            Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, ⟨i, Sym2.mem_mk_left i j, hiN⟩,
              ⟨j, Sym2.mem_mk_right i j, fun h ↦ hj (Or.inl h), fun h ↦ hj (Or.inr h)⟩⟩
          have : 0 < edgeCountBetween G v₁ := Finset.card_pos.mpr ⟨s(i, j), hmem⟩; omega
      simp [adjMatrix_apply, hij_not]
    have hSc_empty : ¬ Sᶜ.Nonempty := fun hSc ↦
      ((isPermIrreducible_def _).mp (connected_isPermIrreducible_adjMatrix (R := ℝ) hG))
        ⟨S, ⟨v₁, Or.inl rfl⟩, hSc, hcut⟩
    have hN_eq : G.neighborFinset v₁ = Finset.univ.erase v₁ := by
      ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun hu h ↦ G.notMem_neighborFinset_self v₁ (h ▸ hu), fun hne ↦ ?_⟩
      have huS : u ∈ S := by by_contra hu; exact hSc_empty ⟨u, hu⟩
      exact huS.resolve_left hne
    calc G.maxDegree = G.degree v₁ := hv₁
      _ = (G.neighborFinset v₁).card := (G.card_neighborFinset_eq_degree v₁).symm
      _ = (Finset.univ.erase v₁).card := by rw [hN_eq]
      _ = Fintype.card V - 1 := by simp
  · intro hmax
    have hge := maxDegree_add_one_le_lapMatrixEigenvalues_zero he
    have hle := lapMatrixEigenvalues_zero_le_card G
    have hcast : (G.maxDegree : ℝ) + 1 = (Fintype.card V : ℝ) := by
      rw [hmax, Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
    linarith

/-- **Average-degree lower bound on the largest signless Laplacian eigenvalue**:
for any nonempty finite simple graph `G`, `4 * |E(G)| / |V| ≤ q₁(G)`. -/
theorem four_mul_edges_div_card_le_signlessLapEigenvalues_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (4 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ≤
      signlessLapEigenvalues G ⟨0, Fintype.card_pos⟩ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases he : G.edgeFinset.Nonempty
  · obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
    have hth := bAlphaEigenvalues_zero_ge_th43_div he hv₁.symm
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 / 3 : ℝ) ≠ 1 / 2)
    have h3 := three_mul_bAlphaEigenvalues_two_thirds_eq_signlessLapEigenvalues G
      ⟨0, Fintype.card_pos⟩
    have hP23 : th43P (2 / 3) G.maxDegree = 2 / 3 := by rw [th43P_def]; ring
    have hQ23 : th43Q (2 / 3) = 2 / 3 := by rw [th43Q_def]; norm_num
    have hm : (G.edgeFinset.card : ℝ) =
        (G.maxDegree : ℝ) + (edgeCountIn G v₁ : ℝ) + (edgeCountOut G v₁ : ℝ) +
          (edgeCountBetween G v₁ : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) (edgeFinset_card_eq_degree_add_partition G v₁)
      simpa [hv₁, Nat.cast_add] using hc
    have hY23 : th43Y G v₁ (2 / 3) =
        (64 / 243) * ((G.maxDegree : ℝ) + 1) ^ 2 * (G.edgeFinset.card : ℝ) := by
      rw [th43Y_def, hP23, hQ23, hm]; ring
    have hZ23 : th43Z G (2 / 3) =
        (16 / 81) * ((G.maxDegree : ℝ) + 1) ^ 2 * (Fintype.card V : ℝ) := by
      rw [th43Z_def, hP23, hQ23]; ring
    have hdiv : th43Y G v₁ (2 / 3) / th43Z G (2 / 3) =
        (4 * (G.edgeFinset.card : ℝ)) / (3 * (Fintype.card V : ℝ)) := by
      have hc_ne : ((G.maxDegree : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      rw [hY23, hZ23]; field_simp [hc_ne, hcard_pos.ne']; ring
    rw [hdiv] at hth
    have hmul := mul_le_mul_of_nonneg_left hth (by norm_num : (0 : ℝ) ≤ 3)
    rw [h3] at hmul
    have hlhs : 3 * ((4 * (G.edgeFinset.card : ℝ)) / (3 * (Fintype.card V : ℝ))) =
        (4 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by field_simp [hcard_pos.ne']
    rwa [hlhs] at hmul
  · have hcard0 : G.edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    rw [hcard0, Nat.cast_zero, mul_zero, zero_div]
    exact signlessLapEigenvalues_nonneg G _

/-- Equality `(4 * |E(G)|) / |V| = q₁(G)` holds if and only if `G` is regular. -/
theorem four_mul_edges_div_card_eq_signlessLapEigenvalues_zero_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (4 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) =
        signlessLapEigenvalues G ⟨0, Fintype.card_pos⟩ ↔
      ∃ r : ℕ, G.IsRegularOfDegree r := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have hquad : (1 : V → ℝ) ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
      4 * (G.edgeFinset.card : ℝ) := by
    have hsum := congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hsum
    have hdot : (1 : V → ℝ) ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
        ∑ v : V, 2 * (G.degree v : ℝ) := by
      simp only [dotProduct, G.signlessLapMatrix_mulVec_apply, Pi.one_apply, one_mul, mul_one,
        Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hdot, ← Finset.mul_sum, hsum]; ring
  constructor
  · intro heq
    have hdot : (1 : V → ℝ) ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
        (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
      rw [hquad, h11, ← signlessLapEigenvalues_apply, ← heq, div_mul_cancel₀ _ hcard_pos.ne']
    have heig := mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_zero
      (G.isHermitian_signlessLapMatrix ℝ) hdot
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    have hv := congrFun heig v; have hv₀ := congrFun heig v₀
    simp only [G.signlessLapMatrix_mulVec_apply, Pi.one_apply, mul_one, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul] at hv hv₀
    exact Nat.cast_injective (by linarith : (G.degree v : ℝ) = (G.degree v₀ : ℝ))
  · rintro ⟨r, hreg⟩
    have h2m : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
      have h := G.sum_degrees_eq_twice_card_edges
      simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
      exact_mod_cast h.symm
    have h4m : 4 * (G.edgeFinset.card : ℝ) = 2 * (r : ℝ) * (Fintype.card V : ℝ) := by linarith
    rw [h4m, mul_div_cancel_right₀ _ hcard_pos.ne', signlessLapEigenvalues_apply,
      ← G.signlessLapSpectralRadius_eq_eigenvalues₀_zero, hreg.signlessLapSpectralRadius_eq]

end ClassicalCorollaries

/-! ### 4. Continuous Piecewise Maximum-Degree Upper Bound -/

section MaxDegreeUpperBound

/-- For any nonempty finite simple graph `G` and any `α ∈ [0, 1]`, the largest
$B_\alpha$-eigenvalue is bounded above by `(2 - 3 * α) * G.maxDegree` for `α ≤ 1 / 2` and by
`α * G.maxDegree` for `α > 1 / 2`. -/
theorem bAlphaEigenvalues_zero_le_maxDegree_piecewise {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ ≤
      if α ≤ 1 / 2 then (2 - 3 * α) * (G.maxDegree : ℝ) else α * (G.maxDegree : ℝ) := by
  obtain ⟨x, hx1, hx_eig⟩ := exists_unit_eigenvector_bAlphaEigenvalues_zero G α
  have hquad : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  split_ifs with hle
  · have hD_le : ∑ i : V, (G.degree i : ℝ) * x i ^ 2 ≤ (G.maxDegree : ℝ) :=
      calc ∑ i : V, (G.degree i : ℝ) * x i ^ 2
          ≤ ∑ i : V, (G.maxDegree : ℝ) * x i ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree i)) (sq_nonneg _)
        _ = (G.maxDegree : ℝ) * (x ⬝ᵥ x) := by rw [← Finset.mul_sum]; simp [dotProduct, sq]
        _ = (G.maxDegree : ℝ) := by rw [hx1, mul_one]
    have hL_le : (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 ≤
        2 * (G.maxDegree : ℝ) := by
      rw [← G.lapMatrix_toLinearMap₂' ℝ x, Matrix.toLinearMap₂'_apply']
      have hray := dotProduct_mulVec_le_eigenvalues₀_zero (G.isHermitian_lapMatrix ℝ) x
      rw [hx1, mul_one, ← lapMatrixEigenvalues_def] at hray
      refine hray.trans ((maxLapEigenvalue_le_sup_edge_degree_sum G).trans ?_)
      have hsup : G.edgeFinset.sup
          (fun e ↦ Sym2.lift ⟨fun u v ↦ G.degree u + G.degree v, fun _ _ ↦ add_comm _ _⟩ e) ≤
          2 * G.maxDegree := Finset.sup_le fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have hu := G.degree_le_maxDegree u; have hv := G.degree_le_maxDegree v
          change G.degree u + G.degree v ≤ 2 * G.maxDegree; omega
      exact_mod_cast hsup
    rw [← hquad, dotProduct_bAlphaMatrix_mulVec]
    have h1 := mul_le_mul_of_nonneg_left hD_le hα.1
    have h2 := mul_le_mul_of_nonneg_left hL_le (by linarith : 0 ≤ 1 - 2 * α)
    linarith
  · have hgt : 1 / 2 < α := lt_of_not_ge hle
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    obtain ⟨k, -, hk_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |x i|)
      Finset.univ_nonempty
    have hxk_pos : 0 < |x k| := by
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
      exact lt_of_lt_of_le (abs_pos.mpr hw) (hk_max w (Finset.mem_univ w))
    let y : V → ℝ := if 0 ≤ x k then x else -x
    have hy_eig : bAlphaMatrix G α *ᵥ y = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ • y := by
      dsimp only [y]; split_ifs
      · exact hx_eig
      · rw [Matrix.mulVec_neg, hx_eig, smul_neg]
    have hyk_eq : y k = |x k| := by
      dsimp only [y]; split_ifs with h0
      · exact (abs_of_nonneg h0).symm
      · simp [abs_of_neg (lt_of_not_ge h0)]
    have hyk_pos : 0 < y k := hyk_eq ▸ hxk_pos
    have hy_le : ∀ j : V, y j ≤ y k := fun j ↦
      calc y j ≤ |y j| := le_abs_self _
        _ = |x j| := by dsimp only [y]; split_ifs <;> simp
        _ ≤ |x k| := hk_max j (Finset.mem_univ j)
        _ = y k := hyk_eq.symm
    have hrow := congrFun hy_eig k
    rw [bAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum_le : ∑ u ∈ G.neighborFinset k, y u ≤ (G.degree k : ℝ) * y k :=
      (Finset.sum_le_sum fun u _ ↦ hy_le u).trans_eq (by simp [G.card_neighborFinset_eq_degree])
    have hmul_le :
        bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * y k ≤ α * (G.maxDegree : ℝ) * y k :=
      calc bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * y k
          = (1 - α) * (G.degree k : ℝ) * y k + (2 * α - 1) * ∑ u ∈ G.neighborFinset k, y u :=
            hrow.symm
        _ ≤ (1 - α) * (G.degree k : ℝ) * y k + (2 * α - 1) * ((G.degree k : ℝ) * y k) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (by linarith))
        _ = α * (G.degree k : ℝ) * y k := by ring
        _ ≤ α * (G.maxDegree : ℝ) * y k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.degree_le_maxDegree k)) hα.1) hyk_pos.le
    exact le_of_mul_le_mul_right hmul_le hyk_pos

/-- Connected-graph specialization of `bAlphaEigenvalues_zero_le_maxDegree_piecewise`. -/
theorem Connected.bAlphaEigenvalues_zero_le_maxDegree_piecewise {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    bAlphaEigenvalues G α ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ ≤
      if α ≤ 1 / 2 then (2 - 3 * α) * (G.maxDegree : ℝ) else α * (G.maxDegree : ℝ) := by
  have : Nonempty V := hG.nonempty
  exact Papers.arxiv_2406_06922.bAlphaEigenvalues_zero_le_maxDegree_piecewise G hα

end MaxDegreeUpperBound

/-! ### 5. Connected Bipartite Upper Bound -/

section ConnectedBipartiteHelpers

variable {U W : Type*} [Fintype U] [Fintype W]

private lemma degree_completeBipartiteGraph_inl' [DecidableRel (completeBipartiteGraph U W).Adj]
    (u : U) : (completeBipartiteGraph U W).degree (Sum.inl u) = Fintype.card W := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph U W).neighborFinset (Sum.inl u) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext x; cases x <;> simp [mem_neighborFinset], Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr' [DecidableRel (completeBipartiteGraph U W).Adj]
    (w : W) : (completeBipartiteGraph U W).degree (Sum.inr w) = Fintype.card U := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph U W).neighborFinset (Sum.inr w) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
      ext x; cases x <;> simp [mem_neighborFinset], Finset.card_map, Finset.card_univ]

private lemma mul_right_lt_fAlpha [Nonempty U] [Nonempty W] {α : ℝ} (hne : α ≠ 1 / 2) :
    (1 - α) * (Fintype.card W : ℝ) < fAlpha α (Fintype.card U) (Fintype.card W) := by
  simp only [fAlpha_apply]
  have hp : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2α : 0 < (2 * α - 1) ^ 2 := sq_pos_of_ne_zero fun h ↦ hne (by linarith)
  have hlt : |(1 - α) * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ))| <
      Real.sqrt ((1 - α) ^ 2 * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ)) ^ 2 +
        4 * (2 * α - 1) ^ 2 * (Fintype.card U : ℝ) * (Fintype.card W : ℝ)) := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have hpos : 0 < 4 * (2 * α - 1) ^ 2 * (Fintype.card U : ℝ) * (Fintype.card W : ℝ) := by
      positivity
    linarith [show ((1 - α) * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ))) ^ 2 =
      (1 - α) ^ 2 * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ)) ^ 2 by ring]
  have habs : (1 - α) * ((Fintype.card W : ℝ) - (Fintype.card U : ℝ)) ≤
      |(1 - α) * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ))| := by
    rw [show (1 - α) * ((Fintype.card W : ℝ) - (Fintype.card U : ℝ)) =
      -((1 - α) * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ))) by ring]
    exact neg_le_abs _
  linarith

private lemma mul_left_lt_fAlpha [Nonempty U] [Nonempty W] {α : ℝ} (hne : α ≠ 1 / 2) :
    (1 - α) * (Fintype.card U : ℝ) < fAlpha α (Fintype.card U) (Fintype.card W) := by
  rw [fAlpha_comm]; exact mul_right_lt_fAlpha hne

end ConnectedBipartiteHelpers

private lemma exists_missing_bipartite_edge {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    (hbip : G ≤ completeBipartiteGraph U W) (hne : G ≠ completeBipartiteGraph U W) :
    ∃ u : U, ∃ w : W, ¬ G.Adj (Sum.inl u) (Sum.inr w) := by
  by_contra hall; push Not at hall
  apply hne; ext a b; refine ⟨fun h ↦ hbip h, fun h ↦ ?_⟩
  rcases a with u | w <;> rcases b with u' | w'
  · simp [completeBipartiteGraph_adj] at h
  · exact hall u w'
  · exact (hall u' w).symm
  · simp [completeBipartiteGraph_adj] at h

section ConnectedBipartiteUpperBound

variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

private lemma bAlphaMatrix_le_of_half_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H)
    {α : ℝ} (hαh : 1 / 2 < α) (hα1 : α ≤ 1) (i j : V) :
    bAlphaMatrix G α i j ≤ bAlphaMatrix H α i j := by
  by_cases hij : i = j
  · subst hij; rw [bAlphaMatrix_apply_self, bAlphaMatrix_apply_self]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hGH))
      (sub_nonneg.mpr hα1)
  · rw [bAlphaMatrix_apply_ne G α hij, bAlphaMatrix_apply_ne H α hij]
    by_cases hGij : G.Adj i j
    · simp [hGij, hGH hGij]
    · simp only [hGij, ↓reduceIte]; split_ifs
      · linarith
      · exact le_rfl

private lemma edge_diff_sq_sum_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (x : V → ℝ) :
    (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 ≤
      (∑ i : V, ∑ j : V, if H.Adj i j then (x i - x j) ^ 2 else 0) / 2 :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    by_cases hGij : G.Adj i j
    · rw [ite_eq_left hGij, ite_eq_left (hGH hGij)]
    · rw [ite_eq_right hGij]; split_ifs
      · exact sq_nonneg _
      · exact le_rfl) zero_le_two

private lemma bAlphaQuad_mono_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H)
    {α : ℝ} (hα0 : 0 ≤ α) (hαh : α ≤ 1 / 2) (x : V → ℝ) :
    x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) ≤ x ⬝ᵥ (bAlphaMatrix H α *ᵥ x) := by
  rw [dotProduct_bAlphaMatrix_mulVec, dotProduct_bAlphaMatrix_mulVec]
  have hdeg : ∑ i : V, (G.degree i : ℝ) * x i ^ 2 ≤ ∑ i : V, (H.degree i : ℝ) * x i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hGH)) (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left hdeg hα0)
    (mul_le_mul_of_nonneg_left (edge_diff_sq_sum_le hGH x) (by linarith))

private lemma bAlphaQuad_mono_of_half_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H)
    {α : ℝ} (hαh : 1 / 2 < α) (hα1 : α ≤ 1) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) ≤ x ⬝ᵥ (bAlphaMatrix H α *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (bAlphaMatrix_le_of_half_lt hGH hαh hα1 i j) (hx j)) (hx i)

/-- **Connected bipartite upper bound**: for every connected spanning subgraph
`G ≤ completeBipartiteGraph U W` and every `α ∈ [0, 1]`,
`λ₁(B_α(G)) ≤ fAlpha α (Fintype.card U) (Fintype.card W)`. -/
theorem bAlphaEigenvalues_zero_le_fAlpha [Nonempty (U ⊕ W)] {G : SimpleGraph (U ⊕ W)}
    [DecidableRel G.Adj] (hbip : G ≤ completeBipartiteGraph U W) (hG : G.Connected) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ ≤ fAlpha α (Fintype.card U) (Fintype.card W) := by
  classical
  by_cases hUW : Nonempty U ∧ Nonempty W
  · rcases hUW with ⟨hU, hW⟩
    rw [← bAlphaEigenvalues_completeBipartiteGraph_zero U W α]
    rcases le_or_gt α (1 / 2) with hle | hgt
    · obtain ⟨x, hx1, hx_eig⟩ := exists_unit_eigenvector_bAlphaEigenvalues_zero G α
      have hG_q : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ := by
        rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
      have hH_ray := dotProduct_bAlphaMatrix_mulVec_le (completeBipartiteGraph U W) α x
      rw [hx1, mul_one] at hH_ray
      exact (hG_q ▸ bAlphaQuad_mono_of_le_half hbip hα.1 hle x).trans hH_ray
    · have : Nontrivial (U ⊕ W) := ⟨⟨Sum.inl hU.some, Sum.inr hW.some, Sum.inl_ne_inr⟩⟩
      have hirr := isIrreducible_bAlphaMatrix_of_connected hG hgt hα.2
      obtain ⟨r, _, x, hx_pos, hx_eig⟩ := hirr.exists_mulVec_eq_smul
      have hr_eq : r = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ := by
        rw [← realSpectralRadius_bAlphaMatrix_eq G hα]
        exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hirr.nonneg hx_pos hx_eig).symm
      have hxx : 0 < x ⬝ᵥ x :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hx_pos i) (hx_pos i)) Finset.univ_nonempty
      have hle := bAlphaQuad_mono_of_half_lt hbip hgt hα.2 fun i ↦ (hx_pos i).le
      rw [hx_eig, hr_eq, dotProduct_smul, smul_eq_mul] at hle
      exact le_of_mul_le_mul_right
        (hle.trans (dotProduct_bAlphaMatrix_mulVec_le (completeBipartiteGraph U W) α x)) hxx
  · have hbot : G = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; intro hadj; have hK := hbip hadj
      rcases x with u | w <;> rcases y with u' | w' <;>
        simp [completeBipartiteGraph_adj] at hK
      · exact hUW ⟨⟨u⟩, ⟨w'⟩⟩
      · exact hUW ⟨⟨u'⟩, ⟨w⟩⟩
    have hmat0 : bAlphaMatrix G α = 0 := by
      subst hbot; ext i j
      by_cases hij : i = j <;> simp [hij, bAlphaMatrix_apply_self, bAlphaMatrix_apply_ne]
    have hlam0 : bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ = 0 := by
      obtain ⟨x, hx1, hx_eig⟩ := exists_unit_eigenvector_bAlphaEigenvalues_zero G α
      have h0 : bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ • x = 0 := by
        simpa [hmat0] using hx_eig.symm
      exact (smul_eq_zero.mp h0).resolve_right fun h ↦ by simp [h] at hx1
    rw [hlam0, fAlpha_apply]
    have h1 : 0 ≤ (1 - α) * ((Fintype.card U : ℝ) + (Fintype.card W : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hα.2) (by positivity)
    linarith [Real.sqrt_nonneg ((1 - α) ^ 2 * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ)) ^ 2 +
      4 * (2 * α - 1) ^ 2 * (Fintype.card U : ℝ) * (Fintype.card W : ℝ))]

private lemma bipartite_eq_of_lap_eigenvalue_eq [Nonempty U] [Nonempty W]
    {G : SimpleGraph (U ⊕ W)} [DecidableRel G.Adj] (hbip : G ≤ completeBipartiteGraph U W)
    (heq : bAlphaEigenvalues G 0 ⟨0, Fintype.card_pos⟩ =
      fAlpha 0 (Fintype.card U) (Fintype.card W)) :
    G = completeBipartiteGraph U W := by
  classical
  by_contra hne_H
  obtain ⟨u₀, w₀, hnot_adj⟩ := exists_missing_bipartite_edge hbip hne_H
  obtain ⟨x, hx1, hx_eigG⟩ := exists_unit_eigenvector_bAlphaEigenvalues_zero G 0
  have hlam_card : bAlphaEigenvalues G 0 ⟨0, Fintype.card_pos⟩ = (Fintype.card (U ⊕ W) : ℝ) := by
    rw [heq, fAlpha_apply]
    have hsq : (1 - (0 : ℝ)) ^ 2 * ((Fintype.card U : ℝ) - (Fintype.card W : ℝ)) ^ 2 +
        4 * (2 * (0 : ℝ) - 1) ^ 2 * (Fintype.card U : ℝ) * (Fintype.card W : ℝ) =
        ((Fintype.card U : ℝ) + (Fintype.card W : ℝ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity), Fintype.card_sum, Nat.cast_add]; ring
  have hL_eig : G.lapMatrix ℝ *ᵥ x = (Fintype.card (U ⊕ W) : ℝ) • x := by
    rwa [bAlphaMatrix_zero, hlam_card] at hx_eigG
  have hsum_x : ∑ i : U ⊕ W, x i = 0 := by
    have hdot1 : (1 : U ⊕ W → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
      have h1L : G.lapMatrix ℝ *ᵥ (1 : U ⊕ W → ℝ) = 0 := by
        ext v; simp [SimpleGraph.lapMatrix_mulVec_apply, G.card_neighborFinset_eq_degree]
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_lapMatrix ℝ, h1L, zero_dotProduct]
    rw [hL_eig, dotProduct_smul, smul_eq_mul] at hdot1
    simpa [dotProduct] using
      (mul_eq_zero.mp hdot1).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hGc_mul0 : Gᶜ.lapMatrix ℝ *ᵥ x = 0 := by
    ext i; rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.zero_apply]
    have hiL := congrFun hL_eig i
    rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hiL
    have hdisj : Disjoint (G.neighborFinset i) (Gᶜ.neighborFinset i) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        ((Gᶜ.mem_neighborFinset i v).mp hv2).2 ((G.mem_neighborFinset i v).mp hv1)
    have hunion : G.neighborFinset i ∪ Gᶜ.neighborFinset i = Finset.univ.erase i := by
      ext v; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim (fun ha ↦ (G.ne_of_adj ha).symm) (fun h ↦ h.1.symm),
        fun hne ↦ if h : G.Adj i v then Or.inl h else Or.inr ⟨hne.symm, h⟩⟩
    have hd : (G.degree i : ℝ) + (Gᶜ.degree i : ℝ) = (Fintype.card (U ⊕ W) : ℝ) - 1 := by
      have hn : G.degree i + Gᶜ.degree i = Fintype.card (U ⊕ W) - 1 := by
        rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
          ← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have hc := congrArg (Nat.cast (R := ℝ)) hn
      rwa [Nat.cast_add, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hc
    have hxs : ∑ j ∈ G.neighborFinset i, x j + ∑ j ∈ Gᶜ.neighborFinset i, x j = -x i := by
      rw [← Finset.sum_union hdisj, hunion, Finset.sum_erase_eq_sub (Finset.mem_univ i),
        hsum_x, zero_sub]
    linear_combination x i * hd - hiL - hxs
  have hconst := (Gᶜ.lapMatrix_mulVec_eq_zero_iff_forall_reachable (x := x)).mp hGc_mul0
  have hbridge : Gᶜ.Adj (Sum.inl u₀) (Sum.inr w₀) := ⟨Sum.inl_ne_inr, hnot_adj⟩
  have hfrom_u0 : ∀ a : U ⊕ W, Gᶜ.Reachable (Sum.inl u₀) a := fun a ↦ by
    rcases a with u | w
    · by_cases h : u₀ = u
      · exact h ▸ Reachable.refl _
      · exact Adj.reachable ⟨fun heq ↦ h (Sum.inl.inj heq), fun hadj ↦ by
          have := hbip hadj; simp [completeBipartiteGraph_adj] at this⟩
    · refine hbridge.reachable.trans ?_
      by_cases h : w₀ = w
      · exact h ▸ Reachable.refl _
      · exact Adj.reachable ⟨fun heq ↦ h (Sum.inr.inj heq), fun hadj ↦ by
          have := hbip hadj; simp [completeBipartiteGraph_adj] at this⟩
  have hx_const : ∀ a : U ⊕ W, x a = x (Sum.inl u₀) := fun a ↦
    hconst a (Sum.inl u₀) (hfrom_u0 a).symm
  have hx0 : x (Sum.inl u₀) = 0 := (mul_eq_zero.mp (by simpa [hx_const] using hsum_x :
    (Fintype.card (U ⊕ W) : ℝ) * x (Sum.inl u₀) = 0)).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hx_zero : x = 0 := funext fun a ↦ (hx_const a).trans hx0
  simp [hx_zero] at hx1

private lemma bipartite_eq_of_Ioo_zero_half [Nonempty U] [Nonempty W]
    {G : SimpleGraph (U ⊕ W)} [DecidableRel G.Adj] (hbip : G ≤ completeBipartiteGraph U W)
    {α : ℝ} (hα_pos : 0 < α) (hlt : α < 1 / 2)
    (heq : bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ =
      fAlpha α (Fintype.card U) (Fintype.card W)) :
    G = completeBipartiteGraph U W := by
  classical
  let H := completeBipartiteGraph U W
  have hH_lam : bAlphaEigenvalues H α ⟨0, Fintype.card_pos⟩ =
      fAlpha α (Fintype.card U) (Fintype.card W) :=
    bAlphaEigenvalues_completeBipartiteGraph_zero U W α
  rw [← hH_lam] at heq
  obtain ⟨x, hx1, hx_eigG⟩ := exists_unit_eigenvector_bAlphaEigenvalues_zero G α
  have hG_quad : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) = bAlphaEigenvalues H α ⟨0, Fintype.card_pos⟩ := by
    rw [hx_eigG, dotProduct_smul, smul_eq_mul, hx1, mul_one, heq]
  have hH_ray := dotProduct_bAlphaMatrix_mulVec_le H α x; rw [hx1, mul_one] at hH_ray
  have hH_eq : x ⬝ᵥ (bAlphaMatrix H α *ᵥ x) =
      bAlphaEigenvalues H α ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
    rw [hx1, mul_one]
    exact le_antisymm hH_ray (hG_quad ▸ bAlphaQuad_mono_of_le_half hbip hα_pos.le hlt.le x)
  have hx_eigH := bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_zero H α hH_eq
  have hG_eq_H : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) = x ⬝ᵥ (bAlphaMatrix H α *ᵥ x) := by
    rw [hG_quad, hH_eq, hx1, mul_one]
  rw [dotProduct_bAlphaMatrix_mulVec, dotProduct_bAlphaMatrix_mulVec] at hG_eq_H
  have hterm_nn : ∀ k : U ⊕ W, 0 ≤ ((H.degree k : ℝ) - (G.degree k : ℝ)) * x k ^ 2 := fun k ↦
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hbip))) (sq_nonneg _)
  have hdiff_deg : ∑ i : U ⊕ W, ((H.degree i : ℝ) - (G.degree i : ℝ)) * x i ^ 2 = 0 := by
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - 2 * α)
      (sub_nonneg.mpr (edge_diff_sq_sum_le hbip x))
    have hle0 := nonpos_of_mul_nonpos_right (by linarith :
      α * (∑ i : U ⊕ W, (H.degree i : ℝ) * x i ^ 2 -
        ∑ i : U ⊕ W, (G.degree i : ℝ) * x i ^ 2) ≤ 0) hα_pos
    have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hterm_nn k
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hnn ⊢; linarith
  have hterm0 : ∀ i : U ⊕ W, ((H.degree i : ℝ) - (G.degree i : ℝ)) * x i ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hdiff_deg i (Finset.mem_univ i)
  by_contra hne_H
  obtain ⟨u₀, w₀, hnot_adj⟩ := exists_missing_bipartite_edge hbip hne_H
  have hdeg_lt : ∀ v : U ⊕ W, (∃ z : U ⊕ W, H.Adj v z ∧ ¬ G.Adj v z) → x v = 0 :=
    fun v ⟨z, hHz, hGz⟩ ↦ by
      have hlt' : G.degree v < H.degree v := by
        rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy ↦ (H.mem_neighborFinset _ _).mpr (hbip ((G.mem_neighborFinset _ _).mp hy)),
           fun hN ↦ hGz ((G.mem_neighborFinset _ _).mp (hN ▸ (H.mem_neighborFinset _ _).mpr hHz))⟩)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 v)).resolve_left
        (sub_pos.mpr (Nat.cast_lt.mpr hlt')).ne')
  have hxu0 : x (Sum.inl u₀) = 0 :=
    hdeg_lt _ ⟨Sum.inr w₀, by simp [H, completeBipartiteGraph_adj], hnot_adj⟩
  have hxw0 : x (Sum.inr w₀) = 0 :=
    hdeg_lt _ ⟨Sum.inl u₀, by simp [H, completeBipartiteGraph_adj], fun h ↦ hnot_adj h.symm⟩
  have hH_inl : ∀ u : U, (1 - α) * (Fintype.card W : ℝ) * x (Sum.inl u) +
      (2 * α - 1) * ∑ w : W, x (Sum.inr w) =
      fAlpha α (Fintype.card U) (Fintype.card W) * x (Sum.inl u) := fun u ↦ by
    have hr := congrFun hx_eigH (Sum.inl u)
    rw [bAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hH_lam,
      degree_completeBipartiteGraph_inl', show H.neighborFinset (Sum.inl u) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by
          ext z; cases z <;> simp [H, mem_neighborFinset], Finset.sum_map] at hr; exact hr
  have hH_inr : ∀ w : W, (1 - α) * (Fintype.card U : ℝ) * x (Sum.inr w) +
      (2 * α - 1) * ∑ u : U, x (Sum.inl u) =
      fAlpha α (Fintype.card U) (Fintype.card W) * x (Sum.inr w) := fun w ↦ by
    have hr := congrFun hx_eigH (Sum.inr w)
    rw [bAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hH_lam,
      degree_completeBipartiteGraph_inr', show H.neighborFinset (Sum.inr w) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
          ext z; cases z <;> simp [H, mem_neighborFinset], Finset.sum_map] at hr; exact hr
  have h2α_ne : 2 * α - 1 ≠ 0 := by linarith
  have hsumW : ∑ w : W, x (Sum.inr w) = 0 := by
    have h := hH_inl u₀; rw [hxu0, mul_zero, zero_add, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h2α_ne
  have hsumU : ∑ u : U, x (Sum.inl u) = 0 := by
    have h := hH_inr w₀; rw [hxw0, mul_zero, zero_add, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h2α_ne
  have hx_zero : x = 0 := by
    ext z; rcases z with u | w
    · have h := hH_inl u; rw [hsumW, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp (by linarith :
        ((1 - α) * (Fintype.card W : ℝ) - fAlpha α (Fintype.card U) (Fintype.card W)) *
          x (Sum.inl u) = 0)).resolve_left
        (sub_ne_zero.mpr (mul_right_lt_fAlpha (U := U) (W := W) hlt.ne).ne)
    · have h := hH_inr w; rw [hsumU, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp (by linarith :
        ((1 - α) * (Fintype.card U : ℝ) - fAlpha α (Fintype.card U) (Fintype.card W)) *
          x (Sum.inr w) = 0)).resolve_left
        (sub_ne_zero.mpr (mul_left_lt_fAlpha (U := U) (W := W) hlt.ne).ne)
  simp [hx_zero] at hx1

/-- **Equality characterization in the connected bipartite upper bound** (`\label{1dh1}`, with
repaired guards `[Nonempty U] [Nonempty W]` and `α ≠ 1 / 2`): for a connected spanning subgraph
`G ≤ completeBipartiteGraph U W` and `α ∈ [0, 1]` with `α ≠ 1 / 2`,
`λ₁(B_α(G)) = fAlpha α (Fintype.card U) (Fintype.card W)` iff `G = completeBipartiteGraph U W`. -/
theorem bAlphaEigenvalues_zero_eq_fAlpha_iff [Nonempty U] [Nonempty W] {G : SimpleGraph (U ⊕ W)}
    [DecidableRel G.Adj] (hbip : G ≤ completeBipartiteGraph U W) (hG : G.Connected) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_ne : α ≠ 1 / 2) :
    bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ = fAlpha α (Fintype.card U) (Fintype.card W) ↔
      G = completeBipartiteGraph U W := by
  classical
  let H := completeBipartiteGraph U W
  have hH_lam : bAlphaEigenvalues H α ⟨0, Fintype.card_pos⟩ =
      fAlpha α (Fintype.card U) (Fintype.card W) :=
    bAlphaEigenvalues_completeBipartiteGraph_zero U W α
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · rcases hα.1.eq_or_lt with rfl | hα_pos
      · exact bipartite_eq_of_lap_eigenvalue_eq hbip heq
      · exact bipartite_eq_of_Ioo_zero_half hbip hα_pos hlt heq
    · have : Nontrivial (U ⊕ W) :=
        ⟨⟨Sum.inl (Classical.arbitrary U), Sum.inr (Classical.arbitrary W), Sum.inl_ne_inr⟩⟩
      have hirr := isIrreducible_bAlphaMatrix_of_connected hG hgt hα.2
      obtain ⟨r, _, x, hx_pos, hx_eig⟩ := hirr.exists_mulVec_eq_smul
      have hr_eq : r = bAlphaEigenvalues H α ⟨0, Fintype.card_pos⟩ := by
        rw [hH_lam, ← heq, ← realSpectralRadius_bAlphaMatrix_eq G hα]
        exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hirr.nonneg hx_pos hx_eig).symm
      have hG_quad : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) =
          bAlphaEigenvalues H α ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
        rw [hx_eig, hr_eq, dotProduct_smul, smul_eq_mul]
      have hle := bAlphaQuad_mono_of_half_lt hbip hgt hα.2 fun i ↦ (hx_pos i).le
      have hdiff0 : x ⬝ᵥ ((bAlphaMatrix H α - bAlphaMatrix G α) *ᵥ x) = 0 := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
        have hH_eq := le_antisymm (dotProduct_bAlphaMatrix_mulVec_le H α x) (hG_quad ▸ hle)
        linarith
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply] at hdiff0
      have hrow : ∀ i ∈ (Finset.univ : Finset (U ⊕ W)),
          x i * ∑ j : U ⊕ W, (bAlphaMatrix H α i j - bAlphaMatrix G α i j) * x j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hx_pos i).le
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg
            (sub_nonneg.mpr (bAlphaMatrix_le_of_half_lt hbip hgt hα.2 i j)) (hx_pos j).le)).mp
          hdiff0
      ext i j; refine ⟨fun hij ↦ hbip hij, fun hij ↦ ?_⟩
      have hri := (mul_eq_zero.mp (hrow i (Finset.mem_univ i))).resolve_left (hx_pos i).ne'
      have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
        (sub_nonneg.mpr (bAlphaMatrix_le_of_half_lt hbip hgt hα.2 i k)) (hx_pos k).le).mp
        hri j (Finset.mem_univ j)
      have hentry : bAlphaMatrix H α i j - bAlphaMatrix G α i j = 0 :=
        (mul_eq_zero.mp hcol).resolve_right (hx_pos j).ne'
      by_contra hnG
      rw [bAlphaMatrix_apply_of_adj α hij,
        bAlphaMatrix_apply_of_ne_not_adj α (H.ne_of_adj hij) hnG] at hentry
      linarith
  · subst heq; exact bAlphaEigenvalues_completeBipartiteGraph_zero U W α

/-- Isomorphism-form equality characterization in the connected bipartite upper bound: under
`[Nonempty U] [Nonempty W]` and `α ≠ 1 / 2`,
`λ₁(B_α(G)) = fAlpha α (Fintype.card U) (Fintype.card W)` iff
`Nonempty (G ≃g completeBipartiteGraph U W)`. -/
theorem bAlphaEigenvalues_zero_eq_fAlpha_iff_nonempty_iso [Nonempty U] [Nonempty W]
    {G : SimpleGraph (U ⊕ W)} [DecidableRel G.Adj] (hbip : G ≤ completeBipartiteGraph U W)
    (hG : G.Connected) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_ne : α ≠ 1 / 2) :
    bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ = fAlpha α (Fintype.card U) (Fintype.card W) ↔
      Nonempty (G ≃g completeBipartiteGraph U W) := by
  classical
  rw [bAlphaEigenvalues_zero_eq_fAlpha_iff hbip hG hα hα_ne]
  refine ⟨fun heq ↦ heq ▸ ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ ↦ ?_⟩
  let H := completeBipartiteGraph U W
  have hsub : G.edgeFinset ⊆ H.edgeFinset := fun x hx ↦
    H.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hbip (G.mem_edgeFinset.mp hx))
  have hcard : G.edgeFinset.card = H.edgeFinset.card :=
    Finset.card_bij (fun x _ ↦ Sym2.map e x)
      (fun x hx ↦ by
        induction x using Sym2.ind with
        | _ a b => exact H.mem_edgeFinset.mpr (e.map_rel_iff.mpr (G.mem_edgeFinset.mp hx)))
      (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun y hy ↦ by
        induction y using Sym2.ind with
        | _ a b =>
          exact ⟨s(e.symm a, e.symm b),
            G.mem_edgeFinset.mpr (e.symm.map_rel_iff.mpr (H.mem_edgeFinset.mp hy)), by simp⟩)
  have hfin := Finset.eq_of_subset_of_card_le hsub hcard.ge
  ext a b
  simpa [H, SimpleGraph.mem_edgeFinset] using congrArg (fun S ↦ s(a, b) ∈ S) hfin

end ConnectedBipartiteUpperBound

end Papers.arxiv_2406_06922
