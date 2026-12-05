module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Markovich, Maksim Ryzhov, Marijus
   Vaičiulis, "Inferences for Random Graphs Evolved by Clustering Attachment", arXiv:2403.00551
   (v1), https://arxiv.org/abs/2403.00551. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00551.GraphEvolution
public import TauCeti.Probability.Kernel.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clustering Attachment Weights and Weighted Sampling Without Replacement (`arXiv:2403.00551v1`)

Formalization of the clustering attachment (CA) vertex weight distribution and two-stage weighted
sampling without replacement (WSwR) for unordered node pairs:

1. **CA attachment weights and normalized probabilities**:
   `caNodeWeight` ($c^\alpha + \epsilon$ with the $0^0 = 0$ convention at $\alpha = 0$),
   right-hand limit `tendsto_caNodeWeight_zero` as $\alpha \downarrow 0$, normalizing denominator
   `caNormDenom`, normalizing constant `caNormConst`, and node selection probabilities `caProb`,
   matching Eqs. `\label{CA-norma}`, and `\label{CA}`, together with
   nonnegativity, summation to $1$, strict sub-unit bounds `caProb_lt_one`, and active-set support
   characterizations `caProb_eq_zero_iff_notMem_active` and `caProb_pos_iff_mem_active` when
   $\epsilon = 0$.
2. **Two-stage weighted sampling without replacement (WSwR)**:
   Ordered pair selection weights `wswrOrderedProb`, unordered pair probabilities `wswrPairProb`,
   symmetric pair probabilities `wswrSym2Prob`, and their `PMF` realizations `wswrOrderedPMF`,
   `wswrPairPMF`, and `wswrSym2PMF`.
3. **CA pair distribution, Proposition 1, and Corollary 1**:
   Specialization `caPairPMF` and `caPairSym2PMF` to `caProb G α ε`, Proposition 1
   (`prop1_caWswrPairPMF_apply` and `prop1_caWswrPairPMF_apply_of_pos`, Eq. `\label{w01}`),
   complete and active edge sets `completeEdgeSet` ($\mathcal{E}_t$), `activeEdgeSet`
   ($\tilde{E}_t$), graph isomorphism `activeCompleteGraphEquiv`, Corollary 1
   (`cor01_completeEdgeSet_dist` and `cor01_activeEdgeSet_dist`), Appendix A.2 double-sum
   reindexing (`sum_lt_wswrPairProb_eq_one`), support characterizations on `Finset V` and `Sym2 V`,
   and single-step attachment distribution `caStepPMF`.

## Main declarations

- `Papers.arxiv_2403_00551.caNodeWeight`,
  `Papers.arxiv_2403_00551.tendsto_caNodeWeight_zero`,
  `Papers.arxiv_2403_00551.caNormDenom`,
  `Papers.arxiv_2403_00551.caNormConst`,
  `Papers.arxiv_2403_00551.caProb`,
  `Papers.arxiv_2403_00551.caProb_eq_of_pos`,
  `Papers.arxiv_2403_00551.caProb_eq_zero`,
  `Papers.arxiv_2403_00551.caProb_eq_caNormConst_mul`,
  `Papers.arxiv_2403_00551.caProb_lt_one`:
  CA node weights, $\alpha \downarrow 0$ continuity, normalized probabilities, and strict upper
  bounds.
- `Papers.arxiv_2403_00551.wswrOrderedProb`,
  `Papers.arxiv_2403_00551.wswrPairProb`,
  `Papers.arxiv_2403_00551.wswrOrderedPMF`,
  `Papers.arxiv_2403_00551.wswrPairPMF`,
  `Papers.arxiv_2403_00551.wswrPairPMF_apply`:
  two-stage WSwR ordered and unordered pair distributions.
- `Papers.arxiv_2403_00551.completeEdgeSet`,
  `Papers.arxiv_2403_00551.activeEdgeSet`,
  `Papers.arxiv_2403_00551.activeCompleteGraphEquiv`,
  `Papers.arxiv_2403_00551.wswrSym2Prob`,
  `Papers.arxiv_2403_00551.caPairPMF`,
  `Papers.arxiv_2403_00551.caPairSym2PMF`,
  `Papers.arxiv_2403_00551.prop1_caWswrPairPMF_apply`,
  `Papers.arxiv_2403_00551.prop1_caWswrPairPMF_apply_of_pos`,
  `Papers.arxiv_2403_00551.cor01_completeEdgeSet_dist`,
  `Papers.arxiv_2403_00551.cor01_activeEdgeSet_dist`,
  `Papers.arxiv_2403_00551.caStepPMF`:
  Proposition 1, Corollary 1, support characterizations, and single-step graph transition PMF.

## Source correspondence

- `Sec1.tex` (`arXiv:2403.00551v1`):
  - Attachment weights and normalized probabilities Eqs. `\label{CA-norma}`,
    and `\label{CA}`, limit $\alpha \downarrow 0$ with $0^0 = 0$, and active edge set $\tilde{E}_t$.
- `subsec3.1ANOR.tex` & `appendix.tex` (`arXiv:2403.00551v1`):
  - Proposition `\label{prop1}`, Eq. `\label{w01}`, Corollary `\label{cor-01}`, and
    Appendices A.1–A.2.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2403_00551

section AttachmentWeights

/-- Unnormalized clustering-attachment weight $c^\alpha + \epsilon$, implementing the paper's
convention $0^0 = 0$ at $\alpha = 0$ via $\mathbf{1}_{c > 0} + \epsilon$. -/
noncomputable def caNodeWeight (c α ε : ℝ) : ℝ :=
  (if α = 0 then (if 0 < c then 1 else 0) else c ^ α) + ε

/-- Definitional unfolding of `caNodeWeight`. -/
theorem caNodeWeight_def (c α ε : ℝ) :
    caNodeWeight c α ε = (if α = 0 then (if 0 < c then 1 else 0) else c ^ α) + ε :=
  rfl

/-- Evaluation of `caNodeWeight` for nonzero exponent $\alpha \ne 0$. -/
theorem caNodeWeight_of_ne_zero {c α ε : ℝ} (hα : α ≠ 0) :
    caNodeWeight c α ε = c ^ α + ε := by
  simp [caNodeWeight_def, hα]

/-- Evaluation of `caNodeWeight` for strictly positive exponent $\alpha > 0$. -/
theorem caNodeWeight_of_pos {c α ε : ℝ} (hα : 0 < α) :
    caNodeWeight c α ε = c ^ α + ε :=
  caNodeWeight_of_ne_zero hα.ne'

/-- Evaluation of `caNodeWeight` at $\alpha = 0$ using the convention $0^0 = 0$. -/
@[simp]
theorem caNodeWeight_zero (c ε : ℝ) :
    caNodeWeight c 0 ε = (if 0 < c then 1 else 0) + ε := by
  simp [caNodeWeight_def]

/-- Nonnegativity of `caNodeWeight` when $0 \le c$ and $0 \le \epsilon$. -/
theorem caNodeWeight_nonneg {c α ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    0 ≤ caNodeWeight c α ε := by
  rw [caNodeWeight_def]
  split_ifs with hα hpos
  · linarith
  · linarith
  · exact add_nonneg (Real.rpow_nonneg hc α) hε

/-- Strict positivity of `caNodeWeight` when $0 \le c$ and $0 < \epsilon$. -/
theorem caNodeWeight_pos_of_pos_eps {c α ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    0 < caNodeWeight c α ε := by
  have h0 : 0 ≤ caNodeWeight c α 0 := caNodeWeight_nonneg hc le_rfl
  rw [caNodeWeight_def] at h0 ⊢
  linarith

/-- Strict positivity of `caNodeWeight` when $0 < c$ and $0 \le \epsilon$. -/
theorem caNodeWeight_pos_of_pos_coeff {c α ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    0 < caNodeWeight c α ε := by
  rw [caNodeWeight_def]
  split_ifs with hα
  · linarith
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hc α) hε

/-- Right-hand limit $\lim_{\alpha \downarrow 0} \mathrm{caNodeWeight}(c, \alpha, \epsilon) =
\mathrm{caNodeWeight}(c, 0, \epsilon)$ for $c \ge 0$, justifying $0^0 = 0$ at $\alpha = 0$. -/
theorem tendsto_caNodeWeight_zero {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    Tendsto (fun α : ℝ ↦ caNodeWeight c α ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (caNodeWeight c 0 ε)) := by
  by_cases hpos : 0 < c
  · have hev : (fun α : ℝ ↦ caNodeWeight c α ε) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun α : ℝ ↦ c ^ α + ε :=
      eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ caNodeWeight_of_pos hα
    rw [tendsto_congr' hev]
    have hcont : ContinuousAt (fun α : ℝ ↦ c ^ α) 0 :=
      Real.continuousAt_const_rpow hpos.ne'
    have hlim : Tendsto (fun α : ℝ ↦ c ^ α + ε) (nhds 0) (nhds (c ^ (0 : ℝ) + ε)) :=
      hcont.tendsto.add tendsto_const_nhds
    simpa [caNodeWeight_zero, hpos] using hlim.mono_left nhdsWithin_le_nhds
  · have hc0 : c = 0 := le_antisymm (not_lt.mp hpos) hc
    subst hc0
    have hev : (fun α : ℝ ↦ caNodeWeight 0 α ε) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun _ : ℝ ↦ caNodeWeight 0 0 ε := by
      refine eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ ?_
      dsimp only
      rw [caNodeWeight_of_pos hα, Real.zero_rpow hα.ne', caNodeWeight_zero]
      simp
    rw [tendsto_congr' hev]
    exact tendsto_const_nhds

variable {V : Type*} [Fintype V]

/-- Normalizing denominator $\sum_{j \in V} (c_j^\alpha + \epsilon)$ for CA vertex weights. -/
noncomputable def caNormDenom (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) : ℝ :=
  ∑ j : V, caNodeWeight (G.vertexClusteringCoeff j) α ε

/-- Definitional unfolding of `caNormDenom`. -/
theorem caNormDenom_def (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) :
    caNormDenom G α ε = ∑ j : V, caNodeWeight (G.vertexClusteringCoeff j) α ε :=
  rfl

/-- Normalizing constant $M_t = \left(\sum_{j \in V} (c_j^\alpha + \epsilon)\right)^{-1}$. -/
noncomputable def caNormConst (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) : ℝ :=
  (caNormDenom G α ε)⁻¹

/-- Definitional unfolding of `caNormConst`. -/
theorem caNormConst_def (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) :
    caNormConst G α ε = (caNormDenom G α ε)⁻¹ :=
  rfl

/-- Normalized clustering-attachment probability $P_{CA}(i, t)$ for selecting node $i \in V$. -/
noncomputable def caProb (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (i : V) : ℝ :=
  caNodeWeight (G.vertexClusteringCoeff i) α ε / caNormDenom G α ε

/-- Definitional unfolding of `caProb`. -/
theorem caProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (i : V) :
    caProb G α ε i = caNodeWeight (G.vertexClusteringCoeff i) α ε / caNormDenom G α ε :=
  rfl

/-- Explicit CA probability formula for $\alpha > 0$. -/
theorem caProb_eq_of_pos (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (ε : ℝ) (i : V) :
    caProb G α ε i =
      ((G.vertexClusteringCoeff i) ^ α + ε) /
        ((∑ j : V, (G.vertexClusteringCoeff j) ^ α) + (Fintype.card V : ℝ) * ε) := by
  rw [caProb_def, caNormDenom_def, caNodeWeight_of_pos hα]
  have hsum : (∑ j : V, caNodeWeight (G.vertexClusteringCoeff j) α ε) =
      (∑ j : V, (G.vertexClusteringCoeff j) ^ α) + (Fintype.card V : ℝ) * ε := by
    simp_rw [caNodeWeight_of_pos hα, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hsum]

/-- Explicit CA probability formula for $\alpha = 0$ under the convention $0^0 = 0$. -/
theorem caProb_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (i : V) :
    caProb G 0 ε i =
      ((if 0 < G.vertexClusteringCoeff i then (1 : ℝ) else 0) + ε) /
        ((∑ j : V, if 0 < G.vertexClusteringCoeff j then (1 : ℝ) else 0) +
          (Fintype.card V : ℝ) * ε) := by
  rw [caProb_def, caNormDenom_def, caNodeWeight_zero]
  have hsum : (∑ j : V, caNodeWeight (G.vertexClusteringCoeff j) 0 ε) =
      (∑ j : V, if 0 < G.vertexClusteringCoeff j then (1 : ℝ) else 0) +
        (Fintype.card V : ℝ) * ε := by
    simp_rw [caNodeWeight_zero, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hsum]

/-- Normalizing denominator at $\alpha = 0$ expressed via `(activeClusteringVertices G).card`. -/
theorem caNormDenom_zero_eq_card_active (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    caNormDenom G 0 ε =
      ((activeClusteringVertices G).card : ℝ) + (Fintype.card V : ℝ) * ε := by
  classical
  rw [caNormDenom_def]
  simp_rw [caNodeWeight_zero, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hmem : ∀ j : V, (0 < G.vertexClusteringCoeff j) ↔
      (j ∈ activeClusteringVertices G) := fun j ↦ (mem_activeClusteringVertices G j).symm
  have hcongr : (∑ j : V, if 0 < G.vertexClusteringCoeff j then (1 : ℝ) else 0) =
      ∑ j : V, if j ∈ activeClusteringVertices G then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ if_congr (hmem j) rfl rfl
  rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Active-set form of `caProb` at $\alpha = 0$. -/
theorem caProb_eq_zero_active (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (ε : ℝ) (i : V) :
    caProb G 0 ε i =
      ((if i ∈ activeClusteringVertices G then (1 : ℝ) else 0) + ε) /
        (((activeClusteringVertices G).card : ℝ) + (Fintype.card V : ℝ) * ε) := by
  rw [caProb_def, caNormDenom_zero_eq_card_active, caNodeWeight_zero,
    if_congr (mem_activeClusteringVertices G i).symm rfl rfl]

/-- Proportionality relation $P_{CA}(i, t) = M_t (c_{i,t}^\alpha + \epsilon)$. -/
theorem caProb_eq_caNormConst_mul (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (i : V) :
    caProb G α ε i =
      caNormConst G α ε * caNodeWeight (G.vertexClusteringCoeff i) α ε := by
  rw [caProb_def, caNormConst_def, div_eq_inv_mul]

/-- Nonnegativity of `caNormDenom` when $0 \le \epsilon$. -/
theorem caNormDenom_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    0 ≤ caNormDenom G α ε :=
  Finset.sum_nonneg fun j _ ↦ caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg j) hε

/-- Nonnegativity of `caProb` when $0 \le \epsilon$. -/
theorem caProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {α ε : ℝ} (hε : 0 ≤ ε)
    (i : V) :
    0 ≤ caProb G α ε i :=
  div_nonneg (caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg i) hε)
    (caNormDenom_nonneg G α hε)

/-- The standing domain condition with cardinality $\ge 2$ implies nonemptiness of the
corresponding support ($\epsilon > 0$ with $\|V\| \ge 1$, or nonempty $\tilde{V}$). -/
theorem dom_nonempty_of_two_le (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (0 < ε ∧ 1 ≤ Fintype.card V) ∨ (activeClusteringVertices G).Nonempty := by
  rcases hdom with ⟨hεpos, hcard⟩ | ⟨_, hcard⟩
  · exact Or.inl ⟨hεpos, by omega⟩
  · exact Or.inr (Finset.card_pos.mp (by omega))

/-- Strict positivity of `caNormDenom` when either $\epsilon > 0$ and $\|V\| \ge 1$, or
$\tilde{V}$ is nonempty. -/
theorem caNormDenom_pos (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 1 ≤ Fintype.card V) ∨ (activeClusteringVertices G).Nonempty) :
    0 < caNormDenom G α ε := by
  rcases hdom with ⟨hεpos, hcard⟩ | ⟨v, hv⟩
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hvpos : 0 < caNodeWeight (G.vertexClusteringCoeff v) α ε :=
      caNodeWeight_pos_of_pos_eps (G.vertexClusteringCoeff_nonneg v) hεpos
    exact lt_of_lt_of_le hvpos (Finset.single_le_sum
      (fun j _ ↦ caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg j) hε)
      (Finset.mem_univ v))
  · have hcv : 0 < G.vertexClusteringCoeff v := (mem_activeClusteringVertices G v).mp hv
    have hvpos : 0 < caNodeWeight (G.vertexClusteringCoeff v) α ε :=
      caNodeWeight_pos_of_pos_coeff hcv hε
    exact lt_of_lt_of_le hvpos (Finset.single_le_sum
      (fun j _ ↦ caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg j) hε)
      (Finset.mem_univ v))

/-- The CA weights `caProb G α ε` sum to $1$ whenever `caNormDenom G α ε` is positive. -/
theorem sum_caProb_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 1 ≤ Fintype.card V) ∨ (activeClusteringVertices G).Nonempty) :
    ∑ i : V, caProb G α ε i = 1 := by
  have hpos : 0 < caNormDenom G α ε := caNormDenom_pos G α hε hdom
  simp_rw [caProb_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Every CA node probability satisfies `caProb G α ε i ≤ 1`. -/
theorem caProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (i : V) :
    caProb G α ε i ≤ 1 := by
  rw [caProb_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum
      (fun j _ ↦ caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg j) hε)
      (Finset.mem_univ i))
    (caNormDenom_nonneg G α hε)

/-- Under the standing domain conditions ($\epsilon > 0$ with $\|V\| \ge 2$, or $\epsilon = 0$
with $\|\tilde{V}\| \ge 2$), every CA node probability is strictly less than $1$. -/
theorem caProb_lt_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (i : V) :
    caProb G α ε i < 1 := by
  classical
  have hdenom_pos : 0 < caNormDenom G α ε :=
    caNormDenom_pos G α hε (dom_nonempty_of_two_le G hdom)
  rw [caProb_def, div_lt_one hdenom_pos]
  have hsplit : caNormDenom G α ε =
      caNodeWeight (G.vertexClusteringCoeff i) α ε +
        ∑ j ∈ Finset.univ.erase i, caNodeWeight (G.vertexClusteringCoeff j) α ε :=
    (Finset.add_sum_erase Finset.univ
      (fun j ↦ caNodeWeight (G.vertexClusteringCoeff j) α ε) (Finset.mem_univ i)).symm
  suffices hrest : 0 < ∑ j ∈ Finset.univ.erase i,
      caNodeWeight (G.vertexClusteringCoeff j) α ε by
    linarith
  rcases hdom with ⟨hεpos, hcard⟩ | ⟨_, hcard⟩
  · have herase_card : 1 ≤ (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      omega
    obtain ⟨j, hjmem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase i).card)
    have hjpos : 0 < caNodeWeight (G.vertexClusteringCoeff j) α ε :=
      caNodeWeight_pos_of_pos_eps (G.vertexClusteringCoeff_nonneg j) hεpos
    exact lt_of_lt_of_le hjpos (Finset.single_le_sum
      (fun k _ ↦ caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg k) hε) hjmem)
  · have herase_card : 1 ≤ ((activeClusteringVertices G).erase i).card := by
      by_cases hi : i ∈ activeClusteringVertices G
      · rw [Finset.card_erase_of_mem hi]; omega
      · rw [Finset.erase_eq_of_notMem hi]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < ((activeClusteringVertices G).erase i).card)
    rw [Finset.mem_erase] at hj
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj.1, Finset.mem_univ j⟩
    have hjact : 0 < G.vertexClusteringCoeff j := (mem_activeClusteringVertices G j).mp hj.2
    have hjpos : 0 < caNodeWeight (G.vertexClusteringCoeff j) α ε :=
      caNodeWeight_pos_of_pos_coeff hjact hε
    exact lt_of_lt_of_le hjpos (Finset.single_le_sum
      (fun k _ ↦ caNodeWeight_nonneg (G.vertexClusteringCoeff_nonneg k) hε) hjmem)

/-- When $\epsilon > 0$, every vertex has strictly positive CA attachment probability. -/
theorem caProb_pos_of_pos_eps (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ}
    (hε : 0 < ε) (i : V) :
    0 < caProb G α ε i := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  exact div_pos
    (caNodeWeight_pos_of_pos_eps (G.vertexClusteringCoeff_nonneg i) hε)
    (caNormDenom_pos G α hε.le (Or.inl ⟨hε, hcard⟩))

private lemma caNodeWeight_zero_eps_eq_zero_iff {c α : ℝ} (hc : 0 ≤ c) :
    caNodeWeight c α 0 = 0 ↔ ¬ 0 < c := by
  rw [caNodeWeight_def, add_zero]
  split_ifs with hα hpos
  · simp [hpos]
  · simp [hpos]
  · constructor
    · intro hrpow hpos
      exact (Real.rpow_pos_of_pos hpos α).ne' hrpow
    · intro hnotpos
      have hc0 : c = 0 := le_antisymm (not_lt.mp hnotpos) hc
      rw [hc0, Real.zero_rpow hα]

/-- When $\epsilon = 0$, a vertex has zero CA probability iff it is outside
`activeClusteringVertices G`. -/
theorem caProb_eq_zero_iff_notMem_active (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : V) :
    caProb G α 0 i = 0 ↔ i ∉ activeClusteringVertices G := by
  rw [caProb_def, div_eq_zero_iff, mem_activeClusteringVertices,
    caNodeWeight_zero_eps_eq_zero_iff (G.vertexClusteringCoeff_nonneg i)]
  constructor
  · rintro (hnum | hden)
    · exact hnum
    · intro hpos
      have hden_pos : 0 < caNormDenom G α 0 :=
        caNormDenom_pos G α le_rfl (Or.inr ⟨i, (mem_activeClusteringVertices G i).mpr hpos⟩)
      exact hden_pos.ne' hden
  · exact Or.inl

/-- When $\epsilon = 0$, a vertex has strictly positive CA probability iff it belongs to
`activeClusteringVertices G`. -/
theorem caProb_pos_iff_mem_active (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : V) :
    0 < caProb G α 0 i ↔ i ∈ activeClusteringVertices G := by
  have hnonneg : 0 ≤ caProb G α 0 i := caProb_nonneg G le_rfl i
  constructor
  · intro hpos
    by_contra hnot
    exact hpos.ne' ((caProb_eq_zero_iff_notMem_active G α i).mpr hnot)
  · intro hi
    exact lt_of_le_of_ne hnonneg
      (Ne.symm (mt (caProb_eq_zero_iff_notMem_active G α i).mp (not_not.mpr hi)))

end AttachmentWeights

section WeightedSamplingWithoutReplacement

variable {V : Type*}

/-- Ordered two-stage WSwR probability of drawing `i` first and `j` second (`0` if `i = j`). -/
noncomputable def wswrOrderedProb [DecidableEq V] (p : V → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else p i * (p j / (1 - p i))

/-- Definitional unfolding of `wswrOrderedProb`. -/
theorem wswrOrderedProb_def [DecidableEq V] (p : V → ℝ) (i j : V) :
    wswrOrderedProb p i j = if i = j then 0 else p i * (p j / (1 - p i)) :=
  rfl

/-- Diagonal entries of `wswrOrderedProb` vanish. -/
@[simp]
theorem wswrOrderedProb_self [DecidableEq V] (p : V → ℝ) (i : V) :
    wswrOrderedProb p i i = 0 := by
  simp [wswrOrderedProb_def]

/-- Off-diagonal evaluation of `wswrOrderedProb`. -/
theorem wswrOrderedProb_of_ne [DecidableEq V] {p : V → ℝ} {i j : V} (hij : i ≠ j) :
    wswrOrderedProb p i j = p i * (p j / (1 - p i)) := by
  simp [wswrOrderedProb_def, hij]

/-- Unordered two-stage WSwR pair probability formula for distinct items. -/
noncomputable def wswrPairProb (p : V → ℝ) (i j : V) : ℝ :=
  p i * p j * (2 - p i - p j) / ((1 - p i) * (1 - p j))

/-- Definitional unfolding of `wswrPairProb`. -/
theorem wswrPairProb_def (p : V → ℝ) (i j : V) :
    wswrPairProb p i j = p i * p j * (2 - p i - p j) / ((1 - p i) * (1 - p j)) :=
  rfl

/-- Symmetry of `wswrPairProb` in its two vertex arguments. -/
theorem wswrPairProb_symm (p : V → ℝ) (i j : V) :
    wswrPairProb p i j = wswrPairProb p j i := by
  rw [wswrPairProb_def, wswrPairProb_def]
  ring

/-- Law of total probability for drawing unordered pair `{i, j}` ($i \ne j$):
$P(A_i \cap A_j) = P(A_j \mid A_i) P(A_i) + P(A_i \mid A_j) P(A_j)$. -/
theorem wswrOrderedProb_add_symm [DecidableEq V] {p : V → ℝ} (hplt : ∀ v, p v < 1)
    {i j : V} (hij : i ≠ j) :
    wswrOrderedProb p i j + wswrOrderedProb p j i = wswrPairProb p i j := by
  rw [wswrOrderedProb_of_ne hij, wswrOrderedProb_of_ne hij.symm, wswrPairProb_def]
  have hi : 1 - p i ≠ 0 := sub_ne_zero.mpr (hplt i).ne'
  have hj : 1 - p j ≠ 0 := sub_ne_zero.mpr (hplt j).ne'
  field_simp
  ring

/-- Nonnegativity of `wswrOrderedProb`. -/
theorem wswrOrderedProb_nonneg [DecidableEq V] {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v)
    (hplt : ∀ v, p v < 1) (i j : V) :
    0 ≤ wswrOrderedProb p i j := by
  rw [wswrOrderedProb_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hp0 i) (div_nonneg (hp0 j) (sub_nonneg.mpr (hplt i).le))

/-- The ordered WSwR probabilities sum to $1$ over `V × V`. -/
theorem sum_wswrOrderedProb_eq_one [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    ∑ x : V × V, wswrOrderedProb p x.1 x.2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : V, (∑ j : V, wswrOrderedProb p i j) = p i := by
    intro i
    have hsplit : (∑ j : V, (if i = j then (0 : ℝ) else p i * (p j / (1 - p i)))) +
        p i * (p i / (1 - p i)) = ∑ j : V, p i * (p j / (1 - p i)) := by
      have hpt : ∀ j : V, p i * (p j / (1 - p i)) =
          (if i = j then (0 : ℝ) else p i * (p j / (1 - p i))) +
            (if j = i then p i * (p i / (1 - p i)) else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := fun h ↦ hji h.symm
          simp [hij, hji]
      rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_add_distrib]
      simp
    have hfull : (∑ j : V, p i * (p j / (1 - p i))) = p i / (1 - p i) := by
      have hfac : ∀ j : V, p i * (p j / (1 - p i)) = (p i / (1 - p i)) * p j :=
        fun j ↦ by ring
      rw [Finset.sum_congr rfl fun j _ ↦ hfac j, ← Finset.mul_sum, hp1, mul_one]
    have hne : 1 - p i ≠ 0 := sub_ne_zero.mpr (hplt i).ne'
    simp_rw [wswrOrderedProb_def]
    have heq : (∑ j : V, if i = j then (0 : ℝ) else p i * (p j / (1 - p i))) =
        p i / (1 - p i) - p i * (p i / (1 - p i)) := by linarith
    rw [heq]
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, hp1]

/-- Nonnegativity of `wswrPairProb`. -/
theorem wswrPairProb_nonneg {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v) (hplt : ∀ v, p v < 1)
    (i j : V) :
    0 ≤ wswrPairProb p i j := by
  rw [wswrPairProb_def]
  have h2 : 0 ≤ 2 - p i - p j := by linarith [hplt i, hplt j]
  have hden : 0 ≤ (1 - p i) * (1 - p j) :=
    mul_nonneg (sub_nonneg.mpr (hplt i).le) (sub_nonneg.mpr (hplt j).le)
  exact div_nonneg (mul_nonneg (mul_nonneg (hp0 i) (hp0 j)) h2) hden

/-- Upper bound `wswrPairProb p i j ≤ 1` for distinct vertices $i \ne j$. -/
theorem wswrPairProb_le_one [Fintype V] {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) {i j : V} (hij : i ≠ j) :
    wswrPairProb p i j ≤ 1 := by
  classical
  rw [wswrPairProb_def]
  have hsum_ij : p i + p j ≤ 1 := by
    have hpair : p i + p j = ∑ v ∈ ({i, j} : Finset V), p v :=
      (Finset.sum_pair hij).symm
    rw [hpair, ← hp1]
    exact Finset.sum_le_univ_sum_of_nonneg hp0
  have hden_pos : 0 < (1 - p i) * (1 - p j) :=
    mul_pos (sub_pos.mpr (hplt i)) (sub_pos.mpr (hplt j))
  rw [div_le_one hden_pos]
  have hprod_le : p i * p j ≤ 1 := by
    have hle1 : p i * p j ≤ 1 * 1 :=
      mul_le_mul (hplt i).le (hplt j).le (hp0 j) zero_le_one
    linarith
  have hid : (1 - p i) * (1 - p j) - p i * p j * (2 - p i - p j) =
      (1 - p i - p j) * (1 - p i * p j) := by ring
  have hdiff_nonneg : 0 ≤ (1 - p i - p j) * (1 - p i * p j) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Marginal inclusion probability identity for two-stage WSwR:
$\sum_{j \ne i} P(W = \{i, j\}) = p_i \left(1 + \sum_{j \ne i} \frac{p_j}{1 - p_j}\right)$. -/
theorem sum_erase_wswrPairProb_eq [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) (i : V) :
    (∑ j ∈ Finset.univ.erase i, wswrPairProb p i j) =
      p i * (1 + ∑ j ∈ Finset.univ.erase i, p j / (1 - p j)) := by
  have hpt : ∀ j ∈ Finset.univ.erase i,
      wswrPairProb p i j = (p i / (1 - p i)) * p j + p i * (p j / (1 - p j)) := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [← wswrOrderedProb_add_symm hplt hij, wswrOrderedProb_of_ne hij,
      wswrOrderedProb_of_ne hij.symm]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_erase : (∑ j ∈ Finset.univ.erase i, p j) = 1 - p i := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
    linarith
  rw [hsum_erase, div_mul_cancel₀ (p i) (sub_ne_zero.mpr (hplt i).ne')]
  ring

/-- Upper bound `≤ 1` on the marginal inclusion probability $\sum_{j \ne i} P(W = \{i, j\})$. -/
theorem sum_erase_wswrPairProb_le_one [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) (i : V) :
    (∑ j ∈ Finset.univ.erase i, wswrPairProb p i j) ≤ 1 := by
  have hpt : ∀ j ∈ Finset.univ.erase i,
      wswrPairProb p i j = wswrOrderedProb p i j + wswrOrderedProb p j i := by
    intro j hj
    exact (wswrOrderedProb_add_symm hplt (Finset.mem_erase.mp hj).1.symm).symm
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have h1 : (∑ j ∈ Finset.univ.erase i, wswrOrderedProb p i j) = p i := by
    have hfull : (∑ j : V, wswrOrderedProb p i j) = p i := by
      have hsplit : (∑ j : V, wswrOrderedProb p i j) =
          wswrOrderedProb p i i + ∑ j ∈ Finset.univ.erase i, wswrOrderedProb p i j :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ wswrOrderedProb p i j)
          (Finset.mem_univ i)).symm
      have hsum_j : (∑ j ∈ Finset.univ.erase i, wswrOrderedProb p i j) = p i := by
        have hfac : ∀ j ∈ Finset.univ.erase i,
            wswrOrderedProb p i j = (p i / (1 - p i)) * p j := by
          intro j hj
          rw [wswrOrderedProb_of_ne (Finset.mem_erase.mp hj).1.symm]
          ring
        have hsum_e : (∑ j ∈ Finset.univ.erase i, p j) = 1 - p i := by
          have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
          linarith
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, hsum_e]
        exact div_mul_cancel₀ (p i) (sub_ne_zero.mpr (hplt i).ne')
      rw [hsplit, wswrOrderedProb_self, zero_add, hsum_j]
    have hsplit : (∑ j : V, wswrOrderedProb p i j) =
        wswrOrderedProb p i i + ∑ j ∈ Finset.univ.erase i, wswrOrderedProb p i j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ wswrOrderedProb p i j)
        (Finset.mem_univ i)).symm
    linarith [wswrOrderedProb_self p i]
  have h2 : (∑ j ∈ Finset.univ.erase i, wswrOrderedProb p j i) ≤
      ∑ j ∈ Finset.univ.erase i, p j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [wswrOrderedProb_of_ne hij.symm]
    have hle : p i ≤ 1 - p j := by
      have hpair : p i + p j ≤ 1 := by
        have hp : p i + p j = ∑ v ∈ ({i, j} : Finset V), p v := (Finset.sum_pair hij).symm
        rw [hp, ← hp1]
        exact Finset.sum_le_univ_sum_of_nonneg hp0
      linarith
    have hdiv : p i / (1 - p j) ≤ 1 := (div_le_one (sub_pos.mpr (hplt j))).mpr hle
    calc p j * (p i / (1 - p j)) ≤ p j * 1 := mul_le_mul_of_nonneg_left hdiv (hp0 j)
      _ = p j := mul_one (p j)
  have hsum_e : (∑ j ∈ Finset.univ.erase i, p j) = 1 - p i := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
    linarith
  linarith

/-- Probability mass function on `V × V` for ordered two-stage WSwR. -/
noncomputable def wswrOrderedPMF [Fintype V] [DecidableEq V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    PMF (V × V) :=
  PMF.ofFintype (fun x : V × V ↦ ENNReal.ofReal (wswrOrderedProb p x.1 x.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ wswrOrderedProb_nonneg hp0 hplt x.1 x.2),
      sum_wswrOrderedProb_eq_one hp1 hplt, ENNReal.ofReal_one])

/-- Definitional unfolding of `wswrOrderedPMF`. -/
theorem wswrOrderedPMF_def [Fintype V] [DecidableEq V] (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    wswrOrderedPMF p hp0 hp1 hplt =
      PMF.ofFintype (fun x : V × V ↦ ENNReal.ofReal (wswrOrderedProb p x.1 x.2)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun x _ ↦ wswrOrderedProb_nonneg hp0 hplt x.1 x.2),
          sum_wswrOrderedProb_eq_one hp1 hplt, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `wswrOrderedPMF`. -/
@[simp]
theorem wswrOrderedPMF_apply [Fintype V] [DecidableEq V] (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) (x : V × V) :
    wswrOrderedPMF p hp0 hp1 hplt x = ENNReal.ofReal (wswrOrderedProb p x.1 x.2) :=
  rfl

/-- Probability mass function on `Finset V` for unordered two-stage WSwR. -/
noncomputable def wswrPairPMF [Fintype V] [DecidableEq V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    PMF (Finset V) :=
  (wswrOrderedPMF p hp0 hp1 hplt).map (fun x ↦ ({x.1, x.2} : Finset V))

/-- Definitional unfolding of `wswrPairPMF`. -/
theorem wswrPairPMF_def [Fintype V] [DecidableEq V] (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    wswrPairPMF p hp0 hp1 hplt =
      (wswrOrderedPMF p hp0 hp1 hplt).map (fun x ↦ ({x.1, x.2} : Finset V)) :=
  rfl

/-- Evaluation of `wswrPairPMF` at any unordered pair `{i, j}` with $i \ne j$. -/
@[simp]
theorem wswrPairPMF_apply [Fintype V] [DecidableEq V] (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) {i j : V} (hij : i ≠ j) :
    wswrPairPMF p hp0 hp1 hplt {i, j} = ENNReal.ofReal (wswrPairProb p i j) := by
  classical
  rw [wswrPairPMF_def, wswrOrderedPMF_def, PMF.map_ofFintype, PMF.ofFintype_apply]
  refine (Finset.sum_congr (s₂ := ({(i, j), (j, i)} : Finset (V × V))) ?_
    fun _ _ ↦ rfl).trans ?_
  · ext x
    rcases x with ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have ha : a ∈ ({i, j} : Finset V) := h ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({i, j} : Finset V) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha_eq | ha_eq <;> rcases hb with hb_eq | hb_eq
      · have hj : j ∈ ({a, b} : Finset V) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj_eq | hj_eq
        · exact False.elim (hij (ha_eq.symm.trans hj_eq.symm))
        · exact False.elim (hij (hb_eq.symm.trans hj_eq.symm))
      · exact Or.inl ⟨ha_eq, hb_eq⟩
      · exact Or.inr ⟨ha_eq, hb_eq⟩
      · have hi : i ∈ ({a, b} : Finset V) := h ▸ Finset.mem_insert_self i {j}
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hi_eq | hi_eq
        · exact False.elim (hij (hi_eq.trans ha_eq))
        · exact False.elim (hij (hi_eq.trans hb_eq))
    · rintro (⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩)
      · rw [ha_eq, hb_eq]
      · rw [ha_eq, hb_eq, Finset.pair_comm]
  · have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
    rw [Finset.sum_pair hne,
      ← ENNReal.ofReal_add (wswrOrderedProb_nonneg hp0 hplt i j)
        (wswrOrderedProb_nonneg hp0 hplt j i),
      wswrOrderedProb_add_symm hplt hij]

/-- Support characterization for `wswrPairPMF`: a finset `W` lies in the support iff
`W.card = 2` and every vertex in `W` has strictly positive weight `p v > 0`. -/
theorem mem_support_wswrPairPMF_iff [Fintype V] [DecidableEq V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) (W : Finset V) :
    W ∈ (wswrPairPMF p hp0 hp1 hplt).support ↔ W.card = 2 ∧ ∀ v ∈ W, 0 < p v := by
  constructor
  · intro hW
    rw [wswrPairPMF_def, PMF.mem_support_map_iff] at hW
    obtain ⟨⟨a, b⟩, hab_supp, rfl⟩ := hW
    rw [PMF.mem_support_iff, wswrOrderedPMF_apply, ne_eq, ENNReal.ofReal_eq_zero,
      not_le] at hab_supp
    have hab : a ≠ b := by
      rintro rfl
      simp at hab_supp
    rw [wswrOrderedProb_of_ne hab] at hab_supp
    have ha_pos : 0 < p a := by
      by_contra hna
      have ha0 : p a = 0 := le_antisymm (not_lt.mp hna) (hp0 a)
      simp [ha0] at hab_supp
    have hb_pos : 0 < p b := by
      by_contra hnb
      have hb0 : p b = 0 := le_antisymm (not_lt.mp hnb) (hp0 b)
      simp [hb0] at hab_supp
    refine ⟨Finset.card_pair hab, fun v hv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  · rintro ⟨hcard, hpos⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    have hi : 0 < p i := hpos i (Finset.mem_insert_self i {j})
    have hj : 0 < p j := hpos j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hpair_pos : 0 < wswrPairProb p i j := by
      rw [wswrPairProb_def]
      have h2 : 0 < 2 - p i - p j := by linarith [hplt i, hplt j]
      have hden : 0 < (1 - p i) * (1 - p j) :=
        mul_pos (sub_pos.mpr (hplt i)) (sub_pos.mpr (hplt j))
      exact div_pos (mul_pos (mul_pos hi hj) h2) hden
    rw [PMF.mem_support_iff, wswrPairPMF_apply p hp0 hp1 hplt hij, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact hpair_pos

end WeightedSamplingWithoutReplacement

section EdgeSetsAndCorollary1

/-- Complete graph edge set $\mathcal{E}_t$ on vertex type `V`. -/
def completeEdgeSet (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset

/-- Definitional unfolding of `completeEdgeSet`. -/
theorem completeEdgeSet_def (V : Type*) [Fintype V] [DecidableEq V] :
    completeEdgeSet V = (⊤ : SimpleGraph V).edgeFinset :=
  rfl

/-- Membership of `s(i, j)` in `completeEdgeSet V` is equivalent to `i ≠ j`. -/
@[simp, grind =]
theorem mem_completeEdgeSet_mk {V : Type*} [Fintype V] [DecidableEq V] {i j : V} :
    s(i, j) ∈ completeEdgeSet V ↔ i ≠ j := by
  rw [completeEdgeSet_def, mem_edgeFinset, mem_edgeSet, top_adj]

/-- Membership of an unordered pair `e : Sym2 V` in `completeEdgeSet V` is `¬ e.IsDiag`. -/
theorem mem_completeEdgeSet {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ completeEdgeSet V ↔ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ i j => simp

/-- Active edge set $\tilde{E}_t$ of unordered pairs of distinct vertices in
`activeClusteringVertices G`. -/
noncomputable def activeEdgeSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Sym2 V) :=
  by
    classical
    exact (completeEdgeSet V).filter fun e ↦ ∀ v ∈ e, v ∈ activeClusteringVertices G

/-- Definitional unfolding of `activeEdgeSet`. -/
theorem activeEdgeSet_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    activeEdgeSet G =
      by
        classical
        exact (completeEdgeSet V).filter fun e ↦ ∀ v ∈ e, v ∈ activeClusteringVertices G :=
  rfl

/-- Membership of `s(i, j)` in `activeEdgeSet G`. -/
@[simp, grind =]
theorem mem_activeEdgeSet_mk {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {i j : V} :
    s(i, j) ∈ activeEdgeSet G ↔
      i ≠ j ∧ i ∈ activeClusteringVertices G ∧ j ∈ activeClusteringVertices G := by
  classical
  rw [activeEdgeSet_def, Finset.mem_filter, mem_completeEdgeSet_mk]
  simp [Sym2.mem_iff]

/-- Membership of `e : Sym2 V` in `activeEdgeSet G`. -/
theorem mem_activeEdgeSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e : Sym2 V} :
    e ∈ activeEdgeSet G ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ activeClusteringVertices G := by
  induction e using Sym2.ind with
  | _ i j => simp [Sym2.mem_iff]

/-- Every active edge in `activeEdgeSet G` belongs to `completeEdgeSet V`. -/
theorem activeEdgeSet_subset_completeEdgeSet {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    activeEdgeSet G ⊆ completeEdgeSet V := by
  classical
  rw [activeEdgeSet_def]
  exact Finset.filter_subset _ _

/-- Graph isomorphism between `activeCompleteGraph G` and the induced subgraph of
`(⊤ : SimpleGraph V)` on `activeClusteringVertices G`. -/
noncomputable def activeCompleteGraphEquiv {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    activeCompleteGraph G ≃g
      (⊤ : SimpleGraph V).induce (activeClusteringVertices G : Set V) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro x y
    exact Subtype.coe_ne_coe

/-- Pointwise evaluation of `activeCompleteGraphEquiv`. -/
theorem activeCompleteGraphEquiv_apply {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (x : activeClusteringVertices G) :
    activeCompleteGraphEquiv G x = ⟨x.1, x.2⟩ :=
  rfl

noncomputable instance instFintypeEdgeSetActiveCompleteGraph {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] :
    Fintype (activeCompleteGraph G).edgeSet :=
  Fintype.ofFinite _

/-- The number of edges of `activeCompleteGraph G` equals `(activeEdgeSet G).card`. -/
theorem card_edgeFinset_activeCompleteGraph {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (activeCompleteGraph G).edgeFinset.card = (activeEdgeSet G).card := by
  classical
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := he
      simp [Subtype.coe_ne_coe.mpr hxy, x.2, y.2]
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_activeEdgeSet_mk] at he
      rcases he with ⟨hab, ha, hb⟩
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr (Subtype.coe_ne_coe.mp hab), rfl⟩

/-- Symmetric unordered-pair WSwR probability on `Sym2 V` (`0` on diagonal pairs,
`wswrPairProb p i j` on distinct pairs). -/
noncomputable def wswrSym2Prob {V : Type*} [DecidableEq V] (p : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else wswrPairProb p i j, fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp only [hij, hji, ↓reduceIte]
      exact wswrPairProb_symm p i j⟩

/-- Definitional unfolding of `wswrSym2Prob`. -/
theorem wswrSym2Prob_def {V : Type*} [DecidableEq V] (p : V → ℝ) :
    wswrSym2Prob p =
      Sym2.lift ⟨fun i j ↦ if i = j then 0 else wswrPairProb p i j, fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h ↦ hij h.symm
          simp only [hij, hji, ↓reduceIte]
          exact wswrPairProb_symm p i j⟩ :=
  rfl

/-- Evaluation of `wswrSym2Prob` on `s(i, j)`. -/
@[simp]
theorem wswrSym2Prob_mk {V : Type*} [DecidableEq V] (p : V → ℝ) (i j : V) :
    wswrSym2Prob p s(i, j) = if i = j then 0 else wswrPairProb p i j :=
  rfl

/-- Diagonal evaluation `wswrSym2Prob p s(i, i) = 0`. -/
theorem wswrSym2Prob_self {V : Type*} [DecidableEq V] (p : V → ℝ) (i : V) :
    wswrSym2Prob p s(i, i) = 0 := by
  simp

/-- Off-diagonal evaluation `wswrSym2Prob p s(i, j) = wswrPairProb p i j` for `i ≠ j`. -/
theorem wswrSym2Prob_mk_of_ne {V : Type*} [DecidableEq V] (p : V → ℝ) {i j : V}
    (hij : i ≠ j) :
    wswrSym2Prob p s(i, j) = wswrPairProb p i j := by
  simp [hij]

/-- Nonnegativity of `wswrSym2Prob` on all `e : Sym2 V`. -/
theorem wswrSym2Prob_nonneg {V : Type*} [DecidableEq V] {p : V → ℝ}
    (hp0 : ∀ v, 0 ≤ p v) (hplt : ∀ v, p v < 1) (e : Sym2 V) :
    0 ≤ wswrSym2Prob p e := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [wswrSym2Prob_mk]
    split_ifs
    · exact le_rfl
    · exact wswrPairProb_nonneg hp0 hplt i j

/-- Upper bound `wswrSym2Prob p e ≤ 1` on all `e : Sym2 V`. -/
theorem wswrSym2Prob_le_one {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) (e : Sym2 V) :
    wswrSym2Prob p e ≤ 1 := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [wswrSym2Prob_mk]
    split_ifs with hij
    · exact zero_le_one
    · exact wswrPairProb_le_one hp0 hp1 hplt hij

/-- Sum of `wswrSym2Prob p` over all `e : Sym2 V` equals $1$. -/
theorem sum_univ_wswrSym2Prob_eq_one {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    ∑ e : Sym2 V, wswrSym2Prob p e = 1 := by
  have hfib : (∑ x : V × V, wswrOrderedProb p x.1 x.2) =
      ∑ e : Sym2 V, ∑ x ∈ Finset.univ.filter (fun x : V × V ↦ s(x.1, x.2) = e),
        wswrOrderedProb p x.1 x.2 := by
    simpa using (Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ
      (fun x : V × V ↦ s(x.1, x.2)) (fun x : V × V ↦ wswrOrderedProb p x.1 x.2)).symm
  have hterm : ∀ e : Sym2 V,
      (∑ x ∈ Finset.univ.filter (fun x : V × V ↦ s(x.1, x.2) = e),
        wswrOrderedProb p x.1 x.2) = wswrSym2Prob p e := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij
        have hf : (Finset.univ.filter fun x : V × V ↦ s(x.1, x.2) = s(i, i)) = {(i, i)} := by
          ext x
          rcases x with ⟨a, b⟩
          simp
        rw [Finset.sum_congr hf fun _ _ ↦ rfl, Finset.sum_singleton, wswrOrderedProb_self,
          wswrSym2Prob_self]
      · have hf : (Finset.univ.filter fun x : V × V ↦ s(x.1, x.2) = s(i, j)) =
            {(i, j), (j, i)} := by
          ext x
          rcases x with ⟨a, b⟩
          simp
        have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
        rw [Finset.sum_congr hf fun _ _ ↦ rfl, Finset.sum_pair hne,
          wswrOrderedProb_add_symm hplt hij, wswrSym2Prob_mk_of_ne p hij]
  rw [← Finset.sum_congr rfl fun e _ ↦ hterm e, ← hfib, sum_wswrOrderedProb_eq_one hp1 hplt]

/-- Sum of `wswrSym2Prob p` over the complete graph edge set `completeEdgeSet V` equals $1$. -/
theorem sum_completeEdgeSet_wswrSym2Prob_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    ∑ e ∈ completeEdgeSet V, wswrSym2Prob p e = 1 := by
  have hsub : (∑ e ∈ completeEdgeSet V, wswrSym2Prob p e) = ∑ e : Sym2 V, wswrSym2Prob p e := by
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    rw [mem_completeEdgeSet, not_not] at he
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i = j := Sym2.mk_isDiag_iff.mp he
      subst hij
      exact wswrSym2Prob_self p i
  rw [hsub, sum_univ_wswrSym2Prob_eq_one hp1 hplt]

/-- Appendix A.2 ordered double-sum reindexing $S_{1,t} + S_{2,t} = 1$: for any linear order on
`V`, summing `wswrPairProb p i j` over ordered pairs `i < j` equals $1$. -/
theorem sum_lt_wswrPairProb_eq_one {V : Type*} [Fintype V] [LinearOrder V] {p : V → ℝ}
    (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), wswrPairProb p i j) = 1 := by
  have hsplit : ∀ i : V, ∀ j ∈ Finset.univ.filter (i < ·),
      wswrPairProb p i j = p i * (p j / (1 - p j)) + (p i / (1 - p i)) * p j := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    rw [← wswrOrderedProb_add_symm hplt hij, wswrOrderedProb_of_ne hij,
      wswrOrderedProb_of_ne hij.symm]
    ring
  have hsum_split : (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), wswrPairProb p i j) =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), p i * (p j / (1 - p j))) +
      (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), (p i / (1 - p i)) * p j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ hsplit i j hj
  have hS1 : (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), p i * (p j / (1 - p j))) =
      ∑ j : V, (p j / (1 - p j)) * ∑ i ∈ Finset.univ.filter (· < j), p i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hS2 : (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), (p i / (1 - p i)) * p j) =
      ∑ i : V, (p i / (1 - p i)) * ∑ j ∈ Finset.univ.filter (i < ·), p j :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_split, hS1, hS2, ← Finset.sum_add_distrib]
  have hcomb : ∀ i : V,
      (p i / (1 - p i)) * (∑ k ∈ Finset.univ.filter (· < i), p k) +
      (p i / (1 - p i)) * (∑ k ∈ Finset.univ.filter (i < ·), p k) = p i := by
    intro i
    have hpart : (∑ k ∈ Finset.univ.filter (· < i), p k) +
        (∑ k ∈ Finset.univ.filter (i < ·), p k) = 1 - p i := by
      have htri : ∀ k : V, p k =
          (if k < i then p k else 0) + (if i < k then p k else 0) +
            (if k = i then p i else 0) := by
        intro k
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · have h1 : ¬ (i < k) := not_lt.mpr hlt.le
          simp [hlt, h1, hlt.ne]
        · simp
        · have h1 : ¬ (k < i) := not_lt.mpr hgt.le
          simp [hgt, h1, hgt.ne']
      have htot : (∑ k : V, p k) =
          (∑ k ∈ Finset.univ.filter (· < i), p k) +
          (∑ k ∈ Finset.univ.filter (i < ·), p k) + p i := by
        rw [Finset.sum_congr rfl fun k _ ↦ htri k, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        simp [Finset.sum_filter]
      linarith [hp1]
    rw [← mul_add, hpart]
    exact div_mul_cancel₀ (p i) (sub_ne_zero.mpr (hplt i).ne')
  rw [Finset.sum_congr rfl fun i _ ↦ hcomb i, hp1]

/-- Probability mass function on `Sym2 V` for two-stage WSwR. -/
noncomputable def wswrSym2PMF {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    PMF (Sym2 V) :=
  PMF.ofFintype (fun e : Sym2 V ↦ ENNReal.ofReal (wswrSym2Prob p e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ wswrSym2Prob_nonneg hp0 hplt e),
      sum_univ_wswrSym2Prob_eq_one hp1 hplt, ENNReal.ofReal_one])

/-- Definitional unfolding of `wswrSym2PMF`. -/
theorem wswrSym2PMF_def {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) :
    wswrSym2PMF p hp0 hp1 hplt =
      PMF.ofFintype (fun e : Sym2 V ↦ ENNReal.ofReal (wswrSym2Prob p e)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ wswrSym2Prob_nonneg hp0 hplt e),
          sum_univ_wswrSym2Prob_eq_one hp1 hplt, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `wswrSym2PMF`. -/
@[simp]
theorem wswrSym2PMF_apply {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hplt : ∀ v, p v < 1) (e : Sym2 V) :
    wswrSym2PMF p hp0 hp1 hplt e = ENNReal.ofReal (wswrSym2Prob p e) :=
  rfl

/-- CA two-stage WSwR probability mass function on `Finset V`. -/
noncomputable def caPairPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    PMF (Finset V) :=
  wswrPairPMF (caProb G α ε) (caProb_nonneg G (α := α) hε)
    (sum_caProb_eq_one G α hε (dom_nonempty_of_two_le G hdom)) (caProb_lt_one G α hε hdom)

/-- Definitional unfolding of `caPairPMF`. -/
theorem caPairPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    caPairPMF G α ε hε hdom =
      wswrPairPMF (caProb G α ε) (caProb_nonneg G (α := α) hε)
        (sum_caProb_eq_one G α hε (dom_nonempty_of_two_le G hdom))
        (caProb_lt_one G α hε hdom) :=
  rfl

/-- Evaluation of `caPairPMF` on distinct pairs `{i, j}`. -/
@[simp]
theorem caPairPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    {i j : V} (hij : i ≠ j) :
    caPairPMF G α ε hε hdom {i, j} = ENNReal.ofReal (wswrPairProb (caProb G α ε) i j) :=
  wswrPairPMF_apply (caProb G α ε) _ _ _ hij

/-- Proposition `\label{prop1}`, Eq. `\label{w01}` (extended to all $\alpha \ge 0$):
probability of choosing unordered pair `{i, j}` ($i \ne j$) by two-stage WSwR under `caProb`. -/
theorem prop1_caWswrPairPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    {i j : V} (hij : i ≠ j) :
    caPairPMF G α ε hε hdom {i, j} =
      ENNReal.ofReal
        (caProb G α ε i * caProb G α ε j * (2 - caProb G α ε i - caProb G α ε j) /
          ((1 - caProb G α ε i) * (1 - caProb G α ε j))) := by
  rcases eq_or_lt_of_le hα with rfl | _
  · rw [caPairPMF_apply G 0 ε hε hdom hij, wswrPairProb_def]
  · rw [caPairPMF_apply G α ε hε hdom hij, wswrPairProb_def]

/-- Proposition `\label{prop1}`, Eq. `\label{w01}` for $\alpha > 0$ and $\epsilon \ge 0$. -/
theorem prop1_caWswrPairPMF_apply_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    {i j : V} (hij : i ≠ j) :
    caPairPMF G α ε hε hdom {i, j} =
      ENNReal.ofReal
        (caProb G α ε i * caProb G α ε j * (2 - caProb G α ε i - caProb G α ε j) /
          ((1 - caProb G α ε i) * (1 - caProb G α ε j))) :=
  prop1_caWswrPairPMF_apply G hα.le hε hdom hij

/-- Support characterization of `caPairPMF`: `W` is in the support iff `W.card = 2` and every
element of `W` has strictly positive `caProb`. -/
theorem mem_support_caPairPMF_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (W : Finset V) :
    W ∈ (caPairPMF G α ε hε hdom).support ↔ W.card = 2 ∧ ∀ v ∈ W, 0 < caProb G α ε v :=
  mem_support_wswrPairPMF_iff (caProb G α ε) _ _ _ W

/-- Every finset `W` in the support of `caPairPMF` has cardinality $2$. -/
theorem card_eq_two_of_mem_support_caPairPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    {W : Finset V} (hW : W ∈ (caPairPMF G α ε hε hdom).support) :
    W.card = 2 :=
  ((mem_support_caPairPMF_iff G α ε hε hdom W).mp hW).1

/-- When $\epsilon > 0$, the support of `caPairPMF` is `{W : Finset V | W.card = 2}`. -/
theorem support_caPairPMF_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (caPairPMF G α ε hε.le hdom).support = {W : Finset V | W.card = 2} := by
  ext W
  simp only [Set.mem_ofPred_eq]
  rw [mem_support_caPairPMF_iff]
  exact and_iff_left fun v _ ↦ caProb_pos_of_pos_eps G α hε v

/-- When $\epsilon = 0$, the support of `caPairPMF` is `{W : Finset V | W.card = 2 ∧
(W : Set V) ⊆ (activeClusteringVertices G : Set V)}`. -/
theorem support_caPairPMF_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (hdom : ((0 : ℝ) < 0 ∧ 2 ≤ Fintype.card V) ∨
      ((0 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (caPairPMF G α 0 le_rfl hdom).support =
      {W : Finset V | W.card = 2 ∧ (W : Set V) ⊆ (activeClusteringVertices G : Set V)} := by
  ext W
  simp only [Set.mem_ofPred_eq]
  rw [mem_support_caPairPMF_iff]
  simp_rw [caProb_pos_iff_mem_active, Finset.coe_subset, Finset.subset_iff]

/-- When $\epsilon = 0$, every finset `W` in the support of `caPairPMF` satisfies
`(W : Set V) ⊆ (activeClusteringVertices G : Set V)`. -/
theorem subset_active_of_mem_support_caPairPMF_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (hdom : ((0 : ℝ) < 0 ∧ 2 ≤ Fintype.card V) ∨
      ((0 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    {W : Finset V} (hW : W ∈ (caPairPMF G α 0 le_rfl hdom).support) :
    (W : Set V) ⊆ (activeClusteringVertices G : Set V) := by
  rw [support_caPairPMF_zero] at hW
  exact hW.2

/-- CA two-stage WSwR probability mass function on `Sym2 V`. -/
noncomputable def caPairSym2PMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    PMF (Sym2 V) :=
  wswrSym2PMF (caProb G α ε) (caProb_nonneg G (α := α) hε)
    (sum_caProb_eq_one G α hε (dom_nonempty_of_two_le G hdom)) (caProb_lt_one G α hε hdom)

/-- Definitional unfolding of `caPairSym2PMF`. -/
theorem caPairSym2PMF_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    caPairSym2PMF G α ε hε hdom =
      wswrSym2PMF (caProb G α ε) (caProb_nonneg G (α := α) hε)
        (sum_caProb_eq_one G α hε (dom_nonempty_of_two_le G hdom))
        (caProb_lt_one G α hε hdom) :=
  rfl

/-- Pointwise evaluation of `caPairSym2PMF`. -/
@[simp]
theorem caPairSym2PMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (e : Sym2 V) :
    caPairSym2PMF G α ε hε hdom e = ENNReal.ofReal (wswrSym2Prob (caProb G α ε) e) :=
  rfl

/-- Support characterization of `caPairSym2PMF`. -/
theorem mem_support_caPairSym2PMF_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (e : Sym2 V) :
    e ∈ (caPairSym2PMF G α ε hε hdom).support ↔
      e ∈ completeEdgeSet V ∧ ∀ v ∈ e, 0 < caProb G α ε v := by
  rw [PMF.mem_support_iff, caPairSym2PMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  induction e using Sym2.ind with
  | _ i j =>
    rw [wswrSym2Prob_mk, mem_completeEdgeSet_mk]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte, Sym2.mem_iff]
      rw [wswrPairProb_def]
      have hplt := caProb_lt_one G α hε hdom
      have h2 : 0 < 2 - caProb G α ε i - caProb G α ε j := by linarith [hplt i, hplt j]
      have hden : 0 < (1 - caProb G α ε i) * (1 - caProb G α ε j) :=
        mul_pos (sub_pos.mpr (hplt i)) (sub_pos.mpr (hplt j))
      rw [div_pos_iff_of_pos_right hden]
      have hi0 : 0 ≤ caProb G α ε i := caProb_nonneg G hε i
      have hj0 : 0 ≤ caProb G α ε j := caProb_nonneg G hε j
      constructor
      · intro hmul
        have hipos : 0 < caProb G α ε i := by
          by_contra hni
          have hi_eq : caProb G α ε i = 0 := le_antisymm (not_lt.mp hni) hi0
          simp [hi_eq] at hmul
        have hjpos : 0 < caProb G α ε j := by
          by_contra hnj
          have hj_eq : caProb G α ε j = 0 := le_antisymm (not_lt.mp hnj) hj0
          simp [hj_eq] at hmul
        refine ⟨hij, ?_⟩
        rintro v (rfl | rfl) <;> assumption
      · rintro ⟨_, hv⟩
        exact mul_pos (mul_pos (hv i (Or.inl rfl)) (hv j (Or.inr rfl))) h2

/-- When $\epsilon > 0$, the support of `caPairSym2PMF` equals `(completeEdgeSet V : Set (Sym2 V))`.
-/
theorem support_caPairSym2PMF_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (caPairSym2PMF G α ε hε.le hdom).support = (completeEdgeSet V : Set (Sym2 V)) := by
  ext e
  rw [Finset.mem_coe, mem_support_caPairSym2PMF_iff]
  exact and_iff_left fun v _ ↦ caProb_pos_of_pos_eps G α hε v

/-- When $\epsilon = 0$, the support of `caPairSym2PMF` equals `(activeEdgeSet G : Set (Sym2 V))`.
-/
theorem support_caPairSym2PMF_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (hdom : ((0 : ℝ) < 0 ∧ 2 ≤ Fintype.card V) ∨
      ((0 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (caPairSym2PMF G α 0 le_rfl hdom).support = (activeEdgeSet G : Set (Sym2 V)) := by
  ext e
  rw [Finset.mem_coe, mem_support_caPairSym2PMF_iff]
  simp_rw [caProb_pos_iff_mem_active]
  induction e using Sym2.ind with
  | _ i j => simp [Sym2.mem_iff]

private lemma caProb_wswr_hypotheses {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card V) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (∀ v, 0 ≤ caProb G α ε v) ∧ (∑ v, caProb G α ε v = 1) ∧
      (∀ v, caProb G α ε v < 1) := by
  rcases eq_or_lt_of_le hα with rfl | _
  · exact ⟨caProb_nonneg G hε,
      sum_caProb_eq_one G 0 hε (dom_nonempty_of_two_le G hdom),
      caProb_lt_one G 0 hε hdom⟩
  · exact ⟨caProb_nonneg G hε,
      sum_caProb_eq_one G α hε (dom_nonempty_of_two_le G hdom),
      caProb_lt_one G α hε hdom⟩

/-- Corollary `\label{cor-01}` (case $\epsilon > 0$): when $\epsilon > 0$, $\|V\| \ge 2$, and
$\alpha \ge 0$, the WSwR pair weights `wswrSym2Prob (caProb G α ε)` lie in $[0, 1]$ and sum to $1$
over the complete graph edge set `completeEdgeSet V` ($\mathcal{E}_t$). -/
theorem cor01_completeEdgeSet_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hcard : 2 ≤ Fintype.card V) :
    (∀ e ∈ completeEdgeSet V,
      0 ≤ wswrSym2Prob (caProb G α ε) e ∧ wswrSym2Prob (caProb G α ε) e ≤ 1) ∧
    ∑ e ∈ completeEdgeSet V, wswrSym2Prob (caProb G α ε) e = 1 := by
  obtain ⟨hp0, hp1, hplt⟩ :=
    caProb_wswr_hypotheses G hα hε.le (Or.inl ⟨hε, hcard⟩)
  exact ⟨fun e _ ↦ ⟨wswrSym2Prob_nonneg hp0 hplt e, wswrSym2Prob_le_one hp0 hp1 hplt e⟩,
    sum_completeEdgeSet_wswrSym2Prob_eq_one hp1 hplt⟩

/-- Corollary `\label{cor-01}` (case $\epsilon = 0$): when $\epsilon = 0$, $\|\tilde{V}\| \ge 2$,
and $\alpha \ge 0$, `wswrSym2Prob (caProb G α 0)` vanishes outside `activeEdgeSet G`
($\tilde{E}_t$), takes values in $[0, 1]$ on `activeEdgeSet G`, and sums to $1$ over
`activeEdgeSet G`. -/
theorem cor01_activeEdgeSet_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 ≤ α)
    (hcard : 2 ≤ (activeClusteringVertices G).card) :
    (∀ e ∉ activeEdgeSet G, wswrSym2Prob (caProb G α 0) e = 0) ∧
    (∀ e ∈ activeEdgeSet G,
      0 ≤ wswrSym2Prob (caProb G α 0) e ∧ wswrSym2Prob (caProb G α 0) e ≤ 1) ∧
    ∑ e ∈ activeEdgeSet G, wswrSym2Prob (caProb G α 0) e = 1 := by
  obtain ⟨hp0, hp1, hplt⟩ :=
    caProb_wswr_hypotheses G hα le_rfl (Or.inr ⟨rfl, hcard⟩)
  have hout : ∀ e ∉ activeEdgeSet G, wswrSym2Prob (caProb G α 0) e = 0 := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [wswrSym2Prob_mk]
      split_ifs with hij
      · rfl
      · rw [mem_activeEdgeSet_mk, not_and, not_and] at he
        have hnot : i ∉ activeClusteringVertices G ∨ j ∉ activeClusteringVertices G := by
          by_cases hi : i ∈ activeClusteringVertices G
          · exact Or.inr (he hij hi)
          · exact Or.inl hi
        rw [wswrPairProb_def]
        rcases hnot with hi | hj
        · rw [(caProb_eq_zero_iff_notMem_active G α i).mpr hi]
          ring
        · rw [(caProb_eq_zero_iff_notMem_active G α j).mpr hj]
          ring
  refine ⟨hout, fun e _ ↦ ⟨wswrSym2Prob_nonneg hp0 hplt e, wswrSym2Prob_le_one hp0 hp1 hplt e⟩,
    ?_⟩
  have hsub : (∑ e ∈ activeEdgeSet G, wswrSym2Prob (caProb G α 0) e) =
      ∑ e ∈ completeEdgeSet V, wswrSym2Prob (caProb G α 0) e :=
    Finset.sum_subset (activeEdgeSet_subset_completeEdgeSet G) fun e _ he ↦ hout e he
  rw [hsub, sum_completeEdgeSet_wswrSym2Prob_eq_one hp1 hplt]

/-- Corollary `\label{cor-01}` (case $\epsilon = 0$ with explicit hypothesis `hε : ε = 0`). -/
theorem cor01_activeEdgeSet_dist_of_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α ε : ℝ} (hα : 0 ≤ α) (hε : ε = 0)
    (hcard : 2 ≤ (activeClusteringVertices G).card) :
    (∀ e ∉ activeEdgeSet G, wswrSym2Prob (caProb G α ε) e = 0) ∧
    (∀ e ∈ activeEdgeSet G,
      0 ≤ wswrSym2Prob (caProb G α ε) e ∧ wswrSym2Prob (caProb G α ε) e ≤ 1) ∧
    ∑ e ∈ activeEdgeSet G, wswrSym2Prob (caProb G α ε) e = 1 := by
  subst hε
  exact cor01_activeEdgeSet_dist G hα hcard

end EdgeSetsAndCorollary1

section StepDistribution

/-- Preservation of the CA domain condition under `appendNode G W`. -/
theorem appendNode_domain_preserved {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ}
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (W : Finset (Fin n)) :
    (0 < ε ∧ 2 ≤ Fintype.card (Fin (n + 1))) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices (appendNode G W)).card) := by
  rcases hdom with ⟨hεpos, hcard⟩ | ⟨hε0, hcard⟩
  · simp only [Fintype.card_fin] at hcard ⊢
    exact Or.inl ⟨hεpos, by omega⟩
  · exact Or.inr ⟨hε0, hcard.trans (card_activeClusteringVertices_le_appendNode G W)⟩

/-- Injectivity of `appendNode G` with respect to the attachment set `W : Finset (Fin n)`. -/
theorem appendNode_injective {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Injective (appendNode G) := by
  intro W₁ W₂ h
  ext j
  rw [← appendNode_adj_last_castSucc G W₁ j, h, appendNode_adj_last_castSucc]

/-- Single-step CA random graph distribution on `SimpleGraph (Fin (n + 1))` obtained by sampling
an attachment set `W` from `caPairPMF G α ε hε hdom` and applying `appendNode G W`. -/
noncomputable def caStepPMF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    PMF (SimpleGraph (Fin (n + 1))) :=
  (caPairPMF G α ε hε hdom).map (appendNode G)

/-- Definitional unfolding of `caStepPMF`. -/
theorem caStepPMF_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    caStepPMF G α ε hε hdom = (caPairPMF G α ε hε hdom).map (appendNode G) :=
  rfl

/-- Evaluation of `caStepPMF` at `appendNode G W`. -/
@[simp]
theorem caStepPMF_apply_appendNode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (W : Finset (Fin n)) :
    caStepPMF G α ε hε hdom (appendNode G W) = caPairPMF G α ε hε hdom W := by
  classical
  rw [caStepPMF_def, PMF.map_apply]
  have hsingle : ∀ W' : Finset (Fin n),
      (if appendNode G W = appendNode G W' then caPairPMF G α ε hε hdom W' else 0) =
        if W' = W then caPairPMF G α ε hε hdom W else 0 := by
    intro W'
    by_cases hW : W' = W
    · subst hW; simp
    · have hne : appendNode G W ≠ appendNode G W' :=
        fun h ↦ hW ((appendNode_injective G h).symm)
      simp [hne, hW]
  simp_rw [hsingle]
  exact tsum_ite_eq W (fun _ ↦ caPairPMF G α ε hε hdom W)

end StepDistribution

end Papers.arxiv_2403_00551
