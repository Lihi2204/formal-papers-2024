module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.TreeMechanism

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Squared $\ell_2$-Error and Unbiasedness of Tree-Based CDF Mechanisms

This module formalizes the exact unbiasedness, node-covering multiplicity count, Theorem IV.1,
and the user-level differential privacy invariance remark
(`l2-opt.tex:109-111`) from Section IV.1 (`l2-opt.tex`) of
Rameshwar, Tandon, and Sharma (`arXiv:2409.18573`) under standard Lean axioms:

1. **Laplace moments and unbiasedness**: zero-mean, diagonal variance $8 / \varepsilon_r^2$, and
   zero off-diagonal covariance of centered non-root Laplace counts, yielding unbiasedness
   `integral_eval_treeCDFMechanism` of
   $\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}$.
2. **Covering multiplicity and Theorem IV.1**: exact count `card_leaf_mem_greedyCovering` of leaves
   $v$ with $u \in \mathcal{C}(v)$ (`l2-opt.tex:90-94`) and the exact closed-form squared
   $\ell_2$-error `sqL2Error_treeCDFMechanism`:
   $$E_2\bigl(\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}; \mathcal{D}\bigr)
     = \frac{4K}{N^2} \sum_{r=0}^{h-1} \frac{n_r - 1}{\varepsilon_r^2}.$$
3. **Closed-form objective and user-level invariance**: `treeSqL2Formula` and
   `treeSqL2Formula_userLevel_invariant`.

## Main declarations

- `Papers.arxiv_2409_18573.nonRootCovering`:
  non-root nodes in the greedy covering $\mathcal{C}(v)$ of a leaf $v$.
- `Papers.arxiv_2409_18573.integral_eval_treeCDFMechanism`:
  coordinatewise unbiasedness of `treeCDFMechanism`.
- `Papers.arxiv_2409_18573.card_leaf_mem_greedyCovering`:
  exact number of leaves $v$ with $u \in \mathcal{C}(v)$ (`l2-opt.tex:90-94`).
- `Papers.arxiv_2409_18573.sqL2Error_treeCDFMechanism`:
  Theorem IV.1.
- `Papers.arxiv_2409_18573.treeSqL2Formula`,
  `Papers.arxiv_2409_18573.treeSqL2Formula_userLevel_invariant`:
  closed-form objective and user-level DP invariance remark (`l2-opt.tex:109-111`).

## Source correspondence

From `l2-opt.tex` (Section IV.1,
`arXiv:2409.18573`):

- Theorem IV.1 (`\label{thm:e2tree}`, `l2-opt.tex:61-107`): `card_leaf_mem_greedyCovering`,
  `sqL2Error_treeCDFMechanism`, `treeSqL2Formula`.
- User-level DP invariance remark (`l2-opt.tex:109-111`): `treeSqL2Formula_userLevel_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_18573

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

section TreeError

/-- Non-root nodes in the greedy covering $\mathcal{C}(v)$ of a leaf $v$. -/
def nonRootCovering {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) : Finset (NonRootNode h n) := by
  classical
  exact Finset.univ.filter fun u : NonRootNode h n ↦ u.1 ∈ greedyCovering v

/-- Unfolding formula for `nonRootCovering` via membership. -/
lemma mem_nonRootCovering_iff {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (u : NonRootNode h n) :
    u ∈ nonRootCovering v ↔ u.1 ∈ greedyCovering v := by
  classical
  simp [nonRootCovering]

private lemma isProbabilityMeasure_nonRootLaplace {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    (w : NonRootNode h n) :
    IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / ε (nonRootLevel w))) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
    (div_pos two_pos (hε (nonRootLevel w))) _

private lemma integrable_sub_treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    (u : NonRootNode h n) :
    Integrable (fun z : NonRootNode h n → ℝ ↦ z u - nodeCount a b u.1 x)
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) := by
  have _ : ∀ w : NonRootNode h n,
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / ε (nonRootLevel w))) :=
    isProbabilityMeasure_nonRootLaplace a b hε x
  have h1 : Integrable (fun y : ℝ ↦ y - nodeCount a b u.1 x)
      (TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u))) :=
    (TauCeti.Probability.integrable_id_laplaceMeasure _).sub (integrable_const _)
  have hmap :
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (Function.eval u) =
        TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)) := by
    rw [treeNonRootNoisyCounts_def, (measurePreserving_eval _ u).map_eq]
  rw [← hmap] at h1
  exact (integrable_map_measure h1.aestronglyMeasurable
    (measurable_pi_apply u).aemeasurable).mp h1

/-- Each centered non-root coordinate $z \mapsto z(u) - \chi(u)$ has zero mean under
`treeNonRootNoisyCounts`. -/
private lemma integral_sub_treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    (u : NonRootNode h n) :
    ∫ z, (z u - nodeCount a b u.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x) = 0 := by
  have hb : 0 < 2 / ε (nonRootLevel u) := div_pos two_pos (hε (nonRootLevel u))
  have _ : ∀ w : NonRootNode h n,
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / ε (nonRootLevel w))) :=
    isProbabilityMeasure_nonRootLaplace a b hε x
  have hmap :
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (fun z ↦ z u) =
        TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)) := by
    rw [treeNonRootNoisyCounts_def]
    exact (measurePreserving_eval _ u).map_eq
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ y - nodeCount a b u.1 x)
      ((treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (fun z ↦ z u)) :=
    (continuous_id.sub continuous_const).measurable.aestronglyMeasurable
  have h1 := (integral_map (μ := treeNonRootNoisyCounts (N := N) (n := n) a b ε x)
    (measurable_pi_apply u).aemeasurable hm).symm
  change (∫ z : NonRootNode h n → ℝ, (z u - nodeCount a b u.1 x)
    ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x)) = _ at h1
  rw [h1, hmap]
  change ∫ y : ℝ, (id y - nodeCount a b u.1 x)
    ∂TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)) = 0
  rw [integral_sub (TauCeti.Probability.integrable_id_laplaceMeasure _) (integrable_const _)]
  change (∫ y : ℝ, y ∂TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x)
      (2 / ε (nonRootLevel u))) -
    ∫ _ : ℝ, nodeCount a b u.1 x ∂TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x)
      (2 / ε (nonRootLevel u)) = 0
  rw [TauCeti.Probability.integral_id_laplaceMeasure hb _, integral_const, probReal_univ,
    one_smul, sub_self]

/-- Diagonal second moment $\mathbb{E}[(Z_u)^2] = 8 / \varepsilon_{\mathrm{level}(u)}^2$. -/
private lemma integral_sq_sub_treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    (u : NonRootNode h n) :
    ∫ z, (z u - nodeCount a b u.1 x) ^ 2
      ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x) =
      8 / (ε (nonRootLevel u)) ^ 2 := by
  have hb : 0 < 2 / ε (nonRootLevel u) := div_pos two_pos (hε (nonRootLevel u))
  have _ : ∀ w : NonRootNode h n,
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / ε (nonRootLevel w))) :=
    isProbabilityMeasure_nonRootLaplace a b hε x
  have hmap :
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (fun z ↦ z u) =
        TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)) := by
    rw [treeNonRootNoisyCounts_def]
    exact (measurePreserving_eval _ u).map_eq
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ (y - nodeCount a b u.1 x) ^ 2)
      ((treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (fun z ↦ z u)) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable
  have h1 := (integral_map (μ := treeNonRootNoisyCounts (N := N) (n := n) a b ε x)
    (measurable_pi_apply u).aemeasurable hm).symm
  change (∫ z : NonRootNode h n → ℝ, (z u - nodeCount a b u.1 x) ^ 2
    ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x)) = _ at h1
  rw [h1, hmap, integral_sq_sub_laplaceMeasure hb _]
  ring

/-- Off-diagonal covariance $\mathbb{E}[Z_{u_1} Z_{u_2}] = 0$ for distinct non-root nodes
$u_1 \neq u_2$. -/
private lemma integral_mul_sub_treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    {u₁ u₂ : NonRootNode h n} (hne : u₁ ≠ u₂) :
    ∫ z, (z u₁ - nodeCount a b u₁.1 x) * (z u₂ - nodeCount a b u₂.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x) = 0 := by
  have _ : ∀ w : NonRootNode h n,
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / ε (nonRootLevel w))) :=
    isProbabilityMeasure_nonRootLaplace a b hε x
  have hindep :
      (fun z : NonRootNode h n → ℝ ↦ z u₁) ⟂ᵢ[treeNonRootNoisyCounts (N := N) (n := n) a b ε x]
        (fun z ↦ z u₂) := by
    rw [treeNonRootNoisyCounts_def]
    exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hindep_sub :
      (fun z : NonRootNode h n → ℝ ↦ z u₁ - nodeCount a b u₁.1 x)
        ⟂ᵢ[treeNonRootNoisyCounts (N := N) (n := n) a b ε x]
        (fun z ↦ z u₂ - nodeCount a b u₂.1 x) :=
    hindep.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  change ∫ z,
    ((fun w : NonRootNode h n → ℝ ↦ w u₁ - nodeCount a b u₁.1 x) z *
      (fun w : NonRootNode h n → ℝ ↦ w u₂ - nodeCount a b u₂.1 x) z)
    ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x) = 0
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindep_sub
    ((measurable_pi_apply u₁).sub measurable_const).aestronglyMeasurable
    ((measurable_pi_apply u₂).sub measurable_const).aestronglyMeasurable]
  change (∫ z, (z u₁ - nodeCount a b u₁.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x)) *
    (∫ z, (z u₂ - nodeCount a b u₂.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x)) = 0
  rw [integral_sub_treeNonRootNoisyCounts a b hε x u₁, zero_mul]

/-- Integrability of any product of centered non-root Laplace coordinates. -/
private lemma integrable_mul_sub_treeNonRootNoisyCounts {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    (u₁ u₂ : NonRootNode h n) :
    Integrable (fun z ↦ (z u₁ - nodeCount a b u₁.1 x) * (z u₂ - nodeCount a b u₂.1 x))
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) := by
  have _ : ∀ w : NonRootNode h n,
      IsProbabilityMeasure
        (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / ε (nonRootLevel w))) :=
    isProbabilityMeasure_nonRootLaplace a b hε x
  have hint_sq : ∀ u : NonRootNode h n,
      Integrable (fun z : NonRootNode h n → ℝ ↦ (z u - nodeCount a b u.1 x) ^ 2)
        (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) := by
    intro u
    have h2 : Integrable (fun y : ℝ ↦ (y - nodeCount a b u.1 x) ^ 2)
        (TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u))) := by
      simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure
        (b := 2 / ε (nonRootLevel u)) (nodeCount a b u.1 x) 2
    have hmap :
        (treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map (Function.eval u) =
          TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / ε (nonRootLevel u)) := by
      rw [treeNonRootNoisyCounts_def, (measurePreserving_eval _ u).map_eq]
    rw [← hmap] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable
      (measurable_pi_apply u).aemeasurable).mp h2
  refine Integrable.mono' ((hint_sq u₁).add (hint_sq u₂)) ?_ ?_
  · exact (((measurable_pi_apply u₁).sub measurable_const).mul
      ((measurable_pi_apply u₂).sub measurable_const)).aestronglyMeasurable
  · refine ae_of_all _ fun z ↦ ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    have hsq : 0 ≤ (|z u₁ - nodeCount a b u₁.1 x| - |z u₂ - nodeCount a b u₂.1 x|) ^ 2 :=
      sq_nonneg _
    nlinarith [sq_abs (z u₁ - nodeCount a b u₁.1 x), sq_abs (z u₂ - nodeCount a b u₂.1 x)]

/-- Variance of the sum of centered non-root Laplace counts over `nonRootCovering v`. -/
private lemma integral_sq_sum_nonRootCovering {N h : ℕ} {n : Fin h → ℕ}
    (a b : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (x : Fin N → ℝ)
    (v : TreeLeaf h n) :
    ∫ z, (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) ^ 2
      ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x) =
      ∑ u ∈ nonRootCovering v, 8 / (ε (nonRootLevel u)) ^ 2 := by
  have hexp :
      (fun z : NonRootNode h n → ℝ ↦
        (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) ^ 2) =
        fun z ↦ ∑ u₁ ∈ nonRootCovering v, ∑ u₂ ∈ nonRootCovering v,
          (z u₁ - nodeCount a b u₁.1 x) * (z u₂ - nodeCount a b u₂.1 x) := by
    funext z
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp, integral_finsetSum _ (fun u₁ _ ↦
    integrable_finsetSum _ fun u₂ _ ↦ integrable_mul_sub_treeNonRootNoisyCounts a b hε x u₁ u₂)]
  refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
  rw [integral_finsetSum _ (fun u₂ _ ↦ integrable_mul_sub_treeNonRootNoisyCounts a b hε x u₁ u₂),
    Finset.sum_eq_single u₁]
  · simp_rw [← sq]
    exact integral_sq_sub_treeNonRootNoisyCounts a b hε x u₁
  · intro u₂ _ hne
    exact integral_mul_sub_treeNonRootNoisyCounts a b hε x hne.symm
  · intro hnot
    exact False.elim (hnot hu₁)

private lemma treeCDFPostProcess_sub_approxCDF {N h K : ℕ} {a b : ℝ} (hab : a < b)
    {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K)
    {x : Fin N → ℝ} (hx : InInterval a b x)
    (z : NonRootNode h n → ℝ) (v : TreeLeaf h n) :
    treeCDFPostProcess (N := N) hProd (extendRootCount (N := N) z)
        ((leafEquiv.trans (finCongr hProd)) v) -
      approxCDF a b K x ((leafEquiv.trans (finCongr hProd)) v) =
      (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) / (N : ℝ) := by
  classical
  rw [treeCDFPostProcess_apply, Equiv.symm_apply_apply, approxCDF_def, ← sub_div]
  congr 1
  have hcum : cumCount a b K x ((leafEquiv.trans (finCongr hProd)) v) =
      cumCount a b (∏ r : Fin h, n r) x (leafEquiv v) := by
    subst hProd; rfl
  rw [hcum, ← sum_greedyCovering_nodeCount hn hab v x, ← Finset.sum_sub_distrib]
  have hsub_map :
      (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) =
        ∑ u ∈ (nonRootCovering v).image Subtype.val,
          (extendRootCount (N := N) z u - nodeCount a b u x) := by
    rw [Finset.sum_image (fun a _ b _ hEq ↦ Subtype.ext hEq)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [extendRootCount_def, u.2]
  rw [hsub_map]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact (mem_nonRootCovering_iff v w).mp hw
  · intro u hu_cov hnot_img
    have hu0 : u.1.1 = 0 := by
      by_contra hu_ne
      exact hnot_img (Finset.mem_image.mpr ⟨⟨u, hu_ne⟩,
        (mem_nonRootCovering_iff v ⟨u, hu_ne⟩).mpr hu_cov, rfl⟩)
    rcases u with ⟨i_u, f_u⟩
    have hi_u : i_u = ⟨0, Nat.zero_lt_succ h⟩ := Fin.ext hu0
    subst hi_u
    have hroot : (⟨⟨0, Nat.zero_lt_succ h⟩, f_u⟩ : TreeNode h n) = rootNode := by
      ext
      · rfl
      · simp only [rootNode_def]
        exact heq_of_eq (funext fun r ↦ Fin.elim0 r)
    rw [hroot, extendRootCount_def]
    simp only [rootNode_def, ↓reduceDIte]
    rw [← rootNode_def, nodeCount_rootNode_eq hx, sub_self]

/-- Coordinatewise unbiasedness of `treeCDFMechanism`: for $a < b$, positive branching
factors $\prod_r n_r = K$, positive level budgets $\varepsilon_r > 0$, and $x \in [a, b)^N$, each
coordinate of $\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}(x)$ has mean
`approxCDF a b K x j`. -/
theorem integral_eval_treeCDFMechanism {N K h : ℕ} {a b : ℝ} (hab : a < b)
    (n : Fin h → ℕ) (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) {x : Fin N → ℝ} (hx : InInterval a b x)
    (j : Fin K) :
    ∫ y, y j ∂(treeCDFMechanism a b h n hProd ε x) = approxCDF a b K x j := by
  have _ : IsProbabilityMeasure (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) :=
    isProbabilityMeasure_treeNonRootNoisyCounts a b hε x
  let e : TreeLeaf h n ≃ Fin K := leafEquiv.trans (finCongr hProd)
  let v : TreeLeaf h n := e.symm j
  have hj : j = e v := (e.apply_symm_apply j).symm
  let f : (NonRootNode h n → ℝ) → (Fin K → ℝ) :=
    treeCDFPostProcess (N := N) hProd ∘ extendRootCount (N := N)
  have hf : Measurable f :=
    (measurable_treeCDFPostProcess hProd).comp measurable_extendRootCount
  rw [treeCDFMechanism_def, treeNoisyCounts_def,
    Measure.map_map (measurable_treeCDFPostProcess hProd) measurable_extendRootCount]
  change ∫ y, (fun w : Fin K → ℝ ↦ w j) y
    ∂((treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map f) = _
  rw [integral_map hf.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  have hpoint : ∀ z : NonRootNode h n → ℝ,
      f z j = approxCDF a b K x j +
        (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) / (N : ℝ) := by
    intro z
    have hdiff := treeCDFPostProcess_sub_approxCDF hab hn hProd hx z v
    change f z (e v) - approxCDF a b K x (e v) = _ at hdiff
    rw [← hj] at hdiff
    linarith
  simp_rw [hpoint]
  have hint_sum : Integrable
      (fun z : NonRootNode h n → ℝ ↦
        (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) / (N : ℝ))
      (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) :=
    (integrable_finsetSum _ fun u _ ↦
      integrable_sub_treeNonRootNoisyCounts a b hε x u).div_const _
  rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
    integral_div, integral_finsetSum _ fun u _ ↦
      integrable_sub_treeNonRootNoisyCounts a b hε x u]
  have hzero :
      (∑ u ∈ nonRootCovering v,
        ∫ z, (z u - nodeCount a b u.1 x)
          ∂(treeNonRootNoisyCounts (N := N) (n := n) a b ε x)) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ integral_sub_treeNonRootNoisyCounts a b hε x u
  rw [hzero, zero_div, add_zero]

/-- Exact number of leaves $v$ whose greedy covering $\mathcal{C}(v)$ contains a given
non-root node $u$ (`l2-opt.tex:90-94`). -/
lemma card_leaf_mem_greedyCovering {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (i : Fin h)
    (f : ∀ s : Fin (i.1 + 1), Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt i.2)⟩)) :
    (by classical exact (Finset.univ.filter fun v : TreeLeaf h n ↦
      (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ greedyCovering v).card) =
      (n i - 1 - (f (Fin.last i.1)).1) * subtreeLeafCount n (i.1 + 1) := by
  classical
  let ji : Fin (n i) := f (Fin.last i.1)
  let preTarget : ∀ s : Fin i.1, Fin (n ⟨s.1, lt_trans s.2 i.2⟩) := fun s ↦ f s.castSucc
  let Suf := ∀ s : Fin (h - (i.1 + 1)), Fin (n ⟨i.1 + 1 + s.1, by omega⟩)
  let leafSplit :
      TreeLeaf h n ≃
        (∀ s : Fin i.1, Fin (n ⟨s.1, lt_trans s.2 i.2⟩)) × Fin (n i) × Suf :=
    { toFun := fun v ↦
        (fun s ↦ v ⟨s.1, lt_trans s.2 i.2⟩, v i, fun s ↦ v ⟨i.1 + 1 + s.1, by omega⟩)
      invFun := fun p r ↦
        if hr1 : r.1 < i.1 then p.1 ⟨r.1, hr1⟩
        else if hr2 : r.1 = i.1 then
          Fin.cast (congrArg n (Fin.ext hr2).symm) p.2.1
        else
          Fin.cast
            (congrArg n (Fin.ext (by have := r.2; dsimp; omega)))
            (p.2.2 ⟨r.1 - (i.1 + 1), by have := r.2; omega⟩)
      left_inv := fun v ↦ by
        funext r
        by_cases hr1 : r.1 < i.1
        · simp [hr1]
        · by_cases hr2 : r.1 = i.1
          · have hri : r = i := Fin.ext hr2
            subst hri
            simp
          · simp only [hr1, ↓reduceDIte, hr2]
            ext
            dsimp
            have hidx : (⟨i.1 + 1 + (r.1 - (i.1 + 1)), by have := r.2; omega⟩ : Fin h) = r := by
              ext; dsimp; omega
            rw [hidx]
      right_inv := fun p ↦ by
        rcases p with ⟨p1, c, p2⟩
        refine Prod.ext (funext fun s ↦ ?_) (Prod.ext ?_ (funext fun s ↦ ?_))
        · simp [s.2]
        · simp
        · have h1 : ¬ (i.1 + 1 + s.1 < i.1) := by omega
          have h2 : ¬ (i.1 + 1 + s.1 = i.1) := by omega
          simp only [h1, ↓reduceDIte, h2]
          ext
          dsimp
          have hidx : (⟨i.1 + 1 + s.1 - (i.1 + 1), by have := s.2; omega⟩ :
              Fin (h - (i.1 + 1))) = s := by
            ext; dsimp; omega
          exact congrArg (fun t : Fin (h - (i.1 + 1)) ↦ (p2 t).1) hidx }
  have hSuf_card : Fintype.card Suf = subtreeLeafCount n (i.1 + 1) := by
    simp only [Suf, Fintype.card_pi, Fintype.card_fin, subtreeLeafCount_def]
    refine Finset.prod_bij
      (fun (s : Fin (h - (i.1 + 1))) _ ↦ (⟨i.1 + 1 + s.1, by omega⟩ : Fin h))
      (fun s _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_add_right _ _)
      (fun s₁ _ s₂ _ hEq ↦ Fin.ext (by
        have := congrArg Fin.val hEq; dsimp at this; omega))
      (fun r hr ↦ by
        have hr_ge : i.1 + 1 ≤ r.1 := (Finset.mem_filter.mp hr).2
        refine ⟨⟨r.1 - (i.1 + 1), by have := r.2; omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega)
      (fun _ _ ↦ rfl)
  have hmem_iff : ∀ v : TreeLeaf h n,
      (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ greedyCovering v ↔
        (leafSplit v).1 = preTarget ∧
          ((ji.1 < (leafSplit v).2.1.1 ∧
              ¬ ∀ s : Fin h, i.1 ≤ s.1 → (v s).1 + 1 = n s) ∨
            ((leafSplit v).2.1 = ji ∧ ji.1 + 1 < n i ∧
              ∀ s : Fin h, i.1 + 1 ≤ s.1 → (v s).1 + 1 = n s)) := by
    intro v
    rcases greedyCovering_eq_explicit hn v with ⟨hLast, hCov⟩ | ⟨hNotLast, hCov⟩
    · rw [hCov, Finset.mem_singleton]
      constructor
      · intro hEq
        have := congrArg (fun u : TreeNode h n ↦ u.1.1) hEq
        simp [rootNode_def] at this
      · rintro ⟨_, ⟨_, hnot⟩ | ⟨hvi, hji_lt, _⟩⟩
        · exact absurd (fun s _ ↦ hLast s) hnot
        · have hvi_val : (v i).1 = ji.1 := congrArg Fin.val hvi
          have hLast_i := hLast i
          omega
    · rw [hCov]
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro (⟨r, hr⟩ | hEq)
        · split_ifs at hr with hrτ
          · rw [Finset.mem_image] at hr
            rcases hr with ⟨c, hc_mem, hEq⟩
            have hc_lt : c.1 < (v r).1 := (Finset.mem_filter.mp hc_mem).2
            have hr_eq : r = i := by
              have := congrArg (fun u : TreeNode h n ↦ u.1.1) hEq
              simp [extendPrefixNode_def] at this
              exact Fin.ext (by omega)
            subst hr_eq
            have hf_fun :
                Fin.snoc
                  (α := fun s : Fin (r.1 + 1) ↦
                    Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩))
                  (leafPrefix v r.1 (Nat.le_of_lt r.2)) c = f := by
              rw [extendPrefixNode_def, childNode_def] at hEq
              exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
            have hpre : (leafSplit v).1 = preTarget := by
              funext s
              have hs := congr_fun hf_fun s.castSucc
              simpa [leafPrefix_def, leafSplit, preTarget, Fin.snoc_castSucc] using hs
            have hc_ji : c = ji := by
              have hs := congr_fun hf_fun (Fin.last r.1)
              simpa [ji, Fin.snoc_last] using hs
            refine ⟨hpre, Or.inl ⟨?_, ?_⟩⟩
            · rw [← hc_ji]; exact hc_lt
            · intro hAll
              have hτ_lt := lastNonMaxIndex_lt v hNotLast
              have hτ_ge := hAll (lastNonMaxIndex v hNotLast) (Fin.le_def.mp hrτ)
              omega
          · exact False.elim (Finset.notMem_empty _ hr)
        · have hτ_eq : lastNonMaxIndex v hNotLast = i := by
            have := congrArg (fun u : TreeNode h n ↦ u.1.1) hEq
            simp [prefixPathNode_def, extendPrefixNode_def] at this
            exact Fin.ext (by omega)
          have hf_eq : prefixPathNode v i = ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ :=
            (congrArg (prefixPathNode v) hτ_eq).symm.trans hEq.symm
          have hf_fun :
              Fin.snoc
                (α := fun s : Fin (i.1 + 1) ↦
                  Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt i.2)⟩))
                (leafPrefix v i.1 (Nat.le_of_lt i.2)) (v i) = f := by
            rw [prefixPathNode_def, extendPrefixNode_def, childNode_def] at hf_eq
            exact eq_of_heq (Sigma.mk.inj_iff.mp hf_eq).2
          have hpre : (leafSplit v).1 = preTarget := by
            funext s
            have hs := congr_fun hf_fun s.castSucc
            simpa [leafPrefix_def, leafSplit, preTarget, Fin.snoc_castSucc] using hs
          have hvi : (leafSplit v).2.1 = ji := by
            have hs := congr_fun hf_fun (Fin.last i.1)
            simpa [leafSplit, ji, Fin.snoc_last] using hs
          refine ⟨hpre, Or.inr ⟨hvi, ?_, ?_⟩⟩
          · have hτ_lt := lastNonMaxIndex_lt v hNotLast
            rw [hτ_eq] at hτ_lt
            have hvi' : (v i).1 = ji.1 := congrArg Fin.val hvi
            omega
          · intro s hs
            have hlt : lastNonMaxIndex v hNotLast < s := by
              rw [hτ_eq]
              exact Fin.lt_def.mpr hs
            exact eq_of_gt_lastNonMaxIndex v hNotLast hlt
      · rintro ⟨hpre, ⟨hc_gt, hnot_suf⟩ | ⟨hvi, hji_lt, hsuf_max⟩⟩
        · have hi_le_τ : i ≤ lastNonMaxIndex v hNotLast := by
            by_contra hlt
            have hτ_lt : lastNonMaxIndex v hNotLast < i := lt_of_not_ge hlt
            apply hnot_suf
            intro s hs
            exact eq_of_gt_lastNonMaxIndex v hNotLast
              (Fin.lt_def.mpr (lt_of_lt_of_le (Fin.lt_def.mp hτ_lt) hs))
          left
          refine ⟨i, ?_⟩
          simp only [hi_le_τ, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          refine ⟨ji, hc_gt, ?_⟩
          ext
          · rfl
          · simp only [extendPrefixNode_def, childNode_def, heq_eq_eq]
            funext s
            refine Fin.lastCases ?_ ?_ s
            · simp [ji]
            · intro j; simpa [leafPrefix_def, preTarget, leafSplit] using congr_fun hpre j
        · have hτ_eq : lastNonMaxIndex v hNotLast = i := by
            refine le_antisymm ?_ ?_
            · by_contra hlt
              have hτ_gt : i < lastNonMaxIndex v hNotLast := lt_of_not_ge hlt
              have hτ_lt := lastNonMaxIndex_lt v hNotLast
              have hτ_max := hsuf_max (lastNonMaxIndex v hNotLast)
                (Nat.succ_le_of_lt (Fin.lt_def.mp hτ_gt))
              omega
            · by_contra hlt
              have hτ_lt : lastNonMaxIndex v hNotLast < i := lt_of_not_ge hlt
              have hi_max := eq_of_gt_lastNonMaxIndex v hNotLast hτ_lt
              have hvi' : (v i).1 = ji.1 := congrArg Fin.val hvi
              omega
          right
          rw [hτ_eq]
          ext
          · rfl
          · simp only [prefixPathNode_def, extendPrefixNode_def, childNode_def, heq_eq_eq]
            funext s
            refine Fin.lastCases ?_ ?_ s
            · simpa [ji, leafSplit] using hvi.symm
            · intro j; simpa [leafPrefix_def, preTarget, leafSplit] using (congr_fun hpre j).symm
  let maxSuf : Suf := fun s ↦ ⟨n ⟨i.1 + 1 + s.1, by omega⟩ - 1,
    Nat.sub_lt (hn _) zero_lt_one⟩
  have hmaxSuf_iff : ∀ v : TreeLeaf h n,
      (∀ s : Fin h, i.1 + 1 ≤ s.1 → (v s).1 + 1 = n s) ↔ (leafSplit v).2.2 = maxSuf := by
    intro v
    constructor
    · intro hAll
      funext s; ext
      have hs := hAll ⟨i.1 + 1 + s.1, by omega⟩ (Nat.le_add_right _ _)
      have hn_pos := hn ⟨i.1 + 1 + s.1, by omega⟩
      dsimp [leafSplit, maxSuf]; omega
    · intro hEq s hs
      have hval := congrArg (fun g : Suf ↦ (g ⟨s.1 - (i.1 + 1), by have := s.2; omega⟩).1) hEq
      dsimp [leafSplit, maxSuf] at hval
      have hidx : (⟨i.1 + 1 + (s.1 - (i.1 + 1)), by have := s.2; omega⟩ : Fin h) = s := by
        ext; dsimp; omega
      rw [hidx] at hval
      have hn_pos := hn s; omega
  let targetProd : Finset (Fin (n i) × Suf) :=
    if _ : ji.1 + 1 < n i then
      (((Finset.univ.filter fun c : Fin (n i) ↦ ji.1 < c.1) ×ˢ (Finset.univ : Finset Suf)) \
        {(⟨n i - 1, Nat.sub_lt (hn i) zero_lt_one⟩, maxSuf)}) ∪ {(ji, maxSuf)}
    else ∅
  have hbij_card :
      (Finset.univ.filter fun v : TreeLeaf h n ↦
        (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ greedyCovering v).card =
        targetProd.card := by
    refine Finset.card_bij
      (fun v _ ↦ ((leafSplit v).2.1, (leafSplit v).2.2))
      (fun v hv ↦ by
        rw [Finset.mem_filter] at hv
        obtain ⟨_, hcond⟩ := (hmem_iff v).mp hv.2
        rcases hcond with ⟨hc_gt, hnot_suf⟩ | ⟨hvi, hji_lt, hsuf_max⟩
        · have hji_lt : ji.1 + 1 < n i := by have := (leafSplit v).2.1.2; omega
          simp only [targetProd, hji_lt, ↓reduceDIte, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
            Finset.mem_singleton]
          left
          refine ⟨hc_gt, fun hEq ↦ hnot_suf fun s hs ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le hs with hsi | hs_gt
          · have hsi_fin : s = i := Fin.ext hsi.symm
            have hc_max := congrArg (fun p : Fin (n i) × Suf ↦ p.1.1) hEq
            dsimp [leafSplit] at hc_max
            rw [hsi_fin]
            have hn_pos := hn i; omega
          · exact ((hmaxSuf_iff v).mpr (congrArg Prod.snd hEq)) s (Nat.succ_le_of_lt hs_gt)
        · simp only [targetProd, hji_lt, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton]
          right
          exact Prod.ext hvi ((hmaxSuf_iff v).mp hsuf_max))
      (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
        have hpre₁ := ((hmem_iff v₁).mp (Finset.mem_filter.mp hv₁).2).1
        have hpre₂ := ((hmem_iff v₂).mp (Finset.mem_filter.mp hv₂).2).1
        apply leafSplit.injective
        exact Prod.ext (hpre₁.trans hpre₂.symm) hEq)
      (fun p hp ↦ by
        refine ⟨leafSplit.symm (preTarget, p.1, p.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff,
            leafSplit.apply_symm_apply, true_and]
          by_cases hji_lt : ji.1 + 1 < n i
          · simp only [targetProd, hji_lt, ↓reduceDIte, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
              Finset.mem_singleton] at hp
            rcases hp with ⟨hc_gt, hne⟩ | hEq
            · left
              refine ⟨hc_gt, fun hAll ↦ hne ?_⟩
              refine Prod.ext ?_ ?_
              · ext
                have hi_max := hAll i le_rfl
                have hvi_eq : (leafSplit.symm (preTarget, p.1, p.2)) i = p.1 :=
                  congrArg (fun q ↦ q.2.1) (leafSplit.apply_symm_apply (preTarget, p.1, p.2))
                rw [hvi_eq] at hi_max
                have hn_pos := hn i; dsimp; omega
              · have h2 : (leafSplit (leafSplit.symm (preTarget, p.1, p.2))).2.2 = p.2 :=
                  congrArg (fun q ↦ q.2.2) (leafSplit.apply_symm_apply (preTarget, p.1, p.2))
                rw [← h2]
                exact (hmaxSuf_iff _).mp fun s hs ↦ hAll s (by omega)
            · right
              refine ⟨congrArg Prod.fst hEq, hji_lt, ?_⟩
              have h2 : (leafSplit (leafSplit.symm (preTarget, p.1, p.2))).2.2 = maxSuf := by
                rw [leafSplit.apply_symm_apply]; exact congrArg Prod.snd hEq
              exact (hmaxSuf_iff _).mpr h2
          · simp [targetProd, hji_lt] at hp
        · simp [leafSplit.apply_symm_apply])
  rw [hbij_card]
  by_cases hji_lt : ji.1 + 1 < n i
  · simp only [targetProd, hji_lt, ↓reduceDIte]
    have hdisj :
        Disjoint
          (((Finset.univ.filter fun c : Fin (n i) ↦ ji.1 < c.1) ×ˢ (Finset.univ : Finset Suf)) \
            {(⟨n i - 1, Nat.sub_lt (hn i) zero_lt_one⟩, maxSuf)})
          {(ji, maxSuf)} := by
      rw [Finset.disjoint_singleton_right]
      simp
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    have hsub_mem :
        (⟨n i - 1, Nat.sub_lt (hn i) zero_lt_one⟩, maxSuf) ∈
          (Finset.univ.filter fun c : Fin (n i) ↦ ji.1 < c.1) ×ˢ (Finset.univ : Finset Suf) := by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      omega
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hsub_mem),
      Finset.card_singleton, Finset.card_product, Finset.card_univ, hSuf_card]
    have hc_card :
        (Finset.univ.filter fun c : Fin (n i) ↦ ji.1 < c.1).card = n i - 1 - ji.1 := by
      have hbij_c :
          (Finset.univ.filter fun c : Fin (n i) ↦ ji.1 < c.1).card =
            (Finset.range (n i - 1 - ji.1)).card := by
        refine Finset.card_bij
          (fun c _ ↦ c.1 - (ji.1 + 1))
          (fun c hc ↦ by
            have := (Finset.mem_filter.mp hc).2
            rw [Finset.mem_range]; have := c.2; omega)
          (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hc₁).2
            have h2 := (Finset.mem_filter.mp hc₂).2
            ext; omega)
          (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            refine ⟨⟨ji.1 + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega)
      rw [hbij_c, Finset.card_range]
    rw [hc_card]
    have hS_pos : 0 < subtreeLeafCount n (i.1 + 1) := subtreeLeafCount_pos hn (i.1 + 1)
    have hdiff_pos : 1 ≤ n i - 1 - ji.1 := by omega
    have hprod_pos : 1 ≤ (n i - 1 - ji.1) * subtreeLeafCount n (i.1 + 1) :=
      Nat.mul_pos hdiff_pos hS_pos
    exact Nat.sub_add_cancel hprod_pos
  · simp only [targetProd, hji_lt, ↓reduceDIte, Finset.card_empty]
    have hdiff0 : n i - 1 - ji.1 = 0 := by have := ji.2; omega
    rw [hdiff0, zero_mul]

/-- Exact expected squared $\ell_2$-error: for any level-uniform tree-based
mechanism $\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}$ with positive
branching factors $\prod_{r=0}^{h-1} n_r = K$, positive privacy budgets $\varepsilon_r > 0$,
and dataset $x \in [a, b)^N$,
$$E_2\bigl(\mathbf{F}^{\mathrm{tree}}_{\mathbf{n}, \boldsymbol{\varepsilon}}; \mathcal{D}\bigr) =
  \frac{4K}{N^2} \sum_{r=0}^{h-1} \frac{n_r - 1}{\varepsilon_r^2}.$$ -/
theorem sqL2Error_treeCDFMechanism {N K h : ℕ} {a b : ℝ} (hab : a < b)
    (n : Fin h → ℕ) (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (treeCDFMechanism a b h n hProd ε) (approxCDF a b K) x =
      4 * (K : ℝ) / (N : ℝ) ^ 2 * ∑ r : Fin h, ((n r : ℝ) - 1) / (ε r) ^ 2 := by
  classical
  have _ : IsProbabilityMeasure (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) :=
    isProbabilityMeasure_treeNonRootNoisyCounts a b hε x
  let e : TreeLeaf h n ≃ Fin K := leafEquiv.trans (finCongr hProd)
  let f : (NonRootNode h n → ℝ) → (Fin K → ℝ) :=
    treeCDFPostProcess (N := N) hProd ∘ extendRootCount (N := N)
  have hf : Measurable f :=
    (measurable_treeCDFPostProcess hProd).comp measurable_extendRootCount
  have hcoord_diff : ∀ (z : NonRootNode h n → ℝ) (v : TreeLeaf h n),
      f z (e v) - approxCDF a b K x (e v) =
        (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) / (N : ℝ) :=
    treeCDFPostProcess_sub_approxCDF hab hn hProd hx
  have hmeas_sum :
      AEStronglyMeasurable
        (fun y : Fin K → ℝ ↦ ∑ j : Fin K, (y j - approxCDF a b K x j) ^ 2)
        ((treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map f) :=
    (Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).sub measurable_const).pow_const 2).aestronglyMeasurable
  have hint_leaf : ∀ v : TreeLeaf h n,
      Integrable (fun z : NonRootNode h n → ℝ ↦
        (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) ^ 2)
        (treeNonRootNoisyCounts (N := N) (n := n) a b ε x) := by
    intro v
    have hexp :
        (fun z : NonRootNode h n → ℝ ↦
          (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) ^ 2) =
          fun z ↦ ∑ u₁ ∈ nonRootCovering v, ∑ u₂ ∈ nonRootCovering v,
            (z u₁ - nodeCount a b u₁.1 x) * (z u₂ - nodeCount a b u₂.1 x) := by
      funext z
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hexp]
    exact integrable_finsetSum _ fun u₁ _ ↦
      integrable_finsetSum _ fun u₂ _ ↦ integrable_mul_sub_treeNonRootNoisyCounts a b hε x u₁ u₂
  have hstep1 :
      sqL2Error (treeCDFMechanism a b h n hProd ε) (approxCDF a b K) x =
        (1 / (N : ℝ) ^ 2) *
          ∑ v : TreeLeaf h n, ∑ u ∈ nonRootCovering v, 8 / (ε (nonRootLevel u)) ^ 2 := by
    rw [sqL2Error_def, treeCDFMechanism_def, treeNoisyCounts_def,
      Measure.map_map (measurable_treeCDFPostProcess hProd) measurable_extendRootCount]
    change ∫ y, ∑ j : Fin K, (y j - approxCDF a b K x j) ^ 2
      ∂((treeNonRootNoisyCounts (N := N) (n := n) a b ε x).map f) = _
    rw [integral_map hf.aemeasurable hmeas_sum]
    have hreidx :
        (fun z : NonRootNode h n → ℝ ↦ ∑ j : Fin K, (f z j - approxCDF a b K x j) ^ 2) =
          fun z ↦ (1 / (N : ℝ) ^ 2) *
            ∑ v : TreeLeaf h n, (∑ u ∈ nonRootCovering v, (z u - nodeCount a b u.1 x)) ^ 2 := by
      funext z
      rw [← Equiv.sum_comp e]
      simp_rw [hcoord_diff z, div_pow, ← Finset.sum_div]
      ring
    rw [hreidx, integral_const_mul, integral_finsetSum _ fun v _ ↦ hint_leaf v]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact integral_sq_sum_nonRootCovering a b hε x v
  have hswap :
      (∑ v : TreeLeaf h n, ∑ u ∈ nonRootCovering v, 8 / (ε (nonRootLevel u)) ^ 2) =
        ∑ u : NonRootNode h n,
          ((Finset.univ.filter fun v : TreeLeaf h n ↦ u.1 ∈ greedyCovering v).card : ℝ) *
            (8 / (ε (nonRootLevel u)) ^ 2) := by
    have hinner : ∀ v : TreeLeaf h n,
        (∑ u ∈ nonRootCovering v, 8 / (ε (nonRootLevel u)) ^ 2) =
          ∑ u : NonRootNode h n,
            (if u.1 ∈ greedyCovering v then (1 : ℝ) else 0) * (8 / (ε (nonRootLevel u)) ^ 2) := by
      intro v
      have hcov_eq : nonRootCovering v =
          Finset.univ.filter (fun u : NonRootNode h n ↦ u.1 ∈ greedyCovering v) := by
        ext u; simp [mem_nonRootCovering_iff]
      rw [hcov_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_mul]
    simp [Finset.sum_boole]
  have hlevel_sum :
      (∑ u : NonRootNode h n,
        ((Finset.univ.filter fun v : TreeLeaf h n ↦ u.1 ∈ greedyCovering v).card : ℝ) *
          (8 / (ε (nonRootLevel u)) ^ 2)) =
        4 * (K : ℝ) * ∑ r : Fin h, ((n r : ℝ) - 1) / (ε r) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := nonRootLevel) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let PrefixType := ∀ s : Fin r.1, Fin (n ⟨s.1, lt_trans s.2 r.2⟩)
    let snocNode (p : PrefixType × Fin (n r)) :
        ∀ s : Fin (r.1 + 1), Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩) :=
      Fin.snoc (α := fun s : Fin (r.1 + 1) ↦
        Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩)) p.1 p.2
    have hsum_level :
        (∑ u ∈ Finset.univ.filter (fun u : NonRootNode h n ↦ nonRootLevel u = r),
          ((Finset.univ.filter fun v : TreeLeaf h n ↦ u.1 ∈ greedyCovering v).card : ℝ) *
            (8 / (ε (nonRootLevel u)) ^ 2)) =
          ∑ p : PrefixType × Fin (n r),
            ((n r - 1 - p.2.1 : ℕ) : ℝ) * (subtreeLeafCount n (r.1 + 1) : ℝ) *
              (8 / (ε r) ^ 2) := by
      symm
      refine Finset.sum_bij
        (fun (p : PrefixType × Fin (n r)) _ ↦
          (⟨⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, snocNode p⟩, by simp⟩ : NonRootNode h n))
        (fun p _ ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext; simp [nonRootLevel_def])
        (fun p₁ _ p₂ _ hEq ↦ by
          have hf_eq : snocNode p₁ = snocNode p₂ := by
            have h1 :
                (⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, snocNode p₁⟩ : TreeNode h n) =
                  ⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, snocNode p₂⟩ :=
              Subtype.ext_iff.mp hEq
            exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          refine Prod.ext (funext fun s ↦ ?_) ?_
          · have hs := congr_fun hf_eq s.castSucc
            simpa only [snocNode, Fin.snoc_castSucc] using hs
          · have hl := congr_fun hf_eq (Fin.last r.1)
            simpa only [snocNode, Fin.snoc_last] using hl)
        (fun u hu ↦ by
          rcases u with ⟨⟨lvl, f⟩, hu_ne⟩
          have hr_val : lvl.1 - 1 = r.1 :=
            congrArg Fin.val ((nonRootLevel_def ⟨⟨lvl, f⟩, hu_ne⟩).symm.trans
              (Finset.mem_filter.mp hu).2)
          have hu0 : lvl.1 ≠ 0 := hu_ne
          have hlvl : lvl.1 = r.1 + 1 := by omega
          have hlvl_fin : lvl = ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := Fin.ext hlvl
          subst hlvl_fin
          refine ⟨(fun s ↦ f s.castSucc, f (Fin.last r.1)), Finset.mem_univ _, ?_⟩
          ext
          · rfl
          · simp only [snocNode, heq_eq_eq]
            funext s
            refine Fin.lastCases ?_ ?_ s
            · simp
            · intro j; simp)
        (fun p _ ↦ by
          have hrl : nonRootLevel
              (⟨⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, snocNode p⟩, by simp⟩ :
                NonRootNode h n) = r := by
            ext; simp [nonRootLevel_def]
          rw [hrl]
          have hcard := card_leaf_mem_greedyCovering hn r (snocNode p)
          change _ = ((Finset.univ.filter fun v : TreeLeaf h n ↦
            (⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, snocNode p⟩ : TreeNode h n) ∈
              greedyCovering v).card : ℝ) * (8 / (ε r) ^ 2)
          rw [hcard]
          simp only [snocNode, Fin.snoc_last, Nat.cast_mul])
    rw [hsum_level, Fintype.sum_prod_type]
    have htri :
        (∑ c : Fin (n r), ((n r - 1 - c.1 : ℕ) : ℝ)) =
          ((n r : ℝ) - 1) * (n r : ℝ) / 2 := by
      have hnat : 2 * ∑ c : Fin (n r), (n r - 1 - c.1) = (n r - 1) * n r := by
        have hrev :
            (∑ c : Fin (n r), (n r - 1 - c.1)) = ∑ k ∈ Finset.range (n r), k := by
          refine Finset.sum_bij
            (fun c _ ↦ n r - 1 - c.1)
            (fun c _ ↦ by rw [Finset.mem_range]; have := c.2; omega)
            (fun c₁ _ c₂ _ hEq ↦ by
              have := c₁.2; have := c₂.2; ext; omega)
            (fun k hk ↦ by
              rw [Finset.mem_range] at hk
              refine ⟨⟨n r - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hrev, Nat.mul_comm 2, Finset.sum_range_id_mul_two, Nat.mul_comm]
      have hreal : (2 : ℝ) * ∑ c : Fin (n r), ((n r - 1 - c.1 : ℕ) : ℝ) =
          (((n r - 1) * n r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (hn r), Nat.cast_one] at hreal
      linarith
    have hpull :
        (∑ x : PrefixType,
          ∑ c : Fin (n r),
            ((n r - 1 - c.1 : ℕ) : ℝ) * (subtreeLeafCount n (r.1 + 1) : ℝ) * (8 / (ε r) ^ 2)) =
          (((∏ s : Fin r.1, n ⟨s.1, lt_trans s.2 r.2⟩) : ℕ) : ℝ) *
            (((n r : ℝ) - 1) * (n r : ℝ) / 2) * (subtreeLeafCount n (r.1 + 1) : ℝ) *
            (8 / (ε r) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      simp_rw [Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.sum_mul, ← mul_assoc, htri]
    rw [hpull]
    have hnat_prod :
        (∏ s : Fin r.1, n ⟨s.1, lt_trans s.2 r.2⟩) * n r * subtreeLeafCount n (r.1 + 1) = K := by
      have h1 : levelProd n (r.1 + 1) (Nat.succ_le_of_lt r.2) =
          (∏ s : Fin r.1, n ⟨s.1, lt_trans s.2 r.2⟩) * n r := by
        rw [levelProd_succ n r.1 (Nat.succ_le_of_lt r.2), levelProd_def]
      rw [← h1, levelProd_mul_subtreeLeafCount n (r.1 + 1) _, hProd]
    have hprod_all :
        (((∏ s : Fin r.1, n ⟨s.1, lt_trans s.2 r.2⟩) : ℕ) : ℝ) * (n r : ℝ) *
          (subtreeLeafCount n (r.1 + 1) : ℝ) = (K : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat_prod
      simpa only [Nat.cast_mul] using this
    calc
      (((∏ s : Fin r.1, n ⟨s.1, lt_trans s.2 r.2⟩) : ℕ) : ℝ) *
          (((n r : ℝ) - 1) * (n r : ℝ) / 2) * (subtreeLeafCount n (r.1 + 1) : ℝ) *
          (8 / (ε r) ^ 2)
          = 4 * ((((∏ s : Fin r.1, n ⟨s.1, lt_trans s.2 r.2⟩) : ℕ) : ℝ) * (n r : ℝ) *
              (subtreeLeafCount n (r.1 + 1) : ℝ)) * (((n r : ℝ) - 1) / (ε r) ^ 2) := by
            ring
      _ = 4 * (K : ℝ) * (((n r : ℝ) - 1) / (ε r) ^ 2) := by
            rw [hprod_all]
  rw [hstep1, hswap, hlevel_sum]
  ring

/-- Closed-form squared $\ell_2$-error objective:
$\frac{4K}{N^2} \sum_{r=0}^{h-1} \frac{n_r - 1}{\varepsilon_r^2}$. -/
noncomputable def treeSqL2Formula (K N : ℝ) {h : ℕ} (n ε : Fin h → ℝ) : ℝ :=
  4 * K / N ^ 2 * ∑ r : Fin h, (n r - 1) / (ε r) ^ 2

/-- Unfolding formula for `treeSqL2Formula`. -/
lemma treeSqL2Formula_def (K N : ℝ) {h : ℕ} (n ε : Fin h → ℝ) :
    treeSqL2Formula K N n ε = 4 * K / N ^ 2 * ∑ r : Fin h, (n r - 1) / (ε r) ^ 2 := rfl

/-- Applied characterization of `treeSqL2Formula`. -/
@[simp] lemma treeSqL2Formula_apply (K N : ℝ) {h : ℕ} (n ε : Fin h → ℝ) :
    treeSqL2Formula K N n ε = 4 * K / N ^ 2 * ∑ r : Fin h, (n r - 1) / (ε r) ^ 2 := rfl

/-- User-level differential privacy invariance remark (`l2-opt.tex:109-111`): if each of $N$
users contributes $L \neq 0$ samples (total sample size $NL$) and the level privacy budgets are
rescaled to $\varepsilon_r / L$ to preserve user-level $\varepsilon$-DP, the squared
$\ell_2$-error formula `treeSqL2Formula` is unchanged. -/
theorem treeSqL2Formula_userLevel_invariant (K N L : ℝ) (hL : L ≠ 0) {h : ℕ}
    (n ε : Fin h → ℝ) :
    treeSqL2Formula K (N * L) n (fun r ↦ ε r / L) = treeSqL2Formula K N n ε := by
  simp only [treeSqL2Formula_def]
  have hsum :
      (∑ r : Fin h, (n r - 1) / (ε r / L) ^ 2) =
        L ^ 2 * ∑ r : Fin h, (n r - 1) / (ε r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    field_simp [hL]
  rw [hsum]
  field_simp [hL]

end TreeError

end Papers.arxiv_2409_18573
