module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Bart De Schutter,
   "Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems",
   arXiv:2404.07746v1, https://arxiv.org/abs/2404.07746. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07746.ProblemSetup
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Out-of-Sample Guarantees and Numerical Example (`arXiv:2404.07746v1`, Sections IV–V)

Formalizes the tightened chance-constrained feasible input set, out-of-sample feasibility
guarantee, cost perturbation bound, reduced-scenario optimal value over-approximation, $\ell_1$ and
$\ell_2$ clustering-loss performance bounds, and numerical example system instantiation from
Sections IV and V of Cordiano and De Schutter (`arXiv:2404.07746v1`, `root.tex:310-431`).

## Main declarations

- `Papers.arxiv_2404_07746.tightenedFeasibleInputSet` and
  `Papers.arxiv_2404_07746.reducedOptimalCost`: Pontryagin-tightened chance-constrained input
  set $\tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}})$ (Eq. (20), `root.tex:321`) and reduced
  optimal value $\tilde{J}^\star(x_0, \tilde{\mathbb{P}})$ (Eq. (26), `root.tex:354`).
- `Papers.arxiv_2404_07746.tightenedFeasibleInputSet_subset_feasibleInputSet` and
  `Papers.arxiv_2404_07746.isWeightedJCCFeasible_of_mem_tightenedFeasibleInputSet`: out-of-sample
  chance-constraint feasibility guarantee $\tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}}) \subseteq
  \mathcal{F}(x_0, \mathbb{P})$ (Theorem 1, `root.tex:318-324`).
- `Papers.arxiv_2404_07746.abs_liftedCost_sub_le` and
  `Papers.arxiv_2404_07746.reduced_optimalCost_add_correction_ge`: objective perturbation bound
  and optimal cost over-approximation $J^\star(x_0, \mathbb{P}) \le
  \tilde{J}^\star(x_0, \tilde{\mathbb{P}}) + \bar{c}$ (Theorem 2, `root.tex:361-370`).
- `Papers.arxiv_2404_07746.partitionL1Loss`, `Papers.arxiv_2404_07746.partitionL2SqLoss`,
  `Papers.arxiv_2404_07746.optimalCost_sub_reduced_le_l1_loss`, and
  `Papers.arxiv_2404_07746.optimalCost_sub_reduced_sq_le_l2_loss`: $\ell_1$ and Cauchy–Schwarz
  $\ell_2$ suboptimality bounds (Remark 3, Eq. (36), `root.tex:392-400`).
- `Papers.arxiv_2404_07746.joint_out_of_sample_guarantee`: combined feasibility and cost
  over-approximation guarantee (Eq. (39), `root.tex:403`).
- `Papers.arxiv_2404_07746.exampleSystemA`, `Papers.arxiv_2404_07746.exampleSystemB`,
  `Papers.arxiv_2404_07746.exists_nondegenerate_oos_instance`,
  `Papers.arxiv_2404_07746.lemma1a_literal_formula_suboptimal`, and
  `Papers.arxiv_2404_07746.remark3_l2_small_residual_counterexample`: numerical example dynamics
  (Eq. (40), `root.tex:414-416`), non-vacuity witness, and formalization note counterexamples.

## Source correspondence

- Section IV-A (`Adaption of the constraint set`, `root.tex:315-348`): tightened feasible set
  Eq. (20) (`root.tex:321`) and out-of-sample feasibility theorem (Theorem 1, `root.tex:318-324`).
- Section IV-B (`Adaption of the cost function`, `root.tex:350-408`): optimal values
  Eqs. (25)–(26) (`root.tex:352-355`), cost over-approximation theorem (Theorem 2,
  `root.tex:361-370`), clustering-loss suboptimality bound (Remark 3, Eq. (36), `root.tex:392-400`),
  and joint over-approximating problem Eq. (39) (`root.tex:403`).
- Section V (`Numerical example`, `root.tex:412-431`): system matrices $A, B$ in Eq. (40)
  (`root.tex:414-416`).

## Formalization Notes

1. In Lemma 1(a) (`root.tex:292`), for uniform weights $p^{(h)} = 1 / M$, the cluster center
   update is written as $\tilde{\eta}^{(j)} = \sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \eta^{(h)} /
   |\mathcal{C}^{(j)}|$, which divides by $M \cdot |\mathcal{C}^{(j)}|$ instead of normalizing by
   the cluster mass $\tilde{p}^{(j)} = \sum_{h \in \mathcal{C}^{(j)}} p^{(h)} =
   |\mathcal{C}^{(j)}| / M$; witnessed by `lemma1a_literal_formula_suboptimal`.
2. In Remark 3 (Eq. (36), `root.tex:394-398`), the upper bound
   $\|\mathbf{\Gamma}\|_1 \sum_{j, h} p^{(h)} \|\eta^{(h)}_t - \tilde{\eta}^{(j)}_t\|_1 \le
   \|\mathbf{\Gamma}\|_1 \mathcal{L}(\tilde{\mathcal{S}})$ holds for the $\ell_1$ clustering loss
   ($l = 1$), whereas for the squared $\ell_2$ loss ($l = 2$) residuals with $|\delta| < 1$ satisfy
   $|\delta| > \delta^2$ (`remark3_l2_small_residual_counterexample`); the corrected $\ell_2$ bound
   requires the Cauchy–Schwarz factor $\sqrt{n N \cdot \mathcal{L}_2(\tilde{\mathcal{S}})}$
   (`optimalCost_sub_reduced_sq_le_l2_loss`).
-/

public section

namespace Papers.arxiv_2404_07746

/-! ### 1. Tightened feasible input set and reduced optimal cost -/

section TightenedProblem

/-- Tightened chance-constrained feasible input set $\tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}})$
obtained by tightening the lifted state constraint set $\mathcal{X}_N$ by cluster error sets
$\mathcal{E}^{(j)}$ (Eq. (20), `root.tex:321`). -/
def tightenedFeasibleInputSet {n m N M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p_tilde : Fin M_tilde → ℝ) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) : Set (Fin N × Fin m → ℝ) :=
  {uVec : Fin N × Fin m → ℝ |
    uVec ∈ U_N ∧
      1 - ε ≤ ∑ j : Fin M_tilde,
        p_tilde j * Set.indicator (pontryaginDiff X_N (E j)) (fun _ ↦ (1 : ℝ))
          (predictedHorizonState A B x₀ uVec (eta_tilde j))}

/-- Definitional unfolding for `tightenedFeasibleInputSet`. -/
theorem tightenedFeasibleInputSet_def {n m N M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p_tilde : Fin M_tilde → ℝ) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) :
    tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀ =
      {uVec : Fin N × Fin m → ℝ |
        uVec ∈ U_N ∧
          1 - ε ≤ ∑ j : Fin M_tilde,
            p_tilde j * Set.indicator (pontryaginDiff X_N (E j)) (fun _ ↦ (1 : ℝ))
              (predictedHorizonState A B x₀ uVec (eta_tilde j))} := by rfl

@[simp]
lemma mem_tightenedFeasibleInputSet_iff {n m N M_tilde : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X_N : Set (Fin N × Fin n → ℝ)} {U_N : Set (Fin N × Fin m → ℝ)}
    {p_tilde : Fin M_tilde → ℝ} {eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)}
    {E : Fin M_tilde → Set (Fin N × Fin n → ℝ)}
    {ε : ℝ} {x₀ : Fin n → ℝ} {uVec : Fin N × Fin m → ℝ} :
    uVec ∈ tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀ ↔
      uVec ∈ U_N ∧
        1 - ε ≤ ∑ j : Fin M_tilde,
          p_tilde j * Set.indicator (pontryaginDiff X_N (E j)) (fun _ ↦ (1 : ℝ))
            (predictedHorizonState A B x₀ uVec (eta_tilde j)) := Iff.rfl

/-- Reduced optimal cost $\tilde{J}^\star(x_0, \tilde{\mathbb{P}}) =
\inf_{\mathbf{u} \in \tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}})} J(x_0, \mathbf{u},
\tilde{\mathbb{P}})$ (Eq. (26), `root.tex:354`). -/
noncomputable def reducedOptimalCost {n m N M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p_tilde : Fin M_tilde → ℝ) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) : ℝ :=
  sInf (liftedCost A B p_tilde eta_tilde x₀ ''
    tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀)

/-- Definitional unfolding for `reducedOptimalCost`. -/
theorem reducedOptimalCost_def {n m N M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p_tilde : Fin M_tilde → ℝ) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) :
    reducedOptimalCost A B X_N U_N p_tilde eta_tilde E ε x₀ =
      sInf (liftedCost A B p_tilde eta_tilde x₀ ''
        tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀) := by rfl

end TightenedProblem

/-! ### 2. Out-of-sample chance-constraint feasibility guarantee -/

section FeasibilityGuarantee

/-- **Out-of-sample chance-constraint feasibility guarantee**: if every
cluster disturbance deviation $\mathbf{\Gamma}(\boldsymbol{\eta}^{(h)} -
\tilde{\boldsymbol{\eta}}^{(j)})$ for $h \in \mathcal{C}^{(j)}$ lies in $\mathcal{E}^{(j)}$ and
the clusters are pairwise disjoint with weights $\tilde{p}^{(j)} = \sum_{h \in \mathcal{C}^{(j)}}
p^{(h)}$, then $\tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}}) \subseteq
\mathcal{F}(x_0, \mathbb{P})$. -/
theorem tightenedFeasibleInputSet_subset_feasibleInputSet {n m N M M_tilde : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X_N : Set (Fin N × Fin n → ℝ)} {U_N : Set (Fin N × Fin m → ℝ)}
    {p : Fin M → ℝ} (hp : ∀ h : Fin M, 0 ≤ p h)
    {eta : Fin M → (Fin N × Fin n → ℝ)}
    {C : Fin M_tilde → Finset (Fin M)}
    (hDisj : Pairwise (fun j₁ j₂ : Fin M_tilde ↦ Disjoint (C j₁) (C j₂)))
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    {eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)}
    {E : Fin M_tilde → Set (Fin N × Fin n → ℝ)}
    (hErr : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) ∈ E j)
    {ε : ℝ} {x₀ : Fin n → ℝ} :
    tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀ ⊆
      feasibleInputSet A B X_N U_N p eta ε x₀ := by
  intro uVec hu
  rw [mem_tightenedFeasibleInputSet_iff] at hu
  rw [mem_feasibleInputSet_iff]
  refine ⟨hu.1, ?_⟩
  have hStep : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Set.indicator (pontryaginDiff X_N (E j)) (fun _ ↦ (1 : ℝ))
        (predictedHorizonState A B x₀ uVec (eta_tilde j)) ≤
      Set.indicator X_N (fun _ ↦ (1 : ℝ))
        (predictedHorizonState A B x₀ uVec (eta h)) := by
    intro j h hj
    by_cases hxj : predictedHorizonState A B x₀ uVec (eta_tilde j) ∈ pontryaginDiff X_N (E j)
    · have hxh : predictedHorizonState A B x₀ uVec (eta h) ∈ X_N := by
        have heq : predictedHorizonState A B x₀ uVec (eta h) =
            predictedHorizonState A B x₀ uVec (eta_tilde j) +
              Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) := by
          rw [← predictedHorizonState_sub A B x₀ uVec (eta h) (eta_tilde j), add_sub_cancel]
        rw [heq]
        exact add_mem_of_mem_pontryaginDiff hxj (hErr j h hj)
      simp [Set.indicator_of_mem hxj, Set.indicator_of_mem hxh]
    · simp only [Set.indicator_of_notMem hxj]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hCluster : ∀ j : Fin M_tilde,
      p_tilde j * Set.indicator (pontryaginDiff X_N (E j)) (fun _ ↦ (1 : ℝ))
        (predictedHorizonState A B x₀ uVec (eta_tilde j)) ≤
      ∑ h ∈ C j, p h * Set.indicator X_N (fun _ ↦ (1 : ℝ))
        (predictedHorizonState A B x₀ uVec (eta h)) := by
    intro j
    rw [hp_tilde j, Optimization.groupWeight_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun h hj ↦ mul_le_mul_of_nonneg_left (hStep j h hj) (hp h)
  have hDisj' : (↑(Finset.univ : Finset (Fin M_tilde)) : Set (Fin M_tilde)).PairwiseDisjoint C :=
    fun _ _ _ _ hne ↦ hDisj hne
  calc
    1 - ε ≤ ∑ j : Fin M_tilde,
        p_tilde j * Set.indicator (pontryaginDiff X_N (E j)) (fun _ ↦ (1 : ℝ))
          (predictedHorizonState A B x₀ uVec (eta_tilde j)) := hu.2
    _ ≤ ∑ j : Fin M_tilde, ∑ h ∈ C j,
        p h * Set.indicator X_N (fun _ ↦ (1 : ℝ))
          (predictedHorizonState A B x₀ uVec (eta h)) :=
      Finset.sum_le_sum fun j _ ↦ hCluster j
    _ = ∑ h ∈ Finset.univ.disjiUnion C hDisj',
        p h * Set.indicator X_N (fun _ ↦ (1 : ℝ))
          (predictedHorizonState A B x₀ uVec (eta h)) := by
      rw [← Finset.sum_disjiUnion Finset.univ C hDisj']
    _ ≤ ∑ h : Fin M,
        p h * Set.indicator X_N (fun _ ↦ (1 : ℝ))
          (predictedHorizonState A B x₀ uVec (eta h)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun h _ _ ↦ ?_
      exact mul_nonneg (hp h) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- Direct bridge from membership in `tightenedFeasibleInputSet` to the canonical `PaperLib`
joint chance-constrained feasibility predicate `ChanceConstrained.IsWeightedJCCFeasible` for the
original scenario set. -/
theorem isWeightedJCCFeasible_of_mem_tightenedFeasibleInputSet {n m N M M_tilde : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X_N : Set (Fin N × Fin n → ℝ)} {U_N : Set (Fin N × Fin m → ℝ)}
    {p : Fin M → ℝ} (hp : ∀ h : Fin M, 0 ≤ p h)
    {eta : Fin M → (Fin N × Fin n → ℝ)}
    {C : Fin M_tilde → Finset (Fin M)}
    (hDisj : Pairwise (fun j₁ j₂ : Fin M_tilde ↦ Disjoint (C j₁) (C j₂)))
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    {eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)}
    {E : Fin M_tilde → Set (Fin N × Fin n → ℝ)}
    (hErr : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) ∈ E j)
    {ε : ℝ} {x₀ : Fin n → ℝ} {uVec : Fin N × Fin m → ℝ}
    (hu : uVec ∈ tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀) :
    ChanceConstrained.IsWeightedJCCFeasible U_N
      (fun h : Fin M ↦ {u | predictedHorizonState A B x₀ u (eta h) ∈ X_N}) p ε uVec :=
  (mem_feasibleInputSet_iff_isWeightedJCCFeasible).mp
    (tightenedFeasibleInputSet_subset_feasibleInputSet hp hDisj hp_tilde hErr hu)

end FeasibilityGuarantee

/-! ### 3. Cost perturbation bound, cost over-approximation, and clustering-loss bounds -/

section CostGuarantee

/-- **Cost perturbation bound** (Eqs. (32)–(35), `root.tex:380-386`): for any control
sequence $\mathbf{u}$, the discrepancy between the full-scenario objective $J(x_0, \mathbf{u},
\mathbb{P})$ and reduced-scenario objective $J(x_0, \mathbf{u}, \tilde{\mathbb{P}})$ is bounded by
$\sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}} p^{(h)}
\|\mathbf{\Gamma}(\boldsymbol{\eta}^{(h)} - \tilde{\boldsymbol{\eta}}^{(j)})\|_1$. -/
theorem abs_liftedCost_sub_le {n m N M M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {p : Fin M → ℝ} (hp : ∀ h : Fin M, 0 ≤ p h)
    (eta : Fin M → (Fin N × Fin n → ℝ))
    {C : Fin M_tilde → Finset (Fin M)}
    (hPart : Optimization.IsScenarioPartition C)
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uVec : Fin N × Fin m → ℝ) :
    |liftedCost A B p eta x₀ uVec - liftedCost A B p_tilde eta_tilde x₀ uVec| ≤
      ∑ j : Fin M_tilde, ∑ h ∈ C j,
        p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j)) := by
  have hDiff :
      liftedCost A B p eta x₀ uVec - liftedCost A B p_tilde eta_tilde x₀ uVec =
        ∑ j : Fin M_tilde, ∑ h ∈ C j,
          p h * (l1Norm (predictedHorizonState A B x₀ uVec (eta h)) -
            l1Norm (predictedHorizonState A B x₀ uVec (eta_tilde j))) := by
    rw [liftedCost_def, liftedCost_def, ← hPart.sum_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hp_tilde j, Optimization.groupWeight_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hDiff]
  calc
    |∑ j : Fin M_tilde, ∑ h ∈ C j,
        p h * (l1Norm (predictedHorizonState A B x₀ uVec (eta h)) -
          l1Norm (predictedHorizonState A B x₀ uVec (eta_tilde j)))|
      ≤ ∑ j : Fin M_tilde, |∑ h ∈ C j,
          p h * (l1Norm (predictedHorizonState A B x₀ uVec (eta h)) -
            l1Norm (predictedHorizonState A B x₀ uVec (eta_tilde j)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M_tilde, ∑ h ∈ C j,
          |p h * (l1Norm (predictedHorizonState A B x₀ uVec (eta h)) -
            l1Norm (predictedHorizonState A B x₀ uVec (eta_tilde j)))| :=
      Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M_tilde, ∑ h ∈ C j,
          p h * |l1Norm (predictedHorizonState A B x₀ uVec (eta h)) -
            l1Norm (predictedHorizonState A B x₀ uVec (eta_tilde j))| := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hp h)]
    _ ≤ ∑ j : Fin M_tilde, ∑ h ∈ C j,
          p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j)) := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hp h)
      rw [← predictedHorizonState_sub A B x₀ uVec (eta h) (eta_tilde j)]
      exact abs_l1Norm_sub_le _ _

/-- **Out-of-sample cost over-approximation guarantee** (Theorem 2, Eq. (27),
`root.tex:361-370`): under the cluster error containment hypotheses, if
$\tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}})$ is nonempty and $\bar{c}$ dominates the expected
disturbance deviation cost, then $J^\star(x_0, \mathbb{P}) \le
\tilde{J}^\star(x_0, \tilde{\mathbb{P}}) + \bar{c}$. -/
theorem reduced_optimalCost_add_correction_ge {n m N M M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    {p : Fin M → ℝ} (hp : ∀ h : Fin M, 0 ≤ p h)
    (eta : Fin M → (Fin N × Fin n → ℝ))
    {C : Fin M_tilde → Finset (Fin M)}
    (hPart : Optimization.IsScenarioPartition C)
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (hErr : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) ∈ E j)
    (ε : ℝ) (x₀ : Fin n → ℝ)
    (hne : (tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀).Nonempty)
    {c_bar : ℝ}
    (hc_bar : (∑ j : Fin M_tilde, ∑ h ∈ C j,
      p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j))) ≤ c_bar) :
    optimalCost A B X_N U_N p eta ε x₀ ≤
      reducedOptimalCost A B X_N U_N p_tilde eta_tilde E ε x₀ + c_bar := by
  have hDisj : Pairwise (fun j₁ j₂ : Fin M_tilde ↦ Disjoint (C j₁) (C j₂)) :=
    fun _ _ hne_j ↦ hPart.disjoint hne_j
  rw [reducedOptimalCost_def, ← sub_le_iff_le_add]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨uVec, hu, rfl⟩
  have hu' : uVec ∈ feasibleInputSet A B X_N U_N p eta ε x₀ :=
    tightenedFeasibleInputSet_subset_feasibleInputSet hp hDisj hp_tilde hErr hu
  have hopt : optimalCost A B X_N U_N p eta ε x₀ ≤ liftedCost A B p eta x₀ uVec :=
    optimalCost_le_of_mem A B X_N U_N hp eta ε x₀ hu'
  have habs := abs_liftedCost_sub_le A B hp eta hPart hp_tilde eta_tilde x₀ uVec
  have hdiff : liftedCost A B p eta x₀ uVec - liftedCost A B p_tilde eta_tilde x₀ uVec ≤ c_bar :=
    le_trans (abs_le.mp habs).2 hc_bar
  linarith

/-- Weighted $\ell_1$ scenario-reduction clustering loss
$\mathcal{L}_1(\tilde{\mathcal{S}}) = \sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}}
p^{(h)} \|\boldsymbol{\eta}^{(h)} - \tilde{\boldsymbol{\eta}}^{(j)}\|_1$ (Eq. (18) with $l = 1$
and Eq. (36), `root.tex:252,396`). -/
def partitionL1Loss {n N M M_tilde : ℕ}
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (C : Fin M_tilde → Finset (Fin M)) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)) : ℝ :=
  ∑ j : Fin M_tilde, ∑ h ∈ C j, p h * l1Norm (eta h - eta_tilde j)

/-- Definitional unfolding for `partitionL1Loss`. -/
theorem partitionL1Loss_def {n N M M_tilde : ℕ}
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (C : Fin M_tilde → Finset (Fin M)) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)) :
    partitionL1Loss p eta C eta_tilde =
      ∑ j : Fin M_tilde, ∑ h ∈ C j, p h * l1Norm (eta h - eta_tilde j) := by rfl

/-- Weighted squared $\ell_2$ scenario-reduction clustering loss
$\mathcal{L}_2(\tilde{\mathcal{S}}) = \sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}}
p^{(h)} \|\boldsymbol{\eta}^{(h)} - \tilde{\boldsymbol{\eta}}^{(j)}\|_2^2$
(Eq. (18) with $l = 2$, `root.tex:252`). -/
def partitionL2SqLoss {n N M M_tilde : ℕ}
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (C : Fin M_tilde → Finset (Fin M)) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)) : ℝ :=
  ∑ j : Fin M_tilde, ∑ h ∈ C j, p h * ∑ r : Fin N × Fin n, (eta h r - eta_tilde j r) ^ 2

/-- Definitional unfolding for `partitionL2SqLoss`. -/
theorem partitionL2SqLoss_def {n N M M_tilde : ℕ}
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (C : Fin M_tilde → Finset (Fin M)) (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ)) :
    partitionL2SqLoss p eta C eta_tilde =
      ∑ j : Fin M_tilde, ∑ h ∈ C j, p h * ∑ r : Fin N × Fin n, (eta h r - eta_tilde j r) ^ 2 := by
  rfl

/-- **Suboptimality bound via $\ell_1$ clustering loss** (Remark 3, Eq. (36) for $l = 1$,
`root.tex:394-398`): $J^\star(x_0, \mathbb{P}) - \tilde{J}^\star(x_0, \tilde{\mathbb{P}}) \le
\|\mathbf{\Gamma}\|_1 \, \mathcal{L}_1(\tilde{\mathcal{S}})$. -/
theorem optimalCost_sub_reduced_le_l1_loss {n m N M M_tilde : ℕ}
    (hn : 0 < n) (hN : 0 < N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    {p : Fin M → ℝ} (hp : ∀ h : Fin M, 0 ≤ p h)
    (eta : Fin M → (Fin N × Fin n → ℝ))
    {C : Fin M_tilde → Finset (Fin M)}
    (hPart : Optimization.IsScenarioPartition C)
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (hErr : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) ∈ E j)
    (ε : ℝ) (x₀ : Fin n → ℝ)
    (hne : (tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀).Nonempty) :
    optimalCost A B X_N U_N p eta ε x₀ -
        reducedOptimalCost A B X_N U_N p_tilde eta_tilde E ε x₀ ≤
      @matrixL1Norm _ _ _ _ ⟨⟨⟨0, hN⟩, ⟨0, hn⟩⟩⟩ (liftedDisturbanceMat A N) *
        partitionL1Loss p eta C eta_tilde := by
  have : Nonempty (Fin N × Fin n) := ⟨⟨⟨0, hN⟩, ⟨0, hn⟩⟩⟩
  have hc_bar :
      (∑ j : Fin M_tilde, ∑ h ∈ C j,
        p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j))) ≤
      matrixL1Norm (liftedDisturbanceMat A N) * partitionL1Loss p eta C eta_tilde := by
    rw [partitionL1Loss_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left
      (l1Norm_mulVec_le (liftedDisturbanceMat A N) (eta h - eta_tilde j)) (hp h)
    linarith
  have hmain := reduced_optimalCost_add_correction_ge A B X_N U_N hp eta hPart hp_tilde
    eta_tilde E hErr ε x₀ hne hc_bar
  linarith

/-- **Suboptimality bound via squared $\ell_2$ clustering loss** (Cauchy–Schwarz repair of
Remark 3, Eq. (36) for $l = 2$, `root.tex:394-398`): when $p$ is a probability weight vector,
$\max(0, J^\star(x_0, \mathbb{P}) - \tilde{J}^\star(x_0, \tilde{\mathbb{P}}))^2 \le
\|\mathbf{\Gamma}\|_1^2 \cdot (n N) \cdot \mathcal{L}_2(\tilde{\mathcal{S}})$. -/
theorem optimalCost_sub_reduced_sq_le_l2_loss {n m N M M_tilde : ℕ}
    (hn : 0 < n) (hN : 0 < N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    {p : Fin M → ℝ} (hp_prob : Optimization.IsProbWeights p)
    (eta : Fin M → (Fin N × Fin n → ℝ))
    {C : Fin M_tilde → Finset (Fin M)}
    (hPart : Optimization.IsScenarioPartition C)
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (hErr : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) ∈ E j)
    (ε : ℝ) (x₀ : Fin n → ℝ)
    (hne : (tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀).Nonempty) :
    (max 0 (optimalCost A B X_N U_N p eta ε x₀ -
        reducedOptimalCost A B X_N U_N p_tilde eta_tilde E ε x₀)) ^ 2 ≤
      (@matrixL1Norm _ _ _ _ ⟨⟨⟨0, hN⟩, ⟨0, hn⟩⟩⟩ (liftedDisturbanceMat A N)) ^ 2 *
        ((n * N : ℕ) : ℝ) * partitionL2SqLoss p eta C eta_tilde := by
  have : Nonempty (Fin N × Fin n) := ⟨⟨⟨0, hN⟩, ⟨0, hn⟩⟩⟩
  have hp : ∀ h : Fin M, 0 ≤ p h := hp_prob.nonneg
  have hL1_le := optimalCost_sub_reduced_le_l1_loss hn hN A B X_N U_N hp eta hPart hp_tilde
    eta_tilde E hErr ε x₀ hne
  have hL1_nonneg : 0 ≤ partitionL1Loss p eta C eta_tilde := by
    rw [partitionL1Loss_def]
    exact Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun h _ ↦ mul_nonneg (hp h) (l1Norm_nonneg _)
  have hB_nonneg :
      0 ≤ matrixL1Norm (liftedDisturbanceMat A N) * partitionL1Loss p eta C eta_tilde :=
    mul_nonneg (matrixL1Norm_nonneg _) hL1_nonneg
  have hmax_le :
      max 0 (optimalCost A B X_N U_N p eta ε x₀ -
        reducedOptimalCost A B X_N U_N p_tilde eta_tilde E ε x₀) ≤
      matrixL1Norm (liftedDisturbanceMat A N) * partitionL1Loss p eta C eta_tilde :=
    max_le hB_nonneg hL1_le
  have hCS_vec : ∀ v : Fin N × Fin n → ℝ,
      (l1Norm v) ^ 2 ≤ ((n * N : ℕ) : ℝ) * ∑ r : Fin N × Fin n, (v r) ^ 2 := by
    intro v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin n))
      (fun _ ↦ (1 : ℝ)) (fun r ↦ |v r|)
    have hones : (∑ _r : Fin N × Fin n, (1 : ℝ) ^ 2) = ((n * N : ℕ) : ℝ) := by
      simp [Nat.mul_comm]
    have hsq : (∑ r : Fin N × Fin n, |v r| ^ 2) = ∑ r : Fin N × Fin n, (v r) ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ sq_abs (v r)
    rw [l1Norm_def]
    have h1 : (∑ r : Fin N × Fin n, |v r|) = ∑ r : Fin N × Fin n, 1 * |v r| :=
      Finset.sum_congr rfl fun r _ ↦ (one_mul _).symm
    rw [h1]
    calc
      (∑ r : Fin N × Fin n, 1 * |v r|) ^ 2
        ≤ (∑ _r : Fin N × Fin n, (1 : ℝ) ^ 2) * ∑ r : Fin N × Fin n, |v r| ^ 2 := hcs
      _ = ((n * N : ℕ) : ℝ) * ∑ r : Fin N × Fin n, (v r) ^ 2 := by rw [hones, hsq]
  have hCS_prob :
      (partitionL1Loss p eta C eta_tilde) ^ 2 ≤
        ((n * N : ℕ) : ℝ) * partitionL2SqLoss p eta C eta_tilde := by
    let S : Finset (Σ _j : Fin M_tilde, Fin M) := Finset.univ.sigma C
    have hrew : partitionL1Loss p eta C eta_tilde =
        ∑ x ∈ S, Real.sqrt (p x.2) * (Real.sqrt (p x.2) * l1Norm (eta x.2 - eta_tilde x.1)) := by
      rw [partitionL1Loss_def, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp h)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun x ↦ Real.sqrt (p x.2)) (fun x ↦ Real.sqrt (p x.2) * l1Norm (eta x.2 - eta_tilde x.1))
    have hsum_w : (∑ x ∈ S, (Real.sqrt (p x.2)) ^ 2) = 1 := by
      rw [Finset.sum_sigma]
      have hsq : ∀ j : Fin M_tilde,
          (∑ h ∈ C j, (Real.sqrt (p h)) ^ 2) = ∑ h ∈ C j, p h := fun j ↦
        Finset.sum_congr rfl fun h _ ↦ Real.sq_sqrt (hp h)
      simp_rw [hsq]
      rw [hPart.sum_eq_sum p, hp_prob.sum_eq_one]
    have hsum_v :
        (∑ x ∈ S, (Real.sqrt (p x.2) * l1Norm (eta x.2 - eta_tilde x.1)) ^ 2) ≤
          ((n * N : ℕ) : ℝ) * partitionL2SqLoss p eta C eta_tilde := by
      rw [Finset.sum_sigma, partitionL2SqLoss_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hp h)]
      have hmul := mul_le_mul_of_nonneg_left (hCS_vec (eta h - eta_tilde j)) (hp h)
      simp only [Pi.sub_apply] at hmul
      linarith
    rw [hrew]
    calc
      (∑ x ∈ S, Real.sqrt (p x.2) * (Real.sqrt (p x.2) * l1Norm (eta x.2 - eta_tilde x.1))) ^ 2
        ≤ (∑ x ∈ S, (Real.sqrt (p x.2)) ^ 2) *
            ∑ x ∈ S, (Real.sqrt (p x.2) * l1Norm (eta x.2 - eta_tilde x.1)) ^ 2 := hcs
      _ = ∑ x ∈ S, (Real.sqrt (p x.2) * l1Norm (eta x.2 - eta_tilde x.1)) ^ 2 := by
        rw [hsum_w, one_mul]
      _ ≤ ((n * N : ℕ) : ℝ) * partitionL2SqLoss p eta C eta_tilde := hsum_v
  calc
    (max 0 (optimalCost A B X_N U_N p eta ε x₀ -
        reducedOptimalCost A B X_N U_N p_tilde eta_tilde E ε x₀)) ^ 2
      ≤ (matrixL1Norm (liftedDisturbanceMat A N) * partitionL1Loss p eta C eta_tilde) ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
    _ = (matrixL1Norm (liftedDisturbanceMat A N)) ^ 2 * (partitionL1Loss p eta C eta_tilde) ^ 2 :=
      mul_pow _ _ 2
    _ ≤ (matrixL1Norm (liftedDisturbanceMat A N)) ^ 2 *
          (((n * N : ℕ) : ℝ) * partitionL2SqLoss p eta C eta_tilde) :=
      mul_le_mul_of_nonneg_left hCS_prob (sq_nonneg _)
    _ = (matrixL1Norm (liftedDisturbanceMat A N)) ^ 2 * ((n * N : ℕ) : ℝ) *
          partitionL2SqLoss p eta C eta_tilde := by ring

/-- **Joint out-of-sample over-approximation guarantee** (Eq. (39), `root.tex:403`): any control
sequence $\mathbf{u} \in \tilde{\mathcal{F}}(x_0, \tilde{\mathbb{P}})$ feasible for the
tightened reduced problem is simultaneously feasible for the original problem $\mathcal{F}(x_0,
\mathbb{P})$ and achieves an over-approximated objective $J(x_0, \mathbf{u}, \tilde{\mathbb{P}}) +
\bar{c} \ge J^\star(x_0, \mathbb{P})$. -/
theorem joint_out_of_sample_guarantee {n m N M M_tilde : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    {p : Fin M → ℝ} (hp : ∀ h : Fin M, 0 ≤ p h)
    (eta : Fin M → (Fin N × Fin n → ℝ))
    {C : Fin M_tilde → Finset (Fin M)}
    (hPart : Optimization.IsScenarioPartition C)
    {p_tilde : Fin M_tilde → ℝ}
    (hp_tilde : ∀ j : Fin M_tilde, p_tilde j = Optimization.groupWeight p (C j))
    (eta_tilde : Fin M_tilde → (Fin N × Fin n → ℝ))
    (E : Fin M_tilde → Set (Fin N × Fin n → ℝ))
    (hErr : ∀ (j : Fin M_tilde), ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j) ∈ E j)
    (ε : ℝ) (x₀ : Fin n → ℝ)
    {c_bar : ℝ}
    (hc_bar : (∑ j : Fin M_tilde, ∑ h ∈ C j,
      p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat A N) (eta h - eta_tilde j))) ≤ c_bar)
    {uVec : Fin N × Fin m → ℝ}
    (hu : uVec ∈ tightenedFeasibleInputSet A B X_N U_N p_tilde eta_tilde E ε x₀) :
    uVec ∈ feasibleInputSet A B X_N U_N p eta ε x₀ ∧
      optimalCost A B X_N U_N p eta ε x₀ ≤ liftedCost A B p_tilde eta_tilde x₀ uVec + c_bar := by
  have hDisj : Pairwise (fun j₁ j₂ : Fin M_tilde ↦ Disjoint (C j₁) (C j₂)) :=
    fun _ _ hne_j ↦ hPart.disjoint hne_j
  have hu' : uVec ∈ feasibleInputSet A B X_N U_N p eta ε x₀ :=
    tightenedFeasibleInputSet_subset_feasibleInputSet hp hDisj hp_tilde hErr hu
  have hopt : optimalCost A B X_N U_N p eta ε x₀ ≤ liftedCost A B p eta x₀ uVec :=
    optimalCost_le_of_mem A B X_N U_N hp eta ε x₀ hu'
  have habs := abs_liftedCost_sub_le A B hp eta hPart hp_tilde eta_tilde x₀ uVec
  have hdiff : liftedCost A B p eta x₀ uVec - liftedCost A B p_tilde eta_tilde x₀ uVec ≤ c_bar :=
    le_trans (abs_le.mp habs).2 hc_bar
  exact ⟨hu', by linarith⟩

end CostGuarantee

/-! ### 4. Numerical example system, non-vacuity witness, and formalization notes -/

section NumericalExampleAndErrata

/-- State transition matrix $A = \begin{bmatrix} 1 & 1 \\ 0 & 1/2 \end{bmatrix}$ from the
numerical example (Eq. (40), `root.tex:414-416`). -/
noncomputable def exampleSystemA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1 / 2

/-- Definitional unfolding for `exampleSystemA`. -/
theorem exampleSystemA_def :
    exampleSystemA =
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1 / 2 := by rfl

@[simp]
lemma exampleSystemA_apply (i j : Fin 2) :
    exampleSystemA i j = if i = 0 then 1 else if j = 0 then 0 else 1 / 2 := by rfl

/-- Input matrix $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ from the numerical example
(Eq. (40), `root.tex:414-416`). -/
def exampleSystemB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

/-- Definitional unfolding for `exampleSystemB`. -/
theorem exampleSystemB_def :
    exampleSystemB = Matrix.of fun i _ ↦ if i = 0 then 0 else 1 := by rfl

@[simp]
lemma exampleSystemB_apply (i : Fin 2) (j : Fin 1) :
    exampleSystemB i j = if i = 0 then 0 else 1 := by rfl

/-- **Non-vacuity witness on the numerical example system** (Eq. (40), `root.tex:414-416`): there
exists a non-degenerate scenario-reduction instance ($N = 2, M = 2, \tilde{M} = 1$, distinct
scenarios $\boldsymbol{\eta}^{(0)} \ne \boldsymbol{\eta}^{(1)}$, polyhedral state/input bounds,
$\varepsilon = 1/4$) satisfying all hypotheses of the out-of-sample feasibility and cost
over-approximation guarantees simultaneously. -/
theorem exists_nondegenerate_oos_instance :
    ∃ (p : Fin 2 → ℝ) (eta : Fin 2 → (Fin 2 × Fin 2 → ℝ))
      (C : Fin 1 → Finset (Fin 2)) (p_tilde : Fin 1 → ℝ)
      (eta_tilde : Fin 1 → (Fin 2 × Fin 2 → ℝ))
      (E : Fin 1 → Set (Fin 2 × Fin 2 → ℝ))
      (X_N : Set (Fin 2 × Fin 2 → ℝ)) (U_N : Set (Fin 2 × Fin 1 → ℝ))
      (x₀ : Fin 2 → ℝ) (c_bar : ℝ),
      Optimization.IsProbWeights p ∧
      eta 0 ≠ eta 1 ∧
      Optimization.IsScenarioPartition C ∧
      (∀ j : Fin 1, p_tilde j = Optimization.groupWeight p (C j)) ∧
      (∀ j : Fin 1, ∀ h ∈ C j,
        Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2) (eta h - eta_tilde j) ∈ E j) ∧
      (tightenedFeasibleInputSet exampleSystemA exampleSystemB
        X_N U_N p_tilde eta_tilde E (1 / 4) x₀).Nonempty ∧
      (∑ j : Fin 1, ∑ h ∈ C j,
        p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2)
          (eta h - eta_tilde j))) ≤ c_bar ∧
      tightenedFeasibleInputSet exampleSystemA exampleSystemB
          X_N U_N p_tilde eta_tilde E (1 / 4) x₀ ⊆
        feasibleInputSet exampleSystemA exampleSystemB X_N U_N p eta (1 / 4) x₀ ∧
      optimalCost exampleSystemA exampleSystemB X_N U_N p eta (1 / 4) x₀ ≤
        reducedOptimalCost exampleSystemA exampleSystemB
          X_N U_N p_tilde eta_tilde E (1 / 4) x₀ + c_bar := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let eta : Fin 2 → (Fin 2 × Fin 2 → ℝ) := fun h r ↦
    if h = 1 ∧ r = (0, 0) then 1 else 0
  let C : Fin 1 → Finset (Fin 2) := Optimization.trivialPartition (Fin 2)
  let p_tilde : Fin 1 → ℝ := fun j ↦ Optimization.groupWeight p (C j)
  let eta_tilde : Fin 1 → (Fin 2 × Fin 2 → ℝ) := fun _ r ↦
    if r = (0, 0) then 1 / 2 else 0
  let E : Fin 1 → Set (Fin 2 × Fin 2 → ℝ) := fun _ ↦ {v | ∀ r, |v r| ≤ 1 / 2}
  let X_N : Set (Fin 2 × Fin 2 → ℝ) := {x | ∀ r, -1 ≤ x r}
  let U_N : Set (Fin 2 × Fin 1 → ℝ) := {u | ∀ q, |u q| ≤ 2}
  let x₀ : Fin 2 → ℝ := 0
  let c_bar : ℝ := 1
  have hp_prob : Optimization.IsProbWeights p := by
    rw [Optimization.isProbWeights_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp [p]
  have hPart : Optimization.IsScenarioPartition C :=
    Optimization.isScenarioPartition_trivialPartition (Fin 2)
  have heta_ne : eta 0 ≠ eta 1 := by
    intro heq
    have h00 := congr_fun heq (0, 0)
    simp [eta] at h00
  have hGamma_formula : ∀ v : Fin 2 × Fin 2 → ℝ, ∀ a : ℝ,
      (∀ r, v r = if r = (0, 0) then a else 0) →
      ∀ r : Fin 2 × Fin 2,
        Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2) v r =
          if r.2 = 0 then a else 0 := by
    intro v a hv r
    let w : ℕ → Fin 2 → ℝ := fun t ↦ if ht : t < 2 then unstackHorizon v ⟨t, ht⟩ else 0
    have hw_stack : stackHorizon (fun k : Fin 2 ↦ w k.val) = v := by
      ext ⟨k, i⟩
      fin_cases k <;> simp [w]
    have htraj := liftedTrajectory_eq_disturbanceTrajectory
      (N := 2) exampleSystemA exampleSystemB 0 (0 : ℕ → Fin 1 → ℝ) w
    have hzero : (stackHorizon (fun k : Fin 2 ↦ (0 : ℕ → Fin 1 → ℝ) k.val)) = 0 := by
      ext ⟨k, i⟩; simp [stackHorizon_apply]
    simp only [hzero, Matrix.mulVec_zero, zero_add, hw_stack] at htraj
    have hcomp := congr_fun htraj r
    rcases r with ⟨k, i⟩
    rw [← hcomp, stackHorizon_apply]
    fin_cases k <;> fin_cases i <;>
      simp [w, Matrix.disturbanceTrajectory_succ, Matrix.disturbanceTrajectory_zero,
        Matrix.mulVec, dotProduct, exampleSystemA, hv]
  have hv0 : ∀ r, (eta 0 - eta_tilde 0) r = if r = (0, 0) then (-1 / 2 : ℝ) else 0 := by
    intro r; by_cases hr : r = (0, 0) <;> simp [eta, eta_tilde, hr]; norm_num
  have hv1 : ∀ r, (eta 1 - eta_tilde 0) r = if r = (0, 0) then (1 / 2 : ℝ) else 0 := by
    intro r; by_cases hr : r = (0, 0) <;> simp [eta, eta_tilde, hr]; norm_num
  have hErr : ∀ j : Fin 1, ∀ h ∈ C j,
      Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2) (eta h - eta_tilde j) ∈ E j := by
    intro j h _
    fin_cases j
    fin_cases h
    · change ∀ r, |(liftedDisturbanceMat exampleSystemA 2).mulVec (eta 0 - eta_tilde 0) r| ≤ 1 / 2
      intro r
      rw [hGamma_formula _ (-1 / 2) hv0 r]
      by_cases hr2 : r.2 = 0 <;> simp [hr2]; norm_num
    · change ∀ r, |(liftedDisturbanceMat exampleSystemA 2).mulVec (eta 1 - eta_tilde 0) r| ≤ 1 / 2
      intro r
      rw [hGamma_formula _ (1 / 2) hv1 r]
      by_cases hr2 : r.2 = 0 <;> simp [hr2]
  have hne : (tightenedFeasibleInputSet exampleSystemA exampleSystemB
      X_N U_N p_tilde eta_tilde E (1 / 4) x₀).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_tightenedFeasibleInputSet_iff]
    refine ⟨fun _ ↦ by simp, ?_⟩
    have hpred : predictedHorizonState exampleSystemA exampleSystemB x₀ 0 (eta_tilde 0) ∈
        pontryaginDiff X_N (E 0) := by
      rw [mem_pontryaginDiff_iff]
      intro b hb r
      have hv : ∀ q, eta_tilde 0 q = if q = (0, 0) then (1 / 2 : ℝ) else 0 := fun _ ↦ rfl
      have hpr : predictedHorizonState exampleSystemA exampleSystemB x₀ 0 (eta_tilde 0) r =
          if r.2 = 0 then (1 / 2 : ℝ) else 0 := by
        rw [predictedHorizonState_def]
        simp only [x₀, Matrix.mulVec_zero, zero_add, Pi.add_apply, Pi.zero_apply]
        exact hGamma_formula (eta_tilde 0) (1 / 2) hv r
      have hb_le : -(1 / 2 : ℝ) ≤ b r := (abs_le.mp (hb r)).1
      simp only [Pi.add_apply, hpr]
      by_cases hr2 : r.2 = 0 <;> simp [hr2] <;> linarith
    simp only [Fin.sum_univ_one, Set.indicator_of_mem hpred, mul_one, p_tilde, C,
      Optimization.trivialPartition_apply, Optimization.groupWeight_def, Fin.sum_univ_two, p]
    norm_num
  have hc_bar :
      (∑ j : Fin 1, ∑ h ∈ C j,
        p h * l1Norm (Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2)
          (eta h - eta_tilde j))) ≤ c_bar := by
    have hl0 : l1Norm (Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2)
        (eta 0 - eta_tilde 0)) = 1 := by
      rw [l1Norm_def, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, hGamma_formula _ (-1 / 2) hv0]
      norm_num
    have hl1 : l1Norm (Matrix.mulVec (liftedDisturbanceMat exampleSystemA 2)
        (eta 1 - eta_tilde 0)) = 1 := by
      rw [l1Norm_def, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, hGamma_formula _ (1 / 2) hv1]
      norm_num
    simp only [Fin.sum_univ_one, C, Optimization.trivialPartition_apply, Fin.sum_univ_two,
      hl0, hl1, p, c_bar]
    norm_num
  refine ⟨p, eta, C, p_tilde, eta_tilde, E, X_N, U_N, x₀, c_bar,
    hp_prob, heta_ne, hPart, fun _ ↦ rfl, hErr, hne, hc_bar, ?_, ?_⟩
  · exact tightenedFeasibleInputSet_subset_feasibleInputSet hp_prob.nonneg
      (fun _ _ hne_j ↦ hPart.disjoint hne_j) (fun _ ↦ rfl) hErr
  · exact reduced_optimalCost_add_correction_ge exampleSystemA exampleSystemB X_N U_N
      hp_prob.nonneg eta hPart (fun _ ↦ rfl) eta_tilde E hErr (1 / 4) x₀ hne hc_bar

/-- **Counterexample witness for the uniform-weight cluster center formula**: for $M = 2$ equally
weighted scenarios $p = (1/2, 1/2)$ with identical value
$\boldsymbol{\eta}^{(0)} = \boldsymbol{\eta}^{(1)} = 2$ in a single cluster
$\mathcal{C}^{(0)} = \{0, 1\}$, the literal formula
$\sum_{h \in \mathcal{C}^{(0)}} p^{(h)} \boldsymbol{\eta}^{(h)} / |\mathcal{C}^{(0)}|$
yields $1$ instead of the true conditional mean $2$ and gives strictly suboptimal squared
$\ell_2$ clustering cost. -/
theorem lemma1a_literal_formula_suboptimal :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let eta : Fin 2 → (Fin 1 × Fin 1 → ℝ) := fun _ _ ↦ 2
    let C : Finset (Fin 2) := Finset.univ
    let eta_lit : Fin 1 × Fin 1 → ℝ := (C.card : ℝ)⁻¹ • ∑ h ∈ C, p h • eta h
    let eta_mean : Fin 1 × Fin 1 → ℝ :=
      (Optimization.groupWeight p C)⁻¹ • ∑ h ∈ C, p h • eta h
    eta_lit (0, 0) = 1 ∧
      eta_mean (0, 0) = 2 ∧
      (∑ h ∈ C, p h * ∑ r : Fin 1 × Fin 1, (eta h r - eta_mean r) ^ 2) <
        ∑ h ∈ C, p h * ∑ r : Fin 1 × Fin 1, (eta h r - eta_lit r) ^ 2 := by
  dsimp only
  simp

/-- **Counterexample witness for the squared $\ell_2$ suboptimality bound**
(Remark 3, Eq. (36), `root.tex:394-398`): when $l = 2$ and the residual magnitude is $1/2 < 1$,
the squared $\ell_2$ clustering loss $\mathcal{L}_2(\tilde{\mathcal{S}}) = 1/4$ is strictly smaller
than the $\ell_1$ clustering loss $\mathcal{L}_1(\tilde{\mathcal{S}}) = 1/2$, so the unadjusted
inequality $\|\mathbf{\Gamma}\|_1 \mathcal{L}_1(\tilde{\mathcal{S}}) \le
\|\mathbf{\Gamma}\|_1 \mathcal{L}_2(\tilde{\mathcal{S}})$ fails without the Cauchy–Schwarz
square-root factor. -/
theorem remark3_l2_small_residual_counterexample :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let C : Fin 1 → Finset (Fin 1) := Optimization.trivialPartition (Fin 1)
    let eta : Fin 1 → (Fin 1 × Fin 1 → ℝ) := fun _ _ ↦ 1 / 2
    let eta_tilde : Fin 1 → (Fin 1 × Fin 1 → ℝ) := fun _ _ ↦ 0
    partitionL2SqLoss p eta C eta_tilde < partitionL1Loss p eta C eta_tilde := by
  dsimp only
  rw [partitionL2SqLoss_def, partitionL1Loss_def, l1Norm_def]
  simp [Optimization.trivialPartition_apply]
  norm_num

end NumericalExampleAndErrata

end Papers.arxiv_2404_07746

end
