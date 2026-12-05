module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.KRegularExistence
public import Papers.arxiv_2403_14307.SpectralPhase

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Verified Counterexamples for Compiled-Source Discrepancies

Self-contained Lean 4 counterexamples on genuine intended-domain carriers (satisfying every
standing and local hypothesis of `Draft2.tex`,
`arXiv:2403.14307v1`) for three statement discrepancies in the compiled text:

1. **Remark `remark:convergence_average`, Eq. (8) (`Draft2.tex:205`)**: the compiled RHS sums over
   all ordered pairs $(a, a') \in \mathcal{E}$ with weight $\alpha_a k_{aa'} / 2^{\delta_{aa'}}$,
   double-counting off-diagonal pairs $a \neq a'$. On the $2$-class model $k = [[2, 1], [1, 2]]$,
   $\alpha = (1/2, 1/2)$, $\beta \equiv 2$, $h \equiv 1$, the literal RHS strictly exceeds $3/2$
   at the unique nonnegative BP fixed point, whereas every finite $\mathbf{k}$-regular graph has
   $N^{-1} \sum_{e \in E_N} \langle \sigma_i \sigma_j \rangle_G \le 3/2$, refuting $L^r(\mathbb{P})$
   convergence to the literal RHS.
2. **Definition `def: non-cyclic ` & Lemma `lemma: irreducibility of M` (`Draft2.tex:1033,
   1596–1602`)**: the vertex-relabeling clause in `Draft2.tex:1597` is commented out in the
   compiled text. A relabeled $4$-cycle `0 - 2 - 1 - 3 - 0` satisfies `IsFeasibleMultiregular`,
   `IsFerromagneticCoupling`, $k_a \ge 2$, and `¬ IsSimplyCyclicLiteral`, yet its non-backtracking
   matrix $\boldsymbol{M}$ is reducible (while the relabeling-invariant predicate `IsSimplyCyclic`
   correctly classifies it as simply cyclic).
3. **Corollary `prop: zero fields rho(M)>1` part (ii) (`Draft2.tex:1023`)**: the compiled text
   asserts that at $\boldsymbol{h} = \boldsymbol{0}$ with $\rho(\boldsymbol{M}) > 1$ there are
   exactly $3$ fixed points overall ($\bar{\boldsymbol{z}}, \boldsymbol{0}, -\bar{\boldsymbol{z}}$).
   On the $2$-class model $k = [[3, 1], [1, 3]]$, $\alpha = (1/2, 1/2)$, $\beta_{aa} = 2$,
   $\beta_{ab} = 1/10$ ($a \neq b$), $\boldsymbol{h} = \boldsymbol{0}$, all hypotheses hold and
   $\rho(\boldsymbol{M}) > 1$, yet a mixed-sign fixed point $\boldsymbol{z}^*$ (and
   $-\boldsymbol{z}^*$) exists by the intermediate value theorem, giving at least $5$ distinct
   fixed points.

## Main declarations
- Erratum 1: `literalAvgTwoPointCorrLimit`, `repairedAvgTwoPointCorrLimit`,
  `repairedAvgTwoPointCorrLimitOrdered`, `repairedAvgTwoPointCorrLimit_eq_ordered`,
  `literalAvgTwoPointCorrLimit_sub_repaired`, `err1K`, `err1Alpha`, `err1Beta`, `err1H`,
  `err1AvgEdgeTwoPointCorr`, `err1_feasible`, `err1_ferromagnetic`, `err1_classDeg_ge_two`,
  `err1_not_simplyCyclic`, `err1_h_pos`, `err1_finiteGraph_avgTwoPointCorr_le`,
  `err1_literal_and_repaired_bounds`, `err1_not_tendsto_literalAvgTwoPointCorrLimit`,
  `err1_counterexample_remark_convergence_average`.
- Erratum 2: `err2Perm`, `err2K`, `err2Alpha`, `err2Beta`, `err2_feasible`, `err2_ferromagnetic`,
  `err2_classDeg_ge_two`, `err2_not_simplyCyclicLiteral`, `err2_simplyCyclic`,
  `err2_nonBacktracking_not_irreducible`, `err2_counterexample_lemma_irreducibility`.
- Erratum 3: `err3K`, `err3Alpha`, `err3Beta`, `err3_feasible`, `err3_ferromagnetic`,
  `err3_classDeg_ge_two`, `err3_not_simplyCyclic`, `err3_spectralRadius_gt_one`,
  `err3_exists_mixed_sign_fixedPoint`, `err3_exists_five_distinct_fixedPoints`,
  `err3_not_at_most_three_fixedPoints`, `err3_counterexample_zero_fields_supercritical`.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

/-! ### 0. Elementary Hyperbolic and Cavity Bounds -/

section ElementaryBounds

private lemma five_halves_lt_exp_one : (5 / 2 : ℝ) < Real.exp 1 := by
  have h1 : (7 / 6 : ℝ) < Real.exp (1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 6 : ℝ) ≠ 0)]
  have h6 : (7 / 6 : ℝ) ^ 6 < Real.exp (1 / 6) ^ 6 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp : Real.exp (1 / 6) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at h6
  have hnum : (5 / 2 : ℝ) < (7 / 6 : ℝ) ^ 6 := by norm_num
  exact hnum.trans h6

private lemma tanh_eq_exp_sub_div_add (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
  have hden : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  rw [h2]; field_simp [hx, hden]

private lemma fifteen_seventeenth_lt_tanh_two : (15 / 17 : ℝ) < Real.tanh 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [five_halves_lt_exp_one]
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have h4 : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he] at h4; norm_num at h4; exact h4
  rw [tanh_eq_exp_sub_div_add, show (2 : ℝ) * 2 = 4 by norm_num]
  have hpos : (0 : ℝ) < Real.exp 4 + 1 := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 17) hpos]
  linarith

private lemma three_quarters_lt_tanh_two : (3 / 4 : ℝ) < Real.tanh 2 := by
  linarith [fifteen_seventeenth_lt_tanh_two]

private lemma twenty_one_over_twenty_nine_lt_tanh_one : (21 / 29 : ℝ) < Real.tanh 1 := by
  have hexp1 := five_halves_lt_exp_one
  have hexp2 : (25 / 4 : ℝ) < Real.exp 2 := by
    have h2 : (5 / 2 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he] at h2; norm_num at h2; exact h2
  rw [tanh_eq_exp_sub_div_add, mul_one]
  have hpos : (0 : ℝ) < Real.exp 2 + 1 := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 29) hpos]
  linarith

private lemma eleven_twentieths_lt_cavityF_two_one : (11 / 20 : ℝ) < cavityF 2 1 := by
  have hnn : 0 ≤ cavityF 2 1 := cavityF_nonneg (by norm_num) (by norm_num)
  have hle : Real.tanh (cavityF 2 1) ≤ cavityF 2 1 := Real.tanh_le_self hnn
  rw [tanh_cavityF] at hle
  have h1 := fifteen_seventeenth_lt_tanh_two
  have h2 := twenty_one_over_twenty_nine_lt_tanh_one
  nlinarith

end ElementaryBounds

/-! ### 1. Erratum 1: Remark `remark:convergence_average`, Eq. (8) (`Draft2.tex:205`) -/

section Erratum1

/-- Literal RHS of `\label{eq: main two point correlation _ average}` (`Draft2.tex:205`): sums
over all ordered class pairs $(a, a') \in \mathcal{E}$ with weight
$\alpha_a k_{aa'} / 2^{\delta_{aa'}}$, double-counting off-diagonal class pairs $a \neq a'$. -/
@[expose] noncomputable def literalAvgTwoPointCorrLimit {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) : ℝ :=
  ∑ e : EdgeIdx k,
    ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then 2 else 1)) *
      if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0

/-- Definitional unfolding of `literalAvgTwoPointCorrLimit`. -/
theorem literalAvgTwoPointCorrLimit_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) :
    literalAvgTwoPointCorrLimit k α β z =
      ∑ e : EdgeIdx k,
        ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then 2 else 1)) *
          if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0 :=
  rfl

/-- Repaired macroscopic edge-correlation limit: half-sum over all ordered class pairs
$(a, a') \in \mathcal{E}$ with weight $\frac{1}{2} \alpha_a k_{aa'}$. -/
@[expose] noncomputable def repairedAvgTwoPointCorrLimit {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : EdgeIdx k,
    (α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) *
      if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0

/-- Definitional unfolding of `repairedAvgTwoPointCorrLimit`. -/
theorem repairedAvgTwoPointCorrLimit_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) :
    repairedAvgTwoPointCorrLimit k α β z =
      (1 / 2 : ℝ) * ∑ e : EdgeIdx k,
        (α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) *
          if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0 :=
  rfl

/-- Equivalent unordered-pair form of the repaired macroscopic edge-correlation limit: sums over
class pairs $(a, a') \in \mathcal{E}$ with $a \le a'$ and weight
$\alpha_a k_{aa'} / 2^{\delta_{aa'}}$. -/
@[expose] noncomputable def repairedAvgTwoPointCorrLimitOrdered {n : ℕ}
    (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ)
    (z : EdgeIdx k → ℝ) : ℝ :=
  ∑ e ∈ Finset.univ.filter fun e : EdgeIdx k ↦ e.1.1 ≤ e.1.2,
    ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then 2 else 1)) *
      if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0

/-- Definitional unfolding of `repairedAvgTwoPointCorrLimitOrdered`. -/
theorem repairedAvgTwoPointCorrLimitOrdered_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) :
    repairedAvgTwoPointCorrLimitOrdered k α β z =
      ∑ e ∈ Finset.univ.filter fun e : EdgeIdx k ↦ e.1.1 ≤ e.1.2,
        ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then 2 else 1)) *
          if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0 :=
  rfl

private lemma edgeCorrelationLimit_symm {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, β a b = β b a) (z : EdgeIdx k → ℝ)
    {a b : Fin n} (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    edgeCorrelationLimit k β z a b hab hba = edgeCorrelationLimit k β z b a hba hab := by
  rw [edgeCorrelationLimit_def, edgeCorrelationLimit_def, hβ a b, mul_comm]

/-- Under feasibility and symmetric couplings, the half-sum `repairedAvgTwoPointCorrLimit` agrees
exactly with the unordered-pair sum `repairedAvgTwoPointCorrLimitOrdered`. -/
theorem repairedAvgTwoPointCorrLimit_eq_ordered {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} (hf : IsFeasibleMultiregular k α)
    (hβ : ∀ a b, β a b = β b a) (z : EdgeIdx k → ℝ) :
    repairedAvgTwoPointCorrLimit k α β z = repairedAvgTwoPointCorrLimitOrdered k α β z := by
  let w : EdgeIdx k → ℝ := fun e ↦
    (α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) *
      if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba else 0
  have hw_symm : ∀ e : EdgeIdx k, w (hf.edgeSymm e) = w e := fun e ↦ by
    have hbal : (α e.1.2 : ℝ) * (k e.1.2 e.1.1 : ℝ) = (α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) := by
      exact_mod_cast hf.detailed_balance e.1.2 e.1.1
    have hba : k e.1.2 e.1.1 ≠ 0 := (hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2
    simp only [w, IsFeasibleMultiregular.edgeSymm_val, dite_eq_left e.2, dite_eq_left hba,
      hbal, edgeCorrelationLimit_symm hβ z hba e.2]
  let S_eq : Finset (EdgeIdx k) := Finset.univ.filter fun e ↦ e.1.1 = e.1.2
  let S_lt : Finset (EdgeIdx k) := Finset.univ.filter fun e ↦ e.1.1 < e.1.2
  let S_gt : Finset (EdgeIdx k) := Finset.univ.filter fun e ↦ e.1.2 < e.1.1
  let S_le : Finset (EdgeIdx k) := Finset.univ.filter fun e ↦ e.1.1 ≤ e.1.2
  have hle_union : S_le = S_eq ∪ S_lt := by
    ext e; simp only [S_le, S_eq, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, le_iff_eq_or_lt]
  have hdisj_eq_lt : Disjoint S_eq S_lt := Finset.disjoint_left.mpr fun e h1 h2 ↦
    ne_of_lt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have huniv_union : (Finset.univ : Finset (EdgeIdx k)) = S_le ∪ S_gt := by
    ext e; simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ le_or_gt e.1.1 e.1.2, fun _ ↦ trivial⟩
  have hdisj_le_gt : Disjoint S_le S_gt := Finset.disjoint_left.mpr fun e h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hlt_eq_gt : ∑ e ∈ S_lt, w e = ∑ e ∈ S_gt, w e := by
    refine Finset.sum_bij (fun e _ ↦ hf.edgeSymm e) (fun e he ↦ ?_)
      (fun e₁ _ e₂ _ h ↦ by simpa using congrArg hf.edgeSymm h) (fun e he ↦ ?_)
      (fun e _ ↦ (hw_symm e).symm)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · refine ⟨hf.edgeSymm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩, hf.edgeSymm_edgeSymm e⟩
  have hlhs : repairedAvgTwoPointCorrLimit k α β z =
      (1 / 2 : ℝ) * ∑ e ∈ S_eq, w e + ∑ e ∈ S_lt, w e := by
    change (1 / 2 : ℝ) * ∑ e : EdgeIdx k, w e = _
    rw [huniv_union, Finset.sum_union hdisj_le_gt, hle_union, Finset.sum_union hdisj_eq_lt,
      ← hlt_eq_gt]
    ring
  have hrhs : repairedAvgTwoPointCorrLimitOrdered k α β z =
      (1 / 2 : ℝ) * ∑ e ∈ S_eq, w e + ∑ e ∈ S_lt, w e := by
    rw [repairedAvgTwoPointCorrLimitOrdered_def]
    change ∑ e ∈ S_le, _ = _
    rw [hle_union, Finset.sum_union hdisj_eq_lt]
    have h1 : ∑ e ∈ S_eq,
        ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then 2 else 1)) *
          (if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba
            else 0) =
        (1 / 2 : ℝ) * ∑ e ∈ S_eq, w e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heq : e.1.1 = e.1.2 := (Finset.mem_filter.mp he).2
      simp only [w, ite_eq_left heq]; ring
    have h2 : ∑ e ∈ S_lt,
        ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then 2 else 1)) *
          (if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba
            else 0) =
        ∑ e ∈ S_lt, w e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt (Finset.mem_filter.mp he).2
      simp only [w, ite_eq_right hne, div_one]
    rw [h1, h2]
  rw [hlhs, hrhs]

/-- Exact algebraic discrepancy between the literal and repaired macroscopic edge-correlation
formulas: the literal formula adds an extra half-weight on every off-diagonal class pair
$a \neq a'$. -/
theorem literalAvgTwoPointCorrLimit_sub_repaired {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (α : Fin n → ℚ) (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) :
    literalAvgTwoPointCorrLimit k α β z - repairedAvgTwoPointCorrLimit k α β z =
      (1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter fun e : EdgeIdx k ↦ e.1.1 ≠ e.1.2,
        (α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) *
          if hba : k e.1.2 e.1.1 ≠ 0 then edgeCorrelationLimit k β z e.1.1 e.1.2 e.2 hba
          else 0 := by
  rw [literalAvgTwoPointCorrLimit_def, repairedAvgTwoPointCorrLimit_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : e.1.1 = e.1.2
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]; ring
  · simp only [h, ↓reduceIte, div_one, ne_eq, not_false_eq_true]; ring

/-- Counterexample degree matrix for Erratum 1: $k = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$.
-/
@[expose] def err1K : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 2 else 1
/-- Definitional unfolding of `err1K`. -/
theorem err1K_def (i j : Fin 2) : err1K i j = if i = j then 2 else 1 := rfl

/-- Counterexample class proportions for Erratum 1: $\alpha = (1/2, 1/2)$. -/
@[expose] def err1Alpha : Fin 2 → ℚ := fun _ ↦ 1 / 2
/-- Definitional unfolding of `err1Alpha`. -/
theorem err1Alpha_def (i : Fin 2) : err1Alpha i = 1 / 2 := rfl

/-- Counterexample coupling matrix for Erratum 1: $\beta_{ab} \equiv 2$. -/
@[expose] def err1Beta : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 2
/-- Definitional unfolding of `err1Beta`. -/
theorem err1Beta_def (i j : Fin 2) : err1Beta i j = 2 := rfl

/-- Counterexample external fields for Erratum 1: $h_a \equiv 1$. -/
@[expose] def err1H : Fin 2 → ℝ := fun _ ↦ 1
/-- Definitional unfolding of `err1H`. -/
theorem err1H_def (i : Fin 2) : err1H i = 1 := rfl

/-- Macroscopic average two-point spin correlation
$N^{-1} \sum_{e \in E_N} \langle \sigma_i \sigma_j \rangle_G$ for the Erratum 1 model. -/
noncomputable def err1AvgEdgeTwoPointCorr (N : ℕ)
    (G : SimpleGraph (VertexSet err1Alpha N)) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e

/-- `err1AvgEdgeTwoPointCorr` agrees with the edge sum for every `[Fintype G.edgeSet]` instance. -/
theorem err1AvgEdgeTwoPointCorr_eq (N : ℕ) (G : SimpleGraph (VertexSet err1Alpha N))
    [Fintype G.edgeSet] :
    err1AvgEdgeTwoPointCorr N G =
      (N : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e := by
  dsimp only [err1AvgEdgeTwoPointCorr]
  congr 2; ext e; simp

private lemma err1K_ne_zero (i j : Fin 2) : err1K i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

private def err1EdgeEquiv : EdgeIdx err1K ≃ Fin 2 × Fin 2 where
  toFun := Subtype.val
  invFun p := ⟨p, err1K_ne_zero p.1 p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(err1K, err1Alpha)` satisfies `IsFeasibleMultiregular`. -/
theorem err1_feasible : IsFeasibleMultiregular err1K err1Alpha := by
  rw [isFeasibleMultiregular_def]
  refine ⟨?_, fun _ ↦ by norm_num [err1Alpha], ?_, fun a b ↦ ?_⟩
  · let _ : Quiver (Fin 2) := (err1K.map (Nat.cast : ℕ → ℝ)).toQuiver
    refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_⟩
    have hpos : (0 : ℝ) < (err1K.map (Nat.cast : ℕ → ℝ)) i j := by
      simp only [Matrix.map_apply, Nat.cast_pos]
      exact Nat.pos_of_ne_zero (err1K_ne_zero i j)
    refine ⟨Quiver.Path.nil.cons (PLift.up hpos), ?_⟩
    change 0 < (Quiver.Path.nil.length) + 1
    omega
  · rw [Fin.sum_univ_two]; norm_num [err1Alpha]
  · fin_cases a <;> fin_cases b <;> norm_num [err1K, err1Alpha]

/-- `(err1K, err1Beta)` satisfies `IsFerromagneticCoupling`. -/
theorem err1_ferromagnetic : IsFerromagneticCoupling err1K err1Beta := by
  rw [isFerromagneticCoupling_def]
  exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num [err1Beta], fun _ _ ↦ by norm_num [err1Beta]⟩

/-- Every class in `err1K` has total degree $k_a = 3 \ge 2$. -/
theorem err1_classDeg_ge_two (a : Fin 2) : 2 ≤ classDeg err1K a := by
  fin_cases a <;> decide

private lemma err1_classDeg_eq_three (a : Fin 2) : classDeg err1K a = 3 := by
  fin_cases a <;> decide

/-- `err1K` is not simply cyclic (it contains self-loops $k_{aa} = 2 > 0$). -/
theorem err1_not_simplyCyclic : ¬ IsSimplyCyclic err1K := by
  rintro ⟨σ, hlit⟩
  have hpos : 0 < err1K (σ 0) (σ 0) := Nat.pos_of_ne_zero (err1K_ne_zero (σ 0) (σ 0))
  have hadj := (hlit.1 0 0).mp hpos
  simp [isPlusAdj_def, isMinusAdj_def] at hadj

/-- All external fields of `err1H` are strictly positive. -/
theorem err1_h_pos (a : Fin 2) : 0 < err1H a := by norm_num [err1H]

/-- For every admissible $N$ and every $\mathbf{k}$-regular graph $G \in \mathcal{G}_N$, the
macroscopic average two-point correlation satisfies
$N^{-1} \sum_{e \in E_N} \langle \sigma_i \sigma_j \rangle_G \le 3/2$. -/
theorem err1_finiteGraph_avgTwoPointCorr_le {N : ℕ} (hN : IsAdmissibleN err1K err1Alpha N)
    {G : SimpleGraph (VertexSet err1Alpha N)} [Fintype G.edgeSet]
    (hG : G ∈ kRegularGraphs err1K err1Alpha N) :
    (N : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e ≤ 3 / 2 := by
  have hGreg : IsKRegularGraph err1K err1Alpha N G := mem_kRegularGraphs.mp hG
  have h2card : 2 * G.edgeFinset.card = 3 * N := by
    classical
    have hsum : ∑ v : VertexSet err1Alpha N, G.degree v = 2 * G.edgeFinset.card := by
      convert SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hdeg_sum : ∑ v : VertexSet err1Alpha N, G.degree v = 3 * N := by
      have hconst : ∀ v : VertexSet err1Alpha N, G.degree v = 3 := fun v ↦ by
        rw [hGreg.degree_eq v, err1_classDeg_eq_three]
      rw [Finset.sum_congr rfl fun v _ ↦ hconst v, Finset.sum_const, Finset.card_univ,
        card_vertexSet hN (fun a ↦ (err1_feasible.alpha_pos a).le) err1_feasible.sum_alpha,
        smul_eq_mul, mul_comm]
    omega
  have hcard_real : (G.edgeFinset.card : ℝ) = (3 / 2 : ℝ) * (N : ℝ) := by
    have h2r : (2 : ℝ) * (G.edgeFinset.card : ℝ) = 3 * (N : ℝ) := by exact_mod_cast h2card
    linarith
  have hterm_le : ∀ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e ≤ 1 := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeTwoPointCorr_mk]
      exact (le_abs_self _).trans (abs_graphTwoPointCorr_le_one _ _ _ _ u v)
  have hsum_le : ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e ≤
      (3 / 2 : ℝ) * (N : ℝ) := by
    calc ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e
        ≤ ∑ _e ∈ G.edgeFinset, (1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (G.edgeFinset.card : ℝ) := by simp
      _ = (3 / 2 : ℝ) * (N : ℝ) := hcard_real
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN.1
  calc (N : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e
      ≤ (N : ℝ)⁻¹ * ((3 / 2 : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
    _ = 3 / 2 := by field_simp [hNpos.ne']

/-- At any nonnegative cavity message vector $\boldsymbol{z} \ge \boldsymbol{0}$, the repaired
macroscopic edge-correlation limit is strictly below $3/2$ whereas the literal ordered-pair RHS
strictly exceeds $3/2$. -/
theorem err1_literal_and_repaired_bounds {z : EdgeIdx err1K → ℝ} (hz : ∀ e, 0 ≤ z e) :
    repairedAvgTwoPointCorrLimit err1K err1Alpha err1Beta z < 3 / 2 ∧
      3 / 2 < literalAvgTwoPointCorrLimit err1K err1Alpha err1Beta z := by
  have hcorr_gt : ∀ a b : Fin 2,
      (3 / 4 : ℝ) < edgeCorrelationLimit err1K err1Beta z a b
        (err1K_ne_zero a b) (err1K_ne_zero b a) := fun a b ↦ by
    rw [edgeCorrelationLimit_def, err1Beta_def]
    have ht_nn : 0 ≤ Real.tanh (z ⟨(a, b), err1K_ne_zero a b⟩) *
        Real.tanh (z ⟨(b, a), err1K_ne_zero b a⟩) :=
      mul_nonneg (Real.tanh_nonneg (hz _)) (Real.tanh_nonneg (hz _))
    have hart_nn : 0 ≤ Real.artanh (Real.tanh (z ⟨(a, b), err1K_ne_zero a b⟩) *
        Real.tanh (z ⟨(b, a), err1K_ne_zero b a⟩)) := Real.artanh_nonneg ht_nn
    exact three_quarters_lt_tanh_two.trans_le (Real.tanh_strictMono.monotone (by linarith))
  have hcorr_lt : ∀ a b : Fin 2,
      edgeCorrelationLimit err1K err1Beta z a b (err1K_ne_zero a b) (err1K_ne_zero b a) < 1 :=
    fun a b ↦ by rw [edgeCorrelationLimit_def]; exact Real.tanh_lt_one _
  constructor
  · rw [repairedAvgTwoPointCorrLimit_def, Fintype.sum_equiv err1EdgeEquiv _
      (fun p : Fin 2 × Fin 2 ↦ (err1Alpha p.1 : ℝ) * (err1K p.1 p.2 : ℝ) *
        edgeCorrelationLimit err1K err1Beta z p.1 p.2 (err1K_ne_zero p.1 p.2)
          (err1K_ne_zero p.2 p.1))
      (fun e ↦ by
        rw [dite_eq_left (err1K_ne_zero e.1.2 e.1.1)]; rfl),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 := hcorr_lt 0 0; have h01 := hcorr_lt 0 1
    have h10 := hcorr_lt 1 0; have h11 := hcorr_lt 1 1
    simp only [err1Alpha_def, err1K_def, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide]
    norm_num; linarith
  · rw [literalAvgTwoPointCorrLimit_def, Fintype.sum_equiv err1EdgeEquiv _
      (fun p : Fin 2 × Fin 2 ↦
        ((err1Alpha p.1 : ℝ) * (err1K p.1 p.2 : ℝ) / (if p.1 = p.2 then 2 else 1)) *
          edgeCorrelationLimit err1K err1Beta z p.1 p.2 (err1K_ne_zero p.1 p.2)
            (err1K_ne_zero p.2 p.1))
      (fun e ↦ by
        rw [dite_eq_left (err1K_ne_zero e.1.2 e.1.1)]; rfl),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 := hcorr_gt 0 0; have h01 := hcorr_gt 0 1
    have h10 := hcorr_gt 1 0; have h11 := hcorr_gt 1 1
    simp only [err1Alpha_def, err1K_def, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide]
    norm_num; linarith

/-- The macroscopic average two-point correlation fails to converge in $L^r(\mathbb{P})$ (for
every $r \ge 1$) to the literal ordered-pair RHS along `admissibleFilter err1K err1Alpha`. -/
theorem err1_not_tendsto_literalAvgTwoPointCorrLimit {z : EdgeIdx err1K → ℝ} (hz : ∀ e, 0 ≤ z e)
    {r : ℝ} (hr : 1 ≤ r) :
    ¬ Filter.Tendsto
        (fun N ↦ (eLpNorm
          (fun G ↦ err1AvgEdgeTwoPointCorr N G -
            literalAvgTwoPointCorrLimit err1K err1Alpha err1Beta z)
          (ENNReal.ofReal r) (randomKRegularMeasure err1K err1Alpha N)).toReal)
        (admissibleFilter err1K err1Alpha) (nhds 0) := by
  intro htend
  set L : ℝ := literalAvgTwoPointCorrLimit err1K err1Alpha err1Beta z
  set δ : ℝ := L - 3 / 2
  have hδ_pos : 0 < δ := sub_pos.mpr (err1_literal_and_repaired_bounds hz).2
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hev_ge : ∀ᶠ N in admissibleFilter err1K err1Alpha,
      δ ≤ (eLpNorm (fun G ↦ err1AvgEdgeTwoPointCorr N G - L)
        (ENNReal.ofReal r) (randomKRegularMeasure err1K err1Alpha N)).toReal := by
    filter_upwards [eventually_admissibleFilter err1K err1Alpha,
      eventually_nonempty_kRegularGraphs err1_feasible] with N hN hne
    rw [randomKRegularMeasure_def, eLpNorm_uniformFinsetMeasure_eq _ _ hr]
    set S := kRegularGraphs err1K err1Alpha N
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hterm : ∀ G ∈ S, δ ^ r ≤ |err1AvgEdgeTwoPointCorr N G - L| ^ r := fun G hG ↦ by
      classical
      have hle : err1AvgEdgeTwoPointCorr N G ≤ 3 / 2 := by
        rw [err1AvgEdgeTwoPointCorr_eq]; exact err1_finiteGraph_avgTwoPointCorr_le hN hG
      have hneg : err1AvgEdgeTwoPointCorr N G - L < 0 := by
        have h32 : (3 / 2 : ℝ) < L := (err1_literal_and_repaired_bounds hz).2
        linarith
      have habs : δ ≤ |err1AvgEdgeTwoPointCorr N G - L| := by
        rw [abs_of_neg hneg]; change L - 3 / 2 ≤ -(err1AvgEdgeTwoPointCorr N G - L); linarith
      exact Real.rpow_le_rpow hδ_pos.le habs hr_pos.le
    have hinner : δ ^ r ≤ (S.card : ℝ)⁻¹ * ∑ G ∈ S, |err1AvgEdgeTwoPointCorr N G - L| ^ r := by
      calc δ ^ r = (S.card : ℝ)⁻¹ * ((S.card : ℝ) * δ ^ r) := by field_simp [hcard_pos.ne']
        _ = (S.card : ℝ)⁻¹ * ∑ _G ∈ S, δ ^ r := by simp [nsmul_eq_mul]
        _ ≤ (S.card : ℝ)⁻¹ * ∑ G ∈ S, |err1AvgEdgeTwoPointCorr N G - L| ^ r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hcard_pos.le)
    calc δ = (δ ^ r) ^ (1 / r) := by
            rw [← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ ((S.card : ℝ)⁻¹ * ∑ G ∈ S, |err1AvgEdgeTwoPointCorr N G - L| ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hδ_pos.le r) hinner (by positivity)
  have hev_lt : ∀ᶠ N in admissibleFilter err1K err1Alpha,
      (eLpNorm (fun G ↦ err1AvgEdgeTwoPointCorr N G - L)
        (ENNReal.ofReal r) (randomKRegularMeasure err1K err1Alpha N)).toReal < δ :=
    htend.eventually (Iio_mem_nhds hδ_pos)
  have _ : (admissibleFilter err1K err1Alpha).NeBot := err1_feasible.admissibleFilter_neBot
  obtain ⟨N, hge, hlt⟩ := (hev_ge.and hev_lt).exists
  linarith

/-- Complete verified counterexample to the literal ordered-pair formula in Remark
`remark:convergence_average` (`\label{eq: main two point correlation _ average}`, `Draft2.tex:205`,
`arXiv:2403.14307v1`): all hypotheses of Theorem `main:magnetization` hold, the unique nonnegative
BP fixed point $\bar{\boldsymbol{z}}$ satisfies
`repairedAvgTwoPointCorrLimit < 3 / 2 < literalAvgTwoPointCorrLimit`, every finite
$\mathbf{k}$-regular graph obeys the uniform upper bound $3/2$, and $L^r(\mathbb{P})$ convergence
to the literal RHS fails for every $r \ge 1$. -/
theorem err1_counterexample_remark_convergence_average :
    IsFeasibleMultiregular err1K err1Alpha ∧
    IsFerromagneticCoupling err1K err1Beta ∧
    (∀ a : Fin 2, 2 ≤ classDeg err1K a) ∧
    ¬ IsSimplyCyclic err1K ∧
    (∀ a : Fin 2, 0 < err1H a) ∧
    (∃! z : EdgeIdx err1K → ℝ, (∀ e, 0 ≤ z e) ∧ IsBPFixedPoint err1K err1Beta err1H z) ∧
    (∀ z : EdgeIdx err1K → ℝ, (∀ e, 0 ≤ z e) → IsBPFixedPoint err1K err1Beta err1H z →
      repairedAvgTwoPointCorrLimit err1K err1Alpha err1Beta z <
        literalAvgTwoPointCorrLimit err1K err1Alpha err1Beta z ∧
      3 / 2 < literalAvgTwoPointCorrLimit err1K err1Alpha err1Beta z ∧
      (∀ (N : ℕ), IsAdmissibleN err1K err1Alpha N →
        ∀ G ∈ kRegularGraphs err1K err1Alpha N, ∀ [Fintype G.edgeSet],
          (N : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, edgeTwoPointCorr Sigma.fst G err1Beta err1H e ≤ 3 / 2) ∧
      (∀ r : ℝ, 1 ≤ r → ¬ Filter.Tendsto
        (fun N ↦ (eLpNorm
          (fun G ↦ err1AvgEdgeTwoPointCorr N G -
            literalAvgTwoPointCorrLimit err1K err1Alpha err1Beta z)
          (ENNReal.ofReal r) (randomKRegularMeasure err1K err1Alpha N)).toReal)
        (admissibleFilter err1K err1Alpha) (nhds 0))) := by
  refine ⟨err1_feasible, err1_ferromagnetic, err1_classDeg_ge_two, err1_not_simplyCyclic,
    err1_h_pos, (bp_unique_nonneg_of_pos_fields err1K err1_feasible.k_ne_zero_iff
      err1_ferromagnetic err1_h_pos).1, fun z hz _ ↦ ?_⟩
  have ⟨hrep, hlit⟩ := err1_literal_and_repaired_bounds hz
  exact ⟨hrep.trans hlit, hlit, fun N hN G hG _ ↦ err1_finiteGraph_avgTwoPointCorr_le hN hG,
    fun r hr ↦ err1_not_tendsto_literalAvgTwoPointCorrLimit hz hr⟩

end Erratum1

/-! ### 2. Erratum 2: Definition `def: non-cyclic ` & Lemma `lemma: irreducibility of M` -/

section Erratum2

/-- Transposition swapping vertices `1` and `2` of `Fin 4`, sending the standard $4$-cycle
`0 - 1 - 2 - 3 - 0` to the relabeled $4$-cycle `0 - 2 - 1 - 3 - 0`. -/
@[expose] def err2Perm : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 2
/-- Definitional unfolding of `err2Perm`. -/
theorem err2Perm_def : err2Perm = Equiv.swap (1 : Fin 4) 2 := rfl

/-- Counterexample degree matrix for Erratum 2: adjacency matrix of the relabeled $4$-cycle
`0 - 2 - 1 - 3 - 0`. -/
@[expose] def err2K : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun a b ↦
    if ((err2Perm a).1 + 1) % 4 = (err2Perm b).1 ∨ ((err2Perm b).1 + 1) % 4 = (err2Perm a).1
    then 1 else 0
/-- Definitional unfolding of `err2K`. -/
theorem err2K_def (a b : Fin 4) :
    err2K a b =
      if ((err2Perm a).1 + 1) % 4 = (err2Perm b).1 ∨ ((err2Perm b).1 + 1) % 4 = (err2Perm a).1
      then 1 else 0 := rfl

/-- Counterexample class proportions for Erratum 2: $\alpha \equiv 1/4$. -/
@[expose] def err2Alpha : Fin 4 → ℚ := fun _ ↦ 1 / 4
/-- Definitional unfolding of `err2Alpha`. -/
theorem err2Alpha_def (a : Fin 4) : err2Alpha a = 1 / 4 := rfl

/-- Counterexample coupling matrix for Erratum 2: $\beta_{ab} \equiv 1$. -/
@[expose] def err2Beta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
/-- Definitional unfolding of `err2Beta`. -/
theorem err2Beta_def (a b : Fin 4) : err2Beta a b = 1 := rfl

/-- `(err2K, err2Alpha)` satisfies `IsFeasibleMultiregular`. -/
theorem err2_feasible : IsFeasibleMultiregular err2K err2Alpha := by
  rw [isFeasibleMultiregular_def]
  refine ⟨?_, fun _ ↦ by norm_num [err2Alpha], ?_, fun a b ↦ ?_⟩
  · let _ : Quiver (Fin 4) := (err2K.map (Nat.cast : ℕ → ℝ)).toQuiver
    have hk02 : err2K 0 2 = 1 := by decide
    have hk21 : err2K 2 1 = 1 := by decide
    have hk13 : err2K 1 3 = 1 := by decide
    have hk30 : err2K 3 0 = 1 := by decide
    have h02 : (0 : Fin 4) ⟶ 2 := PLift.up (by
      change (0 : ℝ) < (err2K 0 2 : ℝ); rw [hk02]; norm_num)
    have h21 : (2 : Fin 4) ⟶ 1 := PLift.up (by
      change (0 : ℝ) < (err2K 2 1 : ℝ); rw [hk21]; norm_num)
    have h13 : (1 : Fin 4) ⟶ 3 := PLift.up (by
      change (0 : ℝ) < (err2K 1 3 : ℝ); rw [hk13]; norm_num)
    have h30 : (3 : Fin 4) ⟶ 0 := PLift.up (by
      change (0 : ℝ) < (err2K 3 0 : ℝ); rw [hk30]; norm_num)
    refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_⟩
    have hlen : ∀ {a b c : Fin 4} (p : Quiver.Path a b) (e : b ⟶ c),
        0 < (p.cons e).length := fun p _ ↦ by
      change 0 < p.length + 1; omega
    fin_cases i <;> fin_cases j
    · exact ⟨(((Quiver.Path.nil.cons h02).cons h21).cons h13).cons h30, hlen _ _⟩
    · exact ⟨(Quiver.Path.nil.cons h02).cons h21, hlen _ _⟩
    · exact ⟨Quiver.Path.nil.cons h02, hlen _ _⟩
    · exact ⟨((Quiver.Path.nil.cons h02).cons h21).cons h13, hlen _ _⟩
    · exact ⟨(Quiver.Path.nil.cons h13).cons h30, hlen _ _⟩
    · exact ⟨(((Quiver.Path.nil.cons h13).cons h30).cons h02).cons h21, hlen _ _⟩
    · exact ⟨((Quiver.Path.nil.cons h13).cons h30).cons h02, hlen _ _⟩
    · exact ⟨Quiver.Path.nil.cons h13, hlen _ _⟩
    · exact ⟨((Quiver.Path.nil.cons h21).cons h13).cons h30, hlen _ _⟩
    · exact ⟨Quiver.Path.nil.cons h21, hlen _ _⟩
    · exact ⟨(((Quiver.Path.nil.cons h21).cons h13).cons h30).cons h02, hlen _ _⟩
    · exact ⟨(Quiver.Path.nil.cons h21).cons h13, hlen _ _⟩
    · exact ⟨Quiver.Path.nil.cons h30, hlen _ _⟩
    · exact ⟨((Quiver.Path.nil.cons h30).cons h02).cons h21, hlen _ _⟩
    · exact ⟨(Quiver.Path.nil.cons h30).cons h02, hlen _ _⟩
    · exact ⟨(((Quiver.Path.nil.cons h30).cons h02).cons h21).cons h13, hlen _ _⟩
  · rw [Fin.sum_univ_four]; norm_num [err2Alpha]
  · have hsym : err2K a b = err2K b a := by
      simp only [err2K_def]; by_cases h1 : ((err2Perm a).1 + 1) % 4 = (err2Perm b).1 <;>
        by_cases h2 : ((err2Perm b).1 + 1) % 4 = (err2Perm a).1 <;> simp [h1, h2]
    rw [err2Alpha_def, err2Alpha_def, hsym]

/-- `(err2K, err2Beta)` satisfies `IsFerromagneticCoupling`. -/
theorem err2_ferromagnetic : IsFerromagneticCoupling err2K err2Beta := by
  rw [isFerromagneticCoupling_def]
  exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num [err2Beta], fun _ _ ↦ by norm_num [err2Beta]⟩

/-- Every class in `err2K` has total degree $k_a = 2$. -/
theorem err2_classDeg_ge_two (a : Fin 4) : 2 ≤ classDeg err2K a := by
  fin_cases a <;> decide

/-- `err2K` is not literally simply cyclic under the compiled text of Definition
`def: non-cyclic ` (`Draft2.tex:1596–1602`), because `(0, 1)` is $+$-adjacent while
`err2K 0 1 = 0`. -/
theorem err2_not_simplyCyclicLiteral : ¬ IsSimplyCyclicLiteral err2K := by
  intro hlit
  have hplus : IsPlusAdj (0 : Fin 4) 1 := by simp [isPlusAdj_def]
  have hpos : 0 < err2K 0 1 := (hlit.1 0 1).mpr (Or.inl hplus)
  have hzero : err2K 0 1 = 0 := by decide
  omega

/-- Under the repaired relabeling-invariant predicate `IsSimplyCyclic`, `err2K` is simply cyclic
via the transposition `err2Perm = Equiv.swap 1 2`. -/
theorem err2_simplyCyclic : IsSimplyCyclic err2K := by
  rw [isSimplyCyclic_def]
  refine ⟨err2Perm, ?_⟩
  rw [isSimplyCyclicLiteral_def (fun a b ↦ err2K (err2Perm a) (err2Perm b))]
  have hrel : ∀ a b : Fin 4, err2K (err2Perm a) (err2Perm b) =
      if ((a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1) then 1 else 0 := fun a b ↦ by
    have hinv : ∀ x : Fin 4, err2Perm (err2Perm x) = x := fun x ↦ Equiv.swap_apply_self 1 2 x
    simp only [err2K_def, hinv]
  refine ⟨fun a b ↦ ?_, ?_⟩
  · rw [hrel a b, isPlusAdj_def, isMinusAdj_def]
    split_ifs with h <;> simp [h]
  · rintro ⟨a, b, _, _, _, _, h2, _⟩
    rw [hrel a b] at h2
    split_ifs at h2 <;> omega

/-- The non-backtracking matrix `nonBacktrackingMatrix err2K err2Beta` is reducible: its directed
edges split into two disjoint $4$-cycles preserved by `IsStarStep`. -/
theorem err2_nonBacktracking_not_irreducible :
    ¬ (nonBacktrackingMatrix err2K err2Beta).IsIrreducible := by
  intro hirr
  let _ : Quiver (EdgeIdx err2K) := (nonBacktrackingMatrix err2K err2Beta).toQuiver
  let isFwd : EdgeIdx err2K → Prop := fun e ↦ IsPlusAdj (err2Perm e.1.1) (err2Perm e.1.2)
  have hstep_fwd : ∀ {e₁ e₂ : EdgeIdx err2K},
      IsStarStep err2K e₁ e₂ → isFwd e₁ → isFwd e₂ := by
    intro e₁ e₂ hstep hf1
    rw [isStarStep_def] at hstep
    obtain ⟨heq, hcond⟩ := hstep
    have hle1 : err2K e₁.1.1 e₂.1.1 ≤ 1 := by
      simp only [err2K_def]; split_ifs <;> omega
    have hbc : e₁.1.2 ≠ e₂.1.1 := hcond.resolve_right (by omega)
    have hne2 : err2K e₂.1.1 e₂.1.2 ≠ 0 := e₂.2
    rw [err2K_def] at hne2
    have hor : ((err2Perm e₂.1.1).1 + 1) % 4 = (err2Perm e₂.1.2).1 ∨
        ((err2Perm e₂.1.2).1 + 1) % 4 = (err2Perm e₂.1.1).1 := by
      by_contra hnot; simp [hnot] at hne2
    rcases hor with hplus | hminus
    · exact hplus
    · rw [← heq] at hminus
      have hf1' : ((err2Perm e₁.1.1).1 + 1) % 4 = (err2Perm e₁.1.2).1 := hf1
      have hval : (err2Perm e₁.1.2).1 = (err2Perm e₂.1.1).1 := hf1'.symm.trans hminus
      exact absurd (err2Perm.injective (Fin.ext hval)) hbc
  have hpath_fwd : ∀ {x y : EdgeIdx err2K}, Quiver.Path x y → isFwd x → isFwd y := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | @cons b c _ step ih =>
      have hpos : 0 < nonBacktrackingMatrix err2K err2Beta b c := step.down
      have hstar : IsStarStep err2K b c :=
        (isStarStep_iff_nonBacktracking_pos err2_feasible.k_ne_zero_iff err2_ferromagnetic b c).mpr
          hpos
      exact hstep_fwd hstar ih
  let e02 : EdgeIdx err2K := ⟨(0, 2), by decide⟩
  let e20 : EdgeIdx err2K := ⟨(2, 0), by decide⟩
  have hf02 : isFwd e02 := by
    change IsPlusAdj (err2Perm 0) (err2Perm 2)
    rw [isPlusAdj_def]
    decide
  have hnf20 : ¬ isFwd e20 := by
    change ¬ IsPlusAdj (err2Perm 2) (err2Perm 0)
    rw [isPlusAdj_def]
    decide
  obtain ⟨p, _⟩ := hirr.connected e02 e20
  exact hnf20 (hpath_fwd p hf02)

/-- Complete verified counterexample to the literal compiled statement of Lemma
`lemma: irreducibility of M` (`Draft2.tex:1033`) under Definition `def: non-cyclic `
(`Draft2.tex:1596–1602`, `arXiv:2403.14307v1`): all standing hypotheses and
`¬ IsSimplyCyclicLiteral err2K` hold, yet `nonBacktrackingMatrix err2K err2Beta` is reducible,
whereas the repaired relabeling-invariant predicate `IsSimplyCyclic err2K` holds. -/
theorem err2_counterexample_lemma_irreducibility :
    IsFeasibleMultiregular err2K err2Alpha ∧
    IsFerromagneticCoupling err2K err2Beta ∧
    (∀ a : Fin 4, 2 ≤ classDeg err2K a) ∧
    ¬ IsSimplyCyclicLiteral err2K ∧
    ¬ (nonBacktrackingMatrix err2K err2Beta).IsIrreducible ∧
    IsSimplyCyclic err2K :=
  ⟨err2_feasible, err2_ferromagnetic, err2_classDeg_ge_two, err2_not_simplyCyclicLiteral,
    err2_nonBacktracking_not_irreducible, err2_simplyCyclic⟩

end Erratum2

/-! ### 3. Erratum 3: Corollary `prop: zero fields rho(M)>1` part (ii) (`Draft2.tex:1023`) -/

section Erratum3

/-- Counterexample degree matrix for Erratum 3: $k = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$.
-/
@[expose] def err3K : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 3 else 1
/-- Definitional unfolding of `err3K`. -/
theorem err3K_def (i j : Fin 2) : err3K i j = if i = j then 3 else 1 := rfl

/-- Counterexample class proportions for Erratum 3: $\alpha = (1/2, 1/2)$. -/
@[expose] def err3Alpha : Fin 2 → ℚ := fun _ ↦ 1 / 2
/-- Definitional unfolding of `err3Alpha`. -/
theorem err3Alpha_def (i : Fin 2) : err3Alpha i = 1 / 2 := rfl

/-- Counterexample coupling matrix for Erratum 3: strong intra-class coupling $\beta_{aa} = 2$ and
weak inter-class coupling $\beta_{ab} = 1/10$ ($a \neq b$). -/
@[expose] noncomputable def err3Beta : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1 / 10
/-- Definitional unfolding of `err3Beta`. -/
theorem err3Beta_def (i j : Fin 2) : err3Beta i j = if i = j then 2 else 1 / 10 := rfl

private lemma err3K_ne_zero (i j : Fin 2) : err3K i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- `(err3K, err3Alpha)` satisfies `IsFeasibleMultiregular`. -/
theorem err3_feasible : IsFeasibleMultiregular err3K err3Alpha := by
  rw [isFeasibleMultiregular_def]
  refine ⟨?_, fun _ ↦ by norm_num [err3Alpha], ?_, fun a b ↦ ?_⟩
  · let _ : Quiver (Fin 2) := (err3K.map (Nat.cast : ℕ → ℝ)).toQuiver
    refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_⟩
    have hpos : (0 : ℝ) < (err3K.map (Nat.cast : ℕ → ℝ)) i j := by
      simp only [Matrix.map_apply, Nat.cast_pos]
      exact Nat.pos_of_ne_zero (err3K_ne_zero i j)
    refine ⟨Quiver.Path.nil.cons (PLift.up hpos), ?_⟩
    change 0 < (Quiver.Path.nil.length) + 1
    omega
  · rw [Fin.sum_univ_two]; norm_num [err3Alpha]
  · fin_cases a <;> fin_cases b <;> norm_num [err3K, err3Alpha]

/-- `(err3K, err3Beta)` satisfies `IsFerromagneticCoupling`. -/
theorem err3_ferromagnetic : IsFerromagneticCoupling err3K err3Beta := by
  rw [isFerromagneticCoupling_def]
  refine ⟨fun a b ↦ ?_, fun a b _ ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> norm_num [err3Beta]
  · fin_cases a <;> fin_cases b <;> norm_num [err3Beta]
  · fin_cases a <;> fin_cases b <;> norm_num [err3Beta]

/-- Every class in `err3K` has total degree $k_a = 4 \ge 2$. -/
theorem err3_classDeg_ge_two (a : Fin 2) : 2 ≤ classDeg err3K a := by
  fin_cases a <;> decide

/-- `err3K` is not simply cyclic (it contains self-loops $k_{aa} = 3 > 0$). -/
theorem err3_not_simplyCyclic : ¬ IsSimplyCyclic err3K := by
  rintro ⟨σ, hlit⟩
  have hpos : 0 < err3K (σ 0) (σ 0) := Nat.pos_of_ne_zero (err3K_ne_zero (σ 0) (σ 0))
  have hadj := (hlit.1 0 0).mp hpos
  simp [isPlusAdj_def, isMinusAdj_def] at hadj

/-- The Erratum 3 model is strictly supercritical: $\rho(\boldsymbol{M}) \ge 3/2 > 1$. -/
theorem err3_spectralRadius_gt_one : 1 < nonBacktrackingSpectralRadius err3K err3Beta := by
  have _ : Nonempty (EdgeIdx err3K) := err3_feasible.nonempty_edgeIdx
  have hnn := nonBacktrackingMatrix_nonneg err3K err3_ferromagnetic.nonneg
  obtain ⟨r, hr_nn, hρM, _, _, _, _⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hnn
  have h1_ne : (fun _ : EdgeIdx err3K ↦ (1 : ℝ)) ≠ 0 := by
    intro h0; simpa using congrFun h0 ⟨(0, 0), err3K_ne_zero 0 0⟩
  have hlow : (3 / 2 : ℝ) • (fun _ : EdgeIdx err3K ↦ (1 : ℝ)) ≤
      nonBacktrackingMatrix err3K err3Beta *ᵥ fun _ ↦ (1 : ℝ) := by
    rintro ⟨⟨a, b⟩, hab⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_one, nonBacktrackingMatrix_mulVec, Fin.sum_univ_two]
    have ht2 := three_quarters_lt_tanh_two
    have ht10 : 0 ≤ Real.tanh (1 / 10 : ℝ) := Real.tanh_nonneg (by norm_num)
    fin_cases a <;> fin_cases b <;>
      simp [err3K_def, err3Beta_def] <;> linarith
  have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hnn
    (fun _ ↦ zero_le_one) h1_ne hlow
  rw [hρM] at hle
  have hr_ge : (3 / 2 : ℝ) ≤ r := (ENNReal.ofReal_le_ofReal_iff hr_nn).mp hle
  rw [nonBacktrackingSpectralRadius_def, hρM, ENNReal.toReal_ofReal hr_nn]
  linarith

/-- Existence of a mixed-sign fixed point $\boldsymbol{z}^*$ of the zero-field BP recursion for
`(err3K, err3Beta)` with $z^*_{(0, 0)} > 0$ and $z^*_{(1, 1)} < 0$, obtained via the intermediate
value theorem on $[1, 5]$. -/
theorem err3_exists_mixed_sign_fixedPoint :
    ∃ z : EdgeIdx err3K → ℝ,
      IsBPFixedPoint err3K err3Beta 0 z ∧
      0 < z ⟨(0, 0), by decide⟩ ∧
      z ⟨(1, 1), by decide⟩ < 0 := by
  let g : ℝ → ℝ := fun u ↦ 2 * cavityF 2 u - cavityF (1 / 10) (3 * cavityF 2 u) - u
  have hg_cont : Continuous g :=
    ((continuous_const.mul (continuous_cavityF 2)).sub
      ((continuous_cavityF (1 / 10)).comp (continuous_const.mul (continuous_cavityF 2)))).sub
      continuous_id
  have hg1 : 0 < g 1 := by
    have h1 := eleven_twentieths_lt_cavityF_two_one
    have h2 : cavityF (1 / 10) (3 * cavityF 2 1) ≤ 1 / 10 :=
      (le_abs_self _).trans (abs_cavityF_le (by norm_num) _)
    dsimp only [g]; linarith
  have hg5 : g 5 < 0 := by
    have h1 : cavityF 2 5 ≤ 2 := (le_abs_self _).trans (abs_cavityF_le (by norm_num) _)
    have h2 : 0 ≤ cavityF (1 / 10) (3 * cavityF 2 5) :=
      cavityF_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (cavityF_nonneg (by norm_num) (by norm_num)))
    dsimp only [g]; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g 5) (g 1) := ⟨hg5.le, hg1.le⟩
  obtain ⟨u, ⟨hu1, _⟩, hgu⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 5) hg_cont.continuousOn hmem
  have hu_eq : 2 * cavityF 2 u - cavityF (1 / 10) (3 * cavityF 2 u) = u := by
    dsimp only [g] at hgu; linarith
  let zStar : EdgeIdx err3K → ℝ := fun e ↦
    if e.1.1 = 0 then
      if e.1.2 = 0 then u else 3 * cavityF 2 u
    else
      if e.1.2 = 0 then -(3 * cavityF 2 u) else -u
  refine ⟨zStar, ?_, ?_, ?_⟩
  · rw [isBPFixedPoint_iff]
    rintro ⟨⟨a, b⟩, hab⟩
    rw [bpStep_def, Pi.zero_apply, zero_add, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [zStar, err3K_def, err3Beta_def, cavityF_neg_right] <;> linarith
  · change 0 < zStar ⟨(0, 0), by decide⟩
    simp only [zStar, ↓reduceIte]; linarith
  · change zStar ⟨(1, 1), by decide⟩ < 0
    simp only [zStar, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; linarith

/-- The zero-field BP recursion for `(err3K, err3Beta)` admits at least $5$ pairwise distinct
fixed points: $\bar{\boldsymbol{z}}^+, \boldsymbol{0}, -\bar{\boldsymbol{z}}^+, \boldsymbol{z}^*,
-\boldsymbol{z}^*$. -/
theorem err3_exists_five_distinct_fixedPoints :
    ∃ f : Fin 5 → EdgeIdx err3K → ℝ,
      Function.Injective f ∧ ∀ i : Fin 5, IsBPFixedPoint err3K err3Beta 0 (f i) := by
  have hsup := bp_zero_fields_supercritical err3_feasible err3_ferromagnetic err3_classDeg_ge_two
    err3_not_simplyCyclic err3_spectralRadius_gt_one
  set zPos : EdgeIdx err3K → ℝ := bpLimit err3K err3Beta 0 (fun _ ↦ ⊤)
  have hzPos_fp : IsBPFixedPoint err3K err3Beta 0 zPos := hsup.1
  have hzPos_pos : ∀ e, 0 < zPos e := hsup.2.1
  have h0_fp : IsBPFixedPoint err3K err3Beta 0 0 := hsup.2.2.1
  have hzNeg_fp : IsBPFixedPoint err3K err3Beta 0 (-zPos) := hsup.2.2.2.1
  obtain ⟨zStar, hzStar_fp, hzStar_00, hzStar_11⟩ := err3_exists_mixed_sign_fixedPoint
  have hzStarNeg_fp : IsBPFixedPoint err3K err3Beta 0 (-zStar) := by
    rw [isBPFixedPoint_def] at hzStar_fp ⊢
    simpa only [neg_zero, hzStar_fp] using bpStep_neg err3K err3Beta 0 zStar
  let e00 : EdgeIdx err3K := ⟨(0, 0), by decide⟩
  let e11 : EdgeIdx err3K := ⟨(1, 1), by decide⟩
  have h00_pos : 0 < zPos e00 := hzPos_pos e00
  have h11_pos : 0 < zPos e11 := hzPos_pos e11
  let f : Fin 5 → EdgeIdx err3K → ℝ
    | ⟨0, _⟩ => zPos
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -zPos
    | ⟨3, _⟩ => zStar
    | ⟨4, _⟩ => -zStar
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have h00 : f i e00 = f j e00 := congrFun hij e00
    have h11 : f i e11 = f j e11 := congrFun hij e11
    fin_cases i <;> fin_cases j <;> simp [f] at h00 h11 ⊢ <;> linarith
  · intro i
    fin_cases i
    · exact hzPos_fp
    · exact h0_fp
    · exact hzNeg_fp
    · exact hzStar_fp
    · exact hzStarNeg_fp

/-- Direct refutation of the "exactly $3$ fixed points" claim in Corollary
`prop: zero fields rho(M)>1` part (ii) (`Draft2.tex:1023`): no three vectors exhaust the
zero-field BP fixed points of `(err3K, err3Beta)`. -/
theorem err3_not_at_most_three_fixedPoints :
    ¬ ∃ z₁ z₂ z₃ : EdgeIdx err3K → ℝ,
      ∀ z : EdgeIdx err3K → ℝ, IsBPFixedPoint err3K err3Beta 0 z → z = z₁ ∨ z = z₂ ∨ z = z₃ := by
  classical
  rintro ⟨z₁, z₂, z₃, hexhaust⟩
  obtain ⟨f, hinj, hfp⟩ := err3_exists_five_distinct_fixedPoints
  have hsub : Finset.univ.image f ⊆ ({z₁, z₂, z₃} : Finset (EdgeIdx err3K → ℝ)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rcases hexhaust (f i) (hfp i) with h | h | h <;> simp [h]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  have hle3 : ({z₁, z₂, z₃} : Finset (EdgeIdx err3K → ℝ)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  omega

/-- Complete verified counterexample to the literal "exactly $3$ fixed points" assertion of
Corollary `prop: zero fields rho(M)>1` part (ii) (`Draft2.tex:1023`, `arXiv:2403.14307v1`):
all standing and supercritical hypotheses hold, yet at least $5$ distinct zero-field BP fixed
points exist. -/
theorem err3_counterexample_zero_fields_supercritical :
    IsFeasibleMultiregular err3K err3Alpha ∧
    IsFerromagneticCoupling err3K err3Beta ∧
    (∀ a : Fin 2, 2 ≤ classDeg err3K a) ∧
    ¬ IsSimplyCyclic err3K ∧
    1 < nonBacktrackingSpectralRadius err3K err3Beta ∧
    (∃ f : Fin 5 → EdgeIdx err3K → ℝ,
      Function.Injective f ∧ ∀ i : Fin 5, IsBPFixedPoint err3K err3Beta 0 (f i)) ∧
    ¬ ∃ z₁ z₂ z₃ : EdgeIdx err3K → ℝ,
      ∀ z : EdgeIdx err3K → ℝ, IsBPFixedPoint err3K err3Beta 0 z → z = z₁ ∨ z = z₂ ∨ z = z₃ :=
  ⟨err3_feasible, err3_ferromagnetic, err3_classDeg_ge_two, err3_not_simplyCyclic,
    err3_spectralRadius_gt_one, err3_exists_five_distinct_fixedPoints,
    err3_not_at_most_three_fixedPoints⟩

end Erratum3

end Papers.arxiv_2403_14307
