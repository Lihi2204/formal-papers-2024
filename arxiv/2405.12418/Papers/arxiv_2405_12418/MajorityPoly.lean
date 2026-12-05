module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Majority Update Kernel, Bernstein Polynomial, and Interval Iteration Limits

Binomial majority kernel $f_m(k)$, Bernstein update polynomial $g_m(x)$, first and second
Bernstein derivative formulas, symmetry and monotonicity properties on $[0, 1]$, and monotone
interval-iteration convergence theorems for learning models with absolute majority update policy
on rooted regular trees (`arXiv:2405.12418v1`).

## Main declarations

- Tie-breaking majority weight:
  `majorityTieWeight`, `majorityTieWeight_def`, `majorityTieWeight_swap`, `majorityTieWeight_mono`.
- Binomial majority kernel $f_m(k)$:
  `majorityKernel`, `majorityKernel_def`, `majorityKernel_eq_integral`, `majorityKernel_eq_sum`,
  `majorityKernel_eq_hypercube_sum`, `majorityKernel_le_succ`, `monotoneOn_majorityKernel`,
  `majorityKernel_zero`, `majorityKernel_self`, `majorityKernel_symm`,
  `majorityKernel_two_mul_half`, `majorityKernel_zero_zero`, `majorityKernel_one_one`,
  `majorityKernel_one_left`.
- Majority update polynomial $g_m(x)$ and Bernstein derivatives:
  `majorityPoly`, `majorityPoly_def`, `majorityPoly_eval_zero`, `majorityPoly_eval_one`,
  `mapsTo_majorityPoly_Icc`, `hasDerivAt_majorityPoly`, `deriv_majorityPoly`,
  `hasDerivAt_deriv_majorityPoly`, `deriv_deriv_majorityPoly`, `deriv_majorityPoly_nonneg`,
  `monotoneOn_majorityPoly`, `majorityPoly_one_sub`, `majorityPoly_half`,
  `majorityPoly_fixedPt_one_sub_iff`, `deriv_majorityPoly_one_sub`,
  `deriv_deriv_majorityPoly_one_sub`, `majorityPoly_zero_zero`, `fixedPts_majorityPoly_zero_zero`.
- Monotone interval-iteration convergence:
  `tendsto_orbit_of_monotoneOn_unique_fixedPt`, `tendsto_orbit_majorityPoly_of_unique_fixedPt`,
  `tendsto_orbit_of_strictMonoOn_three_fixedPts`,
  `tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv`,
  `exists_strictMonoOn_three_fixedPts_not_tendsto_left`,
  `tendsto_orbit_of_monotoneOn_two_fixedPts`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`):
  - `\label{g_{m}^{abs}}`: `majorityPoly`, `majorityPoly_eval_zero`, `majorityPoly_eval_one`,
    `mapsTo_majorityPoly_Icc`.
  - `\label{f_{m}^{abs}}`: `majorityTieWeight`, `majorityKernel`, `majorityKernel_eq_sum`,
    `majorityKernel_eq_hypercube_sum`, `majorityKernel_le_succ`, `monotoneOn_majorityKernel`.
  - `\label{rem:unique_fixed_point_attractive}`: `tendsto_orbit_of_monotoneOn_unique_fixedPt`,
    `tendsto_orbit_majorityPoly_of_unique_fixedPt`.
  - `\label{symm_cond}`: `majorityKernel_symm`, `majorityKernel_two_mul_half`,
    `majorityPoly_one_sub`, `majorityPoly_half`, `majorityPoly_fixedPt_one_sub_iff`.
  - `\label{rem:p=0}`: `majorityKernel_zero_zero`, `majorityPoly_zero_zero`,
    `fixedPts_majorityPoly_zero_zero`.
  - `\label{g'(x)}`: `hasDerivAt_majorityPoly`, `deriv_majorityPoly`, `deriv_majorityPoly_nonneg`,
    `monotoneOn_majorityPoly`.
  - `\label{g''(x)}`: `hasDerivAt_deriv_majorityPoly`, `deriv_deriv_majorityPoly`.
  - `\label{lem:increasing_function_limits}`: `tendsto_orbit_of_strictMonoOn_three_fixedPts`,
    `tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv`,
    `exists_strictMonoOn_three_fixedPts_not_tendsto_left`,
    `tendsto_orbit_of_monotoneOn_two_fixedPts`.

## Formalization Notes

- `Fourth_draft.tex`, `\label{lem:increasing_function_limits}` (`arXiv:2405.12418v1`,
  lines 677–692): The statement omits a sign or transversality hypothesis separating the three
  fixed points $\alpha_1 < \alpha_2 < \alpha_3$, while its proof implicitly assumes $h(x) < x$ on
  $(\alpha_1, \alpha_2)$ and $x < h(x)$ on $(\alpha_2, \alpha_3)$. Without such a hypothesis,
  $\alpha_1$ or $\alpha_2$ may be a tangent fixed point with $x < h(x)$ on $(\alpha_1, \alpha_2)$,
  so orbits starting in $(\alpha_1, \alpha_2) \subseteq [0, \alpha_2)$ converge to $\alpha_2$
  rather than $\alpha_1$ (`exists_strictMonoOn_three_fixedPts_not_tendsto_left`). Both applications
  in the paper satisfy $h(x) < x$ on $(\alpha_1, \alpha_2)$ and $x < h(x)$ on $(\alpha_2, \alpha_3)$
  (and in particular $h'(\alpha_2) > 1$); `tendsto_orbit_of_strictMonoOn_three_fixedPts` and
  `tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv` establish the repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

/-! ### 1. Majority Tie-Breaking Weight -/

/-- Fair-coin tie-breaking weight for the absolute majority update rule: $1$ when $a > b$,
$1 / 2$ when $a = b$, and $0$ when $a < b$. -/
noncomputable def majorityTieWeight (a b : ℕ) : ℝ :=
  if b < a then 1 else if a = b then 1 / 2 else 0

/-- Definitional unfolding of `majorityTieWeight`. -/
lemma majorityTieWeight_def (a b : ℕ) :
    majorityTieWeight a b = if b < a then 1 else if a = b then 1 / 2 else 0 := rfl

@[simp, grind =]
lemma majorityTieWeight_of_lt {a b : ℕ} (h : b < a) : majorityTieWeight a b = 1 := by
  simp [majorityTieWeight_def, h]

@[simp, grind =]
lemma majorityTieWeight_self (a : ℕ) : majorityTieWeight a a = 2⁻¹ := by
  norm_num [majorityTieWeight_def]

lemma majorityTieWeight_eq_half_of_eq {a b : ℕ} (h : a = b) :
    majorityTieWeight a b = 1 / 2 := by
  subst h
  norm_num [majorityTieWeight_def]

@[simp, grind =]
lemma majorityTieWeight_of_gt {a b : ℕ} (h : a < b) : majorityTieWeight a b = 0 := by
  have hnotlt : ¬ b < a := Nat.not_lt.mpr h.le
  simp [majorityTieWeight_def, hnotlt, h.ne]

/-- Swapping the two counts reflects `majorityTieWeight` across $1 / 2$. -/
theorem majorityTieWeight_swap (a b : ℕ) :
    majorityTieWeight b a = 1 - majorityTieWeight a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h]
  · norm_num [majorityTieWeight_def]
  · simp [h]

/-- `majorityTieWeight` is nonnegative for all count pairs. -/
theorem majorityTieWeight_nonneg (a b : ℕ) : 0 ≤ majorityTieWeight a b := by
  rw [majorityTieWeight_def]
  split_ifs <;> norm_num

/-- `majorityTieWeight` is bounded above by $1$ for all count pairs. -/
theorem majorityTieWeight_le_one (a b : ℕ) : majorityTieWeight a b ≤ 1 := by
  rw [majorityTieWeight_def]
  split_ifs <;> norm_num

/-- `majorityTieWeight a b` is monotone in `a` and antitone in `b`. -/
theorem majorityTieWeight_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    majorityTieWeight a₁ b₁ ≤ majorityTieWeight a₂ b₂ := by
  rcases lt_trichotomy b₁ a₁ with h₁ | rfl | h₁
  · have h₂ : b₂ < a₂ := lt_of_le_of_lt hb (lt_of_lt_of_le h₁ ha)
    simp [h₁, h₂]
  · rcases eq_or_lt_of_le (le_trans hb ha) with h₂ | h₂
    · rw [majorityTieWeight_self, majorityTieWeight_eq_half_of_eq h₂.symm]
      norm_num
    · rw [majorityTieWeight_self, majorityTieWeight_of_lt h₂]
      norm_num
  · rw [majorityTieWeight_of_gt h₁]
    exact majorityTieWeight_nonneg a₂ b₂

/-! ### 2. Binomial Majority Kernel $f_m(k)$ -/

/-- Binomial majority kernel
$f_m(k) = \mathbb{P}[A_k > B_{m-k}] + \frac{1}{2}\mathbb{P}[A_k = B_{m-k}]$
for independent $A_k \sim \mathrm{Binomial}(k, p_B)$ and
$B_{m-k} \sim \mathrm{Binomial}(m - k, p_R)$. -/
noncomputable def majorityKernel (m : ℕ) (pB pR : unitInterval) (k : ℕ) : ℝ :=
  ((binomial k pB).prod (binomial (m - k) pR)).real {ab : ℕ × ℕ | ab.2 < ab.1} +
    (1 / 2 : ℝ) * ((binomial k pB).prod (binomial (m - k) pR)).real {ab : ℕ × ℕ | ab.1 = ab.2}

/-- Definitional unfolding of `majorityKernel`. -/
lemma majorityKernel_def (m : ℕ) (pB pR : unitInterval) (k : ℕ) :
    majorityKernel m pB pR k =
      ((binomial k pB).prod (binomial (m - k) pR)).real {ab : ℕ × ℕ | ab.2 < ab.1} +
        (1 / 2 : ℝ) *
          ((binomial k pB).prod (binomial (m - k) pR)).real {ab : ℕ × ℕ | ab.1 = ab.2} := rfl

private lemma majorityTieWeight_eq_indicator_add (ab : ℕ × ℕ) :
    majorityTieWeight ab.1 ab.2 =
      ({xy : ℕ × ℕ | xy.2 < xy.1} : Set (ℕ × ℕ)).indicator 1 ab +
        (1 / 2 : ℝ) * ({xy : ℕ × ℕ | xy.1 = xy.2} : Set (ℕ × ℕ)).indicator 1 ab := by
  rcases lt_trichotomy ab.1 ab.2 with h | h | h
  · have hnotlt : ¬ ab.2 < ab.1 := Nat.not_lt.mpr h.le
    simp [majorityTieWeight_of_gt h, Set.indicator_of_notMem, hnotlt, h.ne]
  · simp [h]
  · simp [h, h.ne']

private lemma integrable_majorityTieWeight_prod (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun ab : ℕ × ℕ ↦ majorityTieWeight ab.1 ab.2) (μ.prod ν) := by
  refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    (Eventually.of_forall fun ab ↦ ?_)
  rw [Real.norm_of_nonneg (majorityTieWeight_nonneg ab.1 ab.2)]
  exact majorityTieWeight_le_one ab.1 ab.2

/-- Integral representation of `majorityKernel` against the product binomial measure
$\mathrm{Bin}(k, p_B) \otimes \mathrm{Bin}(m - k, p_R)$. -/
theorem majorityKernel_eq_integral (m : ℕ) (pB pR : unitInterval) (k : ℕ) :
    majorityKernel m pB pR k =
      ∫ ab, majorityTieWeight ab.1 ab.2 ∂((binomial k pB).prod (binomial (m - k) pR)) := by
  let μ := (binomial k pB).prod (binomial (m - k) pR)
  have hS₁ : MeasurableSet ({xy : ℕ × ℕ | xy.2 < xy.1} : Set (ℕ × ℕ)) := .of_discrete
  have hS₂ : MeasurableSet ({xy : ℕ × ℕ | xy.1 = xy.2} : Set (ℕ × ℕ)) := .of_discrete
  have hint₁ : Integrable (({xy : ℕ × ℕ | xy.2 < xy.1} : Set (ℕ × ℕ)).indicator (1 : ℕ × ℕ → ℝ))
      μ := (integrable_const (1 : ℝ)).indicator hS₁
  have hint₂ : Integrable (({xy : ℕ × ℕ | xy.1 = xy.2} : Set (ℕ × ℕ)).indicator (1 : ℕ × ℕ → ℝ))
      μ := (integrable_const (1 : ℝ)).indicator hS₂
  calc
    majorityKernel m pB pR k
      = (∫ ab, ({xy : ℕ × ℕ | xy.2 < xy.1} : Set (ℕ × ℕ)).indicator 1 ab ∂μ) +
          (1 / 2 : ℝ) * ∫ ab, ({xy : ℕ × ℕ | xy.1 = xy.2} : Set (ℕ × ℕ)).indicator 1 ab ∂μ := by
        rw [majorityKernel_def, integral_indicator_one hS₁, integral_indicator_one hS₂]
    _ = ∫ ab, (({xy : ℕ × ℕ | xy.2 < xy.1} : Set (ℕ × ℕ)).indicator 1 ab +
          (1 / 2 : ℝ) * ({xy : ℕ × ℕ | xy.1 = xy.2} : Set (ℕ × ℕ)).indicator 1 ab) ∂μ := by
        rw [← integral_const_mul, ← integral_add hint₁ (hint₂.const_mul _)]
    _ = ∫ ab, majorityTieWeight ab.1 ab.2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ab ↦ ?_)
        exact (majorityTieWeight_eq_indicator_add ab).symm

/-- Explicit double-sum expansion of `majorityKernel` over binomial point masses. -/
theorem majorityKernel_eq_sum (m : ℕ) (pB pR : unitInterval) (k : ℕ) :
    majorityKernel m pB pR k =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (m - k + 1),
        majorityTieWeight a b *
          ((k.choose a : ℝ) * (pB : ℝ) ^ a * (1 - (pB : ℝ)) ^ (k - a)) *
          (((m - k).choose b : ℝ) * (pR : ℝ) ^ b * (1 - (pR : ℝ)) ^ (m - k - b)) := by
  rw [majorityKernel_eq_integral,
    integral_prod _ (integrable_majorityTieWeight_prod _ _)]
  simp_rw [integral_binomial, ← Nat.range_succ_eq_Iic, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma sum_bool_hypercube_bernoulli (n : ℕ) (q : ℝ) (φ : ℕ → ℝ) :
    (∑ y : Fin n → Bool,
      φ (∑ i : Fin n, if y i then 1 else 0) *
        ∏ i : Fin n, (if y i then q else 1 - q)) =
      ∑ a ∈ Finset.range (n + 1),
        φ a * ((n.choose a : ℝ) * q ^ a * (1 - q) ^ (n - a)) := by
  let S : (Fin n → Bool) → Finset (Fin n) := fun y ↦ Finset.univ.filter fun i ↦ y i = true
  have hcount : ∀ y : Fin n → Bool, (∑ i : Fin n, if y i then 1 else 0) = (S y).card := by
    intro y; simp [S]
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
      (S y).card ∈ Finset.range (n + 1) := by
    intro y _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ (S y)).trans_eq (Fintype.card_fin n)
  simp_rw [hcount]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at ha
  have hprod : ∀ y : Fin n → Bool, (S y).card = a →
      (∏ i : Fin n, (if y i then q else 1 - q)) = q ^ a * (1 - q) ^ (n - a) := by
    intro y hy
    rw [Finset.prod_ite]
    have hcomp : (Finset.univ.filter fun x : Fin n ↦ ¬y x = true) = (S y)ᶜ := by
      ext i; simp [S]
    rw [Finset.prod_const, Finset.prod_const, hcomp, Finset.card_compl, Fintype.card_fin, hy]
  have hterm : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ (S y).card = a),
      φ (S y).card * ∏ i : Fin n, (if y i then q else 1 - q)) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ (S y).card = a),
        φ a * (q ^ a * (1 - q) ^ (n - a)) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    rw [hy.2, hprod y hy.2]
  rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun y : Fin n → Bool ↦ (S y).card = a)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard a).card := by
    refine Finset.card_bij (fun y _ ↦ S y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy.2⟩
    · intro y₁ _ y₂ _ hEq
      funext i
      have hmem := Finset.ext_iff.mp hEq i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hy₁ : y₁ i <;> cases hy₂ : y₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, by ext i; simp [S]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hs' : S (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [S]
      rw [hs', hs.2]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

private def finSplitEquiv {m k : ℕ} (hk : k ≤ m) : Fin k ⊕ Fin (m - k) ≃ Fin m where
  toFun
    | .inl i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    | .inr j => ⟨k + j.val, by omega⟩
  invFun i := if hi : i.val < k then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - k, by omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr j => by
      have hnot : ¬ k + j.val < k := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv i := by
    dsimp only
    split_ifs with hi
    · rfl
    · ext; dsimp; omega

/-- Hypercube product-Bernoulli representation of `majorityKernel` over configurations
$x : \mathrm{Fin}\, m \to \mathrm{Bool}$ when $k \le m$, where the first $k$ coordinates have
success probability $p_B$ and the remaining $m - k$ coordinates have success probability $p_R$. -/
theorem majorityKernel_eq_hypercube_sum {m k : ℕ} (pB pR : unitInterval) (hk : k ≤ m) :
    majorityKernel m pB pR k =
      ∑ x : Fin m → Bool,
        majorityTieWeight
          (∑ i : Fin m, if i.val < k ∧ x i then 1 else 0)
          (∑ i : Fin m, if k ≤ i.val ∧ x i then 1 else 0) *
        ∏ i : Fin m,
          (if x i then (if i.val < k then (pB : ℝ) else (pR : ℝ))
           else 1 - (if i.val < k then (pB : ℝ) else (pR : ℝ))) := by
  let s := finSplitEquiv hk
  let e : (Fin k → Bool) × (Fin (m - k) → Bool) ≃ (Fin m → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (m - k)) Bool).symm.trans
      (Equiv.arrowCongr s (Equiv.refl Bool))
  have hs_inl : ∀ (y : Fin k → Bool) (z : Fin (m - k) → Bool) (i : Fin k),
      e (y, z) (s (.inl i)) = y i := fun y z i ↦ by
    simp [e, Equiv.arrowCongr]
  have hs_inr : ∀ (y : Fin k → Bool) (z : Fin (m - k) → Bool) (j : Fin (m - k)),
      e (y, z) (s (.inr j)) = z j := fun y z j ↦ by
    simp [e, Equiv.arrowCongr]
  have hsumA : ∀ (y : Fin k → Bool) (z : Fin (m - k) → Bool),
      (∑ i : Fin m, if i.val < k ∧ e (y, z) i then 1 else 0) =
        ∑ i : Fin k, if y i then 1 else 0 := by
    intro y z
    rw [← s.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin k, if (s (.inl i)).val < k ∧ e (y, z) (s (.inl i)) then 1 else 0) =
        ∑ i : Fin k, if y i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (s (.inl i)).val < k := i.isLt
      simp [hi, hs_inl]
    have h2 : (∑ j : Fin (m - k),
        if (s (.inr j)).val < k ∧ e (y, z) (s (.inr j)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ¬ (s (.inr j)).val < k := by dsimp [s, finSplitEquiv]; omega
      simp [hj]
    rw [h1, h2, add_zero]
  have hsumB : ∀ (y : Fin k → Bool) (z : Fin (m - k) → Bool),
      (∑ i : Fin m, if k ≤ i.val ∧ e (y, z) i then 1 else 0) =
        ∑ j : Fin (m - k), if z j then 1 else 0 := by
    intro y z
    rw [← s.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin k, if k ≤ (s (.inl i)).val ∧ e (y, z) (s (.inl i)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ¬ k ≤ (s (.inl i)).val := Nat.not_le.mpr i.isLt
      simp [hi]
    have h2 : (∑ j : Fin (m - k),
        if k ≤ (s (.inr j)).val ∧ e (y, z) (s (.inr j)) then 1 else 0) =
        ∑ j : Fin (m - k), if z j then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : k ≤ (s (.inr j)).val := by dsimp [s, finSplitEquiv]; omega
      simp [hj, hs_inr]
    rw [h1, h2, zero_add]
  have hprod : ∀ (y : Fin k → Bool) (z : Fin (m - k) → Bool),
      (∏ i : Fin m,
        (if e (y, z) i then (if i.val < k then (pB : ℝ) else (pR : ℝ))
         else 1 - (if i.val < k then (pB : ℝ) else (pR : ℝ)))) =
        (∏ i : Fin k, if y i then (pB : ℝ) else 1 - (pB : ℝ)) *
          (∏ j : Fin (m - k), if z j then (pR : ℝ) else 1 - (pR : ℝ)) := by
    intro y z
    rw [← s.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (s (.inl i)).val < k := i.isLt
      simp [hi, hs_inl]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : ¬ (s (.inr j)).val < k := by dsimp [s, finSplitEquiv]; omega
      simp [hj, hs_inr]
  symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [hsumA, hsumB, hprod]
  have hinner : ∀ y : Fin k → Bool,
      (∑ z : Fin (m - k) → Bool,
        majorityTieWeight (∑ i : Fin k, if y i then 1 else 0)
          (∑ j : Fin (m - k), if z j then 1 else 0) *
        ((∏ i : Fin k, if y i then (pB : ℝ) else 1 - (pB : ℝ)) *
          ∏ j : Fin (m - k), if z j then (pR : ℝ) else 1 - (pR : ℝ))) =
        (∑ b ∈ Finset.range (m - k + 1),
          majorityTieWeight (∑ i : Fin k, if y i then 1 else 0) b *
            (((m - k).choose b : ℝ) * (pR : ℝ) ^ b * (1 - (pR : ℝ)) ^ (m - k - b))) *
          ∏ i : Fin k, if y i then (pB : ℝ) else 1 - (pB : ℝ) := by
    intro y
    calc
      _ = (∏ i : Fin k, if y i then (pB : ℝ) else 1 - (pB : ℝ)) *
            ∑ z : Fin (m - k) → Bool,
              majorityTieWeight (∑ i : Fin k, if y i then 1 else 0)
                (∑ j : Fin (m - k), if z j then 1 else 0) *
                ∏ j : Fin (m - k), if z j then (pR : ℝ) else 1 - (pR : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = _ := by rw [sum_bool_hypercube_bernoulli, mul_comm]
  simp_rw [hinner]
  rw [sum_bool_hypercube_bernoulli (n := k) (q := (pB : ℝ))
    (φ := fun a ↦ ∑ b ∈ Finset.range (m - k + 1),
      majorityTieWeight a b *
        (((m - k).choose b : ℝ) * (pR : ℝ) ^ b * (1 - (pR : ℝ)) ^ (m - k - b))),
    majorityKernel_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- `majorityKernel` is nonnegative for all parameters. -/
theorem majorityKernel_nonneg (m : ℕ) (pB pR : unitInterval) (k : ℕ) :
    0 ≤ majorityKernel m pB pR k := by
  rw [majorityKernel_eq_integral]
  exact integral_nonneg fun ab ↦ majorityTieWeight_nonneg ab.1 ab.2

/-- `majorityKernel` is bounded above by $1$ for all parameters. -/
theorem majorityKernel_le_one (m : ℕ) (pB pR : unitInterval) (k : ℕ) :
    majorityKernel m pB pR k ≤ 1 := by
  rw [majorityKernel_eq_integral]
  calc
    (∫ ab, majorityTieWeight ab.1 ab.2 ∂((binomial k pB).prod (binomial (m - k) pR)))
      ≤ ∫ _ab, (1 : ℝ) ∂((binomial k pB).prod (binomial (m - k) pR)) := by
        refine integral_mono (integrable_majorityTieWeight_prod _ _) (integrable_const _) ?_
        exact fun ab ↦ majorityTieWeight_le_one ab.1 ab.2
    _ = 1 := by simp

private def insertCoordEquiv {m : ℕ} (i₀ : Fin m) :
    (Bool × ({i : Fin m // i ≠ i₀} → Bool)) ≃ (Fin m → Bool) where
  toFun bx i := if h : i = i₀ then bx.1 else bx.2 ⟨i, h⟩
  invFun x := (x i₀, fun i ↦ x i.1)
  left_inv := by
    rintro ⟨b, x⟩
    ext
    · simp
    · rename_i j; simp [j.2]
  right_inv x := by
    funext i; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl

/-- Increasing the number of $B$-children from $k$ to $k + 1$ (for $k < m$) weakly increases
the conditional probability `majorityKernel m pB pR` of updating to $B$. -/
theorem majorityKernel_le_succ {m k : ℕ} (pB pR : unitInterval) (hk : k < m) :
    majorityKernel m pB pR k ≤ majorityKernel m pB pR (k + 1) := by
  let i₀ : Fin m := ⟨k, hk⟩
  let e := insertCoordEquiv i₀
  rw [majorityKernel_eq_hypercube_sum pB pR hk.le,
    majorityKernel_eq_hypercube_sum pB pR hk,
    ← Equiv.sum_comp e, ← Equiv.sum_comp e,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let A : ℕ := ∑ j : {i : Fin m // i ≠ i₀}, if j.1.val < k ∧ x j then 1 else 0
  let B : ℕ := ∑ j : {i : Fin m // i ≠ i₀}, if k + 1 ≤ j.1.val ∧ x j then 1 else 0
  let W : ℝ := ∏ j : {i : Fin m // i ≠ i₀},
    (if x j then (if j.1.val < k then (pB : ℝ) else (pR : ℝ))
     else 1 - (if j.1.val < k then (pB : ℝ) else (pR : ℝ)))
  have hW_nonneg : 0 ≤ W := Finset.prod_nonneg fun j _ ↦ by
    split_ifs <;> [exact pB.2.1; exact pR.2.1; exact sub_nonneg.mpr pB.2.2;
      exact sub_nonneg.mpr pR.2.2]
  have hAk : ∀ b : Bool, (∑ i : Fin m, if i.val < k ∧ e (b, x) i then 1 else 0) = A := fun b ↦ by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    have hi₀ : ¬ i₀.val < k := Nat.lt_irrefl k
    simp only [hi₀, false_and, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [e, insertCoordEquiv, j.2]
  have hBk : ∀ b : Bool,
      (∑ i : Fin m, if k ≤ i.val ∧ e (b, x) i then 1 else 0) = (if b then 1 else 0) + B :=
    fun b ↦ by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
      congr 1
      · simp [i₀, e, insertCoordEquiv]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1.val ≠ k := Fin.val_ne_of_ne j.2
        have hiff : k ≤ j.1.val ↔ k + 1 ≤ j.1.val := by omega
        simp [e, insertCoordEquiv, j.2, hiff]
  have hAk1 : ∀ b : Bool,
      (∑ i : Fin m, if i.val < k + 1 ∧ e (b, x) i then 1 else 0) = (if b then 1 else 0) + A :=
    fun b ↦ by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
      congr 1
      · simp [i₀, e, insertCoordEquiv]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1.val ≠ k := Fin.val_ne_of_ne j.2
        have hiff : j.1.val < k + 1 ↔ j.1.val < k := by omega
        simp [e, insertCoordEquiv, j.2, hiff]
  have hBk1 : ∀ b : Bool,
      (∑ i : Fin m, if k + 1 ≤ i.val ∧ e (b, x) i then 1 else 0) = B := fun b ↦ by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    have hi₀ : ¬ k + 1 ≤ i₀.val := by simp [i₀]
    simp only [hi₀, false_and, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [e, insertCoordEquiv, j.2]
  have hPk : ∀ b : Bool,
      (∏ i : Fin m, (if e (b, x) i then (if i.val < k then (pB : ℝ) else (pR : ℝ))
        else 1 - (if i.val < k then (pB : ℝ) else (pR : ℝ)))) =
        (if b then (pR : ℝ) else 1 - (pR : ℝ)) * W := fun b ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    exact congrArg₂ (· * ·) (by simp [i₀, e, insertCoordEquiv])
      (Finset.prod_congr rfl fun j _ ↦ by simp [e, insertCoordEquiv, j.2])
  have hPk1 : ∀ b : Bool,
      (∏ i : Fin m, (if e (b, x) i then (if i.val < k + 1 then (pB : ℝ) else (pR : ℝ))
        else 1 - (if i.val < k + 1 then (pB : ℝ) else (pR : ℝ)))) =
        (if b then (pB : ℝ) else 1 - (pB : ℝ)) * W := fun b ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    refine congrArg₂ (· * ·) (by simp [i₀, e, insertCoordEquiv])
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hj : j.1.val ≠ k := Fin.val_ne_of_ne j.2
    have hiff : j.1.val < k + 1 ↔ j.1.val < k := by omega
    simp [e, insertCoordEquiv, j.2, hiff]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [hAk, hBk, hAk1, hBk1, hPk, hPk1, ↓reduceIte, Bool.false_eq_true, zero_add]
  have hle_B : majorityTieWeight A (1 + B) ≤ majorityTieWeight A B :=
    majorityTieWeight_mono le_rfl (Nat.le_add_left B 1)
  have hle_A : majorityTieWeight A B ≤ majorityTieWeight (1 + A) B :=
    majorityTieWeight_mono (Nat.le_add_left A 1) le_rfl
  have hleft :
      majorityTieWeight A (1 + B) * ((pR : ℝ) * W) +
        majorityTieWeight A B * ((1 - (pR : ℝ)) * W) ≤
      majorityTieWeight A B * W := by
    have hdiff : 0 ≤ (majorityTieWeight A B - majorityTieWeight A (1 + B)) * ((pR : ℝ) * W) :=
      mul_nonneg (sub_nonneg.mpr hle_B) (mul_nonneg pR.2.1 hW_nonneg)
    linarith
  have hright :
      majorityTieWeight A B * W ≤
      majorityTieWeight (1 + A) B * ((pB : ℝ) * W) +
        majorityTieWeight A B * ((1 - (pB : ℝ)) * W) := by
    have hdiff : 0 ≤ (majorityTieWeight (1 + A) B - majorityTieWeight A B) * ((pB : ℝ) * W) :=
      mul_nonneg (sub_nonneg.mpr hle_A) (mul_nonneg pB.2.1 hW_nonneg)
    linarith
  exact hleft.trans hright

/-- `majorityKernel m pB pR` is monotone on $\{0, 1, \dots, m\}$. -/
theorem monotoneOn_majorityKernel (m : ℕ) (pB pR : unitInterval) :
    MonotoneOn (majorityKernel m pB pR) (Set.Iic m) := by
  intro k₁ hk₁ k₂ hk₂ hle
  rw [Set.mem_Iic] at hk₁ hk₂
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans (majorityKernel_le_succ pB pR (by omega))

private lemma sum_choose_mul_pow_mul_one_sub_pow (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = 1 := by
  have h := add_pow x (1 - x) n
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm

/-- At $k = 0$ (all $m$ children in state $R$), `majorityKernel` equals
$\frac{1}{2}(1 - p_R)^m$. -/
@[simp, grind =]
theorem majorityKernel_zero (m : ℕ) (pB pR : unitInterval) :
    majorityKernel m pB pR 0 = (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ m := by
  rw [majorityKernel_eq_sum]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, Nat.sub_zero, mul_one]
  rw [Finset.sum_eq_single 0]
  · norm_num [majorityTieWeight_def]
  · intro b _ hb0
    simp [majorityTieWeight_of_gt (Nat.pos_of_ne_zero hb0)]
  · simp

/-- At $k = m$ (all $m$ children in state $B$), `majorityKernel` equals
$1 - \frac{1}{2}(1 - p_B)^m$. -/
theorem majorityKernel_self (m : ℕ) (pB pR : unitInterval) :
    majorityKernel m pB pR m = 1 - (1 / 2 : ℝ) * (1 - (pB : ℝ)) ^ m := by
  rw [majorityKernel_eq_sum, Nat.sub_self]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, Nat.sub_zero, mul_one]
  have hsplit : ∀ a ∈ Finset.range (m + 1),
      majorityTieWeight a 0 * ((m.choose a : ℝ) * (pB : ℝ) ^ a * (1 - (pB : ℝ)) ^ (m - a)) =
        ((m.choose a : ℝ) * (pB : ℝ) ^ a * (1 - (pB : ℝ)) ^ (m - a)) -
          if a = 0 then (1 / 2 : ℝ) * (1 - (pB : ℝ)) ^ m else 0 := by
    intro a _
    rcases eq_or_ne a 0 with rfl | ha
    · simp
      ring
    · simp [majorityTieWeight_of_lt (Nat.pos_of_ne_zero ha), ha]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
    sum_choose_mul_pow_mul_one_sub_pow, Finset.sum_ite_eq']
  simp

/-- Symmetry criterion: when $p_B = p_R = p$ and $k \le m$,
$f_m(m - k) = 1 - f_m(k)$. -/
theorem majorityKernel_symm {m k : ℕ} (p : unitInterval) (hk : k ≤ m) :
    majorityKernel m p p (m - k) = 1 - majorityKernel m p p k := by
  rw [majorityKernel_eq_integral, majorityKernel_eq_integral, Nat.sub_sub_self hk,
    ← integral_prod_swap]
  let μ := (binomial k p).prod (binomial (m - k) p)
  have hint := integrable_majorityTieWeight_prod (binomial k p) (binomial (m - k) p)
  calc
    (∫ ab : ℕ × ℕ, majorityTieWeight ab.2 ab.1 ∂μ)
      = ∫ ab : ℕ × ℕ, (1 - majorityTieWeight ab.1 ab.2) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ab ↦ majorityTieWeight_swap ab.1 ab.2)
    _ = (∫ _ab : ℕ × ℕ, (1 : ℝ) ∂μ) - ∫ ab : ℕ × ℕ, majorityTieWeight ab.1 ab.2 ∂μ :=
        integral_sub (integrable_const 1) hint
    _ = 1 - ∫ ab : ℕ × ℕ, majorityTieWeight ab.1 ab.2 ∂μ := by simp

/-- At the midpoint $k = n$ of an even degree $m = 2n$ with $p_B = p_R = p$,
`majorityKernel (2 * n) p p n` equals $1 / 2$. -/
theorem majorityKernel_two_mul_half (n : ℕ) (p : unitInterval) :
    majorityKernel (2 * n) p p n = 1 / 2 := by
  have h := majorityKernel_symm (m := 2 * n) (k := n) p (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  linarith

/-- When $p_B = p_R = 0$, both binomial counts are almost surely $0$, so
`majorityKernel m 0 0 k` equals $1 / 2$. -/
theorem majorityKernel_zero_zero (m k : ℕ) : majorityKernel m 0 0 k = 1 / 2 := by
  rw [majorityKernel_eq_sum, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · norm_num [majorityTieWeight_def]
    · intro b _ hb0; simp [zero_pow hb0]
    · simp
  · intro a _ ha0
    exact Finset.sum_eq_zero fun b _ ↦ by simp [zero_pow ha0]
  · simp

/-- When $p_B = p_R = 1$, both binomial counts are deterministic ($A_k = k$ and
$B_{m-k} = m - k$), so `majorityKernel m 1 1 k` equals `majorityTieWeight k (m - k)`. -/
@[simp, grind =]
theorem majorityKernel_one_one (m k : ℕ) :
    majorityKernel m 1 1 k = majorityTieWeight k (m - k) := by
  rw [majorityKernel_eq_sum, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single (m - k)]
    · simp
    · intro b hb hbk
      rw [Finset.mem_range, Nat.lt_succ_iff] at hb
      have hsub : m - k - b ≠ 0 := by omega
      simp [zero_pow hsub]
    · simp
  · intro a ha hak
    rw [Finset.mem_range, Nat.lt_succ_iff] at ha
    have hsub : k - a ≠ 0 := by omega
    exact Finset.sum_eq_zero fun b _ ↦ by simp [zero_pow hsub]
  · simp

/-- When $p_B = 1$, the $B$-count is deterministically $k$, reducing `majorityKernel m 1 pR k`
to a single sum over $b \in \{0, \dots, m - k\}$. -/
theorem majorityKernel_one_left (m : ℕ) (pR : unitInterval) (k : ℕ) :
    majorityKernel m 1 pR k =
      ∑ b ∈ Finset.range (m - k + 1),
        majorityTieWeight k b *
          (((m - k).choose b : ℝ) * (pR : ℝ) ^ b * (1 - (pR : ℝ)) ^ (m - k - b)) := by
  rw [majorityKernel_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro a ha hak
    rw [Finset.mem_range, Nat.lt_succ_iff] at ha
    have hsub : k - a ≠ 0 := by omega
    exact Finset.sum_eq_zero fun b _ ↦ by simp [zero_pow hsub]
  · simp

/-! ### 3. Majority Update Polynomial $g_m(x)$ and Bernstein Derivatives -/

/-- Majority update Bernstein polynomial
$g_m(x) = \sum_{k=0}^{m} f_m(k) \binom{m}{k} x^k (1 - x)^{m - k}$. -/
noncomputable def majorityPoly (m : ℕ) (pB pR : unitInterval) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    majorityKernel m pB pR k * (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)

/-- Definitional unfolding of `majorityPoly`. -/
lemma majorityPoly_def (m : ℕ) (pB pR : unitInterval) (x : ℝ) :
    majorityPoly m pB pR x =
      ∑ k ∈ Finset.range (m + 1),
        majorityKernel m pB pR k * (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) := rfl

/-- Evaluation of `majorityPoly` at $x = 0$. -/
@[simp, grind =]
theorem majorityPoly_eval_zero (m : ℕ) (pB pR : unitInterval) :
    majorityPoly m pB pR 0 = (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ m := by
  rw [majorityPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [zero_pow hk0]
  · simp

/-- Evaluation of `majorityPoly` at $x = 1$. -/
@[simp, grind =]
theorem majorityPoly_eval_one (m : ℕ) (pB pR : unitInterval) :
    majorityPoly m pB pR 1 = 1 - (1 / 2 : ℝ) * (1 - (pB : ℝ)) ^ m := by
  rw [majorityPoly_def, Finset.sum_eq_single m]
  · simp [majorityKernel_self]
  · intro k hk hkm
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hsub : m - k ≠ 0 := by omega
    simp [zero_pow hsub]
  · simp

/-- On $[0, 1]$, `majorityPoly` is nonnegative. -/
theorem majorityPoly_nonneg (m : ℕ) (pB pR : unitInterval) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ majorityPoly m pB pR x := by
  rw [majorityPoly_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity [majorityKernel_nonneg m pB pR k, hx.1, h1x]

/-- On $[0, 1]$, `majorityPoly` is bounded above by $1$. -/
theorem majorityPoly_le_one (m : ℕ) (pB pR : unitInterval) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    majorityPoly m pB pR x ≤ 1 := by
  rw [majorityPoly_def]
  calc
    (∑ k ∈ Finset.range (m + 1),
        majorityKernel m pB pR k * (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k))
      ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hw : 0 ≤ (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) := by
          have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
          positivity [hx.1, h1x]
        calc
          majorityKernel m pB pR k * (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)
            = majorityKernel m pB pR k * ((m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)) := by ring
          _ ≤ 1 * ((m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)) :=
              mul_le_mul_of_nonneg_right (majorityKernel_le_one m pB pR k) hw
          _ = (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) := one_mul _
    _ = 1 := sum_choose_mul_pow_mul_one_sub_pow m x

/-- `majorityPoly m pB pR` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_majorityPoly_Icc (m : ℕ) (pB pR : unitInterval) :
    Set.MapsTo (majorityPoly m pB pR) (Set.Icc 0 1) (Set.Icc 0 1) :=
  fun _ hx ↦ ⟨majorityPoly_nonneg m pB pR hx, majorityPoly_le_one m pB pR hx⟩

private lemma choose_succ_mul_sub_eq (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    (n + 1).choose ℓ * (n + 1 - ℓ) = (n + 1) * n.choose ℓ := by
  have hsub : n + 1 - ℓ = n - ℓ + 1 := by omega
  have hsymm1 : (n + 1).choose ℓ = (n + 1).choose (n + 1 - ℓ) :=
    (Nat.choose_symm (by omega)).symm
  rw [hsymm1, hsub, ← Nat.add_one_mul_choose_eq n (n - ℓ), Nat.choose_symm hℓ]

private lemma hasDerivAt_bernstein_sum (m : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt
      (fun y ↦ ∑ k ∈ Finset.range (m + 1), c k * (m.choose k : ℝ) * y ^ k * (1 - y) ^ (m - k))
      ((m : ℝ) * ∑ ℓ ∈ Finset.range m,
        (c (ℓ + 1) - c ℓ) * ((m - 1).choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (m - 1 - ℓ))
      x := by
  cases m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, mul_one, pow_zero, Nat.sub_self, Nat.cast_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero]
    exact hasDerivAt_const x (c 0)
  | succ n =>
    have hterm : ∀ k ∈ Finset.range (n + 2),
        HasDerivAt
          (fun y ↦ c k * ((n + 1).choose k : ℝ) * y ^ k * (1 - y) ^ (n + 1 - k))
          (c k * ((n + 1).choose k : ℝ) * ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1 - k)) -
            c k * ((n + 1).choose k : ℝ) *
              (x ^ k * ((n + 1 - k : ℕ) : ℝ) * (1 - x) ^ (n + 1 - k - 1)))
          x := by
      intro k _
      have hpow1 : HasDerivAt (fun y : ℝ ↦ y ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
        hasDerivAt_pow k x
      have hpow2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (n + 1 - k))
          (((n + 1 - k : ℕ) : ℝ) * (1 - x) ^ (n + 1 - k - 1) * (-1)) x :=
        ((hasDerivAt_id' x).const_sub 1).fun_pow (n + 1 - k)
      refine ((hpow1.const_mul (c k * ((n + 1).choose k : ℝ))).fun_mul hpow2).congr_deriv ?_
      ring
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_sub_distrib]
    have hfirst :
        (∑ k ∈ Finset.range (n + 2),
          c k * ((n + 1).choose k : ℝ) * ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1 - k))) =
        ∑ ℓ ∈ Finset.range (n + 1),
          (n + 1 : ℝ) * (c (ℓ + 1) * (n.choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (n - ℓ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hchoose : (((n + 1).choose (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) * (n.choose ℓ : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n ℓ).symm
      calc
        c (ℓ + 1) * ((n + 1).choose (ℓ + 1) : ℝ) *
            (((ℓ + 1 : ℕ) : ℝ) * x ^ ℓ * (1 - x) ^ (n - ℓ))
          = c (ℓ + 1) * (((n + 1).choose (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) *
              x ^ ℓ * (1 - x) ^ (n - ℓ) := by ring
        _ = c (ℓ + 1) * (((n + 1 : ℕ) : ℝ) * (n.choose ℓ : ℝ)) *
              x ^ ℓ * (1 - x) ^ (n - ℓ) := by rw [hchoose]
        _ = (n + 1 : ℝ) * (c (ℓ + 1) * (n.choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (n - ℓ)) := by
              push_cast; ring
    have hsecond :
        (∑ k ∈ Finset.range (n + 2),
          c k * ((n + 1).choose k : ℝ) *
            (x ^ k * ((n + 1 - k : ℕ) : ℝ) * (1 - x) ^ (n + 1 - k - 1))) =
        ∑ ℓ ∈ Finset.range (n + 1),
          (n + 1 : ℝ) * (c ℓ * (n.choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (n - ℓ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hℓ
      have hexp : n + 1 - ℓ - 1 = n - ℓ := by omega
      have hchoose : (((n + 1).choose ℓ : ℝ) * ((n + 1 - ℓ : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) * (n.choose ℓ : ℝ) := by
        exact_mod_cast choose_succ_mul_sub_eq n ℓ hℓ
      rw [hexp]
      calc
        c ℓ * ((n + 1).choose ℓ : ℝ) *
            (x ^ ℓ * ((n + 1 - ℓ : ℕ) : ℝ) * (1 - x) ^ (n - ℓ))
          = c ℓ * (((n + 1).choose ℓ : ℝ) * ((n + 1 - ℓ : ℕ) : ℝ)) *
              x ^ ℓ * (1 - x) ^ (n - ℓ) := by ring
        _ = c ℓ * (((n + 1 : ℕ) : ℝ) * (n.choose ℓ : ℝ)) *
              x ^ ℓ * (1 - x) ^ (n - ℓ) := by rw [hchoose]
        _ = (n + 1 : ℝ) * (c ℓ * (n.choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (n - ℓ)) := by
              push_cast; ring
    rw [hfirst, hsecond, ← Finset.sum_sub_distrib, Nat.add_sub_cancel, Finset.mul_sum]
    push_cast
    exact (Finset.sum_congr rfl fun ℓ _ ↦ by ring).symm

/-- First Bernstein derivative formula for `majorityPoly`:
$g'_m(x) = m \sum_{\ell=0}^{m-1} (f_m(\ell + 1) - f_m(\ell)) \binom{m-1}{\ell} x^\ell
(1 - x)^{m - 1 - \ell}$. -/
theorem hasDerivAt_majorityPoly (m : ℕ) (pB pR : unitInterval) (x : ℝ) :
    HasDerivAt (majorityPoly m pB pR)
      ((m : ℝ) * ∑ ℓ ∈ Finset.range m,
        (majorityKernel m pB pR (ℓ + 1) - majorityKernel m pB pR ℓ) *
          ((m - 1).choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (m - 1 - ℓ))
      x :=
  hasDerivAt_bernstein_sum m (majorityKernel m pB pR) x

/-- Pointwise first derivative of `majorityPoly`. -/
theorem deriv_majorityPoly (m : ℕ) (pB pR : unitInterval) (x : ℝ) :
    deriv (majorityPoly m pB pR) x =
      (m : ℝ) * ∑ ℓ ∈ Finset.range m,
        (majorityKernel m pB pR (ℓ + 1) - majorityKernel m pB pR ℓ) *
          ((m - 1).choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (m - 1 - ℓ) :=
  (hasDerivAt_majorityPoly m pB pR x).deriv

/-- `majorityPoly m pB pR` is everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_majorityPoly (m : ℕ) (pB pR : unitInterval) :
    Differentiable ℝ (majorityPoly m pB pR) :=
  fun x ↦ (hasDerivAt_majorityPoly m pB pR x).differentiableAt

/-- `majorityPoly m pB pR` is continuous on $\mathbb{R}$. -/
theorem continuous_majorityPoly (m : ℕ) (pB pR : unitInterval) :
    Continuous (majorityPoly m pB pR) :=
  (differentiable_majorityPoly m pB pR).continuous

/-- Second Bernstein derivative `HasDerivAt` formula for `majorityPoly`:
$g''_m(x) = m(m - 1) \sum_{\ell=0}^{m-2}
(f_m(\ell + 2) - 2 f_m(\ell + 1) + f_m(\ell)) \binom{m-2}{\ell} x^\ell (1 - x)^{m - 2 - \ell}$. -/
theorem hasDerivAt_deriv_majorityPoly (m : ℕ) (pB pR : unitInterval) (x : ℝ) :
    HasDerivAt (deriv (majorityPoly m pB pR))
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ∑ ℓ ∈ Finset.range (m - 1),
        (majorityKernel m pB pR (ℓ + 2) - 2 * majorityKernel m pB pR (ℓ + 1) +
          majorityKernel m pB pR ℓ) *
          ((m - 2).choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (m - 2 - ℓ))
      x := by
  have hfun : deriv (majorityPoly m pB pR) =
      fun y ↦ (m : ℝ) * ∑ ℓ ∈ Finset.range m,
        (majorityKernel m pB pR (ℓ + 1) - majorityKernel m pB pR ℓ) *
          ((m - 1).choose ℓ : ℝ) * y ^ ℓ * (1 - y) ^ (m - 1 - ℓ) :=
    funext (deriv_majorityPoly m pB pR)
  rw [hfun]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.zero_sub]
    exact hasDerivAt_const x 0
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hstep := hasDerivAt_bernstein_sum n
      (fun ℓ ↦ majorityKernel (n + 1) pB pR (ℓ + 1) - majorityKernel (n + 1) pB pR ℓ) x
    refine (hstep.const_mul ((n + 1 : ℕ) : ℝ)).congr_deriv ?_
    rw [mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hidx : ℓ + 1 + 1 = ℓ + 2 := by omega
    have hsub : n + 1 - 2 = n - 1 := by omega
    rw [hidx, hsub]
    ring

/-- Pointwise second derivative of `majorityPoly`. -/
theorem deriv_deriv_majorityPoly (m : ℕ) (pB pR : unitInterval) (x : ℝ) :
    deriv (deriv (majorityPoly m pB pR)) x =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ∑ ℓ ∈ Finset.range (m - 1),
        (majorityKernel m pB pR (ℓ + 2) - 2 * majorityKernel m pB pR (ℓ + 1) +
          majorityKernel m pB pR ℓ) *
          ((m - 2).choose ℓ : ℝ) * x ^ ℓ * (1 - x) ^ (m - 2 - ℓ) :=
  (hasDerivAt_deriv_majorityPoly m pB pR x).deriv

/-- On $[0, 1]$, the first derivative of `majorityPoly` is nonnegative. -/
theorem deriv_majorityPoly_nonneg (m : ℕ) (pB pR : unitInterval) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    0 ≤ deriv (majorityPoly m pB pR) x := by
  rw [deriv_majorityPoly]
  refine mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun ℓ hℓ ↦ ?_)
  rw [Finset.mem_range] at hℓ
  have hdiff : 0 ≤ majorityKernel m pB pR (ℓ + 1) - majorityKernel m pB pR ℓ :=
    sub_nonneg.mpr (majorityKernel_le_succ pB pR hℓ)
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity [hx.1, h1x]

/-- `majorityPoly m pB pR` is monotone on $[0, 1]$ for all parameters $(p_B, p_R)$. -/
theorem monotoneOn_majorityPoly (m : ℕ) (pB pR : unitInterval) :
    MonotoneOn (majorityPoly m pB pR) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_majorityPoly m pB pR).continuousOn
    (differentiable_majorityPoly m pB pR).differentiableOn ?_
  intro x hx
  exact deriv_majorityPoly_nonneg m pB pR (interior_subset hx)

/-! ### 4. Symmetric Parameter Regime ($p_B = p_R = p$) and $p = 0$ -/

/-- Under equal success probabilities $p_B = p_R = p$, `majorityPoly` satisfies the reflection
identity $g_m(1 - x) = 1 - g_m(x)$ for all $x \in \mathbb{R}$. -/
theorem majorityPoly_one_sub (m : ℕ) (p : unitInterval) (x : ℝ) :
    majorityPoly m p p (1 - x) = 1 - majorityPoly m p p x := by
  rw [majorityPoly_def, majorityPoly_def, ← Finset.sum_range_reflect]
  have hcongr :
      (∑ k ∈ Finset.range (m + 1),
        majorityKernel m p p (m + 1 - 1 - k) * (m.choose (m + 1 - 1 - k) : ℝ) *
          (1 - x) ^ (m + 1 - 1 - k) * (1 - (1 - x)) ^ (m - (m + 1 - 1 - k))) =
      ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) -
          majorityKernel m p p k * (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hidx : m + 1 - 1 - k = m - k := by omega
    rw [hidx, majorityKernel_symm p hk, Nat.choose_symm hk, Nat.sub_sub_self hk]
    ring
  rw [hcongr, Finset.sum_sub_distrib, sum_choose_mul_pow_mul_one_sub_pow]

/-- At $x = 1 / 2$ with $p_B = p_R = p$, `majorityPoly` has fixed point $1 / 2$. -/
theorem majorityPoly_half (m : ℕ) (p : unitInterval) :
    majorityPoly m p p (1 / 2) = 1 / 2 := by
  have h := majorityPoly_one_sub m p (1 / 2)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at h
  linarith

@[simp, grind =]
lemma majorityPoly_inv_two (m : ℕ) (p : unitInterval) :
    majorityPoly m p p 2⁻¹ = 2⁻¹ := by
  simpa only [one_div] using majorityPoly_half m p

/-- Under $p_B = p_R = p$, $1 - x$ is a fixed point of `majorityPoly` if and only if $x$ is a
fixed point of `majorityPoly`. -/
theorem majorityPoly_fixedPt_one_sub_iff (m : ℕ) (p : unitInterval) (x : ℝ) :
    majorityPoly m p p (1 - x) = 1 - x ↔ majorityPoly m p p x = x := by
  rw [majorityPoly_one_sub]
  constructor <;> intro h <;> linarith

/-- Under $p_B = p_R = p$, the first derivative of `majorityPoly` is symmetric about $1 / 2$:
$g'_m(1 - x) = g'_m(x)$. -/
theorem deriv_majorityPoly_one_sub (m : ℕ) (p : unitInterval) (x : ℝ) :
    deriv (majorityPoly m p p) (1 - x) = deriv (majorityPoly m p p) x := by
  have h1 := deriv_comp_const_sub (majorityPoly m p p) 1 x
  have h2 := ((differentiable_majorityPoly m p p x).hasDerivAt.const_sub 1).deriv
  have hfun : (fun y ↦ majorityPoly m p p (1 - y)) = fun y ↦ 1 - majorityPoly m p p y :=
    funext (majorityPoly_one_sub m p)
  rw [hfun, h2] at h1
  linarith

/-- Under $p_B = p_R = p$, the second derivative of `majorityPoly` is antisymmetric about
$1 / 2$: $g''_m(1 - x) = -g''_m(x)$. -/
theorem deriv_deriv_majorityPoly_one_sub (m : ℕ) (p : unitInterval) (x : ℝ) :
    deriv (deriv (majorityPoly m p p)) (1 - x) =
      -deriv (deriv (majorityPoly m p p)) x := by
  have h1 := deriv_comp_const_sub (deriv (majorityPoly m p p)) 1 x
  have hfun : (fun y ↦ deriv (majorityPoly m p p) (1 - y)) = deriv (majorityPoly m p p) :=
    funext (deriv_majorityPoly_one_sub m p)
  rw [hfun] at h1
  linarith

/-- At $p_B = p_R = 0$, `majorityPoly m 0 0` is identically equal to $1 / 2$. -/
theorem majorityPoly_zero_zero (m : ℕ) (x : ℝ) :
    majorityPoly m 0 0 x = 1 / 2 := by
  rw [majorityPoly_def]
  simp_rw [majorityKernel_zero_zero, mul_assoc, ← Finset.mul_sum, ← mul_assoc,
    sum_choose_mul_pow_mul_one_sub_pow, mul_one]

/-- At $p_B = p_R = 0$, the unique fixed point of `majorityPoly m 0 0` in $[0, 1]$ is $1 / 2$. -/
theorem fixedPts_majorityPoly_zero_zero (m : ℕ) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m 0 0 x = x} = {1 / 2} := by
  ext x
  simp only [Set.mem_Icc, majorityPoly_zero_zero, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ by subst h; norm_num⟩

/-! ### 5. Monotone Interval-Iteration Convergence -/

private lemma mem_fixed_triple_iff {h : ℝ → ℝ} {α₁ α₂ α₃ x : ℝ}
    (hfix : {y ∈ Set.Icc 0 1 | h y = y} = {α₁, α₂, α₃}) :
    (x ∈ Set.Icc 0 1 ∧ h x = x) ↔ (x = α₁ ∨ x = α₂ ∨ x = α₃) := by
  simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    Set.ext_iff.mp hfix x

private lemma mem_fixed_pair_iff {h : ℝ → ℝ} {α x : ℝ}
    (hfix : {y ∈ Set.Icc 0 1 | h y = y} = {α, 1}) :
    (x ∈ Set.Icc 0 1 ∧ h x = x) ↔ (x = α ∨ x = 1) := by
  simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    Set.ext_iff.mp hfix x

private lemma orbit_mem_Icc {h : ℝ → ℝ} (hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1))
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc 0 1) (hγ : ∀ n, γ (n + 1) = h (γ n)) :
    ∀ n, γ n ∈ Set.Icc 0 1 := by
  intro n
  induction n with
  | zero => exact hγ0
  | succ n ih => rw [hγ n]; exact hmaps ih

private lemma orbit_limit_mem_and_fixed {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc 0 1))
    (hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1))
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc 0 1) (hγ : ∀ n, γ (n + 1) = h (γ n))
    {L : ℝ} (hL : Filter.Tendsto γ Filter.atTop (nhds L)) :
    L ∈ {x ∈ Set.Icc 0 1 | h x = x} := by
  have hmem : ∀ n, γ n ∈ Set.Icc 0 1 := orbit_mem_Icc hmaps hγ0 hγ
  have hL_Icc : L ∈ Set.Icc 0 1 :=
    isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall hmem)
  have hwithin : Filter.Tendsto γ Filter.atTop (nhdsWithin L (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hL (Eventually.of_forall hmem)
  have hhγ : Filter.Tendsto (fun n ↦ h (γ n)) Filter.atTop (nhds (h L)) :=
    (hcont L hL_Icc).tendsto.comp hwithin
  have hshift : Filter.Tendsto (fun n ↦ h (γ n)) Filter.atTop (nhds L) := by
    have hEq : (fun n ↦ h (γ n)) = fun n ↦ γ (n + 1) := funext fun n ↦ (hγ n).symm
    rw [hEq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hL
  exact ⟨hL_Icc, tendsto_nhds_unique hhγ hshift⟩

private lemma exists_limit_of_monotone_orbit {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1))
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc 0 1) (hγ : ∀ n, γ (n + 1) = h (γ n))
    (hstep : ∀ n, γ n ≤ γ (n + 1)) {b : ℝ} (hb : ∀ n, γ n ≤ b) :
    ∃ L ∈ {x ∈ Set.Icc 0 1 | h x = x}, γ 0 ≤ L ∧ L ≤ b ∧
      Filter.Tendsto γ Filter.atTop (nhds L) := by
  have hmon : Monotone γ := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range γ) := ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have hL := tendsto_atTop_ciSup hmon hbdd
  exact ⟨⨆ n, γ n, orbit_limit_mem_and_fixed hcont hmaps hγ0 hγ hL,
    le_ciSup hbdd 0, ciSup_le hb, hL⟩

private lemma exists_limit_of_antitone_orbit {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1))
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc 0 1) (hγ : ∀ n, γ (n + 1) = h (γ n))
    (hstep : ∀ n, γ (n + 1) ≤ γ n) {a : ℝ} (ha : ∀ n, a ≤ γ n) :
    ∃ L ∈ {x ∈ Set.Icc 0 1 | h x = x}, a ≤ L ∧ L ≤ γ 0 ∧
      Filter.Tendsto γ Filter.atTop (nhds L) := by
  have hant : Antitone γ := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (Set.range γ) := ⟨a, by rintro _ ⟨n, rfl⟩; exact ha n⟩
  have hL := tendsto_atTop_ciInf hant hbdd
  exact ⟨⨅ n, γ n, orbit_limit_mem_and_fixed hcont hmaps hγ0 hγ hL,
    le_ciInf ha, ciInf_le hbdd 0, hL⟩

/-- Any orbit $\gamma_{n+1} = h(\gamma_n)$ starting in $[0, 1]$ of a continuous, monotone
self-map $h : [0, 1] \to [0, 1]$ with a unique fixed point $\pi$ in $[0, 1]$ converges to $\pi$. -/
theorem tendsto_orbit_of_monotoneOn_unique_fixedPt {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hmono : MonotoneOn h (Set.Icc 0 1))
    (hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1)) {π : ℝ}
    (hfix : {x ∈ Set.Icc 0 1 | h x = x} = {π})
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc 0 1) (hγ : ∀ n, γ (n + 1) = h (γ n)) :
    Filter.Tendsto γ Filter.atTop (nhds π) := by
  have hmem : ∀ n, γ n ∈ Set.Icc 0 1 := orbit_mem_Icc hmaps hγ0 hγ
  rcases le_total (γ 0) (h (γ 0)) with h0 | h0
  · have hstep : ∀ n, γ n ≤ γ (n + 1) := fun n ↦ by
      induction n with
      | zero => simpa only [hγ 0] using h0
      | succ n ih => rw [hγ n, hγ (n + 1)]; exact hmono (hmem n) (hmem (n + 1)) ih
    obtain ⟨L, hLfix, _, _, hL⟩ := exists_limit_of_monotone_orbit hcont hmaps hγ0 hγ hstep
      fun n ↦ (hmem n).2
    rw [hfix, Set.mem_singleton_iff] at hLfix
    rwa [hLfix] at hL
  · have hstep : ∀ n, γ (n + 1) ≤ γ n := fun n ↦ by
      induction n with
      | zero => simpa only [hγ 0] using h0
      | succ n ih => rw [hγ n, hγ (n + 1)]; exact hmono (hmem (n + 1)) (hmem n) ih
    obtain ⟨L, hLfix, _, _, hL⟩ := exists_limit_of_antitone_orbit hcont hmaps hγ0 hγ hstep
      fun n ↦ (hmem n).1
    rw [hfix, Set.mem_singleton_iff] at hLfix
    rwa [hLfix] at hL

/-- Specialization to `majorityPoly`: whenever `majorityPoly m pB pR` has a unique fixed point
$\pi$ in $[0, 1]$, every orbit $\gamma_{n+1} = g_m(\gamma_n)$ with $\gamma_0 \in [0, 1]$
converges to $\pi$. -/
theorem tendsto_orbit_majorityPoly_of_unique_fixedPt (m : ℕ) (pB pR : unitInterval) {π : ℝ}
    (hfix : {x ∈ Set.Icc 0 1 | majorityPoly m pB pR x = x} = {π})
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc 0 1)
    (hγ : ∀ n, γ (n + 1) = majorityPoly m pB pR (γ n)) :
    Filter.Tendsto γ Filter.atTop (nhds π) :=
  tendsto_orbit_of_monotoneOn_unique_fixedPt
    (continuous_majorityPoly m pB pR).continuousOn
    (monotoneOn_majorityPoly m pB pR)
    (mapsTo_majorityPoly_Icc m pB pR)
    hfix hγ0 hγ

private lemma lt_apply_on_Ico_left {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (h0 : 0 ≤ h 0) {α₁ α₂ α₃ : ℝ}
    (hfix : {x ∈ Set.Icc 0 1 | h x = x} = {α₁, α₂, α₃})
    (hα12 : α₁ < α₂) (hα23 : α₂ < α₃) (hα1_le : α₁ ≤ 1) :
    ∀ x ∈ Set.Ico 0 α₁, x < h x := by
  intro x hx
  by_contra hnot
  push Not at hnot
  have hx_Icc : x ∈ Set.Icc 0 1 := ⟨hx.1, hx.2.le.trans hα1_le⟩
  have hx_not_fix : h x ≠ x := by
    intro hEq
    rcases (mem_fixed_triple_iff hfix).mp ⟨hx_Icc, hEq⟩ with rfl | rfl | rfl <;> linarith [hx.2]
  have hx_lt : h x < x := lt_of_le_of_ne hnot hx_not_fix
  have h0_not_fix : h 0 ≠ 0 := by
    intro hEq
    have h0_lt : 0 < α₁ := lt_of_le_of_lt hx.1 hx.2
    rcases (mem_fixed_triple_iff hfix).mp ⟨⟨le_rfl, zero_le_one⟩, hEq⟩ with h1 | h2 | h3 <;>
      linarith
  have h0_pos : 0 < h 0 := lt_of_le_of_ne h0 h0_not_fix.symm
  have hcont_sub : ContinuousOn (fun t ↦ h t - t) (Set.Icc 0 x) :=
    (hcont.mono (Set.Icc_subset_Icc_right hx_Icc.2)).sub continuousOn_id
  have hmem0 : (0 : ℝ) ∈ Set.Icc (h x - x) (h 0 - 0) := ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hx.1 hcont_sub hmem0
  have hz_Icc : z ∈ Set.Icc 0 1 := ⟨hz.1, hz.2.trans hx_Icc.2⟩
  rcases (mem_fixed_triple_iff hfix).mp ⟨hz_Icc, sub_eq_zero.mp hz_eq⟩ with rfl | rfl | rfl <;>
    linarith [hz.2, hx.2]

private lemma apply_lt_on_Ioc_right {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (h1 : h 1 ≤ 1) {α₁ α₂ α₃ : ℝ}
    (hfix : {x ∈ Set.Icc 0 1 | h x = x} = {α₁, α₂, α₃})
    (hα12 : α₁ < α₂) (hα23 : α₂ < α₃) (hα3_nonneg : 0 ≤ α₃) :
    ∀ x ∈ Set.Ioc α₃ 1, h x < x := by
  intro x hx
  by_contra hnot
  push Not at hnot
  have hx_Icc : x ∈ Set.Icc 0 1 := ⟨hα3_nonneg.trans hx.1.le, hx.2⟩
  have hx_not_fix : h x ≠ x := by
    intro hEq
    rcases (mem_fixed_triple_iff hfix).mp ⟨hx_Icc, hEq⟩ with rfl | rfl | rfl <;> linarith [hx.1]
  have hx_gt : x < h x := lt_of_le_of_ne hnot hx_not_fix.symm
  have h1_not_fix : h 1 ≠ 1 := by
    intro hEq
    have hα3_lt1 : α₃ < 1 := lt_of_lt_of_le hx.1 hx.2
    rcases (mem_fixed_triple_iff hfix).mp ⟨⟨zero_le_one, le_rfl⟩, hEq⟩ with h1' | h2' | h3' <;>
      linarith
  have h1_lt : h 1 < 1 := lt_of_le_of_ne h1 h1_not_fix
  have hcont_sub : ContinuousOn (fun t ↦ h t - t) (Set.Icc x 1) :=
    (hcont.mono (Set.Icc_subset_Icc_left hx_Icc.1)).sub continuousOn_id
  have hmem0 : (0 : ℝ) ∈ Set.Icc (h 1 - 1) (h x - x) := ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hx.2 hcont_sub hmem0
  have hz_Icc : z ∈ Set.Icc 0 1 := ⟨hx_Icc.1.trans hz.1, hz.2⟩
  rcases (mem_fixed_triple_iff hfix).mp ⟨hz_Icc, sub_eq_zero.mp hz_eq⟩ with rfl | rfl | rfl <;>
    linarith [hz.1, hx.1]

private lemma tendsto_const_orbit_of_fixed {h : ℝ → ℝ} {α : ℝ} (hα : h α = α)
    {γ : ℕ → ℝ} (hγ : ∀ n, γ (n + 1) = h (γ n)) (hγ0 : γ 0 = α) :
    Filter.Tendsto γ Filter.atTop (nhds α) := by
  have hconst : ∀ n, γ n = α := fun n ↦ by
    induction n with
    | zero => exact hγ0
    | succ n ih => rw [hγ n, ih, hα]
  rw [funext hconst]
  exact tendsto_const_nhds

/-- Basin-of-attraction convergence for a continuous, strictly increasing function $h$ on
$[0, 1]$ with $h(0) \ge 0$, $h(1) \le 1$, and three fixed points
$0 \le \alpha_1 < \alpha_2 < \alpha_3 \le 1$ separated by $h(x) < x$ on $(\alpha_1, \alpha_2)$
and $x < h(x)$ on $(\alpha_2, \alpha_3)$: orbits $\gamma_{n+1} = h(\gamma_n)$ converge to
$\alpha_1$ from $[0, \alpha_2)$, to $\alpha_3$ from $(\alpha_2, 1]$, and to $\alpha_2$ from
$\alpha_2$. -/
theorem tendsto_orbit_of_strictMonoOn_three_fixedPts {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hmono : StrictMonoOn h (Set.Icc 0 1))
    (h0 : 0 ≤ h 0) (h1 : h 1 ≤ 1) {α₁ α₂ α₃ : ℝ}
    (hfix : {x ∈ Set.Icc 0 1 | h x = x} = {α₁, α₂, α₃})
    (hα12 : α₁ < α₂) (hα23 : α₂ < α₃)
    (hbelow : ∀ x ∈ Set.Ioo α₁ α₂, h x < x) (habove : ∀ x ∈ Set.Ioo α₂ α₃, x < h x)
    {γ : ℕ → ℝ} (hγ : ∀ n, γ (n + 1) = h (γ n)) :
    (γ 0 ∈ Set.Ico 0 α₂ → Filter.Tendsto γ Filter.atTop (nhds α₁)) ∧
      (γ 0 ∈ Set.Ioc α₂ 1 → Filter.Tendsto γ Filter.atTop (nhds α₃)) ∧
      (γ 0 = α₂ → Filter.Tendsto γ Filter.atTop (nhds α₂)) := by
  have hα1 : α₁ ∈ Set.Icc 0 1 ∧ h α₁ = α₁ := (mem_fixed_triple_iff hfix).mpr (.inl rfl)
  have hα2 : α₂ ∈ Set.Icc 0 1 ∧ h α₂ = α₂ := (mem_fixed_triple_iff hfix).mpr (.inr (.inl rfl))
  have hα3 : α₃ ∈ Set.Icc 0 1 ∧ h α₃ = α₃ := (mem_fixed_triple_iff hfix).mpr (.inr (.inr rfl))
  have hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
    ⟨h0.trans (hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1),
      (hmono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2).trans h1⟩
  refine ⟨?_, ?_, fun hγ0 ↦ tendsto_const_orbit_of_fixed hα2.2 hγ hγ0⟩
  · intro hγ0
    rcases lt_trichotomy (γ 0) α₁ with hlt | hEq | hgt
    · have hleft := lt_apply_on_Ico_left hcont h0 hfix hα12 hα23 hα1.1.2
      have hinv : ∀ n, γ n ∈ Set.Ico 0 α₁ := fun n ↦ by
        induction n with
        | zero => exact ⟨hγ0.1, hlt⟩
        | succ n ih =>
          rw [hγ n]
          exact ⟨ih.1.trans (hleft (γ n) ih).le,
            (hmono ⟨ih.1, ih.2.le.trans hα1.1.2⟩ hα1.1 ih.2).trans_eq hα1.2⟩
      obtain ⟨L, hLfix, _, hL_le, hL⟩ := exists_limit_of_monotone_orbit hcont hmaps
        ⟨hγ0.1, hγ0.2.le.trans hα2.1.2⟩ hγ
        (fun n ↦ by rw [hγ n]; exact (hleft (γ n) (hinv n)).le) (fun n ↦ (hinv n).2.le)
      rcases (mem_fixed_triple_iff hfix).mp hLfix with rfl | rfl | rfl <;>
        [exact hL; linarith; linarith]
    · exact tendsto_const_orbit_of_fixed hα1.2 hγ hEq
    · have hinv : ∀ n, γ n ∈ Set.Ioo α₁ α₂ := fun n ↦ by
        induction n with
        | zero => exact ⟨hgt, hγ0.2⟩
        | succ n ih =>
          rw [hγ n]
          exact ⟨hα1.2 ▸ hmono hα1.1 ⟨hα1.1.1.trans ih.1.le, ih.2.le.trans hα2.1.2⟩ ih.1,
            (hbelow (γ n) ih).trans ih.2⟩
      obtain ⟨L, hLfix, _, hL_le, hL⟩ := exists_limit_of_antitone_orbit hcont hmaps
        ⟨hγ0.1, hγ0.2.le.trans hα2.1.2⟩ hγ
        (fun n ↦ by rw [hγ n]; exact (hbelow (γ n) (hinv n)).le) (fun n ↦ (hinv n).1.le)
      rcases (mem_fixed_triple_iff hfix).mp hLfix with rfl | rfl | rfl
      · exact hL
      · linarith [hγ0.2]
      · linarith [hγ0.2]
  · intro hγ0
    rcases lt_trichotomy (γ 0) α₃ with hlt | hEq | hgt
    · have hinv : ∀ n, γ n ∈ Set.Ioo α₂ α₃ := fun n ↦ by
        induction n with
        | zero => exact ⟨hγ0.1, hlt⟩
        | succ n ih =>
          rw [hγ n]
          exact ⟨ih.1.trans (habove (γ n) ih),
            (hmono ⟨hα2.1.1.trans ih.1.le, ih.2.le.trans hα3.1.2⟩ hα3.1 ih.2).trans_eq hα3.2⟩
      obtain ⟨L, hLfix, hL_ge, _, hL⟩ := exists_limit_of_monotone_orbit hcont hmaps
        ⟨hα2.1.1.trans hγ0.1.le, hγ0.2⟩ hγ
        (fun n ↦ by rw [hγ n]; exact (habove (γ n) (hinv n)).le) (fun n ↦ (hinv n).2.le)
      rcases (mem_fixed_triple_iff hfix).mp hLfix with rfl | rfl | rfl
      · linarith [hγ0.1]
      · linarith [hγ0.1]
      · exact hL
    · exact tendsto_const_orbit_of_fixed hα3.2 hγ hEq
    · have hright := apply_lt_on_Ioc_right hcont h1 hfix hα12 hα23 hα3.1.1
      have hinv : ∀ n, γ n ∈ Set.Ioc α₃ 1 := fun n ↦ by
        induction n with
        | zero => exact ⟨hgt, hγ0.2⟩
        | succ n ih =>
          rw [hγ n]
          exact ⟨hα3.2 ▸ hmono hα3.1 ⟨hα3.1.1.trans ih.1.le, ih.2⟩ ih.1,
            (hright (γ n) ih).le.trans ih.2⟩
      obtain ⟨L, hLfix, hL_ge, _, hL⟩ := exists_limit_of_antitone_orbit hcont hmaps
        ⟨hα2.1.1.trans hγ0.1.le, hγ0.2⟩ hγ
        (fun n ↦ by rw [hγ n]; exact (hright (γ n) (hinv n)).le) (fun n ↦ (hinv n).1.le)
      rcases (mem_fixed_triple_iff hfix).mp hLfix with rfl | rfl | rfl <;>
        [linarith; linarith; exact hL]

private lemma no_fixedPt_sign_transfer {h : ℝ → ℝ} {a b x₀ x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx₀ : x₀ ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo a b)
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hnofix : ∀ z ∈ Set.Ioo a b, h z ≠ z) :
    (h x₀ < x₀ → h x < x) ∧ (x₀ < h x₀ → x < h x) := by
  have hno_opp : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b,
      h u - u ≤ 0 → 0 ≤ h v - v → False := by
    intro u hu v hv h1 h2
    rcases le_total u v with hle | hle
    · have hsub : Set.Icc u v ⊆ Set.Icc 0 1 := fun z hz ↦
        ⟨ha.trans (hu.1.le.trans hz.1), hz.2.trans (hv.2.le.trans hb)⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
        ((hcont.mono hsub).sub continuousOn_id) ⟨h1, h2⟩
      exact hnofix z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩ (sub_eq_zero.mp hz0)
    · have hsub : Set.Icc v u ⊆ Set.Icc 0 1 := fun z hz ↦
        ⟨ha.trans (hv.1.le.trans hz.1), hz.2.trans (hu.2.le.trans hb)⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
        ((hcont.mono hsub).sub continuousOn_id) ⟨h1, h2⟩
      exact hnofix z ⟨lt_of_lt_of_le hv.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩ (sub_eq_zero.mp hz0)
  exact ⟨fun hlt ↦ by by_contra hc; exact hno_opp x₀ hx₀ x hx (by linarith) (by linarith),
    fun hgt ↦ by by_contra hc; exact hno_opp x hx x₀ hx₀ (by linarith) (by linarith)⟩

/-- Derivative-criterion specialization: if $h$ is differentiable at the middle fixed point
$\alpha_2$ with $1 < h'(\alpha_2)$, then $h(x) < x$ on $(\alpha_1, \alpha_2)$ and $x < h(x)$ on
$(\alpha_2, \alpha_3)$ hold automatically, so orbits $\gamma_{n+1} = h(\gamma_n)$ converge to
$\alpha_1$ on $[0, \alpha_2)$, to $\alpha_3$ on $(\alpha_2, 1]$, and to $\alpha_2$ at $\alpha_2$. -/
theorem tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hmono : StrictMonoOn h (Set.Icc 0 1))
    (h0 : 0 ≤ h 0) (h1 : h 1 ≤ 1) {α₁ α₂ α₃ : ℝ}
    (hfix : {x ∈ Set.Icc 0 1 | h x = x} = {α₁, α₂, α₃})
    (hα12 : α₁ < α₂) (hα23 : α₂ < α₃)
    (hderiv : DifferentiableAt ℝ h α₂) (hslope : 1 < deriv h α₂)
    {γ : ℕ → ℝ} (hγ : ∀ n, γ (n + 1) = h (γ n)) :
    (γ 0 ∈ Set.Ico 0 α₂ → Filter.Tendsto γ Filter.atTop (nhds α₁)) ∧
      (γ 0 ∈ Set.Ioc α₂ 1 → Filter.Tendsto γ Filter.atTop (nhds α₃)) ∧
      (γ 0 = α₂ → Filter.Tendsto γ Filter.atTop (nhds α₂)) := by
  have hα1 : α₁ ∈ Set.Icc 0 1 ∧ h α₁ = α₁ := (mem_fixed_triple_iff hfix).mpr (.inl rfl)
  have hα2 : α₂ ∈ Set.Icc 0 1 ∧ h α₂ = α₂ := (mem_fixed_triple_iff hfix).mpr (.inr (.inl rfl))
  have hα3 : α₃ ∈ Set.Icc 0 1 ∧ h α₃ = α₃ := (mem_fixed_triple_iff hfix).mpr (.inr (.inr rfl))
  have hbelow : ∀ x ∈ Set.Ioo α₁ α₂, h x < x := by
    have hev1 := hderiv.hasDerivAt.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hslope)
    have hev2 : Set.Ioo (α₁ - α₂) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
      Ioo_mem_nhdsLT (sub_neg.mpr hα12)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    have hx₀_lt : h (α₂ + t) < α₂ + t := by
      have ht_neg : t < 0 := ht2.2
      simp only [smul_eq_mul, hα2.2] at ht1
      have hmul := mul_lt_mul_of_neg_left ht1 ht_neg
      rw [mul_inv_cancel_left₀ ht_neg.ne, mul_one] at hmul
      linarith
    have hnofix : ∀ z ∈ Set.Ioo α₁ α₂, h z ≠ z := fun z hz hEq ↦ by
      rcases (mem_fixed_triple_iff hfix).mp
        ⟨⟨hα1.1.1.trans hz.1.le, hz.2.le.trans hα2.1.2⟩, hEq⟩ with rfl | rfl | rfl <;>
        linarith [hz.1, hz.2]
    intro x hx
    exact (no_fixedPt_sign_transfer hα1.1.1 hα2.1.2 ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
      hx hcont hnofix).1 hx₀_lt
  have habove : ∀ x ∈ Set.Ioo α₂ α₃, x < h x := by
    have hev1 := hderiv.hasDerivAt.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hslope)
    have hev2 : Set.Ioo 0 (α₃ - α₂) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hα23)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    have hx₀_gt : α₂ + t < h (α₂ + t) := by
      have ht_pos : 0 < t := ht2.1
      simp only [smul_eq_mul, hα2.2] at ht1
      have hmul := mul_lt_mul_of_pos_left ht1 ht_pos
      rw [mul_inv_cancel_left₀ ht_pos.ne', mul_one] at hmul
      linarith
    have hnofix : ∀ z ∈ Set.Ioo α₂ α₃, h z ≠ z := fun z hz hEq ↦ by
      rcases (mem_fixed_triple_iff hfix).mp
        ⟨⟨hα2.1.1.trans hz.1.le, hz.2.le.trans hα3.1.2⟩, hEq⟩ with rfl | rfl | rfl <;>
        linarith [hz.1, hz.2]
    intro x hx
    exact (no_fixedPt_sign_transfer hα2.1.1 hα3.1.2 ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
      hx hcont hnofix).2 hx₀_gt
  exact tendsto_orbit_of_strictMonoOn_three_fixedPts hcont hmono h0 h1 hfix hα12 hα23
    hbelow habove hγ

/-- Counterexample showing that without a sign or transversality hypothesis separating the three
fixed points, a continuous strictly increasing map $h : [0, 1] \to [0, 1]$ with $0 < h(0)$,
$h(1) < 1$, and fixed-point set $\{1/4, 1/2, 3/4\}$ can admit an orbit starting at
$\gamma_0 = 3/8 \in [0, 1/2)$ that converges to $1/2$ rather than $1/4$. -/
theorem exists_strictMonoOn_three_fixedPts_not_tendsto_left :
    ∃ (h : ℝ → ℝ) (γ : ℕ → ℝ),
      ContinuousOn h (Set.Icc 0 1) ∧
      StrictMonoOn h (Set.Icc 0 1) ∧
      0 < h 0 ∧
      h 1 < 1 ∧
      {x ∈ Set.Icc 0 1 | h x = x} = {1 / 4, 1 / 2, 3 / 4} ∧
      γ 0 ∈ Set.Ico 0 (1 / 2) ∧
      (∀ n, γ (n + 1) = h (γ n)) ∧
      Filter.Tendsto γ Filter.atTop (nhds (1 / 2)) ∧
      ¬ Filter.Tendsto γ Filter.atTop (nhds (1 / 4)) := by
  let h : ℝ → ℝ := fun x ↦
    x + (1 / 20 : ℝ) * (x - 1 / 4) ^ 2 * (x - 1 / 2) ^ 2 * (3 / 4 - x)
  let γ : ℕ → ℝ := fun n ↦ h^[n] (3 / 8)
  have hhasDeriv : ∀ x : ℝ, HasDerivAt h
      (1 + (1 / 20 : ℝ) *
        (2 * (x - 1 / 4) * (x - 1 / 2) ^ 2 * (3 / 4 - x) +
          (x - 1 / 4) ^ 2 * (2 * (x - 1 / 2)) * (3 / 4 - x) -
          (x - 1 / 4) ^ 2 * (x - 1 / 2) ^ 2)) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 4) ^ 2)
        ((2 : ℕ) * (x - 1 / 4) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id' x).sub_const (1 / 4 : ℝ)).fun_pow 2
    have hd2 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2)
        ((2 : ℕ) * (x - 1 / 2) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).fun_pow 2
    have hd3 : HasDerivAt (fun y : ℝ ↦ 3 / 4 - y) (-1) x :=
      (hasDerivAt_id' x).const_sub (3 / 4 : ℝ)
    have hprod := (((hd1.const_mul (1 / 20 : ℝ)).fun_mul hd2).fun_mul hd3)
    refine ((hasDerivAt_id' x).fun_add hprod).congr_deriv ?_
    push_cast
    ring
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    (Differentiable.continuous fun x ↦ (hhasDeriv x).differentiableAt).continuousOn
  have hderiv_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < deriv h x := by
    intro x hx
    rw [(hhasDeriv x).deriv]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hp1 : 0 ≤ 1 + (x - 1 / 4) * (3 / 4 - x) := by nlinarith
    have hp2 : 0 ≤ 1 + (x - 1 / 2) * (3 / 4 - x) := by nlinarith
    have hsq1 : 0 ≤ 1 - (x - 1 / 4) ^ 2 := by nlinarith
    have hsq2 : 0 ≤ 1 - (x - 1 / 2) ^ 2 := by nlinarith
    have ht1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (x - 1 / 2))) hp1
    have ht2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (x - 1 / 4))) hp2
    have ht3 := mul_nonneg (sq_nonneg (x - 1 / 4)) hsq2
    have he1 : 2 * (x - 1 / 2) ^ 2 * (1 + (x - 1 / 4) * (3 / 4 - x)) =
        2 * (x - 1 / 2) ^ 2 + 2 * (x - 1 / 4) * (x - 1 / 2) ^ 2 * (3 / 4 - x) := by ring
    have he2 : 2 * (x - 1 / 4) ^ 2 * (1 + (x - 1 / 2) * (3 / 4 - x)) =
        2 * (x - 1 / 4) ^ 2 + (x - 1 / 4) ^ 2 * (2 * (x - 1 / 2)) * (3 / 4 - x) := by ring
    have he3 : (x - 1 / 4) ^ 2 * (1 - (x - 1 / 2) ^ 2) =
        (x - 1 / 4) ^ 2 - (x - 1 / 4) ^ 2 * (x - 1 / 2) ^ 2 := by ring
    rw [he1] at ht1
    rw [he2] at ht2
    rw [he3] at ht3
    linarith
  have hmono : StrictMonoOn h (Set.Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun x hx ↦
      hderiv_pos x (interior_subset hx)
  have h0 : 0 < h 0 := by norm_num [h]
  have h1 : h 1 < 1 := by norm_num [h]
  have hfix : {x ∈ Set.Icc 0 1 | h x = x} = {1 / 4, 1 / 2, 3 / 4} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff, h]
    constructor
    · rintro ⟨_, hx⟩
      have hmul : (1 / 20 : ℝ) * (x - 1 / 4) ^ 2 * (x - 1 / 2) ^ 2 * (3 / 4 - x) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with hmul1 | h3
      · rcases mul_eq_zero.mp hmul1 with hmul2 | h2
        · rcases mul_eq_zero.mp hmul2 with hconst | h1'
          · norm_num at hconst
          · exact .inl (by linarith [sq_eq_zero_iff.mp h1'])
        · exact .inr (.inl (by linarith [sq_eq_zero_iff.mp h2]))
      · exact .inr (.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hγ_rec : ∀ n, γ (n + 1) = h (γ n) := fun n ↦ Function.iterate_succ_apply' h n (3 / 8)
  have hstep_ge : ∀ x : ℝ, x < 1 / 2 → x ≤ h x := fun x hx ↦ by
    dsimp only [h]
    have hnonneg : 0 ≤ (1 / 20 : ℝ) * (x - 1 / 4) ^ 2 * (x - 1 / 2) ^ 2 * (3 / 4 - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (by linarith)
    linarith
  have hγ_inv : ∀ n, 3 / 8 ≤ γ n ∧ γ n < 1 / 2 := fun n ↦ by
    induction n with
    | zero => norm_num [γ]
    | succ n ih =>
      rw [hγ_rec n]
      have hn_Icc : γ n ∈ Set.Icc 0 1 := ⟨by linarith [ih.1], by linarith [ih.2]⟩
      have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
      have hhalf_fix : h (1 / 2) = 1 / 2 := by norm_num [h]
      exact ⟨ih.1.trans (hstep_ge (γ n) ih.2), (hmono hn_Icc hhalf_Icc ih.2).trans_eq hhalf_fix⟩
  have hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
    ⟨h0.le.trans (hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1),
      (hmono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2).trans h1.le⟩
  obtain ⟨L, hLfix, hL_ge, hL_le, hL⟩ := exists_limit_of_monotone_orbit hcont hmaps
    (by norm_num [γ]) hγ_rec
    (fun n ↦ by rw [hγ_rec n]; exact hstep_ge (γ n) (hγ_inv n).2)
    (fun n ↦ (hγ_inv n).2.le)
  have hγ0_eq : γ 0 = 3 / 8 := rfl
  rw [hγ0_eq] at hL_ge
  have hL_eq : L = 1 / 2 := by
    rcases (mem_fixed_triple_iff hfix).mp hLfix with rfl | rfl | rfl <;> linarith
  have htend_half : Filter.Tendsto γ Filter.atTop (nhds (1 / 2)) := hL_eq ▸ hL
  have hnot_quarter : ¬ Filter.Tendsto γ Filter.atTop (nhds (1 / 4)) := fun hq ↦ by
    have hEq := tendsto_nhds_unique htend_half hq
    norm_num at hEq
  exact ⟨h, γ, hcont, hmono, h0, h1, hfix, by norm_num [γ], hγ_rec, htend_half, hnot_quarter⟩

/-- Companion convergence theorem for the tangent two-fixed-point regime: if $h$ is continuous
and monotone on $[0, 1]$ with $x \le h(x)$ on $[0, 1]$ and fixed-point set $\{\alpha, 1\}$, then
orbits $\gamma_{n+1} = h(\gamma_n)$ converge to $\alpha$ from $[0, \alpha)$, to $1$ from
$(\alpha, 1)$, and remain constant at $\alpha$ or $1$. -/
theorem tendsto_orbit_of_monotoneOn_two_fixedPts {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hmono : MonotoneOn h (Set.Icc 0 1))
    {α : ℝ} (hfix : {x ∈ Set.Icc 0 1 | h x = x} = {α, 1})
    (hle : ∀ x ∈ Set.Icc 0 1, x ≤ h x)
    {γ : ℕ → ℝ} (hγ : ∀ n, γ (n + 1) = h (γ n)) :
    (γ 0 ∈ Set.Ico 0 α → Filter.Tendsto γ Filter.atTop (nhds α)) ∧
      (γ 0 ∈ Set.Ioo α 1 → Filter.Tendsto γ Filter.atTop (nhds 1)) ∧
      (γ 0 ∈ ({α, 1} : Set ℝ) → Filter.Tendsto γ Filter.atTop (nhds (γ 0))) := by
  have hα : α ∈ Set.Icc 0 1 ∧ h α = α := (mem_fixed_pair_iff hfix).mpr (.inl rfl)
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 ∧ h 1 = 1 := (mem_fixed_pair_iff hfix).mpr (.inr rfl)
  have hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
    ⟨hx.1.trans (hle x hx), (hmono hx h1.1 hx.2).trans_eq h1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hγ0
    have hinv : ∀ n, 0 ≤ γ n ∧ γ n ≤ α := fun n ↦ by
      induction n with
      | zero => exact ⟨hγ0.1, hγ0.2.le⟩
      | succ n ih =>
        rw [hγ n]
        have hn_Icc : γ n ∈ Set.Icc 0 1 := ⟨ih.1, ih.2.trans hα.1.2⟩
        exact ⟨ih.1.trans (hle (γ n) hn_Icc), (hmono hn_Icc hα.1 ih.2).trans_eq hα.2⟩
    obtain ⟨L, hLfix, _, hL_le, hL⟩ := exists_limit_of_monotone_orbit hcont hmaps
      ⟨hγ0.1, hγ0.2.le.trans hα.1.2⟩ hγ
      (fun n ↦ by rw [hγ n]; exact hle (γ n) ⟨(hinv n).1, (hinv n).2.trans hα.1.2⟩)
      (fun n ↦ (hinv n).2)
    rcases (mem_fixed_pair_iff hfix).mp hLfix with rfl | rfl
    · exact hL
    · rwa [le_antisymm hα.1.2 hL_le]
  · intro hγ0
    have hγ0_Icc : γ 0 ∈ Set.Icc 0 1 := ⟨hα.1.1.trans hγ0.1.le, hγ0.2.le⟩
    have hmem_orb : ∀ n, γ n ∈ Set.Icc 0 1 := orbit_mem_Icc hmaps hγ0_Icc hγ
    obtain ⟨L, hLfix, hL_ge, _, hL⟩ := exists_limit_of_monotone_orbit hcont hmaps hγ0_Icc hγ
      (fun n ↦ by rw [hγ n]; exact hle (γ n) (hmem_orb n)) (fun n ↦ (hmem_orb n).2)
    rcases (mem_fixed_pair_iff hfix).mp hLfix with rfl | rfl
    · linarith [hγ0.1]
    · exact hL
  · intro hγ0
    have hmem : γ 0 = α ∨ γ 0 = 1 := by simpa using hγ0
    exact tendsto_const_orbit_of_fixed ((mem_fixed_pair_iff hfix).mpr hmem).2 hγ rfl

end Papers.arxiv_2405_12418

end
