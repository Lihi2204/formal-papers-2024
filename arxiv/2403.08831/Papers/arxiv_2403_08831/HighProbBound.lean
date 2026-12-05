module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.ConditionalJoint

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# High-Probability Generalization Bounds for Majority-of-Three

High-probability upper bounds on the pairwise joint mistake probability of two independent
Empirical Risk Minimizers and on the generalization error of Majority-of-Three in realizable
binary PAC learning over arbitrary measurable instance spaces under standard Lean axioms:

1. **Pairwise joint mistake high-probability bound**: decomposing joint PAC error almost surely
   across the $\delta$-scaled error-region partition $(R_i)_{i \ge 1}$, bounding the $R_1$ term
   via `helpermarkov_region_one_mass_le` and `conditional_joint_mistake_high_prob`, and bounding
   the $\sum_{i \ge 2}$ tail via `helpermarkov_region_mass_le`,
   `helpermarkov_simultaneous_jointPacError_le`, and the arithmetic-geometric series
   $\sum_{k=0}^\infty 2^{-0.1(k+2)} ((k+2)/2 + 2)$ shows that with probability at least
   $1 - \delta$ over $(S_1, S_2) \sim P^n \times P^n$,
   $$\Pr_{X \sim P}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge
     \widehat{f}_{S_2}(X) \ne f^\star(X)] \le 1100000 \left(
       \frac{d}{n}\,\mathrm{truncLog}\!\left(\mathrm{truncLog}\!\left(
         \min\!\left\{\frac{n}{d}, \frac{1}{\delta}\right\}\right)\right) +
       \frac{\mathrm{truncLog}(1 / \delta)}{n}\right).$$
2. **Majority-of-Three high-probability bound (`truncLog` form)**: applying the pairwise bound at
   confidence $\delta / 3$ to each marginal pair $(S_1, S_2)$, $(S_1, S_3)$, and $(S_2, S_3)$ of
   $(S_1, S_2, S_3) \sim P^n \times (P^n \times P^n)$ via measure-preserving projections and a
   union bound with `pacError_majOfThree_le` yields the `truncLog` bound with constant $6600000$
   for all $d \in \mathbb{N}$, $n \ge 1$, and $\delta \in (0, 1 / 2]$.
3. **Majority-of-Three high-probability bound (`Real.logb 2` form)**: when $1 \le d$ and
   $16 \le \min\{n / d, 1 / \delta\}$, `truncLog` coincides with `Real.logb 2` on both nested
   arguments and on $1 / \delta$, recovering the literal base-$2$ double-logarithm formula.

## Main declarations

- `Papers.arxiv_2403_08831.joint_mistake_high_prob`,
  `Papers.arxiv_2403_08831.joint_mistake_high_prob_of_hasVCDimFun`,
  `Papers.arxiv_2403_08831.exists_const_joint_mistake_high_prob`,
  `Papers.arxiv_2403_08831.exists_const_joint_mistake_high_prob_of_hasVCDimFun`.
- `Papers.arxiv_2403_08831.majOfThree_high_prob_truncLog`,
  `Papers.arxiv_2403_08831.majOfThree_high_prob_truncLog_of_hasVCDimFun`,
  `Papers.arxiv_2403_08831.exists_const_majOfThree_high_prob_truncLog`,
  `Papers.arxiv_2403_08831.exists_const_majOfThree_high_prob_truncLog_of_hasVCDimFun`.
- `Papers.arxiv_2403_08831.majOfThree_high_prob_logb`,
  `Papers.arxiv_2403_08831.majOfThree_high_prob_logb_of_hasVCDimFun`,
  `Papers.arxiv_2403_08831.exists_const_majOfThree_high_prob_logb`,
  `Papers.arxiv_2403_08831.exists_const_majOfThree_high_prob_logb_of_hasVCDimFun`.

## Source correspondence

- `\label{highprobboundsection:lemma1}` (`highprobbound5.tex:6-15, 48-75, 90-112`):
  `joint_mistake_high_prob`, `joint_mistake_high_prob_of_hasVCDimFun`,
  `exists_const_joint_mistake_high_prob`, `exists_const_joint_mistake_high_prob_of_hasVCDimFun`.
- `\label{highprobboundsection:theorem}` (`intro.tex:63-71`, `highprobbound5.tex:3, 17-27`):
  `majOfThree_high_prob_truncLog`, `majOfThree_high_prob_truncLog_of_hasVCDimFun`,
  `exists_const_majOfThree_high_prob_truncLog`,
  `exists_const_majOfThree_high_prob_truncLog_of_hasVCDimFun`, `majOfThree_high_prob_logb`,
  `majOfThree_high_prob_logb_of_hasVCDimFun`, `exists_const_majOfThree_high_prob_logb`,
  `exists_const_majOfThree_high_prob_logb_of_hasVCDimFun`.

## Formalization Notes

- In `\label{highprobboundsection:theorem}` (`intro.tex:69` and its restatement at
  `highprobbound5.tex:3`, `arXiv:2403.08831v1`), the display writes untruncated $\log = \log_2$ in
  $\frac{d}{n}\log(\log(\min\{n / d, 1 / \delta\})) + \frac{1}{n}\log(1 / \delta)$, whereas the
  proof (`highprobbound5.tex:24`) proves the bound with the truncated logarithm
  $\mathrm{Log}(x) = \max\{2, \log_2 x\}$. For $\min\{n / d, 1 / \delta\} \le 2$ (e.g., at
  $n = 2 d, \delta = 1 / 2$), $\log_2(\log_2(\min\{n / d, 1 / \delta\})) \le 0$ and the literal
  untruncated display collapses to $C / (2 d) \to 0$, refuted on finite probability spaces for
  every $C \in \mathbb{R}$ in
  `Papers.arxiv_2403_08831.exists_counterexample_majOfThree_untruncated_logb`
  (`Counterexamples.lean`). Both the unconditional `truncLog` theorem
  `majOfThree_high_prob_truncLog` matching `highprobbound5.tex:24` and the literal `Real.logb 2`
  theorem `majOfThree_high_prob_logb` under $1 \le d$ and $16 \le \min\{n / d, 1 / \delta\}$ are
  established below.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Truncated-Logarithm and Arithmetic-Geometric Series Helpers -/

section AnalyticHelpers

private lemma truncLog_two_pow (k : ℕ) (hk : 2 ≤ k) : truncLog ((2 : ℝ) ^ k) = (k : ℝ) := by
  have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)).trans_le (pow_le_pow_right₀ one_le_two hk)
  rw [truncLog_eq_logb_of_four_le hge4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private lemma truncLog_eight_mul_exp_le : truncLog (8 * Real.exp 1) ≤ 5 :=
  (truncLog_mono_nonneg (by positivity)
    (by linarith [Real.exp_one_lt_three] : 8 * Real.exp 1 ≤ (2 : ℝ) ^ (5 : ℕ))).trans_eq
    (truncLog_two_pow 5 (by decide))

private lemma truncLog_exp_mul_12000_le : truncLog (Real.exp 1 * 12000) ≤ 16 :=
  (truncLog_mono_nonneg (by positivity)
    (by linarith [Real.exp_one_lt_three] : Real.exp 1 * 12000 ≤ (2 : ℝ) ^ (16 : ℕ))).trans_eq
    (truncLog_two_pow 16 (by decide))

private lemma truncLog_sixteen_div_le {δ : ℝ} (hδ0 : 0 < δ) :
    truncLog (16 / δ) ≤ 3 * truncLog (1 / δ) := by
  have hpow := truncLog_two_pow_mul_le 4 (one_div_pos.mpr hδ0)
  simp only [Nat.cast_ofNat] at hpow
  rw [show (16 / δ : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (1 / δ) by ring]
  linarith [hpow, two_le_truncLog (1 / δ)]

private lemma truncLog_three_div_le {δ : ℝ} (hδ0 : 0 < δ) :
    truncLog (3 / δ) ≤ 2 * truncLog (1 / δ) := by
  have hsub := truncLog_mul_le_add (by norm_num : (0 : ℝ) < 3) (one_div_pos.mpr hδ0)
  have ht3 : truncLog 3 = 2 := truncLog_eq_two_of_le_four (by norm_num) (by norm_num)
  rw [show (3 / δ : ℝ) = 3 * (1 / δ) by ring]
  linarith [hsub, ht3, two_le_truncLog (1 / δ)]

private lemma truncLog_truncLog_min_three_div_le {x : ℝ} (hx : 0 ≤ x) {δ : ℝ} (hδ0 : 0 < δ) :
    truncLog (truncLog (min x (3 / δ))) ≤ 2 * truncLog (truncLog (min x (1 / δ))) := by
  let m₀ : ℝ := min x (1 / δ)
  rcases (le_min hx (one_div_pos.mpr hδ0).le : 0 ≤ m₀).eq_or_lt with hm₀_zero | hm₀_pos
  · have hx0 : x = 0 := by
      rcases min_eq_iff.mp hm₀_zero.symm with ⟨rfl, _⟩ | ⟨hinv, _⟩
      · rfl
      · exact False.elim ((one_div_pos.mpr hδ0).ne' hinv)
    subst hx0
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ 3 / δ), truncLog_zero, truncLog_two]
    linarith [two_le_truncLog (truncLog (min (0 : ℝ) (1 / δ)))]
  · have hle3 : min x (3 / δ) ≤ 3 * m₀ := by
      rcases le_total x (1 / δ) with hle | hle
      · exact (min_le_left x (3 / δ)).trans (by rw [show m₀ = x from min_eq_left hle]; linarith)
      · exact (min_le_right x (3 / δ)).trans_eq
          (by rw [show m₀ = 1 / δ from min_eq_right hle]; ring)
    have ht3 : truncLog 3 = 2 := truncLog_eq_two_of_le_four (by norm_num) (by norm_num)
    have hinner : truncLog (min x (3 / δ)) ≤ 2 * truncLog m₀ := by
      linarith [truncLog_mono_nonneg (le_min hx (by positivity)) hle3,
        truncLog_mul_le_add (by norm_num : (0 : ℝ) < 3) hm₀_pos, two_le_truncLog m₀]
    have h2 := truncLog_two_pow_mul_le 1 (truncLog_pos m₀)
    simp only [pow_one, Nat.cast_one] at h2
    linarith [(truncLog_mono (truncLog_pos _) hinner).trans h2, two_le_truncLog (truncLog m₀)]

private lemma head_iterated_truncLog_le {d n : ℕ} (hd : 1 ≤ d) (hn4 : 4 * d ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {p : ℝ} (hp0 : 0 ≤ p)
    (hp_le : p ≤ min 1 (12000 * (d : ℝ) * (truncLog (1 / δ)) ^ 2 / (δ * (n : ℝ)))) :
    truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * p * (n : ℝ) / (d : ℝ))) ≤
      6 * truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnd_ge4 : 4 ≤ (n : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by exact_mod_cast hn4)
  have hinv_ge2 : 2 ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  let m₀ : ℝ := min ((n : ℝ) / (d : ℝ)) (1 / δ)
  have hm₀_ge2 : 2 ≤ m₀ := le_min (by linarith) hinv_ge2
  have hm₀_pos : 0 < m₀ := by linarith
  have harg_le : Real.exp 1 * p * (n : ℝ) / (d : ℝ) ≤ (Real.exp 1 * 12000) * m₀ ^ 3 := by
    rcases le_total ((n : ℝ) / (d : ℝ)) (1 / δ) with hcase | hcase
    · have hm₀_eq : m₀ = (n : ℝ) / (d : ℝ) := min_eq_left hcase
      have hp1 : p ≤ 1 := hp_le.trans (min_le_left _ _)
      have hm₀_sq : 1 ≤ 12000 * m₀ ^ 2 := by nlinarith
      calc Real.exp 1 * p * (n : ℝ) / (d : ℝ)
          = Real.exp 1 * p * m₀ := by rw [hm₀_eq]; ring
        _ ≤ Real.exp 1 * 1 * m₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (Real.exp_pos 1).le)
              hm₀_pos.le
        _ ≤ Real.exp 1 * m₀ * (12000 * m₀ ^ 2) := by
            nlinarith [mul_pos (Real.exp_pos 1) hm₀_pos]
        _ = (Real.exp 1 * 12000) * m₀ ^ 3 := by ring
    · have hm₀_eq : m₀ = 1 / δ := min_eq_right hcase
      have hsq_le : (truncLog (1 / δ)) ^ 2 ≤ m₀ ^ 2 := by
        rw [← hm₀_eq]
        exact pow_le_pow_left₀ (truncLog_pos m₀).le (truncLog_le_self hm₀_ge2) 2
      calc Real.exp 1 * p * (n : ℝ) / (d : ℝ)
          = (Real.exp 1 * (n : ℝ) / (d : ℝ)) * p := by ring
        _ ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) *
              (12000 * (d : ℝ) * (truncLog (1 / δ)) ^ 2 / (δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hp_le.trans (min_le_right _ _)) (by positivity)
        _ = (Real.exp 1 * 12000) * m₀ * (truncLog (1 / δ)) ^ 2 := by
            rw [hm₀_eq]; field_simp [hd_pos.ne', hn_pos.ne', hδ0.ne']
        _ ≤ (Real.exp 1 * 12000) * m₀ * m₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = (Real.exp 1 * 12000) * m₀ ^ 3 := by ring
  have hcube_log : truncLog ((Real.exp 1 * 12000) * m₀ ^ 3) ≤ 11 * truncLog m₀ := by
    have h1 := truncLog_mul_le_add (by positivity : 0 < Real.exp 1 * 12000) (pow_pos hm₀_pos 3)
    rw [show m₀ ^ 3 = m₀ * (m₀ * m₀) by ring] at h1 ⊢
    linarith [truncLog_mul_le_add hm₀_pos (mul_pos hm₀_pos hm₀_pos),
      truncLog_mul_le_add hm₀_pos hm₀_pos, truncLog_exp_mul_12000_le, two_le_truncLog m₀]
  have hinner_le : truncLog (Real.exp 1 * p * (n : ℝ) / (d : ℝ)) ≤ 11 * truncLog m₀ :=
    (truncLog_mono_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hp0) hn_pos.le) hd_pos.le)
      harg_le).trans hcube_log
  have houter_arg : 8 * Real.exp 1 * truncLog (Real.exp 1 * p * (n : ℝ) / (d : ℝ)) ≤
      (8 * Real.exp 1) * ((2 : ℝ) ^ (4 : ℕ) * truncLog m₀) :=
    mul_le_mul_of_nonneg_left
      (hinner_le.trans (by nlinarith [two_le_truncLog m₀])) (by positivity)
  have h1 := truncLog_mul_le_add (by positivity : 0 < 8 * Real.exp 1)
    (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (4 : ℕ)) (truncLog_pos m₀))
  have h2 := truncLog_two_pow_mul_le 4 (truncLog_pos m₀)
  simp only [Nat.cast_ofNat] at h2
  change truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * p * (n : ℝ) / (d : ℝ))) ≤
    6 * truncLog (truncLog m₀)
  exact (truncLog_mono (mul_pos (by positivity) (truncLog_pos _)) houter_arg).trans
    (by linarith [truncLog_eight_mul_exp_le, two_le_truncLog (truncLog m₀)])

private lemma two_rpow_neg_one_tenth_lt : (2 : ℝ) ^ (-(1 / 10 : ℝ)) < 94 / 100 := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 10 : ℝ))
  have hr10 : r ^ (10 : ℕ) = 1 / 2 := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq : (22 / 25 : ℝ) ≤ (47 / 50 : ℝ) ^ (2 : ℕ) := by norm_num
  have h4 : (77 / 100 : ℝ) ≤ (47 / 50 : ℝ) ^ (4 : ℕ) :=
    (by norm_num : (77 / 100 : ℝ) ≤ (22 / 25 : ℝ) ^ (2 : ℕ)).trans
      (by simpa [← pow_mul] using pow_le_pow_left₀ (by norm_num) hsq 2)
  have h8 : (59 / 100 : ℝ) ≤ (47 / 50 : ℝ) ^ (8 : ℕ) :=
    (by norm_num : (59 / 100 : ℝ) ≤ (77 / 100 : ℝ) ^ (2 : ℕ)).trans
      (by simpa [← pow_mul] using pow_le_pow_left₀ (by norm_num) h4 2)
  have hlt10 : r ^ (10 : ℕ) < (94 / 100 : ℝ) ^ (10 : ℕ) := by
    rw [hr10, show (94 / 100 : ℝ) = 47 / 50 by norm_num,
      show (47 / 50 : ℝ) ^ (10 : ℕ) = (47 / 50 : ℝ) ^ (2 : ℕ) * (47 / 50 : ℝ) ^ (8 : ℕ) by ring]
    nlinarith
  exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 10 ≠ 0)).mp hlt10

private lemma hasSum_geom_arith_of_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 94 / 100) :
    ∃ S_val : ℝ, S_val ≤ 200 ∧
      HasSum (fun k : ℕ ↦ r ^ (k + 2) * (((k + 2 : ℕ) : ℝ) / 2 + 2)) S_val := by
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; linarith
  have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 2)) (r ^ 2 * (1 - r)⁻¹) :=
    ((hasSum_geometric_of_lt_one hr0.le (by linarith)).mul_left (r ^ 2)).congr fun _ ↦ by ring
  let u : ℕ → ℝ := fun m ↦ (m : ℝ) * r ^ m
  have harith_shift : HasSum (fun k : ℕ ↦ u (k + 2))
      (r / (1 - r) ^ 2 - ∑ m ∈ Finset.range 2, u m) :=
    (hasSum_nat_add_iff 2).mpr
      (by simpa [u] using hasSum_coe_mul_geometric_of_norm_lt_one hr_norm)
  let A : ℝ := r / (1 - r) ^ 2 - ∑ m ∈ Finset.range 2, u m
  let B : ℝ := r ^ 2 * (1 - r)⁻¹
  have hcomb : HasSum (fun k : ℕ ↦ r ^ (k + 2) * (((k + 2 : ℕ) : ℝ) / 2 + 2))
      ((1 / 2 : ℝ) * A + 2 * B) := by
    have hsum := (harith_shift.mul_left (1 / 2 : ℝ)).add (hgeom.mul_left 2)
    have hfun : (fun k : ℕ ↦ (1 / 2 : ℝ) * u (k + 2) + 2 * r ^ (k + 2)) =
        fun k : ℕ ↦ r ^ (k + 2) * (((k + 2 : ℕ) : ℝ) / 2 + 2) := by ext k; dsimp [u]; ring
    rwa [hfun] at hsum
  refine ⟨(1 / 2 : ℝ) * A + 2 * B, ?_, hcomb⟩
  have hA_le : A ≤ r / (1 - r) ^ 2 :=
    sub_le_self _ (Finset.sum_nonneg fun m _ ↦ by dsimp [u]; positivity)
  have hinv1 : (1 - r)⁻¹ ≤ (1 - 94 / 100 : ℝ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hinv2 : ((1 - r) ^ 2)⁻¹ ≤ ((1 - 94 / 100 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  have hA_bound : A ≤ (94 / 100 : ℝ) * ((1 - 94 / 100 : ℝ) ^ 2)⁻¹ := by
    refine hA_le.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul hr1.le hinv2 (inv_nonneg.mpr (sq_nonneg _)) (by norm_num)
  have hB_bound : B ≤ (94 / 100 : ℝ) ^ 2 * (1 - 94 / 100 : ℝ)⁻¹ :=
    mul_le_mul (pow_le_pow_left₀ hr0.le hr1.le 2) hinv1
      (inv_nonneg.mpr (by linarith)) (by norm_num)
  linarith [show (1 / 2 : ℝ) * ((94 / 100 : ℝ) * ((1 - 94 / 100 : ℝ) ^ 2)⁻¹) +
    2 * ((94 / 100 : ℝ) ^ 2 * (1 - 94 / 100 : ℝ)⁻¹) ≤ 200 by norm_num]

private lemma tail_tsum_le_of_simultaneous {X : Type*} [MeasurableSpace X]
    {ℱ : Set (X → Bool)} {d : ℕ} (hvc : HasVCDimFunLe ℱ d)
    (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {S : (Fin n → X) × (Fin n → X)}
    (hsim : ∀ i : ℕ, 2 ≤ i → P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0 →
      jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
          f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
        5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2) :
    (∑' k : ℕ, P.real (highProbErrorRegion P f_hat f_star n δ (k + 2)) *
      jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2)))
        f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)) ≤
      2000000 * (d : ℝ) / (n : ℝ) := by
  obtain ⟨S_val, hS_val_le, hS_hasSum⟩ :=
    hasSum_geom_arith_of_lt (by positivity) two_rpow_neg_one_tenth_lt
  let r : ℝ := (2 : ℝ) ^ (-(1 / 10 : ℝ))
  let c : ℝ := 10000 * (d : ℝ) / (n : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge2 : 2 ≤ truncLog (1 / δ) := two_le_truncLog (1 / δ)
  have hlog_pos : 0 < truncLog (1 / δ) := by linarith
  let b : ℕ → ℝ := fun k ↦ c * (r ^ (k + 2) * (((k + 2 : ℕ) : ℝ) / 2 + 2))
  have hb_hasSum : HasSum b (c * S_val) := hS_hasSum.mul_left c
  have hterm_le : ∀ k : ℕ,
      P.real (highProbErrorRegion P f_hat f_star n δ (k + 2)) *
        jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2)))
          f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ b k := fun k ↦ by
    let i : ℕ := k + 2
    by_cases hPR : P.real (highProbErrorRegion P f_hat f_star n δ i) = 0
    · change P.real (highProbErrorRegion P f_hat f_star n δ i) * _ ≤ b k
      rw [hPR, zero_mul]; dsimp [b, r]; positivity
    · have hmass := helpermarkov_region_mass_le hvc P hf herm hn hδ0 hδ1 i
      have herr := hsim i (by omega) hPR
      have hlog_i_pos : 0 < truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) := truncLog_pos _
      have hprod := mul_le_mul hmass herr (jointPacError_nonneg _ _ _ _) (by positivity)
      have hrpow_combine : (2 : ℝ) ^ i * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) = r ^ i := by
        dsimp [r]
        rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hlog_ratio : truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) / truncLog (1 / δ) ≤
          (i : ℝ) / 2 + 2 := by
        rw [show (2 : ℝ) ^ i * truncLog (1 / δ) / δ =
            (2 : ℝ) ^ i * (truncLog (1 / δ) * (1 / δ)) by ring]
        have hnum : truncLog ((2 : ℝ) ^ i * (truncLog (1 / δ) * (1 / δ))) ≤
            (i : ℝ) + 2 * truncLog (1 / δ) := by
          linarith [truncLog_two_pow_mul_le i (mul_pos hlog_pos (one_div_pos.mpr hδ0)),
            truncLog_mul_le_add hlog_pos (one_div_pos.mpr hδ0),
            truncLog_truncLog_le_truncLog (1 / δ)]
        calc truncLog ((2 : ℝ) ^ i * (truncLog (1 / δ) * (1 / δ))) / truncLog (1 / δ)
            ≤ ((i : ℝ) + 2 * truncLog (1 / δ)) / truncLog (1 / δ) :=
              div_le_div_of_nonneg_right hnum hlog_pos.le
          _ = (i : ℝ) / truncLog (1 / δ) + 2 := by
              rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne']
          _ ≤ (i : ℝ) / 2 + 2 := by gcongr
      have halg :
          (2000 * (2 : ℝ) ^ i * (d : ℝ) *
            truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) * truncLog (1 / δ) /
              (δ * (n : ℝ))) *
            (5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2) =
          c * (((2 : ℝ) ^ i * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ))) *
            (truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) / truncLog (1 / δ))) := by
        dsimp [c]; field_simp [hδ0.ne', hn_pos.ne', hlog_pos.ne']; ring
      change P.real (highProbErrorRegion P f_hat f_star n δ i) * _ ≤
        c * (r ^ i * ((i : ℝ) / 2 + 2))
      refine hprod.trans ?_
      rw [halg, hrpow_combine]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_ratio (by dsimp [r]; positivity)) hc_nn
  have hsum_lhs := herm.summable_mul_jointPacError_highProbErrorRegion P hf n hδ0.le S.1 S.2
  refine ((hsum_lhs.tsum_le_tsum hterm_le hb_hasSum.summable).trans_eq hb_hasSum.tsum_eq).trans ?_
  calc c * S_val ≤ c * 200 := mul_le_mul_of_nonneg_left hS_val_le hc_nn
    _ = 2000000 * (d : ℝ) / (n : ℝ) := by dsimp [c]; ring

private lemma probReal_inter_three_ge {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {A B C D : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) (hsub : A ∩ B ∩ C ⊆ D)
    {δ₁ δ₂ δ₃ : ℝ} (h1 : 1 - δ₁ ≤ ν.real A) (h2 : 1 - δ₂ ≤ ν.real B)
    (h3 : 1 - δ₃ ≤ ν.real C) :
    1 - (δ₁ + δ₂ + δ₃) ≤ ν.real D := by
  have hcompl_sub : Dᶜ ⊆ (Aᶜ ∪ Bᶜ) ∪ Cᶜ := fun ω hω ↦ by
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    exact hω (hsub ⟨⟨hnot.1.1, hnot.1.2⟩, hnot.2⟩)
  have hAc : ν.real Aᶜ ≤ δ₁ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hBc : ν.real Bᶜ ≤ δ₂ := by rw [probReal_compl_eq_one_sub hB]; linarith
  have hCc : ν.real Cᶜ ≤ δ₃ := by rw [probReal_compl_eq_one_sub hC]; linarith
  have hDc : ν.real Dᶜ ≤ δ₁ + δ₂ + δ₃ := by
    linarith [measureReal_mono (μ := ν) hcompl_sub,
      measureReal_union_le (Aᶜ ∪ Bᶜ) Cᶜ (μ := ν), measureReal_union_le Aᶜ Bᶜ (μ := ν)]
  rw [probReal_compl_eq_one_sub hD] at hDc
  linarith

private lemma probReal_of_ae_imp_inter {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {A B D : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hae : ∀ᵐ ω ∂ν, ω ∈ A → ω ∈ B → ω ∈ D)
    {δ₁ δ₂ : ℝ} (h1 : 1 - δ₁ ≤ ν.real A) (h2 : 1 - δ₂ ≤ ν.real B) :
    1 - (δ₁ + δ₂) ≤ ν.real D := by
  let E := (toMeasurable ν {ω | ¬ (ω ∈ A → ω ∈ B → ω ∈ D)})ᶜ
  have hE_prob : 1 - 0 ≤ ν.real E := by
    rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _), Measure.real,
      measure_toMeasurable, ae_iff.mp hae, ENNReal.toReal_zero]
  have hsub : E ∩ A ∩ B ⊆ D := fun ω ⟨⟨hE, hωA⟩, hωB⟩ ↦ by
    by_contra hnotD
    exact hE (subset_toMeasurable _ _ fun h ↦ hnotD (h hωA hωB))
  have hprob := probReal_inter_three_ge ν (measurableSet_toMeasurable _ _).compl hA hB hD
    hsub hE_prob h1 h2
  linarith

private lemma measureReal_preimage_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {proj : α → β}
    (hmp : MeasurePreserving proj μ ν) {E : Set β} (hE : MeasurableSet E) :
    μ.real (proj ⁻¹' E) = ν.real E := by
  simp only [Measure.real, hmp.measure_preimage hE.nullMeasurableSet]

end AnalyticHelpers

/-! ### 2. Pairwise Joint Mistake High-Probability Bound -/

section JointMistakeHighProb

variable {X : Type*} [MeasurableSpace X]

private lemma head_region_high_prob {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn4 : 4 * d ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ / 2 ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        P.real (highProbErrorRegion P f_hat f_star n δ 1) *
            jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ 1))
              f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
          48 * ((d : ℝ) / (n : ℝ) *
            truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            truncLog (1 / δ) / (n : ℝ))} := by
  let R₁ := highProbErrorRegion P f_hat f_star n δ 1
  let B₁ : ℝ := 48 * ((d : ℝ) / (n : ℝ) *
    truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) + truncLog (1 / δ) / (n : ℝ))
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by positivity) (truncLog_pos _).le)
    (div_nonneg (truncLog_pos _).le (by positivity)))
  by_cases hPR : P.real R₁ = 0
  · have huniv : {S : (Fin n → X) × (Fin n → X) |
        P.real R₁ * jointPacError (cond P R₁) f_star
          (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B₁} = Set.univ := by
      ext S; simp [hPR, hB₁_nn]
    rw [huniv, probReal_univ]; linarith
  · have hPR_pos : 0 < P.real R₁ := measureReal_nonneg.lt_of_ne' hPR
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hR₁_meas : MeasurableSet R₁ := herm.measurableSet_highProbErrorRegion P hf n δ 1
    have hsimon := conditional_joint_mistake_high_prob hvc P hf hR₁_meas hPR herm hn
      (δ := δ / 2) (by linarith) (by linarith)
    rw [show (8 : ℝ) / (δ / 2) = 16 / δ by field_simp [hδ0.ne']; norm_num] at hsimon
    have hhead_log := head_iterated_truncLog_le hd hn4 hδ0 hδ1 hPR_pos.le
      (helpermarkov_region_one_mass_le hvc P hf herm hn hδ0 hδ1)
    refine hsimon.trans (measureReal_mono fun S hS ↦ ?_)
    have hmul := mul_le_mul_of_nonneg_left hS hPR_pos.le
    have hcancel :
        P.real R₁ * (8 * max
          ((d : ℝ) * truncLog (8 * Real.exp 1 *
            truncLog (Real.exp 1 * P.real R₁ * (n : ℝ) / (d : ℝ))) / (P.real R₁ * (n : ℝ)))
          (truncLog (16 / δ) / (P.real R₁ * (n : ℝ)))) =
        8 * max
          ((d : ℝ) * truncLog (8 * Real.exp 1 *
            truncLog (Real.exp 1 * P.real R₁ * (n : ℝ) / (d : ℝ))) / (n : ℝ))
          (truncLog (16 / δ) / (n : ℝ)) := by
      rw [← mul_assoc, mul_comm (P.real R₁) 8, mul_assoc, mul_max_of_nonneg _ _ hPR_pos.le]
      congr 2 <;> field_simp [hPR_pos.ne', hn_pos.ne']
    rw [hcancel] at hmul
    have hterm1 :
        (d : ℝ) * truncLog (8 * Real.exp 1 *
          truncLog (Real.exp 1 * P.real R₁ * (n : ℝ) / (d : ℝ))) / (n : ℝ) ≤
        6 * ((d : ℝ) / (n : ℝ) *
          truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ)))) := by
      calc (d : ℝ) * truncLog (8 * Real.exp 1 *
              truncLog (Real.exp 1 * P.real R₁ * (n : ℝ) / (d : ℝ))) / (n : ℝ)
          = (d : ℝ) / (n : ℝ) * truncLog (8 * Real.exp 1 *
              truncLog (Real.exp 1 * P.real R₁ * (n : ℝ) / (d : ℝ))) := by ring
        _ ≤ (d : ℝ) / (n : ℝ) *
              (6 * truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ)))) :=
            mul_le_mul_of_nonneg_left hhead_log (by positivity)
        _ = 6 * ((d : ℝ) / (n : ℝ) *
              truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ)))) := by ring
    have hterm2 : truncLog (16 / δ) / (n : ℝ) ≤ 3 * (truncLog (1 / δ) / (n : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (truncLog_sixteen_div_le hδ0) hn_pos.le
    have hd_nn : 0 ≤ (d : ℝ) / (n : ℝ) *
        truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) :=
      mul_nonneg (by positivity) (truncLog_pos _).le
    have hδ_nn : 0 ≤ truncLog (1 / δ) / (n : ℝ) := div_nonneg (truncLog_pos _).le hn_pos.le
    have hmax_bound : max
        ((d : ℝ) * truncLog (8 * Real.exp 1 *
          truncLog (Real.exp 1 * P.real R₁ * (n : ℝ) / (d : ℝ))) / (n : ℝ))
        (truncLog (16 / δ) / (n : ℝ)) ≤
        6 * ((d : ℝ) / (n : ℝ) * truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
          truncLog (1 / δ) / (n : ℝ)) := max_le (by linarith) (by linarith)
    exact hmul.trans (by linarith)

/-- **Pairwise Joint Mistake High-Probability Bound for ERM Learners**: for any Boolean function
class $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`,
probability measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$, sample
size $n \ge 1$, and confidence parameter $\delta \in (0, 1 / 2]$, with probability at least
$1 - \delta$ over $(S_1, S_2) \sim P^n \times P^n$,
$$\Pr_{X \sim P}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge
  \widehat{f}_{S_2}(X) \ne f^\star(X)] \le 1100000 \left(
    \frac{d}{n}\,\mathrm{truncLog}\!\left(\mathrm{truncLog}\!\left(
      \min\!\left\{\frac{n}{d}, \frac{1}{\delta}\right\}\right)\right) +
    \frac{\mathrm{truncLog}(1 / \delta)}{n}\right).$$ -/
theorem joint_mistake_high_prob {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        jointPacError P f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
          1100000 * ((d : ℝ) / (n : ℝ) *
            truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            truncLog (1 / δ) / (n : ℝ))} := by
  let ν := (iidSampleMeasure P n).prod (iidSampleMeasure P n)
  let B : ℝ := 1100000 * ((d : ℝ) / (n : ℝ) *
    truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) + truncLog (1 / δ) / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (by positivity) (truncLog_pos _).le)
      (div_nonneg (truncLog_pos _).le hn_pos.le))
    have huniv : {S : (Fin n → X) × (Fin n → X) |
        jointPacError P f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B} =
        Set.univ := by
      ext S
      simp [hvc.eq_of_zero (herm.learned_mem hf S.1) hf,
        hvc.eq_of_zero (herm.learned_mem hf S.2) hf, hB_nn]
    rw [huniv, probReal_univ]; linarith
  · by_cases hn4 : 4 * d ≤ n
    · let E₁ : Set ((Fin n → X) × (Fin n → X)) :=
        {S | P.real (highProbErrorRegion P f_hat f_star n δ 1) *
            jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ 1))
              f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
          48 * ((d : ℝ) / (n : ℝ) *
            truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            truncLog (1 / δ) / (n : ℝ))}
      have hE₁_meas : MeasurableSet E₁ := by
        by_cases hPR1 : P.real (highProbErrorRegion P f_hat f_star n δ 1) = 0
        · have heq : E₁ = {S : (Fin n → X) × (Fin n → X) |
              (0 : ℝ) ≤ 48 * ((d : ℝ) / (n : ℝ) *
                truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                truncLog (1 / δ) / (n : ℝ))} := by
            ext S; dsimp only [E₁, Set.mem_ofPred_eq]; rw [hPR1, zero_mul]
          rw [heq]; exact measurableSet_le measurable_const measurable_const
        · have : IsProbabilityMeasure (cond P (highProbErrorRegion P f_hat f_star n δ 1)) :=
            isProbabilityMeasure_cond_of_real_ne_zero P hPR1
          exact measurableSet_le
            (measurable_const.mul
              (herm.measurable_jointPacError
                (cond P (highProbErrorRegion P f_hat f_star n δ 1)) hf n n))
            measurable_const
      let E₂ : Set ((Fin n → X) × (Fin n → X)) :=
        {S | ∀ i : ℕ, 2 ≤ i → P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0 →
          jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
              f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
            5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2}
      have hE₂_meas : MeasurableSet E₂ := by
        have heq : E₂ = ⋂ k : ℕ,
            if P.real (highProbErrorRegion P f_hat f_star n δ (k + 2)) = 0 then Set.univ
            else {S | jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2)))
                f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
              5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * ((k + 2 : ℕ) : ℝ)) * δ /
                (truncLog (1 / δ)) ^ 2} := by
          ext S; simp only [E₂, Set.mem_ofPred_eq, mem_iInter]
          refine ⟨fun h k ↦ ?_, fun h i hi hPR ↦ ?_⟩
          · split_ifs with h0
            · trivial
            · exact h (k + 2) (by omega) h0
          · simpa [show i - 2 + 2 = i by omega, hPR] using h (i - 2)
        rw [heq]; refine MeasurableSet.iInter fun k ↦ ?_
        split_ifs with h0
        · exact MeasurableSet.univ
        · have : IsProbabilityMeasure
              (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2))) :=
            isProbabilityMeasure_cond_of_real_ne_zero P h0
          exact measurableSet_le
            (herm.measurable_jointPacError
              (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2))) hf n n)
            measurable_const
      have hae : ∀ᵐ S ∂ν, S ∈ E₁ → S ∈ E₂ →
          jointPacError P f_star
            (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B :=
        (herm.ae_jointPacError_eq_add_tsum_highProbErrorRegion P hf n hδ0).mono
          fun S hdecomp hS₁ hS₂ ↦ by
            have hhead : P.real (highProbErrorRegion P f_hat f_star n δ 1) *
                jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ 1))
                  f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ _ := hS₁
            have htail := tail_tsum_le_of_simultaneous hvc P hf herm hn hδ0 hδ1 hS₂
            have hdn_nn : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
            have hδ_nn : 0 ≤ truncLog (1 / δ) / (n : ℝ) :=
              div_nonneg (truncLog_pos _).le hn_pos.le
            have hterm_d_nn : 0 ≤ (d : ℝ) / (n : ℝ) *
                truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) :=
              mul_nonneg hdn_nn (truncLog_pos _).le
            have hmul := mul_le_mul_of_nonneg_left
              (two_le_truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ)))) hdn_nn
            have halg : 2000000 * (d : ℝ) / (n : ℝ) =
                1000000 * ((d : ℝ) / (n : ℝ) * 2) := by ring
            dsimp [B]; linarith
      have hprob := probReal_of_ae_imp_inter ν hE₁_meas hE₂_meas
        (measurableSet_le (herm.measurable_jointPacError P hf n n) measurable_const) hae
        (head_region_high_prob hvc P hf herm hn hd_pos hn4 hδ0 hδ1)
        (helpermarkov_simultaneous_jointPacError_le P hf herm n hδ0)
      rwa [add_halves] at hprob
    · have hn_lt : (n : ℝ) < 4 * (d : ℝ) := by exact_mod_cast not_le.mp hn4
      have hB_ge1 : 1 ≤ B := by
        dsimp [B]
        have hdn : (1 / 4 : ℝ) ≤ (d : ℝ) / (n : ℝ) :=
          (div_le_div_iff₀ (by norm_num) hn_pos).mpr (by linarith)
        nlinarith [two_le_truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))),
          div_nonneg (truncLog_pos (1 / δ)).le hn_pos.le]
      have huniv : {S : (Fin n → X) × (Fin n → X) |
          jointPacError P f_star
            (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B} = Set.univ := by
        ext S; simp [(jointPacError_le_one P f_star _ _).trans hB_ge1]
      rw [huniv, probReal_univ]; linarith

/-- Specialization of `joint_mistake_high_prob` to a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem joint_mistake_high_prob_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        jointPacError P f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
          1100000 * ((d : ℝ) / (n : ℝ) *
            truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            truncLog (1 / δ) / (n : ℝ))} :=
  joint_mistake_high_prob hvc.hasVCDimFunLe P hf herm hn hδ0 hδ1

end JointMistakeHighProb

/-- Universal-constant formulation of the high-probability pairwise joint mistake bound across all
measurable instance spaces $\mathcal{X}$. -/
theorem exists_const_joint_mistake_high_prob.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        HasVCDimFunLe ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ), 1 ≤ n →
              ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
                1 - δ ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
                  {S : (Fin n → X) × (Fin n → X) |
                    jointPacError P f_star
                        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
                      c * ((d : ℝ) / (n : ℝ) *
                        truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                        truncLog (1 / δ) / (n : ℝ))} :=
  ⟨1100000, by norm_num, fun _ _ _ _ hvc P _ _ hf _ herm _ hn _ hδ0 hδ1 ↦
    joint_mistake_high_prob hvc P hf herm hn hδ0 hδ1⟩

/-- Universal-constant formulation of the high-probability pairwise joint mistake bound for
classes of exact VC dimension $d$ (`HasVCDimFun ℱ d`). -/
theorem exists_const_joint_mistake_high_prob_of_hasVCDimFun.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        HasVCDimFun ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ), 1 ≤ n →
              ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
                1 - δ ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
                  {S : (Fin n → X) × (Fin n → X) |
                    jointPacError P f_star
                        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
                      c * ((d : ℝ) / (n : ℝ) *
                        truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                        truncLog (1 / δ) / (n : ℝ))} :=
  ⟨1100000, by norm_num, fun _ _ _ _ hvc P _ _ hf _ herm _ hn _ hδ0 hδ1 ↦
    joint_mistake_high_prob_of_hasVCDimFun hvc P hf herm hn hδ0 hδ1⟩

/-! ### 3. High-Probability Generalization Bounds for Majority-of-Three -/

section MajorityOfThreeHighProb

variable {X : Type*} [MeasurableSpace X]

/-- **High-Probability PAC Error Bound for Majority-of-Three (`truncLog` form)**: for any Boolean
function class $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`,
probability measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$, sample
size $n \ge 1$, and confidence parameter $\delta \in (0, 1 / 2]$, with probability at least
$1 - \delta$ over $(S_1, S_2, S_3) \sim P^n \times (P^n \times P^n)$,
$$\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2}, \widehat{f}_{S_3})) \le
  6600000 \left(\frac{d}{n}\,\mathrm{truncLog}\!\left(\mathrm{truncLog}\!\left(
    \min\!\left\{\frac{n}{d}, \frac{1}{\delta}\right\}\right)\right) +
    \frac{\mathrm{truncLog}(1 / \delta)}{n}\right).$$ -/
theorem majOfThree_high_prob_truncLog {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ ((iidSampleMeasure P n).prod
      ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
      {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
        pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
          6600000 * ((d : ℝ) / (n : ℝ) *
            truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            truncLog (1 / δ) / (n : ℝ))} := by
  let μ := iidSampleMeasure P n
  let ν₂ := μ.prod μ
  let ν₃ := μ.prod (μ.prod μ)
  let B_pair : ℝ := 1100000 * ((d : ℝ) / (n : ℝ) *
    truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / (δ / 3)))) +
    truncLog (1 / (δ / 3)) / (n : ℝ))
  let E_pair : Set ((Fin n → X) × (Fin n → X)) :=
    {p | jointPacError P f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2) ≤
      B_pair}
  have hE_pair_meas : MeasurableSet E_pair :=
    measurableSet_le (herm.measurable_jointPacError P hf n n) measurable_const
  have hpair_prob : 1 - δ / 3 ≤ ν₂.real E_pair :=
    joint_mistake_high_prob hvc P hf herm hn (δ := δ / 3) (by linarith) (by linarith)
  let proj₁₂ : (Fin n → X) × (Fin n → X) × (Fin n → X) → (Fin n → X) × (Fin n → X) :=
    Prod.map id Prod.fst
  let proj₁₃ : (Fin n → X) × (Fin n → X) × (Fin n → X) → (Fin n → X) × (Fin n → X) :=
    Prod.map id Prod.snd
  let proj₂₃ : (Fin n → X) × (Fin n → X) × (Fin n → X) → (Fin n → X) × (Fin n → X) :=
    Prod.snd
  have hmp₁₂ : MeasurePreserving proj₁₂ ν₃ ν₂ :=
    (MeasurePreserving.id μ).prod measurePreserving_fst
  have hmp₁₃ : MeasurePreserving proj₁₃ ν₃ ν₂ :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have hmp₂₃ : MeasurePreserving proj₂₃ ν₃ ν₂ := measurePreserving_snd
  let B_maj : ℝ := 6600000 * ((d : ℝ) / (n : ℝ) *
    truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) + truncLog (1 / δ) / (n : ℝ))
  let Target : Set ((Fin n → X) × (Fin n → X) × (Fin n → X)) :=
    {S | pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤ B_maj}
  have h3B_le : 3 * B_pair ≤ B_maj := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hinv3 : (1 : ℝ) / (δ / 3) = 3 / δ := by field_simp [hδ0.ne']
    have ht_min : truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / (δ / 3)))) ≤
        2 * truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) := by
      rw [hinv3]; exact truncLog_truncLog_min_three_div_le (by positivity) hδ0
    have ht_δ : truncLog (1 / (δ / 3)) / (n : ℝ) ≤ 2 * (truncLog (1 / δ) / (n : ℝ)) := by
      rw [hinv3, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (truncLog_three_div_le hδ0) hn_pos.le
    have h1 := mul_le_mul_of_nonneg_left ht_min (by positivity : 0 ≤ (d : ℝ) / (n : ℝ))
    dsimp [B_pair, B_maj]; linarith
  have hsub : (proj₁₂ ⁻¹' E_pair) ∩ (proj₁₃ ⁻¹' E_pair) ∩ (proj₂₃ ⁻¹' E_pair) ⊆ Target :=
    fun S ⟨⟨h12, h13⟩, h23⟩ ↦ by
      have hm := pacError_majOfThree_le P f_hat f_star S.1 S.2.1 S.2.2
      have h12' : jointPacError P f_star
          (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2.1) ≤ B_pair := h12
      have h13' : jointPacError P f_star
          (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2.2) ≤ B_pair := h13
      have h23' : jointPacError P f_star
          (learnedFun f_hat f_star S.2.1) (learnedFun f_hat f_star S.2.2) ≤ B_pair := h23
      change pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤ B_maj
      linarith
  have hprob := probReal_inter_three_ge ν₃
    (hmp₁₂.measurable hE_pair_meas) (hmp₁₃.measurable hE_pair_meas)
    (hmp₂₃.measurable hE_pair_meas)
    (measurableSet_le (herm.measurable_pacError_majOfThree P hf n) measurable_const) hsub
    (by rw [measureReal_preimage_measurePreserving hmp₁₂ hE_pair_meas]; exact hpair_prob)
    (by rw [measureReal_preimage_measurePreserving hmp₁₃ hE_pair_meas]; exact hpair_prob)
    (by rw [measureReal_preimage_measurePreserving hmp₂₃ hE_pair_meas]; exact hpair_prob)
  linarith

/-- Specialization of `majOfThree_high_prob_truncLog` to a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem majOfThree_high_prob_truncLog_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ ((iidSampleMeasure P n).prod
      ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
      {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
        pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
          6600000 * ((d : ℝ) / (n : ℝ) *
            truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            truncLog (1 / δ) / (n : ℝ))} :=
  majOfThree_high_prob_truncLog hvc.hasVCDimFunLe P hf herm hn hδ0 hδ1

/-- **High-Probability PAC Error Bound for Majority-of-Three (`Real.logb 2` form)**: whenever
$1 \le d$ and $16 \le \min\{n / d, 1 / \delta\}$, `truncLog` coincides with `Real.logb 2` on both
nested arguments and on $1 / \delta$, so with probability at least $1 - \delta$ over
$(S_1, S_2, S_3) \sim P^n \times (P^n \times P^n)$,
$$\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2}, \widehat{f}_{S_3})) \le
  6600000 \left(\frac{d}{n}\,\log_2\!\left(\log_2\!\left(
    \min\!\left\{\frac{n}{d}, \frac{1}{\delta}\right\}\right)\right) +
    \frac{\log_2(1 / \delta)}{n}\right).$$ -/
theorem majOfThree_high_prob_logb {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmin : 16 ≤ min ((n : ℝ) / (d : ℝ)) (1 / δ)) :
    1 - δ ≤ ((iidSampleMeasure P n).prod
      ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
      {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
        pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
          6600000 * ((d : ℝ) / (n : ℝ) *
            Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            Real.logb 2 (1 / δ) / (n : ℝ))} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn : 1 ≤ n := by
    have hn_real : (16 : ℝ) * (d : ℝ) ≤ (n : ℝ) :=
      (le_div_iff₀ hd_pos).mp (hmin.trans (min_le_left _ _))
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have ht_δ : truncLog (1 / δ) = Real.logb 2 (1 / δ) :=
    truncLog_eq_logb_of_four_le
      ((by norm_num : (4 : ℝ) ≤ 16).trans (hmin.trans (min_le_right _ _)))
  have ht_inner : truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ)) =
      Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ)) :=
    truncLog_eq_logb_of_four_le ((by norm_num : (4 : ℝ) ≤ 16).trans hmin)
  have hlog16 : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← truncLog_eq_logb_of_four_le (by norm_num)]
    exact truncLog_two_pow 4 (by decide)
  have ht_outer : truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) =
      Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) := by
    rw [ht_inner, truncLog_eq_logb_of_four_le
      (hlog16.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hmin))]
  have hmain := majOfThree_high_prob_truncLog hvc P hf herm hn hδ0 hδ1
  rwa [ht_outer, ht_δ] at hmain

/-- Specialization of `majOfThree_high_prob_logb` to a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem majOfThree_high_prob_logb_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmin : 16 ≤ min ((n : ℝ) / (d : ℝ)) (1 / δ)) :
    1 - δ ≤ ((iidSampleMeasure P n).prod
      ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
      {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
        pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
          6600000 * ((d : ℝ) / (n : ℝ) *
            Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
            Real.logb 2 (1 / δ) / (n : ℝ))} :=
  majOfThree_high_prob_logb hvc.hasVCDimFunLe P hf herm hd hδ0 hδ1 hmin

end MajorityOfThreeHighProb

/-- Universal-constant formulation of `majOfThree_high_prob_truncLog` across all measurable
instance spaces $\mathcal{X}$. -/
theorem exists_const_majOfThree_high_prob_truncLog.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        HasVCDimFunLe ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ), 1 ≤ n →
              ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
                1 - δ ≤ ((iidSampleMeasure P n).prod
                  ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                  {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                    pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                      C * ((d : ℝ) / (n : ℝ) *
                        truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                        truncLog (1 / δ) / (n : ℝ))} :=
  ⟨6600000, by norm_num, fun _ _ _ _ hvc P _ _ hf _ herm _ hn _ hδ0 hδ1 ↦
    majOfThree_high_prob_truncLog hvc P hf herm hn hδ0 hδ1⟩

/-- Universal-constant formulation of `majOfThree_high_prob_truncLog` for classes of exact VC
dimension $d$ (`HasVCDimFun ℱ d`). -/
theorem exists_const_majOfThree_high_prob_truncLog_of_hasVCDimFun.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        HasVCDimFun ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ), 1 ≤ n →
              ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
                1 - δ ≤ ((iidSampleMeasure P n).prod
                  ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                  {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                    pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                      C * ((d : ℝ) / (n : ℝ) *
                        truncLog (truncLog (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                        truncLog (1 / δ) / (n : ℝ))} :=
  ⟨6600000, by norm_num, fun _ _ _ _ hvc P _ _ hf _ herm _ hn _ hδ0 hδ1 ↦
    majOfThree_high_prob_truncLog_of_hasVCDimFun hvc P hf herm hn hδ0 hδ1⟩

/-- Universal-constant formulation of `majOfThree_high_prob_logb` across all measurable instance
spaces $\mathcal{X}$ in the regime $1 \le d$ and $16 \le \min\{n / d, 1 / \delta\}$. -/
theorem exists_const_majOfThree_high_prob_logb.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        HasVCDimFunLe ℱ d → 1 ≤ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
              16 ≤ min ((n : ℝ) / (d : ℝ)) (1 / δ) →
              1 - δ ≤ ((iidSampleMeasure P n).prod
                ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                  pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                    C * ((d : ℝ) / (n : ℝ) *
                      Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                      Real.logb 2 (1 / δ) / (n : ℝ))} :=
  ⟨6600000, by norm_num, fun _ _ _ _ hvc hd P _ _ hf _ herm _ _ hδ0 hδ1 hmin ↦
    majOfThree_high_prob_logb hvc P hf herm hd hδ0 hδ1 hmin⟩

/-- Universal-constant formulation of `majOfThree_high_prob_logb` for classes of exact VC
dimension $d$ (`HasVCDimFun ℱ d`) in the regime $1 \le d$ and $16 \le \min\{n / d, 1 / \delta\}$.
-/
theorem exists_const_majOfThree_high_prob_logb_of_hasVCDimFun.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        HasVCDimFun ℱ d → 1 ≤ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
              16 ≤ min ((n : ℝ) / (d : ℝ)) (1 / δ) →
              1 - δ ≤ ((iidSampleMeasure P n).prod
                ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                  pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                    C * ((d : ℝ) / (n : ℝ) *
                      Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                      Real.logb 2 (1 / δ) / (n : ℝ))} :=
  ⟨6600000, by norm_num, fun _ _ _ _ hvc hd P _ _ hf _ herm _ _ hδ0 hδ1 hmin ↦
    majOfThree_high_prob_logb_of_hasVCDimFun hvc P hf herm hd hδ0 hδ1 hmin⟩

end Papers.arxiv_2403_08831
