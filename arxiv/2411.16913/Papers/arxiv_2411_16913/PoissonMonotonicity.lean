module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2411_16913.PoissonPsiDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2411_16913.PoissonSeriesLimits

/-!
# Normal and Anomalous Intensity Monotonicity of Poisson Entropies

This module establishes the intensity-monotonicity, concavity, parameter-antitonicity, and
anomalous non-monotonicity results for discrete entropies of the Poisson distribution in
`arXiv:2411.16913v1`:

1. **Normal intensity behavior**: strict concavity and concavity of `poissonShannonEntropy` on
   `(0, ∞)` (complementing `poissonShannonEntropy_strictMonoOn`), and strict increasing behavior
   on `(0, ∞)` of `poissonRenyiEntropy`, `poissonTsallisEntropy`, and
   `poissonSharmaMittalEntropy`, together with strict parameter antitonicity in `α` and `β` for
   general non-degenerate discrete distributions and the Poisson distribution.
2. **Small-`α` anomalous behavior of `poissonGenRenyiOne`**: definition, series representation,
   strict positivity on `(0, 1)`, boundary value at `1`, right-hand zero limit at `0`, and
   derivative identity for `poissonRho`, yielding open intervals `J ⊆ (0, 1)` arbitrarily close
   to `0` on which `lam ↦ poissonGenRenyiOne α lam` strictly decreases in a neighborhood of `1`.
3. **Large-`α` anomalous behavior of `poissonGenRenyiOne`**: explicit decrease of
   `poissonGenRenyiOne 50` between `103 / 100` and `107 / 100` (after rising from `1` to
   `103 / 100`), non-monotonicity on `[1, 23 / 20]`, and an open interval `J ⊆ (1, ∞)` containing
   `50` on which `lam ↦ poissonGenRenyiOne α lam` strictly decreases on a subinterval of
   `[1, 23 / 20]`.
4. **Normal and anomalous regimes of `poissonGenRenyiTwo`**: parameter symmetry, strict
   increasing behavior on `(0, ∞)` when `α` and `β` lie on opposite sides of `1` (allowing
   equality with `1` on one side), transfer of strict decrease from `poissonGenRenyiOne` to
   `poissonGenRenyiTwo` for `β` near `α`, and unconditional small-parameter and large-parameter
   anomalous witnesses.

All results are proved under standard Lean axioms.

## Main declarations
- `poissonShannonEntropy_strictConcaveOn`, `poissonShannonEntropy_concaveOn`,
  `poissonShannonEntropy_strictMonoOn_and_concaveOn`, `poissonRenyiEntropy_strictMonoOn`,
  `poissonTsallisEntropy_strictMonoOn`, `poissonSharmaMittalEntropy_strictMonoOn`.
- `tsallisEntropy_strictAnti_alpha`, `renyiEntropy_strictAnti_alpha`,
  `sharmaMittalEntropy_strictAnti_alpha`, `sharmaMittalEntropy_strictAnti_beta`,
  `poissonTsallisEntropy_strictAntiOn_alpha`, `poissonRenyiEntropy_strictAntiOn_alpha`,
  `poissonSharmaMittalEntropy_strictAntiOn_alpha`,
  `poissonSharmaMittalEntropy_strictAntiOn_beta`.
- `poissonRho`, `poissonRho_eq_series_from_zero`, `poissonRho_eq_series`, `poissonRho_pos`,
  `poissonRho_one`, `tendsto_poissonRho_nhdsGT_zero`, `hasDerivAt_poissonRho`,
  `exists_interval_near_zero_poissonGenRenyiOne_strictAntiOn_near_one`,
  `exists_Ioo_subset_Ioo_zero_one_poissonGenRenyiOne_strictAntiOn`.
- `poissonGenRenyiOne_fifty_increasing_witness`, `poissonGenRenyiOne_fifty_decreasing_witness`,
  `not_monotoneOn_poissonGenRenyiOne_fifty`,
  `exists_Ioo_subset_Ioi_one_poissonGenRenyiOne_strictAntiOn`.
- `genRenyiEntropyTwo_symm`, `poissonGenRenyiTwo_symm`, `poissonGenRenyiTwo_strictMonoOn`,
  `poissonGenRenyiTwo_monotoneOn`, `poissonGenRenyiTwo_anomalous_of_strictAntiOn`,
  `exists_small_alpha_beta_poissonGenRenyiTwo_strictAntiOn`,
  `exists_large_alpha_beta_poissonGenRenyiTwo_strictAntiOn`.

## Source correspondence
In `entropies.tex`:
- `\label{prop:normal}` (`(i)`--`(iv)`): `poissonShannonEntropy_strictConcaveOn`,
  `poissonShannonEntropy_concaveOn`, `poissonShannonEntropy_strictMonoOn_and_concaveOn`,
  `poissonRenyiEntropy_strictMonoOn`, `poissonTsallisEntropy_strictMonoOn`,
  `poissonSharmaMittalEntropy_strictMonoOn`.
- Remarks after `\label{prop:normal}`:
  `tsallisEntropy_strictAnti_alpha`, `sharmaMittalEntropy_strictAnti_alpha`,
  `sharmaMittalEntropy_strictAnti_beta`, `poissonTsallisEntropy_strictAntiOn_alpha`,
  `poissonSharmaMittalEntropy_strictAntiOn_alpha`,
  `poissonSharmaMittalEntropy_strictAntiOn_beta`.
- `\label{prop:anomalGR1zero}`: `poissonRho`,
  `poissonRho_eq_series`, `poissonRho_pos`, `poissonRho_one`, `tendsto_poissonRho_nhdsGT_zero`,
  `hasDerivAt_poissonRho`, `exists_interval_near_zero_poissonGenRenyiOne_strictAntiOn_near_one`,
  `exists_Ioo_subset_Ioo_zero_one_poissonGenRenyiOne_strictAntiOn`.
- `\label{rem:anomGR1largealpha}`: `poissonGenRenyiOne_fifty_increasing_witness`,
  `poissonGenRenyiOne_fifty_decreasing_witness`, `not_monotoneOn_poissonGenRenyiOne_fifty`,
  `exists_Ioo_subset_Ioi_one_poissonGenRenyiOne_strictAntiOn`.
- `\label{th:GR}` (`(1)`--`(2)`): `genRenyiEntropyTwo_symm`, `poissonGenRenyiTwo_symm`,
  `poissonGenRenyiTwo_strictMonoOn`, `poissonGenRenyiTwo_monotoneOn`,
  `poissonGenRenyiTwo_anomalous_of_strictAntiOn`,
  `exists_small_alpha_beta_poissonGenRenyiTwo_strictAntiOn`,
  `exists_large_alpha_beta_poissonGenRenyiTwo_strictAntiOn`.

## Formalization Notes
None.
-/

public section
noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace Papers.arxiv_2411_16913

/-! ### 1. Normal intensity behavior, Shannon concavity, and parameter antitonicity -/

private lemma add_one_sq_le_four_mul_two_pow (j : ℕ) :
    ((j : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · have hstep : (((m + 3 + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * (((m + 3 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih zero_le_two).trans_eq (by ring))

private def poissonProbDeriv (lam : ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then 0 else poissonProb lam (i - 1)) - poissonProb lam i

private lemma hasDerivAt_poissonProb (lam : ℝ) (i : ℕ) :
    HasDerivAt (fun l ↦ poissonProb l i) (poissonProbDeriv lam i) lam := by
  have hexp : HasDerivAt (fun l ↦ Real.exp (-l)) (-Real.exp (-lam)) lam :=
    ((hasDerivAt_id lam).neg.exp).congr_deriv (by simp)
  rcases i with _ | k
  · have heq : (fun l ↦ poissonProb l 0) = fun l ↦ Real.exp (-l) := by ext l; simp
    rw [heq]; exact hexp.congr_deriv (by simp [poissonProbDeriv])
  · have hpow : HasDerivAt (fun l ↦ l ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * lam ^ k) lam := by
      simpa using hasDerivAt_pow (k + 1) lam
    have heq : (fun l ↦ poissonProb l (k + 1)) =
        fun l ↦ (Real.exp (-l) * l ^ (k + 1)) / ((k + 1).factorial : ℝ) := by
      ext l; rw [poissonProb_def]
    rw [heq]
    refine ((hexp.mul hpow).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    simp only [poissonProbDeriv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      poissonProb_def, Nat.factorial_succ, Nat.cast_mul]
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity,
      show (k.factorial : ℝ) ≠ 0 by positivity]
    ring

private lemma summable_poissonProb_mul_of_sq_bound {c : ℕ → ℝ}
    (hc : ∀ i : ℕ, |c i| ≤ ((i : ℝ) + 1) ^ 2) {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (fun i : ℕ ↦ poissonProb lam i * c i) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * lam)).mul_left 4)
    fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonProb_nonneg hlam i)]
  have hp_le : poissonProb lam i ≤ lam ^ i / (i.factorial : ℝ) := by
    rw [poissonProb_def]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (pow_nonneg hlam i))
        |>.trans_eq (one_mul _)) (by positivity)
  exact (mul_le_mul hp_le ((hc i).trans (add_one_sq_le_four_mul_two_pow i))
    (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)

private lemma hasDerivAt_tsum_poissonProb_mul {c : ℕ → ℝ}
    (hc : ∀ i : ℕ, |c i| ≤ ((i : ℝ) + 1) ^ 2) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ ∑' i : ℕ, poissonProb l i * c i)
      (∑' i : ℕ, poissonProb lam i * (c (i + 1) - c i)) lam := by
  let R : ℝ := lam + 1
  let maj : ℕ → ℝ := fun i ↦
    (if i = 0 then 0 else 16 * ((2 * R) ^ (i - 1) / ((i - 1).factorial : ℝ))) +
      4 * ((2 * R) ^ i / (i.factorial : ℝ))
  have hmaj_left : Summable
      (fun i : ℕ ↦ if i = 0 then (0 : ℝ)
        else 16 * ((2 * R) ^ (i - 1) / ((i - 1).factorial : ℝ))) :=
    (summable_nat_add_iff 1).mp
      (by simpa using (Real.summable_pow_div_factorial (2 * R)).mul_left 16)
  have hmaj : Summable maj :=
    hmaj_left.add ((Real.summable_pow_div_factorial (2 * R)).mul_left 4)
  have hbound : ∀ i : ℕ, ∀ l ∈ Ioo (0 : ℝ) R, ‖poissonProbDeriv l i * c i‖ ≤ maj i := by
    intro i l hl
    have hp_R : ∀ j : ℕ, poissonProb l j ≤ R ^ j / (j.factorial : ℝ) := fun j ↦ by
      rw [poissonProb_def]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [hl.1]))
          (pow_le_pow_left₀ hl.1.le hl.2.le j) (pow_nonneg hl.1.le j) zero_le_one).trans_eq
          (one_mul _)) (by positivity)
    have hif_nn : 0 ≤ (if i = 0 then 0 else poissonProb l (i - 1)) := by
      split_ifs <;> [exact le_rfl; exact poissonProb_nonneg hl.1.le _]
    have htri : |poissonProbDeriv l i| ≤
        (if i = 0 then 0 else poissonProb l (i - 1)) + poissonProb l i :=
      (abs_sub _ _).trans
        (by rw [abs_of_nonneg hif_nn, abs_of_nonneg (poissonProb_nonneg hl.1.le i)])
    rw [Real.norm_eq_abs, abs_mul]
    have hmul := mul_le_mul htri (hc i) (abs_nonneg _)
      (add_nonneg hif_nn (poissonProb_nonneg hl.1.le i))
    rw [add_mul] at hmul
    refine hmul.trans (add_le_add ?_ ?_)
    · rcases i with _ | k
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hk2 : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (4 * (2 : ℝ) ^ k) :=
          (show (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]).trans
            (mul_le_mul_of_nonneg_left (add_one_sq_le_four_mul_two_pow k) (by norm_num))
        exact (mul_le_mul (hp_R k) hk2 (by positivity) (by positivity)).trans_eq
          (by rw [mul_pow]; ring)
    · exact (mul_le_mul (hp_R i) (add_one_sq_le_four_mul_two_pow i)
        (by positivity) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hmem : lam ∈ Ioo (0 : ℝ) R := ⟨hlam, by dsimp [R]; linarith⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo
    (fun i l _ ↦ (hasDerivAt_poissonProb l i).mul_const (c i)) hbound hmem
    (summable_poissonProb_mul_of_sq_bound hc hlam.le) hmem
  refine hd.congr_deriv ?_
  have hs0 := summable_poissonProb_mul_of_sq_bound hc hlam.le
  have hs_shift : Summable (fun i : ℕ ↦ poissonProb lam (i + 1) * c (i + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hs_succ : Summable (fun i : ℕ ↦ poissonProb lam i * c (i + 1)) := by
    have h4 := summable_poissonProb_mul_of_sq_bound (c := fun i ↦ (4 : ℝ)⁻¹ * c (i + 1))
      (fun i ↦ by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
        linarith [hc (i + 1), show (((i + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]]) hlam.le
    exact (h4.mul_left 4).congr fun i ↦ by ring
  have hs_der : Summable (fun i : ℕ ↦ poissonProbDeriv lam i * c i) :=
    Summable.of_norm_bounded hmaj fun i ↦ hbound i lam hmem
  rw [hs_der.tsum_eq_zero_add, show (∑' i : ℕ, poissonProbDeriv lam (i + 1) * c (i + 1)) =
      (∑' i : ℕ, poissonProb lam i * c (i + 1)) -
        ∑' i : ℕ, poissonProb lam (i + 1) * c (i + 1) by
    rw [← hs_succ.tsum_sub hs_shift]; exact tsum_congr fun i ↦ by simp [poissonProbDeriv, sub_mul],
    show poissonProbDeriv lam 0 * c 0 = -(poissonProb lam 0 * c 0) by simp [poissonProbDeriv],
    show -(poissonProb lam 0 * c 0) +
        ((∑' i : ℕ, poissonProb lam i * c (i + 1)) -
          ∑' i : ℕ, poissonProb lam (i + 1) * c (i + 1)) =
      (∑' i : ℕ, poissonProb lam i * c (i + 1)) -
        (poissonProb lam 0 * c 0 + ∑' i : ℕ, poissonProb lam (i + 1) * c (i + 1)) by ring,
    ← hs0.tsum_eq_zero_add, ← hs_succ.tsum_sub hs0]
  exact tsum_congr fun i ↦ (mul_sub _ _ _).symm

private lemma log_factorial_le_sq_nat (i : ℕ) : Real.log (i.factorial : ℝ) ≤ (i : ℝ) ^ 2 := by
  have hfac : (i.factorial : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left (Nat.le_succ i) i)
  have hlog := Real.log_le_log (by positivity) hfac
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have h1 : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
  exact hlog.trans ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg i)).trans_eq (sq (i : ℝ)).symm)

private lemma abs_log_factorial_le_add_one_sq (i : ℕ) :
    |Real.log (i.factorial : ℝ)| ≤ ((i : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos i)))]
  nlinarith [log_factorial_le_sq_nat i, Nat.cast_nonneg (α := ℝ) i]

private lemma abs_log_add_one_le_add_one_sq (i : ℕ) :
    |Real.log ((i : ℝ) + 1)| ≤ ((i : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]))]
  nlinarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1),
    Nat.cast_nonneg (α := ℝ) i]

private def shannonDeriv (lam : ℝ) : ℝ :=
  (∑' i : ℕ, poissonProb lam i * Real.log ((i : ℝ) + 1)) - Real.log lam

private lemma hasDerivAt_poissonShannonEntropy {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt poissonShannonEntropy (shannonDeriv lam) lam := by
  have heq : poissonShannonEntropy =ᶠ[𝓝 lam]
      fun l ↦ -l * Real.log l + l + ∑' i : ℕ, poissonProb l i * Real.log (i.factorial : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with l hl
    rw [poissonShannonEntropy_eq_tsum_from_zero hl,
      Real.log_div hl.ne' (Real.exp_pos 1).ne', Real.log_exp, ← tsum_mul_left,
      show (∑' i : ℕ, Real.exp (-l) * (l ^ i * Real.log (i.factorial : ℝ) / (i.factorial : ℝ))) =
        ∑' i : ℕ, poissonProb l i * Real.log (i.factorial : ℝ) from
        tsum_congr fun i ↦ by rw [poissonProb_def]; ring]
    ring
  have hbase : HasDerivAt (fun l ↦ -l * Real.log l + l) (-Real.log lam) lam :=
    ((((hasDerivAt_id lam).neg.mul (Real.hasDerivAt_log hlam.ne')).add
      (hasDerivAt_id lam))).congr_deriv
      (by simp only [id_eq, Pi.neg_apply]; field_simp [hlam.ne']; ring)
  refine ((hbase.add (hasDerivAt_tsum_poissonProb_mul abs_log_factorial_le_add_one_sq
    hlam)).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [shannonDeriv]
  have hdiff : ∀ i : ℕ,
      Real.log ((i + 1).factorial : ℝ) - Real.log (i.factorial : ℝ) = Real.log ((i : ℝ) + 1) := by
    intro i
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hdiff]; ring

private lemma hasDerivAt_shannonDeriv {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt shannonDeriv
      ((∑' i : ℕ, poissonProb lam i * Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1))) - lam⁻¹) lam := by
  refine ((hasDerivAt_tsum_poissonProb_mul abs_log_add_one_le_add_one_sq hlam).sub
    (Real.hasDerivAt_log hlam.ne')).congr_deriv ?_
  congr 1; refine tsum_congr fun i ↦ ?_
  rw [Real.log_div (by positivity) (by positivity), Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two]

private lemma deriv_shannonDeriv_neg {lam : ℝ} (hlam : 0 < lam) :
    deriv shannonDeriv lam < 0 := by
  rw [(hasDerivAt_shannonDeriv hlam).deriv]
  have hsub : ∀ i : ℕ, ((i : ℝ) + 2) / ((i : ℝ) + 1) - 1 = 1 / ((i : ℝ) + 1) := fun i ↦ by
    field_simp [show ((i : ℝ) + 1) ≠ 0 by positivity]; ring
  have hs_lhs : Summable
      (fun i : ℕ ↦ poissonProb lam i * Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1))) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (poissonProb_nonneg hlam.le i)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))))
      (fun i ↦ mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (by positivity)).trans
          ((hsub i).trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
            (by positivity)))) (poissonProb_nonneg hlam.le i))
      ((hasSum_poissonProb lam).summable.mul_right 1)
  have hs_rhs : Summable (fun i : ℕ ↦ poissonProb lam (i + 1) / lam) :=
    ((summable_nat_add_iff 1).mpr (hasSum_poissonProb lam).summable).div_const lam
  have hterm_lt : ∀ i : ℕ,
      poissonProb lam i * Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) <
        poissonProb lam (i + 1) / lam := fun i ↦ by
    have hne : ((i : ℝ) + 2) / ((i : ℝ) + 1) ≠ 1 := fun h ↦ by
      have := (div_eq_one_iff_eq (by positivity)).mp h; linarith
    have hlog := (Real.log_lt_sub_one_of_pos (by positivity) hne).trans_eq (hsub i)
    have hmul := mul_lt_mul_of_pos_left hlog (poissonProb_pos hlam i)
    have hrec : poissonProb lam i * (1 / ((i : ℝ) + 1)) = poissonProb lam (i + 1) / lam := by
      have h := poissonProb_succ_mul lam i; rw [Nat.cast_add, Nat.cast_one] at h
      field_simp [hlam.ne', show ((i : ℝ) + 1) ≠ 0 by positivity]; linarith
    rwa [hrec] at hmul
  have hsum_lt := hs_lhs.tsum_lt_tsum (fun i ↦ (hterm_lt i).le) (hterm_lt 0) hs_rhs
  have hrhs_eq : (∑' i : ℕ, poissonProb lam (i + 1) / lam) = (1 - Real.exp (-lam)) / lam := by
    rw [tsum_div_const]
    have h0 := (hasSum_poissonProb lam).summable.tsum_eq_zero_add
    rw [tsum_poissonProb, poissonProb_zero] at h0; congr 1; linarith
  have hlt_inv : (1 - Real.exp (-lam)) / lam < lam⁻¹ := by
    rw [← one_div]; exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-lam)]) hlam
  linarith

/-- Strict concavity of `poissonShannonEntropy` as a function of intensity on `(0, ∞)`. -/
theorem poissonShannonEntropy_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ioi 0) poissonShannonEntropy := by
  have hdiff_sh : DifferentiableOn ℝ poissonShannonEntropy (Ioi 0) := fun l hl ↦
    (hasDerivAt_poissonShannonEntropy hl).differentiableAt.differentiableWithinAt
  have hdiff_d : DifferentiableOn ℝ shannonDeriv (Ioi 0) := fun l hl ↦
    (hasDerivAt_shannonDeriv hl).differentiableAt.differentiableWithinAt
  have hanti_d : StrictAntiOn shannonDeriv (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hdiff_d.continuousOn fun l hl ↦ by
      rw [interior_Ioi] at hl; exact deriv_shannonDeriv_neg hl
  have hanti_deriv : StrictAntiOn (deriv poissonShannonEntropy) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_poissonShannonEntropy hx).deriv, (hasDerivAt_poissonShannonEntropy hy).deriv]
    exact hanti_d hx hy hxy
  exact hanti_deriv.strictConcaveOn_of_deriv (convex_Ioi 0) hdiff_sh.continuousOn

/-- Concavity of `poissonShannonEntropy` as a function of intensity on `(0, ∞)`. -/
theorem poissonShannonEntropy_concaveOn :
    ConcaveOn ℝ (Set.Ioi 0) poissonShannonEntropy :=
  poissonShannonEntropy_strictConcaveOn.concaveOn

/-- The Poisson Shannon entropy is both strictly increasing and concave on `(0, ∞)`. -/
theorem poissonShannonEntropy_strictMonoOn_and_concaveOn :
    StrictMonoOn poissonShannonEntropy (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) poissonShannonEntropy :=
  ⟨poissonShannonEntropy_strictMonoOn, poissonShannonEntropy_concaveOn⟩

/-- For `α > 0` with `α ≠ 1`, `lam ↦ poissonRenyiEntropy α lam` is strictly increasing on
`(0, ∞)`. -/
theorem poissonRenyiEntropy_strictMonoOn {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    StrictMonoOn (poissonRenyiEntropy α) (Set.Ioi 0) := fun l₁ hl₁ l₂ hl₂ hlt ↦ by
  rw [poissonRenyiEntropy_eq_log_poissonPsi, poissonRenyiEntropy_eq_log_poissonPsi]
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (poissonPsi_pos hα0 hl₁) (poissonPsi_strictMonoOn hα0 hlt1 hl₁ hl₂ hlt))
      (inv_pos.mpr (sub_pos.mpr hlt1))
  · exact mul_lt_mul_of_neg_left
      (Real.log_lt_log (poissonPsi_pos hα0 hl₂) (poissonPsi_strictAntiOn hgt1 hl₁ hl₂ hlt))
      (inv_lt_zero.mpr (sub_neg.mpr hgt1))

/-- For `α > 0` with `α ≠ 1`, `lam ↦ poissonTsallisEntropy α lam` is strictly increasing on
`(0, ∞)`. -/
theorem poissonTsallisEntropy_strictMonoOn {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    StrictMonoOn (poissonTsallisEntropy α) (Set.Ioi 0) := fun l₁ hl₁ l₂ hl₂ hlt ↦ by
  rw [poissonTsallisEntropy_eq_poissonPsi, poissonTsallisEntropy_eq_poissonPsi]
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (poissonPsi_strictMonoOn hα0 hlt1 hl₁ hl₂ hlt) 1)
      (inv_pos.mpr (sub_pos.mpr hlt1))
  · exact mul_lt_mul_of_neg_left
      (sub_lt_sub_right (poissonPsi_strictAntiOn hgt1 hl₁ hl₂ hlt) 1)
      (inv_lt_zero.mpr (sub_neg.mpr hgt1))

/-- For `α > 0` with `α ≠ 1` and `β ≠ 1` (in particular `β > 0`, `β ≠ 1`),
`lam ↦ poissonSharmaMittalEntropy α β lam` is strictly increasing on `(0, ∞)`. -/
theorem poissonSharmaMittalEntropy_strictMonoOn {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hβ1 : β ≠ 1) : StrictMonoOn (poissonSharmaMittalEntropy α β) (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  have hsm_eq : ∀ {l : ℝ}, 0 < l → poissonSharmaMittalEntropy α β l =
      (1 - β)⁻¹ * (Real.exp ((1 - β) * poissonRenyiEntropy α l) - 1) := fun {l} hl ↦ by
    rw [poissonSharmaMittalEntropy_eq_poissonPsi, poissonRenyiEntropy_eq_log_poissonPsi,
      Real.rpow_def_of_pos (poissonPsi_pos hα0 hl)]
    congr 2; congr 1; ring
  rw [hsm_eq hl₁, hsm_eq hl₂]
  have hren := poissonRenyiEntropy_strictMonoOn hα0 hα1 hl₁ hl₂ hlt
  rcases lt_or_gt_of_ne hβ1 with hlt1 | hgt1
  · have h1b : 0 < 1 - β := sub_pos.mpr hlt1
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hren h1b)) 1)
      (inv_pos.mpr h1b)
  · have h1b : 1 - β < 0 := sub_neg.mpr hgt1
    exact mul_lt_mul_of_neg_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hren h1b)) 1)
      (inv_lt_zero.mpr h1b)

private def expSlope (x : ℝ) : ℝ := (Real.exp x - 1) / x

private lemma hasDerivAt_expSlope {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expSlope (((x - 1) * Real.exp x + 1) / x ^ 2) x :=
  (((Real.hasDerivAt_exp x).sub (hasDerivAt_const x 1)).div (hasDerivAt_id x) hx).congr_deriv
    (by simp only [id_eq, Pi.sub_apply]; ring)

private lemma deriv_expSlope_pos {x : ℝ} (hx : x ≠ 0) : 0 < deriv expSlope x := by
  rw [(hasDerivAt_expSlope hx).deriv]
  have hmul := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hx)) (Real.exp_pos x)
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  exact div_pos (by linarith) (sq_pos_of_ne_zero hx)

private lemma expSlope_strictMono {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hlt : x₁ < x₂) :
    expSlope x₁ < expSlope x₂ := by
  rcases lt_or_gt_of_ne hx₁ with hx₁_lt | hx₁_gt
  · rcases lt_or_gt_of_ne hx₂ with hx₂_lt | hx₂_gt
    · refine strictMonoOn_of_deriv_pos (convex_Iio 0)
        (fun y hy ↦ (hasDerivAt_expSlope (mem_Iio.mp hy).ne).continuousAt.continuousWithinAt)
        (fun y hy ↦ ?_) hx₁_lt hx₂_lt hlt
      rw [interior_Iio] at hy; exact deriv_expSlope_pos hy.ne
    · have h1 : expSlope x₁ < 1 := by
        rw [expSlope, div_lt_one_of_neg hx₁_lt]; linarith [Real.add_one_lt_exp hx₁_lt.ne]
      have h2 : 1 < expSlope x₂ := by
        rw [expSlope, one_lt_div hx₂_gt]; linarith [Real.add_one_lt_exp hx₂_gt.ne']
      exact h1.trans h2
  · refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun y hy ↦ (hasDerivAt_expSlope (mem_Ioi.mp hy).ne').continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) hx₁_gt (hx₁_gt.trans hlt) hlt
    rw [interior_Ioi] at hy; exact deriv_expSlope_pos hy.ne'

/-- For any non-degenerate discrete distribution `p`, `α ↦ tsallisEntropy α p` is strictly
decreasing across `α₁ < α₂` (`α₁, α₂ ≠ 1`) whenever `∑' i, p i ^ α₁` converges. -/
theorem tsallisEntropy_strictAnti_alpha {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) {α₁ α₂ : ℝ}
    (h1 : α₁ ≠ 1) (h2 : α₂ ≠ 1) (hlt : α₁ < α₂) (hs₁ : Summable (fun i ↦ p i ^ α₁)) :
    tsallisEntropy α₂ p < tsallisEntropy α₁ p := by
  have hs₂ : Summable (fun i ↦ p i ^ α₂) := hp.summable_rpow_of_le hlt.le hs₁
  have hterm_id : ∀ {a : ℝ}, a ≠ 1 → ∀ i : ℕ,
      (1 - a)⁻¹ * (p i ^ a - p i) =
        p i * (-Real.log (p i)) * expSlope ((1 - a) * (-Real.log (p i))) := fun {a} ha i ↦ by
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
    have hlog_ne : Real.log (p i) ≠ 0 := (Real.log_neg (hp.pos i) (hp.lt_one i)).ne
    have hrpow : p i ^ a = p i * Real.exp ((1 - a) * (-Real.log (p i))) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add (hp.pos i), Real.rpow_one,
        Real.rpow_def_of_pos (hp.pos i)]
      congr 2; ring
    rw [hrpow, expSlope]
    have hden_ne : (1 - a) * (-Real.log (p i)) ≠ 0 := mul_ne_zero h1a (neg_ne_zero.mpr hlog_ne)
    field_simp [h1a, hden_ne]
  have hts_eq : ∀ {a : ℝ}, a ≠ 1 → Summable (fun i ↦ p i ^ a) →
      tsallisEntropy a p =
        ∑' i : ℕ, p i * (-Real.log (p i)) * expSlope ((1 - a) * (-Real.log (p i))) := by
    intro a ha hsa
    rw [tsallisEntropy_def, show discretePsi a p - 1 = (∑' i : ℕ, p i ^ a) - ∑' i : ℕ, p i by
        rw [discretePsi_def, hp.tsum_eq_one],
      ← hsa.tsum_sub hp.summable, ← tsum_mul_left]
    exact tsum_congr (hterm_id ha)
  have hsum_t : ∀ {a : ℝ}, a ≠ 1 → Summable (fun i ↦ p i ^ a) →
      Summable (fun i : ℕ ↦ p i * (-Real.log (p i)) * expSlope ((1 - a) * (-Real.log (p i)))) :=
    fun {a} ha hsa ↦ ((hsa.sub hp.summable).mul_left (1 - a)⁻¹).congr (hterm_id ha)
  have hterm_lt : ∀ i : ℕ,
      p i * (-Real.log (p i)) * expSlope ((1 - α₂) * (-Real.log (p i))) <
        p i * (-Real.log (p i)) * expSlope ((1 - α₁) * (-Real.log (p i))) := fun i ↦ by
    have hu_pos : 0 < -Real.log (p i) := neg_pos.mpr (Real.log_neg (hp.pos i) (hp.lt_one i))
    exact mul_lt_mul_of_pos_left
      (expSlope_strictMono (mul_ne_zero (sub_ne_zero.mpr h2.symm) hu_pos.ne')
        (mul_ne_zero (sub_ne_zero.mpr h1.symm) hu_pos.ne')
        (mul_lt_mul_of_pos_right (by linarith) hu_pos))
      (mul_pos (hp.pos i) hu_pos)
  rw [hts_eq h2 hs₂, hts_eq h1 hs₁]
  exact (hsum_t h2 hs₂).tsum_lt_tsum (fun i ↦ (hterm_lt i).le) (hterm_lt 0) (hsum_t h1 hs₁)

private lemma rpow_bernstein_gap_pos {θ u : ℝ} (hθ0 : θ ≠ 0) (hθ1 : θ ≠ 1) (hu : 0 < u)
    (hu1 : u ≠ 1) : 0 < ((u ^ θ - 1) / θ - (u - 1)) / (θ - 1) := by
  let g : ℝ → ℝ := fun x ↦ ((x ^ θ - 1) / θ - (x - 1)) / (θ - 1)
  have hg1 : g 1 = 0 := by simp [g]
  have hd : ∀ {x : ℝ}, 0 < x → HasDerivAt g ((x ^ (θ - 1) - 1) / (θ - 1)) x := fun {x} hx ↦ by
    refine (((((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub
      (hasDerivAt_const x 1)).div_const θ).sub
      ((hasDerivAt_id x).sub (hasDerivAt_const x 1))).div_const (θ - 1)).congr_deriv ?_
    field_simp [hθ0, sub_ne_zero.mpr hθ1]; ring
  have hsign : ∀ {x : ℝ}, 0 < x → (x < 1 → deriv g x < 0) ∧ (1 < x → 0 < deriv g x) := by
    intro x hx; rw [(hd hx).deriv]
    refine ⟨fun hx1 ↦ ?_, fun hx1 ↦ ?_⟩
    · rcases lt_or_gt_of_ne (sub_ne_zero.mpr hθ1) with hp | hp
      · exact div_neg_of_pos_of_neg
          (sub_pos.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx hx1 hp)) hp
      · exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.rpow_lt_one hx.le hx1 hp)) hp
    · rcases lt_or_gt_of_ne (sub_ne_zero.mpr hθ1) with hp | hp
      · exact div_pos_of_neg_of_neg
          (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hx1 hp)) hp
      · exact div_pos (sub_pos.mpr (Real.one_lt_rpow hx1 hp)) hp
  rcases lt_or_gt_of_ne hu1 with hlt1 | hgt1
  · have hanti := strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (fun x hx ↦ (hd hx.1).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioc] at hx; exact (hsign hx.1).1 hx.2
    rw [← hg1]; exact hanti ⟨hu, hlt1.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt1
  · have hmono := strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x hx ↦ (hd (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; exact (hsign (zero_lt_one.trans hx)).2 hx
    rw [← hg1]; exact hmono (le_rfl : (1 : ℝ) ≤ 1) hgt1.le hgt1

/-- For any non-degenerate discrete distribution `p`, `α ↦ renyiEntropy α p` is strictly
decreasing across `α₁ < α₂` (`α₁, α₂ ≠ 1`) whenever `∑' i, p i ^ α₁` converges. -/
theorem renyiEntropy_strictAnti_alpha {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) {α₁ α₂ : ℝ}
    (h1 : α₁ ≠ 1) (h2 : α₂ ≠ 1) (hlt : α₁ < α₂) (hs₁ : Summable (fun i ↦ p i ^ α₁)) :
    renyiEntropy α₂ p < renyiEntropy α₁ p := by
  have hs₂ : Summable (fun i ↦ p i ^ α₂) := hp.summable_rpow_of_le hlt.le hs₁
  have hpsi₁_pos : 0 < discretePsi α₁ p := hp.discretePsi_pos hs₁
  have hpsi₂_pos : 0 < discretePsi α₂ p := hp.discretePsi_pos hs₂
  let θ : ℝ := (1 - α₁) / (1 - α₂)
  have hθ0 : θ ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr h2.symm)
  have hθ1 : θ ≠ 1 := fun h ↦ by
    have := (div_eq_one_iff_eq (sub_ne_zero.mpr h2.symm)).mp h; linarith
  let u : ℕ → ℝ := fun i ↦ p i ^ (α₂ - 1) / discretePsi α₂ p
  have hu_pos : ∀ i : ℕ, 0 < u i := fun i ↦ div_pos (Real.rpow_pos_of_pos (hp.pos i) _) hpsi₂_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.tendsto_zero.eventually (gt_mem_nhds (hp.pos 0)))
  have hu_ne : ∃ k : ℕ, u k ≠ 1 := by
    by_cases h0 : u 0 = 1
    · refine ⟨N, fun hN1 ↦ ?_⟩
      have heq_rpow : p N ^ (α₂ - 1) = p 0 ^ (α₂ - 1) :=
        ((div_eq_one_iff_eq hpsi₂_pos.ne').mp hN1).trans
          ((div_eq_one_iff_eq hpsi₂_pos.ne').mp h0).symm
      have hlog := congrArg Real.log heq_rpow
      rw [Real.log_rpow (hp.pos N), Real.log_rpow (hp.pos 0)] at hlog
      exact (Real.log_lt_log (hp.pos N) (hN N le_rfl)).ne
        (mul_left_cancel₀ (sub_ne_zero.mpr h2) hlog)
    · exact ⟨0, h0⟩
  obtain ⟨k, hk⟩ := hu_ne
  have hpu_eq : ∀ i : ℕ, p i * u i ^ θ = p i ^ α₁ / discretePsi α₂ p ^ θ := fun i ↦ by
    dsimp only [u, θ]
    rw [Real.div_rpow (Real.rpow_nonneg (hp.nonneg i) _) hpsi₂_pos.le,
      ← Real.rpow_mul (hp.nonneg i),
      show (α₂ - 1) * ((1 - α₁) / (1 - α₂)) = α₁ - 1 by
        field_simp [sub_ne_zero.mpr h2.symm]; ring,
      ← mul_div_assoc]
    congr 1
    conv_rhs => rw [show α₁ = 1 + (α₁ - 1) by ring, Real.rpow_add (hp.pos i), Real.rpow_one]
  have hs_uθ : Summable (fun i : ℕ ↦ p i * u i ^ θ) :=
    (hs₁.div_const (discretePsi α₂ p ^ θ)).congr fun i ↦ (hpu_eq i).symm
  have hpu_u : ∀ i : ℕ, p i * u i = p i ^ α₂ / discretePsi α₂ p := fun i ↦ by
    dsimp only [u]; rw [← mul_div_assoc]; congr 1
    conv_rhs => rw [show α₂ = 1 + (α₂ - 1) by ring, Real.rpow_add (hp.pos i), Real.rpow_one]
  have hs_pu : Summable (fun i : ℕ ↦ p i * u i) :=
    (hs₂.div_const (discretePsi α₂ p)).congr fun i ↦ (hpu_u i).symm
  let term : ℕ → ℝ := fun i ↦ p i * (((u i ^ θ - 1) / θ - (u i - 1)) / (θ - 1))
  have hterm_decomp : ∀ i : ℕ, term i =
      ((p i * u i ^ θ - p i) / θ - (p i * u i - p i)) / (θ - 1) := fun i ↦ by
    dsimp only [term]; ring
  have hs_term : Summable term :=
    ((((hs_uθ.sub hp.summable).div_const θ).sub (hs_pu.sub hp.summable)).div_const (θ - 1)).congr
      fun i ↦ (hterm_decomp i).symm
  have hterm_nn : ∀ i : ℕ, 0 ≤ term i := fun i ↦ by
    dsimp only [term]
    by_cases hi : u i = 1
    · simp [hi]
    · exact (mul_pos (hp.pos i) (rpow_bernstein_gap_pos hθ0 hθ1 (hu_pos i) hi)).le
  have hterm_pos_k : 0 < term k :=
    mul_pos (hp.pos k) (rpow_bernstein_gap_pos hθ0 hθ1 (hu_pos k) hk)
  have htsum_pos : 0 < ∑' i : ℕ, term i :=
    hterm_pos_k.trans_le (hs_term.le_tsum k fun j _ ↦ hterm_nn j)
  rw [tsum_congr hterm_decomp, tsum_div_const,
    ((hs_uθ.sub hp.summable).div_const θ).tsum_sub (hs_pu.sub hp.summable), tsum_div_const,
    hs_uθ.tsum_sub hp.summable, hs_pu.tsum_sub hp.summable, tsum_congr hpu_eq, tsum_div_const,
    tsum_congr hpu_u, tsum_div_const, ← discretePsi_def, ← discretePsi_def, hp.tsum_eq_one,
    div_self hpsi₂_pos.ne', sub_self, sub_zero, div_div] at htsum_pos
  have hθ_prod : θ * (θ - 1) = (1 - α₁) * (α₂ - α₁) / (1 - α₂) ^ 2 := by
    dsimp only [θ]; field_simp [sub_ne_zero.mpr h2.symm]; ring
  rw [renyiEntropy_def, renyiEntropy_def]
  have htheta_log : (1 - α₁)⁻¹ * (θ * Real.log (discretePsi α₂ p)) =
      (1 - α₂)⁻¹ * Real.log (discretePsi α₂ p) := by
    dsimp only [θ]; field_simp [sub_ne_zero.mpr h1.symm, sub_ne_zero.mpr h2.symm]
  rcases lt_or_gt_of_ne h1 with hα₁_lt | hα₁_gt
  · have hden_pos : 0 < θ * (θ - 1) := by
      rw [hθ_prod]
      exact div_pos (mul_pos (sub_pos.mpr hα₁_lt) (sub_pos.mpr hlt))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h2.symm))
    have hnum_pos : 0 < discretePsi α₁ p / discretePsi α₂ p ^ θ - 1 := by
      have hmul := mul_pos htsum_pos hden_pos
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    have hrpow_lt : discretePsi α₂ p ^ θ < discretePsi α₁ p :=
      (one_lt_div (Real.rpow_pos_of_pos hpsi₂_pos θ)).mp (by linarith)
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hpsi₂_pos θ) hrpow_lt
    rw [Real.log_rpow hpsi₂_pos] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog (inv_pos.mpr (sub_pos.mpr hα₁_lt))
    rwa [htheta_log] at hmul
  · have hden_neg : θ * (θ - 1) < 0 := by
      rw [hθ_prod]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hα₁_gt) (sub_pos.mpr hlt))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h2.symm))
    have hnum_neg : discretePsi α₁ p / discretePsi α₂ p ^ θ - 1 < 0 := by
      have hmul := mul_neg_of_pos_of_neg htsum_pos hden_neg
      rwa [div_mul_cancel₀ _ hden_neg.ne] at hmul
    have hrpow_gt : discretePsi α₁ p < discretePsi α₂ p ^ θ :=
      (div_lt_one (Real.rpow_pos_of_pos hpsi₂_pos θ)).mp (by linarith)
    have hlog := Real.log_lt_log hpsi₁_pos hrpow_gt
    rw [Real.log_rpow hpsi₂_pos] at hlog
    have hmul := mul_lt_mul_of_neg_left hlog (inv_lt_zero.mpr (sub_neg.mpr hα₁_gt))
    rwa [htheta_log] at hmul

/-- For any non-degenerate discrete distribution `p` and `β ≠ 1`,
`α ↦ sharmaMittalEntropy α β p` is strictly decreasing across `α₁ < α₂` (`α₁, α₂ ≠ 1`) whenever
`∑' i, p i ^ α₁` converges. -/
theorem sharmaMittalEntropy_strictAnti_alpha {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) {α₁ α₂ β : ℝ}
    (h1 : α₁ ≠ 1) (h2 : α₂ ≠ 1) (hβ : β ≠ 1) (hlt : α₁ < α₂)
    (hs₁ : Summable (fun i ↦ p i ^ α₁)) :
    sharmaMittalEntropy α₂ β p < sharmaMittalEntropy α₁ β p := by
  have hs₂ : Summable (fun i ↦ p i ^ α₂) := hp.summable_rpow_of_le hlt.le hs₁
  have hsm : ∀ {a : ℝ}, Summable (fun i ↦ p i ^ a) →
      sharmaMittalEntropy a β p =
        (1 - β)⁻¹ * (Real.exp ((1 - β) * renyiEntropy a p) - 1) := fun {a} hsa ↦ by
    rw [sharmaMittalEntropy_def, renyiEntropy_def, Real.rpow_def_of_pos (hp.discretePsi_pos hsa)]
    congr 2; congr 1; ring
  rw [hsm hs₂, hsm hs₁]
  have hren := renyiEntropy_strictAnti_alpha hp h1 h2 hlt hs₁
  rcases lt_or_gt_of_ne hβ with hβ_lt | hβ_gt
  · have h1b : 0 < 1 - β := sub_pos.mpr hβ_lt
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hren h1b)) 1)
      (inv_pos.mpr h1b)
  · have h1b : 1 - β < 0 := sub_neg.mpr hβ_gt
    exact mul_lt_mul_of_neg_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hren h1b)) 1)
      (inv_lt_zero.mpr h1b)

/-- For any non-degenerate discrete distribution `p` and `α ≠ 1` with `∑' i, p i ^ α` convergent,
`β ↦ sharmaMittalEntropy α β p` is strictly decreasing across `β₁ < β₂` (`β₁, β₂ ≠ 1`). -/
theorem sharmaMittalEntropy_strictAnti_beta {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) {α β₁ β₂ : ℝ}
    (hα1 : α ≠ 1) (hβ1 : β₁ ≠ 1) (hβ2 : β₂ ≠ 1) (hlt : β₁ < β₂)
    (hs : Summable (fun i ↦ p i ^ α)) :
    sharmaMittalEntropy α β₂ p < sharmaMittalEntropy α β₁ p := by
  set r : ℝ := renyiEntropy α p
  have hr_pos : 0 < r := renyiEntropy_pos hp hα1 hs
  have hsm : ∀ {b : ℝ}, b ≠ 1 → sharmaMittalEntropy α b p = r * expSlope ((1 - b) * r) := by
    intro b hb
    have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
    have hrpow : discretePsi α p ^ ((1 - b) / (1 - α)) = Real.exp ((1 - b) * r) := by
      dsimp only [r]
      rw [renyiEntropy_def, Real.rpow_def_of_pos (hp.discretePsi_pos hs)]
      congr 1; ring
    rw [sharmaMittalEntropy_def, hrpow, expSlope]
    have hden_ne : (1 - b) * r ≠ 0 := mul_ne_zero h1b hr_pos.ne'
    field_simp [h1b, hden_ne]
  rw [hsm hβ2, hsm hβ1]
  exact mul_lt_mul_of_pos_left
    (expSlope_strictMono (mul_ne_zero (sub_ne_zero.mpr hβ2.symm) hr_pos.ne')
      (mul_ne_zero (sub_ne_zero.mpr hβ1.symm) hr_pos.ne')
      (mul_lt_mul_of_pos_right (by linarith) hr_pos))
    hr_pos

/-- For `lam > 0`, `α ↦ poissonTsallisEntropy α lam` is strictly decreasing on
`{α : ℝ | 0 < α ∧ α ≠ 1}`. -/
theorem poissonTsallisEntropy_strictAntiOn_alpha {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun α ↦ poissonTsallisEntropy α lam) {α : ℝ | 0 < α ∧ α ≠ 1} :=
  fun _ h₁ _ h₂ hlt ↦ by
    dsimp only; rw [poissonTsallisEntropy_def, poissonTsallisEntropy_def]
    exact tsallisEntropy_strictAnti_alpha (isNonDegenDiscrete_poissonProb hlam) h₁.2 h₂.2 hlt
      (summable_poissonProb_rpow h₁.1 hlam)

/-- For `lam > 0`, `α ↦ poissonRenyiEntropy α lam` is strictly decreasing on
`{α : ℝ | 0 < α ∧ α ≠ 1}`. -/
theorem poissonRenyiEntropy_strictAntiOn_alpha {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun α ↦ poissonRenyiEntropy α lam) {α : ℝ | 0 < α ∧ α ≠ 1} :=
  fun _ h₁ _ h₂ hlt ↦ by
    dsimp only; rw [poissonRenyiEntropy_def, poissonRenyiEntropy_def]
    exact renyiEntropy_strictAnti_alpha (isNonDegenDiscrete_poissonProb hlam) h₁.2 h₂.2 hlt
      (summable_poissonProb_rpow h₁.1 hlam)

/-- For `β ≠ 1` and `lam > 0`, `α ↦ poissonSharmaMittalEntropy α β lam` is strictly decreasing on
`{α : ℝ | 0 < α ∧ α ≠ 1}`. -/
theorem poissonSharmaMittalEntropy_strictAntiOn_alpha {β lam : ℝ} (hβ1 : β ≠ 1) (hlam : 0 < lam) :
    StrictAntiOn (fun α ↦ poissonSharmaMittalEntropy α β lam) {α : ℝ | 0 < α ∧ α ≠ 1} :=
  fun _ h₁ _ h₂ hlt ↦ by
    dsimp only; rw [poissonSharmaMittalEntropy_def, poissonSharmaMittalEntropy_def]
    exact sharmaMittalEntropy_strictAnti_alpha (isNonDegenDiscrete_poissonProb hlam) h₁.2 h₂.2 hβ1
      hlt (summable_poissonProb_rpow h₁.1 hlam)

/-- For `α > 0`, `α ≠ 1`, and `lam > 0`, `β ↦ poissonSharmaMittalEntropy α β lam` is strictly
decreasing on `{β : ℝ | 0 < β ∧ β ≠ 1}`. -/
theorem poissonSharmaMittalEntropy_strictAntiOn_beta {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hlam : 0 < lam) :
    StrictAntiOn (fun β ↦ poissonSharmaMittalEntropy α β lam) {β : ℝ | 0 < β ∧ β ≠ 1} :=
  fun _ h₁ _ h₂ hlt ↦ by
    dsimp only; rw [poissonSharmaMittalEntropy_def, poissonSharmaMittalEntropy_def]
    exact sharmaMittalEntropy_strictAnti_beta (isNonDegenDiscrete_poissonProb hlam) hα1 h₁.2 h₂.2
      hlt (summable_poissonProb_rpow hα0 hlam)

/-! ### 2. Small-`α` anomalous behavior of `poissonGenRenyiOne` via `poissonRho` -/

/-- Logarithmic intensity-derivative `ρ(α) = (∂/∂λ log ψ(α, λ))|_{λ = 1}`. -/
def poissonRho (α : ℝ) : ℝ := deriv (fun l ↦ Real.log (poissonPsi α l)) 1

/-- Definitional unfolding of `poissonRho`. -/
lemma poissonRho_def (α : ℝ) :
    poissonRho α = deriv (fun l ↦ Real.log (poissonPsi α l)) 1 := by rfl

/-- Series formula for `poissonRho α` (`0 < α`) with numerator indexed from `i = 0`. -/
theorem poissonRho_eq_series_from_zero {α : ℝ} (hα : 0 < α) :
    poissonRho α = α * ((∑' i : ℕ, (i : ℝ) / (i.factorial : ℝ) ^ α) /
      (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) - 1) := by
  rw [poissonRho_def, (hasDerivAt_log_poissonPsi_lam hα zero_lt_one).deriv,
    deriv_poissonPsi_lam hα zero_lt_one, poissonPsi_eq_exp_mul_tsum hα zero_lt_one]
  have hnum : (∑' i : ℕ, ((i : ℝ) - 1) * ((1 : ℝ) ^ (α * (i : ℝ) - 1) / (i.factorial : ℝ) ^ α)) =
      (∑' i : ℕ, (i : ℝ) / (i.factorial : ℝ) ^ α) -
        ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ := by
    rw [← (summable_nat_mul_rpow_inv_factorial hα).tsum_sub (summable_rpow_inv_factorial hα)]
    exact tsum_congr fun i ↦ by rw [Real.one_rpow]; ring
  have hden : (∑' i : ℕ, (1 : ℝ) ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) =
      ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ :=
    tsum_congr fun i ↦ by rw [Real.one_rpow, one_div]
  rw [hnum, hden, show -1 * α = -α * 1 by ring]
  have hden_pos : 0 < ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ :=
    lt_of_lt_of_le zero_lt_one (one_le_tsum_rpow_inv_factorial hα)
  field_simp [(Real.exp_pos (-α * 1)).ne', hden_pos.ne']

/-- Series formula for `poissonRho α` (`0 < α`) with numerator indexed from `i = 1`. -/
theorem poissonRho_eq_series {α : ℝ} (hα : 0 < α) :
    poissonRho α = α * ((∑' i : ℕ, ((i + 1 : ℕ) : ℝ) / ((i + 1).factorial : ℝ) ^ α) /
      (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) - 1) := by
  rw [poissonRho_eq_series_from_zero hα, tsum_nat_mul_rpow_inv_factorial_eq_succ hα]

/-- Strict positivity `0 < poissonRho α` for every `α ∈ (0, 1)`. -/
theorem poissonRho_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < poissonRho α := by
  rw [poissonRho_eq_series hα.1]
  have hs_den := summable_rpow_inv_factorial hα.1
  have hs_num : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) / ((i + 1).factorial : ℝ) ^ α) :=
    (summable_nat_add_iff 1).mpr (summable_nat_mul_rpow_inv_factorial hα.1)
  have hden_pos : 0 < ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ :=
    lt_of_lt_of_le zero_lt_one (one_le_tsum_rpow_inv_factorial hα.1)
  have hterm_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ) ^ α =
      ((k + 1 : ℕ) : ℝ) ^ (1 - α) * ((k.factorial : ℝ) ^ α)⁻¹ := fun k ↦ by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp [show ((k + 1 : ℕ) : ℝ) ^ α ≠ 0 by positivity,
      show (k.factorial : ℝ) ^ α ≠ 0 by positivity]
  have hle : ∀ k : ℕ, ((k.factorial : ℝ) ^ α)⁻¹ ≤
      ((k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ) ^ α := fun k ↦ by
    rw [hterm_eq k]
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) (sub_nonneg.mpr hα.2.le))
  have hlt1 : (((1 : ℕ).factorial : ℝ) ^ α)⁻¹ <
      ((1 + 1 : ℕ) : ℝ) / ((1 + 1).factorial : ℝ) ^ α := by
    rw [hterm_eq 1]
    exact lt_mul_of_one_lt_left (by positivity) (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα.2))
  exact mul_pos hα.1 (sub_pos.mpr ((one_lt_div hden_pos).mpr (hs_den.tsum_lt_tsum hle hlt1 hs_num)))

/-- Boundary value `poissonRho 1 = 0`. -/
@[simp] theorem poissonRho_one : poissonRho 1 = 0 := by
  have heq : (fun l ↦ Real.log (poissonPsi 1 l)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with l hl; simp [poissonPsi_one hl]
  rw [poissonRho_def, heq.deriv.eq_of_nhds, deriv_const]

/-- Right-hand limit `lim_{α ↓ 0} poissonRho α = 0`. -/
theorem tendsto_poissonRho_nhdsGT_zero :
    Filter.Tendsto poissonRho (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsub := tendsto_alpha_mul_sum_div_sum_nhdsGT_zero.sub
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [id_eq]; rw [poissonRho_eq_series_from_zero hα]; ring

private lemma hasDerivAt_deriv_lam_log_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun a ↦ deriv (fun l ↦ Real.log (poissonPsi a l)) lam)
      (-deriv (poissonGenRenyiOne α) lam) α := by
  have heq : (fun a ↦ deriv (fun l ↦ Real.log (poissonPsi a l)) lam) =ᶠ[𝓝 α]
      fun a ↦ deriv (fun l ↦ poissonPsi a l) lam / poissonPsi a lam := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with a ha
    exact (hasDerivAt_log_poissonPsi_lam ha hlam).deriv
  have hdiff : DifferentiableAt ℝ (fun a ↦ deriv (fun l ↦ Real.log (poissonPsi a l)) lam) α :=
    (((hasDerivAt_deriv_lam_poissonPsi_alpha hα hlam).div
      (hasDerivAt_poissonPsi_alpha hα hlam)
      (poissonPsi_pos hα hlam).ne').congr_of_eventuallyEq heq).differentiableAt
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [(deriv_lam_poissonGenRenyiOne_eq_neg_deriv_alpha_log_poissonPsi hα hlam).deriv, neg_neg]

/-- Derivative identity `ρ'(α) = -(∂/∂λ H_GR(α, λ))|_{λ = 1}` for `0 < α`. -/
theorem hasDerivAt_poissonRho {α : ℝ} (hα : 0 < α) :
    HasDerivAt poissonRho (-deriv (poissonGenRenyiOne α) 1) α :=
  hasDerivAt_deriv_lam_log_poissonPsi hα zero_lt_one

private lemma exists_radius_deriv_poissonGenRenyiOne_neg {α₀ lam₀ : ℝ} (hα₀ : 0 < α₀)
    (hlam₀ : 0 < lam₀) (hneg : deriv (poissonGenRenyiOne α₀) lam₀ < 0) :
    ∃ r > 0, r ≤ α₀ / 2 ∧ r ≤ lam₀ / 2 ∧
      ∀ a ∈ Ioo (α₀ - r) (α₀ + r), ∀ l ∈ Icc (lam₀ - r) (lam₀ + r),
        deriv (poissonGenRenyiOne a) l < 0 := by
  have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (poissonGenRenyiOne q.1) q.2) (α₀, lam₀) :=
    continuousOn_deriv_lam_poissonGenRenyiOne.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hα₀, hlam₀⟩)
  obtain ⟨η, hη, hball⟩ :=
    Metric.mem_nhds_iff.mp (hcont_at.eventually (Iio_mem_nhds hneg))
  let r : ℝ := min (η / 2) (min (α₀ / 2) (lam₀ / 2))
  have hr_pos : 0 < r := lt_min (half_pos hη) (lt_min (half_pos hα₀) (half_pos hlam₀))
  have hr_η : r < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  refine ⟨r, hr_pos, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun a ha l hl ↦ ?_⟩
  have hmem : (a, l) ∈ Metric.ball (α₀, lam₀) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hl.1], by linarith [hl.2]⟩⟩
  exact hball hmem

private lemma strictAntiOn_poissonGenRenyiOne_of_deriv_neg_Icc {α u v : ℝ} (hα : 0 < α)
    (hu : 0 < u) (hneg : ∀ l ∈ Icc u v, deriv (poissonGenRenyiOne α) l < 0) :
    StrictAntiOn (poissonGenRenyiOne α) (Icc u v) :=
  strictAntiOn_of_deriv_neg (convex_Icc u v)
    ((differentiableOn_poissonGenRenyiOne_lam hα).continuousOn.mono fun _ hl ↦ hu.trans_le hl.1)
    fun l hl ↦ hneg l (interior_subset hl)

/-- For every `δ > 0`, there exists a nonempty open interval `(a, b) ⊆ (0, min δ 1)` such that
for every `α ∈ (a, b)`, `lam ↦ poissonGenRenyiOne α lam` is strictly decreasing on
`[1 - ε, 1 + ε]` for some `ε ∈ (0, 1)`. -/
theorem exists_interval_near_zero_poissonGenRenyiOne_strictAntiOn_near_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < min δ 1 ∧
      ∀ α ∈ Set.Ioo a b, ∃ ε > 0, ε < 1 ∧
        StrictAntiOn (poissonGenRenyiOne α) (Set.Icc (1 - ε) (1 + ε)) := by
  let m : ℝ := min δ 1
  have hm : 0 < m := lt_min hδ zero_lt_one
  let α₁ : ℝ := m / 2
  have hα₁_pos : 0 < α₁ := half_pos hm
  have hα₁_lt_m : α₁ < m := half_lt_self hm
  have hρ₁_pos : 0 < poissonRho α₁ :=
    poissonRho_pos ⟨hα₁_pos, hα₁_lt_m.trans_le (min_le_right δ 1)⟩
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp tendsto_poissonRho_nhdsGT_zero (poissonRho α₁) hρ₁_pos
  let α₀ : ℝ := min (r₀ / 2) (α₁ / 2)
  have hα₀_pos : 0 < α₀ := lt_min (half_pos hr₀) (half_pos hα₁_pos)
  have hα₀_lt_α₁ : α₀ < α₁ := (min_le_right _ _).trans_lt (half_lt_self hα₁_pos)
  have hρ₀_lt : poissonRho α₀ < poissonRho α₁ := by
    have h := hball₀ hα₀_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr₀))
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hdiff_ρ : DifferentiableOn ℝ poissonRho (Icc α₀ α₁) := fun x hx ↦
    (hasDerivAt_poissonRho (hα₀_pos.trans_le hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope poissonRho hα₀_lt_α₁
    hdiff_ρ.continuousOn (hdiff_ρ.mono Ioo_subset_Icc_self)
  have hc_pos : 0 < c := hα₀_pos.trans hc_mem.1
  have hderiv_c_pos : 0 < deriv poissonRho c := by
    rw [hc_eq]; exact div_pos (sub_pos.mpr hρ₀_lt) (sub_pos.mpr hα₀_lt_α₁)
  rw [(hasDerivAt_poissonRho hc_pos).deriv] at hderiv_c_pos
  obtain ⟨r₁, hr₁, hr₁_c, hr₁_half, hr₁_neg⟩ :=
    exists_radius_deriv_poissonGenRenyiOne_neg hc_pos zero_lt_one (by linarith)
  let rad : ℝ := min r₁ ((α₁ - c) / 2)
  have hrad_pos : 0 < rad := lt_min hr₁ (half_pos (sub_pos.mpr hc_mem.2))
  have hrad_r₁ : rad ≤ r₁ := min_le_left _ _
  have hrad_α₁ : rad ≤ (α₁ - c) / 2 := min_le_right _ _
  refine ⟨c - rad, c + rad, by linarith, by linarith, by linarith [hc_mem.2],
    fun α hα ↦ ⟨rad, hrad_pos, by linarith,
      strictAntiOn_poissonGenRenyiOne_of_deriv_neg_Icc (by linarith [hα.1]) (by linarith)
        fun l hl ↦ hr₁_neg α ⟨by linarith [hα.1], by linarith [hα.2]⟩ l
          ⟨by linarith [hl.1], by linarith [hl.2]⟩⟩⟩

/-- Existence of a nonempty open interval `J = (a, b) ⊆ (0, 1)` on which
`lam ↦ poissonGenRenyiOne α lam` strictly decreases in a neighborhood of `1`. -/
theorem exists_Ioo_subset_Ioo_zero_one_poissonGenRenyiOne_strictAntiOn :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ α ∈ Set.Ioo a b, ∃ ε > 0, ε < 1 ∧
        StrictAntiOn (poissonGenRenyiOne α) (Set.Icc (1 - ε) (1 + ε)) := by
  obtain ⟨a, b, ha, hab, hb, h⟩ :=
    exists_interval_near_zero_poissonGenRenyiOne_strictAntiOn_near_one zero_lt_one
  rw [min_self] at hb; exact ⟨a, b, ha, hab, hb, h⟩

/-! ### 3. Large-`α` anomalous behavior of `poissonGenRenyiOne` around `α = 50` -/

private lemma two_mul_three_pow_le_succ_succ_factorial (k : ℕ) :
    2 * (3 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (show 2 * (3 * (3 : ℝ) ^ m) = 3 * (2 * (3 : ℝ) ^ m) by ring).trans_le
      (mul_le_mul hm3 ih (by positivity) (by positivity))

private lemma pow_le_factorial_of_le_eleven_tenths {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 11 / 10) (k : ℕ) : lam ^ (k + 2) ≤ ((k + 2).factorial : ℝ) :=
  (pow_le_pow_left₀ hlam0 hlam1 (k + 2)).trans
    ((show (11 / 10 : ℝ) ^ (k + 2) = (121 / 100 : ℝ) * (11 / 10 : ℝ) ^ k by
        rw [pow_add]; ring).trans_le
      ((mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
        (by positivity) zero_le_two).trans (two_mul_three_pow_le_succ_succ_factorial k)))

private lemma tail_fifty_bounds {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 11 / 10) :
    let w : ℕ → ℝ := fun i ↦ lam ^ ((i : ℝ) * 50) / (i.factorial : ℝ) ^ (50 : ℝ)
    let f : ℕ → ℝ := fun i ↦ w i * (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam)
    (0 ≤ ∑' k : ℕ, f (k + 2)) ∧
      (∑' k : ℕ, w (k + 2)) ≤ 1 / 1000 ∧
      (∑' k : ℕ, f (k + 2)) ≤ 1 / 10000 := by
  intro w f
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam1
  have hw_ub : ∀ k : ℕ, w (k + 2) ≤ (2⁻¹ : ℝ) ^ 25 * (4⁻¹ : ℝ) ^ k := fun k ↦ by
    have hw_eq : w (k + 2) = (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) ^ (50 : ℕ) := by
      dsimp only [w]
      rw [Real.rpow_mul hlam0.le, Real.rpow_natCast,
        ← Real.div_rpow (pow_nonneg hlam0.le _) (by positivity) 50,
        show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbase : lam ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ (2 / 3 : ℝ) * (2⁻¹ : ℝ) ^ k := by
      have hnum : lam ^ (k + 2) ≤ (121 / 100 : ℝ) * (11 / 10 : ℝ) ^ k :=
        (pow_le_pow_left₀ hlam0.le hlam2 (k + 2)).trans_eq (by rw [pow_add]; ring)
      calc
        lam ^ (k + 2) / ((k + 2).factorial : ℝ)
            ≤ ((121 / 100 : ℝ) * (11 / 10 : ℝ) ^ k) / (2 * (3 : ℝ) ^ k) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (two_mul_three_pow_le_succ_succ_factorial k)
        _ = (121 / 200 : ℝ) * ((11 / 10 : ℝ) ^ k / (3 : ℝ) ^ k) := by ring
        _ = (121 / 200 : ℝ) * (11 / 30 : ℝ) ^ k := by rw [← div_pow]; norm_num
        _ ≤ (2 / 3 : ℝ) * (2⁻¹ : ℝ) ^ k :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
              (by positivity) (by norm_num)
    rw [hw_eq]
    calc
      (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) ^ 50
          ≤ ((2 / 3 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 50 := pow_le_pow_left₀ (by positivity) hbase 50
      _ = (2 / 3 : ℝ) ^ 50 * ((2⁻¹ : ℝ) ^ 50) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 50, pow_mul]
      _ ≤ (2⁻¹ : ℝ) ^ 25 * (4⁻¹ : ℝ) ^ k :=
          mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) k)
            (by positivity) (by positivity)
  have hlog_nn : ∀ k : ℕ,
      0 ≤ Real.log ((k + 2).factorial : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log lam := fun k ↦ by
    have hlog := Real.log_le_log (pow_pos hlam0 (k + 2))
      (pow_le_factorial_of_le_eleven_tenths hlam0.le hlam2 k)
    rw [Real.log_pow] at hlog; exact sub_nonneg.mpr hlog
  have hf_nn : ∀ k : ℕ, 0 ≤ f (k + 2) := fun k ↦
    mul_nonneg (by dsimp only [w]; positivity) (hlog_nn k)
  have hf_ub : ∀ k : ℕ, f (k + 2) ≤ (2⁻¹ : ℝ) ^ 22 * (2⁻¹ : ℝ) ^ k := fun k ↦ by
    have hlog_ub : Real.log ((k + 2).factorial : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log lam ≤
        8 * (2 : ℝ) ^ k := by
      have h1 := log_factorial_le_sq_nat (k + 2)
      have h2 : 0 ≤ ((k + 2 : ℕ) : ℝ) * Real.log lam :=
        mul_nonneg (by positivity) (Real.log_nonneg hlam1)
      have h3 := add_one_sq_le_four_mul_two_pow (k + 1)
      rw [pow_succ' (2 : ℝ) k,
        show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring] at h3
      linarith
    calc
      f (k + 2) ≤ ((2⁻¹ : ℝ) ^ 25 * (4⁻¹ : ℝ) ^ k) * (8 * (2 : ℝ) ^ k) :=
        mul_le_mul (hw_ub k) hlog_ub (hlog_nn k) (by positivity)
      _ = (2⁻¹ : ℝ) ^ 25 * 8 * ((4⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
      _ = (2⁻¹ : ℝ) ^ 22 * (2⁻¹ : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hs_w : Summable (fun k : ℕ ↦ w (k + 2)) :=
    (summable_nat_add_iff 2).mpr
      (summable_rpow_div_factorial_rpow (by norm_num : (0 : ℝ) < 50) hlam0.le)
  have hs_f : Summable (fun k : ℕ ↦ f (k + 2)) :=
    (summable_nat_add_iff 2).mpr
      (((summable_log_factorial_mul_rpow_div_factorial_rpow
          (by norm_num : (0 : ℝ) < 50) hlam0.le).sub
        ((summable_nat_mul_rpow_div_factorial_rpow
          (by norm_num : (0 : ℝ) < 50) hlam0.le).mul_right
          (Real.log lam))).congr fun _ ↦ by ring)
  refine ⟨tsum_nonneg hf_nn, ?_, ?_⟩
  · exact (hs_w.tsum_le_tsum hw_ub
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  · exact (hs_f.tsum_le_tsum hf_ub
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := fun t (ht : 0 ≤ t) ↦ by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    refine ((((hasDerivAt_id t).const_add 1).log h1t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    simp only [id_eq]; field_simp [h1t]; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by have ht0 : 0 ≤ t := interior_subset ht; rw [(hd t ht0).deriv]; positivity
  have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  dsimp only [g] at hle hg0; linarith

private lemma poissonGenRenyiOne_fifty_split {lam : ℝ} (hlam : 0 < lam) :
    let w : ℕ → ℝ := fun i ↦ lam ^ ((i : ℝ) * 50) / (i.factorial : ℝ) ^ (50 : ℝ)
    let f : ℕ → ℝ := fun i ↦ w i * (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam)
    poissonGenRenyiOne 50 lam =
      (-lam ^ (50 : ℕ) * Real.log lam + ∑' k : ℕ, f (k + 2)) /
        (1 + lam ^ (50 : ℕ) + ∑' k : ℕ, w (k + 2)) + lam := by
  intro w f
  rw [poissonGenRenyiOne_eq_series_from_zero (by norm_num : (0 : ℝ) < 50) hlam]
  have hs_w : Summable w := summable_rpow_div_factorial_rpow (by norm_num : (0 : ℝ) < 50) hlam.le
  have hs_f : Summable f :=
    ((summable_log_factorial_mul_rpow_div_factorial_rpow (by norm_num : (0 : ℝ) < 50) hlam.le).sub
      ((summable_nat_mul_rpow_div_factorial_rpow (by norm_num : (0 : ℝ) < 50) hlam.le).mul_right
        (Real.log lam))).congr fun _ ↦ by ring
  have hw1 : w 1 = lam ^ (50 : ℕ) := by
    dsimp only [w]
    rw [Nat.cast_one, one_mul, Nat.factorial_one, Nat.cast_one, Real.one_rpow, div_one,
      show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hw_split : (∑' i : ℕ, w i) = 1 + lam ^ (50 : ℕ) + ∑' k : ℕ, w (k + 2) := by
    rw [hs_w.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_w).tsum_eq_zero_add]
    have hw0 : w 0 = 1 := by simp [w, Nat.factorial_zero]
    rw [hw0, hw1, add_assoc]
  have hf_split : (∑' i : ℕ, f i) = -lam ^ (50 : ℕ) * Real.log lam + ∑' k : ℕ, f (k + 2) := by
    rw [hs_f.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_f).tsum_eq_zero_add]
    have hf0 : f 0 = 0 := by simp [f, Nat.factorial_zero]
    have hf1 : f 1 = -lam ^ (50 : ℕ) * Real.log lam := by
      dsimp only [f]; rw [hw1, Nat.factorial_one, Nat.cast_one, Real.log_one]; ring
    rw [hf0, hf1, zero_add]
  change (∑' i : ℕ, f i) / (∑' i : ℕ, w i) + lam = _
  rw [hf_split, hw_split]

private lemma five_five_three_div_lt_poissonGenRenyiOne_fifty_103 :
    (553 / 550 : ℝ) < poissonGenRenyiOne 50 (103 / 100) := by
  have hsplit := poissonGenRenyiOne_fifty_split (by norm_num : (0 : ℝ) < 103 / 100)
  have htails := tail_fifty_bounds (by norm_num : (1 : ℝ) ≤ 103 / 100) (by norm_num)
  dsimp only at hsplit htails; rw [hsplit]
  set A : ℝ := (103 / 100 : ℝ) ^ (50 : ℕ)
  set RW := ∑' k : ℕ,
    (103 / 100 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * 50) / ((k + 2).factorial : ℝ) ^ (50 : ℝ)
  set RF := ∑' k : ℕ,
    (103 / 100 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * 50) / ((k + 2).factorial : ℝ) ^ (50 : ℝ) *
      (Real.log ((k + 2).factorial : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log (103 / 100))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_lt : A < 9 / 2 := by dsimp [A]; norm_num
  have hRW_nn : 0 ≤ RW := tsum_nonneg fun _ ↦ by positivity
  have hlog_pos : 0 < Real.log (103 / 100) := Real.log_pos (by norm_num)
  have hlog_ub : Real.log (103 / 100) ≤ 3 / 100 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 103 / 100); linarith
  have h1 := div_le_div_of_nonneg_left (mul_nonneg hA_pos.le hlog_pos.le)
    (by linarith : 0 < 1 + A) (by linarith : 1 + A ≤ 1 + A + RW)
  have h2 : (-A * Real.log (103 / 100)) / (1 + A + RW) ≤
      (-A * Real.log (103 / 100) + RF) / (1 + A + RW) :=
    div_le_div_of_nonneg_right (by linarith [htails.1]) (by linarith)
  have hratio_lt : A / (1 + A) < 9 / 11 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hprod_lt : A / (1 + A) * Real.log (103 / 100) < (9 / 11) * (3 / 100) :=
    (mul_lt_mul_of_pos_right hratio_lt hlog_pos).trans_le
      (mul_le_mul_of_nonneg_left hlog_ub (by norm_num))
  linarith [show (-A * Real.log (103 / 100)) / (1 + A + RW) =
      -(A * Real.log (103 / 100) / (1 + A + RW)) by ring,
    show A * Real.log (103 / 100) / (1 + A) = A / (1 + A) * Real.log (103 / 100) by ring]

/-- Explicit increase `H_GR(50, 1) < H_GR(50, 103 / 100)` near `λ = 1`. -/
theorem poissonGenRenyiOne_fifty_increasing_witness :
    poissonGenRenyiOne 50 1 < poissonGenRenyiOne 50 (103 / 100) := by
  refine lt_trans ?_ five_five_three_div_lt_poissonGenRenyiOne_fifty_103
  have hsplit := poissonGenRenyiOne_fifty_split zero_lt_one
  have htails := tail_fifty_bounds (le_rfl : (1 : ℝ) ≤ 1) (by norm_num)
  dsimp only at hsplit htails; rw [hsplit]
  set RW := ∑' k : ℕ, (1 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * 50) / ((k + 2).factorial : ℝ) ^ (50 : ℝ)
  set RF := ∑' k : ℕ,
    (1 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * 50) / ((k + 2).factorial : ℝ) ^ (50 : ℝ) *
      (Real.log ((k + 2).factorial : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log 1)
  have hRW_nn : 0 ≤ RW := tsum_nonneg fun _ ↦ by positivity
  have hnum_eq : -(1 : ℝ) ^ (50 : ℕ) * Real.log 1 + RF = RF := by simp
  have hden_eq : 1 + (1 : ℝ) ^ (50 : ℕ) + RW = 2 + RW := by norm_num
  rw [hnum_eq, hden_eq]
  have hdiv_le : RF / (2 + RW) ≤ (1 / 10000 : ℝ) / 2 :=
    (div_le_div_of_nonneg_left htails.1 (by norm_num) (by linarith)).trans
      (div_le_div_of_nonneg_right htails.2.2 (by norm_num))
  linarith

/-- Explicit anomalous decrease `H_GR(50, 107 / 100) < H_GR(50, 103 / 100)`. -/
theorem poissonGenRenyiOne_fifty_decreasing_witness :
    poissonGenRenyiOne 50 (107 / 100) < poissonGenRenyiOne 50 (103 / 100) := by
  refine lt_trans ?_ five_five_three_div_lt_poissonGenRenyiOne_fifty_103
  have hsplit := poissonGenRenyiOne_fifty_split (by norm_num : (0 : ℝ) < 107 / 100)
  have htails := tail_fifty_bounds (by norm_num : (1 : ℝ) ≤ 107 / 100) (by norm_num)
  dsimp only at hsplit htails; rw [hsplit]
  set A : ℝ := (107 / 100 : ℝ) ^ (50 : ℕ)
  set RW := ∑' k : ℕ,
    (107 / 100 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * 50) / ((k + 2).factorial : ℝ) ^ (50 : ℝ)
  set RF := ∑' k : ℕ,
    (107 / 100 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * 50) / ((k + 2).factorial : ℝ) ^ (50 : ℝ) *
      (Real.log ((k + 2).factorial : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log (107 / 100))
  have hA_gt : (29 : ℝ) < A := by dsimp [A]; norm_num
  have hRW_nn : 0 ≤ RW := tsum_nonneg fun _ ↦ by positivity
  have hlog_lb : (1351 / 20000 : ℝ) ≤ Real.log (107 / 100) := by
    have h := sub_sq_div_two_le_log_one_add (by norm_num : (0 : ℝ) ≤ 7 / 100)
    norm_num at h; exact h
  have hnum_ub : -A * Real.log (107 / 100) + RF ≤ -A * (1351 / 20000) + 1 / 10000 := by
    nlinarith [htails.2.2]
  have hden_pos : 0 < 1 + A + RW := by linarith
  have hdiv1 : (-A * Real.log (107 / 100) + RF) / (1 + A + RW) ≤
      (-A * (1351 / 20000) + 1 / 10000) / (1 + A + RW) :=
    div_le_div_of_nonneg_right hnum_ub hden_pos.le
  have hle := div_le_div_of_nonneg_left (by linarith : 0 ≤ A * (1351 / 20000) - 1 / 10000)
    hden_pos (by linarith [htails.2.1] : 1 + A + RW ≤ 1001 / 1000 + A)
  have hlin : (-A * (1351 / 20000) + 1 / 10000) / (1001 / 1000 + A) + 107 / 100 < 553 / 550 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]; linarith
  linarith [show (A * (1351 / 20000) - 1 / 10000) / (1 + A + RW) =
      -((-A * (1351 / 20000) + 1 / 10000) / (1 + A + RW)) by ring,
    show (A * (1351 / 20000) - 1 / 10000) / (1001 / 1000 + A) =
      -((-A * (1351 / 20000) + 1 / 10000) / (1001 / 1000 + A)) by ring]

/-- Non-monotonicity of `lam ↦ poissonGenRenyiOne 50 lam` on `[1, 23 / 20]`. -/
theorem not_monotoneOn_poissonGenRenyiOne_fifty :
    ¬ MonotoneOn (poissonGenRenyiOne 50) (Set.Icc 1 (23 / 20)) := fun hmono ↦
  poissonGenRenyiOne_fifty_decreasing_witness.not_ge
    (hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))

/-- Existence of an open interval `(a, b) ⊆ (1, ∞)` containing `50` such that for every
`α ∈ (a, b)`, `lam ↦ poissonGenRenyiOne α lam` strictly decreases on a nontrivial closed
subinterval `[u, v] ⊆ (1, 23 / 20)`. -/
theorem exists_Ioo_subset_Ioi_one_poissonGenRenyiOne_strictAntiOn :
    ∃ a b : ℝ, 1 < a ∧ a < 50 ∧ 50 < b ∧
      ∀ α ∈ Set.Ioo a b, ∃ u v : ℝ, 1 < u ∧ u < v ∧ v < 23 / 20 ∧
        StrictAntiOn (poissonGenRenyiOne α) (Set.Icc u v) := by
  have hdiff50 := differentiableOn_poissonGenRenyiOne_lam (by norm_num : (0 : ℝ) < 50)
  have hsub50 : Icc (103 / 100 : ℝ) (107 / 100) ⊆ Ioi 0 := fun l hl ↦ by
    change 0 < l; linarith [hl.1]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (poissonGenRenyiOne 50)
    (by norm_num : (103 / 100 : ℝ) < 107 / 100) (hdiff50.continuousOn.mono hsub50)
    (hdiff50.mono (Ioo_subset_Icc_self.trans hsub50))
  have hc_gt1 : 1 < c := lt_trans (by norm_num) hc_mem.1
  have hc_lt : c < 23 / 20 := lt_trans hc_mem.2 (by norm_num)
  have hderiv_neg : deriv (poissonGenRenyiOne 50) c < 0 := by
    rw [hc_eq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr poissonGenRenyiOne_fifty_decreasing_witness)
      (by norm_num)
  obtain ⟨r₁, hr₁, _, _, hr₁_neg⟩ :=
    exists_radius_deriv_poissonGenRenyiOne_neg (by norm_num : (0 : ℝ) < 50)
      (zero_lt_one.trans hc_gt1) hderiv_neg
  let r : ℝ := min r₁ (min 1 (min ((c - 1) / 2) ((23 / 20 - c) / 2)))
  have hr_pos : 0 < r :=
    lt_min hr₁ (lt_min zero_lt_one
      (lt_min (half_pos (sub_pos.mpr hc_gt1)) (half_pos (sub_pos.mpr hc_lt))))
  have hr_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_c1 : r ≤ (c - 1) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_c2 : r ≤ (23 / 20 - c) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨50 - r, 50 + r, by linarith, by linarith, by linarith,
    fun α hα ↦ ⟨c - r, c + r, by linarith, by linarith, by linarith,
      strictAntiOn_poissonGenRenyiOne_of_deriv_neg_Icc (by linarith [hα.1]) (by linarith)
        fun l hl ↦ hr₁_neg α ⟨by linarith [hα.1], by linarith [hα.2]⟩ l
          ⟨by linarith [hl.1], by linarith [hl.2]⟩⟩⟩

/-! ### 4. Normal and anomalous intensity behavior of `poissonGenRenyiTwo` -/

/-- Symmetry `genRenyiEntropyTwo α β p = genRenyiEntropyTwo β α p` in the parameters `α, β`. -/
theorem genRenyiEntropyTwo_symm (α β : ℝ) (p : ℕ → ℝ) :
    genRenyiEntropyTwo α β p = genRenyiEntropyTwo β α p := by
  rw [genRenyiEntropyTwo_def, genRenyiEntropyTwo_def,
    show discretePsi β p / discretePsi α p = (discretePsi α p / discretePsi β p)⁻¹ by rw [inv_div],
    Real.log_inv, show α - β = -(β - α) by ring, inv_neg, neg_mul_neg]

/-- Symmetry `poissonGenRenyiTwo α β lam = poissonGenRenyiTwo β α lam` in `α, β`. -/
theorem poissonGenRenyiTwo_symm (α β lam : ℝ) :
    poissonGenRenyiTwo α β lam = poissonGenRenyiTwo β α lam := by
  rw [poissonGenRenyiTwo_def, poissonGenRenyiTwo_def, genRenyiEntropyTwo_symm]

private lemma poissonGenRenyiTwo_strictMonoOn_of_le_one_lt {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ1 : 1 < β) :
    StrictMonoOn (poissonGenRenyiTwo α β) (Set.Ioi 0) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hsub_pos : 0 < β - α := by linarith
  intro l₁ hl₁ l₂ hl₂ hlt
  have hrew : ∀ {l : ℝ}, 0 < l → poissonGenRenyiTwo α β l =
      (β - α)⁻¹ * (Real.log (poissonPsi α l) - Real.log (poissonPsi β l)) := fun {l} hl ↦ by
    rw [poissonGenRenyiTwo_eq_log_poissonPsi,
      Real.log_div (poissonPsi_pos hα0 hl).ne' (poissonPsi_pos hβ0 hl).ne']
  rw [hrew hl₁, hrew hl₂]
  have hlog_β : Real.log (poissonPsi β l₂) < Real.log (poissonPsi β l₁) :=
    Real.log_lt_log (poissonPsi_pos hβ0 hl₂) (poissonPsi_strictAntiOn hβ1 hl₁ hl₂ hlt)
  have hlog_α : Real.log (poissonPsi α l₁) ≤ Real.log (poissonPsi α l₂) := by
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · simp [poissonPsi_one hl₁, poissonPsi_one hl₂]
    · exact (Real.log_lt_log (poissonPsi_pos hα0 hl₁)
        (poissonPsi_strictMonoOn hα0 hα_lt hl₁ hl₂ hlt)).le
  exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hsub_pos)

/-- When `α, β > 0` satisfy `α ≤ 1 < β` or `1 < α ∧ β ≤ 1`, `lam ↦ poissonGenRenyiTwo α β lam`
is strictly increasing on `(0, ∞)`. -/
theorem poissonGenRenyiTwo_strictMonoOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : (α ≤ 1 ∧ 1 < β) ∨ (1 < α ∧ β ≤ 1)) :
    StrictMonoOn (poissonGenRenyiTwo α β) (Set.Ioi 0) := by
  rcases h with ⟨hα1, hβ1⟩ | ⟨hα1, hβ1⟩
  · exact poissonGenRenyiTwo_strictMonoOn_of_le_one_lt hα hα1 hβ1
  · intro l₁ hl₁ l₂ hl₂ hlt
    rw [poissonGenRenyiTwo_symm α β l₁, poissonGenRenyiTwo_symm α β l₂]
    exact poissonGenRenyiTwo_strictMonoOn_of_le_one_lt hβ hβ1 hα1 hl₁ hl₂ hlt

/-- Monotonicity on `(0, ∞)` of `lam ↦ poissonGenRenyiTwo α β lam` when `α ≤ 1 < β` or
`1 < α ∧ β ≤ 1` (`α, β > 0`). -/
theorem poissonGenRenyiTwo_monotoneOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : (α ≤ 1 ∧ 1 < β) ∨ (1 < α ∧ β ≤ 1)) :
    MonotoneOn (poissonGenRenyiTwo α β) (Set.Ioi 0) :=
  (poissonGenRenyiTwo_strictMonoOn hα hβ h).monotoneOn

private lemma hasDerivAt_poissonGenRenyiTwo_lam {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) :
    HasDerivAt (poissonGenRenyiTwo α β)
      ((β - α)⁻¹ * (deriv (fun x ↦ Real.log (poissonPsi α x)) lam -
        deriv (fun x ↦ Real.log (poissonPsi β x)) lam)) lam := by
  have heq : poissonGenRenyiTwo α β =ᶠ[𝓝 lam]
      fun l ↦ (β - α)⁻¹ * (Real.log (poissonPsi α l) - Real.log (poissonPsi β l)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with l hl
    rw [poissonGenRenyiTwo_eq_log_poissonPsi,
      Real.log_div (poissonPsi_pos hα hl).ne' (poissonPsi_pos hβ hl).ne']
  refine ((((hasDerivAt_log_poissonPsi_lam hα hlam).sub
    (hasDerivAt_log_poissonPsi_lam hβ hlam)).const_mul (β - α)⁻¹).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [(hasDerivAt_log_poissonPsi_lam hα hlam).deriv,
    (hasDerivAt_log_poissonPsi_lam hβ hlam).deriv]

private lemma exists_nhds_poissonGenRenyiTwo_strictAntiOn_of_strictAntiOn {α u v : ℝ}
    (hα : 0 < α) (hu : 0 < u) (huv : u < v)
    (hdec : StrictAntiOn (poissonGenRenyiOne α) (Set.Icc u v)) :
    ∃ δ > 0, ∀ β ∈ Set.Ioo (α - δ) (α + δ), β ≠ α →
      0 < β ∧ ∃ u' v' : ℝ, 0 < u' ∧ u' < v' ∧
        StrictAntiOn (poissonGenRenyiTwo α β) (Set.Icc u' v') := by
  have hsub_uv : Icc u v ⊆ Ioi 0 := fun l hl ↦ hu.trans_le hl.1
  have hdiff_α := differentiableOn_poissonGenRenyiOne_lam hα
  obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := exists_deriv_eq_slope (poissonGenRenyiOne α) huv
    (hdiff_α.continuousOn.mono hsub_uv) (hdiff_α.mono (Ioo_subset_Icc_self.trans hsub_uv))
  have hderiv_neg : deriv (poissonGenRenyiOne α) lam₀ < 0 := by
    rw [hlam₀_eq]
    exact div_neg_of_neg_of_pos
      (sub_neg.mpr (hdec ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv)) (sub_pos.mpr huv)
  obtain ⟨δ, hδ_pos, hδ_α, hδ_l, hδ_neg⟩ :=
    exists_radius_deriv_poissonGenRenyiOne_neg hα (hu.trans hlam₀_mem.1) hderiv_neg
  refine ⟨δ, hδ_pos, fun β hβ hβ_ne ↦ ?_⟩
  have hβ_pos : 0 < β := by linarith [hβ.1]
  refine ⟨hβ_pos, lam₀ - δ / 2, lam₀ + δ / 2, by linarith, by linarith, ?_⟩
  have hdiff_two : DifferentiableOn ℝ (poissonGenRenyiTwo α β)
      (Icc (lam₀ - δ / 2) (lam₀ + δ / 2)) := fun l hl ↦
    (hasDerivAt_poissonGenRenyiTwo_lam hα hβ_pos
      (by linarith [hl.1])).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hdiff_two.continuousOn fun l hl ↦ ?_
  have hl_Icc := interior_subset hl
  have hl_pos : 0 < l := by linarith [hl_Icc.1]
  let g : ℝ → ℝ := fun a ↦ deriv (fun x ↦ Real.log (poissonPsi a x)) l
  have hg_mono : StrictMonoOn g (Ioo (α - δ) (α + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun a ha ↦ (hasDerivAt_deriv_lam_log_poissonPsi (by linarith [ha.1]) hl_pos)
        |>.continuousAt.continuousWithinAt) fun a ha ↦ ?_
    rw [interior_Ioo] at ha
    rw [(hasDerivAt_deriv_lam_log_poissonPsi (by linarith [ha.1]) hl_pos).deriv]
    exact neg_pos.mpr (hδ_neg a ha l ⟨by linarith [hl_Icc.1], by linarith [hl_Icc.2]⟩)
  have hα_mem : α ∈ Ioo (α - δ) (α + δ) := ⟨by linarith, by linarith⟩
  rw [(hasDerivAt_poissonGenRenyiTwo_lam hα hβ_pos hl_pos).deriv]
  rcases lt_or_gt_of_ne hβ_ne with hβ_lt | hβ_gt
  · exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr (sub_neg.mpr hβ_lt))
      (sub_pos.mpr (hg_mono hβ hα_mem hβ_lt))
  · exact mul_neg_of_pos_of_neg (inv_pos.mpr (sub_pos.mpr hβ_gt))
      (sub_neg.mpr (hg_mono hα_mem hβ hβ_gt))

/-- If `J ⊆ (0, 1)` or `J ⊆ (1, ∞)` and for every `α ∈ J` the entropy
`lam ↦ poissonGenRenyiOne α lam` strictly decreases on some positive closed interval `[u, v]`,
then for every `α ∈ J` and every `β ≠ α` in a neighborhood of `α`, `β > 0` and
`lam ↦ poissonGenRenyiTwo α β lam` strictly decreases on a positive closed interval `[u', v']`. -/
theorem poissonGenRenyiTwo_anomalous_of_strictAntiOn {J : Set ℝ}
    (hJ : J ⊆ Set.Ioo 0 1 ∨ J ⊆ Set.Ioi 1)
    (hdec : ∀ α ∈ J, ∃ u v : ℝ, 0 < u ∧ u < v ∧
      StrictAntiOn (poissonGenRenyiOne α) (Set.Icc u v)) :
    ∀ α ∈ J, ∃ δ > 0, ∀ β ∈ Set.Ioo (α - δ) (α + δ), β ≠ α →
      0 < β ∧ ∃ u' v' : ℝ, 0 < u' ∧ u' < v' ∧
        StrictAntiOn (poissonGenRenyiTwo α β) (Set.Icc u' v') := by
  intro α hαJ
  have hα_pos : 0 < α := by
    rcases hJ with h1 | h2
    · exact (h1 hαJ).1
    · exact zero_lt_one.trans (h2 hαJ)
  obtain ⟨u, v, hu, huv, hanti⟩ := hdec α hαJ
  exact exists_nhds_poissonGenRenyiTwo_strictAntiOn_of_strictAntiOn hα_pos hu huv hanti

/-- Unconditional small-parameter witness: there exist `α, β ∈ (0, 1)` with `α ≠ β` and
`0 < u < v` such that `lam ↦ poissonGenRenyiTwo α β lam` strictly decreases on `[u, v]`. -/
theorem exists_small_alpha_beta_poissonGenRenyiTwo_strictAntiOn :
    ∃ α β u v : ℝ, α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ α ≠ β ∧ 0 < u ∧ u < v ∧
      StrictAntiOn (poissonGenRenyiTwo α β) (Set.Icc u v) := by
  obtain ⟨a, b, ha, hab, hb, hdec_ab⟩ :=
    exists_Ioo_subset_Ioo_zero_one_poissonGenRenyiOne_strictAntiOn
  have hsub : Ioo a b ⊆ Ioo 0 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have htrans := poissonGenRenyiTwo_anomalous_of_strictAntiOn (Or.inl hsub) fun x hx ↦ by
    obtain ⟨ε, hε0, hε1, hanti⟩ := hdec_ab x hx
    exact ⟨1 - ε, 1 + ε, by linarith, by linarith, hanti⟩
  let α : ℝ := (a + b) / 2
  have hα_ab : α ∈ Ioo a b := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hα01 : α ∈ Ioo 0 1 := hsub hα_ab
  obtain ⟨δ, hδ, hβ_prop⟩ := htrans α hα_ab
  let s : ℝ := min (δ / 2) ((1 - α) / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hα01.2))
  let β : ℝ := α + s
  have hβ_mem : β ∈ Ioo (α - δ) (α + δ) :=
    ⟨by dsimp [β]; linarith, by dsimp [β]; linarith [min_le_left (δ / 2) ((1 - α) / 2)]⟩
  have hβ01 : β ∈ Ioo 0 1 :=
    ⟨by dsimp [β]; linarith [hα01.1],
      by dsimp [β]; linarith [min_le_right (δ / 2) ((1 - α) / 2)]⟩
  obtain ⟨_, u', v', hu', huv', hanti'⟩ := hβ_prop β hβ_mem (by dsimp [β]; linarith)
  exact ⟨α, β, u', v', hα01, hβ01, by dsimp [β]; linarith, hu', huv', hanti'⟩

/-- Unconditional large-parameter witness around `α = 50`: there exist `β > 1` with `β ≠ 50` and
`0 < u < v` such that `lam ↦ poissonGenRenyiTwo 50 β lam` strictly decreases on `[u, v]`. -/
theorem exists_large_alpha_beta_poissonGenRenyiTwo_strictAntiOn :
    ∃ β u v : ℝ, 1 < β ∧ β ≠ 50 ∧ 0 < u ∧ u < v ∧
      StrictAntiOn (poissonGenRenyiTwo 50 β) (Set.Icc u v) := by
  obtain ⟨a, b, ha1, ha50, hb50, hdec_ab⟩ :=
    exists_Ioo_subset_Ioi_one_poissonGenRenyiOne_strictAntiOn
  have hsub : Ioo a b ⊆ Ioi 1 := fun x hx ↦ ha1.trans hx.1
  have htrans := poissonGenRenyiTwo_anomalous_of_strictAntiOn (Or.inr hsub) fun x hx ↦ by
    obtain ⟨u, v, hu1, huv, _, hanti⟩ := hdec_ab x hx
    exact ⟨u, v, zero_lt_one.trans hu1, huv, hanti⟩
  obtain ⟨δ, hδ, hβ_prop⟩ := htrans 50 ⟨ha50, hb50⟩
  let β : ℝ := 50 + δ / 2
  have hβ_mem : β ∈ Ioo (50 - δ) (50 + δ) := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  obtain ⟨_, u', v', hu', huv', hanti'⟩ := hβ_prop β hβ_mem (by dsimp [β]; linarith)
  exact ⟨β, u', v', by dsimp [β]; linarith, by dsimp [β]; linarith, hu', huv', hanti'⟩

end Papers.arxiv_2411_16913

end
