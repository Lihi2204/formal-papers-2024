module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.KernelMeasures

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Large-Jump Cube Entry Bounds: Poisson Factorial Moments and $n = 1$ / Small-$|z|$ Steps

Formalization of the Poisson factorial-moment tail bound, the $n = 1$ series bound, and the
small-$|z|$ Step 2 intermediate claim
for Lemma 2.3 of Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic
operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms. Steps 2 (large $|z|$ and
full upper bound) and 3 (lower bound and combined `\label{lemma2}`) appear in
`LargeJumpCubeUpper.lean` and `LargeJumpCubeLower.lean`.

## Main declarations

* **Normalized large-jump probability measure and series term**:
  `normalizedLargeJumpMeasure`, `isProbabilityMeasure_normalizedLargeJumpMeasure`,
  `largeJumpMass_bounds_of_one_le`, `jumpProbDensity`, `unitBallVol`, `volume_real_closedBall`,
  `integral_indicator_smul_add_closedBall`, `largeJumpCubeSeriesTerm`, `e0CubeEvent`.
* **Poisson factorial-moment tail bound**:
  `tsum_nat_rpow_mul_pow_div_factorial_le`.
* **Step 2 ($n = 1$ and small-$|z|$ bounds)**:
  `largeJumpCubeSeriesTerm_one_le`, `largeJumpCubeSeriesTerm_claim_small`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2, Lemma 2.3 Step 2.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

/-! ### Poisson factorial-moment tail bound (Lemma 2.3, Step 2) -/

section FactorialMoments

private lemma nat_succ_pow_le_two_pow_mul_pow_add_one (m k : ℕ) :
    ((m + 1 : ℝ) ^ k) ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [Nat.cast_zero, zero_add, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, not_false_eq_true, zero_pow, zero_add, mul_one]
        exact one_le_pow₀ (by norm_num)
      · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
        have hbase : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
        calc (m + 1 : ℝ) ^ (k + 1)
            ≤ (2 * (m : ℝ)) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hbase (k + 1)
          _ = (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (k + 1) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) + 1) := by gcongr; linarith

private lemma summable_nat_pow_mul_pow_div_factorial (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * lam ^ n / (n.factorial : ℝ) := by
  induction k with
  | zero =>
      simpa using Real.summable_pow_div_factorial lam
  | succ k ih =>
      have hshift : Summable fun m : ℕ ↦
          ((m + 1 : ℕ) : ℝ) ^ (k + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have hdom : Summable fun m : ℕ ↦
            (lam * (2 : ℝ) ^ k) * ((m : ℝ) ^ k * lam ^ m / (m.factorial : ℝ) +
              lam ^ m / (m.factorial : ℝ)) :=
          (ih.add (Real.summable_pow_div_factorial lam)).mul_left _
        refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hdom
        have hfac : (((m + 1).factorial : ℕ) : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hstep : ((m + 1 : ℕ) : ℝ) ^ (k + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ) =
            lam * ((m + 1 : ℝ) ^ k * (lam ^ m / (m.factorial : ℝ))) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ, pow_succ, hfac]
          field_simp [hm1]
        rw [hstep]
        calc lam * ((m + 1 : ℝ) ^ k * (lam ^ m / (m.factorial : ℝ)))
            ≤ lam * (((2 : ℝ) ^ k * ((m : ℝ) ^ k + 1)) * (lam ^ m / (m.factorial : ℝ))) := by
              gcongr
              exact nat_succ_pow_le_two_pow_mul_pow_add_one m k
          _ = (lam * (2 : ℝ) ^ k) * ((m : ℝ) ^ k * lam ^ m / (m.factorial : ℝ) +
                lam ^ m / (m.factorial : ℝ)) := by ring
      rw [← summable_nat_add_iff 1]
      exact hshift

private lemma tsum_nat_pow_mul_pow_div_factorial_le (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑' n : ℕ, (n : ℝ) ^ k * lam ^ n / (n.factorial : ℝ) ≤
      (2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam := by
  induction k with
  | zero =>
      simp [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  | succ k ih =>
      have hsum_k := summable_nat_pow_mul_pow_div_factorial k hlam
      have hsum_exp : Summable fun m : ℕ ↦ lam ^ m / (m.factorial : ℝ) :=
        Real.summable_pow_div_factorial lam
      have hsum_succ := summable_nat_pow_mul_pow_div_factorial (k + 1) hlam
      rw [← hsum_succ.sum_add_tsum_nat_add 1]
      simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, ne_eq,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul,
        zero_div, zero_add]
      have hterm : ∀ m : ℕ,
          ((m + 1 : ℕ) : ℝ) ^ (k + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          (lam * (2 : ℝ) ^ k) * ((m : ℝ) ^ k * lam ^ m / (m.factorial : ℝ) +
            lam ^ m / (m.factorial : ℝ)) := by
        intro m
        have hfac : (((m + 1).factorial : ℕ) : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hstep : ((m + 1 : ℕ) : ℝ) ^ (k + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ) =
            lam * ((m + 1 : ℝ) ^ k * (lam ^ m / (m.factorial : ℝ))) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ, pow_succ, hfac]
          field_simp [hm1]
        rw [hstep]
        calc lam * ((m + 1 : ℝ) ^ k * (lam ^ m / (m.factorial : ℝ)))
            ≤ lam * (((2 : ℝ) ^ k * ((m : ℝ) ^ k + 1)) * (lam ^ m / (m.factorial : ℝ))) := by
              gcongr
              exact nat_succ_pow_le_two_pow_mul_pow_add_one m k
          _ = (lam * (2 : ℝ) ^ k) * ((m : ℝ) ^ k * lam ^ m / (m.factorial : ℝ) +
                lam ^ m / (m.factorial : ℝ)) := by ring
      have htsum_le : ∑' m : ℕ,
          ((m + 1 : ℕ) : ℝ) ^ (k + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          (lam * (2 : ℝ) ^ k) * ((∑' m : ℕ, (m : ℝ) ^ k * lam ^ m / (m.factorial : ℝ)) +
            ∑' m : ℕ, lam ^ m / (m.factorial : ℝ)) := by
        rw [← hsum_k.tsum_add hsum_exp, ← tsum_mul_left]
        exact ((summable_nat_add_iff 1).2 hsum_succ).tsum_le_tsum hterm
          ((hsum_k.add hsum_exp).mul_left _)
      have hexp_eq : ∑' m : ℕ, lam ^ m / (m.factorial : ℝ) = Real.exp lam := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
      have hpow_exp : k ^ 2 + k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      calc ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (k + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ)
          ≤ (lam * (2 : ℝ) ^ k) * ((2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam +
              Real.exp lam) := by
            rw [hexp_eq] at htsum_le
            exact htsum_le.trans
              (mul_le_mul_of_nonneg_left (add_le_add_left ih _) (by positivity))
        _ ≤ ((lam + 1) * (2 : ℝ) ^ k) *
              (2 * ((2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam)) := by
            have h1 : lam * (2 : ℝ) ^ k ≤ (lam + 1) * (2 : ℝ) ^ k := by gcongr; linarith
            have h2 : (2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam + Real.exp lam ≤
                2 * ((2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam) := by
              nlinarith [Real.exp_pos lam]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (k ^ 2 + k + 1) * (lam + 1) ^ (k + 1) * Real.exp lam := by
            rw [pow_add, pow_add, pow_one, pow_succ]; ring
        _ ≤ (2 : ℝ) ^ ((k + 1) ^ 2) * (lam + 1) ^ (k + 1) * Real.exp lam := by
            gcongr; norm_num

/-- Poisson factorial-moment tail bound (Lemma 2.3, Step 2, lines 667–679): for every $\beta \ge 0$
and $c_0 > 0$, there exists $C = C(\beta, c_0) > 0$ such that for all $\lambda \ge c_0$,
$\sum_{n = 1}^\infty \frac{n^\beta \lambda^n}{n!} \le C \lambda^\beta e^\lambda$. -/
theorem tsum_nat_rpow_mul_pow_div_factorial_le {β c₀ : ℝ} (hβ : 0 ≤ β) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, c₀ ≤ lam →
      Summable (fun n : ℕ ↦ (n : ℝ) ^ β * lam ^ n / (n.factorial : ℝ)) ∧
      ∑' n : ℕ, (n : ℝ) ^ β * lam ^ n / (n.factorial : ℝ) ≤
        C * lam ^ β * Real.exp lam := by
  let k : ℕ := Nat.floor β
  let r : ℝ := β - (k : ℝ)
  have hk_le : (k : ℝ) ≤ β := Nat.floor_le hβ
  have hr0 : 0 ≤ r := sub_nonneg.2 hk_le
  have hr1 : r < 1 := sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one β)
  let M : ℝ := 1 + c₀⁻¹
  have hM_pos : 0 < M := by positivity
  let C : ℝ := (2 : ℝ) ^ (k ^ 2) * M ^ k + (2 : ℝ) ^ ((k + 1) ^ 2) * M ^ (k + 1)
  refine ⟨C, by positivity, fun {lam} hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc₀ hlam
  have hpt : ∀ n : ℕ,
      (n : ℝ) ^ β * lam ^ n / (n.factorial : ℝ) ≤
      lam ^ r * ((n : ℝ) ^ k * lam ^ n / (n.factorial : ℝ)) +
      lam ^ (r - 1) * ((n : ℝ) ^ (k + 1) * lam ^ n / (n.factorial : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_cases hβ0 : β = 0
      · subst hβ0
        simp [k, r]
      · simp only [Nat.cast_zero, Real.zero_rpow hβ0, zero_mul, zero_div]
        positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsplit : (n : ℝ) ^ β ≤ lam ^ r * (n : ℝ) ^ k + lam ^ (r - 1) * (n : ℝ) ^ (k + 1) := by
        rcases le_or_gt (n : ℝ) lam with hle | hgt
        · have hnr : (n : ℝ) ^ r ≤ lam ^ r := Real.rpow_le_rpow hn_pos.le hle hr0
          have hnb : (n : ℝ) ^ β = (n : ℝ) ^ r * (n : ℝ) ^ k := by
            rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos]
            congr 1; dsimp [r]; ring
          calc (n : ℝ) ^ β = (n : ℝ) ^ r * (n : ℝ) ^ k := hnb
            _ ≤ lam ^ r * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hnr (by positivity)
            _ ≤ lam ^ r * (n : ℝ) ^ k + lam ^ (r - 1) * (n : ℝ) ^ (k + 1) :=
                le_add_of_nonneg_right (by positivity)
        · have hnr : (n : ℝ) ^ (r - 1) ≤ lam ^ (r - 1) :=
            Real.rpow_le_rpow_of_nonpos hlam_pos hgt.le (by linarith)
          have hnb : (n : ℝ) ^ β = (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (k + 1) := by
            rw [← Real.rpow_natCast (n : ℝ) (k + 1), ← Real.rpow_add hn_pos]
            congr 1; dsimp [r]; push_cast; ring
          calc (n : ℝ) ^ β = (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (k + 1) := hnb
            _ ≤ lam ^ (r - 1) * (n : ℝ) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right hnr (by positivity)
            _ ≤ lam ^ r * (n : ℝ) ^ k + lam ^ (r - 1) * (n : ℝ) ^ (k + 1) :=
                le_add_of_nonneg_left (by positivity)
      calc (n : ℝ) ^ β * lam ^ n / (n.factorial : ℝ)
          ≤ (lam ^ r * (n : ℝ) ^ k + lam ^ (r - 1) * (n : ℝ) ^ (k + 1)) *
              lam ^ n / (n.factorial : ℝ) := by gcongr
        _ = lam ^ r * ((n : ℝ) ^ k * lam ^ n / (n.factorial : ℝ)) +
              lam ^ (r - 1) * ((n : ℝ) ^ (k + 1) * lam ^ n / (n.factorial : ℝ)) := by ring
  have hsum_k := (summable_nat_pow_mul_pow_div_factorial k hlam_pos.le).mul_left (lam ^ r)
  have hsum_k1 :=
    (summable_nat_pow_mul_pow_div_factorial (k + 1) hlam_pos.le).mul_left (lam ^ (r - 1))
  have hsum_β : Summable (fun n : ℕ ↦ (n : ℝ) ^ β * lam ^ n / (n.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hpt (hsum_k.add hsum_k1)
  refine ⟨hsum_β, ?_⟩
  have hlam1_le : lam + 1 ≤ M * lam := by
    have hinv : 1 ≤ c₀⁻¹ * lam := by
      rw [← div_eq_inv_mul, one_le_div hc₀]; exact hlam
    dsimp [M]; linarith
  have hterm1 : lam ^ r * ((2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam) ≤
      ((2 : ℝ) ^ (k ^ 2) * M ^ k) * lam ^ β * Real.exp lam := by
    have hpow : (lam + 1) ^ k ≤ M ^ k * lam ^ k := by
      calc (lam + 1) ^ k ≤ (M * lam) ^ k := pow_le_pow_left₀ (by positivity) hlam1_le k
        _ = M ^ k * lam ^ k := mul_pow M lam k
    have hlam_rk : lam ^ r * lam ^ k = lam ^ β := by
      rw [← Real.rpow_natCast lam k, ← Real.rpow_add hlam_pos]
      congr 1; dsimp [r]; ring
    calc lam ^ r * ((2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam)
        ≤ lam ^ r * ((2 : ℝ) ^ (k ^ 2) * (M ^ k * lam ^ k) * Real.exp lam) := by gcongr
      _ = ((2 : ℝ) ^ (k ^ 2) * M ^ k) * (lam ^ r * lam ^ k) * Real.exp lam := by ring
      _ = ((2 : ℝ) ^ (k ^ 2) * M ^ k) * lam ^ β * Real.exp lam := by rw [hlam_rk]
  have hterm2 : lam ^ (r - 1) * ((2 : ℝ) ^ ((k + 1) ^ 2) * (lam + 1) ^ (k + 1) * Real.exp lam) ≤
      ((2 : ℝ) ^ ((k + 1) ^ 2) * M ^ (k + 1)) * lam ^ β * Real.exp lam := by
    have hpow : (lam + 1) ^ (k + 1) ≤ M ^ (k + 1) * lam ^ (k + 1) := by
      calc (lam + 1) ^ (k + 1) ≤ (M * lam) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hlam1_le (k + 1)
        _ = M ^ (k + 1) * lam ^ (k + 1) := mul_pow M lam (k + 1)
    have hlam_rk1 : lam ^ (r - 1) * lam ^ (k + 1) = lam ^ β := by
      rw [← Real.rpow_natCast lam (k + 1), ← Real.rpow_add hlam_pos]
      congr 1; dsimp [r]; push_cast; ring
    calc lam ^ (r - 1) * ((2 : ℝ) ^ ((k + 1) ^ 2) * (lam + 1) ^ (k + 1) * Real.exp lam)
        ≤ lam ^ (r - 1) *
            ((2 : ℝ) ^ ((k + 1) ^ 2) * (M ^ (k + 1) * lam ^ (k + 1)) * Real.exp lam) := by gcongr
      _ = ((2 : ℝ) ^ ((k + 1) ^ 2) * M ^ (k + 1)) *
            (lam ^ (r - 1) * lam ^ (k + 1)) * Real.exp lam := by ring
      _ = ((2 : ℝ) ^ ((k + 1) ^ 2) * M ^ (k + 1)) * lam ^ β * Real.exp lam := by rw [hlam_rk1]
  calc ∑' n : ℕ, (n : ℝ) ^ β * lam ^ n / (n.factorial : ℝ)
      ≤ ∑' n : ℕ, (lam ^ r * ((n : ℝ) ^ k * lam ^ n / (n.factorial : ℝ)) +
          lam ^ (r - 1) * ((n : ℝ) ^ (k + 1) * lam ^ n / (n.factorial : ℝ))) :=
        hsum_β.tsum_le_tsum hpt (hsum_k.add hsum_k1)
    _ = lam ^ r * (∑' n : ℕ, (n : ℝ) ^ k * lam ^ n / (n.factorial : ℝ)) +
          lam ^ (r - 1) * (∑' n : ℕ, (n : ℝ) ^ (k + 1) * lam ^ n / (n.factorial : ℝ)) := by
        rw [hsum_k.tsum_add hsum_k1, tsum_mul_left, tsum_mul_left]
    _ ≤ lam ^ r * ((2 : ℝ) ^ (k ^ 2) * (lam + 1) ^ k * Real.exp lam) +
          lam ^ (r - 1) * ((2 : ℝ) ^ ((k + 1) ^ 2) * (lam + 1) ^ (k + 1) * Real.exp lam) := by
        gcongr
        · exact tsum_nat_pow_mul_pow_div_factorial_le k hlam_pos.le
        · exact tsum_nat_pow_mul_pow_div_factorial_le (k + 1) hlam_pos.le
    _ ≤ ((2 : ℝ) ^ (k ^ 2) * M ^ k) * lam ^ β * Real.exp lam +
          ((2 : ℝ) ^ ((k + 1) ^ 2) * M ^ (k + 1)) * lam ^ β * Real.exp lam :=
        add_le_add hterm1 hterm2
    _ = C * lam ^ β * Real.exp lam := by dsimp [C]; ring

end FactorialMoments

/-! ### Normalized large-jump law, ball volumes, and Step 2 upper bound -/

section UpperBound

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Normalized large-jump probability measure $\mu = \lambda^{-1} \nu^{(1)}$ on $\mathbb{R}^d$,
where $\lambda = \nu^{(1)}(\mathbb{R}^d)$. -/
@[expose] def normalizedLargeJumpMeasure (α : ℝ) (κ : Ed → ℝ) : Measure Ed :=
  ENNReal.ofReal ((largeJumpMeasure1 α κ).real univ)⁻¹ • largeJumpMeasure1 α κ

theorem normalizedLargeJumpMeasure_def (α : ℝ) (κ : Ed → ℝ) :
    normalizedLargeJumpMeasure α κ =
      ENNReal.ofReal ((largeJumpMeasure1 α κ).real univ)⁻¹ • largeJumpMeasure1 α κ := rfl

/-- Mass bounds $c_0 \le \lambda \le c_0 \kappa_1$, $0 < \lambda$, and $1 \le \kappa_1$
when $\kappa_0 \ge 1$. -/
theorem largeJumpMass_bounds_of_one_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀) :
    cZero d α ≤ (largeJumpMeasure1 α κ).real univ ∧
      (largeJumpMeasure1 α κ).real univ ≤ cZero d α * hκ.κ₁ ∧
      0 < (largeJumpMeasure1 α κ).real univ ∧
      1 ≤ hκ.κ₁ := by
  have hc₀ := cZero_pos hd hα0
  obtain ⟨hlow, hhigh⟩ := largeJumpMass_bounds hd hα0 hα2 hκ
  have h1 : cZero d α ≤ (largeJumpMeasure1 α κ).real univ := by
    have hmul := mul_le_mul_of_nonneg_left hκ₀ hc₀.le
    linarith
  exact ⟨h1, hhigh, lt_of_lt_of_le hc₀ h1, hκ₀.trans hκ.κ₀_le_κ₁⟩

/-- Under `(1.7)`, `normalizedLargeJumpMeasure α κ` is a probability measure. -/
theorem isProbabilityMeasure_normalizedLargeJumpMeasure (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    IsProbabilityMeasure (normalizedLargeJumpMeasure α κ) := by
  have hfin := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  obtain ⟨hlow, _⟩ := largeJumpMass_bounds hd hα0 hα2 hκ
  have hlam_pos : 0 < (largeJumpMeasure1 α κ).real univ :=
    lt_of_lt_of_le (mul_pos (cZero_pos hd hα0) hκ.κ₀_pos) hlow
  have hne : largeJumpMeasure1 α κ univ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hlam_pos
  have hcond : normalizedLargeJumpMeasure α κ =
      ProbabilityTheory.cond (largeJumpMeasure1 α κ) univ := by
    rw [normalizedLargeJumpMeasure_def, ProbabilityTheory.cond, Measure.restrict_univ,
      measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne (measure_ne_top _ univ)),
      ENNReal.ofReal_toReal (measure_ne_top _ univ)]
  rw [hcond]
  exact ProbabilityTheory.cond_isProbabilityMeasure hne

/-- Lebesgue density $\lambda^{-1} \mathbf{1}_{\{\|y\| > 1\}} \kappa(y) \|y\|^{-(d+\alpha)}$ of the
normalized large-jump measure $\mu$. -/
@[expose] def jumpProbDensity (α : ℝ) (κ : Ed → ℝ) (lam : ℝ) (y : Ed) : ℝ :=
  if 1 < ‖y‖ then (κ y / lam) * ‖y‖ ^ (-(d + α : ℝ)) else 0

theorem jumpProbDensity_def (α : ℝ) (κ : Ed → ℝ) (lam : ℝ) (y : Ed) :
    jumpProbDensity α κ lam y =
      if 1 < ‖y‖ then (κ y / lam) * ‖y‖ ^ (-(d + α : ℝ)) else 0 := rfl

theorem jumpProbDensity_nonneg {α : ℝ} {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {lam : ℝ} (hlam : 0 < lam) (y : Ed) :
    0 ≤ jumpProbDensity α κ lam y := by
  rw [jumpProbDensity_def]
  split_ifs
  · have hκy : 0 ≤ κ y := hκ.κ₀_pos.le.trans (hκ.lower y)
    positivity
  · exact le_rfl

theorem measurable_jumpProbDensity (α : ℝ) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    (lam : ℝ) :
    Measurable (jumpProbDensity α κ lam) := by
  refine Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet ?_
    measurable_const
  exact (hκ.measurable_κ.div_const lam).mul (continuous_norm.measurable.pow_const _)

theorem jumpProbDensity_le {α : ℝ} {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {lam : ℝ} (hlam : 0 < lam) (y : Ed) :
    jumpProbDensity α κ lam y ≤ (hκ.κ₁ / lam) * ‖y‖ ^ (-(d + α : ℝ)) := by
  rw [jumpProbDensity_def]
  split_ifs
  · have hκy : κ y ≤ hκ.κ₁ := hκ.upper y
    have hpow : 0 ≤ ‖y‖ ^ (-(d + α : ℝ)) := Real.rpow_nonneg (norm_nonneg y) _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκy hlam.le) hpow
  · have hκ₁ : 0 ≤ hκ.κ₁ := hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁
    positivity

theorem jumpProbDensity_ge {α : ℝ} {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    (hκ₀ : 1 ≤ hκ.κ₀) {lam : ℝ} (hlam : 0 < lam) {y : Ed} (hy : 1 < ‖y‖) :
    (1 / lam) * ‖y‖ ^ (-(d + α : ℝ)) ≤ jumpProbDensity α κ lam y := by
  rw [jumpProbDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  have hκy : 1 ≤ κ y := hκ₀.trans (hκ.lower y)
  have hpow : 0 ≤ ‖y‖ ^ (-(d + α : ℝ)) := Real.rpow_nonneg (norm_nonneg y) _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκy hlam.le) hpow

private lemma normalizedLargeJumpMeasure_eq_withDensity {α : ℝ} {κ : Ed → ℝ}
    (hκ : IsStableLikeKernel κ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_eq : lam = (largeJumpMeasure1 α κ).real univ) :
    normalizedLargeJumpMeasure α κ =
      (volume : Measure Ed).withDensity fun y ↦ ENNReal.ofReal (jumpProbDensity α κ lam y) := by
  have hmeas_raw : Measurable fun w : Ed ↦
      ENNReal.ofReal (if w = 0 then 0 else κ w * ‖w‖ ^ (-(d + α : ℝ))) :=
    Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
      (hκ.measurable_κ.mul (continuous_norm.measurable.pow_const _)))
  let B1c : Set Ed := (closedBall (0 : Ed) 1)ᶜ
  have hB1c_meas : MeasurableSet B1c := measurableSet_closedBall.compl
  refine Measure.ext fun s hs ↦ ?_
  rw [normalizedLargeJumpMeasure_def, ← hlam_eq, smul_apply, smul_eq_mul,
    largeJumpMeasure1_def, Measure.restrict_apply hs, stableLikeLevyMeasure_def,
    withDensity_apply _ (hs.inter hB1c_meas), withDensity_apply _ hs,
    ← lintegral_indicator (hs.inter hB1c_meas), ← lintegral_indicator hs,
    ← lintegral_const_mul _ (hmeas_raw.indicator (hs.inter hB1c_meas))]
  refine lintegral_congr fun y ↦ ?_
  rw [← Set.indicator_indicator]
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem hys, Set.indicator_of_mem hys]
    by_cases hy1 : 1 < ‖y‖
    · have hyc : y ∈ B1c := by simp [B1c, Metric.mem_closedBall, not_le, hy1]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hy1; linarith
      rw [Set.indicator_of_mem hyc, ite_eq_right hy0,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]
      congr 1
      dsimp [jumpProbDensity]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
      ring
    · have hyc : y ∉ B1c := by simp [B1c, Metric.mem_closedBall, not_le, hy1]
      rw [Set.indicator_of_notMem hyc, mul_zero]
      dsimp [jumpProbDensity]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy1, ENNReal.ofReal_zero]
  · rw [Set.indicator_of_notMem hys, Set.indicator_of_notMem hys, mul_zero]

theorem integral_normalizedLargeJumpMeasure_eq (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {f : Ed → ℝ} :
    ∫ y, f y ∂(normalizedLargeJumpMeasure α κ) =
      ∫ y, jumpProbDensity α κ ((largeJumpMeasure1 α κ).real univ) y * f y := by
  let lam := (largeJumpMeasure1 α κ).real univ
  obtain ⟨hlow, _⟩ := largeJumpMass_bounds hd hα0 hα2 hκ
  have hlam_pos : 0 < lam :=
    lt_of_lt_of_le (mul_pos (cZero_pos hd hα0) hκ.κ₀_pos) hlow
  have hdens := normalizedLargeJumpMeasure_eq_withDensity hκ hlam_pos rfl
  have hmeas_d : Measurable fun y : Ed ↦ ENNReal.ofReal (jumpProbDensity α κ lam y) :=
    (measurable_jumpProbDensity α hκ lam).ennreal_ofReal
  rw [hdens, integral_withDensity_eq_integral_toReal_smul hmeas_d
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (jumpProbDensity_nonneg hκ hlam_pos _), smul_eq_mul]

/-- Lebesgue volume $|B_1|$ of the unit closed ball in $\mathbb{R}^d$. -/
@[expose] def unitBallVol (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall 0 1)

theorem unitBallVol_def (d : ℕ) :
    unitBallVol d = (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall 0 1) := rfl

theorem unitBallVol_pos (hd : 1 ≤ d) : 0 < unitBallVol d := by
  have : NeZero d := ⟨by omega⟩
  rw [unitBallVol_def, measureReal_def]
  have hpos : 0 < (volume : Measure Ed) (closedBall 0 1) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Ed) zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

theorem volume_real_closedBall (x : Ed) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Ed).real (closedBall x r) = r ^ d * unitBallVol d := by
  have hball1 : (volume : Measure Ed) (closedBall 0 1) = (volume : Measure Ed) (ball 0 1) := by
    simpa using Measure.addHaar_closedBall (volume : Measure Ed) (0 : Ed) zero_le_one
  rw [unitBallVol_def, measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d),
    hball1]

theorem preimage_smul_add_closedBall {c : ℝ} (hc : c ≠ 0) (a w : Ed) (r : ℝ) :
    {y : Ed | c • y + a ∈ closedBall w r} = closedBall (c⁻¹ • (w - a)) (r / |c|) := by
  ext y
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  have hvec : (c • y + a) - w = c • (y - c⁻¹ • (w - a)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
    abel
  rw [hvec, norm_smul, Real.norm_eq_abs, le_div_iff₀' (abs_pos.2 hc)]

theorem integral_indicator_smul_add_closedBall {c : ℝ} (hc : c ≠ 0) (a w : Ed)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ y : Ed, ({y : Ed | c • y + a ∈ closedBall w r}).indicator (fun _ ↦ (1 : ℝ)) y =
      (r / |c|) ^ d * unitBallVol d := by
  rw [preimage_smul_add_closedBall hc a w r, integral_indicator measurableSet_closedBall,
    setIntegral_const, smul_eq_mul, mul_one,
    volume_real_closedBall _ (div_nonneg hr (abs_nonneg c))]

theorem integral_indicator_add_closedBall (a w : Ed) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y : Ed, ({y : Ed | y + a ∈ closedBall w r}).indicator (fun _ ↦ (1 : ℝ)) y =
      r ^ d * unitBallVol d := by
  have heq : {y : Ed | y + a ∈ closedBall w r} = {y : Ed | (1 : ℝ) • y + a ∈ closedBall w r} := by
    simp
  rw [heq, integral_indicator_smul_add_closedBall one_ne_zero a w hr]
  simp

theorem integral_pi_split_coord {m : ℕ} (μ : Measure Ed) [IsProbabilityMeasure μ]
    (i : Fin (m + 1)) {F : (Fin (m + 1) → Ed) → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C) :
    ∫ y : Fin (m + 1) → Ed, F y ∂(Measure.pi fun _ ↦ μ) =
      ∫ y' : Fin m → Ed,
        (∫ y₀ : Ed,
          F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) i).symm (y₀, y')) ∂μ)
        ∂(Measure.pi fun _ ↦ μ) := by
  let P := Measure.pi fun _ : Fin (m + 1) ↦ μ
  let P' := Measure.pi fun _ : Fin m ↦ μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) i
  have he_mp : MeasurePreserving e.symm (μ.prod P') P :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) i).symm
  obtain ⟨C, hC⟩ := hF_bdd
  have hint_prod : Integrable (fun p : Ed × (Fin m → Ed) ↦ F (e.symm p)) (μ.prod P') :=
    Integrable.of_bound (hF_meas.comp e.symm.measurable).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC _)
  rw [← he_mp.integral_comp e.symm.measurableEmbedding F, integral_prod_symm _ hint_prod]

theorem integrable_pi_of_bdd {n : ℕ} (μ : Measure Ed) [IsProbabilityMeasure μ]
    {F : (Fin n → Ed) → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C) :
    Integrable F (Measure.pi fun _ ↦ μ) := by
  obtain ⟨C, hC⟩ := hF_bdd
  exact Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ fun y ↦ hC y)

/-- The $n$-th Poisson-mixture term $I_n(z)$ in the series expansion of
$\mathbb{P}(Z_1^{(1)} \in Q_1(z))$ for $n \ge 1$. -/
@[expose] def largeJumpCubeSeriesTerm (α : ℝ) (κ : Ed → ℝ) (z : PhaseSpace d) (n : ℕ) : ℝ :=
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
    ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
      ({y : Fin n → Ed |
        ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
        ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
      ∂(Measure.pi fun _ ↦ μ)

theorem largeJumpCubeSeriesTerm_def (α : ℝ) (κ : Ed → ℝ) (z : PhaseSpace d) (n : ℕ) :
    largeJumpCubeSeriesTerm α κ z n =
      let lam := (largeJumpMeasure1 α κ).real univ
      let μ := normalizedLargeJumpMeasure α κ
      (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          ({y : Fin n → Ed |
            ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
            ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := rfl

theorem largeJumpCubeSeriesTerm_nonneg (α : ℝ) (κ : Ed → ℝ) (z : PhaseSpace d) (n : ℕ) :
    0 ≤ largeJumpCubeSeriesTerm α κ z n := by
  rw [largeJumpCubeSeriesTerm_def]
  dsimp only
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg measurableSet_Icc fun s _ ↦ ?_
  exact integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y

/-- Shifted position-cube event $E_0(z, n, s)$ used in Step 2 of Lemma 2.3. -/
@[expose] def e0CubeEvent (z : PhaseSpace d) (n : ℕ) (s : Fin n → ℝ) : Set (Fin n → Ed) :=
  {y : Fin n → Ed |
    ∀ h0 : 0 < n,
      (∑ j : Fin n, (s j - s ⟨0, h0⟩) • y j) ∈
        Metric.closedBall (transportShear (s ⟨0, h0⟩) z) 2}

theorem e0CubeEvent_def (z : PhaseSpace d) (n : ℕ) (s : Fin n → ℝ) :
    e0CubeEvent z n s = {y : Fin n → Ed |
      ∀ h0 : 0 < n,
        (∑ j : Fin n, (s j - s ⟨0, h0⟩) • y j) ∈
          Metric.closedBall (transportShear (s ⟨0, h0⟩) z) 2} := rfl

theorem measurableSet_e0CubeEvent (z : PhaseSpace d) (n : ℕ) (s : Fin n → ℝ) :
    MeasurableSet (e0CubeEvent z n s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : e0CubeEvent z 0 s = univ := by ext y; simp [e0CubeEvent]
    rw [huniv]; exact MeasurableSet.univ
  · have heq : e0CubeEvent z n s =
        {y : Fin n → Ed |
          (∑ j : Fin n, (s j - s ⟨0, hn⟩) • y j) ∈
            Metric.closedBall (transportShear (s ⟨0, hn⟩) z) 2} := by
      ext y; simp [e0CubeEvent, hn]
    rw [heq]
    have hmeas : Measurable fun y : Fin n → Ed ↦ ∑ j : Fin n, (s j - s ⟨0, hn⟩) • y j :=
      Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).const_smul (s j - s ⟨0, hn⟩)
    exact hmeas isClosed_closedBall.measurableSet

theorem mem_e0CubeEvent_of_mem_events {z : PhaseSpace d} {n : ℕ} {s : Fin n → ℝ}
    (hs : s ∈ Set.Icc (0 : Fin n → ℝ) 1) {y : Fin n → Ed}
    (hx : ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1)
    (hv : ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1) :
    y ∈ e0CubeEvent z n s := by
  intro h0
  let i₀ : Fin n := ⟨0, h0⟩
  simp only [Metric.mem_closedBall, dist_eq_norm, transportShear_def] at hx hv ⊢
  have hvec : (∑ j : Fin n, (s j - s i₀) • y j) - (phasePos z - s i₀ • phaseVel z) =
      (∑ j : Fin n, s j • y j - phasePos z) - s i₀ • (∑ j : Fin n, y j - phaseVel z) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]
    abel
  have hs0_0 : 0 ≤ s i₀ := hs.1 i₀
  have hs0_1 : s i₀ ≤ 1 := hs.2 i₀
  calc ‖(∑ j : Fin n, (s j - s i₀) • y j) - (phasePos z - s i₀ • phaseVel z)‖
      = ‖(∑ j : Fin n, s j • y j - phasePos z) - s i₀ • (∑ j : Fin n, y j - phaseVel z)‖ := by
          rw [hvec]
    _ ≤ ‖∑ j : Fin n, s j • y j - phasePos z‖ +
          ‖s i₀ • (∑ j : Fin n, y j - phaseVel z)‖ := norm_sub_le _ _
    _ = ‖∑ j : Fin n, s j • y j - phasePos z‖ +
          |s i₀| * ‖∑ j : Fin n, y j - phaseVel z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 + 1 * 1 := by
          rw [abs_of_nonneg hs0_0]
          gcongr
    _ = 2 := by norm_num

private lemma measurableSet_largeJumpSlice (t : ℝ) (z : PhaseSpace d) :
    MeasurableSet {y : Ed |
      t • y ∈ Metric.closedBall (phasePos z) 1 ∧ y ∈ Metric.closedBall (phaseVel z) 1} := by
  have heq : {y : Ed |
      t • y ∈ Metric.closedBall (phasePos z) 1 ∧ y ∈ Metric.closedBall (phaseVel z) 1} =
      ((fun y : Ed ↦ t • y) ⁻¹' Metric.closedBall (phasePos z) 1) ∩
        Metric.closedBall (phaseVel z) 1 := rfl
  rw [heq]
  exact ((measurable_id.const_smul t) measurableSet_closedBall).inter measurableSet_closedBall

private lemma largeJumpCubeSeriesTerm_one_pt_bound (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    (z : PhaseSpace d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let lam := (largeJumpMeasure1 α κ).real univ
    (∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
        y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
      ∂(normalizedLargeJumpMeasure α κ)) ≤
      ((3 : ℝ) ^ ((d : ℝ) + α) / (‖transportShear t z‖ + 1) ^ ((d : ℝ) + α)) *
        ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
          (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hvol_pos : 0 < unitBallVol d := unitBallVol_pos hd
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  let A : Set Ed := {y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
    y ∈ Metric.closedBall (phaseVel z) 1}
  have hA_meas : MeasurableSet A := measurableSet_largeJumpSlice t z
  rw [integral_normalizedLargeJumpMeasure_eq hd hα0 hα2 hκ]
  by_cases hshear : 2 < ‖transportShear t z‖
  · have hemp : A = ∅ := by
      ext y
      simp only [A, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        Metric.mem_closedBall, dist_eq_norm]
      intro h1 h2
      have htri : ‖transportShear t z‖ ≤ ‖phasePos z - t • y‖ + ‖t • (y - phaseVel z)‖ := by
        calc ‖transportShear t z‖
            = ‖(phasePos z - t • y) + t • (y - phaseVel z)‖ := by
                rw [transportShear_def, smul_sub]; congr 1; abel
          _ ≤ ‖phasePos z - t • y‖ + ‖t • (y - phaseVel z)‖ := norm_add_le _ _
      rw [norm_sub_rev] at h1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
      have hmul : t * ‖y - phaseVel z‖ ≤ 1 * 1 := mul_le_mul ht.2 h2 (norm_nonneg _) zero_le_one
      linarith
    change ∫ y : Ed, jumpProbDensity α κ lam y * A.indicator (fun _ ↦ (1 : ℝ)) y ≤ _
    simp only [hemp, Set.indicator_empty, mul_zero, integral_zero]
    positivity
  · push Not at hshear
    have hshear_factor : 1 ≤ (3 : ℝ) ^ ((d : ℝ) + α) /
        (‖transportShear t z‖ + 1) ^ ((d : ℝ) + α) := by
      rw [one_le_div (Real.rpow_pos_of_pos (by linarith [norm_nonneg (transportShear t z)]) _)]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg (transportShear t z)])
        (by linarith) hda_pos.le
    have hdom : ∀ y : Ed,
        jumpProbDensity α κ lam y * A.indicator (fun _ ↦ (1 : ℝ)) y ≤
          ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α)) / (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) *
            (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y
      by_cases hyA : y ∈ A
      · rw [Set.indicator_of_mem hyA, mul_one, Set.indicator_of_mem hyA.2, mul_one]
        by_cases hy1 : 1 < ‖y‖
        · have hv_le : ‖phaseVel z‖ + 1 ≤ 3 * ‖y‖ := by
            have hy2 := hyA.2
            simp only [Metric.mem_closedBall, dist_eq_norm] at hy2
            have htri : ‖phaseVel z‖ ≤ ‖y‖ + ‖y - phaseVel z‖ := by
              calc ‖phaseVel z‖ = ‖y - (y - phaseVel z)‖ := by abel_nf
                _ ≤ ‖y‖ + ‖y - phaseVel z‖ := norm_sub_le _ _
            linarith
          have hpow_le : ‖y‖ ^ (-((d : ℝ) + α)) ≤
              (3 : ℝ) ^ ((d : ℝ) + α) / (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α) := by
            have h1 : (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α) ≤
                (3 : ℝ) ^ ((d : ℝ) + α) * ‖y‖ ^ ((d : ℝ) + α) := by
              rw [← Real.mul_rpow (by norm_num) (norm_nonneg y)]
              exact Real.rpow_le_rpow (by positivity) hv_le hda_pos.le
            rw [Real.rpow_neg (norm_nonneg y), inv_eq_one_div,
              div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_pos_of_pos (by linarith [norm_nonneg (phaseVel z)]) _)]
            linarith
          calc jumpProbDensity α κ lam y
              ≤ (hκ.κ₁ / lam) * ‖y‖ ^ (-((d : ℝ) + α)) := jumpProbDensity_le hκ hlam_pos y
            _ ≤ (hκ.κ₁ / lam) *
                  ((3 : ℝ) ^ ((d : ℝ) + α) / (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α)) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = (hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α)) /
                  (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α)) := by ring
        · have hd0 : jumpProbDensity α κ lam y = 0 := by
            dsimp [jumpProbDensity]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy1
          rw [hd0]; positivity
      · rw [Set.indicator_of_notMem hyA, mul_zero]
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    have hint_ball : Integrable
        (fun y : Ed ↦ ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α)) /
          (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) *
          (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y) volume :=
      ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall).const_mul _
    have hint_lhs : Integrable (fun y : Ed ↦
        jumpProbDensity α κ lam y * A.indicator (fun _ ↦ (1 : ℝ)) y) volume := by
      refine hint_ball.mono'
        ((measurable_jumpProbDensity α hκ lam).mul
          (measurable_const.indicator hA_meas)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y))]
      exact hdom y
    have hball_eval : (∫ y : Ed, ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α)) /
        (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) *
        (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y) =
        (hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
          (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α)) := by
      rw [integral_const_mul, integral_indicator measurableSet_closedBall, setIntegral_const,
        smul_eq_mul, mul_one, volume_real_closedBall (phaseVel z) zero_le_one, one_pow,
        one_mul]
      ring
    calc ∫ y : Ed, jumpProbDensity α κ lam y * A.indicator (fun _ ↦ (1 : ℝ)) y
        ≤ ∫ y : Ed, ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α)) /
            (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) *
            (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y :=
          integral_mono hint_lhs hint_ball hdom
      _ = 1 * ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
            (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) := by rw [hball_eval, one_mul]
      _ ≤ ((3 : ℝ) ^ ((d : ℝ) + α) / (‖transportShear t z‖ + 1) ^ ((d : ℝ) + α)) *
            ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
              (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) :=
          mul_le_mul_of_nonneg_right hshear_factor (by positivity)

/-- **Step 2, $n = 1$ bound**:
$I_1(z) \le C \frac{\kappa_1^2 e^{-\lambda}}{(\|z\| + 1)^{d + \alpha}}
\int_0^1 \frac{ds}{(\|\Gamma_s z\| + 1)^{d + \alpha}}$. -/
theorem largeJumpCubeSeriesTerm_one_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        let lam := (largeJumpMeasure1 α κ).real univ
        largeJumpCubeSeriesTerm α κ z 1 ≤
          C * (hκ.κ₁ ^ 2 * Real.exp (-lam) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
  let C : ℝ := (36 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d
  have hvol_pos : 0 < unitBallVol d := unitBallVol_pos hd
  refine ⟨C, by positivity, fun {κ} hκ hκ₀ z ↦ ?_⟩
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, _, hlam_pos, hκ₁_ge1⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hint_rhs_nonneg :
      0 ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ ?_
    exact Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s z)]) _
  rw [largeJumpCubeSeriesTerm_def]
  dsimp only
  have h1_pref : lam ^ 1 * Real.exp (-lam) / ((1 : ℕ).factorial : ℝ) = lam * Real.exp (-lam) := by
    simp
  rw [h1_pref]
  let eR := MeasurableEquiv.funUnique (Fin 1) ℝ
  let eE := MeasurableEquiv.funUnique (Fin 1) Ed
  have heR_mp : MeasurePreserving eR (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) volume :=
    measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
  have heE_mp : MeasurePreserving eE.symm μ (Measure.pi fun _ : Fin 1 ↦ μ) :=
    (measurePreserving_funUnique μ (Fin 1)).symm
  have hinner_eq : ∀ s : Fin 1 → ℝ,
      (∫ y : Fin 1 → Ed,
        ({y : Fin 1 → Ed |
          ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
          ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)) =
      ∫ y : Ed,
        ({y : Ed | (s 0) • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
    intro s
    rw [← heE_mp.integral_comp eE.symm.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y : Ed ↦ ?_)
    dsimp only
    have hsum1 : ∑ j : Fin 1, s j • eE.symm y j = (s 0) • y := Fin.sum_univ_one _
    have hsum2 : ∑ j : Fin 1, eE.symm y j = y := Fin.sum_univ_one _
    by_cases h : (s 0) • y ∈ Metric.closedBall (phasePos z) 1 ∧
        y ∈ Metric.closedBall (phaseVel z) 1
    · have h' : (eE.symm y) ∈ {y : Fin 1 → Ed |
          ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
          ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1} :=
        ⟨by rw [hsum1]; exact h.1, by rw [hsum2]; exact h.2⟩
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    · have h' : (eE.symm y) ∉ {y : Fin 1 → Ed |
          ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
          ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1} :=
        fun h' ↦ h ⟨by rw [← hsum1]; exact h'.1, by rw [← hsum2]; exact h'.2⟩
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  rw [setIntegral_congr_fun measurableSet_Icc fun s _ ↦ hinner_eq s]
  have hpre_symm : eR.symm ⁻¹' Set.Icc (0 : Fin 1 → ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext t; simp [eR, Pi.le_def]
  have houter_eq : (∫ s in Set.Icc (0 : Fin 1 → ℝ) 1,
      ∫ y : Ed, ({y : Ed | (s 0) • y ∈ Metric.closedBall (phasePos z) 1 ∧
        y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
    rw [MeasureTheory.volume_pi,
      ← heR_mp.symm.setIntegral_preimage_emb eR.symm.measurableEmbedding, hpre_symm]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp [eR]
  rw [houter_eq]
  by_cases hxv : ‖phaseVel z‖ + 3 < ‖phasePos z‖
  · have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ) = 0 := by
      intro t ht
      have hemp : {y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          Metric.mem_closedBall, dist_eq_norm]
        intro h1 h2
        have htri : ‖phasePos z‖ ≤
            ‖phasePos z - t • y‖ + ‖t • (y - phaseVel z)‖ + ‖t • phaseVel z‖ := by
          calc ‖phasePos z‖
              = ‖(phasePos z - t • y) + t • (y - phaseVel z) + t • phaseVel z‖ := by
                  congr 1; rw [smul_sub]; abel
            _ ≤ ‖(phasePos z - t • y) + t • (y - phaseVel z)‖ + ‖t • phaseVel z‖ :=
                  norm_add_le _ _
            _ ≤ ‖phasePos z - t • y‖ + ‖t • (y - phaseVel z)‖ + ‖t • phaseVel z‖ := by
                  gcongr; exact norm_add_le _ _
        rw [norm_sub_rev] at h1
        simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
        have hmul1 : t * ‖y - phaseVel z‖ ≤ 1 * 1 := mul_le_mul ht.2 h2 (norm_nonneg _) zero_le_one
        have hmul2 : t * ‖phaseVel z‖ ≤ 1 * ‖phaseVel z‖ :=
          mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        linarith
      have hzero_ind : ∀ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y = 0 := fun y ↦
        Set.indicator_of_notMem (by rw [hemp]; exact notMem_empty y) _
      rw [integral_congr_ae (ae_of_all _ hzero_ind), integral_zero]
    have hint0 : ∫ t in Set.Icc (0 : ℝ) 1,
        ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc hzero, integral_zero]
    rw [hint0, mul_zero]
    positivity
  · push Not at hxv
    have hz_le : ‖z‖ + 1 ≤ 4 * (‖phaseVel z‖ + 1) := by
      have htri := norm_le_norm_phasePos_add_norm_phaseVel z
      linarith [norm_nonneg (phaseVel z)]
    have hpt_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ) ≤
        ((3 : ℝ) ^ ((d : ℝ) + α) / (‖transportShear t z‖ + 1) ^ ((d : ℝ) + α)) *
          ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
            (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) := fun t ht ↦
      largeJumpCubeSeriesTerm_one_pt_bound hd hα0 hα2 hκ hκ₀ z ht
    have hint_outer_le : (∫ t in Set.Icc (0 : ℝ) 1,
        ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
          y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ) ≤
        ((3 : ℝ) ^ ((d : ℝ) + α) *
          ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
            (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α)))) *
          ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
      have hIcc_eq : ∫ t in Set.Icc (0 : ℝ) 1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) =
          ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      rw [← hIcc_eq, ← integral_const_mul]
      have hmeas_lhs : Measurable fun t : ℝ ↦
          ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
            y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
        have hunc : Measurable fun p : ℝ × Ed ↦
            ({q : ℝ × Ed | q.1 • q.2 ∈ Metric.closedBall (phasePos z) 1 ∧
              q.2 ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) p :=
          measurable_const.indicator
            (((measurable_fst.smul measurable_snd) measurableSet_closedBall).inter
              (measurable_snd measurableSet_closedBall))
        exact hunc.stronglyMeasurable.integral_prod_right'.measurable
      have hint_rhs_Icc : IntegrableOn (fun t : ℝ ↦
          ((3 : ℝ) ^ ((d : ℝ) + α) *
            ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
              (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α)))) *
            (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α))) (Set.Icc (0 : ℝ) 1) := by
        have hc : Continuous fun t : ℝ ↦ (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
          refine Continuous.rpow_const ?_ fun t ↦
            Or.inl (by linarith [norm_nonneg (transportShear t z)])
          exact ((continuous_const.sub (continuous_id.smul continuous_const)).norm).add
            continuous_const
        exact hc.integrableOn_Icc.const_mul _
      have hint_lhs_Icc : IntegrableOn (fun t : ℝ ↦
          ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
            y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ)
          (Set.Icc (0 : ℝ) 1) := by
        refine (integrableOn_const measure_Icc_lt_top.ne (C := 1)).mono'
          hmeas_lhs.aestronglyMeasurable.restrict (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
        calc ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
              y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ
            ≤ ∫ _ : Ed, (1 : ℝ) ∂μ :=
              integral_mono_of_nonneg
                (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
                (integrable_const 1)
                (ae_of_all _ fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
          _ = 1 := by simp
      refine setIntegral_mono_on hint_lhs_Icc hint_rhs_Icc measurableSet_Icc fun t ht ↦ ?_
      refine (hpt_bound t ht).trans (le_of_eq ?_)
      rw [Real.rpow_neg (by linarith [norm_nonneg (transportShear t z)]), inv_eq_one_div]
      ring
    have hv_to_z : (1 : ℝ) / (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α) ≤
        (4 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α) := by
      have h1 : (‖z‖ + 1) ^ ((d : ℝ) + α) ≤
          (4 : ℝ) ^ ((d : ℝ) + α) * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith [norm_nonneg (phaseVel z)])]
        exact Real.rpow_le_rpow (by linarith [norm_nonneg z]) hz_le hda_pos.le
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [norm_nonneg (phaseVel z)]) _)
        (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _)]
      linarith
    have h36 : (3 : ℝ) ^ ((d : ℝ) + α) * (3 : ℝ) ^ ((d : ℝ) + α) * (4 : ℝ) ^ ((d : ℝ) + α) =
        (36 : ℝ) ^ ((d : ℝ) + α) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hκ₁_le_sq : hκ.κ₁ ≤ hκ.κ₁ ^ 2 := by nlinarith
    have hp_ne : (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith [norm_nonneg (phaseVel z)]) _).ne'
    calc lam * Real.exp (-lam) *
          (∫ t in Set.Icc (0 : ℝ) 1,
            ∫ y : Ed, ({y : Ed | t • y ∈ Metric.closedBall (phasePos z) 1 ∧
              y ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y ∂μ)
        ≤ lam * Real.exp (-lam) *
            (((3 : ℝ) ^ ((d : ℝ) + α) *
              ((hκ.κ₁ * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) /
                (lam * (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α)))) *
              ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α))) :=
          mul_le_mul_of_nonneg_left hint_outer_le (by positivity)
      _ = ((3 : ℝ) ^ ((d : ℝ) + α) * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d *
            hκ.κ₁ * Real.exp (-lam) * (1 / (‖phaseVel z‖ + 1) ^ ((d : ℝ) + α))) *
            ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
          have hlam_ne : lam ≠ 0 := hlam_pos.ne'
          field_simp [hlam_ne, hp_ne]
      _ ≤ ((3 : ℝ) ^ ((d : ℝ) + α) * (3 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d *
            hκ.κ₁ ^ 2 * Real.exp (-lam) * ((4 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α))) *
            ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
          gcongr
      _ = C * (hκ.κ₁ ^ 2 * Real.exp (-lam) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
          dsimp [C]; rw [← h36]; ring

/-- Marginalization of a continuous function of the zeroth coordinate over $[0, 1]^{m+1}$. -/
theorem setIntegral_Icc_coord_zero {m : ℕ} {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, g (s 0) = ∫ t in (0 : ℝ)..1, g t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
  have hpre : e.symm ⁻¹' Set.Icc (0 : Fin (m + 1) → ℝ) 1 =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin m → ℝ) 1 := by
    ext p
    simp only [e, mem_preimage, mem_prod, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
    refine ⟨fun h ↦ ⟨⟨by simpa using h.1 0, by simpa using h.2 0⟩,
      ⟨fun i ↦ by simpa using h.1 i.succ, fun i ↦ by simpa using h.2 i.succ⟩⟩,
      fun ⟨h0, hs⟩ ↦ ⟨fun i ↦ Fin.cases h0.1 (fun k ↦ hs.1 k) i,
        fun i ↦ Fin.cases h0.2 (fun k ↦ hs.2 k) i⟩⟩
  have hvol_rest : (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).real
      (Set.Icc (0 : Fin m → ℝ) 1) = 1 := by
    have hpi : Set.Icc (0 : Fin m → ℝ) 1 = univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
      ext u; simp [Pi.le_def]
    rw [measureReal_def, hpi, Measure.pi_pi, Real.volume_Icc]
    simp
  rw [MeasureTheory.volume_pi,
    ← he_mp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
  have hfn_eq : (fun p : ℝ × (Fin m → ℝ) ↦ g ((e.symm p) 0)) = fun p ↦ g p.1 :=
    funext fun p ↦ by simp [e]
  have hint_p : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ g p.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin m → ℝ) 1)
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) :=
    (hg.comp continuous_fst).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hfn_eq, setIntegral_prod _ hint_p]
  dsimp only
  simp_rw [setIntegral_const, smul_eq_mul, hvol_rest, one_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- Integrability on $[0, 1]^n$ of the marginal integral of a measurable product indicator. -/
theorem integrableOn_integral_indicator_pi {n : ℕ} (μ : Measure Ed) [IsProbabilityMeasure μ]
    {S : Set ((Fin n → ℝ) × (Fin n → Ed))} (hS : MeasurableSet S) :
    IntegrableOn (fun s : Fin n → ℝ ↦
      ∫ y : Fin n → Ed, ({y : Fin n → Ed | (s, y) ∈ S}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)) (Set.Icc (0 : Fin n → ℝ) 1) := by
  have hunc : Measurable fun p : (Fin n → ℝ) × (Fin n → Ed) ↦
      S.indicator (fun _ ↦ (1 : ℝ)) p := measurable_const.indicator hS
  have hmeas : Measurable fun s : Fin n → ℝ ↦
      ∫ y : Fin n → Ed, ({y : Fin n → Ed | (s, y) ∈ S}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ) :=
    hunc.stronglyMeasurable.integral_prod_right'.measurable
  refine (integrableOn_const measure_Icc_lt_top.ne (C := 1)).mono'
    hmeas.aestronglyMeasurable.restrict (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
  calc ∫ y : Fin n → Ed, ({y : Fin n → Ed | (s, y) ∈ S}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)
      ≤ ∫ _ : Fin n → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
          (integrable_const 1)
          (ae_of_all _ fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    _ = 1 := by simp

/-- Joint measurability on $[0, 1]^n \times \mathbb{R}^{nd}$ of the shifted event `e0CubeEvent`. -/
theorem measurableSet_e0Prod (z : PhaseSpace d) {n : ℕ} (hn_pos : 0 < n) :
    MeasurableSet {q : (Fin n → ℝ) × (Fin n → Ed) |
      (∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j) ∈
        Metric.closedBall (transportShear (q.1 ⟨0, hn_pos⟩) z) 2} := by
  have hdiff_meas : Measurable fun q : (Fin n → ℝ) × (Fin n → Ed) ↦
      (∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j) -
        transportShear (q.1 ⟨0, hn_pos⟩) z := by
    have hsum : Measurable fun q : (Fin n → ℝ) × (Fin n → Ed) ↦
        ∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j :=
      Finset.measurable_fun_sum _ fun j _ ↦
        (((measurable_pi_apply j).comp measurable_fst).sub
          ((measurable_pi_apply (⟨0, hn_pos⟩ : Fin n)).comp measurable_fst)).smul
          ((measurable_pi_apply j).comp measurable_snd)
    have hsh : Measurable fun q : (Fin n → ℝ) × (Fin n → Ed) ↦
        transportShear (q.1 ⟨0, hn_pos⟩) z :=
      measurable_const.sub (((measurable_pi_apply (⟨0, hn_pos⟩ : Fin n)).comp measurable_fst).smul
        measurable_const)
    exact hsum.sub hsh
  have heq : {q : (Fin n → ℝ) × (Fin n → Ed) |
      (∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j) ∈
        Metric.closedBall (transportShear (q.1 ⟨0, hn_pos⟩) z) 2} =
      (fun q : (Fin n → ℝ) × (Fin n → Ed) ↦
        ‖(∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j) -
          transportShear (q.1 ⟨0, hn_pos⟩) z‖) ⁻¹' Set.Iic 2 := by
    ext q; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  exact isClosed_Iic.measurableSet.preimage hdiff_meas.norm

/-- **Step 2 intermediate claim (`|z| < 5`)** bounding $I_n(z)$
by the `e0CubeEvent` integral for $n \ge 2$. -/
theorem largeJumpCubeSeriesTerm_claim_small (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    {z : PhaseSpace d} (hz5 : ‖z‖ < 5) {n : ℕ} (hn2 : 2 ≤ n) :
    let lam := (largeJumpMeasure1 α κ).real univ
    let μ := normalizedLargeJumpMeasure α κ
    largeJumpCubeSeriesTerm α κ z n ≤
      (cZero d α * (6 : ℝ) ^ ((d : ℝ) + α)) *
        (hκ.κ₁ * lam ^ (n - 1) * Real.exp (-lam) *
          (n : ℝ) ^ (1 + (d : ℝ) + α) / ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, hlam_le, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hc₀_pos : 0 < cZero d α := cZero_pos hd hα0
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hn_pos : 0 < n := by omega
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
  have hlam_pow : lam ^ n = lam * lam ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hz_fac : 1 ≤ (6 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α) := by
    rw [one_le_div (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _)]
    exact Real.rpow_le_rpow (by linarith [norm_nonneg z]) (by linarith) hda_pos.le
  have hn_fac : (1 : ℝ) ≤ (n : ℝ) ^ (1 + (d : ℝ) + α) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have hint_e0_nonneg : 0 ≤ ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
      (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦
      integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  let S12 : Set ((Fin n → ℝ) × (Fin n → Ed)) :=
    {q | ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) 1 ∧
      ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) 1}
  have hS12 : MeasurableSet S12 :=
    ((Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).smul
        ((measurable_pi_apply j).comp measurable_snd)) isClosed_closedBall.measurableSet).inter
      ((Finset.measurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd) isClosed_closedBall.measurableSet)
  let S0 : Set ((Fin n → ℝ) × (Fin n → Ed)) :=
    {q | (∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j) ∈
      Metric.closedBall (transportShear (q.1 ⟨0, hn_pos⟩) z) 2}
  have hS0 : MeasurableSet S0 := measurableSet_e0Prod z hn_pos
  have hS0_eq : ∀ s : Fin n → ℝ, {y : Fin n → Ed | (s, y) ∈ S0} = e0CubeEvent z n s := fun s ↦ by
    ext y; simp [S0, e0CubeEvent, hn_pos]
  have hint_le : (∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
      ({y : Fin n → Ed |
        ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
        ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
      ∂(Measure.pi fun _ ↦ μ)) ≤
      ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
        (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
    have hr_eq : (fun s : Fin n → ℝ ↦ ∫ y : Fin n → Ed,
        (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) =
        fun s : Fin n → ℝ ↦ ∫ y : Fin n → Ed,
          ({y : Fin n → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := funext fun s ↦ by rw [hS0_eq s]
    rw [hr_eq]
    refine setIntegral_mono_on (integrableOn_integral_indicator_pi μ hS12)
      (integrableOn_integral_indicator_pi μ hS0) measurableSet_Icc fun s hs ↦ ?_
    have hmeas_y1 : Measurable fun y : Fin n → Ed ↦
        ({y : Fin n → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y :=
      measurable_const.indicator (hS12.preimage (measurable_const.prodMk measurable_id))
    have hmeas_y2 : Measurable fun y : Fin n → Ed ↦
        ({y : Fin n → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y :=
      measurable_const.indicator (hS0.preimage (measurable_const.prodMk measurable_id))
    refine integral_mono (integrable_pi_of_bdd μ hmeas_y1 ⟨1, fun y ↦ by
        rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩)
      (integrable_pi_of_bdd μ hmeas_y2 ⟨1, fun y ↦ by
        rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩) fun y ↦ ?_
    change ({y : Fin n → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y ≤
      ({y : Fin n → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
    by_cases hy : (s, y) ∈ S12
    · have hy' : y ∈ {y : Fin n → Ed | (s, y) ∈ S12} := hy
      have hy0 : y ∈ {y : Fin n → Ed | (s, y) ∈ S0} := by
        rw [hS0_eq s]
        exact mem_e0CubeEvent_of_mem_events hs hy.1 hy.2
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy0]
    · have hy' : y ∉ {y : Fin n → Ed | (s, y) ∈ S12} := hy
      rw [Set.indicator_of_notMem hy']
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  rw [largeJumpCubeSeriesTerm_def]
  dsimp only
  calc (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          ({y : Fin n → Ed |
            ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
            ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)
      ≤ (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
          ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
            (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ ((cZero d α * hκ.κ₁) * lam ^ (n - 1) * Real.exp (-lam) *
          (n : ℝ) ^ (1 + (d : ℝ) + α) *
          ((6 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) / (n.factorial : ℝ)) *
          ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
            (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
        refine mul_le_mul_of_nonneg_right ?_ hint_e0_nonneg
        rw [hlam_pow]
        have h1 : lam * lam ^ (n - 1) * Real.exp (-lam) * 1 * 1 ≤
            (cZero d α * hκ.κ₁) * lam ^ (n - 1) * Real.exp (-lam) *
              (n : ℝ) ^ (1 + (d : ℝ) + α) *
              ((6 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) := by
          have hlam_nonneg : 0 ≤ lam := hlam_pos.le
          have hpow_nonneg : 0 ≤ lam ^ (n - 1) := pow_nonneg hlam_nonneg _
          have hexp_nonneg : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
          have hzn_nonneg : 0 ≤ (6 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α) := by positivity
          gcongr
        simpa only [mul_one] using div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ = (cZero d α * (6 : ℝ) ^ ((d : ℝ) + α)) *
          (hκ.κ₁ * lam ^ (n - 1) * Real.exp (-lam) * (n : ℝ) ^ (1 + (d : ℝ) + α) /
            ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
          ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
            (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
        ring

end UpperBound

end Papers.arxiv_2410_18614
