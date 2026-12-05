module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04153.SecretaryBasics
public import Papers.arxiv_2409_04153.Asymptotics
public import Papers.arxiv_2409_04153.MemoryBounds
public import Papers.arxiv_2409_04153.AsymptoticLimit

/-!
# Analytic Poisson Truncation Error Bounds for the Memory Hierarchy

This module proves the finite-capacity and unlimited-memory truncation error bounds (Equations
`\label{bound3}` and `\label{bound5}`, Section 5.2 of Ramsey, `arXiv:2409.04153v1`):

1. **Poisson tail function `poissonTailFun`**:
   - Derivative identity `(poissonTailFun (j + 1))' x = e^{-x} x^j / j!` and PDE/ODE relation
     `poissonTailFun (j + 1) x + (poissonTailFun (j + 1))' x = poissonTailFun j x`.
   - Exact integral evaluation under the rank-`2` kernel `2 t^2 / s^3` and upper bound under the
     rank-`1` kernel `t / s^2` on `[t, a]`, combining into the general memory-recursion step bound
     `integral_memTruncStep_poissonTailFun_le`.
2. **Equations (`bound3`) and (`bound5`)**:
   - Induction on `k - m` proving for all `m ≤ k ≤ K` and `t ∈ [e^{-1}, t_{k+1}]`:
     `memTruncValue K m t - memTruncValue k m t ≤
       (t_{k+1} - memTruncBoundaryVal k) * poissonTailFun (k + 1 - m) (2 * ln (t_{k+1} / t))`.
   - Specialization at `t = e^{-1}` (`memTruncPostPre_sub_le_memTruncErrorBound`) and passage to
     `K → ∞` (`memTruncErrorBound_bound3`, `memTruncErrorBound_bound5`,
     `memTruncErrorBound_bound5_preValue`).

## Main declarations and source correspondence

* `\label{bound3}`, `\label{bound5}` (`sec_inc.tex`, lines 1522–1546):
  `poissonTailFun`, `hasDerivAt_poissonTailFun_succ`, `poissonTailFun_succ_add_deriv`,
  `poissonTailFun_nonneg`, `poissonTailFun_succ_succ_poissonParam`,
  `memTruncValue_sub_le_poissonTail`, `memTruncPostPre_sub_le_memTruncErrorBound`,
  `memTruncT0_sub_le_memTruncPostPre_sub`, `memTruncErrorBound_bound3`,
  `memTruncErrorBound_bound5`, `memTruncErrorBound_bound5_preValue`.
-/

public section

namespace Papers.arxiv_2409_04153

open Filter Set MeasureTheory intervalIntegral

private theorem intble_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.mono fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private theorem asympThreshold_anti_m {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    asympThreshold n ≤ asympThreshold m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact le_trans (asympThreshold_succ_lt (by omega)).le (ih (by omega))

private theorem poissonTailBound_eq (k : ℕ) : poissonTailBound k = 1 -
    ∑ i ∈ Finset.range (k + 2),
      Real.exp (-poissonParam k) * (poissonParam k) ^ i / (Nat.factorial i : ℝ) := rfl

private theorem memTruncErrorBound_eq (k : ℕ) : memTruncErrorBound k =
    (((k : ℝ) * asympThreshold (k + 1) + (asympThreshold (k + 1)) ^ 2) / ((k : ℝ) + 1) ^ 2) *
      poissonTailBound k := rfl

/-- Upper Poisson tail function
`poissonTailFun j x = 1 - e^{-x} \sum_{i=0}^{j-1} x^i / i!`. -/
@[expose] noncomputable def poissonTailFun (j : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ i ∈ Finset.range j, x ^ i / (Nat.factorial i : ℝ)

theorem poissonTailFun_def (j : ℕ) (x : ℝ) : poissonTailFun j x =
    1 - Real.exp (-x) * ∑ i ∈ Finset.range j, x ^ i / (Nat.factorial i : ℝ) := rfl

@[simp]
theorem poissonTailFun_zero (x : ℝ) : poissonTailFun 0 x = 1 := by simp [poissonTailFun_def]

@[simp]
theorem poissonTailFun_zero_arg {j : ℕ} (hj : 1 ≤ j) : poissonTailFun j 0 = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
  rw [poissonTailFun_def, Finset.sum_range_succ']
  simp

theorem poissonTailFun_one (x : ℝ) : poissonTailFun 1 x = 1 - Real.exp (-x) := by
  simp [poissonTailFun_def]

theorem poissonTailFun_succ_add_deriv (j : ℕ) (x : ℝ) :
    poissonTailFun (j + 1) x + Real.exp (-x) * x ^ j / (Nat.factorial j : ℝ) =
      poissonTailFun j x := by
  rw [poissonTailFun_def, poissonTailFun_def, Finset.sum_range_succ]; ring

theorem hasDerivAt_poissonTailFun_succ (j : ℕ) (x : ℝ) :
    HasDerivAt (poissonTailFun (j + 1)) (Real.exp (-x) * x ^ j / (Nat.factorial j : ℝ)) x := by
  have hsum : ∀ n : ℕ, HasDerivAt
      (fun z : ℝ ↦ ∑ i ∈ Finset.range (n + 1), z ^ i / (Nat.factorial i : ℝ))
      (∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ)) x := by
    intro n; induction n with
    | zero => simpa using hasDerivAt_const x (1 : ℝ)
    | succ n ih =>
      have hterm : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (x ^ n / (Nat.factorial n : ℝ)) x := by
        convert (hasDerivAt_pow (n + 1) x).div_const (Nat.factorial (n + 1) : ℝ) using 1
        rw [Nat.factorial_succ]; push_cast
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      convert ih.add hterm using 1
      · ext z; simp only [Pi.add_apply]; rw [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ]
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-x)) x := by
    convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1
    · rfl
    · ring
  have hprod := hexp.mul (hsum j)
  convert (hasDerivAt_const x (1 : ℝ)).sub hprod using 1
  · ext z; simp [poissonTailFun_def]
  · rw [Finset.sum_range_succ]; ring

theorem poissonTailFun_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poissonTailFun j x := by
  rw [poissonTailFun_def]
  have hle := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx j) (Real.exp_pos (-x)).le
  have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  linarith

theorem poissonTailFun_succ_succ_poissonParam (k : ℕ) :
    poissonTailFun (k + 2) (poissonParam k) = poissonTailBound k := by
  rw [poissonTailFun_def, poissonTailBound_eq, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

private theorem continuousOn_poissonTailArg (j : ℕ) {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun s ↦ poissonTailFun j (2 * Real.log (a / s))) (Ioi 0) := fun s hs ↦ by
  have hs0 : s ≠ 0 := hs.ne'
  have has0 : a / s ≠ 0 := div_ne_zero ha0.ne' hs0
  have harg : ContinuousAt (fun x ↦ 2 * Real.log (a / x)) s :=
    continuousAt_const.mul ((Real.continuousAt_log has0).comp
      (continuousAt_const.div continuousAt_id hs0))
  have hcomp : ContinuousAt (fun s ↦ poissonTailFun j (2 * Real.log (a / s))) s := by
    rcases j with _ | j
    · simp only [poissonTailFun_zero]; exact continuousAt_const
    · exact (hasDerivAt_poissonTailFun_succ j _).continuousAt.comp harg
  exact hcomp.continuousWithinAt

/-- Exact evaluation of the rank-`2` kernel applied to `poissonTailFun j (2 ln (a / s))`. -/
private theorem integral_rank2_poissonTailFun (j : ℕ) {t a : ℝ} (ht0 : 0 < t) (hta : t ≤ a) :
    (∫ s in t..a, (2 * t ^ 2 / s ^ 3) * poissonTailFun j (2 * Real.log (a / s))) =
      poissonTailFun (j + 1) (2 * Real.log (a / t)) := by
  have ha0 : 0 < a := lt_of_lt_of_le ht0 hta
  set F : ℝ → ℝ := fun s ↦ -(t ^ 2 / s ^ 2) * poissonTailFun (j + 1) (2 * Real.log (a / s))
  have hderiv : ∀ s ∈ uIcc t a,
      HasDerivAt F ((2 * t ^ 2 / s ^ 3) * poissonTailFun j (2 * Real.log (a / s))) s := by
    intro s hs; rw [uIcc_of_le hta] at hs
    have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(t ^ 2 / x ^ 2)) (2 * t ^ 2 / s ^ 3) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert ((hsq.inv (pow_ne_zero 2 hs0.ne')).const_mul (-(t ^ 2))) using 1
      · ext x; simp; ring
      · field_simp [hs0.ne']
    have hd_arg : HasDerivAt (fun x : ℝ ↦ 2 * Real.log (a / x)) (-2 / s) s := by
      have hinv : HasDerivAt (fun x : ℝ ↦ a * x⁻¹) (-a / s ^ 2) s := by
        convert (hasDerivAt_inv hs0.ne').const_mul a using 1; ring
      convert ((Real.hasDerivAt_log (div_pos ha0 hs0).ne').comp s hinv).const_mul 2 using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp [hs0.ne', ha0.ne']
    have hd2 := (hasDerivAt_poissonTailFun_succ j (2 * Real.log (a / s))).comp s hd_arg
    have hmul := hd1.mul hd2
    convert hmul using 1
    · ext x; rfl
    · dsimp only [Function.comp_apply]
      symm
      have hsub := poissonTailFun_succ_add_deriv j (2 * Real.log (a / s))
      calc (2 * t ^ 2 / s ^ 3) * poissonTailFun (j + 1) (2 * Real.log (a / s)) +
            -(t ^ 2 / s ^ 2) * ((Real.exp (-(2 * Real.log (a / s))) *
              (2 * Real.log (a / s)) ^ j / (Nat.factorial j : ℝ)) * (-2 / s))
          = (2 * t ^ 2 / s ^ 3) * (poissonTailFun (j + 1) (2 * Real.log (a / s)) +
              Real.exp (-(2 * Real.log (a / s))) *
                (2 * Real.log (a / s)) ^ j / (Nat.factorial j : ℝ)) := by
            field_simp [hs0.ne']
        _ = (2 * t ^ 2 / s ^ 3) * poissonTailFun j (2 * Real.log (a / s)) := by rw [hsub]
  have hc : ContinuousOn
      (fun s ↦ (2 * t ^ 2 / s ^ 3) * poissonTailFun j (2 * Real.log (a / s))) (Ioi 0) :=
    fun s hs ↦ ((continuousWithinAt_const.div ((continuous_pow 3).continuousWithinAt)
      (pow_ne_zero 3 hs.ne')).mul (continuousOn_poissonTailArg j ha0 s hs))
  rw [integral_eq_sub_of_hasDerivAt hderiv (intble_Ioi hc ht0 ha0)]
  simp only [F, div_self ha0.ne', Real.log_one, mul_zero,
    poissonTailFun_zero_arg (Nat.le_add_left 1 j), zero_sub, div_self (pow_ne_zero 2 ht0.ne')]
  ring

/-- Upper bound for the rank-`1` kernel applied to `poissonTailFun j (2 ln (a / s))`. -/
private theorem integral_rank1_poissonTailFun_le (j : ℕ) {t a : ℝ} (ht0 : 0 < t) (hta : t ≤ a) :
    (∫ s in t..a, (t / s ^ 2) * poissonTailFun j (2 * Real.log (a / s))) ≤
      poissonTailFun (j + 1) (2 * Real.log (a / t)) := by
  have ha0 : 0 < a := lt_of_lt_of_le ht0 hta
  set G : ℝ → ℝ := fun s ↦ -(t / s) * poissonTailFun (j + 1) (2 * Real.log (a / s))
  set gderiv : ℝ → ℝ := fun s ↦ (t / s ^ 2) *
    (poissonTailFun (j + 1) (2 * Real.log (a / s)) +
      2 * (Real.exp (-(2 * Real.log (a / s))) *
        (2 * Real.log (a / s)) ^ j / (Nat.factorial j : ℝ)))
  have hderiv : ∀ s ∈ uIcc t a, HasDerivAt G (gderiv s) s := by
    intro s hs; rw [uIcc_of_le hta] at hs
    have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(t * x⁻¹)) (t / s ^ 2) s := by
      convert (hasDerivAt_inv hs0.ne').const_mul (-t) using 1 <;> [ext x; skip] <;> ring
    have hd_arg : HasDerivAt (fun x : ℝ ↦ 2 * Real.log (a / x)) (-2 / s) s := by
      have hinv : HasDerivAt (fun x : ℝ ↦ a * x⁻¹) (-a / s ^ 2) s := by
        convert (hasDerivAt_inv hs0.ne').const_mul a using 1; ring
      convert ((Real.hasDerivAt_log (div_pos ha0 hs0).ne').comp s hinv).const_mul 2 using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp [hs0.ne', ha0.ne']
    have hd2 := (hasDerivAt_poissonTailFun_succ j (2 * Real.log (a / s))).comp s hd_arg
    convert hd1.mul hd2 using 1
    · ext x; simp [G, div_eq_mul_inv]
    · simp only [gderiv, Function.comp_apply]; field_simp [hs0.ne']
  have hc_l : ContinuousOn (fun s ↦ (t / s ^ 2) * poissonTailFun j (2 * Real.log (a / s)))
      (Ioi 0) :=
    fun s hs ↦ ((continuousWithinAt_const.div ((continuous_pow 2).continuousWithinAt)
      (pow_ne_zero 2 hs.ne')).mul (continuousOn_poissonTailArg j ha0 s hs))
  have hc_r : ContinuousOn gderiv (Ioi 0) := fun s hs ↦ by
    have hs0 : s ≠ 0 := hs.ne'
    have has0 : a / s ≠ 0 := div_ne_zero ha0.ne' hs0
    have harg : ContinuousAt (fun x ↦ 2 * Real.log (a / x)) s :=
      continuousAt_const.mul ((Real.continuousAt_log has0).comp
        (continuousAt_const.div continuousAt_id hs0))
    have htail := continuousOn_poissonTailArg (j + 1) ha0 s hs
    have hterm : ContinuousAt (fun x ↦ Real.exp (-(2 * Real.log (a / x))) *
        (2 * Real.log (a / x)) ^ j / (Nat.factorial j : ℝ)) s :=
      ((Real.continuous_exp.continuousAt.comp harg.neg).mul (harg.pow j)).div_const _
    exact ((continuousWithinAt_const.div ((continuous_pow 2).continuousWithinAt)
      (pow_ne_zero 2 hs.ne')).mul
      (htail.add (continuousAt_const.mul hterm).continuousWithinAt))
  have hmono : (∫ s in t..a, (t / s ^ 2) * poissonTailFun j (2 * Real.log (a / s))) ≤
      ∫ s in t..a, gderiv s := by
    refine integral_mono_on hta (intble_Ioi hc_l ht0 ha0) (intble_Ioi hc_r ht0 ha0) fun s hs ↦ ?_
    have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
    have hlog_nn : 0 ≤ 2 * Real.log (a / s) := by
      have : 1 ≤ a / s := (one_le_div hs0).mpr hs.2
      have := Real.log_nonneg this
      linarith
    have hterm_nn : 0 ≤ Real.exp (-(2 * Real.log (a / s))) *
        (2 * Real.log (a / s)) ^ j / (Nat.factorial j : ℝ) := by positivity
    rw [← poissonTailFun_succ_add_deriv j (2 * Real.log (a / s))]
    simp only [gderiv]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [integral_eq_sub_of_hasDerivAt hderiv (intble_Ioi hc_r ht0 ha0)] at hmono
  simpa [G, div_self ha0.ne', Real.log_one, poissonTailFun_zero_arg (Nat.le_add_left 1 j),
    div_self ht0.ne'] using hmono

private theorem integral_memTruncStep_poissonTailFun_le (m j : ℕ) {t a : ℝ}
    (ht0 : 0 < t) (hta : t ≤ a) :
    (∫ s in t..a, poissonTailFun j (2 * Real.log (a / s)) *
        ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) ≤
      poissonTailFun (j + 1) (2 * Real.log (a / t)) := by
  have ha0 : 0 < a := lt_of_lt_of_le ht0 hta
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc1 : ContinuousOn (fun s ↦ (t / s ^ 2) * poissonTailFun j (2 * Real.log (a / s)))
      (Ioi 0) :=
    fun s hs ↦ ((continuousWithinAt_const.div ((continuous_pow 2).continuousWithinAt)
      (pow_ne_zero 2 hs.ne')).mul (continuousOn_poissonTailArg j ha0 s hs))
  have hc2 : ContinuousOn (fun s ↦ (2 * t ^ 2 / s ^ 3) * poissonTailFun j (2 * Real.log (a / s)))
      (Ioi 0) :=
    fun s hs ↦ ((continuousWithinAt_const.div ((continuous_pow 3).continuousWithinAt)
      (pow_ne_zero 3 hs.ne')).mul (continuousOn_poissonTailArg j ha0 s hs))
  have hsplit : (∫ s in t..a, poissonTailFun j (2 * Real.log (a / s)) *
        ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) =
      ((m : ℝ) / ((m : ℝ) + 1)) * (∫ s in t..a, (t / s ^ 2) *
        poissonTailFun j (2 * Real.log (a / s))) +
      (1 / ((m : ℝ) + 1)) * (∫ s in t..a, (2 * t ^ 2 / s ^ 3) *
        poissonTailFun j (2 * Real.log (a / s))) := by
    have hcongr : (∫ s in t..a, poissonTailFun j (2 * Real.log (a / s)) *
          ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) =
        ∫ s in t..a, ((m : ℝ) / ((m : ℝ) + 1)) * ((t / s ^ 2) *
          poissonTailFun j (2 * Real.log (a / s))) +
        (1 / ((m : ℝ) + 1)) * ((2 * t ^ 2 / s ^ 3) *
          poissonTailFun j (2 * Real.log (a / s))) := by
      apply integral_congr; rw [uIcc_of_le hta]; intro s hs; dsimp only
      have hs0 : s ≠ 0 := (lt_of_lt_of_le ht0 hs.1).ne'
      field_simp [hs0, hm1_pos.ne']
    rw [hcongr, integral_add ((intble_Ioi hc1 ht0 ha0).const_mul _)
      ((intble_Ioi hc2 ht0 ha0).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, integral_rank2_poissonTailFun j ht0 hta]
  have h1 := integral_rank1_poissonTailFun_le j ht0 hta
  have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg m) hm1_pos.le)
  calc ((m : ℝ) / ((m : ℝ) + 1)) * (∫ s in t..a, (t / s ^ 2) *
          poissonTailFun j (2 * Real.log (a / s))) +
        (1 / ((m : ℝ) + 1)) * poissonTailFun (j + 1) (2 * Real.log (a / t))
      ≤ ((m : ℝ) / ((m : ℝ) + 1)) * poissonTailFun (j + 1) (2 * Real.log (a / t)) +
        (1 / ((m : ℝ) + 1)) * poissonTailFun (j + 1) (2 * Real.log (a / t)) :=
        add_le_add hmul le_rfl
    _ = poissonTailFun (j + 1) (2 * Real.log (a / t)) := by field_simp [hm1_pos.ne']

private theorem memTruncValue_eq_of_ge {K k m : ℕ} (hmk : m ≤ k) (hkK : k ≤ K) {t : ℝ}
    (ht : asympThreshold (k + 1) ≤ t) : memTruncValue k m t = memTruncValue K m t := by
  induction hkK with
  | refl => rfl
  | @step j hkj ih =>
    have ha : asympThreshold (j + 1) ≤ asympThreshold (k + 1) :=
      asympThreshold_anti_m (Nat.le_add_left 1 k) (Nat.succ_le_succ hkj)
    rw [ih, memTruncValue_eq_succ_of_ge (le_trans hmk hkj) (le_trans ha ht)]

/-- Core limited-memory truncation error bound on `[e^{-1}, t_{k+1}]`: for all `m ≤ k ≤ K` and
`t ∈ [e^{-1}, asympThreshold (k + 1)]`,
`memTruncValue K m t - memTruncValue k m t ≤
  (asympThreshold (k + 1) - memTruncBoundaryVal k) *
    poissonTailFun (k + 1 - m) (2 * Real.log (asympThreshold (k + 1) / t))`. -/
theorem memTruncValue_sub_le_poissonTail (K k m : ℕ) (hmk : m ≤ k) (hkK : k ≤ K) {t : ℝ}
    (ht : t ∈ Icc (Real.exp (-1)) (asympThreshold (k + 1))) :
    memTruncValue K m t - memTruncValue k m t ≤
      (asympThreshold (k + 1) - memTruncBoundaryVal k) *
        poissonTailFun (k + 1 - m) (2 * Real.log (asympThreshold (k + 1) / t)) := by
  set a := asympThreshold (k + 1)
  set δ := a - memTruncBoundaryVal k
  have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 k)
  have ha1 : a < 1 := asympThreshold_lt_one (Nat.le_add_left 1 k)
  have hδ_pos : 0 < δ := by
    change 0 < a - memTruncBoundaryVal k
    rw [asympThreshold_sub_memTruncBoundaryVal]; positivity
  suffices ∀ d m', m' ≤ k → k - m' ≤ d → ∀ {t : ℝ}, t ∈ Icc (Real.exp (-1)) a →
      memTruncValue K m' t - memTruncValue k m' t ≤
        δ * poissonTailFun (k + 1 - m') (2 * Real.log (a / t)) from
    this (k - m) m hmk le_rfl ht
  intro d; induction d with
  | zero =>
    intro m' hm' hd' t ht_mem
    have hm'_eq : m' = k := by omega
    subst m'
    rw [Nat.add_sub_cancel_left]
    rcases eq_or_lt_of_le hkK with rfl | hkK_lt
    · rw [sub_self]
      have harg : 0 ≤ 2 * Real.log (a / t) := by
        have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_mem.1
        have := Real.log_nonneg ((one_le_div ht0).mpr ht_mem.2)
        linarith
      exact mul_nonneg hδ_pos.le (poissonTailFun_nonneg 1 harg)
    · rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
      · rw [memTruncValue_eq_of_ge le_rfl hkK le_rfl, sub_self, div_self ha0.ne', Real.log_one,
          mul_zero, poissonTailFun_zero_arg le_rfl, mul_zero]
      · have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_mem.1
        rw [memTruncValue_eq_memTruncBoundaryVal k ht_lt, memTruncValue_eq_integral hkK_lt ht_lt]
        have hk_l : ContinuousOn
            (fun s ↦ memTruncValue K (k + 1) s * ((k : ℝ) * s * t + 2 * t ^ 2) /
              (s ^ 3 * ((k : ℝ) + 1))) (Ioi 0) :=
          fun s hs ↦ ((continuousOn_memTruncValue K (k + 1) s hs).mul
            ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (k : ℝ) * s * t + 2 * t ^ 2) (Ioi 0))
              s hs)).div
            ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((k : ℝ) + 1)) (Ioi 0)) s hs)
            (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))
        have hk_r : ContinuousOn
            (fun s ↦ a * ((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1))) (Ioi 0) :=
          fun s hs ↦ by
            have hden : s ^ 3 * ((k : ℝ) + 1) ≠ 0 :=
              mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity)
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
        have hle_int : (∫ s in t..a, memTruncValue K (k + 1) s * ((k : ℝ) * s * t + 2 * t ^ 2) /
              (s ^ 3 * ((k : ℝ) + 1))) ≤
            ∫ s in t..a, a * ((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1)) := by
          refine integral_mono_on ht_lt.le (intble_Ioi hk_l ht0 ha0)
            (intble_Ioi hk_r ht0 ha0) fun s hs ↦ ?_
          have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
          have hv : memTruncValue K (k + 1) s ≤ Real.exp (-1) :=
            memTruncValue_le_exp_neg_one_of_pos K (k + 1) hs0
          have hva : memTruncValue K (k + 1) s ≤ a :=
            le_trans hv (exp_neg_one_lt_asympThreshold (Nat.le_add_left 1 k)).le
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hva (by positivity))
            (by positivity)
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hd1 : ∀ s ∈ uIcc t a, HasDerivAt
            (fun x : ℝ ↦ (-(k : ℝ) * t / x - t ^ 2 / x ^ 2) / ((k : ℝ) + 1))
            (((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1))) s := by
          intro s hs; rw [uIcc_of_le ht_lt.le] at hs
          have hs0 : s ≠ 0 := (lt_of_lt_of_le ht0 hs.1).ne'
          have hdA : HasDerivAt (fun x : ℝ ↦ -(k : ℝ) * t / x) ((k : ℝ) * t / s ^ 2) s := by
            convert (hasDerivAt_inv hs0).const_mul (-(k : ℝ) * t) using 1 <;> [ext x; skip] <;> ring
          have hdB : HasDerivAt (fun x : ℝ ↦ t ^ 2 / x ^ 2) (-2 * t ^ 2 / s ^ 3) s := by
            convert ((hasDerivAt_inv hs0).pow 2).const_mul (t ^ 2) using 1
            · ext x; simp only [Pi.pow_apply]; ring
            · norm_num; field_simp [hs0]
          convert (hdA.sub hdB).div_const ((k : ℝ) + 1) using 1; field_simp [hs0, hk1_ne]; ring
        have hker_s : IntervalIntegrable
            (fun s ↦ ((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1))) volume t a :=
          intble_Ioi (fun s hs ↦ by
            have hden : s ^ 3 * ((k : ℝ) + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hs.ne') hk1_ne
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))) ht0 ha0
        have hid1 : (∫ s in t..a, a * ((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1))) =
            a * (1 - ((k : ℝ) * (t / a) + (t / a) ^ 2) / ((k : ℝ) + 1)) := by
          have hpull : (∫ s in t..a, a * ((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1))) =
              a * ∫ s in t..a, ((k : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((k : ℝ) + 1)) := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
          rw [hpull, integral_eq_sub_of_hasDerivAt hd1 hker_s]
          field_simp [ht0.ne', ha0.ne', hk1_ne]; ring
        have hd2 : ∀ s ∈ uIcc a 1, HasDerivAt
            (fun x : ℝ ↦ ((k : ℝ) * t * Real.log x - t ^ 2 / x) / ((k : ℝ) + 1))
            (((k : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((k : ℝ) + 1))) s := by
          intro s hs; rw [uIcc_of_le ha1.le] at hs
          have hs0 : s ≠ 0 := (lt_of_lt_of_le ha0 hs.1).ne'
          have hdB : HasDerivAt (fun x : ℝ ↦ t ^ 2 / x) (-t ^ 2 / s ^ 2) s := by
            convert (hasDerivAt_inv hs0).const_mul (t ^ 2) using 1 <;> [ext x; skip] <;> ring
          convert (((Real.hasDerivAt_log hs0).const_mul ((k : ℝ) * t)).sub hdB).div_const
            ((k : ℝ) + 1) using 1; field_simp [hs0, hk1_ne]; ring
        have hker_t : IntervalIntegrable
            (fun s ↦ ((k : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((k : ℝ) + 1))) volume a 1 :=
          intble_Ioi (fun s hs ↦ by
            have hden : s ^ 2 * ((k : ℝ) + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs.ne') hk1_ne
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)))
            ha0 zero_lt_one
        have hid2 : (∫ s in a..1, ((k : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((k : ℝ) + 1))) =
            ((k : ℝ) * (t / a) * asympZ a + (t / a) ^ 2 * asympY a) / ((k : ℝ) + 1) := by
          rw [integral_eq_sub_of_hasDerivAt hd2 hker_t, Real.log_one, asympZ_apply, asympY_apply]
          field_simp [ha0.ne', hk1_ne]; ring
        have hpois1 : poissonTailFun 1 (2 * Real.log (a / t)) = 1 - (t / a) ^ 2 := by
          rw [poissonTailFun_one]
          have hlog : Real.exp (-(2 * Real.log (a / t))) = (t / a) ^ 2 := by
            rw [show -(2 * Real.log (a / t)) = Real.log ((t / a) ^ 2) by
              rw [Real.log_pow, Real.log_div ha0.ne' ht0.ne', Real.log_div ht0.ne' ha0.ne']; ring,
              Real.exp_log (sq_pos_of_pos (div_pos ht0 ha0))]
          rw [hlog]
        have hza : asympZ a ≤ a := by
          have hneg := neg_log_asympThreshold (m := k + 1) (Nat.le_add_left 1 k)
          push_cast at hneg
          have hlt_one : -Real.log a < 1 := by
            rw [hneg, div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
          rw [asympZ_apply]; nlinarith
        have hbv : memTruncBoundaryVal k = ((k : ℝ) * asympZ a + asympY a) / ((k : ℝ) + 1) := by
          rw [← asympApproxW_at_asympThreshold_succ, asympApproxW_def]
        have hrem_nn : 0 ≤ (k : ℝ) * (t / a) * (1 - t / a) * (a - asympZ a) / ((k : ℝ) + 1) := by
          have hu0 : 0 ≤ t / a := div_nonneg ht0.le ha0.le
          have hu1 : 0 ≤ 1 - t / a := sub_nonneg.mpr ((div_le_one ha0).mpr ht_lt.le)
          have hza_nn : 0 ≤ a - asympZ a := sub_nonneg.mpr hza
          positivity
        have hid_exact : a * (1 - ((k : ℝ) * (t / a) + (t / a) ^ 2) / ((k : ℝ) + 1)) +
              ((k : ℝ) * (t / a) * asympZ a + (t / a) ^ 2 * asympY a) / ((k : ℝ) + 1) -
              ((k : ℝ) * asympZ a + asympY a) / ((k : ℝ) + 1) =
            (a - ((k : ℝ) * asympZ a + asympY a) / ((k : ℝ) + 1)) * (1 - (t / a) ^ 2) -
              (k : ℝ) * (t / a) * (1 - t / a) * (a - asympZ a) / ((k : ℝ) + 1) := by
          field_simp [hk1_ne]; ring
        rw [hid1] at hle_int
        rw [hid2, hpois1]
        change _ ≤ (a - memTruncBoundaryVal k) * (1 - (t / a) ^ 2)
        rw [hbv]
        linarith
  | succ d ih =>
    intro m hm hd t ht_mem
    rcases eq_or_lt_of_le hm with rfl | hmk_lt
    · exact ih m le_rfl (by omega) ht_mem
    · have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_mem.1
      have ha_m1 : a < asympThreshold (m + 1) :=
        lt_of_le_of_lt
          (asympThreshold_anti_m (Nat.le_add_left 1 (m + 1)) (Nat.succ_le_succ hmk_lt))
          (asympThreshold_succ_lt (Nat.le_add_left 1 m))
      have htm : t < asympThreshold (m + 1) := lt_of_le_of_lt ht_mem.2 ha_m1
      have hm_lt_K : m < K := lt_of_lt_of_le hmk_lt hkK
      rw [memTruncValue_eq_integral hmk_lt htm, memTruncValue_eq_integral hm_lt_K htm]
      have htail_cancel :
          (∫ s in t..(asympThreshold (m + 1)),
            memTruncValue K (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
              (s ^ 3 * ((m : ℝ) + 1))) +
          (∫ s in (asympThreshold (m + 1))..1,
            ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) -
          ((∫ s in t..(asympThreshold (m + 1)),
            memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
              (s ^ 3 * ((m : ℝ) + 1))) +
          (∫ s in (asympThreshold (m + 1))..1,
            ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1)))) =
          (∫ s in t..(asympThreshold (m + 1)),
            (memTruncValue K (m + 1) s - memTruncValue k (m + 1) s) *
              ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) := by
        have hcK : ContinuousOn (fun s ↦ memTruncValue K (m + 1) s *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) (Ioi 0) :=
          fun s hs ↦ ((continuousOn_memTruncValue K (m + 1) s hs).mul
            ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0))
              s hs)).div
            ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0)) s hs)
            (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))
        have hck : ContinuousOn (fun s ↦ memTruncValue k (m + 1) s *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) (Ioi 0) :=
          fun s hs ↦ ((continuousOn_memTruncValue k (m + 1) s hs).mul
            ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0))
              s hs)).div
            ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0)) s hs)
            (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))
        have hbm1 := asympThreshold_pos (Nat.le_add_left 1 m)
        rw [show (∫ s in t..(asympThreshold (m + 1)), memTruncValue K (m + 1) s *
              ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) + _ -
              ((∫ s in t..(asympThreshold (m + 1)), memTruncValue k (m + 1) s *
                ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) + _) =
            (∫ s in t..(asympThreshold (m + 1)), memTruncValue K (m + 1) s *
              ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) -
            (∫ s in t..(asympThreshold (m + 1)), memTruncValue k (m + 1) s *
              ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) by ring,
          ← integral_sub (intble_Ioi hcK ht0 hbm1) (intble_Ioi hck ht0 hbm1)]
        congr 1; ext s; ring
      rw [htail_cancel]
      have hdiff_cont : ContinuousOn (fun s ↦ (memTruncValue K (m + 1) s -
          memTruncValue k (m + 1) s) * ((m : ℝ) * s * t + 2 * t ^ 2) /
          (s ^ 3 * ((m : ℝ) + 1))) (Ioi 0) := fun s hs ↦
        (((continuousOn_memTruncValue K (m + 1) s hs).sub
          (continuousOn_memTruncValue k (m + 1) s hs)).mul
          ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0))
            s hs)).div
          ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0)) s hs)
          (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))
      have hbm1 := asympThreshold_pos (Nat.le_add_left 1 m)
      rw [← integral_add_adjacent_intervals (intble_Ioi hdiff_cont ht0 ha0)
        (intble_Ioi hdiff_cont ha0 hbm1)]
      have hzero_top : (∫ s in a..(asympThreshold (m + 1)),
          (memTruncValue K (m + 1) s - memTruncValue k (m + 1) s) *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) = 0 := by
        calc (∫ s in a..(asympThreshold (m + 1)),
              (memTruncValue K (m + 1) s - memTruncValue k (m + 1) s) *
                ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1)))
            = ∫ _s in a..(asympThreshold (m + 1)), (0 : ℝ) := by
              apply integral_congr; rw [uIcc_of_le ha_m1.le]; intro s hs; dsimp only
              rw [← memTruncValue_eq_of_ge hmk_lt hkK hs.1]; ring
          _ = 0 := integral_zero
      rw [hzero_top, add_zero]
      have hc_rhs : ContinuousOn (fun s ↦ δ * poissonTailFun (k + 1 - (m + 1))
          (2 * Real.log (a / s)) * ((m : ℝ) * s * t + 2 * t ^ 2) /
          (s ^ 3 * ((m : ℝ) + 1))) (Ioi 0) := fun s hs ↦
        ((continuousOn_const.mul (continuousOn_poissonTailArg (k + 1 - (m + 1)) ha0) s hs).mul
          ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0))
            s hs)).div
          ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0)) s hs)
          (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))
      have hmono : (∫ s in t..a, (memTruncValue K (m + 1) s - memTruncValue k (m + 1) s) *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) ≤
          ∫ s in t..a, δ * poissonTailFun (k + 1 - (m + 1)) (2 * Real.log (a / s)) *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1)) := by
        refine integral_mono_on ht_mem.2 (intble_Ioi hdiff_cont ht0 ha0)
          (intble_Ioi hc_rhs ht0 ha0) fun s hs ↦ ?_
        have hih := ih (m + 1) (by omega) (by omega) ⟨le_trans ht_mem.1 hs.1, hs.2⟩
        have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hih (by positivity))
          (by positivity)
      have hpull : (∫ s in t..a, δ * poissonTailFun (k + 1 - (m + 1)) (2 * Real.log (a / s)) *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) =
          δ * ∫ s in t..a, poissonTailFun (k + 1 - (m + 1)) (2 * Real.log (a / s)) *
            ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1)) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
      rw [hpull] at hmono
      have hk_step := integral_memTruncStep_poissonTailFun_le m (k + 1 - (m + 1)) ht0 ht_mem.2
      rw [show k + 1 - (m + 1) + 1 = k + 1 - m by omega] at hk_step
      exact le_trans hmono (mul_le_mul_of_nonneg_left hk_step hδ_pos.le)

/-- Finite-capacity truncation error bound at `t = e^{-1}`: for all `k ≤ K`,
`memTruncPostPre K (e^{-1}) - memTruncPostPre k (e^{-1}) ≤ memTruncErrorBound k`. -/
theorem memTruncPostPre_sub_le_memTruncErrorBound {K k : ℕ} (hkK : k ≤ K) :
    memTruncPostPre K (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) ≤
      memTruncErrorBound k := by
  set a := asympThreshold (k + 1)
  set δ := a - memTruncBoundaryVal k
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 k)
  have hexp_lt_a : Real.exp (-1) < a := exp_neg_one_lt_asympThreshold (Nat.le_add_left 1 k)
  have hδ_pos : 0 < δ := by
    change 0 < a - memTruncBoundaryVal k
    rw [asympThreshold_sub_memTruncBoundaryVal]; positivity
  rw [memTruncPostPre_def, memTruncPostPre_def]
  have hc_val : ∀ j : ℕ, ContinuousOn (fun s ↦ Real.exp (-1) * memTruncValue j 0 s / s ^ 2)
      (Ioi 0) := fun j s hs ↦
    (continuousOn_const.mul (continuousOn_memTruncValue j 0) s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  have hc_diff : ContinuousOn (fun s ↦ (Real.exp (-1) / s ^ 2) *
      (memTruncValue K 0 s - memTruncValue k 0 s)) (Ioi 0) := fun s hs ↦
    ((continuousWithinAt_const.div ((continuous_pow 2).continuousWithinAt)
      (pow_ne_zero 2 hs.ne')).mul
      ((continuousOn_memTruncValue K 0 s hs).sub (continuousOn_memTruncValue k 0 s hs)))
  have hsub : (∫ s in (Real.exp (-1))..1, Real.exp (-1) * memTruncValue K 0 s / s ^ 2) -
        (∫ s in (Real.exp (-1))..1, Real.exp (-1) * memTruncValue k 0 s / s ^ 2) =
      ∫ s in (Real.exp (-1))..1,
        (Real.exp (-1) / s ^ 2) * (memTruncValue K 0 s - memTruncValue k 0 s) := by
    rw [← integral_sub (intble_Ioi (hc_val K) hexp0 zero_lt_one)
      (intble_Ioi (hc_val k) hexp0 zero_lt_one)]
    congr 1; ext s; ring
  rw [hsub, ← integral_add_adjacent_intervals (intble_Ioi hc_diff hexp0 ha0)
    (intble_Ioi hc_diff ha0 zero_lt_one)]
  have hzero : (∫ s in a..1, (Real.exp (-1) / s ^ 2) *
      (memTruncValue K 0 s - memTruncValue k 0 s)) = 0 := by
    calc (∫ s in a..1, (Real.exp (-1) / s ^ 2) *
          (memTruncValue K 0 s - memTruncValue k 0 s))
        = ∫ _s in a..1, (0 : ℝ) := by
          apply integral_congr; rw [uIcc_of_le (asympThreshold_lt_one (Nat.le_add_left 1 k)).le]
          intro s hs; dsimp only
          rw [← memTruncValue_eq_of_ge (Nat.zero_le k) hkK hs.1]; ring
      _ = 0 := integral_zero
  rw [hzero, add_zero]
  have hc_rhs : ContinuousOn (fun s ↦ δ * ((Real.exp (-1) / s ^ 2) *
      poissonTailFun (k + 1) (2 * Real.log (a / s)))) (Ioi 0) := fun s hs ↦
    continuousWithinAt_const.mul ((continuousWithinAt_const.div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')).mul
      (continuousOn_poissonTailArg (k + 1) ha0 s hs))
  have hmono : (∫ s in (Real.exp (-1))..a, (Real.exp (-1) / s ^ 2) *
        (memTruncValue K 0 s - memTruncValue k 0 s)) ≤
      ∫ s in (Real.exp (-1))..a, δ * ((Real.exp (-1) / s ^ 2) *
        poissonTailFun (k + 1) (2 * Real.log (a / s))) := by
    refine integral_mono_on hexp_lt_a.le (intble_Ioi hc_diff hexp0 ha0)
      (intble_Ioi hc_rhs hexp0 ha0) fun s hs ↦ ?_
    have hval := memTruncValue_sub_le_poissonTail K k 0 (Nat.zero_le k) hkK hs
    rw [Nat.sub_zero] at hval
    have hmul := mul_le_mul_of_nonneg_left hval (by positivity : (0 : ℝ) ≤ Real.exp (-1) / s ^ 2)
    linarith
  have hpull : (∫ s in (Real.exp (-1))..a, δ * ((Real.exp (-1) / s ^ 2) *
        poissonTailFun (k + 1) (2 * Real.log (a / s)))) =
      δ * ∫ s in (Real.exp (-1))..a, (Real.exp (-1) / s ^ 2) *
        poissonTailFun (k + 1) (2 * Real.log (a / s)) :=
    intervalIntegral.integral_const_mul _ _
  rw [hpull] at hmono
  have hk1 := integral_rank1_poissonTailFun_le (k + 1) hexp0 hexp_lt_a.le
  have harg : 2 * Real.log (a / Real.exp (-1)) = poissonParam k := by
    rw [Real.log_div ha0.ne' hexp0.ne', Real.log_exp, poissonParam_def]; ring
  rw [harg, poissonTailFun_succ_succ_poissonParam] at hk1
  have hfin := le_trans hmono (mul_le_mul_of_nonneg_left hk1 hδ_pos.le)
  have hmem : memTruncErrorBound k = δ * poissonTailBound k := by
    rw [memTruncErrorBound_eq, show δ = a - memTruncBoundaryVal k from rfl,
      asympThreshold_sub_memTruncBoundaryVal]
  linarith

/-- Finite-capacity initial-threshold gap bound: for all `k ≤ K`,
`memTruncT0 K - memTruncT0 k ≤ memTruncPostPre K (e^{-1}) - memTruncPostPre k (e^{-1})`. -/
theorem memTruncT0_sub_le_memTruncPostPre_sub {K k : ℕ} (hkK : k ≤ K) :
    memTruncT0 K - memTruncT0 k ≤
      memTruncPostPre K (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) := by
  induction hkK with
  | refl => simp
  | @step j hkj ih => linarith [memTruncT0_succ_sub_le j]

/-- Equation (`bound3`) (`sec_inc.tex`, line 1523):
`0 < asympInfPostPre (e^{-1}) - memTruncPostPre k (e^{-1}) ≤ memTruncErrorBound k`. -/
theorem memTruncErrorBound_bound3 (k : ℕ) :
    0 < asympInfPostPre (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) ∧
      asympInfPostPre (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) ≤
        memTruncErrorBound k := by
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1 : Real.exp (-1) ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
  have hmono := memTruncPostPre_mono_k hexp0 hexp1
  have hbdd : BddAbove (range (fun j ↦ memTruncPostPre j (Real.exp (-1)))) :=
    ⟨Real.exp (-1), by rintro _ ⟨j, rfl⟩; exact (memTruncPostPre_exp_neg_one_lt j).le⟩
  have hlt : memTruncPostPre k (Real.exp (-1)) < asympInfPostPre (Real.exp (-1)) :=
    lt_of_lt_of_le (memTruncPostPre_lt_succ_of_lt k hexp0
      (exp_neg_one_lt_asympThreshold (Nat.le_add_left 1 k))) (le_ciSup hbdd (k + 1))
  refine ⟨sub_pos.mpr hlt, ?_⟩
  have hle : asympInfPostPre (Real.exp (-1)) ≤
      memTruncPostPre k (Real.exp (-1)) + memTruncErrorBound k := by
    rw [asympInfPostPre_def]
    refine ciSup_le fun K ↦ ?_
    by_cases hkK : k ≤ K
    · linarith [memTruncPostPre_sub_le_memTruncErrorBound hkK]
    · have hleK : memTruncPostPre K (Real.exp (-1)) ≤ memTruncPostPre k (Real.exp (-1)) :=
        hmono (not_le.mp hkK).le
      linarith [memTruncErrorBound_pos k]
  linarith

/-- Equation (`bound5`) (`sec_inc.tex`, line 1542):
`0 < asympInfT0 - memTruncT0 k ≤ asympInfPostPre (e^{-1}) - memTruncPostPre k (e^{-1}) ≤
  memTruncErrorBound k`. -/
theorem memTruncErrorBound_bound5 (k : ℕ) :
    0 < asympInfT0 - memTruncT0 k ∧
      asympInfT0 - memTruncT0 k ≤
        asympInfPostPre (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) ∧
      asympInfPostPre (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) ≤
        memTruncErrorBound k := by
  obtain ⟨hb3_lo, hb3_hi⟩ := memTruncErrorBound_bound3 k
  have hbdd_t0 : BddAbove (range memTruncT0) :=
    ⟨upperT0, by rintro _ ⟨j, rfl⟩; exact memTruncT0_le_upperT0 j⟩
  have hbdd_pp : BddAbove (range (fun j ↦ memTruncPostPre j (Real.exp (-1)))) :=
    ⟨Real.exp (-1), by rintro _ ⟨j, rfl⟩; exact (memTruncPostPre_exp_neg_one_lt j).le⟩
  have hlt : memTruncT0 k < asympInfT0 :=
    lt_of_lt_of_le (memTruncT0_lt_succ k) (le_ciSup hbdd_t0 (k + 1))
  have hle_t0 : asympInfT0 ≤
      memTruncT0 k + (asympInfPostPre (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1))) := by
    rw [asympInfT0_def]
    refine ciSup_le fun K ↦ ?_
    by_cases hkK : k ≤ K
    · have hgap := memTruncT0_sub_le_memTruncPostPre_sub hkK
      have hsup : memTruncPostPre K (Real.exp (-1)) ≤ asympInfPostPre (Real.exp (-1)) :=
        le_ciSup hbdd_pp K
      linarith
    · have hleK := memTruncT0_strictMono.monotone (not_le.mp hkK).le
      linarith
  exact ⟨sub_pos.mpr hlt, by linarith, hb3_hi⟩

/-- Pre-value form of Equation (`bound5`):
`0 < asympInfPreValue 0 - memTruncPreValue k 0 ≤
  asympInfPreValue (e^{-1}) - memTruncPreValue k (e^{-1}) ≤ memTruncErrorBound k`. -/
theorem memTruncErrorBound_bound5_preValue (k : ℕ) :
    0 < asympInfPreValue 0 - memTruncPreValue k 0 ∧
      asympInfPreValue 0 - memTruncPreValue k 0 ≤
        asympInfPreValue (Real.exp (-1)) - memTruncPreValue k (Real.exp (-1)) ∧
      asympInfPreValue (Real.exp (-1)) - memTruncPreValue k (Real.exp (-1)) ≤
        memTruncErrorBound k := by
  have hk_pp : memTruncPreValue k (Real.exp (-1)) = memTruncPostPre k (Real.exp (-1)) := by
    rw [memTruncPreValue_def]; simp [not_lt.mpr (memTruncT0_lt_exp_neg_one k).le]
  rw [asympInfPreValue_zero, memTruncPreValue_zero, asympInfPreValue_exp_neg_one, hk_pp]
  exact memTruncErrorBound_bound5 k

end Papers.arxiv_2409_04153
