module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16787.SwitchingFloquet

import PaperLib.Analysis.ODE.Floquet
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Section 2.3 Eq. (10): Commuting Matrix Exponential Formula and Counterexample

Formalization of Section 2.3 Eq. (10) and
Eqs. (11)--(12) of
`manuscript_final.tex` (`arXiv:2406.16787v3`).

## Main declarations

* `switchingMonodromy_eq_exp_sum_of_commute`, `monodromySwitchMatrix_eq_exp_sum_of_commute`,
  `dysonSeriesLeft_eq_exp_integral_of_commute`, `integral_switchingMatrix_eq_sum`: sharp
  commuting-generator identities justifying Eq. (10) and Eqs. (11)--(12) when all instantaneous
  matrices pairwise commute.
* `eq10_noncommuting_counterexample`, `eq10_noncommuting_trajectory_counterexample`: explicit
  `2 × 2` symmetric nonnegative switching counterexample with irreducible time-averaged adjacency
  refuting the unconditioned formula
  $\mathbf{x}(T) = \exp(\int_0^T \mathbf{M}(t)\,dt)\,\mathbf{x}(0)$ in Eq. (10) for every
  $\beta > 0$ and $\mu \in \mathbb{R}$.

## Formalization notes

See `Papers/arxiv_2406_16787/README.md` (`## Formalization Notes`) for the compiled-source
Eq. (10) non-commuting matrix exponential discrepancy.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2406_16787

/-! ### 1. Section 2.3 Eq. (10): Commuting Identity and Non-Commuting Counterexample -/

section EqTenCommutingAndCounterexamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Switching Eq. (10) under pairwise commutativity.** -/
theorem switchingMonodromy_eq_exp_sum_of_commute {k : ℕ} (M : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (hcomm : ∀ a b : Fin k, Commute (M a) (M b)) :
    switchingMonodromy M tau = NormedSpace.exp (∑ l : Fin k, tau l • M l) := by
  have hind : ∀ m : ℕ, stagePrefixProd M tau m =
      NormedSpace.exp (∑ l : Fin k, if l.val < m then tau l • M l else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m < k
      · let l₀ : Fin k := ⟨m, hm⟩
        rw [show m + 1 = l₀.val + 1 from rfl, stagePrefixProd_succ, ih]
        have hcomm_sum : Commute (tau l₀ • M l₀)
            (∑ l : Fin k, if l.val < m then tau l • M l else 0) :=
          Commute.sum_right _ _ _ fun l _ ↦ by
            split_ifs
            · exact ((hcomm l₀ l).smul_left _).smul_right _
            · exact Commute.zero_right _
        rw [← Matrix.exp_add_of_commute _ _ hcomm_sum]
        congr 1
        have hsplit : ∀ l : Fin k,
            (if l.val < m + 1 then tau l • M l else 0) =
              (if l = l₀ then tau l • M l else 0) +
                (if l.val < m then tau l • M l else 0) := fun l ↦ by
          by_cases hl : l = l₀
          · subst hl; simp [l₀]
          · have : l.val ≠ m := fun h ↦ hl (Fin.ext h)
            simp [hl, show l.val < m + 1 ↔ l.val < m by omega]
        rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]; simp
      · rw [stagePrefixProd_succ_of_le M tau (Nat.le_of_not_lt hm), ih]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h1 : l.val < m := l.isLt.trans_le (Nat.le_of_not_lt hm)
        simp [h1, Nat.lt_succ_of_lt h1]
  rw [← stagePrefixProd_eq_switchingMonodromy, hind k]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]

/-- **SIS Eqs. (10)--(12) under pairwise commuting stage adjacency matrices.** -/
theorem monodromySwitchMatrix_eq_exp_sum_of_commute {k : ℕ} (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (beta mu : ℝ) (hcomm : ∀ a b : Fin k, Commute (A a) (A b)) :
    monodromySwitchMatrix A tau beta mu =
        NormedSpace.exp (beta • (∑ l : Fin k, tau l • A l) -
          (mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ)) ∧
      monodromySwitchMatrix A tau beta mu =
        Real.exp (-(mu * switchingPeriod tau)) •
          NormedSpace.exp (beta • ∑ l : Fin k, tau l • A l) ∧
      (switchingPeriod tau ≠ 0 →
        monodromySwitchMatrix A tau beta mu =
          NormedSpace.exp
            (switchingPeriod tau • staticLinMatrix (timeAvgAdj A tau) beta mu)) := by
  have hcomm_M : ∀ a b : Fin k,
      Commute (staticLinMatrix (A a) beta mu) (staticLinMatrix (A b) beta mu) := fun a b ↦ by
    rw [staticLinMatrix_def, staticLinMatrix_def]
    exact (((hcomm a b).smul_left beta).smul_right beta).sub_left
      ((Commute.one_left _).smul_left _) |>.sub_right ((Commute.one_right _).smul_right _)
  have hsum : (∑ l : Fin k, tau l • staticLinMatrix (A l) beta mu) =
      beta • (∑ l : Fin k, tau l • A l) - (mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ) := by
    simp only [staticLinMatrix_def, smul_sub, Finset.sum_sub_distrib, smul_smul,
      ← Finset.sum_smul, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (tau l) beta]
    · rw [Finset.sum_congr rfl fun l _ ↦ mul_comm (tau l) mu, ← Finset.mul_sum,
        ← switchingPeriod_def]
  have h1 : monodromySwitchMatrix A tau beta mu =
      NormedSpace.exp (beta • (∑ l : Fin k, tau l • A l) -
        (mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ)) := by
    rw [← switchingMonodromy_staticLinMatrix_eq,
      switchingMonodromy_eq_exp_sum_of_commute _ _ hcomm_M, hsum]
  have h2 : monodromySwitchMatrix A tau beta mu =
      Real.exp (-(mu * switchingPeriod tau)) •
        NormedSpace.exp (beta • ∑ l : Fin k, tau l • A l) := by
    rw [h1, sub_eq_add_neg, ← neg_smul,
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      Matrix.exp_smul_one, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨h1, h2, fun hT ↦ ?_⟩
  rw [h1]; congr 1
  rw [staticLinMatrix_def, timeAvgAdj_def, smul_sub, smul_smul, smul_smul,
    mul_right_comm (switchingPeriod tau) beta (switchingPeriod tau)⁻¹,
    mul_inv_cancel₀ hT, one_mul, smul_smul, mul_comm (switchingPeriod tau) mu]

section CommBanach

private theorem integral_commute_banach {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {M : ℝ → B} (hM : Continuous M)
    (hcomm : ∀ r s : ℝ, Commute (M r) (M s)) (u r : ℝ) :
    Commute (∫ s in 0..u, M s) (M r) := by
  let lm : B →L[ℝ] B := ContinuousLinearMap.mul ℝ B (M r)
  let rm : B →L[ℝ] B := (ContinuousLinearMap.mul ℝ B).flip (M r)
  have hint : IntervalIntegrable M volume 0 u := hM.intervalIntegrable 0 u
  have h1 : (∫ s in 0..u, M r * M s) = M r * ∫ s in 0..u, M s := by
    simpa [lm] using lm.intervalIntegral_comp_comm hint
  have h2 : (∫ s in 0..u, M s * M r) = (∫ s in 0..u, M s) * M r := by
    simpa [rm] using rm.intervalIntegral_comp_comm hint
  change (∫ s in 0..u, M s) * M r = M r * ∫ s in 0..u, M s
  rw [← h1, ← h2]
  exact intervalIntegral.integral_congr fun s _ ↦ (hcomm s r).eq

private theorem dysonTerm_eq_banach {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {M : ℝ → B} (hM : Continuous M)
    (hcomm : ∀ r s : ℝ, Commute (M r) (M s)) (n : ℕ) (t : ℝ) :
    TauCeti.dysonTerm M n t = ((n.factorial : ℝ)⁻¹) • (∫ s in 0..t, M s) ^ n := by
  let F : ℝ → B := fun u ↦ ∫ s in 0..u, M s
  have hF_deriv (u : ℝ) : HasDerivAt F (M u) u := (hM.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hpow_deriv : ∀ m : ℕ, ∀ u : ℝ,
      HasDerivAt (fun v ↦ F v ^ (m + 1)) (((m + 1 : ℕ) : ℝ) • (F u ^ m * M u)) u := by
    intro m u
    induction m with
    | zero => simpa using hF_deriv u
    | succ m ih =>
      have hp := ih.mul (hF_deriv u)
      rw [show ((fun v ↦ F v ^ (m + 1)) * F) = fun v ↦ F v ^ (m + 2) from
        funext fun v ↦ (pow_succ (F v) (m + 1)).symm] at hp
      refine hp.congr_deriv ?_
      have h1 : (F u ^ m * M u) * F u = F u ^ (m + 1) * M u := by
        rw [mul_assoc, (integral_commute_banach hM hcomm u u).symm.eq, ← mul_assoc, ← pow_succ]
      rw [smul_mul_assoc, h1]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  induction n generalizing t with
  | zero => simp [TauCeti.dysonTerm_zero]
  | succ n ih =>
    rw [TauCeti.dysonTerm_succ]
    have hcongr : (∫ s in 0..t, TauCeti.dysonTerm M n s * M s) =
        ((n.factorial : ℝ)⁻¹) • ∫ s in 0..t, F s ^ n * M s := by
      rw [show (fun s ↦ TauCeti.dysonTerm M n s * M s) =
          fun s ↦ ((n.factorial : ℝ)⁻¹) • (F s ^ n * M s) from
        funext fun s ↦ by rw [ih s, smul_mul_assoc], intervalIntegral.integral_smul]
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun _ s ↦ M s) (hM.comp continuous_snd) continuous_id
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun u _ ↦ hpow_deriv n u)
      (((hF_cont.pow n).mul hM).const_smul ((n + 1 : ℕ) : ℝ) |>.intervalIntegrable 0 t)
    rw [show F 0 = 0 by simp [F], zero_pow (Nat.succ_ne_zero n), sub_zero,
      intervalIntegral.integral_smul] at hftc
    have hsc := congrArg (((n + 1 : ℕ) : ℝ)⁻¹ • ·) hftc
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul] at hsc
    rw [hcongr, hsc, smul_smul, ← mul_inv, Nat.factorial_succ]
    congr 2; push_cast; ring

private theorem dysonSeriesLeft_eq_banach {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {M : ℝ → B} (hM : Continuous M)
    (hcomm : ∀ r s : ℝ, Commute (M r) (M s)) (T : ℝ) :
    TauCeti.dysonSeriesLeft M T = NormedSpace.exp (∫ s in 0..T, M s) := by
  have hdyson_eq (t : ℝ) : TauCeti.dysonSeries M t = NormedSpace.exp (∫ s in 0..t, M s) := by
    have hsum_exp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (∫ s in 0..t, M s) ^ n)
        (NormedSpace.exp (∫ s in 0..t, M s)) := by
      simpa [NormedSpace.exp_eq_tsum ℝ, NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℝ) (∫ s in 0..t, M s)).hasSum
    exact (TauCeti.hasSum_dysonSeries hM t).unique
      (hsum_exp.congr_fun fun n ↦ dysonTerm_eq_banach hM hcomm n t)
  have hderiv : ∀ t : ℝ, HasDerivAt (TauCeti.dysonSeries M) (M t * TauCeti.dysonSeries M t) t :=
    fun t ↦ (TauCeti.hasDerivAt_dysonSeries hM t).congr_deriv
      (by rw [hdyson_eq t]; exact (integral_commute_banach hM hcomm t t).exp_left.eq)
  have heq_left := TauCeti.eq_dysonSeriesLeft_mul hM hderiv T
  rw [TauCeti.dysonSeries_zero, mul_one] at heq_left
  rw [← heq_left, hdyson_eq T]

end CommBanach

/-- **Continuous Eq. (10) under pairwise commutativity.** -/
theorem dysonSeriesLeft_eq_exp_integral_of_commute {M : ℝ → Matrix ι ι ℝ} (hM : Continuous M)
    (hcomm : ∀ r s : ℝ, Commute (M r) (M s)) (T : ℝ) :
    TauCeti.dysonSeriesLeft M T = NormedSpace.exp (∫ s in 0..T, M s) :=
  dysonSeriesLeft_eq_banach hM hcomm T

omit [DecidableEq ι] in
/-- Integral of `switchingMatrix M tau` over `[0, switchingPeriod tau]` equals `∑ l, tau l • M l`.
-/
theorem integral_switchingMatrix_eq_sum {k : ℕ} [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) :
    (∫ t in (0 : ℝ)..switchingPeriod tau, switchingMatrix M tau t) =
      ∑ l : Fin k, tau l • M l := by
  let a : ℕ → ℝ := fun m ↦ ∑ l : Fin k, if l.val < m then tau l else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hak : a k = switchingPeriod tau := by
    rw [switchingPeriod_def]; exact Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]
  have haslot : ∀ (m : ℕ) (hm : m < k),
      a m = switchingSlotStart tau ⟨m, hm⟩ ∧ a (m + 1) = a m + tau ⟨m, hm⟩ := fun m hm ↦ by
    refine ⟨Finset.sum_congr rfl fun l _ ↦ rfl, ?_⟩
    have hsplit : ∀ l : Fin k, (if l.val < m + 1 then tau l else 0) =
        (if l.val < m then tau l else 0) + (if l = ⟨m, hm⟩ then tau l else 0) := fun l ↦ by
      by_cases hl : l = ⟨m, hm⟩
      · subst hl; simp
      · have : l.val ≠ m := fun h ↦ hl (Fin.ext h)
        simp [hl, show l.val < m + 1 ↔ l.val < m by omega]
    simp only [a]
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]; simp
  have hslot_eq : ∀ (m : ℕ) (hm : m < k),
      Set.EqOn (switchingMatrix M tau) (fun _ ↦ M ⟨m, hm⟩) (Set.uIoo (a m) (a (m + 1))) := by
    intro m hm t ht
    obtain ⟨hstart, hsucc⟩ := haslot m hm
    rw [Set.uIoo_of_le (by linarith [htau ⟨m, hm⟩]), hstart, hsucc, ← hstart] at ht
    exact switchingMatrix_eq_of_Ico M htau ht.1.le ht.2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a)
    (fun m hm ↦ intervalIntegrable_const.congr_uIoo (hslot_eq m hm).symm)
  rw [ha0, hak] at hsum; rw [← hsum]
  have hterm : ∀ m (hm : m < k),
      (∫ t in a m..a (m + 1), switchingMatrix M tau t) = tau ⟨m, hm⟩ • M ⟨m, hm⟩ := fun m hm ↦ by
    rw [intervalIntegral.integral_congr_uIoo (hslot_eq m hm), intervalIntegral.integral_const,
      (haslot m hm).2, add_sub_cancel_left]
  rw [Finset.sum_congr rfl (g := fun m ↦ if hm : m < k then tau ⟨m, hm⟩ • M ⟨m, hm⟩ else 0)
    fun m hm ↦ by simp [Finset.mem_range.mp hm, hterm m (Finset.mem_range.mp hm)],
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]

private def eq10A1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def eq10A2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

private theorem exp_smul_eq10A1 (beta : ℝ) :
    NormedSpace.exp (beta • eq10A1) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then Real.exp beta else 1) := by
  have hdiag : beta • eq10A1 = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then beta else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eq10A1]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]

private theorem exp_smul_eq10A2 (beta : ℝ) :
    NormedSpace.exp (beta • eq10A2) = Real.cosh beta • 1 + Real.sinh beta • eq10A2 := by
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.cosh t • 1 + Real.sinh t • eq10A2
  have hsq : eq10A2 * eq10A2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, eq10A2]
  have hderiv : ∀ t : ℝ, HasDerivAt Y (eq10A2 * Y t) t := fun t ↦
    (((Real.hasDerivAt_cosh t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((Real.hasDerivAt_sinh t).smul_const eq10A2)).congr_deriv
      (by rw [mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hsq, add_comm])
  have heq := TauCeti.eq_dysonSeriesLeft_mul (continuous_const : Continuous (fun _ : ℝ ↦ eq10A2))
    hderiv beta
  rw [show Y 0 = 1 by simp [Y], mul_one, TauCeti.dysonSeriesLeft_const] at heq
  exact heq.symm

/-- **Section 2.3 Eq. (10) non-commuting counterexample (source discrepancy).**
For every `beta > 0` and `mu : ℝ`, there exist symmetric, entrywise nonnegative `2 × 2` matrices
with irreducible sum and positive durations refuting Eq. (10) and Eqs. (11)--(12). -/
theorem eq10_noncommuting_counterexample {beta mu : ℝ} (hbeta : 0 < beta) :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (tau : Fin 2 → ℝ),
      (∀ l, (A l).IsSymm) ∧
      (∀ l, (A l).IsEntrywiseNonneg) ∧
      (A 0 + A 1).IsIrreducible ∧
      (timeAvgAdj A tau).IsIrreducible ∧
      (∀ l, 0 < tau l) ∧
      monodromySwitchMatrix A tau beta mu ≠
        NormedSpace.exp (∫ t in (0 : ℝ)..switchingPeriod tau,
          staticLinMatrix (switchingMatrix A tau t) beta mu) ∧
      monodromySwitch A tau beta mu ≠
        NormedSpace.exp (switchingPeriod tau • staticLinMatrix (timeAvgAdj A tau) beta mu) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ if l = 0 then eq10A1 else eq10A2
  let tau : Fin 2 → ℝ := fun _ ↦ 1
  have htau : ∀ l, 0 < tau l := fun _ ↦ zero_lt_one
  have hT : switchingPeriod tau = 2 := by simp [switchingPeriod_def, tau]
  have hA0 : A 0 = eq10A1 := rfl
  have hA1 : A 1 = eq10A2 := rfl
  have hAsymm : ∀ l, (A l).IsSymm := fun l ↦ by
    fin_cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hA0, hA1, eq10A1, eq10A2]
  have hAnonneg : ∀ l, (A l).IsEntrywiseNonneg := fun l i j ↦ by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> norm_num [hA0, hA1, eq10A1, eq10A2]
  have hirr_sum : (A 0 + A 1).IsIrreducible := by
    refine Matrix.IsPrimitive.isIrreducible ⟨fun i j ↦ add_nonneg (hAnonneg 0 i j)
      (hAnonneg 1 i j), ⟨2, by norm_num, fun i j ↦ ?_⟩⟩
    rw [sq]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, eq10A1, eq10A2]
  have hirr_avg : (timeAvgAdj A tau).IsIrreducible := by
    rw [show timeAvgAdj A tau = (1 / 2 : ℝ) • (A 0 + A 1) by
      rw [timeAvgAdj_def, hT, Fin.sum_univ_two]; simp [tau]]
    refine Matrix.IsPrimitive.isIrreducible ⟨fun i j ↦
      mul_nonneg (by norm_num) (hirr_sum.nonneg i j), ⟨2, by norm_num, fun i j ↦ ?_⟩⟩
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, eq10A1, eq10A2]
  have hmono_prod : monodromySwitch A tau beta mu =
      Real.exp (-(mu * 2)) • (NormedSpace.exp (beta • eq10A2) * NormedSpace.exp (beta • eq10A1))
        := by
    rw [monodromySwitch_def, hT]; simp [List.ofFn_succ, tau, hA0, hA1]
  have hnot_symm : ¬ (monodromySwitch A tau beta mu).IsSymm := by
    intro hsymm
    have heq := hsymm.apply 0 1
    have h01 : monodromySwitch A tau beta mu 0 1 = Real.exp (-(mu * 2)) * Real.sinh beta := by
      rw [hmono_prod, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
        exp_smul_eq10A1, exp_smul_eq10A2]; simp [eq10A2]
    have h10 : monodromySwitch A tau beta mu 1 0 =
        Real.exp (-(mu * 2)) * (Real.sinh beta * Real.exp beta) := by
      rw [hmono_prod, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
        exp_smul_eq10A1, exp_smul_eq10A2]; simp [eq10A2]
    rw [h01, h10] at heq
    have hlt : Real.exp (-(mu * 2)) * Real.sinh beta <
        Real.exp (-(mu * 2)) * (Real.sinh beta * Real.exp beta) :=
      mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right (Real.sinh_pos_iff.mpr hbeta)
        (Real.one_lt_exp_iff.mpr hbeta)) (Real.exp_pos _)
    exact hlt.ne heq.symm
  have hint_eq :
      (∫ t in (0 : ℝ)..switchingPeriod tau, staticLinMatrix (switchingMatrix A tau t) beta mu) =
        switchingPeriod tau • staticLinMatrix (timeAvgAdj A tau) beta mu := by
    rw [show (fun t ↦ staticLinMatrix (switchingMatrix A tau t) beta mu) =
        switchingMatrix (fun l ↦ staticLinMatrix (A l) beta mu) tau from
      funext fun t ↦ staticLinMatrix_switchingMatrix A tau beta mu t,
      integral_switchingMatrix_eq_sum _ htau, staticLinMatrix_def, timeAvgAdj_def, hT,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [staticLinMatrix_def, tau, one_smul, smul_sub]
    ext i j; simp; ring
  have hsymm_exp :
      (NormedSpace.exp
        (switchingPeriod tau • staticLinMatrix (timeAvgAdj A tau) beta mu)).IsSymm :=
    Matrix.IsSymm.exp (by
      rw [staticLinMatrix_def]
      exact (((timeAvgAdj_isSymm hAsymm tau).smul beta).sub
        (Matrix.isSymm_one.smul mu)).smul (switchingPeriod tau))
  refine ⟨A, tau, hAsymm, hAnonneg, hirr_sum, hirr_avg, htau, ?_, fun heq ↦ ?_⟩
  · intro heq; rw [← monodromySwitchMatrix_eq_monodromySwitch, heq, hint_eq] at hnot_symm
    exact hnot_symm hsymm_exp
  · rw [heq] at hnot_symm; exact hnot_symm hsymm_exp

/-- **Section 2.3 Eq. (10) trajectory counterexample.** -/
theorem eq10_noncommuting_trajectory_counterexample {beta mu : ℝ} (hbeta : 0 < beta) :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (tau : Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ),
      (∀ l, (A l).IsSymm) ∧
      (∀ l, (A l).IsEntrywiseNonneg) ∧
      (A 0 + A 1).IsIrreducible ∧
      (∀ l, 0 < tau l) ∧
      IsTemporalLinearSISSol A tau beta mu x ∧
      x (switchingPeriod tau) ≠
        NormedSpace.exp (∫ t in (0 : ℝ)..switchingPeriod tau,
          staticLinMatrix (switchingMatrix A tau t) beta mu) *ᵥ x 0 := by
  obtain ⟨A, tau, hAsymm, hAnonneg, hirr, _, htau, hne, _⟩ :=
    eq10_noncommuting_counterexample (mu := mu) hbeta
  have hex_entry : ∃ i₀ j₀ : Fin 2,
      monodromySwitchMatrix A tau beta mu i₀ j₀ ≠
        (NormedSpace.exp (∫ t in (0 : ℝ)..switchingPeriod tau,
          staticLinMatrix (switchingMatrix A tau t) beta mu)) i₀ j₀ := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex_entry
  let x₀ : Fin 2 → ℝ := Pi.single j₀ 1
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ staticLinMatrix (A l) beta mu
  let x : ℝ → Fin 2 → ℝ := fun t ↦ switchingPropagator M tau t *ᵥ x₀
  have hsol : IsTemporalLinearSISSol A tau beta mu x := by
    rw [isTemporalLinearSISSol_iff]
    refine ⟨((continuous_switchingPropagator M htau).matrix_mulVec continuous_const).continuousOn,
      fun t _ ↦ ?_⟩
    simpa only [staticLinMatrix_switchingMatrix] using
      hasDerivWithinAt_switchingPropagator_mulVec M htau x₀ t
  have hx0 : x 0 = x₀ := by simp [x, switchingPropagator_zero M htau, Matrix.one_mulVec]
  have hxT := (isTemporalLinearSISSol_eq_switchingPropagator_mulVec A htau hsol).2.1
  refine ⟨A, tau, x, hAsymm, hAnonneg, hirr, htau, hsol, fun heq ↦ ?_⟩
  have hcoord := congrFun (hxT.symm.trans heq) i₀
  rw [hx0] at hcoord
  simp only [x₀, Matrix.mulVec_single_one] at hcoord
  exact hij hcoord

end EqTenCommutingAndCounterexamples

end Papers.arxiv_2406_16787
