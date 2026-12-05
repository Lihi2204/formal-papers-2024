module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Papers.arxiv_2409_01720.ErgodicityTheorem
import PaperLib.Probability.LevyProcess.SubordinatorFourier
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 Example Counterexamples for Knopova–Mokanu (`arXiv:2409.01720`)

Formalizes concrete, zero-`sorry`, standard-Lean-axioms counterexamples to imprecise and false
claims in the Section 5 examples of Victoria Knopova and Yana Mokanu, *On ergodic property of the
solution to a Lévy-driven SDE* (`arXiv:2409.01720`):

- `Papers.arxiv_2409_01720.example1_alpha1_nonconcave_counterexample`:
  The literal $\alpha = 1$ rate function $f(u) = C u^{3/4} \ln u$ vanishes at $u = 1$ and fails
  concavity on $[1, \infty)$ (hence is not a valid rate function).
- `Papers.arxiv_2409_01720.example1_zeta1_counterexample`:
  In Example 1 ($\alpha = 3/2, \beta = 1/2, p = 1/2, \eta = 1/4$), the exact drift factor
  $\zeta = 1$ fails at $x = !₂[r]$ for all sufficiently large $r > 0$.
- `Papers.arxiv_2409_01720.example2_phiDrift_sign_and_missing_p_counterexample`:
  In Example 2, $\phi^{drift}(x)$ is non-negative and eventually equals $2\|x\|^{p-1+\beta}$
  (refuting $- \|x\|^{p-1+\eta}$), and eq. (9) fails at the source paper's boundary constant
  $C = \frac{K^2}{2}(1 - p)$.
- `Papers.arxiv_2409_01720.example3_isotropic_empty_p_counterexample`:
  In Example 3 with symmetric isotropic unit-coordinate jumps in dimension $d \ge 2$,
  $C^{ball} = d$, making the paper's condition $p < \min(2 - C^{ball}, 1)$ vacuous.
- `Papers.arxiv_2409_01720.example3_missing_integral_factor_counterexample`:
  In Example 3 in dimension $d = 1$ with $\nu = \frac{1}{8}(\delta_1 + \delta_{-1})$, eq. (9)
  fails at the source paper's literal upper constant $C = \frac{p}{4} R^2 (2 - p - C^{ball})$.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology ENNReal

section Helpers

private noncomputable def fin1Equiv : ℝ ≃ᵐ State 1 :=
  EuclideanSpace.finOneEquivReal.symm.toHomeomorph.toMeasurableEquiv

private lemma fin1Equiv_coord0 (t : ℝ) : (fin1Equiv t) 0 = t := by
  simp [fin1Equiv, EuclideanSpace.finOneEquivReal_symm_apply]

private lemma fin1Equiv_ne_zero {t : ℝ} (ht : t ≠ 0) : fin1Equiv t ≠ 0 := fun h ↦ by
  have h0 := congr_arg (fun v : State 1 ↦ v 0) h
  rw [fin1Equiv_coord0, PiLp.zero_apply] at h0
  exact ht h0

private lemma norm_state1_eq_abs (x : State 1) : ‖x‖ = |x 0| := by
  simpa [Real.norm_eq_abs] using (EuclideanSpace.finOneEquivReal.norm_map x).symm

private lemma norm_lp2_one (a : ℝ) : ‖(!₂[a] : State 1)‖ = |a| := by
  rw [norm_state1_eq_abs]; simp

private lemma lp2_one_ne_zero {a : ℝ} (ha : a ≠ 0) : (!₂[a] : State 1) ≠ 0 := fun h ↦ by
  have h0 := congr_arg (fun v : State 1 ↦ v 0) h
  simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0
  exact ha h0

private lemma angleCos_sq_state1 {x y : State 1} (hx : x ≠ 0) (hy : y ≠ 0) :
    angleCos x y ^ 2 = 1 := by
  rw [angleCos_eq_inner_div hx hy, div_pow, mul_pow,
    show inner ℝ x y = x 0 * y 0 by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply]; simp [mul_comm],
    show ‖x‖ ^ 2 = x 0 ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one],
    show ‖y‖ ^ 2 = y 0 ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]]
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; exact h)
  have hden : x 0 ^ 2 * y 0 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0)
  rw [mul_pow, div_self hden]

private lemma angleCos_lp2_one_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    angleCos (!₂[r] : State 1) (!₂[s] : State 1) = 1 := by
  rw [angleCos_eq_inner_div (lp2_one_ne_zero hr.ne') (lp2_one_ne_zero hs.ne'),
    norm_lp2_one, norm_lp2_one, abs_of_pos hr, abs_of_pos hs,
    show inner ℝ (!₂[r] : State 1) (!₂[s] : State 1) = r * s by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply]; simp [mul_comm],
    div_self (mul_ne_zero hr.ne' hs.ne')]

private lemma angleCos_lp2_one_pos_neg {r s : ℝ} (hr : 0 < r) (hs : s < 0) :
    angleCos (!₂[r] : State 1) (!₂[s] : State 1) = -1 := by
  rw [angleCos_eq_inner_div (lp2_one_ne_zero hr.ne') (lp2_one_ne_zero hs.ne),
    norm_lp2_one, norm_lp2_one, abs_of_pos hr, abs_of_neg hs,
    show inner ℝ (!₂[r] : State 1) (!₂[s] : State 1) = r * s by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply]; simp [mul_comm],
    show r * s / (r * -s) = -1 by field_simp [hr.ne', hs.ne]]

private lemma setIntegral_dirac_of_mem {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → E) {a : α} {s : Set α} (ha : a ∈ s) :
    ∫ x in s, f x ∂Measure.dirac a = f a := by
  classical
  rw [setIntegral_dirac f a s, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

private lemma setIntegral_dirac_of_notMem {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → E) {a : α} {s : Set α} (ha : a ∉ s) :
    ∫ x in s, f x ∂Measure.dirac a = 0 := by
  classical
  rw [setIntegral_dirac f a s, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma integrableOn_dirac {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → E) (a : α) (s : Set α) :
    IntegrableOn f s (Measure.dirac a) :=
  (integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self

private lemma dirac_symm_integrableOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a b : State d) (c : ℝ≥0∞) (hc : c ≠ ∞) (f : State d → E) (S : Set (State d)) :
    IntegrableOn f S (c • (Measure.dirac a + Measure.dirac b)) := by
  rw [IntegrableOn, Measure.restrict_smul]
  exact ((integrableOn_dirac f a S).add_measure (integrableOn_dirac f b S)).smul_measure hc

private lemma dirac_pair_setIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : State d) (f : State d → E) (S : Set (State d)) :
    ∫ u in S, f u ∂(Measure.dirac a + Measure.dirac b) =
      ∫ u in S, f u ∂Measure.dirac a + ∫ u in S, f u ∂Measure.dirac b := by
  rw [Measure.restrict_add,
    integral_add_measure (integrableOn_dirac f a S) (integrableOn_dirac f b S)]

private lemma dirac_smul_pair_setIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ≥0∞) (a b : State d) (f : State d → E) (S : Set (State d)) :
    ∫ u in S, f u ∂(c • (Measure.dirac a + Measure.dirac b)) =
      c.toReal • (∫ u in S, f u ∂Measure.dirac a + ∫ u in S, f u ∂Measure.dirac b) := by
  rw [Measure.restrict_smul, integral_smul_measure, dirac_pair_setIntegral]

private lemma integrableOn_finset_sum_dirac {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (s : Finset (Fin d)) (μ : Fin d → Measure (State d))
    (hμ : ∀ i ∈ s, IntegrableOn (fun _ : State d ↦ (0 : E)) ∅ (μ i))
    {f : State d → E} {S : Set (State d)} (hf : ∀ i ∈ s, IntegrableOn f S (μ i)) :
    IntegrableOn f S (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih (fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma setIntegral_finset_sum_dirac {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset (Fin d)) (μ : Fin d → Measure (State d))
    {f : State d → E} {S : Set (State d)} (hf : ∀ i ∈ s, IntegrableOn f S (μ i)) :
    ∫ u in S, f u ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ u in S, f u ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
      integral_add_measure (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    exact integrableOn_finset_sum_dirac s μ (fun _ _ ↦ by simp [IntegrableOn])
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cobounded_state_neBot {d : ℕ} (hd : 0 < d) :
    (cobounded (State d)).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hev : ∀ᶠ x : State d in cobounded (State d), False := by simp [hbot]
  rcases (Metric.isCobounded_iff_closedBall_compl_subset (0 : State d)).mp hev with ⟨R, hR⟩
  let e : State d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let x : State d := (max R 0 + 1) • e
  have hx : R < ‖x‖ := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  exact hR (by simpa [Metric.mem_closedBall, dist_zero_right] using not_le.mpr hx)

private lemma radialLyapunov_state1_taylor_ge {p r s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs : s ≠ 0) (hr : 1 < r - |s|) :
    let V := radialLyapunov (smoothFlatRadialBase 1) p
    (p * (p - 1) / 2) * s ^ 2 * (r - |s|) ^ (p - 2) ≤
      V ((!₂[r] : State 1) + (!₂[s] : State 1)) - V (!₂[r] : State 1) -
        fderiv ℝ V (!₂[r] : State 1) (!₂[s] : State 1) := by
  intro V
  have hφ := isSmoothRadialLyapunovBase_smoothFlatRadialBase 1
  have hrs_pos : 0 < r - |s| := lt_trans zero_lt_one hr
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 1 < ‖(!₂[r] : State 1) + θ • (!₂[s] : State 1)‖ := by
    intro θ hθ
    have heq : (!₂[r] : State 1) + θ • (!₂[s] : State 1) = !₂[r + θ * s] := by
      ext i; fin_cases i; simp
    have hge : r - |s| ≤ r + θ * s := by
      have h1 : θ * s ≥ -(θ * |s|) := by
        have := neg_le_abs s
        nlinarith [hθ.1]
      have h2 : θ * |s| ≤ |s| := mul_le_of_le_one_left (abs_nonneg s) hθ.2
      linarith
    rw [heq, norm_lp2_one, abs_of_pos (lt_of_lt_of_le hrs_pos hge)]
    exact lt_of_lt_of_le hr hge
  rw [radialLyapunov_taylor_remainder hφ p hseg, norm_lp2_one, sq_abs]
  have hint_const : IntervalIntegrable
      (fun θ : ℝ ↦ (1 - θ) * (r - |s|) ^ (p - 2) * (p - 1)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const |>.mul
      continuous_const).intervalIntegrable 0 1
  have hint_main : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) *
      ‖(!₂[r] : State 1) + θ • (!₂[s] : State 1)‖ ^ (p - 2) *
        (1 + (p - 2) * angleCos ((!₂[r] : State 1) + θ • (!₂[s] : State 1)) (!₂[s]) ^ 2))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun θ hθ ↦ ?_
    have hz1 := hseg θ hθ
    have hz0 : (!₂[r] : State 1) + θ • (!₂[s] : State 1) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hcos : angleCos ((!₂[r] : State 1) + θ • (!₂[s] : State 1)) (!₂[s]) ^ 2 = 1 :=
      angleCos_sq_state1 hz0 (lp2_one_ne_zero hs)
    have heq_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * ‖(!₂[r] : State 1) + t • (!₂[s] : State 1)‖ ^ (p - 2) *
          (1 + (p - 2) * angleCos ((!₂[r] : State 1) + t • (!₂[s] : State 1)) (!₂[s]) ^ 2) =
        (1 - t) * ‖(!₂[r] : State 1) + t • (!₂[s] : State 1)‖ ^ (p - 2) * (p - 1) := by
      intro t ht
      have htz0 : (!₂[r] : State 1) + t • (!₂[s] : State 1) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [hseg t ht])
      rw [angleCos_sq_state1 htz0 (lp2_one_ne_zero hs)]; ring_nf
    refine ContinuousOn.continuousWithinAt ?_ hθ
    refine ContinuousOn.congr ?_ heq_on
    refine ((continuousOn_const.sub continuousOn_id).mul ?_).mul continuousOn_const
    exact (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn.rpow_const
      fun t ht ↦ Or.inl (ne_of_gt (lt_trans zero_lt_one (by
        dsimp only [Pi.add_apply, Pi.smul_apply, id_eq]; exact hseg t ht)))
  have hint_le : ∫ θ in (0 : ℝ)..1, (1 - θ) * (r - |s|) ^ (p - 2) * (p - 1) ≤
      ∫ θ in (0 : ℝ)..1, (1 - θ) * ‖(!₂[r] : State 1) + θ • (!₂[s] : State 1)‖ ^ (p - 2) *
        (1 + (p - 2) * angleCos ((!₂[r] : State 1) + θ • (!₂[s] : State 1)) (!₂[s]) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_const hint_main fun θ hθ ↦ ?_
    have hz1 := hseg θ hθ
    have hz0 : (!₂[r] : State 1) + θ • (!₂[s] : State 1) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [angleCos_sq_state1 hz0 (lp2_one_ne_zero hs),
      show 1 + (p - 2) * 1 = p - 1 by ring]
    have heq : (!₂[r] : State 1) + θ • (!₂[s] : State 1) = !₂[r + θ * s] := by
      ext i; fin_cases i; simp
    have hnorm_ge : r - |s| ≤ ‖(!₂[r] : State 1) + θ • (!₂[s] : State 1)‖ := by
      have h1 : θ * s ≥ -(θ * |s|) := by
        have := neg_le_abs s
        nlinarith [hθ.1]
      have h2 : θ * |s| ≤ |s| := mul_le_of_le_one_left (abs_nonneg s) hθ.2
      rw [heq, norm_lp2_one]
      exact le_trans (by linarith) (le_abs_self _)
    have hrpow : ‖(!₂[r] : State 1) + θ • (!₂[s] : State 1)‖ ^ (p - 2) ≤ (r - |s|) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hrs_pos hnorm_ge (by linarith)
    exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hrpow (sub_nonneg.mpr hθ.2))
      (by linarith : p - 1 ≤ 0)
  have heval : ∫ θ in (0 : ℝ)..1, (1 - θ) * (r - |s|) ^ (p - 2) * (p - 1) =
      ((p - 1) / 2) * (r - |s|) ^ (p - 2) := by
    have heq : (fun θ : ℝ ↦ (1 - θ) * (r - |s|) ^ (p - 2) * (p - 1)) =
        fun θ ↦ ((r - |s|) ^ (p - 2) * (p - 1)) * (1 - θ) := by
      ext θ; ring
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    norm_num; ring
  have hmul := mul_le_mul_of_nonneg_left hint_le (mul_nonneg hp0.le (sq_nonneg s))
  rw [heval] at hmul
  linarith

end Helpers

/-! ### Section 5 Example 1 Counterexamples -/

/-- Counterexample to the literal $\alpha = 1$ rate function in Example 1
(`UnbddArxiv2025.tex:596`): for $p = 1/2$, $\beta = 7/8$, $q = (p - 1 + \beta)/p = 3/4 > 1/2$,
and every $C > 0$, $f(u) = C u^{3/4} \ln u$ vanishes at $u = 1$ and fails concavity on
$[1, \infty)$, so `IsValidRateFunction f` fails. -/
theorem example1_alpha1_nonconcave_counterexample {C : ℝ} (hC : 0 < C) :
    let p : ℝ := 1 / 2
    let β : ℝ := 7 / 8
    let q : ℝ := (p - 1 + β) / p
    let f : ℝ → ℝ := fun u ↦ C * u ^ q * Real.log u
    q = 3 / 4 ∧ ¬ (∀ u ≥ 1, 0 < f u) ∧ ¬ ConcaveOn ℝ (Set.Ici 1) f ∧
      ¬ IsValidRateFunction f := by
  intro p β q f
  have hq : q = 3 / 4 := by norm_num [q, p, β]
  have hf1 : f 1 = 0 := by simp [f]
  have hnot_pos : ¬ (∀ u ≥ 1, 0 < f u) := fun h ↦ by linarith [h 1 le_rfl]
  have hnot_conc : ¬ ConcaveOn ℝ (Set.Ici 1) f := fun hconc ↦ by
    have hineq := hconc.2 (Set.mem_Ici.mpr (le_rfl : (1 : ℝ) ≤ 1))
      (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 4))
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
    have hcomb : (2 / 3 : ℝ) • (1 : ℝ) + (1 / 3 : ℝ) • (4 : ℝ) = 2 := by norm_num
    rw [hcomb, smul_eq_mul, smul_eq_mul, hf1, mul_zero, zero_add] at hineq
    have hf4 : f 4 = C * 2 ^ (3 / 2 : ℝ) * (2 * Real.log 2) := by
      dsimp only [f]
      rw [hq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, Real.log_rpow zero_lt_two]
      norm_num
    have hf2 : f 2 = C * 2 ^ (3 / 4 : ℝ) * Real.log 2 := by dsimp only [f]; rw [hq]
    rw [hf4, hf2] at hineq
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmul : (2 / 3 : ℝ) * 2 ^ (3 / 2 : ℝ) * (C * Real.log 2) ≤
        2 ^ (3 / 4 : ℝ) * (C * Real.log 2) := by linarith
    have hcmp : (2 / 3 : ℝ) * 2 ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 4 : ℝ) :=
      le_of_mul_le_mul_right hmul (mul_pos hC hlog2)
    have hcmp2 : 2 * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (2 : ℝ) ^ (3 / 4 : ℝ) := by linarith
    have hpow : (2 * (2 : ℝ) ^ (3 / 2 : ℝ)) ^ 4 ≤ (3 * (2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hcmp2 4
    have hlhs : (2 * (2 : ℝ) ^ (3 / 2 : ℝ)) ^ 4 = 1024 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 4,
        ← Real.rpow_mul zero_le_two]
      norm_num
    have hrhs : (3 * (2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 648 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul zero_le_two]
      norm_num
    linarith
  exact ⟨hq, hnot_pos, hnot_conc, fun hv ↦ hnot_pos ((isValidRateFunction_def f).mp hv).1⟩

/-- Counterexample showing that exact $\zeta = 1$ in Example 1 fails on positive points
$x = !₂[r]$ for large $r > 0$ because $\ell(x) = +r^\eta$ opposes the downward jumps
$k(x, u) < 0$. -/
theorem example1_zeta1_counterexample :
    let α : ℝ := 3 / 2
    let β : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let η : ℝ := 1 / 4
    let ℓ : State 1 → State 1 := fun x ↦ !₂[‖x‖ ^ η]
    let b : State 1 → ℝ := fun x ↦ if ‖x‖ ≤ 1 then -(x 0) else -(‖x‖ ^ (β - 1)) * (x 0)
    let k : State 1 → State 1 → State 1 := fun x u ↦ (u 0 * b x) • !₂[1]
    let ν : Measure (State 1) :=
      Measure.map (EuclideanSpace.finOneEquivReal.symm : ℝ → State 1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun t ↦ ENNReal.ofReal (t ^ (-1 - α))))
    let V : State 1 → ℝ := radialLyapunov (smoothFlatRadialBase 1) p
    ∀ᶠ r : ℝ in atTop,
      -p * 1 * phiDrift ℓ k ν p (!₂[r]) < driftGeneratorPart ℓ k ν V (!₂[r]) := by
  intro α β p η ℓ b k ν V
  refine (eventually_ge_atTop (16 : ℝ)).mono fun r hr ↦ ?_
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  let x : State 1 := !₂[r]
  have hnormx : ‖x‖ = r := by dsimp [x]; rw [norm_lp2_one, abs_of_pos hr0]
  have hx0 : x 0 = r := by simp [x]
  have hbx : b x = -(r ^ (1 / 2 : ℝ)) := by
    dsimp [b]
    rw [hnormx, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hr1)), hx0,
      show β - 1 = -(1 / 2 : ℝ) by norm_num [β],
      show -(r ^ (-(1 / 2 : ℝ))) * r = -(r ^ (-(1 / 2 : ℝ)) * r ^ (1 : ℝ)) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add hr0, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have habs_bx : |b x| = r ^ (1 / 2 : ℝ) := by
    rw [hbx, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  have hbx_neg : b x < 0 := by rw [hbx]; exact neg_neg_of_pos (Real.rpow_pos_of_pos hr0 _)
  have hk_meas : Measurable (k x) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.mul measurable_const).smul
      measurable_const
  let S : Set (State 1) := puncturedState 1 ∩ jumpAnnulus k x 1 ‖x‖
  have hS : MeasurableSet S :=
    (measurableSet_puncturedState 1).inter (measurableSet_jumpAnnulus hk_meas 1 ‖x‖)
  let T : Set ℝ := Set.Ioc (r ^ (-(1 / 2 : ℝ))) (r ^ (1 / 2 : ℝ))
  have hT_pos : ∀ t ∈ T, 0 < t := fun t ht ↦ lt_trans (Real.rpow_pos_of_pos hr0 _) ht.1
  have hpre : Set.Ioi (0 : ℝ) ∩ fin1Equiv ⁻¹' S = T := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, S, mem_puncturedState_iff,
      mem_jumpAnnulus_iff, T, Set.mem_Ioc]
    constructor
    · rintro ⟨ht0, _, h1, h2⟩
      have hkn : ‖k x (fin1Equiv t)‖ = t * r ^ (1 / 2 : ℝ) := by
        dsimp [k]
        rw [fin1Equiv_coord0, norm_smul, norm_lp2_one, abs_one, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos ht0, habs_bx]
      rw [hkn] at h1 h2
      rw [hnormx] at h2
      have hpow1 : r ^ (-(1 / 2 : ℝ)) < t := by
        rw [Real.rpow_neg hr0.le, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos hr0 _)]
        exact h1
      have hpow2 : t ≤ r ^ (1 / 2 : ℝ) := by
        have hrr : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
          rw [← Real.rpow_add hr0]; norm_num
        exact le_of_mul_le_mul_right (h2.trans_eq hrr.symm) (Real.rpow_pos_of_pos hr0 _)
      exact ⟨hpow1, hpow2⟩
    · rintro ⟨ht1, ht2⟩
      have ht0 : 0 < t := lt_trans (Real.rpow_pos_of_pos hr0 _) ht1
      have hkn : ‖k x (fin1Equiv t)‖ = t * r ^ (1 / 2 : ℝ) := by
        dsimp [k]
        rw [fin1Equiv_coord0, norm_smul, norm_lp2_one, abs_one, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos ht0, habs_bx]
      refine ⟨ht0, fin1Equiv_ne_zero ht0.ne', ?_, ?_⟩
      · rw [hkn]
        rw [Real.rpow_neg hr0.le, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos hr0 _)] at ht1
        exact ht1
      · rw [hkn, hnormx]
        have hrr : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
          rw [← Real.rpow_add hr0]; norm_num
        calc t * r ^ (1 / 2 : ℝ) ≤ r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right ht2 (Real.rpow_nonneg hr0.le _)
          _ = r := hrr
  have hTm : MeasurableSet T := measurableSet_Ioc
  have hint_ann : IntegrableOn (k x) S ν := by
    have hTf : MeasurableSet (fin1Equiv ⁻¹' S) := fin1Equiv.measurable hS
    rw [show ν = Measure.map fin1Equiv
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (t ^ (-1 - α))))
        from rfl,
      integrableOn_map_equiv, IntegrableOn, restrict_withDensity hTf, Measure.restrict_restrict hTf,
      Set.inter_comm (fin1Equiv ⁻¹' S),
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      hpre]
    have hc : ContinuousOn (fun t : ℝ ↦ (t ^ (-1 - α) * (t * b x)) • (!₂[1] : State 1))
        (Set.Icc (r ^ (-(1 / 2 : ℝ))) (r ^ (1 / 2 : ℝ))) :=
      ((continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc _ _) ↦
          Or.inl (lt_of_lt_of_le (Real.rpow_pos_of_pos hr0 _) ht.1).ne').mul
        (continuousOn_id.mul continuousOn_const)).smul continuousOn_const
    exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t ht ↦ by
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hT_pos t ht).le _),
        show k x (fin1Equiv t) = (t * b x) • (!₂[1] : State 1) by simp [k, fin1Equiv_coord0],
        smul_smul]) hTm
  have hsetInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : State 1 → E) :
      ∫ u in S, g u ∂ν = ∫ t in T, t ^ (-1 - α) • g (fin1Equiv t) := by
    have hTf : MeasurableSet (fin1Equiv ⁻¹' S) := fin1Equiv.measurable hS
    rw [show ν = Measure.map fin1Equiv
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (t ^ (-1 - α))))
        from rfl,
      setIntegral_map_equiv, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hTf,
      Measure.restrict_restrict hTf, Set.inter_comm (fin1Equiv ⁻¹' S), hpre]
    exact setIntegral_congr_fun hTm fun t ht ↦ by
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hT_pos t ht).le _)]
  have hint_norm : ∫ u in S, ‖k x u‖ ∂ν = 2 * (r ^ (3 / 4 : ℝ) - r ^ (1 / 4 : ℝ)) := by
    rw [hsetInt (fun u ↦ ‖k x u‖)]
    have hcongr : ∫ t in T, t ^ (-1 - α) • ‖k x (fin1Equiv t)‖ =
        r ^ (1 / 2 : ℝ) * ∫ t in T, t ^ (-(3 / 2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hTm fun t ht ↦ ?_
      have ht0 := hT_pos t ht
      have hkn : ‖k x (fin1Equiv t)‖ = t * r ^ (1 / 2 : ℝ) := by
        dsimp [k]
        rw [fin1Equiv_coord0, norm_smul, norm_lp2_one, abs_one, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos ht0, habs_bx]
      rw [smul_eq_mul, hkn, show t ^ (-1 - α) * (t * r ^ (1 / 2 : ℝ)) =
          r ^ (1 / 2 : ℝ) * (t ^ (-(5 / 2 : ℝ)) * t ^ (1 : ℝ)) by
            rw [Real.rpow_one]; norm_num [α]; ring,
        ← Real.rpow_add ht0, show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num]
    have ha_pos : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr0 _
    have hab : r ^ (-(1 / 2 : ℝ)) ≤ r ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num)
    rw [hcongr, Real.setIntegral_Ioc_rpow (by norm_num) ha_pos hab,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le]
    have hpow1 : (1 / 2 : ℝ) * -(1 / 2 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hpow2 : -(1 / 2 : ℝ) * -(1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hpow1, hpow2]
    have h1 : r ^ (1 / 2 : ℝ) * r ^ (-(1 / 4 : ℝ)) = r ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hr0]; norm_num
    have h2 : r ^ (1 / 2 : ℝ) * r ^ (1 / 4 : ℝ) = r ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hr0]; norm_num
    linear_combination -2 * h1 + 2 * h2
  have hint_ang : ∫ u in S, ‖k x u‖ * angleCos x (k x u) ∂ν = -∫ u in S, ‖k x u‖ ∂ν := by
    rw [hsetInt (fun u ↦ ‖k x u‖ * angleCos x (k x u)), hsetInt (fun u ↦ ‖k x u‖), ← integral_neg]
    refine setIntegral_congr_fun hTm fun t ht ↦ ?_
    have ht0 := hT_pos t ht
    have htb : t * b x < 0 := mul_neg_of_pos_of_neg ht0 hbx_neg
    have hk_eq : k x (fin1Equiv t) = !₂[t * b x] := by
      ext i; fin_cases i; simp [k, fin1Equiv_coord0]
    rw [smul_eq_mul, smul_eq_mul, hk_eq, angleCos_lp2_one_pos_neg hr0 htb]; ring
  have hℓ_norm : ‖ℓ x‖ = r ^ (1 / 4 : ℝ) := by
    dsimp [ℓ, η]
    rw [norm_lp2_one, hnormx, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  have hdom : ‖ℓ x‖ ≤ ∫ u in S, ‖k x u‖ ∂ν := by
    have hr12 : (4 : ℝ) ≤ r ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow (by norm_num) hr (by norm_num)
    have h34 : 4 * r ^ (1 / 4 : ℝ) ≤ r ^ (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add hr0]
      exact mul_le_mul_of_nonneg_right hr12 (Real.rpow_nonneg hr0.le _)
    rw [hint_norm, hℓ_norm]
    linarith [Real.rpow_nonneg hr0.le (1 / 4 : ℝ)]
  have hphi : phiDrift ℓ k ν p x = r ^ (p - 1) * ∫ u in S, ‖k x u‖ ∂ν := by
    rw [phiDrift_def, hnormx, show puncturedState 1 ∩ jumpAnnulus k x 1 r = S by simp [S, hnormx],
      max_eq_right hdom]
  have hcos_ℓ : angleCos x (ℓ x) = 1 := by
    dsimp [x, ℓ]
    rw [hnormx]
    exact angleCos_lp2_one_pos hr0 (Real.rpow_pos_of_pos hr0 _)
  have hdrift := driftGeneratorPart_radialLyapunov_eq ℓ k ν
    (isSmoothRadialLyapunovBase_smoothFlatRadialBase 1) p (by rw [hnormx]; exact hr1) hint_ann
  rw [show radialLyapunov (smoothFlatRadialBase 1) p = V from rfl, hnormx,
    show puncturedState 1 ∩ jumpAnnulus k x 1 r = S by simp [S, hnormx],
    hcos_ℓ, mul_one, hint_ang, hℓ_norm] at hdrift
  rw [show (!₂[r] : State 1) = x from rfl, hdrift, hphi]
  have hgap : 0 < p * r ^ (p - 1) * r ^ (1 / 4 : ℝ) :=
    mul_pos (mul_pos (by norm_num [p]) (Real.rpow_pos_of_pos hr0 _))
      (Real.rpow_pos_of_pos hr0 _)
  linarith

/-! ### Section 5 Example 2 Counterexample -/

/-- Counterexample for Example 2 (`UnbddArxiv2025.tex:609, 617`): on `State 1` with `p = 1/4`,
`K = 1`, `β = 15/16`, `lam = 31/32`, `η = 4/5`, $\phi^{drift}(x)$ is everywhere non-negative and
eventually equals $2\|x\|^{p-1+\beta}$ (refuting $\phi^{drift}(x) = -\|x\|^{p-1+\eta}$), and
eq. (9) fails at the source paper's boundary constant $C = \frac{K^2}{2}(1 - p) = \frac{3}{8}$. -/
theorem example2_phiDrift_sign_and_missing_p_counterexample :
    let p : ℝ := 1 / 4
    let K : ℝ := 1
    let β : ℝ := 15 / 16
    let lam : ℝ := 31 / 32
    let η : ℝ := 4 / 5
    let ν : Measure (State 1) := Measure.dirac (!₂[1] : State 1) + Measure.dirac (!₂[-1] : State 1)
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ℓ : State 1 → State 1 := fun x ↦ -(‖x‖ ^ (η - 1)) • x
    let V : State 1 → ℝ := radialLyapunov (smoothFlatRadialBase 1) p
    let C : ℝ := (K ^ 2 / 2) * (1 - p)
    let f : ℝ → ℝ := fun u ↦ C * u ^ ((p - 2 + 2 * β) / p)
    (0 < β ∧ β < lam ∧ lam < 1) ∧
      (∀ x, 0 ≤ phiDrift ℓ k ν p x) ∧
      (∀ᶠ x in cobounded (State 1), phiDrift ℓ k ν p x = 2 * ‖x‖ ^ (p - 1 + β)) ∧
      C = 3 / 8 ∧
      ¬ ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ k ν V f C' := by
  intro p K β lam η ν k ℓ V C f
  have hC_val : C = 3 / 8 := by norm_num [C, K, p]
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have ha1 : (!₂[(1 : ℝ)] : State 1) ∈ puncturedState 1 :=
    mem_puncturedState_iff.mpr (lp2_one_ne_zero one_ne_zero)
  have ha2 : (!₂[(-1 : ℝ)] : State 1) ∈ puncturedState 1 :=
    mem_puncturedState_iff.mpr (lp2_one_ne_zero (by norm_num))
  have hnonneg : ∀ x, 0 ≤ phiDrift ℓ k ν p x := fun x ↦ by
    rw [phiDrift_def]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (le_trans (norm_nonneg _) (le_max_left _ _))
  have hev_phi : ∀ᶠ x in cobounded (State 1), phiDrift ℓ k ν p x = 2 * ‖x‖ ^ (p - 1 + β) := by
    refine tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1) |>.mono fun x hx1 ↦ ?_
    have hnorm0 : 0 < ‖x‖ := by linarith
    have h1β : 1 < ‖x‖ ^ β := Real.one_lt_rpow hx1 (by norm_num [β])
    have hβx : ‖x‖ ^ β ≤ ‖x‖ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [β] : β ≤ 1)
    have hn1 : ‖k x (!₂[1] : State 1)‖ = ‖x‖ ^ β := by
      dsimp [k]; rw [norm_smul, norm_lp2_one, abs_one, mul_one, Real.norm_of_nonneg (by positivity)]
    have hn2 : ‖k x (!₂[-1] : State 1)‖ = ‖x‖ ^ β := by
      dsimp [k]
      rw [norm_smul, norm_lp2_one, abs_neg, abs_one, mul_one, Real.norm_of_nonneg (by positivity)]
    have hm1 : (!₂[(1 : ℝ)] : State 1) ∈ puncturedState 1 ∩ jumpAnnulus k x 1 ‖x‖ :=
      ⟨ha1, mem_jumpAnnulus_iff.mpr ⟨by linarith [hn1], by linarith [hn1]⟩⟩
    have hm2 : (!₂[(-1 : ℝ)] : State 1) ∈ puncturedState 1 ∩ jumpAnnulus k x 1 ‖x‖ :=
      ⟨ha2, mem_jumpAnnulus_iff.mpr ⟨by linarith [hn2], by linarith [hn2]⟩⟩
    have hint : ∫ u in puncturedState 1 ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν = 2 * ‖x‖ ^ β := by
      rw [dirac_pair_setIntegral, setIntegral_dirac_of_mem _ hm1, setIntegral_dirac_of_mem _ hm2,
        hn1, hn2]; ring
    have hℓn : ‖ℓ x‖ = ‖x‖ ^ η := by
      dsimp [ℓ]
      rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg hnorm0.le _), ← Real.rpow_add_one hnorm0.ne']
      congr 1; ring
    have hle : ‖ℓ x‖ ≤ 2 * ‖x‖ ^ β := by
      rw [hℓn]
      exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [η, β] : η ≤ β)).trans
        (by linarith [Real.rpow_pos_of_pos hnorm0 β])
    rw [phiDrift_def, hint, max_eq_right hle, mul_left_comm, ← Real.rpow_add hnorm0]
  have hnot : ¬ ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ k ν V f C' := by
    rintro ⟨C', hC'_pos, hsat⟩
    have hgen := ((satisfiesGeneratorLyapunov_def ℓ k ν V f C').mp hsat).2.2.2.2
    let T : ℝ := max 2 (16 * C' + 4)
    have hT2 : 2 ≤ T := le_max_left _ _
    have hT0 : 0 < T := by linarith
    let r : ℝ := T ^ (80 : ℕ)
    let x : State 1 := !₂[r]
    have hr1 : 1 < r := one_lt_pow₀ (by linarith : 1 < T) (by decide)
    have hr0 : 0 < r := by linarith
    have hnormx : ‖x‖ = r := by dsimp [x]; rw [norm_lp2_one, abs_of_pos hr0]
    have hrβ : r ^ β = T ^ (75 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast T 80, ← Real.rpow_mul hT0.le]
      norm_num [β]
    have hrp : r ^ p = T ^ (20 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast T 80, ← Real.rpow_mul hT0.le]
      norm_num [p]
    let s : ℝ := T ^ (75 : ℕ)
    have hs0 : s ≠ 0 := pow_ne_zero 75 hT0.ne'
    have hs_pos : 0 < s := pow_pos hT0 75
    have hrs1 : 1 < r - |s| := by
      rw [abs_of_pos hs_pos]
      have hT5 : (32 : ℝ) ≤ T ^ (5 : ℕ) := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT2 5
      have hr_eq : r = T ^ 75 * T ^ 5 := by dsimp [r]; ring
      have hT75 : (1 : ℝ) ≤ T ^ 75 := one_le_pow₀ (by linarith)
      dsimp [s]; nlinarith only [hT5, hr_eq, hT75]
    have hk1 : k x (!₂[1] : State 1) = !₂[s] := by
      ext i; fin_cases i; simp [k, hnormx, hrβ, s]
    have hk2 : k x (!₂[-1] : State 1) = !₂[-s] := by
      ext i; fin_cases i; simp [k, hnormx, hrβ, s]
    have hs1 : 1 < s := one_lt_pow₀ (by linarith : 1 < T) (by decide)
    have hkn1 : ¬ ‖k x (!₂[1] : State 1)‖ ≤ 1 := by
      rw [hk1, norm_lp2_one, abs_of_pos hs_pos]; linarith
    have hkn2 : ¬ ‖k x (!₂[-1] : State 1)‖ ≤ 1 := by
      rw [hk2, norm_lp2_one, abs_neg, abs_of_pos hs_pos]; linarith
    have hfd_sum : fderiv ℝ V x (!₂[s]) + fderiv ℝ V x (!₂[-s]) = 0 := by
      rw [show (!₂[-s] : State 1) = -(!₂[s] : State 1) by ext i; fin_cases i; simp, map_neg]
      ring
    have hex_eq : extendedGenerator ℓ k ν V x = fderiv ℝ V x (ℓ x) +
        (V (x + !₂[s]) - V x - fderiv ℝ V x (!₂[s])) +
        (V (x + !₂[-s]) - V x - fderiv ℝ V x (!₂[-s])) := by
      rw [extendedGenerator_def, dirac_pair_setIntegral, setIntegral_dirac_of_mem _ ha1,
        setIntegral_dirac_of_mem _ ha2, ite_eq_right_iff.mpr fun h ↦ absurd h hkn1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkn2, hk1, hk2]
      linarith [hfd_sum]
    have hφ := isSmoothRadialLyapunovBase_smoothFlatRadialBase 1
    have hfd_ℓ : fderiv ℝ V x (ℓ x) = -(1 / 4 : ℝ) * T ^ (4 : ℕ) := by
      rw [show V = radialLyapunov (smoothFlatRadialBase 1) p from rfl,
        fderiv_radialLyapunov_of_one_lt_norm hφ p (by rw [hnormx]; exact hr1)]
      dsimp [ℓ]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hnormx]
      have hpow : r ^ (p - 2) * (r ^ (η - 1) * r ^ 2) = T ^ (4 : ℕ) := by
        have hrT : r = T ^ (80 : ℝ) := by dsimp [r]; rw [← Real.rpow_natCast, Nat.cast_ofNat]
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0, ← Real.rpow_add hr0,
          show p - 2 + (η - 1 + ((2 : ℕ) : ℝ)) = (1 / 20 : ℝ) by norm_num [p, η],
          hrT, ← Real.rpow_mul hT0.le]
        norm_num
      rw [show p * r ^ (p - 2) * (-(r ^ (η - 1)) * r ^ 2) =
        -p * (r ^ (p - 2) * (r ^ (η - 1) * r ^ 2)) by ring, hpow]
    have ht1 := radialLyapunov_state1_taylor_ge hp0 hp1 hs0 hrs1
    have ht2 := radialLyapunov_state1_taylor_ge hp0 hp1 (neg_ne_zero.mpr hs0) (by simpa using hrs1)
    simp only [abs_neg, neg_sq] at ht2
    have hrs_eq : r - |s| = T ^ (80 : ℕ) * (1 - T ^ (-(5 : ℝ))) := by
      rw [abs_of_pos hs_pos]
      have hT80 : T ^ (80 : ℕ) * T ^ (-(5 : ℝ)) = s := by
        rw [← Real.rpow_natCast T 80, ← Real.rpow_add hT0,
          show ((80 : ℕ) : ℝ) + -(5 : ℝ) = ((75 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp [r]; linarith
    have h1mr_lb : (7 / 8 : ℝ) ≤ 1 - T ^ (-(5 : ℝ)) := by
      have hT5 : (8 : ℝ) ≤ T ^ (5 : ℝ) := by
        calc (8 : ℝ) ≤ 2 ^ (5 : ℝ) := by norm_num
          _ ≤ T ^ (5 : ℝ) := Real.rpow_le_rpow (by norm_num) hT2 (by norm_num)
      rw [Real.rpow_neg hT0.le]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 8) hT5]
    have h1mr_ub : 1 - T ^ (-(5 : ℝ)) ≤ 1 := by linarith [Real.rpow_pos_of_pos hT0 (-(5 : ℝ))]
    have hrpow_err : (1 - T ^ (-(5 : ℝ))) ^ (p - 2) ≤ (64 / 49 : ℝ) := by
      have h1 : (1 - T ^ (-(5 : ℝ))) ^ (p - 2) ≤ (7 / 8 : ℝ) ^ (p - 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1mr_lb (by norm_num [p])
      have h2 : (7 / 8 : ℝ) ^ (p - 2) ≤ (7 / 8 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [p])
      have h3 : (7 / 8 : ℝ) ^ (-2 : ℝ) = 64 / 49 := by
        rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      linarith
    have hrpow_rs : (r - |s|) ^ (p - 2) ≤ (64 / 49 : ℝ) * T ^ (-140 : ℝ) := by
      rw [hrs_eq, Real.mul_rpow (pow_nonneg hT0.le 80) (by linarith)]
      have h80 : (T ^ (80 : ℕ)) ^ (p - 2) = T ^ (-140 : ℝ) := by
        rw [← Real.rpow_natCast T 80, ← Real.rpow_mul hT0.le]; norm_num [p]
      rw [h80, mul_comm (64 / 49 : ℝ)]
      exact mul_le_mul_of_nonneg_left hrpow_err (Real.rpow_nonneg hT0.le _)
    have hjump_sum : -(1 / 4 : ℝ) * T ^ (10 : ℕ) ≤
        (V (x + !₂[s]) - V x - fderiv ℝ V x (!₂[s])) +
        (V (x + !₂[-s]) - V x - fderiv ℝ V x (!₂[-s])) := by
      have hprod : p * (p - 1) * s ^ 2 * (r - |s|) ^ (p - 2) ≥
          -(3 / 16 : ℝ) * (64 / 49 : ℝ) * T ^ (10 : ℕ) := by
        have hT150 : s ^ 2 * T ^ (-140 : ℝ) = T ^ (10 : ℕ) := by
          dsimp [s]
          rw [← pow_mul, show (75 * 2 : ℕ) = 150 by decide, ← Real.rpow_natCast T 150,
            ← Real.rpow_add hT0, show ((150 : ℕ) : ℝ) + (-140 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        have hneg : -(3 / 16 : ℝ) * (s ^ 2 * (r - |s|) ^ (p - 2)) ≥
            -(3 / 16 : ℝ) * (s ^ 2 * ((64 / 49 : ℝ) * T ^ (-140 : ℝ))) :=
          mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hrpow_rs (sq_nonneg s)) (by norm_num)
        have heq1 : -(3 / 16 : ℝ) * (s ^ 2 * (r - |s|) ^ (p - 2)) =
            p * (p - 1) * s ^ 2 * (r - |s|) ^ (p - 2) := by norm_num [p]; ring
        have heq2 : -(3 / 16 : ℝ) * (s ^ 2 * ((64 / 49 : ℝ) * T ^ (-140 : ℝ))) =
            -(3 / 16 : ℝ) * (64 / 49 : ℝ) * T ^ (10 : ℕ) := by
          linear_combination -(3 / 16 : ℝ) * (64 / 49 : ℝ) * hT150
        linarith only [hneg, heq1, heq2]
      have h12 : -(1 / 4 : ℝ) * T ^ (10 : ℕ) ≤ -(3 / 16 : ℝ) * (64 / 49 : ℝ) * T ^ (10 : ℕ) := by
        nlinarith only [pow_nonneg hT0.le 10]
      dsimp [x, V] at ht1 ht2 ⊢
      linarith only [ht1, ht2, hprod, h12]
    have hVx : V x = 1 + T ^ (20 : ℕ) := by
      dsimp [V]
      rw [radialLyapunov_eq_of_one_lt_norm hφ p (by rw [hnormx]; exact hr1), hnormx, hrp]
    have hfVx : (3 / 8 : ℝ) * T ^ (10 : ℕ) ≤ f (V x) := by
      dsimp [f]
      rw [hC_val, show (p - 2 + 2 * β) / p = (1 / 2 : ℝ) by norm_num [p, β], hVx]
      have hT10 : (T ^ (20 : ℕ)) ^ (1 / 2 : ℝ) = T ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast T 20, ← Real.rpow_mul hT0.le,
          show ((20 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hrp := Real.rpow_le_rpow (pow_nonneg hT0.le 20)
        (by linarith : T ^ (20 : ℕ) ≤ 1 + T ^ (20 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [hT10] at hrp
      linarith only [hrp]
    have hgen_x := hgen x
    have hT4_le : 4 * T ^ (4 : ℕ) ≤ T ^ (10 : ℕ) := by
      have hT6 : (4 : ℝ) ≤ T ^ (6 : ℕ) := by
        calc (4 : ℝ) ≤ 2 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT2 6
      have hpow : T ^ (10 : ℕ) = T ^ (6 : ℕ) * T ^ (4 : ℕ) := by ring
      nlinarith only [pow_nonneg hT0.le 4, hT6, hpow]
    have hT_le_10 : T ≤ T ^ (10 : ℕ) := by
      have hT9 : (1 : ℝ) ≤ T ^ (9 : ℕ) := one_le_pow₀ (by linarith)
      have hpow : T ^ (10 : ℕ) = T * T ^ (9 : ℕ) := by ring
      nlinarith only [hT2, hT9, hpow]
    have hT_bd : 16 * C' + 4 ≤ T := le_max_right _ _
    linarith only [hgen_x, hex_eq, hfd_ℓ, hjump_sum, hfVx, hT4_le, hT_le_10, hT_bd]
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, hnonneg, hev_phi, hC_val, hnot⟩

/-! ### Section 5 Example 3 Counterexamples -/

/-- Counterexample for Example 3 (`UnbddArxiv2025.tex:636`): for isotropic symmetric unit jumps
supported on $\pm e_i$ in every dimension $d \ge 2$, $\phi^{ball}_+(x) = d \phi^{ball}_-(x)$ for
every $x \ne 0$, hence $C^{ball} = d$ and the paper's condition $p < \min(2 - C^{ball}, 1)$ is
empty. -/
theorem example3_isotropic_empty_p_counterexample {d : ℕ} (hd : 2 ≤ d)
    {p lam β : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) (_hlam0 : 0 < lam) (_hlam1 : lam < 1)
    (hβ0 : 0 < β) (hβlam : β < lam) :
    let R : ℝ := 1
    let U : State d → (State d →ₗᵢ[ℝ] State d) :=
      fun _ ↦ (LinearIsometryEquiv.refl ℝ (State d)).toLinearIsometry
    let k : State d → State d → State d := fun x u ↦ ‖x‖ ^ β • U x u
    let ν : Measure (State d) := ∑ i : Fin d,
      (Measure.dirac (EuclideanSpace.single i (1 : ℝ)) +
        Measure.dirac (-EuclideanSpace.single i (1 : ℝ)))
    (∀ x : State d, x ≠ 0 → phiBallPlus k ν p lam x = (d : ℝ) * phiBallMinus k ν p lam x) ∧
      (∀ x : State d, 1 ≤ ‖x‖ → phiBallMinus k ν p lam x = ‖x‖ ^ (p - 2 + 2 * β) * R ^ 2 * 2) ∧
      constBall k ν p lam = (d : EReal) ∧
      {q : ℝ | 0 < q ∧ q < min (2 - (d : ℝ)) 1} = ∅ := by
  intro R U k ν
  let e : Fin d → State d := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm : ∀ i : Fin d, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have he_ne : ∀ i : Fin d, e i ≠ 0 := fun i h ↦ by
    have := he_norm i; simp [h] at this
  have hneg_e_ne : ∀ i : Fin d, -e i ≠ 0 := fun i h ↦ he_ne i (neg_eq_zero.mp h)
  have hk_norm_pos : ∀ (x : State d) (i : Fin d), ‖k x (e i)‖ = ‖x‖ ^ β := fun x i ↦ by
    dsimp [k, U]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), he_norm i, mul_one]
  have hk_norm_neg : ∀ (x : State d) (i : Fin d), ‖k x (-e i)‖ = ‖x‖ ^ β := fun x i ↦ by
    dsimp [k, U]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), norm_neg,
      he_norm i, mul_one]
  have hν_int : ∀ (f : State d → ℝ) (S : Set (State d)),
      ∫ u in S, f u ∂ν =
        ∑ i : Fin d, (∫ u in S, f u ∂Measure.dirac (e i) +
          ∫ u in S, f u ∂Measure.dirac (-e i)) := fun f S ↦ by
    dsimp [ν]
    rw [setIntegral_finset_sum_dirac Finset.univ _
      (fun i _ ↦ (integrableOn_dirac f (e i) S).add_measure (integrableOn_dirac f (-e i) S))]
    exact Finset.sum_congr rfl fun i _ ↦ dirac_pair_setIntegral (e i) (-e i) f S
  have hge1 : ∀ x : State d, 1 ≤ ‖x‖ →
      phiBallPlus k ν p lam x = (d : ℝ) * (‖x‖ ^ (p - 2 + 2 * β) * 2) ∧
        phiBallMinus k ν p lam x = ‖x‖ ^ (p - 2 + 2 * β) * 2 := fun x hx1 ↦ by
    have hnorm0 : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hnorm0.ne'
    have hβlam_le : ‖x‖ ^ β ≤ ‖x‖ ^ lam := Real.rpow_le_rpow_of_exponent_le hx1 hβlam.le
    have hmp : ∀ i : Fin d, e i ∈ puncturedState d ∩ jumpBall k x (‖x‖ ^ lam) := fun i ↦
      ⟨mem_puncturedState_iff.mpr (he_ne i),
        mem_jumpBall_iff.mpr (by rw [hk_norm_pos]; exact hβlam_le)⟩
    have hmn : ∀ i : Fin d, -e i ∈ puncturedState d ∩ jumpBall k x (‖x‖ ^ lam) := fun i ↦
      ⟨mem_puncturedState_iff.mpr (hneg_e_ne i),
        mem_jumpBall_iff.mpr (by rw [hk_norm_neg]; exact hβlam_le)⟩
    have hsq : (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (2 * β) := by
      rw [← Real.rpow_natCast (‖x‖ ^ β) 2, ← Real.rpow_mul hnorm0.le]
      push_cast; rw [mul_comm]
    have hpow_add : ‖x‖ ^ (p - 2) * ‖x‖ ^ (2 * β) = ‖x‖ ^ (p - 2 + 2 * β) :=
      (Real.rpow_add hnorm0 _ _).symm
    have hbp : phiBallPlus k ν p lam x = (d : ℝ) * (‖x‖ ^ (p - 2 + 2 * β) * 2) := by
      rw [phiBallPlus_def, hν_int]
      simp_rw [setIntegral_dirac_of_mem _ (hmp _), setIntegral_dirac_of_mem _ (hmn _),
        hk_norm_pos, hk_norm_neg]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc ‖x‖ ^ (p - 2) * ((d : ℝ) * ((‖x‖ ^ β) ^ 2 + (‖x‖ ^ β) ^ 2))
          = (d : ℝ) * ((‖x‖ ^ (p - 2) * (‖x‖ ^ β) ^ 2) * 2) := by ring
        _ = (d : ℝ) * (‖x‖ ^ (p - 2 + 2 * β) * 2) := by rw [hsq, hpow_add]
    have hcos_sq : ∀ i : Fin d,
        angleCos x (k x (e i)) ^ 2 = x i ^ 2 / ‖x‖ ^ 2 ∧
          angleCos x (k x (-e i)) ^ 2 = x i ^ 2 / ‖x‖ ^ 2 := fun i ↦ by
      have hpos_xβ : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos hnorm0 β
      have hkne1 : k x (e i) ≠ 0 := norm_ne_zero_iff.mp (by rw [hk_norm_pos]; exact hpos_xβ.ne')
      have hkne2 : k x (-e i) ≠ 0 := norm_ne_zero_iff.mp (by rw [hk_norm_neg]; exact hpos_xβ.ne')
      have hin1 : inner ℝ x (k x (e i)) = ‖x‖ ^ β * x i := by
        dsimp [k, U]
        rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul]
        simp [conj_trivial]
      have hin2 : inner ℝ x (k x (-e i)) = -(‖x‖ ^ β * x i) := by
        dsimp [k, U]
        rw [inner_smul_right, inner_neg_right, EuclideanSpace.inner_single_right, one_mul]
        simp [conj_trivial]
      constructor
      · rw [angleCos_eq_inner_div hx0 hkne1, hin1, hk_norm_pos]
        field_simp [hnorm0.ne', hpos_xβ.ne']
      · rw [angleCos_eq_inner_div hx0 hkne2, hin2, hk_norm_neg]
        field_simp [hnorm0.ne', hpos_xβ.ne']
    have hsum_sq : ∑ i : Fin d, x i ^ 2 / ‖x‖ ^ 2 = 1 := by
      rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
        div_self (pow_ne_zero 2 hnorm0.ne')]
    have hbm : phiBallMinus k ν p lam x = ‖x‖ ^ (p - 2 + 2 * β) * 2 := by
      rw [phiBallMinus_def, hν_int]
      have hterm : ∀ i : Fin d,
          (∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam),
              ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2 ∂Measure.dirac (e i) +
            ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam),
              ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2 ∂Measure.dirac (-e i)) =
          2 * ‖x‖ ^ (2 * β) * (x i ^ 2 / ‖x‖ ^ 2) := fun i ↦ by
        rw [setIntegral_dirac_of_mem _ (hmp i), setIntegral_dirac_of_mem _ (hmn i),
          hk_norm_pos, hk_norm_neg, (hcos_sq i).1, (hcos_sq i).2]
        have heq1 : (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (2 * β) := by
          rw [← Real.rpow_natCast (‖x‖ ^ β) 2, ← Real.rpow_mul hnorm0.le]
          push_cast; rw [mul_comm]
        rw [heq1]; ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_sq, mul_one]
      calc ‖x‖ ^ (p - 2) * (2 * ‖x‖ ^ (2 * β)) = (‖x‖ ^ (p - 2) * ‖x‖ ^ (2 * β)) * 2 := by ring
        _ = ‖x‖ ^ (p - 2 + 2 * β) * 2 := by rw [hpow_add]
    exact ⟨hbp, hbm⟩
  have hratio : ∀ x : State d, x ≠ 0 →
      phiBallPlus k ν p lam x = (d : ℝ) * phiBallMinus k ν p lam x := fun x hx0 ↦ by
    rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
    · have hnorm0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlt : ‖x‖ ^ lam < ‖x‖ ^ β := Real.rpow_lt_rpow_of_exponent_gt hnorm0 hx1 hβlam
      have hnp : ∀ i : Fin d, e i ∉ puncturedState d ∩ jumpBall k x (‖x‖ ^ lam) := fun i h ↦ by
        have := mem_jumpBall_iff.mp h.2; rw [hk_norm_pos] at this; linarith
      have hnn : ∀ i : Fin d, -e i ∉ puncturedState d ∩ jumpBall k x (‖x‖ ^ lam) := fun i h ↦ by
        have := mem_jumpBall_iff.mp h.2; rw [hk_norm_neg] at this; linarith
      have hbp0 : phiBallPlus k ν p lam x = 0 := by
        rw [phiBallPlus_def, hν_int]
        simp_rw [setIntegral_dirac_of_notMem _ (hnp _), setIntegral_dirac_of_notMem _ (hnn _)]
        simp
      have hbm0 : phiBallMinus k ν p lam x = 0 := by
        rw [phiBallMinus_def, hν_int]
        simp_rw [setIntegral_dirac_of_notMem _ (hnp _), setIntegral_dirac_of_notMem _ (hnn _)]
        simp
      rw [hbp0, hbm0, mul_zero]
    · rw [(hge1 x hx1).1, (hge1 x hx1).2]
  have hconst : constBall k ν p lam = (d : EReal) := by
    rw [constBall_def]
    have : (cobounded (State d)).NeBot := cobounded_state_neBot (by omega)
    have hev : (fun x : State d ↦
        ((phiBallPlus k ν p lam x / phiBallMinus k ν p lam x : ℝ) : EReal)) =ᶠ[cobounded (State d)]
        fun _ ↦ (d : EReal) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with x hx1
      have hnorm0 : 0 < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hnorm0.ne'
      have hbm_pos : phiBallMinus k ν p lam x ≠ 0 := by
        rw [(hge1 x hx1).2]
        exact mul_ne_zero (Real.rpow_pos_of_pos hnorm0 _).ne' (by norm_num)
      rw [hratio x hx0, mul_div_cancel_right₀ _ hbm_pos, EReal.coe_natCast]
    rw [limsup_congr hev, limsup_const]
  have hempty : {q : ℝ | 0 < q ∧ q < min (2 - (d : ℝ)) 1} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hq
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact not_lt.mpr ((min_le_left _ _).trans (by linarith))
  exact ⟨hratio, fun x hx1 ↦ by simpa [R] using (hge1 x hx1).2, hconst, hempty⟩

/-- Counterexample for Example 3 (`UnbddArxiv2025.tex:638`): on `State 1` with $R = 1$, $p = 1/2$,
$\beta = 7/8$, $\lambda = 15/16$, $U = \mathrm{id}$, and
$\nu = \frac{1}{8}(\delta_1 + \delta_{-1})$, we have $\nu(\mathbb{R}) = \frac{1}{4}$,
$\int \gamma_{U(x)u, x}^2 \nu(du) = \frac{1}{4}$, and $C^{ball} = 1$, yet eq. (9) fails at the
source paper's literal upper constant $C = \frac{p}{4} R^2 (2 - p - C^{ball}) = \frac{1}{16}$
(exceeding the true upper bound $\frac{p}{2} R^2 (2 - p - C^{ball}) \cdot \frac{1}{4} =
\frac{1}{32}$). -/
theorem example3_missing_integral_factor_counterexample :
    let R : ℝ := 1
    let p : ℝ := 1 / 2
    let β : ℝ := 7 / 8
    let lam : ℝ := 15 / 16
    let U : State 1 → (State 1 →ₗᵢ[ℝ] State 1) := fun _ ↦ LinearIsometry.id
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • U x u
    let ν : Measure (State 1) :=
      (1 / 8 : ℝ≥0∞) • (Measure.dirac (!₂[1] : State 1) + Measure.dirac (!₂[-1] : State 1))
    let V : State 1 → ℝ := radialLyapunov (smoothFlatRadialBase 1) p
    let C : ℝ := (p / 4) * R ^ 2 * (2 - p - 1)
    let f : ℝ → ℝ := fun u ↦ C * u ^ ((p - 2 + 2 * β) / p)
    ν.real Set.univ = 1 / 4 ∧
      (∀ x : State 1, x ≠ 0 → ∫ u, angleCos x (U x u) ^ 2 ∂ν = 1 / 4) ∧
      constBall k ν p lam = (1 : EReal) ∧
      C = 1 / 16 ∧
      ¬ ∃ C' > 0, SatisfiesGeneratorLyapunov (0 : State 1 → State 1) k ν V f C' := by
  intro R p β lam U k ν V C f
  have hC_val : C = 1 / 16 := by norm_num [C, p, R]
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have ha1 : (!₂[(1 : ℝ)] : State 1) ∈ puncturedState 1 :=
    mem_puncturedState_iff.mpr (lp2_one_ne_zero one_ne_zero)
  have ha2 : (!₂[(-1 : ℝ)] : State 1) ∈ puncturedState 1 :=
    mem_puncturedState_iff.mpr (lp2_one_ne_zero (by norm_num))
  have hν_univ : ν.real Set.univ = 1 / 4 := by
    simp only [ν, Measure.real, smul_apply, add_apply, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_add, ENNReal.one_ne_top, ne_eq, not_false_eq_true]
    norm_num
  have hν_ang : ∀ x : State 1, x ≠ 0 → ∫ u, angleCos x (U x u) ^ 2 ∂ν = 1 / 4 := fun x hx ↦ by
    have heq : ∫ u, angleCos x (U x u) ^ 2 ∂ν = ∫ u in Set.univ, angleCos x u ^ 2 ∂ν := by
      simp [Measure.restrict_univ, U]
    rw [heq, dirac_smul_pair_setIntegral, setIntegral_dirac_of_mem _ (Set.mem_univ _),
      setIntegral_dirac_of_mem _ (Set.mem_univ _),
      angleCos_sq_state1 hx (lp2_one_ne_zero one_ne_zero),
      angleCos_sq_state1 hx (lp2_one_ne_zero (by norm_num))]
    simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hconst : constBall k ν p lam = (1 : EReal) := by
    rw [constBall_def]
    have : (cobounded (State 1)).NeBot := cobounded_state_neBot zero_lt_one
    have hev : (fun x : State 1 ↦
        ((phiBallPlus k ν p lam x / phiBallMinus k ν p lam x : ℝ) : EReal)) =ᶠ[cobounded (State 1)]
        fun _ ↦ (1 : EReal) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with x hx1
      have hnorm0 : 0 < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hnorm0.ne'
      have hβlam : ‖x‖ ^ β ≤ ‖x‖ ^ lam :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [β, lam])
      have hn1 : ‖k x (!₂[1] : State 1)‖ = ‖x‖ ^ β := by
        dsimp [k, U]
        rw [norm_smul, norm_lp2_one, abs_one, mul_one, Real.norm_of_nonneg (by positivity)]
      have hn2 : ‖k x (!₂[-1] : State 1)‖ = ‖x‖ ^ β := by
        dsimp [k, U]
        rw [norm_smul, norm_lp2_one, abs_neg, abs_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
      have hm1 : (!₂[(1 : ℝ)] : State 1) ∈ puncturedState 1 ∩ jumpBall k x (‖x‖ ^ lam) :=
        ⟨ha1, mem_jumpBall_iff.mpr (by linarith [hn1])⟩
      have hm2 : (!₂[(-1 : ℝ)] : State 1) ∈ puncturedState 1 ∩ jumpBall k x (‖x‖ ^ lam) :=
        ⟨ha2, mem_jumpBall_iff.mpr (by linarith [hn2])⟩
      have hbp : phiBallPlus k ν p lam x = ‖x‖ ^ (p - 2) * ((1 / 4 : ℝ) * (‖x‖ ^ β) ^ 2) := by
        rw [phiBallPlus_def, dirac_smul_pair_setIntegral, setIntegral_dirac_of_mem _ hm1,
          setIntegral_dirac_of_mem _ hm2, hn1, hn2, smul_eq_mul]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        ring
      have hpos_xβ : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos hnorm0 β
      have hk_ne1 : k x (!₂[1] : State 1) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hn1]; exact hpos_xβ.ne')
      have hk_ne2 : k x (!₂[-1] : State 1) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hn2]; exact hpos_xβ.ne')
      have hbm : phiBallMinus k ν p lam x = ‖x‖ ^ (p - 2) * ((1 / 4 : ℝ) * (‖x‖ ^ β) ^ 2) := by
        rw [phiBallMinus_def, dirac_smul_pair_setIntegral, setIntegral_dirac_of_mem _ hm1,
          setIntegral_dirac_of_mem _ hm2, hn1, hn2, angleCos_sq_state1 hx0 hk_ne1,
          angleCos_sq_state1 hx0 hk_ne2, smul_eq_mul]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        ring
      have hbm_pos : phiBallMinus k ν p lam x ≠ 0 := by
        rw [hbm]
        exact mul_ne_zero (Real.rpow_pos_of_pos hnorm0 _).ne'
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpos_xβ.ne'))
      rw [hbp, ← hbm, div_self hbm_pos, EReal.coe_one]
    rw [limsup_congr hev, limsup_const]
  have hnot : ¬ ∃ C' > 0, SatisfiesGeneratorLyapunov (0 : State 1 → State 1) k ν V f C' := by
    rintro ⟨C', _, hsat⟩
    have hgen :=
      ((satisfiesGeneratorLyapunov_def (0 : State 1 → State 1) k ν V f C').mp hsat).2.2.2.2
    let T : ℝ := max 3 (64 * C' + 1)
    have hT3 : 3 ≤ T := le_max_left _ _
    have hT0 : 0 < T := by linarith
    let r : ℝ := T ^ (16 : ℕ)
    let x : State 1 := !₂[r]
    have hr1 : 1 < r := one_lt_pow₀ (by linarith : 1 < T) (by decide)
    have hr0 : 0 < r := by linarith
    have hnormx : ‖x‖ = r := by dsimp [x]; rw [norm_lp2_one, abs_of_pos hr0]
    have hrβ : r ^ β = T ^ (14 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast T 16, ← Real.rpow_mul hT0.le]
      norm_num [β]
    have hrp : r ^ p = T ^ (8 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast T 16, ← Real.rpow_mul hT0.le]
      norm_num [p]
    let s : ℝ := T ^ (14 : ℕ)
    have hs0 : s ≠ 0 := pow_ne_zero 14 hT0.ne'
    have hs_pos : 0 < s := pow_pos hT0 14
    have hrs1 : 1 < r - |s| := by
      rw [abs_of_pos hs_pos]
      have hT2 : (9 : ℝ) ≤ T ^ (2 : ℕ) := by
        calc (9 : ℝ) = 3 ^ 2 := by norm_num
          _ ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT3 2
      have hr_eq : r = T ^ 14 * T ^ 2 := by dsimp [r]; ring
      have hT14 : (1 : ℝ) ≤ T ^ 14 := one_le_pow₀ (by linarith)
      dsimp [s]; nlinarith only [hT2, hr_eq, hT14]
    have hk1 : k x (!₂[1] : State 1) = !₂[s] := by
      ext i; fin_cases i; simp [k, U, hnormx, hrβ, s]
    have hk2 : k x (!₂[-1] : State 1) = !₂[-s] := by
      ext i; fin_cases i; simp [k, U, hnormx, hrβ, s]
    have hs1 : 1 < s := one_lt_pow₀ (by linarith : 1 < T) (by decide)
    have hkn1 : ¬ ‖k x (!₂[1] : State 1)‖ ≤ 1 := by
      rw [hk1, norm_lp2_one, abs_of_pos hs_pos]; linarith
    have hkn2 : ¬ ‖k x (!₂[-1] : State 1)‖ ≤ 1 := by
      rw [hk2, norm_lp2_one, abs_neg, abs_of_pos hs_pos]; linarith
    have hfd_sum : fderiv ℝ V x (!₂[s]) + fderiv ℝ V x (!₂[-s]) = 0 := by
      rw [show (!₂[-s] : State 1) = -(!₂[s] : State 1) by ext i; fin_cases i; simp, map_neg]
      ring
    have hex_eq : extendedGenerator (0 : State 1 → State 1) k ν V x =
        (1 / 8 : ℝ) * ((V (x + !₂[s]) - V x - fderiv ℝ V x (!₂[s])) +
          (V (x + !₂[-s]) - V x - fderiv ℝ V x (!₂[-s]))) := by
      rw [extendedGenerator_def, dirac_smul_pair_setIntegral, setIntegral_dirac_of_mem _ ha1,
        setIntegral_dirac_of_mem _ ha2, ite_eq_right_iff.mpr fun h ↦ absurd h hkn1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkn2, hk1, hk2]
      simp only [Pi.zero_apply, map_zero, zero_add, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, smul_eq_mul]
      linarith [hfd_sum]
    have ht1 := radialLyapunov_state1_taylor_ge hp0 hp1 hs0 hrs1
    have ht2 := radialLyapunov_state1_taylor_ge hp0 hp1 (neg_ne_zero.mpr hs0) (by simpa using hrs1)
    simp only [abs_neg, neg_sq] at ht2
    have hrs_eq : r - |s| = T ^ (16 : ℕ) * (1 - T ^ (-(2 : ℝ))) := by
      rw [abs_of_pos hs_pos]
      have hT16 : T ^ (16 : ℕ) * T ^ (-(2 : ℝ)) = s := by
        rw [← Real.rpow_natCast T 16, ← Real.rpow_add hT0,
          show ((16 : ℕ) : ℝ) + -(2 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp [r]; linarith
    have h1mr_lb : (8 / 9 : ℝ) ≤ 1 - T ^ (-(2 : ℝ)) := by
      have hT2 : (9 : ℝ) ≤ T ^ (2 : ℝ) := by
        calc (9 : ℝ) = 3 ^ (2 : ℝ) := by norm_num
          _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hT3 (by norm_num)
      rw [Real.rpow_neg hT0.le]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 9) hT2]
    have hrpow_err : (1 - T ^ (-(2 : ℝ))) ^ (p - 2) ≤ (81 / 64 : ℝ) := by
      have h1 : (1 - T ^ (-(2 : ℝ))) ^ (p - 2) ≤ (8 / 9 : ℝ) ^ (p - 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1mr_lb (by norm_num [p])
      have h2 : (8 / 9 : ℝ) ^ (p - 2) ≤ (8 / 9 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [p])
      have h3 : (8 / 9 : ℝ) ^ (-2 : ℝ) = 81 / 64 := by
        rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      linarith
    have hrpow_rs : (r - |s|) ^ (p - 2) ≤ (81 / 64 : ℝ) * T ^ (-24 : ℝ) := by
      rw [hrs_eq, Real.mul_rpow (pow_nonneg hT0.le 16) (by linarith)]
      have h16 : (T ^ (16 : ℕ)) ^ (p - 2) = T ^ (-24 : ℝ) := by
        rw [← Real.rpow_natCast T 16, ← Real.rpow_mul hT0.le]; norm_num [p]
      rw [h16, mul_comm (81 / 64 : ℝ)]
      exact mul_le_mul_of_nonneg_left hrpow_err (Real.rpow_nonneg hT0.le _)
    have hT28 : s ^ 2 * T ^ (-24 : ℝ) = T ^ (4 : ℕ) := by
      dsimp [s]
      rw [← pow_mul, show (14 * 2 : ℕ) = 28 by decide, ← Real.rpow_natCast T 28,
        ← Real.rpow_add hT0, show ((28 : ℕ) : ℝ) + (-24 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hgen_lb :
        -(3 / 64 : ℝ) * T ^ (4 : ℕ) ≤ extendedGenerator (0 : State 1 → State 1) k ν V x := by
      have hneg : p * (p - 1) * s ^ 2 * (r - |s|) ^ (p - 2) ≥
          -(1 / 4 : ℝ) * ((81 / 64 : ℝ) * T ^ (4 : ℕ)) := by
        have h1 : -(1 / 4 : ℝ) * (s ^ 2 * (r - |s|) ^ (p - 2)) ≥
            -(1 / 4 : ℝ) * (s ^ 2 * ((81 / 64 : ℝ) * T ^ (-24 : ℝ))) :=
          mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hrpow_rs (sq_nonneg s)) (by norm_num)
        have heq1 : -(1 / 4 : ℝ) * (s ^ 2 * (r - |s|) ^ (p - 2)) =
            p * (p - 1) * s ^ 2 * (r - |s|) ^ (p - 2) := by norm_num [p]; ring
        have heq2 : -(1 / 4 : ℝ) * (s ^ 2 * ((81 / 64 : ℝ) * T ^ (-24 : ℝ))) =
            -(1 / 4 : ℝ) * ((81 / 64 : ℝ) * T ^ (4 : ℕ)) := by
          linear_combination -(1 / 4 : ℝ) * (81 / 64 : ℝ) * hT28
        linarith only [h1, heq1, heq2]
      have h81 : -(3 / 64 : ℝ) * T ^ (4 : ℕ) ≤
          (1 / 8 : ℝ) * (-(1 / 4 : ℝ) * ((81 / 64 : ℝ) * T ^ (4 : ℕ))) := by
        nlinarith only [pow_nonneg hT0.le 4]
      dsimp [x, V] at ht1 ht2 ⊢
      rw [hex_eq]
      linarith only [ht1, ht2, hneg, h81]
    have hVx : V x = 1 + T ^ (8 : ℕ) := by
      dsimp [V]
      rw [radialLyapunov_eq_of_one_lt_norm (isSmoothRadialLyapunovBase_smoothFlatRadialBase 1) p
        (by rw [hnormx]; exact hr1), hnormx, hrp]
    have hfVx : (1 / 16 : ℝ) * T ^ (4 : ℕ) ≤ f (V x) := by
      dsimp [f]
      rw [hC_val, show (p - 2 + 2 * β) / p = (1 / 2 : ℝ) by norm_num [p, β], hVx]
      have hT4 : (T ^ (8 : ℕ)) ^ (1 / 2 : ℝ) = T ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast T 8, ← Real.rpow_mul hT0.le,
          show ((8 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hrp := Real.rpow_le_rpow (pow_nonneg hT0.le 8)
        (by linarith : T ^ (8 : ℕ) ≤ 1 + T ^ (8 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [hT4] at hrp
      linarith only [hrp]
    have hgen_x := hgen x
    have hT_le_4 : T ≤ T ^ (4 : ℕ) := by
      have hT3_1 : (1 : ℝ) ≤ T ^ (3 : ℕ) := one_le_pow₀ (by linarith)
      have hpow : T ^ (4 : ℕ) = T * T ^ (3 : ℕ) := by ring
      nlinarith only [hT3, hT3_1, hpow]
    have hT_bd : 64 * C' + 1 ≤ T := le_max_right _ _
    linarith only [hgen_x, hgen_lb, hfVx, hT_le_4, hT_bd]
  exact ⟨hν_univ, hν_ang, hconst, hC_val, hnot⟩

end Papers.arxiv_2409_01720
