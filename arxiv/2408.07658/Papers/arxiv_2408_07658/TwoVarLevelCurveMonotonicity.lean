module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07658.TwoVarHyperbolicKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Level Curves and Double-Integral Identities for Two-Variable Gini Comparison

This module establishes the level-curve parametrization of $\Phi(x, y) = c$, partial derivatives
of $\Phi$ and $\Psi$, and the symmetric double-integral identity linking $\Psi(x, y) - \Phi(x, y)$
to $\mathrm{sech}^2$ kernels, supporting Section 2 of Richárd Grünwald and Zsolt Páles,
*Comparison of Gini means with fixed number of variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.giniCompSet_two_Icc_iff_forall_phi`: equivalence between
  $((r, s), (p, q)) \in \Gamma_2([a, b])$ and $\Phi(r u, s u) \le \Phi(p u, q u)$ on
  $(0, \tfrac{1}{2} \ln(b / a)]$.
* `Papers.arxiv_2408_07658.exists_unique_phi_level`: existence and uniqueness of a level parameter
  $d \ge 0$ solving $\Phi(m + d, m - d) = c$ for $0 < c \le \tanh m$.
* `Papers.arxiv_2408_07658.double_integral_identity`: representation of $\Psi(x, y) - \Phi(x, y)$
  as a weighted double integral over $[y, x]^2$.

## Source correspondence

* Section 2, level-curve monotonicity and differential calculus lemmas supporting Theorem 2.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u :=
    funext fun u ↦ Real.tanh_eq_sinh_div_cosh u
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hcne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp
  linarith

private theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

private theorem continuous_tanh : Continuous Real.tanh :=
  differentiable_tanh.continuous

private theorem strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos x) 2)

private theorem continuous_tanh_convexComb (a b : ℝ) :
    Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * a + θ * b) :=
  continuous_tanh.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

private theorem tendsto_inv_atTop_zero :
    Filter.Tendsto (fun z : ℝ ↦ z⁻¹) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹ + 1, fun z hz ↦ ?_⟩
  have hz_gt : ε⁻¹ < z := lt_of_lt_of_le (lt_add_one _) hz
  have hz_pos : 0 < z := lt_trans (inv_pos.mpr hε) hz_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hz_pos)]
  exact (inv_lt_comm₀ hz_pos hε).mpr hz_gt

private theorem log_cosh_eq_abs (z : ℝ) :
    Real.log (Real.cosh z) = |z| - Real.log 2 + Real.log (1 + Real.exp (-2 * |z|)) := by
  rw [← Real.cosh_abs z, Real.cosh_eq]
  have hsum : Real.exp |z| + Real.exp (-|z|) = Real.exp |z| * (1 + Real.exp (-2 * |z|)) := by
    have hmul : Real.exp |z| * Real.exp (-2 * |z|) = Real.exp (-|z|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have h1pos : 0 < 1 + Real.exp (-2 * |z|) := by positivity
  rw [hsum, Real.log_div (mul_pos (Real.exp_pos _) h1pos).ne' two_ne_zero,
    Real.log_mul (Real.exp_pos _).ne' h1pos.ne', Real.log_exp]
  ring

private theorem log_cosh_bounds (z : ℝ) :
    |z| - Real.log 2 ≤ Real.log (Real.cosh z) ∧ Real.log (Real.cosh z) ≤ |z| := by
  constructor
  · rw [log_cosh_eq_abs]
    have hlog_pos : 0 ≤ Real.log (1 + Real.exp (-2 * |z|)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-2 * |z|)])
    linarith
  · have hcosh_le : Real.cosh z ≤ Real.exp |z| := by
      rw [← Real.cosh_abs z, Real.cosh_eq]
      have hexp_le : Real.exp (-|z|) ≤ Real.exp |z| :=
        Real.exp_le_exp.mpr (by linarith [abs_nonneg z])
      linarith
    calc Real.log (Real.cosh z) ≤ Real.log (Real.exp |z|) :=
          Real.log_le_log (Real.cosh_pos z) hcosh_le
      _ = |z| := Real.log_exp |z|

private noncomputable def fLogCosh (t : ℝ) : ℝ :=
  Real.log (Real.cosh t)

private noncomputable def gXTanh (t : ℝ) : ℝ :=
  t * Real.tanh t

private theorem hasDerivAt_fLogCosh (t : ℝ) : HasDerivAt fLogCosh (Real.tanh t) t := by
  have hd := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  refine hd.congr_deriv ?_
  exact (Real.tanh_eq_sinh_div_cosh t).symm

private theorem hasDerivAt_gXTanh (t : ℝ) :
    HasDerivAt gXTanh (Real.tanh t + t * sechSq t) t := by
  have hd := (hasDerivAt_id t).mul (hasDerivAt_tanh t)
  refine hd.congr_deriv ?_
  simp [sechSq_def]

private theorem hasDerivAt_tanh_eq_sechSq (t : ℝ) :
    HasDerivAt Real.tanh (sechSq t) t :=
  (hasDerivAt_tanh t).congr_deriv (sechSq_def t).symm

private theorem hasDerivAt_tanh_add_mul_sechSq (t : ℝ) :
    HasDerivAt (fun u ↦ Real.tanh u + u * sechSq u) (kKer t * sechSq t) t := by
  have hsech : HasDerivAt sechSq (-2 * Real.tanh t * sechSq t) t := by
    have hpow : HasDerivAt (fun u ↦ Real.cosh u ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
      have hp := (hasDerivAt_pow 2 (Real.cosh t)).comp t (Real.hasDerivAt_cosh t)
      refine hp.congr_deriv ?_
      ring
    have hinv := hpow.inv (pow_ne_zero 2 (Real.cosh_pos t).ne')
    have heq : sechSq = fun u ↦ (Real.cosh u ^ 2)⁻¹ := by
      ext u; simp [sechSq_def, one_div]
    rw [heq]
    refine hinv.congr_deriv ?_
    have hcne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh t]
    field_simp
  have hmul := (hasDerivAt_id t).mul hsech
  have htot := (hasDerivAt_tanh_eq_sechSq t).add hmul
  refine htot.congr_deriv ?_
  simp only [id_eq, kKer_def, sechSq_def]
  ring

private theorem continuous_sechSq : Continuous sechSq := by
  have heq : sechSq = fun t ↦ 1 / Real.cosh t ^ 2 := funext sechSq_def
  rw [heq]
  exact continuous_const.div (Real.continuous_cosh.pow 2)
    fun t ↦ pow_ne_zero 2 (Real.cosh_pos t).ne'

private theorem sechSq_pos (t : ℝ) : 0 < sechSq t := by
  rw [sechSq_def]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos t) 2)

private theorem continuous_kKer : Continuous kKer := by
  have heq : kKer = fun t ↦ 2 * (1 - t * Real.tanh t) := funext kKer_def
  rw [heq]
  exact continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_tanh))

private theorem kKer_even (t : ℝ) : kKer (-t) = kKer t := by
  simp [kKer_def, Real.tanh_neg]

private theorem kKer_strictAntiOn_Ici : StrictAntiOn kKer (Set.Ici 0) := by
  have hd_on : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt kKer (-2 * (Real.tanh t + t * sechSq t)) t := by
    intro t _
    have hm := (hasDerivAt_const t (2 : ℝ)).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_gXTanh t))
    have heq : (fun u ↦ 2 * (1 - gXTanh u)) = kKer := by
      ext u; simp [gXTanh, kKer_def]
    rw [← heq]
    refine hm.congr_deriv ?_
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_kKer.continuousOn fun t ht ↦ ?_
  rw [(hd_on t ht).deriv]
  have hpos : 0 < Real.tanh t + t * sechSq t := by
    rw [interior_Ici] at ht
    have hth : 0 < Real.tanh t := by rw [← Real.tanh_zero]; exact strictMono_tanh ht
    have hmul : 0 < t * sechSq t := mul_pos ht (sechSq_pos t)
    linarith
  linarith


/-- Reduction of $((r, s), (p, q)) \in \Gamma_2([a, b])$ to the inequality
$\Phi(r u, s u) \le \Phi(p u, q u)$ for $u \in (0, \tfrac{{1}}{{2}} \ln(b / a)]$. -/
theorem giniCompSet_two_Icc_iff_forall_phi {a b r s p q : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Icc a b) ↔
      ∀ u ∈ Set.Ioc 0 ((1 / 2) * Real.log (b / a)),
        phi (r * u) (s * u) ≤ phi (p * u) (q * u) := by
  let U : ℝ := (1 / 2) * Real.log (b / a)
  have hmem_pair : ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      ∃ t > 0, ∃ u ∈ Set.Icc 0 U,
        (x 0 = t * Real.exp (-u) ∧ x 1 = t * Real.exp u) ∨
        (x 1 = t * Real.exp (-u) ∧ x 0 = t * Real.exp u) := by
    intro x hx
    have hx0_pos : 0 < x 0 := lt_of_lt_of_le ha (hx 0).1
    have hx1_pos : 0 < x 1 := lt_of_lt_of_le ha (hx 1).1
    let t : ℝ := Real.sqrt (x 0 * x 1)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos hx0_pos hx1_pos)
    rcases le_total (x 0) (x 1) with h01 | h10
    · let u : ℝ := (1 / 2) * Real.log (x 1 / x 0)
      have hu_nonneg : 0 ≤ u :=
        mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hx0_pos).mpr h01))
      have hu_le : u ≤ U := by
        have hdiv : x 1 / x 0 ≤ b / a :=
          div_le_div₀ (lt_trans ha hab).le (hx 1).2 ha (hx 0).1
        have hlog := Real.log_le_log (div_pos hx1_pos hx0_pos) hdiv
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      have hexp_u : Real.exp u = Real.sqrt (x 1 / x 0) := by
        rw [← Real.exp_log (Real.sqrt_pos.mpr (div_pos hx1_pos hx0_pos)),
          Real.log_sqrt (div_pos hx1_pos hx0_pos).le]
        congr 1; dsimp only [u]; ring
      have hx1_eq : x 1 = t * Real.exp u := by
        rw [hexp_u, ← Real.sqrt_mul (mul_pos hx0_pos hx1_pos).le]
        have heq : x 0 * x 1 * (x 1 / x 0) = x 1 * x 1 := by
          have hx0ne : x 0 ≠ 0 := hx0_pos.ne'
          field_simp
        rw [heq, Real.sqrt_mul_self hx1_pos.le]
      have hx0_eq : x 0 = t * Real.exp (-u) := by
        rw [Real.exp_neg, hexp_u, ← Real.sqrt_inv, ← Real.sqrt_mul (mul_pos hx0_pos hx1_pos).le]
        have heq : x 0 * x 1 * (x 1 / x 0)⁻¹ = x 0 * x 0 := by
          have hx0ne : x 0 ≠ 0 := hx0_pos.ne'
          have hx1ne : x 1 ≠ 0 := hx1_pos.ne'
          field_simp
        rw [heq, Real.sqrt_mul_self hx0_pos.le]
      exact ⟨t, ht_pos, u, ⟨hu_nonneg, hu_le⟩, Or.inl ⟨hx0_eq, hx1_eq⟩⟩
    · let u : ℝ := (1 / 2) * Real.log (x 0 / x 1)
      have hu_nonneg : 0 ≤ u :=
        mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hx1_pos).mpr h10))
      have hu_le : u ≤ U := by
        have hdiv : x 0 / x 1 ≤ b / a :=
          div_le_div₀ (lt_trans ha hab).le (hx 0).2 ha (hx 1).1
        have hlog := Real.log_le_log (div_pos hx0_pos hx1_pos) hdiv
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      have hexp_u : Real.exp u = Real.sqrt (x 0 / x 1) := by
        rw [← Real.exp_log (Real.sqrt_pos.mpr (div_pos hx0_pos hx1_pos)),
          Real.log_sqrt (div_pos hx0_pos hx1_pos).le]
        congr 1; dsimp only [u]; ring
      have hx0_eq : x 0 = t * Real.exp u := by
        rw [hexp_u, ← Real.sqrt_mul (mul_pos hx0_pos hx1_pos).le]
        have heq : x 0 * x 1 * (x 0 / x 1) = x 0 * x 0 := by
          have hx1ne : x 1 ≠ 0 := hx1_pos.ne'
          field_simp
        rw [heq, Real.sqrt_mul_self hx0_pos.le]
      have hx1_eq : x 1 = t * Real.exp (-u) := by
        rw [Real.exp_neg, hexp_u, ← Real.sqrt_inv, ← Real.sqrt_mul (mul_pos hx0_pos hx1_pos).le]
        have heq : x 0 * x 1 * (x 0 / x 1)⁻¹ = x 1 * x 1 := by
          have hx0ne : x 0 ≠ 0 := hx0_pos.ne'
          have hx1ne : x 1 ≠ 0 := hx1_pos.ne'
          field_simp
        rw [heq, Real.sqrt_mul_self hx1_pos.le]
      exact ⟨t, ht_pos, u, ⟨hu_nonneg, hu_le⟩, Or.inr ⟨hx1_eq, hx0_eq⟩⟩
  have hlog_U_pos : Real.exp (2 * U) = b / a := by
    have h2U : 2 * U = Real.log (b / a) := by dsimp only [U]; ring
    rw [h2U, Real.exp_log (div_pos (lt_trans ha hab) ha)]
  rw [mem_giniCompSet_iff]
  constructor
  · intro h u hu
    have hu_pos : 0 < u := hu.1
    have hu_le : u ≤ U := hu.2
    let t : ℝ := a * Real.exp u
    have ht_pos : 0 < t := mul_pos ha (Real.exp_pos u)
    have ht_neg_mem : t * Real.exp (-u) ∈ Set.Icc a b := by
      have heq : t * Real.exp (-u) = a := by
        dsimp only [t]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [heq]; exact ⟨le_rfl, hab.le⟩
    have ht_pos_mem : t * Real.exp u ∈ Set.Icc a b := by
      have heq : t * Real.exp u = a * Real.exp (2 * u) := by
        dsimp only [t]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [heq]
      constructor
      · exact le_mul_of_one_le_right ha.le (Real.one_le_exp (by linarith))
      · have hexp_le : Real.exp (2 * u) ≤ b / a := by
          rw [← hlog_U_pos]; exact Real.exp_le_exp.mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hexp_le ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at hmul
    have hmem : ∀ i : Fin 2, ![t * Real.exp (-u), t * Real.exp u] i ∈ Set.Icc a b := by
      intro i; fin_cases i
      · exact ht_neg_mem
      · exact ht_pos_mem
    have hle := h _ hmem
    have hscale :
        ![t * Real.exp (-u), t * Real.exp u] =
          fun i ↦ t * ![Real.exp (-u), Real.exp u] i := by
      ext i; fin_cases i <;> rfl
    have hx_pos : ∀ i : Fin 2, 0 < ![Real.exp (-u), Real.exp u] i := by
      intro i; fin_cases i <;> exact Real.exp_pos _
    rw [hscale, giniMean_homog (by omega) ht_pos hx_pos,
      giniMean_homog (by omega) ht_pos hx_pos] at hle
    have hle' := le_of_mul_le_mul_left hle ht_pos
    have hlog := Real.log_le_log (giniMean_pos (by omega) hx_pos) hle'
    rw [giniMean_two_exp_neg_pos, giniMean_two_exp_neg_pos] at hlog
    exact (mul_le_mul_iff_right₀ hu_pos).mp hlog
  · intro hphi x hx
    obtain ⟨t, ht_pos, u, hu, hxy⟩ := hmem_pair x hx
    have hx_eq_perm : ∃ σ : Equiv.Perm (Fin 2),
        x = (fun i ↦ t * ![Real.exp (-u), Real.exp u] i) ∘ σ := by
      rcases hxy with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · refine ⟨Equiv.refl (Fin 2), ?_⟩
        ext i; fin_cases i
        · exact h0
        · exact h1
      · refine ⟨Equiv.swap 0 1, ?_⟩
        ext i; fin_cases i
        · exact h0
        · exact h1
    obtain ⟨σ, hσ⟩ := hx_eq_perm
    have hy_pos : ∀ i : Fin 2, 0 < ![Real.exp (-u), Real.exp u] i := by
      intro i; fin_cases i <;> exact Real.exp_pos _
    rw [hσ, giniMean_comp_perm, giniMean_comp_perm,
      giniMean_homog (by omega) ht_pos hy_pos,
      giniMean_homog (by omega) ht_pos hy_pos]
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · have h1 : ![Real.exp (-0), Real.exp 0] = fun _ : Fin 2 ↦ (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [h1, giniMean_const (by omega) zero_lt_one, giniMean_const (by omega) zero_lt_one]
    · have hle_phi : phi (r * u) (s * u) ≤ phi (p * u) (q * u) := hphi u ⟨hu_pos, hu.2⟩
      have hmul_phi : u * phi (r * u) (s * u) ≤ u * phi (p * u) (q * u) :=
        mul_le_mul_of_nonneg_left hle_phi hu_pos.le
      rw [← giniMean_two_exp_neg_pos r s u, ← giniMean_two_exp_neg_pos p q u] at hmul_phi
      exact (Real.log_le_log_iff (giniMean_pos (by omega) hy_pos)
        (giniMean_pos (by omega) hy_pos)).mp hmul_phi

/-- Positivity $\Phi(x, y) > 0$ whenever $x + y > 0$. -/
theorem phi_pos_of_add_pos (x y : ℝ) (hxy : 0 < x + y) : 0 < phi x y := by
  rw [phi_eq_integral_tanh]
  have hneg : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
      Real.tanh ((1 - (1 - θ)) * y + (1 - θ) * x) +
        Real.tanh ((1 - θ) * y + θ * x) > 0 := by
    intro θ _
    have hsum : ((1 - (1 - θ)) * y + (1 - θ) * x) + ((1 - θ) * y + θ * x) = x + y := by ring
    have hgt : -((1 - θ) * y + θ * x) < (1 - (1 - θ)) * y + (1 - θ) * x := by linarith
    have hth := strictMono_tanh hgt
    rw [Real.tanh_neg] at hth
    linarith
  have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * y + θ * x) :=
    continuous_tanh_convexComb _ _
  have hcont_rev : Continuous fun θ : ℝ ↦ Real.tanh ((1 - (1 - θ)) * y + (1 - θ) * x) :=
    continuous_tanh.comp
      (((continuous_const.sub (continuous_const.sub continuous_id)).mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
  rw [hsplit]
  have hcomp : ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * y + θ * x) =
      ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * y + (1 - θ) * x) := by
    calc ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * y + θ * x)
        = ∫ θ in (1 - 1 / 2 : ℝ)..1 - 0, Real.tanh ((1 - θ) * y + θ * x) := by
            norm_num
      _ = ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - (1 - θ)) * y + (1 - θ) * x) :=
            (intervalIntegral.integral_comp_sub_left
              (fun θ : ℝ ↦ Real.tanh ((1 - θ) * y + θ * x)) (a := (0 : ℝ)) (b := 1 / 2) 1).symm
  rw [hcomp, add_comm, ← intervalIntegral.integral_add
    (hcont_rev.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable 0 (1 / 2))]
  refine intervalIntegral.integral_pos (by norm_num) (hcont_rev.add hcont).continuousOn
    (fun θ hθ ↦ (hneg θ ⟨hθ.1.le, hθ.2⟩).le)
    ⟨0, ⟨le_rfl, by norm_num⟩, hneg 0 ⟨le_rfl, by norm_num⟩⟩

/-- Strict anti-monotonicity of $d \mapsto \Phi(m + d, m - d)$ on $[0, \infty)$ for $m > 0$. -/
theorem phi_add_sub_strictAnti {m : ℝ} (hm : 0 < m) :
    StrictAntiOn (fun d : ℝ ↦ phi (m + d) (m - d)) (Set.Ici 0) := by
  have hF_int : ∀ d : ℝ, phi (m + d) (m - d) =
      ∫ t in (0 : ℝ)..1, (Real.tanh (m + t * d) + Real.tanh (m - t * d)) / 2 := by
    intro d
    rw [phi_eq_integral_tanh]
    have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * (m - d) + θ * (m + d)) :=
      continuous_tanh_convexComb _ _
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
    rw [hsplit]
    have h1 : ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - θ) * (m - d) + θ * (m + d)) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.tanh (m - t * d) := by
      have hsub : ∀ t : ℝ, Real.tanh (m - t * d) =
          Real.tanh ((1 - ((1 - t) / 2)) * (m - d) + ((1 - t) / 2) * (m + d)) := by
        intro t; congr 1; ring
      have hc1 := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ Real.tanh ((1 - x / 2) * (m - d) + (x / 2) * (m + d)))
        (a := (0 : ℝ)) (b := 1) 1
      have hc2 := intervalIntegral.integral_comp_div
        (fun θ : ℝ ↦ Real.tanh ((1 - θ) * (m - d) + θ * (m + d)))
        (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 1)
      simp only [zero_div, sub_self, sub_zero] at hc1 hc2
      have hc1' : ∫ t in (0 : ℝ)..1, Real.tanh (m - t * d) =
          ∫ t in (0 : ℝ)..1, Real.tanh ((1 - t / 2) * (m - d) + (t / 2) * (m + d)) := by
        calc ∫ t in (0 : ℝ)..1, Real.tanh (m - t * d)
            = ∫ t in (0 : ℝ)..1,
                Real.tanh ((1 - (1 - t) / 2) * (m - d) + ((1 - t) / 2) * (m + d)) :=
              intervalIntegral.integral_congr fun t _ ↦ hsub t
          _ = ∫ x in (0 : ℝ)..1, Real.tanh ((1 - x / 2) * (m - d) + (x / 2) * (m + d)) := hc1
      rw [hc1']
      have hc2' : ∫ t in (0 : ℝ)..1, Real.tanh ((1 - t / 2) * (m - d) + (t / 2) * (m + d)) =
          2 * ∫ θ in (0 : ℝ)..1 / 2, Real.tanh ((1 - θ) * (m - d) + θ * (m + d)) := by
        simpa [nsmul_eq_mul] using hc2
      linarith
    have h2 : ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * (m - d) + θ * (m + d)) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.tanh (m + t * d) := by
      have hsub : ∀ t : ℝ, Real.tanh (m + t * d) =
          Real.tanh ((1 - (1 + t) / 2) * (m - d) + ((1 + t) / 2) * (m + d)) := by
        intro t; congr 1; ring
      have hc1 := intervalIntegral.integral_comp_add_left
        (fun x : ℝ ↦ Real.tanh ((1 - x / 2) * (m - d) + (x / 2) * (m + d)))
        (a := (0 : ℝ)) (b := 1) 1
      have hc2 := intervalIntegral.integral_comp_div
        (fun θ : ℝ ↦ Real.tanh ((1 - θ) * (m - d) + θ * (m + d)))
        (by norm_num : (2 : ℝ) ≠ 0) (a := (1 : ℝ)) (b := 2)
      have hc1' : ∫ t in (0 : ℝ)..1, Real.tanh (m + t * d) =
          ∫ x in (1 : ℝ)..2, Real.tanh ((1 - x / 2) * (m - d) + (x / 2) * (m + d)) := by
        calc ∫ t in (0 : ℝ)..1, Real.tanh (m + t * d)
            = ∫ t in (0 : ℝ)..1,
                Real.tanh ((1 - (1 + t) / 2) * (m - d) + ((1 + t) / 2) * (m + d)) :=
              intervalIntegral.integral_congr fun t _ ↦ hsub t
          _ = ∫ x in (1 : ℝ)..2, Real.tanh ((1 - x / 2) * (m - d) + (x / 2) * (m + d)) := by
              simpa [add_zero, one_add_one_eq_two] using hc1
      rw [hc1']
      have hc2' : ∫ x in (1 : ℝ)..2, Real.tanh ((1 - x / 2) * (m - d) + (x / 2) * (m + d)) =
          2 * ∫ θ in (1 / 2 : ℝ)..1, Real.tanh ((1 - θ) * (m - d) + θ * (m + d)) := by
        simpa [nsmul_eq_mul] using hc2
      linarith
    rw [h1, h2, ← mul_add, ← intervalIntegral.integral_add]
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    · exact (continuous_tanh.comp
        (continuous_const.sub (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    · exact (continuous_tanh.comp
        (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hker_strict : StrictAntiOn (fun z : ℝ ↦ (Real.tanh (m + z) + Real.tanh (m - z)) / 2)
      (Set.Ici 0) := by
    have hd_on : ∀ z ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt (fun u : ℝ ↦ (Real.tanh (m + u) + Real.tanh (m - u)) / 2)
          ((sechSq (m + z) - sechSq (m - z)) / 2) z := by
      intro z _
      have hda : HasDerivAt (fun u ↦ Real.tanh (m + u)) (sechSq (m + z)) z := by
        have hlin : HasDerivAt (fun u ↦ m + u) 1 z :=
          ((hasDerivAt_const z m).add (hasDerivAt_id z)).congr_deriv (by simp)
        exact ((hasDerivAt_tanh_eq_sechSq (m + z)).comp z hlin).congr_deriv (by simp)
      have hds : HasDerivAt (fun u ↦ Real.tanh (m - u)) (-sechSq (m - z)) z := by
        have hlin : HasDerivAt (fun u ↦ m - u) (-1) z :=
          ((hasDerivAt_const z m).sub (hasDerivAt_id z)).congr_deriv (by simp)
        exact ((hasDerivAt_tanh_eq_sechSq (m - z)).comp z hlin).congr_deriv (by ring)
      exact ((hda.add hds).div_const 2).congr_deriv (by ring)
    have hcont_k : Continuous fun z : ℝ ↦ (Real.tanh (m + z) + Real.tanh (m - z)) / 2 :=
      ((continuous_tanh.comp (continuous_const.add continuous_id)).add
        (continuous_tanh.comp (continuous_const.sub continuous_id))).div_const 2
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont_k.continuousOn fun z hz ↦ ?_
    rw [(hd_on z hz).deriv]
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := hz
    have hcosh_lt : Real.cosh (m - z) < Real.cosh (m + z) := by
      rw [Real.cosh_lt_cosh, abs_of_pos (add_pos hm hz_pos), abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hsech_lt : sechSq (m + z) < sechSq (m - z) := by
      rw [sechSq_def, sechSq_def, one_div_lt_one_div (pow_pos (Real.cosh_pos _) 2)
        (pow_pos (Real.cosh_pos _) 2)]
      exact pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos _).le two_ne_zero
    linarith
  intro d₁ hd₁ d₂ hd₂ h12
  dsimp only
  rw [hF_int d₁, hF_int d₂]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one ?_ ?_ (fun t ht ↦ ?_) ?_
  · exact (((continuous_tanh.comp (continuous_const.add (continuous_id.mul continuous_const))).add
      (continuous_tanh.comp
        (continuous_const.sub (continuous_id.mul continuous_const)))).div_const 2).continuousOn
  · exact (((continuous_tanh.comp (continuous_const.add (continuous_id.mul continuous_const))).add
      (continuous_tanh.comp
        (continuous_const.sub (continuous_id.mul continuous_const)))).div_const 2).continuousOn
  · have ht0 : 0 ≤ t := ht.1.le
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · exact (hker_strict (mul_nonneg ht0 hd₁) (mul_nonneg ht0 hd₂)
        (mul_lt_mul_of_pos_left h12 ht_pos)).le
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa only [one_mul] using hker_strict hd₁ hd₂ h12

/-- Continuity of $d \mapsto \Phi(m + d, m - d)$ for fixed $m \in \mathbb{{R}}$. -/
theorem phi_add_sub_continuous (m : ℝ) :
    Continuous fun d : ℝ ↦ phi (m + d) (m - d) := by
  have heq : (fun d : ℝ ↦ phi (m + d) (m - d)) =
      fun d : ℝ ↦ ∫ θ in (0 : ℝ)..1, Real.tanh ((1 - θ) * (m - d) + θ * (m + d)) :=
    funext fun d ↦ phi_eq_integral_tanh (m + d) (m - d)
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have hcont_arg : Continuous fun z : ℝ × ℝ ↦ (1 - z.2) * (m - z.1) + z.2 * (m + z.1) :=
    ((continuous_const.sub continuous_snd).mul (continuous_const.sub continuous_fst)).add
      (continuous_snd.mul (continuous_const.add continuous_fst))
  exact continuous_tanh.comp hcont_arg

/-- Asymptotic decay $\lim_{{d \to \infty}} \Phi(m + d, m - d) = 0$. -/
theorem phi_add_sub_tendsto_zero {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun d : ℝ ↦ phi (m + d) (m - d)) Filter.atTop (nhds 0) := by
  have hlim_sub : Filter.Tendsto
      (fun d : ℝ ↦ (fLogCosh (m + d) - fLogCosh (m - d)) / (2 * d)) Filter.atTop (nhds 0) := by
    have hbound : ∀ d ≥ |m| + 1, |(fLogCosh (m + d) - fLogCosh (m - d)) / (2 * d)| ≤
        (|m| + Real.log 2) / d := by
      intro d hd
      have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
      rw [abs_div, abs_of_pos (mul_pos two_pos hd_pos)]
      have h1 := log_cosh_bounds (m + d)
      have h2 := log_cosh_bounds (m - d)
      have hdiff_hi : fLogCosh (m + d) - fLogCosh (m - d) ≤
          |m + d| - (|m - d| - Real.log 2) := sub_le_sub h1.2 h2.1
      have hdiff_lo : |m + d| - Real.log 2 - |m - d| ≤
          fLogCosh (m + d) - fLogCosh (m - d) := sub_le_sub h1.1 h2.2
      have htri1 : |m + d| - |m - d| ≤ 2 * |m| := by
        have h1' : |m + d| ≤ |m| + d := by
          calc |m + d| ≤ |m| + |d| := abs_add_le m d
            _ = |m| + d := by rw [abs_of_pos hd_pos]
        have h2' : d - |m| ≤ |m - d| := by
          calc d - |m| = |d| - |m| := by rw [abs_of_pos hd_pos]
            _ ≤ |d - m| := abs_sub_abs_le_abs_sub d m
            _ = |m - d| := abs_sub_comm d m
        linarith
      have htri2 : -(2 * |m|) ≤ |m + d| - |m - d| := by
        have h1' : d - |m| ≤ |m + d| := by
          calc d - |m| = |d| - |-m| := by rw [abs_of_pos hd_pos, abs_neg]
            _ ≤ |d - (-m)| := abs_sub_abs_le_abs_sub d (-m)
            _ = |m + d| := by congr 1; ring
        have h2' : |m - d| ≤ |m| + d := by
          calc |m - d| ≤ |m| + |d| := abs_sub m d
            _ = |m| + d := by rw [abs_of_pos hd_pos]
        linarith
      have habs_diff : |fLogCosh (m + d) - fLogCosh (m - d)| ≤ 2 * (|m| + Real.log 2) := by
        rw [abs_le]
        constructor <;> linarith [Real.log_pos one_lt_two]
      calc |fLogCosh (m + d) - fLogCosh (m - d)| / (2 * d)
          ≤ (2 * (|m| + Real.log 2)) / (2 * d) :=
            div_le_div_of_nonneg_right habs_diff (by positivity)
        _ = (|m| + Real.log 2) / d := by
            have hdne : d ≠ 0 := hd_pos.ne'
            field_simp
    have hlim0 : Filter.Tendsto (fun d : ℝ ↦ (|m| + Real.log 2) / d) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := |m| + Real.log 2)).mul tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
    filter_upwards [Filter.eventually_ge_atTop (|m| + 1)] with d hd
    exact hbound d hd
  refine hlim_sub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with d hd
  have hne : m + d ≠ m - d := by intro h; linarith
  rw [phi_of_ne hne, fLogCosh, fLogCosh]
  have hsub : m + d - (m - d) = 2 * d := by ring
  rw [hsub]

/-- Unique level-curve parametrization $\Phi(m + d, m - d) = c$ for $0 < c \le \tanh m$. -/
theorem exists_unique_phi_level {m c : ℝ} (hm : 0 < m)
    (hc_pos : 0 < c) (hc_le : c ≤ Real.tanh m) :
    ∃! d : ℝ, 0 ≤ d ∧ phi (m + d) (m - d) = c := by
  have h0 : c ≤ phi (m + 0) (m - 0) := by
    simpa [phi_self] using hc_le
  have hcont : ContinuousOn (fun d : ℝ ↦ phi (m + d) (m - d)) (Set.Ici 0) :=
    (phi_add_sub_continuous m).continuousOn
  have hanti := phi_add_sub_strictAnti hm
  have hev : ∀ᶠ D in Filter.atTop, phi (m + D) (m - D) < c ∧ 0 < D :=
    ((phi_add_sub_tendsto_zero hm).eventually (Iio_mem_nhds hc_pos)).and
      (Filter.eventually_gt_atTop 0)
  obtain ⟨D, hD_lt, hD_pos⟩ := hev.exists
  have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := D) hD_pos.le
    (hcont.mono (Set.Icc_subset_Ici_self))
  obtain ⟨d, hd_mem, hd_eq⟩ := hivt ⟨hD_lt.le, h0⟩
  refine ⟨d, ⟨hd_mem.1, hd_eq⟩, ?_⟩
  intro d' ⟨hd', hd'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_phi : phi (m + d) (m - d) < phi (m + d') (m - d') := hanti hd' hd_mem.1 hlt
    linarith
  · have hgt_phi : phi (m + d') (m - d') < phi (m + d) (m - d) := hanti hd_mem.1 hd' hgt
    linarith

private theorem integral_neg_of_le_of_lt {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : Continuous f) (hle : ∀ t ∈ Set.Icc a b, f t ≤ 0) (hc : ∃ c ∈ Set.Icc a b, f c < 0) :
    ∫ t in a..b, f t < 0 := by
  rw [← neg_pos, ← intervalIntegral.integral_neg]
  obtain ⟨c, hc_mem, hc_lt⟩ := hc
  exact intervalIntegral.integral_pos hab hf.neg.continuousOn
    (fun t ht ↦ neg_nonneg.mpr (hle t ⟨ht.1.le, ht.2⟩)) ⟨c, hc_mem, neg_pos.mpr hc_lt⟩

/-- Negativity of the symmetric double integral of $\mathrm{{sech}}^2(t)\,\mathrm{{sech}}^2(s)$
over $[y, x]^2$ when $x + y > 0$ and $y < x$. -/
theorem double_integral_symm_neg_of_pos_sum {y x : ℝ}
    (hyx : y < x) (hsum : 0 < x + y) :
    ∫ t in y..x, ∫ s in y..x, (t - s) * (kKer t - kKer s) * sechSq t * sechSq s < 0 := by
  let F : ℝ → ℝ → ℝ := fun t s ↦ (t - s) * (kKer t - kKer s) * sechSq t * sechSq s
  have hF_symm : ∀ t s : ℝ, F s t = F t s := fun t s ↦ by dsimp only [F]; ring
  have hF_cont : Continuous F.uncurry :=
    (((continuous_fst.sub continuous_snd).mul
      ((continuous_kKer.comp continuous_fst).sub (continuous_kKer.comp continuous_snd))).mul
      (continuous_sechSq.comp continuous_fst)).mul (continuous_sechSq.comp continuous_snd)
  have hneg_lt : ∀ t s : ℝ, 0 ≤ s → s < t → F t s < 0 := by
    intro t s hs hst
    have hk : kKer t < kKer s := kKer_strictAntiOn_Ici hs (hs.trans hst.le) hst
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr hst) (sub_neg.mpr hk)) (sechSq_pos t)) (sechSq_pos s)
  have hsq_pos_neg : ∀ {u v : ℝ}, 0 ≤ u → u < v → ∫ t in u..v, ∫ s in u..v, F t s < 0 := by
    intro u v hu huv
    have hint_outer : Continuous fun t : ℝ ↦ ∫ s in u..v, F t s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont u v
    refine integral_neg_of_le_of_lt huv hint_outer (fun t ht ↦ ?_) ⟨v, ⟨huv.le, le_rfl⟩, ?_⟩
    · rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg huv.le fun s hs ↦ neg_nonneg.mpr ?_
      rcases lt_trichotomy t s with hts | rfl | hst
      · rw [← hF_symm]; exact (hneg_lt s t (hu.trans ht.1) hts).le
      · dsimp only [F]; ring_nf; exact le_rfl
      · exact (hneg_lt t s (hu.trans hs.1) hst).le
    · refine integral_neg_of_le_of_lt huv (hF_cont.comp (continuous_const.prodMk continuous_id))
        (fun s hs ↦ ?_) ⟨u, ⟨le_rfl, huv.le⟩, hneg_lt v u hu huv⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hsv
      · dsimp only [F]; ring_nf; exact le_rfl
      · exact (hneg_lt v s (hu.trans hs.1) hsv).le
  by_cases hy0 : 0 ≤ y
  · exact hsq_pos_neg hy0 hyx
  · push Not at hy0
    let a : ℝ := -y
    have ha_pos : 0 < a := neg_pos.mpr hy0
    have hax : a < x := by dsimp only [a]; linarith
    have hya : y = -a := by dsimp only [a]; ring
    have hint_outer_neg : Continuous fun t : ℝ ↦ ∫ s in (-a)..a, F t s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont (-a) a
    have hsplit_inner : ∀ t : ℝ,
        ∫ s in (-a)..x, F t s = (∫ s in (-a)..a, F t s) + ∫ s in a..x, F t s := by
      intro t
      have hFt : Continuous fun s : ℝ ↦ F t s :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hFt.intervalIntegrable (-a) a) (hFt.intervalIntegrable a x)).symm
    have hsplit_outer :
        ∫ t in (-a)..x, ∫ s in (-a)..x, F t s =
          ((∫ t in (-a)..a, ∫ s in (-a)..a, F t s) +
            (∫ t in (-a)..a, ∫ s in a..x, F t s)) +
          ((∫ t in a..x, ∫ s in (-a)..a, F t s) +
            (∫ t in a..x, ∫ s in a..x, F t s)) := by
      have hint_outer_ax : Continuous fun t : ℝ ↦ ∫ s in a..x, F t s :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont a x
      have htot : Continuous fun t ↦ ∫ s in (-a)..x, F t s :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont (-a) x
      rw [← intervalIntegral.integral_add_adjacent_intervals (htot.intervalIntegrable (-a) a)
        (htot.intervalIntegrable a x)]
      simp_rw [hsplit_inner]
      rw [intervalIntegral.integral_add (hint_outer_neg.intervalIntegrable (-a) a)
        (hint_outer_ax.intervalIntegrable (-a) a),
        intervalIntegral.integral_add (hint_outer_neg.intervalIntegrable a x)
        (hint_outer_ax.intervalIntegrable a x)]
    have hcross : ∫ t in (-a)..a, ∫ s in a..x, F t s = ∫ t in a..x, ∫ s in (-a)..a, F t s := by
      have hint_on : MeasureTheory.IntegrableOn F.uncurry
          (Set.uIoc (-a) a ×ˢ Set.uIoc a x) MeasureTheory.volume :=
        (hF_cont.continuousOn.integrableOn_compact
          ((isCompact_uIcc).prod (isCompact_uIcc))).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      have hsw := MeasureTheory.intervalIntegral_intervalIntegral_swap hint_on
      exact hsw.trans (intervalIntegral.integral_congr fun t _ ↦
        intervalIntegral.integral_congr fun s _ ↦ hF_symm t s)
    have hsq1_zero : ∫ t in (-a)..a, ∫ s in (-a)..a, F t s = 0 := by
      let G : ℝ → ℝ → ℝ := fun t s ↦ (t - s) * kKer t * sechSq t * sechSq s
      have hG_cont : Continuous G.uncurry :=
        (((continuous_fst.sub continuous_snd).mul (continuous_kKer.comp continuous_fst)).mul
          (continuous_sechSq.comp continuous_fst)).mul (continuous_sechSq.comp continuous_snd)
      have hG_odd : ∀ t s : ℝ, G (-t) (-s) = -G t s := fun t s ↦ by
        simp only [G, kKer_even, sechSq_def, Real.cosh_neg]
        ring
      have hG_zero : ∫ t in (-a)..a, ∫ s in (-a)..a, G t s = 0 := by
        have h1 : ∫ t in (-a)..a, ∫ s in (-a)..a, G t s =
            ∫ t in (-a)..a, ∫ s in (-a)..a, G (-t) s := by
          have h := (intervalIntegral.integral_comp_neg
            (fun t ↦ ∫ s in (-a)..a, G t s) (a := -a) (b := a)).symm
          simpa using h
        have h2 : ∀ t : ℝ, ∫ s in (-a)..a, G (-t) s = -∫ s in (-a)..a, G t s := by
          intro t
          have hs : ∫ s in (-a)..a, G (-t) s = ∫ s in (-a)..a, G (-t) (-s) := by
            have h := (intervalIntegral.integral_comp_neg (fun s ↦ G (-t) s)
              (a := -a) (b := a)).symm
            simpa only [a, neg_neg] using h
          calc ∫ s in (-a)..a, G (-t) s
              = ∫ s in (-a)..a, G (-t) (-s) := hs
            _ = ∫ s in (-a)..a, -G t s := intervalIntegral.integral_congr fun s _ ↦ hG_odd t s
            _ = -∫ s in (-a)..a, G t s := intervalIntegral.integral_neg
        have h3 : ∫ t in (-a)..a, ∫ s in (-a)..a, G t s =
            -∫ t in (-a)..a, ∫ s in (-a)..a, G t s := by
          calc ∫ t in (-a)..a, ∫ s in (-a)..a, G t s
              = ∫ t in (-a)..a, ∫ s in (-a)..a, G (-t) s := h1
            _ = ∫ t in (-a)..a, -∫ s in (-a)..a, G t s :=
                intervalIntegral.integral_congr fun t _ ↦ h2 t
            _ = -∫ t in (-a)..a, ∫ s in (-a)..a, G t s := intervalIntegral.integral_neg
        linarith
      have hF_G : ∀ t s : ℝ, F t s = G t s + G s t := fun t s ↦ by dsimp only [F, G]; ring
      have hint_G_on : MeasureTheory.IntegrableOn G.uncurry
          (Set.uIoc (-a) a ×ˢ Set.uIoc (-a) a) MeasureTheory.volume :=
        (hG_cont.continuousOn.integrableOn_compact
          ((isCompact_uIcc).prod (isCompact_uIcc))).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      have hG_swap : ∫ t in (-a)..a, ∫ s in (-a)..a, G s t =
          ∫ t in (-a)..a, ∫ s in (-a)..a, G t s :=
        (MeasureTheory.intervalIntegral_intervalIntegral_swap hint_G_on).symm
      have hinner_add : ∀ t : ℝ, ∫ s in (-a)..a, F t s =
          (∫ s in (-a)..a, G t s) + ∫ s in (-a)..a, G s t := by
        intro t
        simp_rw [hF_G t]
        exact intervalIntegral.integral_add
          ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-a) a)
          ((hG_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-a) a)
      simp_rw [hinner_add]
      have ho1 : Continuous fun t : ℝ ↦ ∫ s in (-a)..a, G t s ∂MeasureTheory.volume :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont (-a) a
      have hG_flip_cont : Continuous fun p : ℝ × ℝ ↦ G p.2 p.1 :=
        hG_cont.comp continuous_swap
      have ho2 : Continuous fun t : ℝ ↦ ∫ s in (-a)..a, G s t ∂MeasureTheory.volume :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_flip_cont (-a) a
      rw [intervalIntegral.integral_add (ho1.intervalIntegrable (-a) a)
        (ho2.intervalIntegrable (-a) a), hG_swap, hG_zero, add_zero]
    have hrect_neg : ∀ t ∈ Set.Icc a x, ∀ s ∈ Set.Icc (-a) a, F t s ≤ 0 := by
      intro t ht s hs
      have hts : s ≤ t := hs.2.trans ht.1
      have habs_le : |s| ≤ t := (abs_le.mpr hs).trans ht.1
      have hke : kKer s = kKer |s| := by
        rcases le_total 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0]
        · rw [abs_of_nonpos hs0, kKer_even]
      have hk : kKer t ≤ kKer s := by
        rw [hke]
        exact kKer_strictAntiOn_Ici.antitoneOn (abs_nonneg s) ((abs_nonneg s).trans habs_le) habs_le
      have hprod1 : (t - s) * (kKer t - kKer s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) (sub_nonpos.mpr hk)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hprod1 (sechSq_pos t).le) (sechSq_pos s).le
    have hrect_strict : ∫ t in a..x, ∫ s in (-a)..a, F t s < 0 := by
      refine integral_neg_of_le_of_lt hax hint_outer_neg (fun t ht ↦ ?_) ⟨x, ⟨hax.le, le_rfl⟩, ?_⟩
      · rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          neg_nonneg.mpr (hrect_neg t ht s hs)
      · exact integral_neg_of_le_of_lt (by linarith)
          (hF_cont.comp (continuous_const.prodMk continuous_id))
          (fun s hs ↦ hrect_neg x ⟨hax.le, le_rfl⟩ s hs)
          ⟨0, ⟨by linarith, by linarith⟩, hneg_lt x 0 le_rfl (by linarith)⟩
    have hsq2_neg : ∫ t in a..x, ∫ s in a..x, F t s < 0 := hsq_pos_neg ha_pos.le hax
    rw [hya, hsplit_outer, hsq1_zero, hcross]
    linarith

/-- Strict monotonicity of $x \mapsto \Phi(x, y)$ for each fixed $y \in \mathbb{{R}}$. -/
theorem phi_strictMono_left (y : ℝ) : StrictMono (fun x : ℝ ↦ phi x y) := by
  intro x₁ x₂ h12
  dsimp only
  rw [phi_eq_integral_tanh x₁ y, phi_eq_integral_tanh x₂ y]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one ?_ ?_ (fun θ hθ ↦ ?_) ?_
  · exact (continuous_tanh_convexComb _ _).continuousOn
  · exact (continuous_tanh_convexComb _ _).continuousOn
  · exact strictMono_tanh.monotone (by nlinarith [hθ.1.le, hθ.2])
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using strictMono_tanh h12⟩

/-- Joint continuity of $(x, y) \mapsto \Phi(x, y)$ on $\mathbb{{R}}^2$. -/
theorem phi_continuous : Continuous (Function.uncurry phi) := by
  have heq : Function.uncurry phi =
      fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, Real.tanh ((1 - θ) * p.2 + θ * p.1) := by
    ext ⟨x, y⟩
    exact phi_eq_integral_tanh x y
  rw [heq]
  have hcont : Continuous fun z : (ℝ × ℝ) × ℝ ↦
      Real.tanh ((1 - z.2) * z.1.2 + z.2 * z.1.1) :=
    continuous_tanh.comp
      (((continuous_const.sub continuous_snd).mul (continuous_snd.comp continuous_fst)).add
        (continuous_snd.mul (continuous_fst.comp continuous_fst)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

/-- Partial derivative of $\Phi(x, y)$ with respect to $x$ for $y < x$. -/
theorem phi_partial_x_hasDerivAt {x y : ℝ} (hyx : y < x) :
    HasDerivAt (fun t : ℝ ↦ phi t y)
      ((Real.tanh x - phi x y) / (x - y)) x := by
  have hne : x ≠ y := hyx.ne'
  have heq : (fun t : ℝ ↦ phi t y) =ᶠ[nhds x]
      fun t : ℝ ↦ (fLogCosh t - fLogCosh y) / (t - y) := by
    filter_upwards [Ioi_mem_nhds hyx] with t ht
    rw [phi_of_ne ht.ne', fLogCosh, fLogCosh]
  have hd : HasDerivAt (fun t : ℝ ↦ (fLogCosh t - fLogCosh y) / (t - y))
      (((Real.tanh x - 0) * (x - y) - (fLogCosh x - fLogCosh y) * 1) / (x - y) ^ 2) x :=
    ((hasDerivAt_fLogCosh x).sub (hasDerivAt_const x _)).div
      (((hasDerivAt_id x).sub (hasDerivAt_const x y)).congr_deriv (by ring))
      (sub_ne_zero.mpr hne)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [phi_of_ne hne, fLogCosh, fLogCosh]
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

/-- Partial derivative of $\Phi(x, y)$ with respect to $y$ for $y < x$. -/
theorem phi_partial_y_hasDerivAt {x y : ℝ} (hyx : y < x) :
    HasDerivAt (fun s : ℝ ↦ phi x s)
      ((phi x y - Real.tanh y) / (x - y)) y := by
  have hne : x ≠ y := hyx.ne'
  have hne' : y ≠ x := hyx.ne
  have heq' : (fun s : ℝ ↦ phi x s) =ᶠ[nhds y]
      fun s : ℝ ↦ (fLogCosh s - fLogCosh x) / (s - x) := by
    filter_upwards [Iio_mem_nhds hyx] with s hs
    rw [phi_symm x s, phi_of_ne hs.ne, fLogCosh, fLogCosh]
  have hd : HasDerivAt (fun s : ℝ ↦ (fLogCosh s - fLogCosh x) / (s - x))
      (((Real.tanh y - 0) * (y - x) - (fLogCosh y - fLogCosh x) * 1) / (y - x) ^ 2) y :=
    ((hasDerivAt_fLogCosh y).sub (hasDerivAt_const y _)).div
      (((hasDerivAt_id y).sub (hasDerivAt_const y x)).congr_deriv (by ring))
      (sub_ne_zero.mpr hne')
  refine (hd.congr_of_eventuallyEq heq').congr_deriv ?_
  rw [phi_of_ne hne, fLogCosh, fLogCosh]
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : y - x = -(x - y) := by ring
  rw [hsub']
  field_simp
  ring

/-- Strict bound $\Phi(x, y) < \tanh x$ when $y < x$. -/
theorem phi_lt_tanh_left {x y : ℝ} (hyx : y < x) : phi x y < Real.tanh x := by
  rw [phi_eq_integral_tanh]
  have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * y + θ * x) :=
    continuous_tanh_convexComb _ _
  have hconst : Real.tanh x = ∫ _ in (0 : ℝ)..1, Real.tanh x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hcont.continuousOn continuousOn_const (fun θ hθ ↦ ?_) ?_
  · exact strictMono_tanh.monotone (by nlinarith [hθ.1.le, hθ.2])
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using strictMono_tanh hyx⟩

/-- Strict bound $\tanh y < \Phi(x, y)$ when $y < x$. -/
theorem tanh_lt_phi_right {x y : ℝ} (hyx : y < x) : Real.tanh y < phi x y := by
  rw [phi_eq_integral_tanh]
  have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * y + θ * x) :=
    continuous_tanh_convexComb _ _
  have hconst : Real.tanh y = ∫ _ in (0 : ℝ)..1, Real.tanh y := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuousOn_const hcont.continuousOn (fun θ hθ ↦ ?_) ?_
  · exact strictMono_tanh.monotone (by nlinarith [hθ.1.le, hθ.2])
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using strictMono_tanh hyx⟩

/-- Partial derivative of $\Psi(x, y)$ with respect to $x$ for $y < x$. -/
theorem psi_partial_x_hasDerivAt {x y : ℝ} (hyx : y < x) :
    HasDerivAt (fun t : ℝ ↦ psi t y)
      ((Real.tanh x + x * sechSq x - psi x y) / (x - y)) x := by
  have hne : x ≠ y := hyx.ne'
  have heq : (fun t : ℝ ↦ psi t y) =ᶠ[nhds x]
      fun t : ℝ ↦ (gXTanh t - gXTanh y) / (t - y) := by
    filter_upwards [Ioi_mem_nhds hyx] with t ht
    rw [psi_of_ne ht.ne', gXTanh, gXTanh]
  have hd : HasDerivAt (fun t : ℝ ↦ (gXTanh t - gXTanh y) / (t - y))
      (((Real.tanh x + x * sechSq x - 0) * (x - y) -
        (gXTanh x - gXTanh y) * 1) / (x - y) ^ 2) x :=
    ((hasDerivAt_gXTanh x).sub (hasDerivAt_const x _)).div
      (((hasDerivAt_id x).sub (hasDerivAt_const x y)).congr_deriv (by ring))
      (sub_ne_zero.mpr hne)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [psi_of_ne hne, gXTanh, gXTanh]
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

/-- Partial derivative of $\Psi(x, y)$ with respect to $y$ for $y < x$. -/
theorem psi_partial_y_hasDerivAt {x y : ℝ} (hyx : y < x) :
    HasDerivAt (fun s : ℝ ↦ psi x s)
      ((psi x y - (Real.tanh y + y * sechSq y)) / (x - y)) y := by
  have hne : x ≠ y := hyx.ne'
  have hne' : y ≠ x := hyx.ne
  have heq : (fun s : ℝ ↦ psi x s) =ᶠ[nhds y]
      fun s : ℝ ↦ (gXTanh s - gXTanh x) / (s - x) := by
    filter_upwards [Iio_mem_nhds hyx] with s hs
    rw [psi_symm x s, psi_of_ne hs.ne, gXTanh, gXTanh]
  have hd : HasDerivAt (fun s : ℝ ↦ (gXTanh s - gXTanh x) / (s - x))
      (((Real.tanh y + y * sechSq y - 0) * (y - x) -
        (gXTanh y - gXTanh x) * 1) / (y - x) ^ 2) y :=
    ((hasDerivAt_gXTanh y).sub (hasDerivAt_const y _)).div
      (((hasDerivAt_id y).sub (hasDerivAt_const y x)).congr_deriv (by ring))
      (sub_ne_zero.mpr hne')
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [psi_of_ne hne, gXTanh, gXTanh]
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : y - x = -(x - y) := by ring
  rw [hsub']
  field_simp
  ring

/-- Double-integral representation of $\Psi(x, y) - \Phi(x, y)$ over $[y, x]^2$. -/
theorem double_integral_identity {x y : ℝ} (hyx : y < x) :
    ∫ t in y..x, ∫ s in y..x, (t - s) * (kKer t - kKer s) * sechSq t * sechSq s =
      2 * (x - y) *
        ((Real.tanh x + x * sechSq x - psi x y) * (phi x y - Real.tanh y) -
         (psi x y - (Real.tanh y + y * sechSq y)) * (Real.tanh x - phi x y)) := by
  let f : ℝ → ℝ := Real.tanh
  let g : ℝ → ℝ := fun z ↦ Real.tanh z + z * sechSq z
  have hf_cont : Continuous f := continuous_tanh
  have hg_cont : Continuous g := continuous_tanh.add (continuous_id.mul continuous_sechSq)
  have hf_deriv : ∀ t, HasDerivAt f (sechSq t) t := hasDerivAt_tanh_eq_sechSq
  have hg_deriv : ∀ t, HasDerivAt g (kKer t * sechSq t) t := hasDerivAt_tanh_add_mul_sechSq
  have hf_int : ∫ t in y..x, sechSq t = f x - f y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf_deriv t)
      (continuous_sechSq.intervalIntegrable y x)
  have hg_int : ∫ t in y..x, kKer t * sechSq t = g x - g y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      ((continuous_kKer.mul continuous_sechSq).intervalIntegrable y x)
  have htf_int : ∫ t in y..x, t * sechSq t = x * f x - y * f y - (x - y) * phi x y := by
    have hphi_int : ∫ t in y..x, f t = (x - y) * phi x y := by
      have hd : ∀ t ∈ Set.uIcc y x, HasDerivAt fLogCosh (f t) t := fun t _ ↦ hasDerivAt_fLogCosh t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf_cont.intervalIntegrable y x),
        fLogCosh, fLogCosh, phi_of_ne hyx.ne']
      exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hyx.ne')).symm
    have hd_prod : ∀ t ∈ Set.uIcc y x, HasDerivAt (fun t ↦ t * f t) (f t + t * sechSq t) t := by
      intro t _
      exact ((hasDerivAt_id t).mul (hf_deriv t)).congr_deriv (by simp)
    have htot := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
      ((hf_cont.add (continuous_id.mul continuous_sechSq)).intervalIntegrable y x)
    have hadd : ∫ t in y..x, (f t + t * sechSq t) =
        (∫ t in y..x, f t) + ∫ t in y..x, t * sechSq t :=
      intervalIntegral.integral_add (hf_cont.intervalIntegrable y x)
        ((continuous_id.mul continuous_sechSq).intervalIntegrable y x)
    linarith
  have htg_int : ∫ t in y..x, t * (kKer t * sechSq t) =
      x * g x - y * g y - (x - y) * psi x y := by
    have hpsi_int : ∫ t in y..x, g t = (x - y) * psi x y := by
      have hd : ∀ t ∈ Set.uIcc y x, HasDerivAt gXTanh (g t) t := fun t _ ↦ hasDerivAt_gXTanh t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable y x),
        gXTanh, gXTanh, psi_of_ne hyx.ne']
      exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hyx.ne')).symm
    have hd_prod : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun t ↦ t * g t) (g t + t * (kKer t * sechSq t)) t := by
      intro t _
      exact ((hasDerivAt_id t).mul (hg_deriv t)).congr_deriv (by simp)
    have htot := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
      ((hg_cont.add (continuous_id.mul (continuous_kKer.mul continuous_sechSq))).intervalIntegrable
        y x)
    have hadd : ∫ t in y..x, (g t + t * (kKer t * sechSq t)) =
        (∫ t in y..x, g t) + ∫ t in y..x, t * (kKer t * sechSq t) :=
      intervalIntegral.integral_add (hg_cont.intervalIntegrable y x)
        ((continuous_id.mul (continuous_kKer.mul continuous_sechSq)).intervalIntegrable y x)
    linarith
  have hexp : ∀ t s : ℝ,
      (t - s) * (kKer t - kKer s) * sechSq t * sechSq s =
        (t * (kKer t * sechSq t)) * sechSq s - (kKer t * sechSq t) * (s * sechSq s) -
          ((t * sechSq t) * (kKer s * sechSq s) - sechSq t * (s * (kKer s * sechSq s))) := by
    intro t s; ring
  have hint_expand :
      ∫ t in y..x, ∫ s in y..x, (t - s) * (kKer t - kKer s) * sechSq t * sechSq s =
        2 * ((∫ t in y..x, t * (kKer t * sechSq t)) * (∫ s in y..x, sechSq s) -
          (∫ t in y..x, t * sechSq t) * (∫ s in y..x, kKer s * sechSq s)) := by
    let a1 : ℝ → ℝ := fun t ↦ t * (kKer t * sechSq t)
    let a2 : ℝ → ℝ := fun t ↦ kKer t * sechSq t
    let b1 : ℝ → ℝ := fun s ↦ sechSq s
    let b2 : ℝ → ℝ := fun s ↦ s * sechSq s
    have ha1_c : Continuous a1 := continuous_id.mul (continuous_kKer.mul continuous_sechSq)
    have ha2_c : Continuous a2 := continuous_kKer.mul continuous_sechSq
    have hb1_c : Continuous b1 := continuous_sechSq
    have hb2_c : Continuous b2 := continuous_id.mul continuous_sechSq
    have hinner : ∀ t : ℝ,
        ∫ s in y..x, (t - s) * (kKer t - kKer s) * sechSq t * sechSq s =
          a1 t * (∫ s in y..x, b1 s) - a2 t * (∫ s in y..x, b2 s) -
            (b2 t * (∫ s in y..x, a2 s) - b1 t * (∫ s in y..x, a1 s)) := by
      intro t
      have hrew : ∀ s, (t - s) * (kKer t - kKer s) * sechSq t * sechSq s =
          a1 t * b1 s - a2 t * b2 s - (b2 t * a2 s - b1 t * a1 s) := fun s ↦ hexp t s
      simp_rw [hrew]
      have h1 : IntervalIntegrable (fun s ↦ a1 t * b1 s) MeasureTheory.volume y x :=
        ((continuous_const (y := a1 t)).mul hb1_c).intervalIntegrable y x
      have h2 : IntervalIntegrable (fun s ↦ a2 t * b2 s) MeasureTheory.volume y x :=
        ((continuous_const (y := a2 t)).mul hb2_c).intervalIntegrable y x
      have h3 : IntervalIntegrable (fun s ↦ b2 t * a2 s) MeasureTheory.volume y x :=
        ((continuous_const (y := b2 t)).mul ha2_c).intervalIntegrable y x
      have h4 : IntervalIntegrable (fun s ↦ b1 t * a1 s) MeasureTheory.volume y x :=
        ((continuous_const (y := b1 t)).mul ha1_c).intervalIntegrable y x
      rw [intervalIntegral.integral_sub (h1.sub h2) (h3.sub h4),
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h3 h4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have i1 : IntervalIntegrable (fun t ↦ a1 t * ∫ s in y..x, b1 s) MeasureTheory.volume y x :=
      (ha1_c.mul continuous_const).intervalIntegrable y x
    have i2 : IntervalIntegrable (fun t ↦ a2 t * ∫ s in y..x, b2 s) MeasureTheory.volume y x :=
      (ha2_c.mul continuous_const).intervalIntegrable y x
    have i3 : IntervalIntegrable (fun t ↦ b2 t * ∫ s in y..x, a2 s) MeasureTheory.volume y x :=
      (hb2_c.mul continuous_const).intervalIntegrable y x
    have i4 : IntervalIntegrable (fun t ↦ b1 t * ∫ s in y..x, a1 s) MeasureTheory.volume y x :=
      (hb1_c.mul continuous_const).intervalIntegrable y x
    rw [intervalIntegral.integral_sub (i1.sub i2) (i3.sub i4),
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub i3 i4,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    dsimp only [a1, a2, b1, b2]
    ring
  rw [hint_expand, htg_int, hf_int, htf_int, hg_int]
  dsimp only [f, g]
  ring


end Papers.arxiv_2408_07658
