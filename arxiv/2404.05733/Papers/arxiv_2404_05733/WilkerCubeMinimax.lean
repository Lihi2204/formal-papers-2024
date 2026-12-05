module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v1),
   https://arxiv.org/abs/2404.05733v1, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05733.WilkerCubeBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stratified Improvement of Mortici's First Wilker-Cube Inequality: Minimax Analysis

This module completes the formalization of Part 1 (Theorem 1, Statement 1(iv)–(v), and
Proposition 1) of Banjac, Malesevic, Micovic, Mihailovic, and Savatovic (`arXiv:2404.05733v1`),
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Endpoint Taylor Expansions**: `phi1_iteratedDeriv_neg_nhdsGT` (`\label{Tejlor_11}`, `p < B₁`)
   and `phi1_iteratedDeriv_pos_nhdsLT` (`\label{Tejlor_21}`, `A₁ < p`).
2. **Higher-Order Derivatives and Second Nike Conditions**: explicit 7th and 8th derivative
   identities matching `fA2` and `fA3` (`phi1_iteratedDeriv_seven_eq`,
   `phi1_iteratedDeriv_eight_eq`), negativity of `φ₁^{(7)}(π / 2)`
   (`phi1_iteratedDeriv_seven_at_pi_div_two_neg`), and the unique sign change of `φ₁^{(7)}`
   (`phi1_second_nike_hyp_a`).
3. **Statement 1(iv)–(v), Certified Minimax Brackets, Proposition 1, and Mortici's Theorem 1**:
   `statement1_iv_v`, `statement1_p0_bounds` (`p₀ ∈ (0.010004, 0.010005)`),
   `statement1_d0_bounds` (`d₀ ∈ (0.0024209, 0.0024210)`), `proposition1`, and
   `theorem1_mortici`.
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Set
open scoped Nat Topology Real

/-! ### Endpoint Taylor Hypotheses -/

/-- Left-endpoint Nike hypothesis: when `p < B₁`, all derivatives of `phi1 p` of order `k < 7`
are strictly negative in a right neighborhood of `0`. -/
theorem phi1_iteratedDeriv_neg_nhdsGT {p : ℝ} (hp : p < B1) :
    ∀ᶠ x in 𝓝[>] 0, ∀ k < 7, iteratedDeriv k (phi1 p) x < 0 := by
  let ψ := phi1Smooth p
  have hcd := phi1Smooth_contDiff p
  have hcont : ∀ k : ℕ, Continuous (iteratedDeriv k ψ) :=
    fun k ↦ hcd.continuous_iteratedDeriv (m := k) le_top
  have hdown : ∀ d ≤ 6, ∀ᶠ x in 𝓝[>] 0, iteratedDeriv (6 - d) ψ x < 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have htop : iteratedDeriv 6 ψ 0 < 0 := by
        rw [phi1Smooth_iteratedDeriv_zero p 6 (by omega)]
        simp only [↓reduceIte]; linarith
      simpa using ((hcont 6).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt
        tendsto_const_nhds htop
    | succ d ih =>
      intro hd
      have ih' := ih (Nat.le_of_succ_le hd)
      have hk_eq : 6 - (d + 1) + 1 = 6 - d := by omega
      have h0 : iteratedDeriv (6 - (d + 1)) ψ 0 = 0 := by
        rw [phi1Smooth_iteratedDeriv_zero p (6 - (d + 1)) (by omega)]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at ih' ⊢
      obtain ⟨δ, hδ, hδ_neg⟩ := ih'
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      have hderiv_neg : ∀ y ∈ interior (Set.Icc 0 x),
          deriv (iteratedDeriv (6 - (d + 1)) ψ) y < 0 := fun y hy ↦ by
        rw [interior_Icc] at hy
        rw [← iteratedDeriv_succ, hk_eq]
        exact hδ_neg ⟨hy.1, hy.2.trans hx.2⟩
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 x) (hcont _).continuousOn hderiv_neg
      simpa only [h0] using hanti ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  have hall_ψ : ∀ᶠ x in 𝓝[>] 0, ∀ k < 7, iteratedDeriv k ψ x < 0 := by
    have hfin : ∀ k ∈ Finset.range 7, ∀ᶠ x in 𝓝[>] 0, iteratedDeriv k ψ x < 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simpa [show 6 - (6 - k) = k by omega] using hdown (6 - k) (by omega)
    rw [← Finset.eventually_all] at hfin
    exact hfin.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)
  filter_upwards [hall_ψ, Ioo_mem_nhdsGT Real.pi_pos] with x hx_neg hx_Ioo k hk
  rw [Set.EqOn.iteratedDeriv_of_isOpen (phi1_eqOn_phi1Smooth_Ioo_pi p) isOpen_Ioo k hx_Ioo]
  exact hx_neg k hk

private noncomputable def sincShift (h : ℝ) : ℝ :=
  (π / 2 + h)⁻¹ * Real.cos h

private noncomputable def sincShiftSq (h : ℝ) : ℝ :=
  sincShift h * sincShift h

private noncomputable def sincShiftCube (h : ℝ) : ℝ :=
  sincShiftSq h * sincShift h

private lemma contDiffAt_sincShift_zero : ContDiffAt ℝ ⊤ sincShift 0 := by
  have hne : ∀ h ∈ Metric.ball (0 : ℝ) 1, π / 2 + h ≠ 0 := fun h hh ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
    linarith [Real.pi_gt_three]
  have hinv : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (π / 2 + h)⁻¹) 0 :=
    ((contDiff_const.add contDiff_id).contDiffOn.inv hne).contDiffAt
      (Metric.ball_mem_nhds 0 zero_lt_one)
  exact hinv.mul Real.contDiff_cos.contDiffAt

private lemma iteratedDeriv_sincShift_rec (n : ℕ) :
    (π / 2) * iteratedDeriv (n + 1) sincShift 0 +
      ((n : ℝ) + 1) * iteratedDeriv n sincShift 0 =
      iteratedDeriv (n + 1) Real.cos 0 := by
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have hmul : iteratedDeriv (n + 1) (fun h : ℝ ↦ (π / 2 + h) * sincShift h) 0 =
      (π / 2) * iteratedDeriv (n + 1) sincShift 0 +
        ((n : ℝ) + 1) * iteratedDeriv n sincShift 0 := by
    rw [iteratedDeriv_fun_mul (hlin.of_le le_top) (contDiffAt_sincShift_zero.of_le le_top),
      Finset.sum_range_succ']
    have hid : ∀ i : ℕ, iteratedDeriv i (fun h : ℝ ↦ π / 2 + h) 0 =
        if i = 0 then π / 2 else if i = 1 then 1 else 0 := fun i ↦ by
      cases i with
      | zero => simp
      | succ j =>
        rw [iteratedDeriv_const_add (Nat.succ_pos j) (π / 2) (f := fun a : ℝ ↦ a),
          iteratedDeriv_fun_id_zero]
        rcases j with _ | j <;> simp
    simp_rw [hid]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte, Nat.sub_zero]
    rw [Finset.sum_range_succ', add_comm]
    have hzero : ∀ i ∈ Finset.range n,
        ((n + 1).choose (i + 2) : ℝ) *
          (if i + 2 = 0 then π / 2 else if i + 2 = 1 then 1 else 0) *
          iteratedDeriv (n + 1 - (i + 2)) sincShift 0 = 0 := fun i _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
        mul_zero, zero_mul]
    rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_one_right]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_one]
  have heq : (fun h : ℝ ↦ (π / 2 + h) * sincShift h) =ᶠ[𝓝 0] Real.cos := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
    have hne : π / 2 + h ≠ 0 := by linarith [Real.pi_gt_three]
    simp [sincShift, mul_inv_cancel_left₀ hne]
  rw [← hmul, heq.iteratedDeriv_eq (n + 1)]

private lemma sincShift_step {n : ℕ} {v : ℝ} (hv : iteratedDeriv n sincShift 0 = v) :
    iteratedDeriv (n + 1) sincShift 0 =
      (2 / π) * (iteratedDeriv (n + 1) Real.cos 0 - ((n : ℝ) + 1) * v) := by
  have hr := iteratedDeriv_sincShift_rec n
  rw [hv] at hr
  field_simp [Real.pi_pos.ne']
  linarith

private lemma iteratedDeriv_sincShift_val (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k sincShift 0 =
      match k with
      | 0 => 2 / π
      | 1 => -4 / π ^ 2
      | 2 => 16 / π ^ 3 - 2 / π
      | 3 => -96 / π ^ 4 + 12 / π ^ 2
      | 4 => 768 / π ^ 5 - 96 / π ^ 3 + 2 / π
      | 5 => -7680 / π ^ 6 + 960 / π ^ 4 - 20 / π ^ 2
      | 6 => 92160 / π ^ 7 - 11520 / π ^ 5 + 240 / π ^ 3 - 2 / π
      | _ + 7 => 0 := by
  have hu0 : iteratedDeriv 0 sincShift 0 = 2 / π := by
    rw [iteratedDeriv_zero]; simp [sincShift, inv_div]
  have hu1 : iteratedDeriv 1 sincShift 0 = -4 / π ^ 2 := by
    rw [sincShift_step hu0, iteratedDeriv_cos_zero]; norm_num; ring
  have hu2 : iteratedDeriv 2 sincShift 0 = 16 / π ^ 3 - 2 / π := by
    rw [sincShift_step hu1, iteratedDeriv_cos_zero]; norm_num; ring
  have hu3 : iteratedDeriv 3 sincShift 0 = -96 / π ^ 4 + 12 / π ^ 2 := by
    rw [sincShift_step hu2, iteratedDeriv_cos_zero]; norm_num; ring
  have hu4 : iteratedDeriv 4 sincShift 0 = 768 / π ^ 5 - 96 / π ^ 3 + 2 / π := by
    rw [sincShift_step hu3, iteratedDeriv_cos_zero]; norm_num; ring
  have hu5 : iteratedDeriv 5 sincShift 0 = -7680 / π ^ 6 + 960 / π ^ 4 - 20 / π ^ 2 := by
    rw [sincShift_step hu4, iteratedDeriv_cos_zero]; norm_num; ring
  have hu6 : iteratedDeriv 6 sincShift 0 =
      92160 / π ^ 7 - 11520 / π ^ 5 + 240 / π ^ 3 - 2 / π := by
    rw [sincShift_step hu5, iteratedDeriv_cos_zero]; norm_num; ring
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · exact hu0
  · exact hu1
  · exact hu2
  · exact hu3
  · exact hu4
  · exact hu5
  · exact hu6
  · omega

private lemma iteratedDeriv_sincShiftSq_val (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k sincShiftSq 0 =
      match k with
      | 0 => 4 / π ^ 2
      | 1 => -16 / π ^ 3
      | 2 => 96 / π ^ 4 - 8 / π ^ 2
      | 3 => -768 / π ^ 5 + 96 / π ^ 3
      | 4 => 7680 / π ^ 6 - 1152 / π ^ 4 + 32 / π ^ 2
      | 5 => -92160 / π ^ 7 + 15360 / π ^ 5 - 640 / π ^ 3
      | 6 => 1290240 / π ^ 8 - 230400 / π ^ 6 + 11520 / π ^ 4 - 128 / π ^ 2
      | _ + 7 => 0 := by
  have hpi0 : π ≠ 0 := Real.pi_pos.ne'
  have hs := contDiffAt_sincShift_zero
  rw [show sincShiftSq = fun h : ℝ ↦ sincShift h * sincShift h from rfl,
    iteratedDeriv_fun_mul (hs.of_le le_top) (hs.of_le le_top)]
  have u := iteratedDeriv_sincShift_val
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · simp [u 0 (by decide)]; ring
  · simp [Finset.sum_range_succ, u 0 (by decide), u 1 (by decide)]; field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, u 0 (by decide), u 1 (by decide), u 2 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, u 0 (by decide), u 1 (by decide), u 2 (by decide),
      u 3 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, u 0 (by decide), u 1 (by decide), u 2 (by decide),
      u 3 (by decide), u 4 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, u 0 (by decide), u 1 (by decide), u 2 (by decide),
      u 3 (by decide), u 4 (by decide), u 5 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, u 0 (by decide), u 1 (by decide), u 2 (by decide),
      u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide)]
    field_simp [hpi0]; ring
  · omega

private lemma iteratedDeriv_sincShiftCube_val (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k sincShiftCube 0 =
      match k with
      | 0 => 8 / π ^ 3
      | 1 => -48 / π ^ 4
      | 2 => 384 / π ^ 5 - 24 / π ^ 3
      | 3 => -3840 / π ^ 6 + 432 / π ^ 4
      | 4 => 46080 / π ^ 7 - 6912 / π ^ 5 + 168 / π ^ 3
      | 5 => -645120 / π ^ 8 + 115200 / π ^ 6 - 5040 / π ^ 4
      | 6 => 10321920 / π ^ 9 - 2073600 / π ^ 7 + 120960 / π ^ 5 - 1464 / π ^ 3
      | _ + 7 => 0 := by
  have hpi0 : π ≠ 0 := Real.pi_pos.ne'
  have hs := contDiffAt_sincShift_zero
  have hs2 : ContDiffAt ℝ ⊤ sincShiftSq 0 := hs.mul hs
  rw [show sincShiftCube = fun h : ℝ ↦ sincShiftSq h * sincShift h from rfl,
    iteratedDeriv_fun_mul (hs2.of_le le_top) (hs.of_le le_top)]
  have u := iteratedDeriv_sincShift_val
  have s := iteratedDeriv_sincShiftSq_val
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · simp [s 0 (by decide), u 0 (by decide)]; ring
  · simp [Finset.sum_range_succ, s 0 (by decide), s 1 (by decide), u 0 (by decide),
      u 1 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, s 0 (by decide), s 1 (by decide), s 2 (by decide),
      u 0 (by decide), u 1 (by decide), u 2 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, s 0 (by decide), s 1 (by decide), s 2 (by decide),
      s 3 (by decide), u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, s 0 (by decide), s 1 (by decide), s 2 (by decide),
      s 3 (by decide), s 4 (by decide), u 0 (by decide), u 1 (by decide), u 2 (by decide),
      u 3 (by decide), u 4 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, s 0 (by decide), s 1 (by decide), s 2 (by decide),
      s 3 (by decide), s 4 (by decide), s 5 (by decide), u 0 (by decide), u 1 (by decide),
      u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide)]
    field_simp [hpi0]; ring
  · simp [Finset.sum_range_succ, Nat.choose, s 0 (by decide), s 1 (by decide), s 2 (by decide),
      s 3 (by decide), s 4 (by decide), s 5 (by decide), s 6 (by decide), u 0 (by decide),
      u 1 (by decide), u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide),
      u 6 (by decide)]
    field_simp [hpi0]; ring
  · omega

private lemma phi1_iteratedDeriv_at_pi_div_two_val (p : ℝ) (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (phi1 p) (π / 2) =
      match k with
      | 0 => 8 / π ^ 3 - π ^ 4 / 240 + π ^ 6 / 64 * p
      | 1 => -48 / π ^ 4 + 1 - π ^ 3 / 30 + 3 * π ^ 5 / 16 * p
      | 2 => 384 / π ^ 5 - 24 / π ^ 3 - π ^ 2 / 5 + 15 * π ^ 4 / 8 * p
      | 3 => -3840 / π ^ 6 + 432 / π ^ 4 - 1 - 4 * π / 5 + 15 * π ^ 3 * p
      | 4 => 46080 / π ^ 7 - 6912 / π ^ 5 + 168 / π ^ 3 - 8 / 5 + 90 * π ^ 2 * p
      | 5 => -645120 / π ^ 8 + 115200 / π ^ 6 - 5040 / π ^ 4 + 1 + 360 * π * p
      | 6 => 10321920 / π ^ 9 - 2073600 / π ^ 7 + 120960 / π ^ 5 - 1464 / π ^ 3 + 720 * p
      | _ + 7 => 0 := by
  have hshift : iteratedDeriv k (phi1 p) (π / 2) =
      iteratedDeriv k (fun h : ℝ ↦ phi1 p (π / 2 + h)) 0 := by
    simpa using (congrFun (iteratedDeriv_comp_const_add k (phi1 p) (π / 2)) 0).symm
  let g : ℝ → ℝ :=
    fun h ↦ Real.sin h + sincShiftCube h - (π / 2 + h) ^ 4 / 15 + p * (π / 2 + h) ^ 6
  have heq : (fun h : ℝ ↦ phi1 p (π / 2 + h)) =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
    rw [phi1_apply,
      show Real.sin (π / 2 + h) = Real.cos h by rw [add_comm, Real.sin_add_pi_div_two],
      show Real.cos (π / 2 + h) = -Real.sin h by rw [add_comm, Real.cos_add_pi_div_two]]
    simp only [g, sincShiftCube, sincShiftSq, sincShift, div_eq_mul_inv]; ring
  rw [hshift, heq.iteratedDeriv_eq k]
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have h1 : ContDiffAt ℝ ⊤ Real.sin 0 := Real.contDiff_sin.contDiffAt
  have h2 : ContDiffAt ℝ ⊤ sincShiftCube 0 :=
    (contDiffAt_sincShift_zero.mul contDiffAt_sincShift_zero).mul contDiffAt_sincShift_zero
  have h3 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (π / 2 + h) ^ 4 / 15) 0 := (hlin.pow 4).div_const 15
  have h4 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ p * (π / 2 + h) ^ 6) 0 :=
    (contDiffAt_const (c := p)).mul (hlin.pow 6)
  have hdiv15 : (fun h : ℝ ↦ (π / 2 + h) ^ 4 / 15) =
      fun h : ℝ ↦ (1 / 15 : ℝ) * (π / 2 + h) ^ 4 := by ext h; ring
  have hpow : ∀ m : ℕ, iteratedDeriv k (fun h : ℝ ↦ (π / 2 + h) ^ m) 0 =
      (m.descFactorial k : ℝ) * (π / 2) ^ (m - k) := fun m ↦ by
    simpa [iteratedDeriv_pow] using
      congrFun (iteratedDeriv_comp_const_add k (fun x : ℝ ↦ x ^ m) (π / 2)) 0
  change iteratedDeriv k
      (fun h : ℝ ↦ Real.sin h + sincShiftCube h -
        (π / 2 + h) ^ 4 / 15 + p * (π / 2 + h) ^ 6) 0 = _
  rw [iteratedDeriv_fun_add (((h1.add h2).sub h3).of_le le_top) (h4.of_le le_top),
    iteratedDeriv_fun_sub ((h1.add h2).of_le le_top) (h3.of_le le_top),
    iteratedDeriv_fun_add (h1.of_le le_top) (h2.of_le le_top),
    hdiv15, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    hpow 4, hpow 6, iteratedDeriv_sin_zero, iteratedDeriv_sincShiftCube_val k hk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | (norm_num [Nat.descFactorial]; ring)

private lemma phi1_iteratedDeriv_pos_at_pi_div_two {p : ℝ} (hp : A1 < p) :
    ∀ k < 7, 0 < iteratedDeriv k (phi1 p) (π / 2) := by
  have hpi0 : 0 < π := Real.pi_pos
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have h2l : (3.1415 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h2h : π ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have h4l : (3.1415 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h4h : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have h5l : (3.1415 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h6h : π ^ 6 < (3.1416 : ℝ) ^ 6 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have h7l : (3.1415 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h8l : (3.1415 : ℝ) ^ 8 < π ^ 8 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  norm_num at h2l h2h h4l h4h h5l h6h h7l h8l
  intro k hk
  rw [phi1_iteratedDeriv_at_pi_div_two_val p k (by omega)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · have hid : 8 / π ^ 3 - π ^ 4 / 240 + π ^ 6 / 64 * A1 = 0 := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hlt : π ^ 6 / 64 * A1 < π ^ 6 / 64 * p := by gcongr
    linarith
  · have hid : -48 / π ^ 4 + 1 - π ^ 3 / 30 + 3 * π ^ 5 / 16 * A1 =
        (π ^ 7 + 60 * π ^ 4 - 8640) / (60 * π ^ 4) := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (π ^ 7 + 60 * π ^ 4 - 8640) / (60 * π ^ 4) :=
      div_pos (by linarith) (by positivity)
    have hlt : 3 * π ^ 5 / 16 * A1 < 3 * π ^ 5 / 16 * p := by gcongr
    linarith
  · have hid : 384 / π ^ 5 - 24 / π ^ 3 - π ^ 2 / 5 + 15 * π ^ 4 / 8 * A1 =
        (3 * π ^ 7 - 240 * π ^ 2 - 5760) / (10 * π ^ 5) := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (3 * π ^ 7 - 240 * π ^ 2 - 5760) / (10 * π ^ 5) :=
      div_pos (by linarith) (by positivity)
    have hlt : 15 * π ^ 4 / 8 * A1 < 15 * π ^ 4 / 8 * p := by gcongr
    linarith
  · have hid : -3840 / π ^ 6 + 432 / π ^ 4 - 1 - 4 * π / 5 + 15 * π ^ 3 * A1 =
        (16 * π ^ 7 - 5 * π ^ 6 + 2160 * π ^ 2 - 57600) / (5 * π ^ 6) := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (16 * π ^ 7 - 5 * π ^ 6 + 2160 * π ^ 2 - 57600) / (5 * π ^ 6) :=
      div_pos (by linarith) (by positivity)
    have hlt : 15 * π ^ 3 * A1 < 15 * π ^ 3 * p := by gcongr
    linarith
  · have hid : 46080 / π ^ 7 - 6912 / π ^ 5 + 168 / π ^ 3 - 8 / 5 + 90 * π ^ 2 * A1 =
        (112 * π ^ 5 + 840 * π ^ 2 - 34560) / (5 * π ^ 5) := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (112 * π ^ 5 + 840 * π ^ 2 - 34560) / (5 * π ^ 5) :=
      div_pos (by linarith) (by positivity)
    have hlt : 90 * π ^ 2 * A1 < 90 * π ^ 2 * p := by gcongr
    linarith
  · have hid : -645120 / π ^ 8 + 115200 / π ^ 6 - 5040 / π ^ 4 + 1 + 360 * π * A1 =
        (π ^ 8 + 96 * π ^ 7 - 5040 * π ^ 4 + 115200 * π ^ 2 - 829440) / π ^ 8 := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hpos :
        0 < (π ^ 8 + 96 * π ^ 7 - 5040 * π ^ 4 + 115200 * π ^ 2 - 829440) / π ^ 8 :=
      div_pos (by linarith) (by positivity)
    have hlt : 360 * π * A1 < 360 * π * p := by gcongr
    linarith
  · have hid : 10321920 / π ^ 9 - 2073600 / π ^ 7 + 120960 / π ^ 5 - 1464 / π ^ 3 + 720 * A1 =
        (192 * π ^ 7 - 1464 * π ^ 6 + 120960 * π ^ 4 - 2073600 * π ^ 2 + 9953280) / π ^ 9 := by
      rw [A1_def]; field_simp [hpi0.ne']; ring
    have hpos : 0 <
        (192 * π ^ 7 - 1464 * π ^ 6 + 120960 * π ^ 4 - 2073600 * π ^ 2 + 9953280) / π ^ 9 :=
      div_pos (by linarith) (by positivity)
    linarith
  · omega

/-- Right-endpoint Nike hypothesis: when `A₁ < p`, all derivatives of `phi1 p` of order `k < 7`
are strictly positive in a left neighborhood of `π / 2`. -/
theorem phi1_iteratedDeriv_pos_nhdsLT {p : ℝ} (hp : A1 < p) :
    ∀ᶠ x in 𝓝[<] (π / 2), ∀ k < 7, 0 < iteratedDeriv k (phi1 p) x := by
  have hmem : π / 2 ∈ Set.Ioi (0 : ℝ) := half_pos Real.pi_pos
  have hcont : ∀ k : ℕ, ContinuousAt (iteratedDeriv k (phi1 p)) (π / 2) := fun k ↦
    ((phi1Smooth_contDiff p).continuous_iteratedDeriv (m := k) le_top).continuousAt.congr
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hmem) fun x hx ↦
        (Set.EqOn.iteratedDeriv_of_isOpen (phi1_eqOn_phi1Smooth_Ioi p) isOpen_Ioi k hx).symm)
  have hpos := phi1_iteratedDeriv_pos_at_pi_div_two hp
  have hev : ∀ k ∈ Finset.range 7, ∀ᶠ x in 𝓝[<] (π / 2), 0 < iteratedDeriv k (phi1 p) x :=
    fun k hk ↦ tendsto_const_nhds.eventually_lt
      ((hcont k).tendsto.mono_left nhdsWithin_le_nhds) (hpos k (Finset.mem_range.mp hk))
  rw [← Finset.eventually_all] at hev
  exact hev.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)

/-! ### Higher-Order Derivatives and Second Nike Conditions -/

private lemma inv_cube_iteratedDeriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ (t ^ 3)⁻¹) x =
      (-1 : ℝ) ^ k * (((k + 2).factorial : ℝ) / 2) * (x ^ (k + 3))⁻¹ := by
  induction k generalizing x with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    have heq : Set.EqOn (iteratedDeriv k (fun t : ℝ ↦ (t ^ 3)⁻¹))
        (fun t : ℝ ↦ (-1 : ℝ) ^ k * (((k + 2).factorial : ℝ) / 2) * (t ^ (k + 3))⁻¹)
        (Set.Ioi 0) := fun _ hy ↦ ih hy
    have hd : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ k * (((k + 2).factorial : ℝ) / 2) * (t ^ (k + 3))⁻¹)
        ((-1 : ℝ) ^ k * (((k + 2).factorial : ℝ) / 2) *
          (-(((k + 3 : ℕ) : ℝ) * x ^ (k + 2)) / (x ^ (k + 3)) ^ 2)) x :=
      ((hasDerivAt_pow (k + 3) x).inv (pow_ne_zero (k + 3) hx.ne')).const_mul _
    rw [iteratedDeriv_succ, heq.deriv isOpen_Ioi hx, hd.deriv]
    rw [show (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ]]
    push_cast; field_simp [hx.ne']; ring

private lemma sin_three_mul_iteratedDeriv (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.sin (3 * t)) x =
      (3 : ℝ) ^ k * iteratedDeriv k Real.sin (3 * x) :=
  congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin 3) x

private lemma phi1_iteratedDeriv_decomp {p : ℝ} (k : ℕ) (hk : 6 < k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (phi1 p) x =
      -iteratedDeriv k Real.cos x +
        (3 / 4 : ℝ) *
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            iteratedDeriv i (fun t : ℝ ↦ (t ^ 3)⁻¹) x * iteratedDeriv (k - i) Real.sin x) -
        (1 / 4 : ℝ) *
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            iteratedDeriv i (fun t : ℝ ↦ (t ^ 3)⁻¹) x *
            iteratedDeriv (k - i) (fun t : ℝ ↦ Real.sin (3 * t)) x) := by
  have heq : Set.EqOn (phi1 p)
      (fun t : ℝ ↦ -Real.cos t + (3 / 4 : ℝ) * ((t ^ 3)⁻¹ * Real.sin t) -
        (1 / 4 : ℝ) * ((t ^ 3)⁻¹ * Real.sin (3 * t)) - t ^ 4 / 15 + p * t ^ 6)
      (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [phi1_apply, Real.sin_three_mul t]
    field_simp [ht.ne']
    ring
  rw [Set.EqOn.iteratedDeriv_of_isOpen heq isOpen_Ioi k hx]
  have hinv : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (t ^ 3)⁻¹) x :=
    (contDiffAt_id.pow 3).inv (pow_ne_zero 3 hx.ne')
  have hs1 : ContDiffAt ℝ ⊤ Real.sin x := Real.contDiff_sin.contDiffAt
  have hs3 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Real.sin (3 * t)) x :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hc : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ -Real.cos t) x := Real.contDiff_cos.neg.contDiffAt
  have hm1 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (3 / 4 : ℝ) * ((t ^ 3)⁻¹ * Real.sin t)) x :=
    contDiffAt_const.mul (hinv.mul hs1)
  have hm3 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (1 / 4 : ℝ) * ((t ^ 3)⁻¹ * Real.sin (3 * t))) x :=
    contDiffAt_const.mul (hinv.mul hs3)
  have hp4 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ 4 / 15) x :=
    ((contDiff_id.pow 4).div_const 15).contDiffAt
  have hp6 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ p * t ^ 6) x :=
    (contDiff_const.mul (contDiff_id.pow 6)).contDiffAt
  have hdiv15 : (fun t : ℝ ↦ t ^ 4 / 15) = fun t : ℝ ↦ (1 / 15 : ℝ) * t ^ 4 := by ext t; ring
  have h_inv_s1 : iteratedDeriv k (fun t : ℝ ↦ (3 / 4 : ℝ) * ((t ^ 3)⁻¹ * Real.sin t)) x =
      (3 / 4 : ℝ) * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ (t ^ 3)⁻¹) x * iteratedDeriv (k - i) Real.sin x) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hinv.of_le le_top) (hs1.of_le le_top)]
  have h_inv_s3 :
      iteratedDeriv k (fun t : ℝ ↦ (1 / 4 : ℝ) * ((t ^ 3)⁻¹ * Real.sin (3 * t))) x =
        (1 / 4 : ℝ) * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          iteratedDeriv i (fun t : ℝ ↦ (t ^ 3)⁻¹) x *
          iteratedDeriv (k - i) (fun t : ℝ ↦ Real.sin (3 * t)) x) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hinv.of_le le_top) (hs3.of_le le_top)]
  rw [iteratedDeriv_fun_add (((hc.add hm1).sub hm3).sub hp4 |>.of_le le_top) (hp6.of_le le_top),
    iteratedDeriv_fun_sub ((hc.add hm1).sub hm3 |>.of_le le_top) (hp4.of_le le_top),
    iteratedDeriv_fun_sub (hc.add hm1 |>.of_le le_top) (hm3.of_le le_top),
    iteratedDeriv_fun_add (hc.of_le le_top) (hm1.of_le le_top),
    iteratedDeriv_fun_neg, h_inv_s1, h_inv_s3, hdiv15, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow 4 k, iteratedDeriv_pow 6 k,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 4 < k),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 6 < k)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]

private lemma iteratedDeriv_sin_small (t : ℝ) :
    iteratedDeriv 0 Real.sin t = Real.sin t ∧ iteratedDeriv 1 Real.sin t = Real.cos t ∧
    iteratedDeriv 2 Real.sin t = -Real.sin t ∧ iteratedDeriv 3 Real.sin t = -Real.cos t ∧
    iteratedDeriv 4 Real.sin t = Real.sin t ∧ iteratedDeriv 5 Real.sin t = Real.cos t ∧
    iteratedDeriv 6 Real.sin t = -Real.sin t ∧ iteratedDeriv 7 Real.sin t = -Real.cos t ∧
    iteratedDeriv 8 Real.sin t = Real.sin t := by
  refine ⟨by simp, by rw [congrFun (Real.iteratedDeriv_odd_sin 0) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_even_sin 1) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_odd_sin 1) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_even_sin 2) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_odd_sin 2) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_even_sin 3) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_odd_sin 3) t]; norm_num,
    by rw [congrFun (Real.iteratedDeriv_even_sin 4) t]; norm_num⟩

/-- Explicit 7th derivative of `phi1 p` for `0 < x`:
`iteratedDeriv 7 (phi1 p) x = fA2 x / x ^ 10`. -/
theorem phi1_iteratedDeriv_seven_eq (p : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 7 (phi1 p) x = fA2 x / x ^ 10 := by
  rw [phi1_iteratedDeriv_decomp 7 (by decide) hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.reduceAdd]
  simp_rw [sin_three_mul_iteratedDeriv, inv_cube_iteratedDeriv _ hx]
  have hc7 : iteratedDeriv 7 Real.cos x = Real.sin x := by
    rw [congrFun (Real.iteratedDeriv_odd_cos 3) x]; norm_num
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, _⟩ := iteratedDeriv_sin_small x
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, _⟩ := iteratedDeriv_sin_small (3 * x)
  rw [hc7, s0, s1, s2, s3, s4, s5, s6, s7, t0, t1, t2, t3, t4, t5, t6, t7]
  simp only [Nat.choose, Nat.factorial]
  rw [fA2_apply, Real.sin_three_mul, Real.cos_three_mul]
  have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  have hsin3 : Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 := by ring
  rw [hsin3, hsc]
  field_simp [hx.ne']
  ring

/-- Explicit 8th derivative of `phi1 p` for `0 < x`:
`iteratedDeriv 8 (phi1 p) x = -fA3 x / x ^ 11`. -/
theorem phi1_iteratedDeriv_eight_eq (p : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 8 (phi1 p) x = -fA3 x / x ^ 11 := by
  rw [phi1_iteratedDeriv_decomp 8 (by decide) hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.reduceAdd]
  simp_rw [sin_three_mul_iteratedDeriv, inv_cube_iteratedDeriv _ hx]
  have hc8 : iteratedDeriv 8 Real.cos x = Real.cos x := by
    rw [congrFun (Real.iteratedDeriv_even_cos 4) x]; norm_num
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := iteratedDeriv_sin_small x
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := iteratedDeriv_sin_small (3 * x)
  rw [hc8, s0, s1, s2, s3, s4, s5, s6, s7, s8, t0, t1, t2, t3, t4, t5, t6, t7, t8]
  simp only [Nat.choose, Nat.factorial]
  rw [fA3_apply, Real.sin_three_mul, Real.cos_three_mul]
  have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  have hsin3 : Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 := by ring
  rw [hsin3, hsc]
  field_simp [hx.ne']
  ring

/-- Negativity of the 7th derivative of `phi1 p` at `π / 2`. -/
theorem phi1_iteratedDeriv_seven_at_pi_div_two_neg (p : ℝ) :
    iteratedDeriv 7 (phi1 p) (π / 2) < 0 := by
  have hpi0 : 0 < π := Real.pi_pos
  rw [phi1_iteratedDeriv_seven_eq p (half_pos hpi0), fA2_apply,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hid :
      ((2187 * (π / 2) ^ 7 - 61236 * (π / 2) ^ 5 + 340200 * (π / 2) ^ 3 - 423360 * (π / 2)) *
        0 ^ 3 + (-15309 * (π / 2) ^ 6 + 170100 * (π / 2) ^ 4 - 476280 * (π / 2) ^ 2 + 181440) *
        1 * 0 ^ 2 + (-1641 * (π / 2) ^ 7 + 46116 * (π / 2) ^ 5 - 264600 * (π / 2) ^ 3 +
        423360 * (π / 2)) * 0 + (-(π / 2) ^ 10 + 3843 * (π / 2) ^ 6 - 44100 * (π / 2) ^ 4 +
        158760 * (π / 2) ^ 2 - 181440) * 1) / (π / 2) ^ 10 =
        (-(π ^ 10) + 61488 * π ^ 6 - 2822400 * π ^ 4 + 40642560 * π ^ 2 - 185794560) /
          π ^ 10 := by
    field_simp [hpi0.ne']; ring
  rw [hid]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have h2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have h4 : (3.1415 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h6 : π ^ 6 < (3.1416 : ℝ) ^ 6 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have h10 : (3.1415 : ℝ) ^ 10 < π ^ 10 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  norm_num at h2 h4 h6 h10
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hpi0 10)

/-- Second Nike condition (a) for `phi1 p` with `m = 7`: `iteratedDeriv 7 (phi1 p)` has a
unique zero `c ∈ (0, π / 2)` (in fact `c ∈ (1, π / 2)`), positive on `(0, c)` and negative on
`(c, π / 2)`. -/
theorem phi1_second_nike_hyp_a (p : ℝ) :
    ∃ c ∈ Set.Ioo 0 (π / 2),
      (∀ x ∈ Set.Ioo 0 c, 0 < iteratedDeriv 7 (phi1 p) x) ∧
      iteratedDeriv 7 (phi1 p) c = 0 ∧
      (∀ x ∈ Set.Ioo c (π / 2), iteratedDeriv 7 (phi1 p) x < 0) ∧
      (∀ x ∈ Set.Ioo 0 (π / 2), iteratedDeriv 7 (phi1 p) x = 0 → x = c) := by
  let g := iteratedDeriv 7 (phi1 p)
  have hpi2 : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  have hpos_Ioc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < g x := fun x hx ↦ by
    change 0 < iteratedDeriv 7 (phi1 p) x
    rw [phi1_iteratedDeriv_seven_eq p hx.1]
    exact div_pos (fA2_pos hx) (pow_pos hx.1 10)
  have hg1 : 0 < g 1 := hpos_Ioc 1 ⟨zero_lt_one, le_rfl⟩
  have hgpi : g (π / 2) < 0 := phi1_iteratedDeriv_seven_at_pi_div_two_neg p
  have heq : Set.EqOn g (iteratedDeriv 7 (phi1Smooth p)) (Set.Ioi 0) :=
    fun _ hx ↦ Set.EqOn.iteratedDeriv_of_isOpen (phi1_eqOn_phi1Smooth_Ioi p) isOpen_Ioi 7 hx
  have hcont_Icc : ContinuousOn g (Set.Icc 1 (π / 2)) :=
    ((phi1Smooth_contDiff p).continuous_iteratedDeriv (m := 7) le_top).continuousOn.congr
      (fun _ hx ↦ heq (lt_of_lt_of_le zero_lt_one hx.1))
  have hanti_Icc : StrictAntiOn g (Set.Icc 1 (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 (π / 2)) hcont_Icc fun x hx ↦ ?_
    rw [interior_Icc] at hx
    change deriv (iteratedDeriv 7 (phi1 p)) x < 0
    rw [← iteratedDeriv_succ, phi1_iteratedDeriv_eight_eq p (lt_trans zero_lt_one hx.1)]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (fA3_pos ⟨hx.1.le, hx.2.le⟩))
      (pow_pos (lt_trans zero_lt_one hx.1) 11)
  obtain ⟨c, hc_Ioo, hc_neg_zero⟩ := intermediate_value_Ioo hpi2.le hcont_Icc.neg
    (show (0 : ℝ) ∈ Set.Ioo ((-g) 1) ((-g) (π / 2)) from
      ⟨by simp only [Pi.neg_apply]; linarith, by simp only [Pi.neg_apply]; linarith⟩)
  have hc_zero : g c = 0 := by
    simp only [Pi.neg_apply, neg_eq_zero] at hc_neg_zero; exact hc_neg_zero
  have hc_mem : c ∈ Set.Ioo 0 (π / 2) := ⟨lt_trans zero_lt_one hc_Ioo.1, hc_Ioo.2⟩
  have hc_Icc : c ∈ Set.Icc 1 (π / 2) := ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
  have hpos_c : ∀ x ∈ Set.Ioo 0 c, 0 < g x := fun x hx ↦ by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact hpos_Ioc x ⟨hx.1, hx1⟩
    · rw [← hc_zero]; exact hanti_Icc ⟨hx1.le, (hx.2.trans hc_Ioo.2).le⟩ hc_Icc hx.2
  have hneg_c : ∀ x ∈ Set.Ioo c (π / 2), g x < 0 := fun x hx ↦ by
    rw [← hc_zero]; exact hanti_Icc hc_Icc ⟨(hc_Ioo.1.trans hx.1).le, hx.2.le⟩ hx.1
  refine ⟨c, hc_mem, hpos_c, hc_zero, hneg_c, fun x hx hgx ↦ ?_⟩
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · exact absurd hgx (hpos_c x ⟨hx.1, hlt⟩).ne'
  · rfl
  · exact absurd hgx (hneg_c x ⟨hgt, hx.2⟩).ne

/-! ### Statement 1(iv)–(v) and Global Minimax Optimality -/

private lemma phi1_abs_bddAbove (p : ℝ) :
    BddAbove ((fun x ↦ |phi1 p x|) '' Set.Ioo 0 (π / 2)) := by
  refine ⟨2 + (π / 2) ^ 4 / 15 + |p| * (π / 2) ^ 6, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsinc_le : |Real.sin x / x| ≤ 1 := by
    rw [abs_div, abs_of_pos hx.1, div_le_one hx.1]
    exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hx.1)
  have hsinc3 : |(Real.sin x / x) ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hsinc_le
  have hcos : |-Real.cos x| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one x
  have hx4 : |x ^ 4 / 15| ≤ (π / 2) ^ 4 / 15 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le 4) (by norm_num)
  have hpx6 : |p * x ^ 6| ≤ |p| * (π / 2) ^ 6 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le 6)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 6) (abs_nonneg p)
  dsimp only
  rw [phi1_apply]
  have h1 := abs_add_le (-Real.cos x + (Real.sin x / x) ^ 3 - x ^ 4 / 15) (p * x ^ 6)
  have h2 := abs_sub (-Real.cos x + (Real.sin x / x) ^ 3) (x ^ 4 / 15)
  have h3 := abs_add_le (-Real.cos x) ((Real.sin x / x) ^ 3)
  linarith [h1, h2, h3]

private lemma phi1_nike_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo A1 B1) :
    ∃ t ∈ Set.Ioo 0 (π / 2),
      (∀ x ∈ Set.Ioo 0 (π / 2), x ≠ t → phi1 p t < phi1 p x) ∧
      IsLocalMin (phi1 p) t ∧
      ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p) u → u = t := by
  obtain ⟨x₀, hx₀_mem, _, _, _, _, t, ht_mem, ht_min, _, hmin, hextr⟩ :=
    Real.second_nike_unique_zero_and_min_of_zero (half_pos Real.pi_pos) (by decide)
      (fun k _ ↦ phi1_differentiableOn_iteratedDeriv p k)
      (phi1_second_nike_hyp_a p)
      (phi1_iteratedDeriv_neg_nhdsGT hp.2)
      (phi1_iteratedDeriv_pos_nhdsLT hp.1)
  exact ⟨t, ⟨ht_mem.1, ht_mem.2.trans hx₀_mem.2⟩, ht_min, hmin, hextr⟩

/-- Statement 1(iv)–(v): existence, uniqueness on `(A₁, B₁)`, equioscillation bounds, and global
`Set.Ioi 0` minimax optimality for `phi1`. -/
theorem statement1_iv_v :
    (∃! p₀ ∈ Set.Ioo A1 B1, ∃ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi1 p₀) t₀ ∧
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p₀) u → u = t₀) ∧
      |phi1 p₀ t₀| = phi1_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo A1 B1, ∀ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi1 p₀) t₀ →
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p₀) u → u = t₀) →
      |phi1 p₀ t₀| = phi1_b p₀ →
      0 < phi1_b p₀ ∧ phi1 p₀ t₀ < 0 ∧
      (∀ x ∈ Set.Ioo 0 (π / 2), |phi1 p₀ x| ≤ phi1_b p₀) ∧
      sSup ((fun x ↦ |phi1 p₀ x|) '' Set.Ioo 0 (π / 2)) = phi1_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo 0 (π / 2), |phi1 p x| ≤ M) →
        phi1_b p₀ ≤ M) ∧
      |phi1 p₀ t₀| =
        sInf ((fun p ↦ sSup ((fun x ↦ |phi1 p x|) '' Set.Ioo 0 (π / 2))) '' Set.Ioi 0)) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have hcont_x : ∀ p ∈ Set.Icc A1 B1, ContinuousOn (phi1 p) (Set.Ioo 0 (π / 2)) :=
    fun p _ ↦ phi1_continuousOn p
  have hcont_p : ∀ x ∈ Set.Ioo 0 (π / 2), ContinuousOn (fun p ↦ phi1 p x) (Set.Icc A1 B1) :=
    fun x _ ↦ ((continuous_const.add (continuous_id.mul continuous_const) :
      Continuous fun p : ℝ ↦
        (-Real.cos x + (Real.sin x / x) ^ 3 - x ^ 4 / 15) + p * x ^ 6).congr
      fun p ↦ by simp [phi1_apply]).continuousOn
  have hcont_b : ContinuousOn phi1_b (Set.Icc A1 B1) :=
    ((continuous_const.add (continuous_const.mul continuous_id) :
      Continuous fun p : ℝ ↦ 8 / π ^ 3 - π ^ 4 / 240 + π ^ 6 / 64 * p).congr
      fun p ↦ by simp [phi1_b_apply]).continuousOn
  have hc_lt : ∃ x ∈ Set.Ioo 0 (π / 2), phi1 A1 x < -phi1_b A1 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
    have hphi : phi1 A1 1 < 0 := by
      have := (statement1_i A1 ⟨A1_pos, le_rfl⟩ 1 h1).2
      rw [phi1_apply]; linarith
    exact ⟨1, h1, by linarith [phi1_b_A1]⟩
  have hd_pos : 0 < phi1_b B1 := phi1_b_pos A1_lt_B1
  have hd_lt : ∀ x ∈ Set.Ioo 0 (π / 2), -phi1_b B1 < phi1 B1 x := fun x hx ↦ by
    have hpos : 0 < phi1 B1 x := by
      have := (statement1_iii B1 le_rfl x hx).1
      rw [phi1_apply]; linarith
    linarith
  have hlextr : ∀ p ∈ Set.Ioo A1 B1, ∃ t ∈ Set.Ioo 0 (π / 2),
      IsLocalMin (phi1 p) t ∧ ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p) u → u = t :=
    fun p hp ↦ by
      obtain ⟨t, ht, _, hmin, hextr⟩ := phi1_nike_of_mem_Ioo hp
      exact ⟨t, ht, hmin, hextr⟩
  obtain ⟨huniq, hprop⟩ :=
    Real.existsUnique_minimax_of_increasinglyStratified hpi2 A1_pos A1_lt_B1
      lemma2_phi1_increasinglyStratified hcont_x hcont_p (phi1_tendsto_nhdsGT_zero A1)
      (phi1_tendsto_nhdsGT_zero B1) (fun p _ ↦ phi1_tendsto_nhdsLT_pi_div_two p)
      hcont_b hlextr hc_lt hd_pos hd_lt
  obtain ⟨_, hinf⟩ := Real.minimax_sInf_sSup_of_increasinglyStratified hpi2 A1_pos A1_lt_B1
    lemma2_phi1_increasinglyStratified hcont_x hcont_p (phi1_tendsto_nhdsGT_zero A1)
    (phi1_tendsto_nhdsGT_zero B1) (fun p _ ↦ phi1_tendsto_nhdsLT_pi_div_two p)
    hcont_b hlextr hc_lt hd_pos hd_lt (fun p _ ↦ phi1_abs_bddAbove p)
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  exact ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt, hinf p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀⟩

/-! ### Certified Rational Brackets for `p₀` and `d₀` -/

private lemma sinMaclaurinPoly_six_eq (t : ℝ) :
    Real.sinMaclaurinPoly 6 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
  have hf9 : ((2 * 4 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  have hf11 : ((2 * 5 + 1).factorial : ℝ) = 39916800 := by
    rw [show 2 * 5 + 1 = 11 by rfl, show Nat.factorial 11 = 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  have hs5 : Real.sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
    conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, Real.sinMaclaurinPoly_succ,
      Real.sinMaclaurinPoly_four]
    rw [hf9]; ring
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, Real.sinMaclaurinPoly_succ, hs5]
  rw [hf11]; ring

private lemma sinMaclaurinPoly_seven_eq (t : ℝ) :
    Real.sinMaclaurinPoly 7 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  have hf13 : ((2 * 6 + 1).factorial : ℝ) = 6227020800 := by
    rw [show 2 * 6 + 1 = 13 by rfl,
      show Nat.factorial 13 = 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  conv_lhs => rw [show (7 : ℕ) = 6 + 1 from rfl, Real.sinMaclaurinPoly_succ,
    sinMaclaurinPoly_six_eq]
  rw [hf13]; ring

private lemma cosMaclaurinPoly_six_eq (t : ℝ) :
    Real.cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  have hf8 : ((2 * 4).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  have hf10 : ((2 * 5).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
  have hc5 : Real.cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
    conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, Real.cosMaclaurinPoly_succ,
      Real.cosMaclaurinPoly_four]
    rw [hf8]; ring
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, Real.cosMaclaurinPoly_succ, hc5]
  rw [hf10]; ring

private lemma cosMaclaurinPoly_seven_eq (t : ℝ) :
    Real.cosMaclaurinPoly 7 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  have hf12 : ((2 * 6).factorial : ℝ) = 479001600 := by
    rw [show 2 * 6 = 12 by rfl, show Nat.factorial 12 = 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  conv_lhs => rw [show (7 : ℕ) = 6 + 1 from rfl, Real.cosMaclaurinPoly_succ,
    cosMaclaurinPoly_six_eq]
  rw [hf12]; ring

private lemma trig_maclaurin_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 1.4) :
    Real.sinMaclaurinPoly 6 x ≤ Real.sin x ∧ Real.sin x ≤ Real.sinMaclaurinPoly 7 x ∧
    Real.cosMaclaurinPoly 6 x ≤ Real.cos x ∧ Real.cos x ≤ Real.cosMaclaurinPoly 7 x ∧
    0 ≤ Real.sin x ∧ 0 ≤ Real.cos x := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx2 : x ^ 2 ≤ 1.4 ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
  have hxpi : x ≤ π / 2 := hx.2.trans (by linarith [Real.pi_gt_d4])
  refine ⟨Real.sinMaclaurin_le_sin (by decide) hx0 (by norm_num; linarith),
    Real.sin_le_sinMaclaurin (by decide) hx0 (by norm_num; linarith),
    Real.cosMaclaurin_le_cos (by decide) (by norm_num; linarith),
    Real.cos_le_cosMaclaurin (by decide) (by norm_num; linarith),
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hxpi.trans (by linarith [Real.pi_pos])),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩⟩

private lemma phi1_b_bounds_at {p : ℝ} (hp : 0 ≤ p) :
    8 / (3.14159265359 : ℝ) ^ 3 - (3.14159265359 : ℝ) ^ 4 / 240 +
        (3.14159265358 : ℝ) ^ 6 / 64 * p ≤ phi1_b p ∧
      phi1_b p ≤ 8 / (3.14159265358 : ℝ) ^ 3 - (3.14159265358 : ℝ) ^ 4 / 240 +
        (3.14159265359 : ℝ) ^ 6 / 64 * p := by
  have hpi_lo : (3.14159265358 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < (3.14159265359 : ℝ) := by linarith [Real.pi_lt_d20]
  have h3_lo : (3.14159265358 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h3_hi : π ^ 3 < (3.14159265359 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have h4_lo : (3.14159265358 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h4_hi : π ^ 4 < (3.14159265359 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have h6_lo : (3.14159265358 : ℝ) ^ 6 < π ^ 6 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h6_hi : π ^ 6 < (3.14159265359 : ℝ) ^ 6 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hinv3_lo :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (pow_pos Real.pi_pos 3) h3_hi.le
  have hinv3_hi :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) h3_lo.le
  rw [phi1_b_apply]
  exact ⟨by have : (3.14159265358 : ℝ) ^ 6 / 64 * p ≤ π ^ 6 / 64 * p := by nlinarith
            linarith,
         by have : π ^ 6 / 64 * p ≤ (3.14159265359 : ℝ) ^ 6 / 64 * p := by nlinarith
            linarith⟩

private lemma mem_Ioo_of_unique_min {f : ℝ → ℝ} {a b c d t : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) (ht : t ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (hdiffc : DifferentiableAt ℝ f c)
    (hdiffd : DifferentiableAt ℝ f d) (hmin : ∀ x ∈ Set.Ioo a b, x ≠ t → f t < f x)
    (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t)
    (hc_neg : deriv f c < 0) (hd_pos : 0 < deriv f d) :
    t ∈ Set.Ioo c d := by
  have hc_mem : c ∈ Set.Ioo a b := ⟨hac, hcd.trans hdb⟩
  have hd_mem : d ∈ Set.Ioo a b := ⟨hac.trans hcd, hdb⟩
  have hminOn : IsMinOn f (Set.Ioo a b) t := fun x hx ↦ by
    by_cases hxt : x = t
    · simp [hxt]
    · exact (hmin x hx hxt).le
  have ht_deriv : deriv f t = 0 := (hminOn.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | htc
    · linarith
    · have : NeBot (𝓝[>] c) := nhdsGT_neBot_of_exists_gt ⟨b, hcd.trans hdb⟩
      have hslope : Tendsto (slope f c) (𝓝[>] c) (𝓝 (deriv f c)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiffc.hasDerivAt).mono_left
          (nhdsWithin_mono c fun _ h ↦ h.ne')
      obtain ⟨y, hy_neg, hy_oo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hc_neg)).and (Ioo_mem_nhdsGT (hcd.trans hdb))).exists
      rw [slope_def_field] at hy_neg
      have hfy_lt : f y < f c := by
        have hyc : 0 < y - c := sub_pos.mpr hy_oo.1
        nlinarith [div_mul_cancel₀ (f y - f c) hyc.ne']
      have hsub : Set.Icc t y ⊆ Set.Ioo a b :=
        fun z hz ↦ ⟨ht.1.trans_le hz.1, hz.2.trans_lt hy_oo.2⟩
      obtain ⟨M, hM_Icc, hM_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (htc.trans hy_oo.1).le) (hcont.mono hsub)
      have hfc_le : f c ≤ f M := hM_max ⟨htc.le, hy_oo.1.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin c hc_mem htc.ne']
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      exact hMt (hextr M (hsub hM_Icc) (Or.inr (hM_max.isLocalMax
        (Icc_mem_nhds (lt_of_le_of_ne hM_Icc.1 hMt.symm) (lt_of_le_of_ne hM_Icc.2 hMy)))))
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hdt
    · linarith
    · have : NeBot (𝓝[<] d) := nhdsLT_neBot_of_exists_lt ⟨a, hac.trans hcd⟩
      have hslope : Tendsto (slope f d) (𝓝[<] d) (𝓝 (deriv f d)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiffd.hasDerivAt).mono_left
          (nhdsWithin_mono d fun _ h ↦ h.ne)
      obtain ⟨y, hy_pos, hy_oo⟩ :=
        ((hslope.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT (hac.trans hcd))).exists
      rw [slope_def_field] at hy_pos
      have hfy_lt : f y < f d := by
        have hyd : y - d < 0 := sub_neg.mpr hy_oo.2
        have hmul := mul_neg_of_pos_of_neg hy_pos hyd
        rw [div_mul_cancel₀ _ hyd.ne] at hmul; linarith
      have hsub : Set.Icc y t ⊆ Set.Ioo a b :=
        fun z hz ↦ ⟨hy_oo.1.trans_le hz.1, hz.2.trans_lt ht.2⟩
      obtain ⟨M, hM_Icc, hM_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hy_oo.2.trans hdt).le) (hcont.mono hsub)
      have hfd_le : f d ≤ f M := hM_max ⟨hy_oo.2.le, hdt.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin d hd_mem hdt.ne]
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      exact hMt (hextr M (hsub hM_Icc) (Or.inr (hM_max.isLocalMax
        (Icc_mem_nhds (lt_of_le_of_ne hM_Icc.1 hMy.symm) (lt_of_le_of_ne hM_Icc.2 hMt)))))

private noncomputable def phi1Deriv (p x : ℝ) : ℝ :=
  Real.sin x + 3 * Real.sin x ^ 2 * Real.cos x / x ^ 3 - 3 * Real.sin x ^ 3 / x ^ 4 -
    4 * x ^ 3 / 15 + 6 * p * x ^ 5

private noncomputable def phi1Deriv2 (p x : ℝ) : ℝ :=
  Real.cos x + 6 * Real.sin x * Real.cos x ^ 2 / x ^ 3 - 3 * Real.sin x ^ 3 / x ^ 3 -
    18 * Real.sin x ^ 2 * Real.cos x / x ^ 4 + 12 * Real.sin x ^ 3 / x ^ 5 -
    4 * x ^ 2 / 5 + 30 * p * x ^ 4

private lemma phi1_hasDerivAt (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phi1 p) (phi1Deriv p x) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
      ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.cos t) (-(-Real.sin x)) x :=
    (Real.hasDerivAt_cos x).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.sin t / t) ^ 3)
      (3 * (Real.sin x / x) ^ 2 * ((Real.cos x * x - Real.sin x * 1) / x ^ 2)) x :=
    hq.pow 3
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 15) (4 * x ^ 3 / 15) x :=
    (hasDerivAt_pow 4 x).div_const 15
  have h4 : HasDerivAt (fun t : ℝ ↦ p * t ^ 6) (p * (6 * x ^ 5)) x :=
    (hasDerivAt_pow 6 x).const_mul p
  refine ((((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [phi1_apply])).congr_deriv ?_
  rw [phi1Deriv]; field_simp [hx]; ring

private lemma deriv_phi1_hasDerivAt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (phi1 p)) (phi1Deriv2 p x) x := by
  have hs2 : HasDerivAt (fun t : ℝ ↦ 3 * Real.sin t ^ 2)
      (3 * (2 * Real.sin x * Real.cos x)) x := by
    have h := ((Real.hasDerivAt_sin x).pow 2).const_mul 3
    simpa [mul_assoc] using h
  have hsc : HasDerivAt (fun t : ℝ ↦ 3 * Real.sin t ^ 2 * Real.cos t)
      (3 * (2 * Real.sin x * Real.cos x) * Real.cos x +
        3 * Real.sin x ^ 2 * (-Real.sin x)) x :=
    hs2.mul (Real.hasDerivAt_cos x)
  have h1 := hsc.div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx.ne')
  have hs3 : HasDerivAt (fun t : ℝ ↦ 3 * Real.sin t ^ 3)
      (3 * (3 * Real.sin x ^ 2 * Real.cos x)) x := by
    have h := ((Real.hasDerivAt_sin x).pow 3).const_mul 3
    simpa [mul_assoc] using h
  have h2 := hs3.div (hasDerivAt_pow 4 x) (pow_ne_zero 4 hx.ne')
  have h3 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 / 15) (4 * (3 * x ^ 2) / 15) x :=
    ((hasDerivAt_pow 3 x).const_mul 4).div_const 15
  have h4 : HasDerivAt (fun t : ℝ ↦ 6 * p * t ^ 5) (6 * p * (5 * x ^ 4)) x :=
    (hasDerivAt_pow 5 x).const_mul (6 * p)
  have hsum := ((((Real.hasDerivAt_sin x).add h1).sub h2).sub h3).add h4
  have hev_deriv : deriv (phi1 p) =ᶠ[𝓝 x] phi1Deriv p := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (phi1_hasDerivAt p (Set.mem_Ioi.mp hy).ne').deriv
  have hev_sum : ((((Real.sin + fun t ↦ 3 * Real.sin t ^ 2 * Real.cos t / t ^ 3) -
        fun t ↦ 3 * Real.sin t ^ 3 / t ^ 4) - fun t ↦ 4 * t ^ 3 / 15) +
      fun t ↦ 6 * p * t ^ 5) =ᶠ[𝓝 x] phi1Deriv p :=
    Filter.Eventually.of_forall fun t ↦ by
      change Real.sin t + 3 * Real.sin t ^ 2 * Real.cos t / t ^ 3 - 3 * Real.sin t ^ 3 / t ^ 4 -
        4 * t ^ 3 / 15 + 6 * p * t ^ 5 = phi1Deriv p t
      rfl
  exact (hsum.congr_of_eventuallyEq (hev_deriv.trans hev_sum.symm)).congr_deriv (by
    rw [phi1Deriv2]; field_simp [hx.ne']; ring)

private lemma phi1Deriv2_abs_le_on (y : ℝ) (hy : y ∈ Set.Icc (1.29985 : ℝ) 1.29988) :
    |phi1Deriv2 0.010004185 y| ≤ 0.1 := by
  have hy0 : 0 < y := by linarith [hy.1]
  have hpi2 : (1.29988 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_d4]
  have hpi : (1.29988 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have hmpi2 : -(π / 2) ≤ (1.29985 : ℝ) := by linarith [Real.pi_pos]
  have hs_lo : Real.sinMaclaurinPoly 4 1.29985 ≤ Real.sin y :=
    (Real.sinMaclaurin_le_sin (by decide) (by norm_num) (by norm_num)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two hmpi2 (hy.2.trans hpi2) hy.1)
  have hs_hi : Real.sin y ≤ Real.sinMaclaurinPoly 3 1.29988 :=
    (Real.sin_le_sin_of_le_of_le_pi_div_two (hmpi2.trans hy.1) hpi2 hy.2).trans
      (Real.sin_le_sinMaclaurin (by decide) (by norm_num) (by norm_num))
  have hc_lo : Real.cosMaclaurinPoly 4 1.29988 ≤ Real.cos y :=
    (Real.cosMaclaurin_le_cos (by decide) (by norm_num)).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hy0.le hpi hy.2)
  have hc_hi : Real.cos y ≤ Real.cosMaclaurinPoly 3 1.29985 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (hy.2.trans hpi) hy.1).trans
      (Real.cos_le_cosMaclaurin (by decide) (by norm_num))
  rw [Real.sinMaclaurinPoly_four] at hs_lo; rw [Real.sinMaclaurinPoly_three] at hs_hi
  rw [Real.cosMaclaurinPoly_four] at hc_lo; rw [Real.cosMaclaurinPoly_three] at hc_hi
  norm_num at hs_lo hs_hi hc_lo hc_hi
  have hs_lo' : (0.9634 : ℝ) ≤ Real.sin y := by linarith
  have hs_hi' : Real.sin y ≤ 0.9648 := by linarith
  have hc_lo' : (0.2674 : ℝ) ≤ Real.cos y := by linarith
  have hc_hi' : Real.cos y ≤ 0.2742 := by linarith
  have hy2_lo : (1.29985 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy.1 2
  have hy2_hi : y ^ 2 ≤ 1.29988 ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
  have hy4_lo : (1.29985 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy.1 4
  have hy4_hi : y ^ 4 ≤ 1.29988 ^ 4 := pow_le_pow_left₀ hy0.le hy.2 4
  have ht1_lo : 6 * (0.9634 : ℝ) * 0.2674 ^ 2 / 1.29988 ^ 3 ≤
      6 * Real.sin y * Real.cos y ^ 2 / y ^ 3 :=
    div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hs_lo' (by norm_num))
      (pow_le_pow_left₀ (by norm_num) hc_lo' 2) (by positivity) (by positivity))
      (pow_pos hy0 3) (pow_le_pow_left₀ hy0.le hy.2 3)
  have ht1_hi : 6 * Real.sin y * Real.cos y ^ 2 / y ^ 3 ≤
      6 * (0.9648 : ℝ) * 0.2742 ^ 2 / 1.29985 ^ 3 :=
    div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hs_hi' (by norm_num))
      (pow_le_pow_left₀ (by linarith) hc_hi' 2) (by positivity) (by positivity))
      (by positivity) (pow_le_pow_left₀ (by norm_num) hy.1 3)
  have ht2_lo : 3 * (0.9634 : ℝ) ^ 3 / 1.29988 ^ 3 ≤ 3 * Real.sin y ^ 3 / y ^ 3 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hs_lo' 3) (by norm_num))
      (pow_pos hy0 3) (pow_le_pow_left₀ hy0.le hy.2 3)
  have ht2_hi : 3 * Real.sin y ^ 3 / y ^ 3 ≤ 3 * (0.9648 : ℝ) ^ 3 / 1.29985 ^ 3 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hs_hi' 3) (by norm_num))
      (by positivity) (pow_le_pow_left₀ (by norm_num) hy.1 3)
  have ht3_lo : 18 * (0.9634 : ℝ) ^ 2 * 0.2674 / 1.29988 ^ 4 ≤
      18 * Real.sin y ^ 2 * Real.cos y / y ^ 4 :=
    div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hs_lo' 2) (by norm_num)) hc_lo' (by norm_num) (by positivity))
      (pow_pos hy0 4) hy4_hi
  have ht3_hi : 18 * Real.sin y ^ 2 * Real.cos y / y ^ 4 ≤
      18 * (0.9648 : ℝ) ^ 2 * 0.2742 / 1.29985 ^ 4 :=
    div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hs_hi' 2) (by norm_num)) hc_hi' (by linarith) (by positivity))
      (by positivity) hy4_lo
  have ht4_lo : 12 * (0.9634 : ℝ) ^ 3 / 1.29988 ^ 5 ≤ 12 * Real.sin y ^ 3 / y ^ 5 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hs_lo' 3) (by norm_num))
      (pow_pos hy0 5) (pow_le_pow_left₀ hy0.le hy.2 5)
  have ht4_hi : 12 * Real.sin y ^ 3 / y ^ 5 ≤ 12 * (0.9648 : ℝ) ^ 3 / 1.29985 ^ 5 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hs_hi' 3) (by norm_num))
      (by positivity) (pow_le_pow_left₀ (by norm_num) hy.1 5)
  norm_num at ht1_lo ht1_hi ht2_lo ht2_hi ht3_lo ht3_hi ht4_lo ht4_hi
  norm_num at hy2_lo hy2_hi hy4_lo hy4_hi
  rw [phi1Deriv2, abs_le]; constructor <;> linarith

private lemma mvt_abs_le {g : ℝ → ℝ} {c d a b M : ℝ} (ha : a ∈ Set.Icc c d)
    (hb : b ∈ Set.Icc c d) (hM0 : 0 ≤ M)
    (hg : ∀ z ∈ Set.Icc c d, DifferentiableAt ℝ g z)
    (hM : ∀ z ∈ Set.Icc c d, |deriv g z| ≤ M) :
    |g a - g b| ≤ M * (d - c) := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm]; exact this hb ha hM0 hg hM (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt
  · rw [sub_self, abs_zero]; exact mul_nonneg hM0 (sub_nonneg.mpr (ha.1.trans ha.2))
  have hsub : Set.Icc a b ⊆ Set.Icc c d := fun z hz ↦ ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
  obtain ⟨z, hz, hze⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
    (fun z hz ↦ (hg z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hg z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
  have hdiv : g b - g a = deriv g z * (b - a) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hze; linarith
  have hba : |a - b| ≤ d - c := by rw [abs_of_nonpos (sub_nonpos.mpr hab)]; linarith [ha.1, hb.2]
  calc |g a - g b| = |deriv g z| * |a - b| := by
        rw [abs_sub_comm, hdiv, abs_mul, abs_sub_comm]
    _ ≤ M * (d - c) := mul_le_mul (hM z (hsub ⟨hz.1.le, hz.2.le⟩)) hba (abs_nonneg _) hM0

private lemma double_mvt_abs_sub_le {f : ℝ → ℝ} {c d t x M : ℝ}
    (ht : t ∈ Set.Icc c d) (hx : x ∈ Set.Icc c d)
    (hdiff_f : ∀ y ∈ Set.Icc c d, DifferentiableAt ℝ f y)
    (hdiff_df : ∀ y ∈ Set.Icc c d, DifferentiableAt ℝ (deriv f) y)
    (ht0 : deriv f t = 0) (hbound : ∀ y ∈ Set.Icc c d, |deriv (deriv f) y| ≤ M) :
    |f x - f t| ≤ M * (d - c) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound t ht)
  have hdf : ∀ y ∈ Set.Icc c d, |deriv f y| ≤ M * (d - c) := fun y hy ↦ by
    simpa [ht0] using mvt_abs_le hy ht hM0 hdiff_df hbound
  calc |f x - f t| ≤ (M * (d - c)) * (d - c) :=
        mvt_abs_le hx ht (mul_nonneg hM0 (sub_nonneg.mpr (ht.1.trans ht.2))) hdiff_f hdf
    _ = M * (d - c) ^ 2 := by ring

private lemma phi1_p0_mem_sharp {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A1 B1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi1 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p₀) u → u = t₀)
    (heq : |phi1 p₀ t₀| = phi1_b p₀) :
    p₀ ∈ Set.Ioo (0.010004180 : ℝ) 0.010004185 := by
  have hx_mem : (1.2998627 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨by norm_num, by linarith [Real.pi_gt_d4]⟩
  obtain ⟨_, hneg₀, hle₀, _, _, _⟩ := statement1_iv_v.2 p₀ hp₀ t₀ ht₀ hmin hextr heq
  obtain ⟨hs6_x, hs7_x, hc6_x, hc7_x, hs_x, _⟩ :=
    trig_maclaurin_Icc ⟨by norm_num, by norm_num⟩ (x := (1.2998627 : ℝ))
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hphi_le : phi1 p₀ 1.2998627 ≤ phi1 0.010004180 1.2998627 := by
      have hmul := mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 1.2998627 ^ 6)
      rw [phi1_apply, phi1_apply]; linarith
    have hb_le : phi1_b p₀ ≤ phi1_b 0.010004180 := phi1_b_strictMono.monotone hle
    have hb_hi := (phi1_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.010004180)).2
    have hdiv3 : (Real.sin 1.2998627 / 1.2998627) ^ 3 ≤
        (Real.sinMaclaurinPoly 7 1.2998627 / 1.2998627) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hs_x (by norm_num))
        (div_le_div_of_nonneg_right hs7_x (by norm_num)) 3
    have hphi_hi : phi1 0.010004180 1.2998627 ≤ -Real.cosMaclaurinPoly 6 1.2998627 +
        (Real.sinMaclaurinPoly 7 1.2998627 / 1.2998627) ^ 3 -
        1.2998627 ^ 4 / 15 + 0.010004180 * 1.2998627 ^ 6 := by
      rw [phi1_apply]; gcongr
    rw [sinMaclaurinPoly_seven_eq, cosMaclaurinPoly_six_eq] at hphi_hi
    have hsum_neg : phi1 0.010004180 1.2998627 + phi1_b 0.010004180 < 0 := by
      linarith [hphi_hi, hb_hi, show -(1 - 1.2998627 ^ 2 / 2 + 1.2998627 ^ 4 / 24 -
        1.2998627 ^ 6 / 720 + 1.2998627 ^ 8 / 40320 - 1.2998627 ^ 10 / 3628800) +
        ((1.2998627 - 1.2998627 ^ 3 / 6 + 1.2998627 ^ 5 / 120 - 1.2998627 ^ 7 / 5040 +
        1.2998627 ^ 9 / 362880 - 1.2998627 ^ 11 / 39916800 +
        1.2998627 ^ 13 / 6227020800) / 1.2998627) ^ 3 - 1.2998627 ^ 4 / 15 +
        0.010004180 * 1.2998627 ^ 6 + (8 / (3.14159265358 : ℝ) ^ 3 -
        3.14159265358 ^ 4 / 240 + 3.14159265359 ^ 6 / 64 * 0.010004180) < 0 by norm_num]
    have hneg_le : -phi1 p₀ 1.2998627 ≤ phi1_b p₀ := (neg_le_abs _).trans (hle₀ 1.2998627 hx_mem)
    linarith
  · by_contra hle; push Not at hle
    have hA_lt : A1 < 0.010004185 := lt_trans A1_bounds.2 (by norm_num)
    have hlt_B : (0.010004185 : ℝ) < B1 := lt_trans (by norm_num) B1_bounds.1
    obtain ⟨t_hi, ht_hi, ht_strict, hmin_hi, hextr_hi⟩ :=
      phi1_nike_of_mem_Ioo ⟨hA_lt, hlt_B⟩
    have ha_gt : (0 : ℝ) < 1.29985 := by norm_num
    have hb_lt : (1.29988 : ℝ) < π / 2 := by linarith [Real.pi_gt_d4]
    obtain ⟨hs6_a, hs7_a, _, hc7_a, hs_a, hc_a⟩ :=
      trig_maclaurin_Icc ⟨by norm_num, by norm_num⟩ (x := (1.29985 : ℝ))
    obtain ⟨hs6_b, hs7_b, hc6_b, _, hs_b, _⟩ :=
      trig_maclaurin_Icc ⟨by norm_num, by norm_num⟩ (x := (1.29988 : ℝ))
    have hda_neg : deriv (phi1 0.010004185) 1.29985 < 0 := by
      rw [(phi1_hasDerivAt 0.010004185 ha_gt.ne').deriv, phi1Deriv]
      have hsm_nn : 0 ≤ Real.sinMaclaurinPoly 6 1.29985 := by
        rw [sinMaclaurinPoly_six_eq]; norm_num
      have h2c := mul_le_mul (pow_le_pow_left₀ hs_a hs7_a 2) hc7_a hc_a (by positivity)
      have h3s := pow_le_pow_left₀ hsm_nn hs6_a 3
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2c (by norm_num : (0 : ℝ) ≤ 3))
        (by norm_num : (0 : ℝ) ≤ 1.29985 ^ 3)
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3s (by norm_num : (0 : ℝ) ≤ 3))
        (by norm_num : (0 : ℝ) ≤ 1.29985 ^ 4)
      simp only [sinMaclaurinPoly_six_eq, sinMaclaurinPoly_seven_eq,
        cosMaclaurinPoly_seven_eq] at hs7_a h1 h2
      norm_num at hs7_a h1 h2
      norm_num [mul_assoc] at h1 h2 hs7_a ⊢
      linarith [hs7_a, h1, h2]
    have hdb_pos : 0 < deriv (phi1 0.010004185) 1.29988 := by
      rw [(phi1_hasDerivAt 0.010004185 (by norm_num)).deriv, phi1Deriv]
      have hsm_nn : 0 ≤ Real.sinMaclaurinPoly 6 1.29988 := by
        rw [sinMaclaurinPoly_six_eq]; norm_num
      have hcm_nn : 0 ≤ Real.cosMaclaurinPoly 6 1.29988 := by
        rw [cosMaclaurinPoly_six_eq]; norm_num
      have h2c := mul_le_mul (pow_le_pow_left₀ hsm_nn hs6_b 2) hc6_b hcm_nn (by positivity)
      have h3s := pow_le_pow_left₀ hs_b hs7_b 3
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2c (by norm_num : (0 : ℝ) ≤ 3))
        (by norm_num : (0 : ℝ) ≤ 1.29988 ^ 3)
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3s (by norm_num : (0 : ℝ) ≤ 3))
        (by norm_num : (0 : ℝ) ≤ 1.29988 ^ 4)
      simp only [sinMaclaurinPoly_six_eq, sinMaclaurinPoly_seven_eq,
        cosMaclaurinPoly_six_eq] at hs6_b h1 h2
      norm_num at hs6_b h1 h2
      norm_num [mul_assoc] at h1 h2 hs6_b ⊢
      linarith [hs6_b, h1, h2]
    have ht_ab : t_hi ∈ Set.Ioo (1.29985 : ℝ) 1.29988 :=
      mem_Ioo_of_unique_min ha_gt (by norm_num) hb_lt ht_hi
        ((phi1_continuousOn_Ioi 0.010004185).mono fun _ hx ↦ hx.1)
        (phi1_hasDerivAt 0.010004185 ha_gt.ne').differentiableAt
        (phi1_hasDerivAt 0.010004185 (by norm_num)).differentiableAt
        ht_strict hextr_hi hda_neg hdb_pos
    have hmvt := double_mvt_abs_sub_le ⟨ht_ab.1.le, ht_ab.2.le⟩
      (⟨by norm_num, by norm_num⟩ : (1.2998627 : ℝ) ∈ Set.Icc 1.29985 1.29988)
      (fun y hy ↦ (phi1_hasDerivAt 0.010004185 (ha_gt.trans_le hy.1).ne').differentiableAt)
      (fun y hy ↦ (deriv_phi1_hasDerivAt 0.010004185 (ha_gt.trans_le hy.1)).differentiableAt)
      hmin_hi.deriv_eq_zero fun y hy ↦ by
        rw [(deriv_phi1_hasDerivAt 0.010004185 (ha_gt.trans_le hy.1)).deriv]
        exact phi1Deriv2_abs_le_on y hy
    have hmvt_le : phi1 0.010004185 1.2998627 - phi1 0.010004185 t_hi ≤ 1e-10 := by
      linarith [(abs_le.mp hmvt).2,
        show (0.1 : ℝ) * (1.29988 - 1.29985) ^ 2 ≤ 1e-10 by norm_num]
    have hsm_nn : 0 ≤ Real.sinMaclaurinPoly 6 1.2998627 := by
      rw [sinMaclaurinPoly_six_eq]; norm_num
    have hdiv3 : (Real.sinMaclaurinPoly 6 1.2998627 / 1.2998627) ^ 3 ≤
        (Real.sin 1.2998627 / 1.2998627) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hsm_nn (by norm_num))
        (div_le_div_of_nonneg_right hs6_x (by norm_num)) 3
    have hphi_lo : -Real.cosMaclaurinPoly 7 1.2998627 +
        (Real.sinMaclaurinPoly 6 1.2998627 / 1.2998627) ^ 3 -
        1.2998627 ^ 4 / 15 + 0.010004185 * 1.2998627 ^ 6 ≤ phi1 0.010004185 1.2998627 := by
      rw [phi1_apply]; gcongr
    rw [sinMaclaurinPoly_six_eq, cosMaclaurinPoly_seven_eq] at hphi_lo
    have hb_lo := (phi1_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.010004185)).1
    have hthi_pos : 0 < phi1 0.010004185 t_hi + phi1_b 0.010004185 := by
      linarith [hmvt_le, hphi_lo, hb_lo, show (1e-10 : ℝ) < -(1 - 1.2998627 ^ 2 / 2 +
        1.2998627 ^ 4 / 24 - 1.2998627 ^ 6 / 720 + 1.2998627 ^ 8 / 40320 -
        1.2998627 ^ 10 / 3628800 + 1.2998627 ^ 12 / 479001600) +
        ((1.2998627 - 1.2998627 ^ 3 / 6 + 1.2998627 ^ 5 / 120 - 1.2998627 ^ 7 / 5040 +
        1.2998627 ^ 9 / 362880 - 1.2998627 ^ 11 / 39916800) / 1.2998627) ^ 3 -
        1.2998627 ^ 4 / 15 + 0.010004185 * 1.2998627 ^ 6 + (8 / (3.14159265359 : ℝ) ^ 3 -
        3.14159265359 ^ 4 / 240 + 3.14159265358 ^ 6 / 64 * 0.010004185) by norm_num]
    have hmono_b : phi1_b 0.010004185 ≤ phi1_b p₀ := phi1_b_strictMono.monotone hle
    have hmono_phi : phi1 0.010004185 t₀ ≤ phi1 p₀ t₀ := by
      have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg ht₀.1.le 6)
      rw [phi1_apply, phi1_apply]; linarith
    have hmin_t : phi1 0.010004185 t_hi ≤ phi1 0.010004185 t₀ := by
      by_cases hteq : t₀ = t_hi
      · rw [hteq]
      · exact (ht_strict t₀ ht₀ hteq).le
    rw [abs_of_neg hneg₀] at heq; linarith

/-- Certified rational bracket `p₀ ∈ (0.010004, 0.010005)` for the minimax parameter `p₀`
of Statement 1. -/
theorem statement1_p0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A1 B1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi1 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p₀) u → u = t₀)
    (heq : |phi1 p₀ t₀| = phi1_b p₀) :
    p₀ ∈ Set.Ioo (0.010004 : ℝ) 0.010005 := by
  have hs := phi1_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Certified rational bracket `d₀ = phi1_b p₀ ∈ (0.0024209, 0.0024210)` for the minimax
approximation error of Statement 1. -/
theorem statement1_d0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A1 B1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi1 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi1 p₀) u → u = t₀)
    (heq : |phi1 p₀ t₀| = phi1_b p₀) :
    phi1_b p₀ ∈ Set.Ioo (0.0024209 : ℝ) 0.0024210 := by
  have hs := phi1_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  have hlo : phi1_b (0.010004180 : ℝ) < phi1_b p₀ := phi1_b_strictMono hs.1
  have hhi : phi1_b p₀ < phi1_b (0.010004185 : ℝ) := phi1_b_strictMono hs.2
  have hb_lo := (phi1_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.010004180)).1
  have hb_hi := (phi1_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.010004185)).2
  exact ⟨by linarith [show (0.0024209 : ℝ) < 8 / 3.14159265359 ^ 3 - 3.14159265359 ^ 4 / 240 +
      3.14159265358 ^ 6 / 64 * 0.010004180 by norm_num],
    by linarith [show 8 / (3.14159265358 : ℝ) ^ 3 - 3.14159265358 ^ 4 / 240 +
      3.14159265359 ^ 6 / 64 * 0.010004185 < 0.0024210 by norm_num]⟩

/-! ### Proposition 1 and Mortici's Theorem 1 -/

/-- Proposition 1: sharp sixth-order Wilker-cube double inequality on `(0, π / 2)` with
best-possible constants `A₁` and `B₁`. -/
theorem proposition1 :
    (∀ x ∈ Set.Ioo 0 (π / 2),
      -x ^ 4 / 15 + A1 * x ^ 6 < Real.cos x - (Real.sin x / x) ^ 3 ∧
      Real.cos x - (Real.sin x / x) ^ 3 < -x ^ 4 / 15 + B1 * x ^ 6) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        -x ^ 4 / 15 + p * x ^ 6 ≤ Real.cos x - (Real.sin x / x) ^ 3) → p ≤ A1) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        Real.cos x - (Real.sin x / x) ^ 3 ≤ -x ^ 4 / 15 + p * x ^ 6) → B1 ≤ p) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  refine ⟨fun x hx ↦ ⟨(statement1_i A1 ⟨A1_pos, le_rfl⟩ x hx).2,
      (statement1_iii B1 le_rfl x hx).1⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine ge_of_tendsto g1_tendsto_nhdsLT_pi_div_two ?_
    filter_upwards [Ioo_mem_nhdsLT hpi2] with x hx
    have hphi : phi1 p x ≤ 0 := by rw [phi1_apply]; linarith [hp x hx]
    rw [phi1_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hphi (pow_pos hx.1 6))
  · refine le_of_tendsto g1_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hpi2] with x hx
    have hphi : 0 ≤ phi1 p x := by rw [phi1_apply]; linarith [hp x hx]
    rw [phi1_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hphi (pow_pos hx.1 6))

/-- Mortici's Theorem 1: for every `x ∈ (0, π / 2)`,
`-x ^ 4 / 15 < cos x - (sin x / x) ^ 3 < -x ^ 4 / 15 + (23 / 1890) * x ^ 6`. -/
theorem theorem1_mortici :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      -x ^ 4 / 15 < Real.cos x - (Real.sin x / x) ^ 3 ∧
      Real.cos x - (Real.sin x / x) ^ 3 < -x ^ 4 / 15 + 23 / 1890 * x ^ 6 := by
  intro x hx
  have hprop := proposition1.1 x hx
  have htail : 0 < A1 * x ^ 6 := mul_pos A1_pos (pow_pos hx.1 6)
  exact ⟨by linarith [hprop.1], by simpa [B1_def] using hprop.2⟩

end

end Papers.arxiv_2404_05733
