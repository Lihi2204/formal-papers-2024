module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_03431.EnergyEstimates
public import Papers.arxiv_2405_03431.EulerBootstrap
public import Papers.arxiv_2405_03431.EulerEnergyDecay
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section III Second-Order Energy Differential Inequality

Formalizes the second-order integration-by-parts decomposition and weighted energy differential
inequality `order2_deriv_bound` (component of `\eqref{354}`) in Section III of
`arXiv:2405.03431v1` under standard Lean axioms.

## Source correspondence
- Section III, Equations `(353)`--`(356)` of `fluid_instabilities.tex`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set

/-! ### 1. Algebraic, Integral, and Regularity Helpers -/

private lemma int_add2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (f x + g x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), f x) + ∫ x in (0 : ℝ)..(2 * Real.pi), g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 (2 * Real.pi))
    (hg.intervalIntegrable 0 (2 * Real.pi))

private lemma abs_mul2 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private lemma abs_mul3 {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C :=
  abs_mul2 (abs_mul2 ha hb) hc

private lemma abs_mul_le_half_sum_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private lemma abs_term_sq {X q Q B : ℝ} (hX : |X| ≤ B) (hq : q ^ 2 ≤ Q) :
    |X * q ^ 2| ≤ B * Q := by
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul hX hq (sq_nonneg q) ((abs_nonneg X).trans hX)

private lemma abs_term_mul {X f g Q B : ℝ} (hX : |X| ≤ B) (hfg : f ^ 2 + g ^ 2 ≤ Q) :
    |X * (f * g)| ≤ (B / 2) * Q := by
  rw [abs_mul]
  have h1 : |f * g| ≤ Q / 2 := (abs_mul_le_half_sum_sq f g).trans (by linarith)
  exact (mul_le_mul hX h1 (abs_nonneg _) ((abs_nonneg X).trans hX)).trans_eq (by ring)

private lemma abs_term_mul' {X f g Q C : ℝ} (hX : |X| ≤ 2 * C) (hfg : f ^ 2 + g ^ 2 ≤ Q) :
    |X * (f * g)| ≤ C * Q :=
  (abs_term_mul hX hfg).trans_eq (by ring)

private lemma abs_sum3_le {a b c A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (h : A + B + C ≤ D) : |a + b + c| ≤ D := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_sum7_le {a1 a2 a3 a4 a5 a6 a7 A1 A2 A3 A4 A5 A6 A7 D : ℝ}
    (h1 : |a1| ≤ A1) (h2 : |a2| ≤ A2) (h3 : |a3| ≤ A3) (h4 : |a4| ≤ A4)
    (h5 : |a5| ≤ A5) (h6 : |a6| ≤ A6) (h7 : |a7| ≤ A7)
    (h : A1 + A2 + A3 + A4 + A5 + A6 + A7 ≤ D) :
    |a1 + a2 + a3 + a4 + a5 + a6 + a7| ≤ D := by
  linarith [abs_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7,
    abs_add_le (a1 + a2 + a3 + a4 + a5) a6, abs_add_le (a1 + a2 + a3 + a4) a5,
    abs_add_le (a1 + a2 + a3) a4, abs_add_le (a1 + a2) a3, abs_add_le a1 a2]

private lemma abs_sum8_le {a1 a2 a3 a4 a5 a6 a7 a8 A1 A2 A3 A4 A5 A6 A7 A8 D : ℝ}
    (h1 : |a1| ≤ A1) (h2 : |a2| ≤ A2) (h3 : |a3| ≤ A3) (h4 : |a4| ≤ A4)
    (h5 : |a5| ≤ A5) (h6 : |a6| ≤ A6) (h7 : |a7| ≤ A7) (h8 : |a8| ≤ A8)
    (h : A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 ≤ D) :
    |a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8| ≤ D := by
  linarith [abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8,
    abs_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7, abs_add_le (a1 + a2 + a3 + a4 + a5) a6,
    abs_add_le (a1 + a2 + a3 + a4) a5, abs_add_le (a1 + a2 + a3) a4,
    abs_add_le (a1 + a2) a3, abs_add_le a1 a2]

private lemma integral_eq_add4 {f g a b c d : ℝ → ℝ}
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (hpt : ∀ x, f x = g x + a x + b x + c x + d x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), f x =
      (∫ x in (0 : ℝ)..(2 * Real.pi), g x) + (∫ x in (0 : ℝ)..(2 * Real.pi), a x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), b x) + (∫ x in (0 : ℝ)..(2 * Real.pi), c x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), d x) := by
  rw [show f = fun x ↦ g x + a x + b x + c x + d x from funext hpt,
    int_add2 (((hg.fun_add ha).fun_add hb).fun_add hc) hd,
    int_add2 ((hg.fun_add ha).fun_add hb) hc, int_add2 (hg.fun_add ha) hb, int_add2 hg ha]

private lemma integral_sum4_sq_le_energy_ten {K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    {v L : ℝ → ℝ} (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv v x ^ 2 + deriv (deriv v) x ^ 2 +
      deriv L x ^ 2 + deriv (deriv L) x ^ 2) ≤ (10 / K) * baseFluidEnergy2 K v L := by
  set E₀ := baseFluidEnergy2 K v L
  have hE₀_nn : 0 ≤ E₀ := baseFluidEnergy2_nonneg hK₀.le v L
  have hcomp := periodicL2Sq_comp_le_energy hK₀ hK₁ v L
  have hc : 0 ≤ K / (2 * (1 + K) ^ 2) := by positivity
  have hE : E₀ = (1 / 2) * periodicL2Sq (deriv v) +
      (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv L) + (1 / 2) * periodicL2Sq (deriv (deriv v)) +
      (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv (deriv L)) := by
    dsimp [E₀]; rw [baseFluidEnergy2_apply, baseFluidEnergy_apply, baseFluidEnergy_apply]; ring
  have h2_le : (2 : ℝ) ≤ 1 / K := by rw [le_div_iff₀ hK₀]; linarith
  have hu1_sq : periodicL2Sq (deriv v) ≤ (1 / K) * E₀ :=
    (by linarith [mul_nonneg hc (periodicL2Sq_nonneg (deriv L)),
      periodicL2Sq_nonneg (deriv (deriv v)),
      mul_nonneg hc (periodicL2Sq_nonneg (deriv (deriv L)))] :
      periodicL2Sq (deriv v) ≤ 2 * E₀).trans (mul_le_mul_of_nonneg_right h2_le hE₀_nn)
  have hu2_sq : periodicL2Sq (deriv (deriv v)) ≤ (1 / K) * E₀ :=
    (by linarith [periodicL2Sq_nonneg (deriv v),
      mul_nonneg hc (periodicL2Sq_nonneg (deriv L)),
      mul_nonneg hc (periodicL2Sq_nonneg (deriv (deriv L)))] :
      periodicL2Sq (deriv (deriv v)) ≤ 2 * E₀).trans (mul_le_mul_of_nonneg_right h2_le hE₀_nn)
  have c1 : Continuous (fun x ↦ deriv v x ^ 2) := (hv3.continuous_deriv (by norm_num)).fun_pow 2
  have c2 : Continuous (fun x ↦ deriv (deriv v) x ^ 2) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp hv3).2.2.continuous_deriv (by norm_num)).fun_pow 2
  have c3 : Continuous (fun x ↦ deriv L x ^ 2) := (hL3.continuous_deriv (by norm_num)).fun_pow 2
  have c4 : Continuous (fun x ↦ deriv (deriv L) x ^ 2) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp hL3).2.2.continuous_deriv (by norm_num)).fun_pow 2
  rw [int_add2 ((c1.fun_add c2).fun_add c3) c4, int_add2 (c1.fun_add c2) c3,
    int_add2 c1 c2, ← periodicL2Sq_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply,
    ← periodicL2Sq_apply]
  have hsum : (1 / K) * E₀ + (1 / K) * E₀ + (4 / K) * E₀ + (4 / K) * E₀ = (10 / K) * E₀ := by ring
  linarith [hu1_sq, hu2_sq, hcomp.2.2.1, hcomp.2.2.2, hsum]

private lemma cont_derivs3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) ∧
      Continuous (deriv (deriv (deriv f))) := by
  have h1 : ContDiff ℝ 2 (deriv f) := by simpa using (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := by simpa using (contDiff_succ_iff_deriv.mp h1).2.2
  exact ⟨hf.continuous, h1.continuous, h2.continuous, h2.continuous_deriv (by norm_num)⟩

private lemma contOn_coeffs {X : Type*} [TopologicalSpace X] {S : Set X} {α K : ℝ} {u : X → ℝ}
    (hu : ContinuousOn u S) (hden : ∀ p ∈ S, 1 - K * u p ^ 2 ≠ 0) :
    ContinuousOn (fun p ↦ pCoeff K (u p)) S ∧
    ContinuousOn (fun p ↦ pCoeff₁ K (u p)) S ∧
    ContinuousOn (fun p ↦ pCoeff₂ K (u p)) S ∧
    ContinuousOn (fun p ↦ aCoeff K (u p)) S ∧
    ContinuousOn (fun p ↦ aCoeff₁ K (u p)) S ∧
    ContinuousOn (fun p ↦ aCoeff₂ K (u p)) S ∧
    ContinuousOn (fun p ↦ bCoeff K (u p)) S ∧
    ContinuousOn (fun p ↦ bCoeff₁ K (u p)) S ∧
    ContinuousOn (fun p ↦ bCoeff₂ K (u p)) S ∧
    ContinuousOn (fun p ↦ rvCoeff α K (u p)) S ∧
    ContinuousOn (fun p ↦ rvCoeff₁ α K (u p)) S ∧
    ContinuousOn (fun p ↦ rvCoeff₂ α K (u p)) S ∧
    ContinuousOn (fun p ↦ rLCoeff α K (u p)) S ∧
    ContinuousOn (fun p ↦ rLCoeff₁ α K (u p)) S ∧
    ContinuousOn (fun p ↦ rLCoeff₂ α K (u p)) S := by
  have hu2 := hu.fun_pow 2; have hu3 := hu.fun_pow 3; have hu4 := hu.fun_pow 4
  have hd1 : ContinuousOn (fun p ↦ 1 - K * u p ^ 2) S :=
    continuousOn_const.fun_sub (continuousOn_const.fun_mul hu2)
  have hd2 := hd1.fun_pow 2; have hd3 := hd1.fun_pow 3
  have h2 : ∀ p ∈ S, (1 - K * u p ^ 2) ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hden p hp)
  have h3 : ∀ p ∈ S, (1 - K * u p ^ 2) ^ 3 ≠ 0 := fun p hp ↦ pow_ne_zero 3 (hden p hp)
  have h1u2 : ContinuousOn (fun p ↦ 1 - u p ^ 2) S := continuousOn_const.fun_sub hu2
  have hKu2 : ContinuousOn (fun p ↦ K - 2 + K * u p ^ 2) S :=
    continuousOn_const.fun_add (continuousOn_const.fun_mul hu2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [pCoeff_apply]; exact continuousOn_const.div hd1 hden
  · simp_rw [pCoeff₁_apply]; exact (continuousOn_const.fun_mul hu).div hd2 h2
  · simp_rw [pCoeff₂_apply]
    exact (continuousOn_const.fun_add (continuousOn_const.fun_mul hu2)).div hd3 h3
  · simp_rw [aCoeff_apply]; exact (continuousOn_const.fun_mul hu).div hd1 hden
  · simp_rw [aCoeff₁_apply]
    exact (continuousOn_const.fun_mul (continuousOn_const.fun_add
      (continuousOn_const.fun_mul hu2))).div hd2 h2
  · simp_rw [aCoeff₂_apply]
    exact (continuousOn_const.fun_mul ((continuousOn_const.fun_mul hu).fun_add
      (continuousOn_const.fun_mul hu3))).div hd3 h3
  · simp_rw [bCoeff_apply]; exact (h1u2.fun_pow 2).div hd1 hden
  · simp_rw [bCoeff₁_apply]
    exact (((continuousOn_const.fun_mul hu).fun_mul h1u2).fun_mul hKu2).div hd2 h2
  · simp_rw [bCoeff₂_apply]
    exact ((((continuousOn_const.fun_add (continuousOn_const.fun_mul hu2)).fun_sub
      (continuousOn_const.fun_mul hu4)).fun_mul hd1).fun_add
      ((continuousOn_const.fun_mul hu).fun_mul
        (((continuousOn_const.fun_mul hu).fun_mul h1u2).fun_mul hKu2))).div hd3 h3
  · simp_rw [rvCoeff_apply]; exact (continuousOn_const.fun_mul hu3).div hd1 hden
  · simp_rw [rvCoeff₁_apply]
    exact (continuousOn_const.fun_mul ((continuousOn_const.fun_mul hu2).fun_sub
      (continuousOn_const.fun_mul hu4))).div hd2 h2
  · simp_rw [rvCoeff₂_apply]
    exact (continuousOn_const.fun_mul ((continuousOn_const.fun_mul hu).fun_add
      (continuousOn_const.fun_mul hu3))).div hd3 h3
  · simp_rw [rLCoeff_apply]; exact (continuousOn_const.fun_mul hu2).div hd1 hden
  · simp_rw [rLCoeff₁_apply]
    exact (continuousOn_const.fun_mul (continuousOn_const.fun_mul hu)).div hd2 h2
  · simp_rw [rLCoeff₂_apply]
    exact (continuousOn_const.fun_mul (continuousOn_const.fun_add
      (continuousOn_const.fun_mul hu2))).div hd3 h3

private lemma contOn_eulerRhs {X : Type*} [TopologicalSpace X] {S : Set X} {α K : ℝ}
    {t w u u1 u2 u3 l1 l2 l3 : X → ℝ}
    (ct : ContinuousOn t S) (ht_ne : ∀ p ∈ S, t p ≠ 0)
    (cr : ContinuousOn (fun p ↦ t p ^ (-α)) S) (cw : ContinuousOn w S)
    (cu : ContinuousOn u S) (cu1 : ContinuousOn u1 S) (cu2 : ContinuousOn u2 S)
    (cu3 : ContinuousOn u3 S) (cl1 : ContinuousOn l1 S) (cl2 : ContinuousOn l2 S)
    (cl3 : ContinuousOn l3 S) (hden : ∀ p ∈ S, 1 - K * u p ^ 2 ≠ 0) :
    ContinuousOn (fun p ↦ eulerVelRhsWith (fun _ ↦ w p) α K (t p) (u p) (u1 p) (l1 p)) S ∧
    ContinuousOn (fun p ↦ velRhs1 α K (t p) (w p) (u p) (u1 p) (u2 p) (l1 p) (l2 p)) S ∧
    ContinuousOn (fun p ↦ velRhs2 α K (t p) (w p) (u p) (u1 p) (u2 p) (u3 p)
      (l1 p) (l2 p) (l3 p)) S ∧
    ContinuousOn (fun p ↦ eulerLogRhoRhsWith (fun _ ↦ w p) α K (t p) (u p) (u1 p) (l1 p)) S ∧
    ContinuousOn (fun p ↦ logRhoRhs1 α K (t p) (w p) (u p) (u1 p) (u2 p) (l1 p) (l2 p)) S ∧
    ContinuousOn (fun p ↦ logRhoRhs2 α K (t p) (w p) (u p) (u1 p) (u2 p) (u3 p)
      (l1 p) (l2 p) (l3 p)) S := by
  rcases contOn_coeffs (α := α) cu hden with
    ⟨cp, cp1, cp2, ca, ca1, ca2, cb, cb1, cb2, crv, crv1, crv2, crL, crL1, crL2⟩
  have ht_inv : ContinuousOn (fun p ↦ -(α * (1 - 3 * K) / t p)) S :=
    (continuousOn_const.div ct ht_ne).fun_neg
  have hcrK : ContinuousOn (fun p ↦ t p ^ (-α) * (K / (1 + K))) S :=
    cr.fun_mul continuousOn_const
  have hcr1K : ContinuousOn (fun p ↦ -t p ^ (-α) * (1 + K)) S :=
    cr.fun_neg.fun_mul continuousOn_const
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [eulerVelRhsWith_eq_coeffs]
    exact (((ht_inv.fun_mul cu).fun_sub (cr.fun_mul (ca.fun_mul cu1))).fun_sub
      (hcrK.fun_mul (cb.fun_mul cl1))).fun_add (cw.fun_mul crv)
  · simp_rw [velRhs1_apply]
    exact (((ht_inv.fun_mul cu1).fun_sub (cr.fun_mul ((ca1.fun_mul (cu1.fun_pow 2)).fun_add
      (ca.fun_mul cu2)))).fun_sub (hcrK.fun_mul (((cb1.fun_mul cu1).fun_mul cl1).fun_add
      (cb.fun_mul cl2)))).fun_add (cw.fun_mul (crv1.fun_mul cu1))
  · simp_rw [velRhs2_apply]
    exact (((ht_inv.fun_mul cu2).fun_sub (cr.fun_mul (((ca2.fun_mul (cu1.fun_pow 3)).fun_add
      (((continuousOn_const.fun_mul ca1).fun_mul cu1).fun_mul cu2)).fun_add
      (ca.fun_mul cu3)))).fun_sub (hcrK.fun_mul ((((cb2.fun_mul (cu1.fun_pow 2)).fun_mul
      cl1).fun_add ((cb1.fun_mul cu2).fun_mul cl1)).fun_add (((continuousOn_const.fun_mul
      cb1).fun_mul cu1).fun_mul cl2) |>.fun_add (cb.fun_mul cl3)))).fun_add
      (cw.fun_mul ((crv2.fun_mul (cu1.fun_pow 2)).fun_add (crv1.fun_mul cu2)))
  · simp_rw [eulerLogRhoRhsWith_eq_coeffs]
    exact ((hcr1K.fun_mul (cp.fun_mul cu1)).fun_sub (cr.fun_mul (ca.fun_mul cl1))).fun_add
      (cw.fun_mul crL)
  · simp_rw [logRhoRhs1_apply]
    exact ((hcr1K.fun_mul ((cp1.fun_mul (cu1.fun_pow 2)).fun_add (cp.fun_mul cu2))).fun_sub
      (cr.fun_mul (((ca1.fun_mul cu1).fun_mul cl1).fun_add (ca.fun_mul cl2)))).fun_add
      (cw.fun_mul (crL1.fun_mul cu1))
  · simp_rw [logRhoRhs2_apply]
    exact ((hcr1K.fun_mul (((cp2.fun_mul (cu1.fun_pow 3)).fun_add (((continuousOn_const.fun_mul
      cp1).fun_mul cu1).fun_mul cu2)).fun_add (cp.fun_mul cu3))).fun_sub (cr.fun_mul
      ((((ca2.fun_mul (cu1.fun_pow 2)).fun_mul cl1).fun_add ((ca1.fun_mul cu2).fun_mul
      cl1)).fun_add (((continuousOn_const.fun_mul ca1).fun_mul cu1).fun_mul cl2) |>.fun_add
      (ca.fun_mul cl3)))).fun_add (cw.fun_mul ((crL2.fun_mul (cu1.fun_pow 2)).fun_add
      (crL1.fun_mul cu2)))

private lemma euler_ibp_weights {K : ℝ} {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hv1 : ContDiff ℝ 1 v)
    (hden : ∀ x, 1 - K * v x ^ 2 ≠ 0) :
    ContDiff ℝ 1 (fun x ↦ aCoeff K (v x)) ∧
    Function.Periodic (fun x ↦ aCoeff K (v x)) (2 * Real.pi) ∧
    ContDiff ℝ 1 (fun x ↦ bCoeff K (v x)) ∧
    Function.Periodic (fun x ↦ bCoeff K (v x)) (2 * Real.pi) ∧
    ContDiff ℝ 1 (fun x ↦ (1 - v x ^ 2) ^ 2 * aCoeff K (v x)) ∧
    Function.Periodic (fun x ↦ (1 - v x ^ 2) ^ 2 * aCoeff K (v x)) (2 * Real.pi) ∧
    (∀ x, deriv (fun y ↦ aCoeff K (v y)) x = aCoeff₁ K (v x) * deriv v x) ∧
    (∀ x, deriv (fun y ↦ bCoeff K (v y)) x = bCoeff₁ K (v x) * deriv v x) ∧
    (∀ x, deriv (fun y ↦ (1 - v y ^ 2) ^ 2 * aCoeff K (v y)) x =
      (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
        deriv v x) := by
  have ha_reg : ContDiff ℝ 1 (fun x ↦ aCoeff K (v x)) := by
    simp_rw [aCoeff_apply]; fun_prop (disch := exact hden)
  have hb_reg : ContDiff ℝ 1 (fun x ↦ bCoeff K (v x)) := by
    simp_rw [bCoeff_apply]; fun_prop (disch := exact hden)
  have hwL_reg : ContDiff ℝ 1 (fun x ↦ (1 - v x ^ 2) ^ 2 * aCoeff K (v x)) :=
    ((contDiff_const.sub (hv1.pow 2)).pow 2).mul ha_reg
  have hda : ∀ x, HasDerivAt v (deriv v x) x := fun x ↦
    ((contDiff_one_iff_deriv.mp hv1).1 x).hasDerivAt
  refine ⟨ha_reg, fun x ↦ by dsimp; rw [hv_per x], hb_reg, fun x ↦ by dsimp; rw [hv_per x],
    hwL_reg, fun x ↦ by dsimp; rw [hv_per x],
    fun x ↦ ((hasDerivAt_aCoeff (hden x)).1.comp x (hda x)).deriv,
    fun x ↦ ((hasDerivAt_bCoeff (hden x)).1.comp x (hda x)).deriv,
    fun x ↦ ?_⟩
  have h1 := (((hda x).pow 2).const_sub 1).pow 2
  have h2 := (hasDerivAt_aCoeff (hden x)).1.comp x (hda x)
  exact ((h1.mul h2).congr_deriv (by
    dsimp only [Pi.pow_apply, Function.comp_apply]; ring)).deriv

private lemma param_bounds_AK {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K)
    (hK₁ : K < 1 / 3) :
    0 < energyCrossCoeff α K ∧ energyCrossCoeff α K ≤ 1 / 2 ∧
    K / (1 + K) ≤ 1 / 4 ∧ K / (1 + K) ^ 2 ≤ 1 / 4 ∧
    energyCrossCoeff α K * (1 + K) ≤ 1 / 2 ∧
    energyCrossCoeff α K * (K / (1 + K)) ≤ 1 / 2 ∧
    energyCrossCoeff α K * (α * (1 - 3 * K)) ≤ 1 / 2 := by
  have h1pK : 1 + K ≠ 0 := by linarith
  have hc_pos : 0 < energyCrossCoeff α K := by
    rw [energyCrossCoeff_apply]; exact div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have hc_le : energyCrossCoeff α K ≤ 1 / 2 := by
    rw [energyCrossCoeff_apply, div_le_iff₀ (by linarith)]; nlinarith
  have hKK : K / (1 + K) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hKK2 : K / (1 + K) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hc1pK : energyCrossCoeff α K * (1 + K) ≤ 1 / 2 := by
    rw [energyCrossCoeff_apply]; field_simp [h1pK]; nlinarith
  have hcKK : energyCrossCoeff α K * (K / (1 + K)) ≤ 1 / 2 :=
    (mul_le_mul hc_le (hKK.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) (by positivity)
      (by norm_num)).trans (by norm_num)
  have hcα : energyCrossCoeff α K * (α * (1 - 3 * K)) ≤ 1 / 2 :=
    (mul_le_mul hc_le (by nlinarith : α * (1 - 3 * K) ≤ 1) (mul_nonneg hα₀.le (by linarith))
      (by norm_num)).trans (by norm_num)
  exact ⟨hc_pos, hc_le, hKK, hKK2, hc1pK, hcKK, hcα⟩

private lemma cross_lin_dt_bound {α K t E₀ I : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht_pos : 0 < t) (hI : |I| ≤ (4 / K) * E₀) :
    -(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I +
      (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) * I ≤
      (4 / K) * (t ^ (-(1 - α)) / t) * E₀ := by
  set c := energyCrossCoeff α K
  rcases param_bounds_AK hα₀ hα₁ hK₀ hK₁ with ⟨hc_pos, hc_le, -, -, -, -, hcα⟩
  have hpow_nn : 0 ≤ t ^ (-(1 - α)) / t := div_nonneg (Real.rpow_nonneg ht_pos.le _) ht_pos.le
  have h1 : -(c * (1 - α) * t ^ (-(1 - α)) / t) * I ≤ (2 / K) * (t ^ (-(1 - α)) / t) * E₀ := by
    have hco : |-(c * (1 - α) * t ^ (-(1 - α)) / t)| ≤ 1 / 2 * (t ^ (-(1 - α)) / t) := by
      rw [abs_neg, show c * (1 - α) * t ^ (-(1 - α)) / t =
        c * (1 - α) * (t ^ (-(1 - α)) / t) by ring,
        abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le (by linarith)) hpow_nn)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hpow_nn
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul hco hI (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : (-c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) * I ≤
      (2 / K) * (t ^ (-(1 - α)) / t) * E₀ := by
    have hco : |-c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)| ≤ 1 / 2 * (t ^ (-(1 - α)) / t) := by
      rw [show -c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t) =
        -(c * (α * (1 - 3 * K)) * (t ^ (-(1 - α)) / t)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le (by nlinarith)) hpow_nn)]
      exact mul_le_mul_of_nonneg_right hcα hpow_nn
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul hco hI (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have heq : (2 / K) * (t ^ (-(1 - α)) / t) * E₀ + (2 / K) * (t ^ (-(1 - α)) / t) * E₀ =
      (4 / K) * (t ^ (-(1 - α)) / t) * E₀ := by ring
  change -(c * (1 - α) * t ^ (-(1 - α)) / t) * I +
      (-c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) * I ≤ (4 / K) * (t ^ (-(1 - α)) / t) * E₀
  linarith [h1, h2, heq]

private lemma wt_fv_int_bound {α K t S E₀ : ℝ} (hK₀ : 0 < K)
    {u Fv g : ℝ → ℝ} (cu : Continuous u) (cFv : Continuous Fv) (cg : Continuous g)
    (hpt : ∀ x, |1 - u x ^ 2| * |u x * Fv x| ≤
      Real.sqrt (2 * Real.pi) ^ 2 * S ^ 2 / t + 2 * Real.sqrt (2 * Real.pi) * t ^ (-α) * S)
    (hsq : periodicL2Sq g ≤ (4 / K) * E₀)
    (hco_nn : 0 ≤ Real.sqrt (2 * Real.pi) ^ 2 * S ^ 2 / t +
      2 * Real.sqrt (2 * Real.pi) * t ^ (-α) * S) :
    -(2 * K / (1 + K) ^ 2) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u x ^ 2) * u x * Fv x * g x ^ 2) ≤
      ((8 * Real.sqrt (2 * Real.pi) ^ 2 / K) * (S ^ 2 / t) +
        (16 * Real.sqrt (2 * Real.pi) / K) * t ^ (-α) * S) * E₀ := by
  have h2KK2 : 2 * K / (1 + K) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hint_c : Continuous (fun x ↦ -(2 * K / (1 + K) ^ 2) *
      ((1 - u x ^ 2) * u x * Fv x * g x ^ 2)) := by fun_prop
  have hrhs_c : Continuous (fun x ↦ 2 * (Real.sqrt (2 * Real.pi) ^ 2 * S ^ 2 / t +
      2 * Real.sqrt (2 * Real.pi) * t ^ (-α) * S) * g x ^ 2) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hint_c.intervalIntegrable _ _) (hrhs_c.intervalIntegrable _ _) fun x _ ↦ by
      have h1 : |-(2 * K / (1 + K) ^ 2) * ((1 - u x ^ 2) * u x * Fv x * g x ^ 2)| ≤
          2 * (|1 - u x ^ 2| * |u x * Fv x|) * g x ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_mul,
          abs_pow, sq_abs, show |1 - u x ^ 2| * |u x| * |Fv x| * g x ^ 2 =
            (|1 - u x ^ 2| * |u x * Fv x|) * g x ^ 2 by rw [abs_mul]; ring]
        exact (mul_le_mul_of_nonneg_right h2KK2 (by positivity)).trans_eq (by ring)
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpt x) (by norm_num)) (sq_nonneg _)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← periodicL2Sq_apply] at hmono
  exact (hmono.trans (mul_le_mul_of_nonneg_left hsq (by linarith))).trans_eq (by ring)

private lemma u_mul_fv_bound {wSrc : ℝ → ℝ} {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t) (hw : |wSrc t| ≤ t ^ (-α))
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi)) (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L)
    (hv_half : ∀ x, |v x| ≤ 1 / 2) :
    let σ := Real.sqrt (2 * Real.pi)
    let S := perturbationH2Norm v L + |periodicMean2Pi v|
    ∀ x, |1 - v x ^ 2| * |v x * eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x)| ≤
      σ ^ 2 * S ^ 2 / t + 2 * σ * t ^ (-α) * S := by
  intro σ S x
  have ht_pos : 0 < t := by linarith
  have hv1 : ContDiff ℝ 1 v := hv3.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv3.of_le (by norm_num)
  have hL2 : ContDiff ℝ 2 L := hL3.of_le (by norm_num)
  have huv : |v x| ≤ σ * S := by
    have h := abs_le_mean_add_perturbationH2Norm (L := L) hv_per hv1 x
    nlinarith [abs_nonneg (periodicMean2Pi v), perturbationH2Norm_nonneg v L,
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi] : 1 ≤ 2 * Real.pi)]
  have hu1 : |deriv v x| ≤ σ * S := by
    have h := abs_deriv_vel_le_perturbationH2Norm (L := L) hv_per hv2 x
    nlinarith [abs_nonneg (periodicMean2Pi v), Real.sqrt_nonneg (2 * Real.pi)]
  have hl1 : |deriv L x| ≤ σ * S := by
    have h := abs_deriv_logRho_le_perturbationH2Norm (v := v) hL_per hL2 x
    nlinarith [abs_nonneg (periodicMean2Pi v), Real.sqrt_nonneg (2 * Real.pi)]
  have h1mu : |1 - v x ^ 2| ≤ 1 := by
    have := abs_le.mp (hv_half x); exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hbd := hv_half x
  rcases aCoeff_bounds hK₀ hK₁ hbd with ⟨ha, -, -⟩
  rcases bCoeff_bounds hK₀ hK₁ hbd with ⟨hb, -, -, -⟩
  rcases rCoeff_bounds hα₀ hα₁ hK₀ hK₁ hbd with ⟨hrv, -, -, -, -⟩
  have ha_bd : |aCoeff K (v x)| ≤ 1 := ha.trans (by linarith)
  have hKK : |K / (1 + K)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; linarith
  have hrpow_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have hnt : |-t ^ (-α)| ≤ t ^ (-α) := by rw [abs_neg, abs_of_nonneg hrpow_nn]
  have hlin : |-(α * (1 - 3 * K) / t) * v x ^ 2| ≤ σ ^ 2 * S ^ 2 / t := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos ht_pos, abs_of_pos (mul_pos hα₀ (by linarith)),
      abs_pow, sq_abs]
    have hsq : v x ^ 2 ≤ σ ^ 2 * S ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) huv 2; rwa [sq_abs, mul_pow] at this
    exact (mul_le_mul (div_le_div_of_nonneg_right (by nlinarith : α * (1 - 3 * K) ≤ 1) ht_pos.le)
      hsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have t2 : |-t ^ (-α) * (aCoeff K (v x) * v x * deriv v x)| ≤ (1 / 2) * σ * t ^ (-α) * S := by
    rw [show -t ^ (-α) * (aCoeff K (v x) * v x * deriv v x) =
      (-t ^ (-α)) * (aCoeff K (v x) * v x) * deriv v x by ring]
    exact (abs_mul3 hnt ((abs_mul2 ha_bd hbd).trans (by norm_num : 1 * (1 / 2 : ℝ) ≤ 1 / 2))
      hu1).trans_eq (by ring)
  have t3 : |-t ^ (-α) * ((K / (1 + K)) * bCoeff K (v x) * v x * deriv L x)| ≤
      σ * t ^ (-α) * S := by
    rw [show -t ^ (-α) * ((K / (1 + K)) * bCoeff K (v x) * v x * deriv L x) =
      (-t ^ (-α)) * (K / (1 + K) * bCoeff K (v x) * v x) * deriv L x by ring]
    exact (abs_mul3 hnt ((abs_mul3 hKK hb hbd).trans
      (by norm_num : 1 * 2 * (1 / 2 : ℝ) ≤ 1)) hl1).trans_eq (by ring)
  have t4 : |wSrc t * (v x * rvCoeff α K (v x))| ≤ (1 / 2) * σ * t ^ (-α) * S := by
    have hrv3 : |rvCoeff α K (v x)| ≤ 1 / 2 := by
      have h3 : |v x| ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ (abs_nonneg _) hbd 3).trans_eq (by norm_num)
      linarith
    exact (abs_mul2 hw (abs_mul2 huv hrv3)).trans_eq (by ring)
  have hfv : |v x * eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x)| ≤
      σ ^ 2 * S ^ 2 / t + 2 * σ * t ^ (-α) * S := by
    rw [eulerVelRhsWith_eq_coeffs,
      show v x * (-(α * (1 - 3 * K) / t) * v x - t ^ (-α) * (aCoeff K (v x) * deriv v x) -
        t ^ (-α) * (K / (1 + K)) * (bCoeff K (v x) * deriv L x) + wSrc t * rvCoeff α K (v x)) =
        (-(α * (1 - 3 * K) / t) * v x ^ 2) + (-t ^ (-α) * (aCoeff K (v x) * v x * deriv v x)) +
        (-t ^ (-α) * ((K / (1 + K)) * bCoeff K (v x) * v x * deriv L x)) +
        (wSrc t * (v x * rvCoeff α K (v x))) by ring]
    have h12 := (abs_add_le _ _).trans (add_le_add hlin t2)
    have h123 := (abs_add_le _ _).trans (add_le_add h12 t3)
    have hadd4 := (abs_add_le _ _).trans (add_le_add h123 t4)
    linarith
  exact (mul_le_mul h1mu hfv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-! ### 2. Second-Order Integration-by-Parts Splitting Identity -/

private lemma order2_split_eq {wSrc : ℝ → ℝ} {α K t : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    (ht_pos : 0 < t) {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi)) (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L)
    (hv_half : ∀ x, |v x| ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv v) x * velRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
          (deriv (deriv (deriv L)) x)) +
      (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (1 - v x ^ 2) ^ 2 * deriv (deriv L) x *
          logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
            (deriv (deriv (deriv L)) x)) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
          (deriv (deriv L) x) *
          deriv (deriv L) x) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv v x * logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
          (deriv (deriv (deriv L)) x)) =
    -(α * (1 - 3 * K) / t) * baseFluidEnergy K (deriv v) (deriv L) +
      (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v x * deriv (deriv L) x) +
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * deriv v x * deriv (deriv v) x ^ 2) +
        (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
          ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
            deriv v x * deriv (deriv L) x ^ 2) +
        t ^ (-α) * (K / (1 + K)) *
          (bCoeff₁ K (v x) * deriv v x * deriv (deriv v) x * deriv (deriv L) x) +
        (-t ^ (-α) * aCoeff₂ K (v x) * deriv v x ^ 3 * deriv (deriv v) x -
          3 * t ^ (-α) * aCoeff₁ K (v x) * deriv v x * deriv (deriv v) x ^ 2 -
          t ^ (-α) * (K / (1 + K)) * bCoeff₂ K (v x) * deriv v x ^ 2 * deriv L x *
            deriv (deriv v) x -
          t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * deriv (deriv v) x ^ 2 * deriv L x -
          2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * deriv v x * deriv (deriv v) x *
            deriv (deriv L) x +
          wSrc t * rvCoeff₂ α K (v x) * deriv v x ^ 2 * deriv (deriv v) x +
          wSrc t * rvCoeff₁ α K (v x) * deriv (deriv v) x ^ 2 -
          t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₂ K (v x) *
            deriv v x ^ 3 * deriv (deriv L) x -
          3 * t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) *
            deriv v x * deriv (deriv v) x * deriv (deriv L) x -
          t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₂ K (v x) *
            deriv v x ^ 2 * deriv L x * deriv (deriv L) x -
          t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) *
            deriv (deriv v) x * deriv L x * deriv (deriv L) x -
          2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) *
            deriv v x * deriv (deriv L) x ^ 2 +
          (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₂ α K (v x) *
            deriv v x ^ 2 * deriv (deriv L) x +
          (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) *
            deriv (deriv v) x * deriv (deriv L) x -
          energyCrossCoeff α K * t ^ (-1 : ℝ) * aCoeff₁ K (v x) *
            deriv v x ^ 2 * deriv (deriv L) x +
          energyCrossCoeff α K * t ^ (-1 : ℝ) * aCoeff₁ K (v x) *
            deriv v x * deriv (deriv v) x * deriv L x -
          energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K (v x) *
            deriv v x * deriv L x * deriv (deriv L) x +
          energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K (v x) *
            deriv v x ^ 2 * deriv (deriv v) x -
          energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) *
            deriv (deriv L) x ^ 2 +
          energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) *
            deriv (deriv v) x ^ 2 +
          energyCrossCoeff α K * t ^ (-(1 - α)) * wSrc t * rvCoeff₁ α K (v x) *
            deriv v x * deriv (deriv L) x -
          energyCrossCoeff α K * t ^ (-(1 - α)) * wSrc t * rLCoeff₁ α K (v x) *
            deriv v x * deriv (deriv v) x)) := by
  set u1 := deriv v; set u2 := deriv u1; set u3 := deriv u2
  set l1 := deriv L; set l2 := deriv l1; set l3 := deriv l2
  set Fv1 := fun x ↦ velRhs1 α K t (wSrc t) (v x) (u1 x) (u2 x) (l1 x) (l2 x)
  set Fv2 := fun x ↦ velRhs2 α K t (wSrc t) (v x) (u1 x) (u2 x) (u3 x) (l1 x) (l2 x) (l3 x)
  set FL1 := fun x ↦ logRhoRhs1 α K t (wSrc t) (v x) (u1 x) (u2 x) (l1 x) (l2 x)
  set FL2 := fun x ↦ logRhoRhs2 α K t (wSrc t) (v x) (u1 x) (u2 x) (u3 x) (l1 x) (l2 x) (l3 x)
  set c := energyCrossCoeff α K
  have h1pK : 1 + K ≠ 0 := by linarith
  have hden : ∀ x, 1 - K * v x ^ 2 ≠ 0 := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  have hv1 : ContDiff ℝ 1 v := hv3.of_le (by norm_num)
  have hu1_reg2 : ContDiff ℝ 2 u1 := by
    simpa [u1] using (contDiff_succ_iff_deriv (n := 2)).mp hv3 |>.2.2
  have hu2_reg : ContDiff ℝ 1 u2 := by
    simpa [u2] using (contDiff_succ_iff_deriv (n := 1)).mp hu1_reg2 |>.2.2
  have hl1_reg2 : ContDiff ℝ 2 l1 := by
    simpa [l1] using (contDiff_succ_iff_deriv (n := 2)).mp hL3 |>.2.2
  have hl2_reg : ContDiff ℝ 1 l2 := by
    simpa [l2] using (contDiff_succ_iff_deriv (n := 1)).mp hl1_reg2 |>.2.2
  have hu1_per : Function.Periodic u1 (2 * Real.pi) := periodic_deriv_two_pi hv_per
  have hu2_per : Function.Periodic u2 (2 * Real.pi) := periodic_deriv_two_pi hu1_per
  have hl1_per : Function.Periodic l1 (2 * Real.pi) := periodic_deriv_two_pi hL_per
  have hl2_per : Function.Periodic l2 (2 * Real.pi) := periodic_deriv_two_pi hl1_per
  rcases cont_derivs3 hv3 with ⟨cu', cu1', cu2', cu3'⟩
  rcases cont_derivs3 hL3 with ⟨-, cl1', cl2', cl3'⟩
  have hsp := spatial_derivs_eulerRhs (wSrc := wSrc) (α := α) (t := t) hv3 hL3 hden
  have hFL1_eq : FL1 = iteratedDeriv 1
      (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) :=
    funext fun x ↦ (hsp.2.2.1 x).symm
  have hFL1_reg : ContDiff ℝ 1 FL1 := hFL1_eq ▸ hsp.2.2.2.2.2
  have hFL1_per : Function.Periodic FL1 (2 * Real.pi) := fun x ↦ by
    dsimp [FL1]; rw [hv_per x, hu1_per x, hu2_per x, hl1_per x, hl2_per x]
  have hFL1_deriv : ∀ x, deriv FL1 x = FL2 x := fun x ↦ by
    rw [hFL1_eq, ← iteratedDeriv_succ]; exact hsp.2.2.2.1 x
  have hibp_FL1 : ∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL2 x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), u2 x * FL1 x := by
    have h := integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic hu1_per hFL1_per
      (hu1_reg2.of_le (by norm_num)) hFL1_reg
    simpa [hFL1_deriv, u2] using h
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL2 x) =
    -∫ x in (0 : ℝ)..(2 * Real.pi), u2 x * FL1 x from hibp_FL1]
  rcases euler_ibp_weights hv_per hv1 hden with
    ⟨ha_reg, ha_per, hb_reg, hb_per, hwL_reg, hwL_per, hda_x, hdb_x, hdwL_x⟩
  rcases contOn_coeffs (α := α) cu'.continuousOn (fun x _ ↦ hden x) with
    ⟨cp, cp1, cp2, ca, ca1, ca2, cb, cb1, cb2, -, crv1, crv2, -, crL1, crL2⟩
  have cp' := continuousOn_univ.mp cp; have cp1' := continuousOn_univ.mp cp1
  have cp2' := continuousOn_univ.mp cp2
  have ca' := continuousOn_univ.mp ca; have ca1' := continuousOn_univ.mp ca1
  have ca2' := continuousOn_univ.mp ca2
  have cb' := continuousOn_univ.mp cb; have cb1' := continuousOn_univ.mp cb1
  have cb2' := continuousOn_univ.mp cb2
  have crv1' := continuousOn_univ.mp crv1; have crv2' := continuousOn_univ.mp crv2
  have crL1' := continuousOn_univ.mp crL1; have crL2' := continuousOn_univ.mp crL2
  rcases contOn_eulerRhs (t := fun _ ↦ t) (w := fun _ ↦ wSrc t)
      continuousOn_const (fun _ _ ↦ ht_pos.ne') continuousOn_const continuousOn_const
      cu'.continuousOn cu1'.continuousOn cu2'.continuousOn cu3'.continuousOn
      cl1'.continuousOn cl2'.continuousOn cl3'.continuousOn
      (fun x _ ↦ hden x) with ⟨-, hFv1_c, hFv2_c, -, hFL1_c, hFL2_c⟩
  have cFv1 : Continuous Fv1 := continuousOn_univ.mp hFv1_c
  have cFv2 : Continuous Fv2 := continuousOn_univ.mp hFv2_c
  have cFL1 : Continuous FL1 := continuousOn_univ.mp hFL1_c
  have cFL2 : Continuous FL2 := continuousOn_univ.mp hFL2_c
  let lin2 : ℝ → ℝ := fun x ↦ -(α * (1 - 3 * K) / t) *
    ((1 / 2) * u2 x ^ 2 + (K / (2 * (1 + K) ^ 2)) * l2 x ^ 2)
  let ibpA2 : ℝ → ℝ := fun x ↦ -t ^ (-α) * (aCoeff K (v x) * (u2 x * u3 x))
  let ibpB2 : ℝ → ℝ := fun x ↦ -t ^ (-α) * (K / (1 + K) ^ 2) *
    (((1 - v x ^ 2) ^ 2 * aCoeff K (v x)) * (l2 x * l3 x))
  let ibpC2 : ℝ → ℝ := fun x ↦ -t ^ (-α) * (K / (1 + K)) *
    (bCoeff K (v x) * (u2 x * l3 x + l2 x * u3 x))
  let ulin2 : ℝ → ℝ := fun x ↦ -c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t) * (u1 x * l2 x)
  let err2₀ : ℝ → ℝ := fun x ↦
    -t ^ (-α) * aCoeff₂ K (v x) * u1 x ^ 3 * u2 x -
    3 * t ^ (-α) * aCoeff₁ K (v x) * u1 x * u2 x ^ 2 -
    t ^ (-α) * (K / (1 + K)) * bCoeff₂ K (v x) * u1 x ^ 2 * l1 x * u2 x -
    t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u2 x ^ 2 * l1 x -
    2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x * u2 x * l2 x +
    wSrc t * rvCoeff₂ α K (v x) * u1 x ^ 2 * u2 x +
    wSrc t * rvCoeff₁ α K (v x) * u2 x ^ 2 -
    t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₂ K (v x) * u1 x ^ 3 * l2 x -
    3 * t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * u1 x * u2 x * l2 x -
    t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₂ K (v x) * u1 x ^ 2 * l1 x * l2 x -
    t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u2 x * l1 x * l2 x -
    2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u1 x * l2 x ^ 2 +
    (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₂ α K (v x) * u1 x ^ 2 * l2 x +
    (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * u2 x * l2 x -
    c * t ^ (-1 : ℝ) * aCoeff₁ K (v x) * u1 x ^ 2 * l2 x +
    c * t ^ (-1 : ℝ) * aCoeff₁ K (v x) * u1 x * u2 x * l1 x -
    c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x * l1 x * l2 x +
    c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K (v x) * u1 x ^ 2 * u2 x -
    c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * l2 x ^ 2 +
    c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * u2 x ^ 2 +
    c * t ^ (-(1 - α)) * wSrc t * rvCoeff₁ α K (v x) * u1 x * l2 x -
    c * t ^ (-(1 - α)) * wSrc t * rLCoeff₁ α K (v x) * u1 x * u2 x
  let err2 : ℝ → ℝ := fun x ↦ err2₀ x + ulin2 x
  have c1mv2 : Continuous (fun x ↦ (1 - v x ^ 2) ^ 2) := by fun_prop
  have clin2 : Continuous lin2 := by fun_prop
  have cibpA2 : Continuous ibpA2 := by fun_prop
  have cibpB2 : Continuous ibpB2 := by fun_prop
  have cibpC2 : Continuous ibpC2 := by fun_prop
  have culin2 : Continuous ulin2 := by fun_prop
  have cerr2₀ : Continuous err2₀ := by fun_prop
  have cerr2 : Continuous err2 := cerr2₀.fun_add culin2
  have hmain_eq :
      (∫ x in (0 : ℝ)..(2 * Real.pi), u2 x * Fv2 x) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v x ^ 2) ^ 2 * l2 x * FL2 x) +
        c * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), Fv1 x * l2 x) +
        c * t ^ (-(1 - α)) * (-∫ x in (0 : ℝ)..(2 * Real.pi), u2 x * FL1 x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (u2 x * Fv2 x + (K / (1 + K) ^ 2) * ((1 - v x ^ 2) ^ 2 * l2 x * FL2 x) +
          c * t ^ (-(1 - α)) * (Fv1 x * l2 x - u2 x * FL1 x)) := by
    have h1 := (cu2'.fun_mul cFv2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have h2 := ((c1mv2.fun_mul cl2').fun_mul cFL2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have h3 := (cFv1.fun_mul cl2').intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have h4 := (cu2'.fun_mul cFL1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [mul_neg, ← intervalIntegral.integral_const_mul (K / (1 + K) ^ 2),
      ← intervalIntegral.integral_const_mul (c * t ^ (-(1 - α))),
      ← intervalIntegral.integral_const_mul (c * t ^ (-(1 - α))),
      ← intervalIntegral.integral_add h1 (h2.const_mul _),
      ← intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
      ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub ((h1.add (h2.const_mul _)).add (h3.const_mul _))
        (h4.const_mul _)]
    congr 1; ext x; ring
  have hsplit := integral_eq_add4 clin2 cibpA2 cibpB2 cibpC2 cerr2 (f := fun x ↦
      u2 x * Fv2 x + (K / (1 + K) ^ 2) * ((1 - v x ^ 2) ^ 2 * l2 x * FL2 x) +
        c * t ^ (-(1 - α)) * (Fv1 x * l2 x - u2 x * FL1 x)) fun x ↦ by
    have ht_neg : t ^ (-(1 - α)) = t ^ α * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
    have ht_a : t ^ (-α) = (t ^ α)⁻¹ := Real.rpow_neg ht_pos.le α
    have ht_n1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    have hta_ne : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht_pos α).ne'
    have hdx := hden x
    dsimp only [Fv1, Fv2, FL1, FL2, lin2, ibpA2, ibpB2, ibpC2, err2, err2₀, ulin2, c]
    rw [velRhs1_apply, logRhoRhs1_apply, velRhs2_apply, logRhoRhs2_apply,
      energyCrossCoeff_apply, pCoeff_apply, bCoeff_apply, ht_neg, ht_a, ht_n1]
    field_simp [h1pK, ht_pos.ne', hdx, hta_ne]; ring
  have hlin_int : ∫ x in (0 : ℝ)..(2 * Real.pi), lin2 x =
      -(α * (1 - 3 * K) / t) * baseFluidEnergy K u1 l1 := by
    dsimp only [lin2]
    rw [intervalIntegral.integral_const_mul,
      int_add2 (continuous_const.fun_mul (cu2'.fun_pow 2))
        (continuous_const.fun_mul (cl2'.fun_pow 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      baseFluidEnergy_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
  have hibpA_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpA2 x =
      (1 / 2) * t ^ (-α) * ∫ x in (0 : ℝ)..(2 * Real.pi), aCoeff₁ K (v x) * u1 x * u2 x ^ 2 := by
    dsimp only [ibpA2]; rw [intervalIntegral.integral_const_mul,
      integral_weight_mul_deriv_self ha_per hu2_per ha_reg hu2_reg,
      show (fun x ↦ deriv (fun y ↦ aCoeff K (v y)) x * u2 x ^ 2) =
        fun x ↦ aCoeff₁ K (v x) * u1 x * u2 x ^ 2 from funext fun x ↦ by rw [hda_x x]]; ring
  have hibpB_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpB2 x =
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l2 x ^ 2 := by
    dsimp only [ibpB2]; rw [intervalIntegral.integral_const_mul,
      integral_weight_mul_deriv_self hwL_per hl2_per hwL_reg hl2_reg,
      show (fun x ↦ deriv (fun y ↦ (1 - v y ^ 2) ^ 2 * aCoeff K (v y)) x * l2 x ^ 2) =
        fun x ↦ (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l2 x ^ 2 from funext fun x ↦ by rw [hdwL_x x]]; ring
  have hibpC_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpC2 x =
      t ^ (-α) * (K / (1 + K)) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        bCoeff₁ K (v x) * u1 x * u2 x * l2 x := by
    dsimp only [ibpC2]; rw [intervalIntegral.integral_const_mul,
      integral_weight_mul_cross_deriv hb_per hu2_per hl2_per hb_reg hu2_reg hl2_reg,
      show (fun x ↦ deriv (fun y ↦ bCoeff K (v y)) x * (u2 x * l2 x)) =
        fun x ↦ bCoeff₁ K (v x) * u1 x * u2 x * l2 x from
          funext fun x ↦ by rw [hdb_x x]; ring]; ring
  have herr_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), err2 x =
      (∫ x in (0 : ℝ)..(2 * Real.pi), err2₀ x) + ∫ x in (0 : ℝ)..(2 * Real.pi), ulin2 x :=
    int_add2 cerr2₀ culin2
  have hulin_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), ulin2 x =
      (-c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * l2 x := by
    dsimp only [ulin2]; rw [intervalIntegral.integral_const_mul]
  have hadd_ibp : (1 / 2) * t ^ (-α) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), aCoeff₁ K (v x) * u1 x * u2 x ^ 2) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l2 x ^ 2) +
      t ^ (-α) * (K / (1 + K)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), bCoeff₁ K (v x) * u1 x * u2 x * l2 x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), err2₀ x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x * u2 x ^ 2) +
        (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
          ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
            u1 x * l2 x ^ 2) +
        t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x * u2 x * l2 x) + err2₀ x) := by
    have c1 : Continuous (fun x ↦
        (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x * u2 x ^ 2)) := by fun_prop
    have c2 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l2 x ^ 2)) := by fun_prop
    have c3 : Continuous (fun x ↦
        t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x * u2 x * l2 x)) := by fun_prop
    have i1 := c1.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i2 := c2.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i3 := c3.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i4 := cerr2₀.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_const_mul ((1 / 2) * t ^ (-α)),
      ← intervalIntegral.integral_const_mul ((1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2)),
      ← intervalIntegral.integral_const_mul (t ^ (-α) * (K / (1 + K))),
      ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3,
      ← intervalIntegral.integral_add ((i1.add i2).add i3) i4]
  rw [hmain_eq, hsplit, hlin_int, hibpA_int, hibpB_int, hibpC_int, herr_eq, hulin_eq]
  dsimp only [c, err2₀] at hadd_ibp ⊢
  linarith [hadd_ibp]

/-! ### 3. Pointwise Second-Order Remainder Estimates -/

private lemma order2_rem_pt_ibp {α K t u u1 u2 l1 l2 S σ : ℝ}
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht_pos : 0 < t) (hu_half : |u| ≤ 1 / 2)
    (hu1_bd : |u1| ≤ σ * S) :
    let Q := u1 ^ 2 + u2 ^ 2 + l1 ^ 2 + l2 ^ 2
    |(1 / 2) * t ^ (-α) * (aCoeff₁ K u * u1 * u2 ^ 2) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1 * l2 ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 * u2 * l2)| ≤
      4 * σ * t ^ (-α) * S * Q := by
  intro Q
  have ht_rpow : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have hKK : K / (1 + K) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hKK2 : K / (1 + K) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rcases aCoeff_bounds hK₀ hK₁ hu_half with ⟨ha, ha1, -⟩
  rcases bCoeff_bounds hK₀ hK₁ hu_half with ⟨-, -, hb1, -⟩
  have h1mu : |1 - u ^ 2| ≤ 1 := by
    have := abs_le.mp hu_half; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1mu2 : |(1 - u ^ 2) ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1mu
  have hQu2 : u2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l1, sq_nonneg l2]
  have hQl2 : l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg l1]
  have hQu2l2 : u2 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l1]
  have b1 : |((1 / 2) * t ^ (-α) * aCoeff₁ K u * u1) * u2 ^ 2| ≤ 2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQu2
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg ht_rpow,
      mul_assoc ((1 / 2 : ℝ) * t ^ (-α))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ha1 hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity)).trans_eq (by ring)
  have b2 : |((1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
      (-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1) * l2 ^ 2| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQl2
    have hfac : |-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u| ≤ 8 := by
      have ha_bd : |aCoeff K u| ≤ 1 := ha.trans (by linarith [abs_le.mp hu_half])
      have h4u : |-4 * u| ≤ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hu_half]
      have hp1 : |-4 * u * (1 - u ^ 2) * aCoeff K u| ≤ 2 :=
        (abs_mul3 h4u h1mu ha_bd).trans_eq (by norm_num)
      have hp2 : |(1 - u ^ 2) ^ 2 * aCoeff₁ K u| ≤ 4 :=
        (abs_mul2 h1mu2 ha1).trans_eq (by norm_num)
      exact (abs_add_le _ _).trans (by linarith [hp1, hp2])
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2),
      mul_assoc ((1 / 2 : ℝ) * t ^ (-α) * (K / (1 + K) ^ 2))]
    have hpre := mul_le_mul_of_nonneg_left hKK2 (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ (-α))
    exact (mul_le_mul hpre (mul_le_mul hfac hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b3 : |(t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1) * (u2 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu2l2
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)), mul_assoc (t ^ (-α) * (K / (1 + K)))]
    have hpre := mul_le_mul_of_nonneg_left hKK ht_rpow
    have hb1' : |bCoeff₁ K u| ≤ 8 := hb1.trans (by linarith [hu_half])
    exact (mul_le_mul hpre (mul_le_mul hb1' hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [show (1 / 2) * t ^ (-α) * (aCoeff₁ K u * u1 * u2 ^ 2) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1 * l2 ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 * u2 * l2) =
      ((1 / 2) * t ^ (-α) * aCoeff₁ K u * u1) * u2 ^ 2 +
      ((1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        (-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1) * l2 ^ 2 +
      (t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1) * (u2 * l2) by ring]
  exact abs_sum3_le b1 b2 b3 (by linarith)

private lemma order2_rem_pt_vel {α K t w u u1 u2 l1 l2 S σ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht_pos : 0 < t)
    (hw : |w| ≤ t ^ (-α)) (hu_half : |u| ≤ 1 / 2) (hu_bd : |u| ≤ σ * S)
    (hu1_bd : |u1| ≤ σ * S) (hl1_bd : |l1| ≤ σ * S) (hu1_sq : u1 ^ 2 ≤ 3 * σ * S) :
    let Q := u1 ^ 2 + u2 ^ 2 + l1 ^ 2 + l2 ^ 2
    |-t ^ (-α) * aCoeff₂ K u * u1 ^ 3 * u2 -
      3 * t ^ (-α) * aCoeff₁ K u * u1 * u2 ^ 2 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₂ K u * u1 ^ 2 * l1 * u2 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u2 ^ 2 * l1 -
      2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1 * u2 * l2 +
      w * rvCoeff₂ α K u * u1 ^ 2 * u2 +
      w * rvCoeff₁ α K u * u2 ^ 2| ≤
      42 * σ * t ^ (-α) * S * Q := by
  intro Q
  have ht_rpow : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have hKK : K / (1 + K) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rcases aCoeff_bounds hK₀ hK₁ hu_half with ⟨-, ha1, ha2⟩
  rcases bCoeff_bounds hK₀ hK₁ hu_half with ⟨-, -, hb1, hb2⟩
  rcases rCoeff_bounds hα₀ hα₁ hK₀ hK₁ hu_half with ⟨-, hrv1, hrv2, -, -⟩
  have hb1' : |bCoeff₁ K u| ≤ 4 := hb1.trans (by linarith [hu_half])
  have hQu2 : u2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l1, sq_nonneg l2]
  have hQu1u2 : u1 ^ 2 + u2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg l1, sq_nonneg l2]
  have hQl1u2 : l1 ^ 2 + u2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l2]
  have hQu2l2 : u2 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l1]
  have hσS_nn : 0 ≤ σ * S := (abs_nonneg u1).trans hu1_bd
  have b4 : |(-t ^ (-α) * aCoeff₂ K u * u1 ^ 2) * (u1 * u2)| ≤ 6 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1u2
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow, abs_pow, sq_abs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ha2 ht_rpow) hu1_sq (sq_nonneg _)
      (by positivity)).trans_eq (by ring)
  have b5 : |(-3 * t ^ (-α) * aCoeff₁ K u * u1) * u2 ^ 2| ≤ 12 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQu2
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg ht_rpow,
      mul_assoc (3 * t ^ (-α))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ha1 hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity)).trans_eq (by ring)
  have b6 : |(-t ^ (-α) * (K / (1 + K)) * bCoeff₂ K u * u1 ^ 2) * (l1 * u2)| ≤
      12 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQl1u2
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)), abs_pow, sq_abs]
    have hpre : t ^ (-α) * (K / (1 + K)) * |bCoeff₂ K u| ≤ 8 * t ^ (-α) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hKK ht_rpow) hb2 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hpre hu1_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have b7 : |(-t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * l1) * u2 ^ 2| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQu2
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)), mul_assoc (t ^ (-α) * (K / (1 + K)))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hKK ht_rpow)
      (mul_le_mul hb1' hl1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b8 : |(-2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1) * (u2 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu2l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_nonneg ht_rpow, abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)),
      mul_assoc (2 * t ^ (-α) * (K / (1 + K)))]
    have hpre : 2 * t ^ (-α) * (K / (1 + K)) ≤ (1 / 2) * t ^ (-α) :=
      (mul_le_mul_of_nonneg_left hKK (by positivity : 0 ≤ 2 * t ^ (-α))).trans_eq (by ring)
    exact (mul_le_mul hpre (mul_le_mul hb1' hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b9 : |(w * rvCoeff₂ α K u * u1) * (u1 * u2)| ≤ 6 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1u2
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hw hrv2 (abs_nonneg _) ht_rpow) hu1_bd (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have b10 : |(w * rvCoeff₁ α K u) * u2 ^ 2| ≤ 4 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQu2
    rw [abs_mul]
    exact (mul_le_mul hw (hrv1.trans (mul_le_mul_of_nonneg_left hu_bd (by norm_num)))
      (abs_nonneg _) ht_rpow).trans_eq (by ring)
  rw [show -t ^ (-α) * aCoeff₂ K u * u1 ^ 3 * u2 -
      3 * t ^ (-α) * aCoeff₁ K u * u1 * u2 ^ 2 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₂ K u * u1 ^ 2 * l1 * u2 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u2 ^ 2 * l1 -
      2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1 * u2 * l2 +
      w * rvCoeff₂ α K u * u1 ^ 2 * u2 +
      w * rvCoeff₁ α K u * u2 ^ 2 =
      (-t ^ (-α) * aCoeff₂ K u * u1 ^ 2) * (u1 * u2) +
      (-3 * t ^ (-α) * aCoeff₁ K u * u1) * u2 ^ 2 +
      (-t ^ (-α) * (K / (1 + K)) * bCoeff₂ K u * u1 ^ 2) * (l1 * u2) +
      (-t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * l1) * u2 ^ 2 +
      (-2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1) * (u2 * l2) +
      (w * rvCoeff₂ α K u * u1) * (u1 * u2) +
      (w * rvCoeff₁ α K u) * u2 ^ 2 by ring]
  exact abs_sum7_le b4 b5 b6 b7 b8 b9 b10 (by linarith)

private lemma order2_rem_pt_logRho {α K t w u u1 u2 l1 l2 S σ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht_pos : 0 < t)
    (hw : |w| ≤ t ^ (-α)) (hu_half : |u| ≤ 1 / 2) (hu_bd : |u| ≤ σ * S)
    (hu1_bd : |u1| ≤ σ * S) (hl1_bd : |l1| ≤ σ * S) (hu1_sq : u1 ^ 2 ≤ 3 * σ * S) :
    let Q := u1 ^ 2 + u2 ^ 2 + l1 ^ 2 + l2 ^ 2
    |-t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₂ K u * u1 ^ 3 * l2 -
      3 * t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1 * u2 * l2 -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₂ K u * u1 ^ 2 * l1 * l2 -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u2 * l1 * l2 -
      2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1 * l2 ^ 2 +
      (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₂ α K u * u1 ^ 2 * l2 +
      (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u * u2 * l2| ≤
      11 * σ * t ^ (-α) * S * Q := by
  intro Q
  have ht_rpow : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have hKK : K / (1 + K) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hKK2 : K / (1 + K) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rcases pCoeff_bounds hK₀ hK₁ hu_half with ⟨-, -, hp1, hp2⟩
  rcases aCoeff_bounds hK₀ hK₁ hu_half with ⟨-, ha1, ha2⟩
  rcases rCoeff_bounds hα₀ hα₁ hK₀ hK₁ hu_half with ⟨-, -, -, hrL1, hrL2⟩
  have hp1' : |pCoeff₁ K u| ≤ 1 := hp1.trans (by linarith [hu_half])
  have h1mu : |1 - u ^ 2| ≤ 1 := by
    have := abs_le.mp hu_half; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1mu2 : |(1 - u ^ 2) ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1mu
  have hpre1 : t ^ (-α) * (K / (1 + K)) * |(1 - u ^ 2) ^ 2| ≤ (1 / 4) * t ^ (-α) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hKK ht_rpow) h1mu2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hpre2 : t ^ (-α) * (K / (1 + K) ^ 2) * |(1 - u ^ 2) ^ 2| ≤ (1 / 4) * t ^ (-α) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hKK2 ht_rpow) h1mu2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hw_pre : K / (1 + K) ^ 2 * |w| * |(1 - u ^ 2) ^ 2| ≤ (1 / 4) * t ^ (-α) :=
    (mul_le_mul (mul_le_mul hKK2 hw (abs_nonneg w) (by norm_num)) h1mu2
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hQl2 : l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg l1]
  have hQu1l2 : u1 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u2, sq_nonneg l1]
  have hQu2l2 : u2 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l1]
  have hQl1l2 : l1 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg u2]
  have hσS_nn : 0 ≤ σ * S := (abs_nonneg u1).trans hu1_bd
  have h_nn : 0 ≤ σ * t ^ (-α) * S := by
    rw [show σ * t ^ (-α) * S = (σ * S) * t ^ (-α) by ring]; positivity
  have b11 : |(-t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₂ K u * u1 ^ 2) * (u1 * l2)| ≤
      2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)), abs_of_nonneg (sq_nonneg u1)]
    have h1 := mul_le_mul (mul_le_mul hpre1 hp2 (abs_nonneg _) (by positivity)) hu1_sq
      (sq_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 4) * t ^ (-α) * 4 * (3 * σ * S) = 3 * (σ * t ^ (-α) * S) by ring,
      show 2 * (2 * σ * t ^ (-α) * S) = 4 * (σ * t ^ (-α) * S) by ring]; linarith [h_nn]
  have b12 : |(-3 * t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1) * (u2 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu2l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_nonneg ht_rpow, abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)),
      show 3 * t ^ (-α) * (K / (1 + K)) * |(1 - u ^ 2) ^ 2| * |pCoeff₁ K u| * |u1| =
        3 * (t ^ (-α) * (K / (1 + K)) * |(1 - u ^ 2) ^ 2| * |pCoeff₁ K u| * |u1|) by ring]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hpre1 hp1' (abs_nonneg _) (by positivity)) hu1_bd
        (abs_nonneg _) (by positivity)) (by norm_num : (0 : ℝ) ≤ 3)
    refine h1.trans ?_
    rw [show 3 * ((1 / 4) * t ^ (-α) * 1 * (σ * S)) = (3 / 4) * (σ * t ^ (-α) * S) by ring]
    linarith [h_nn]
  have b13 : |(-t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₂ K u * u1 ^ 2) *
      (l1 * l2)| ≤ 2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQl1l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2), abs_of_nonneg (sq_nonneg u1)]
    have h1 := mul_le_mul (mul_le_mul hpre2 ha2 (abs_nonneg _) (by positivity)) hu1_sq
      (sq_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 4) * t ^ (-α) * 4 * (3 * σ * S) = 3 * (σ * t ^ (-α) * S) by ring,
      show 2 * (2 * σ * t ^ (-α) * S) = 4 * (σ * t ^ (-α) * S) by ring]; linarith [h_nn]
  have b14 : |(-t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * l1) * (u2 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu2l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2)]
    have h1 := mul_le_mul (mul_le_mul hpre2 ha1 (abs_nonneg _) (by positivity)) hl1_bd
      (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 4) * t ^ (-α) * 4 * (σ * S) = σ * t ^ (-α) * S by ring]; linarith [h_nn]
  have b15 : |(-2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1) * l2 ^ 2| ≤
      2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQl2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_nonneg ht_rpow, abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2),
      show 2 * t ^ (-α) * (K / (1 + K) ^ 2) * |(1 - u ^ 2) ^ 2| * |aCoeff₁ K u| * |u1| =
        2 * (t ^ (-α) * (K / (1 + K) ^ 2) * |(1 - u ^ 2) ^ 2| * |aCoeff₁ K u| * |u1|) by ring]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hpre2 ha1 (abs_nonneg _) (by positivity)) hu1_bd
        (abs_nonneg _) (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have b16 : |((K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₂ α K u * u1) * (u1 * l2)| ≤
      2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2)]
    have h1 := mul_le_mul (mul_le_mul hw_pre hrL2 (abs_nonneg _) (by positivity)) hu1_bd
      (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 4) * t ^ (-α) * 12 * (σ * S) = 3 * (σ * t ^ (-α) * S) by ring,
      show 2 * (2 * σ * t ^ (-α) * S) = 4 * (σ * t ^ (-α) * S) by ring]; linarith [h_nn]
  have b17 : |((K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u) * (u2 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu2l2
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2)]
    have h1 := mul_le_mul hw_pre (hrL1.trans (mul_le_mul_of_nonneg_left hu_bd (by norm_num)))
      (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 4) * t ^ (-α) * (6 * (σ * S)) = (3 / 2) * (σ * t ^ (-α) * S) by ring]
    linarith [h_nn]
  rw [show -t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₂ K u * u1 ^ 3 * l2 -
      3 * t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1 * u2 * l2 -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₂ K u * u1 ^ 2 * l1 * l2 -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u2 * l1 * l2 -
      2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1 * l2 ^ 2 +
      (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₂ α K u * u1 ^ 2 * l2 +
      (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u * u2 * l2 =
      (-t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₂ K u * u1 ^ 2) * (u1 * l2) +
      (-3 * t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1) * (u2 * l2) +
      (-t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₂ K u * u1 ^ 2) * (l1 * l2) +
      (-t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * l1) * (u2 * l2) +
      (-2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1) * l2 ^ 2 +
      ((K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₂ α K u * u1) * (u1 * l2) +
      ((K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u) * (u2 * l2) by ring]
  exact abs_sum7_le b11 b12 b13 b14 b15 b16 b17 (by linarith)

private lemma order2_rem_pt_cross {α K t w u u1 u2 l1 l2 S σ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t)
    (hw : |w| ≤ t ^ (-α)) (hu_half : |u| ≤ 1 / 2) (hu_bd : |u| ≤ σ * S) (hu1_bd : |u1| ≤ σ * S) :
    let c := energyCrossCoeff α K
    let Q := u1 ^ 2 + u2 ^ 2 + l1 ^ 2 + l2 ^ 2
    |-c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1 ^ 2 * l2 +
      c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1 * u2 * l1 -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K u * u1 * l1 * l2 +
      c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K u * u1 ^ 2 * u2 -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1) * l2 ^ 2 +
      c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1) * u2 ^ 2 +
      c * t ^ (-(1 - α)) * w * rvCoeff₁ α K u * u1 * l2 -
      c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u * u1 * u2| ≤
      (3 * σ ^ 2 * (S ^ 2 / t) + 7 * σ * t ^ (-α) * S) * Q := by
  intro c Q
  have ht_pos : 0 < t := by linarith
  have ht_rpow : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have h1t : t ^ (-1 : ℝ) ≤ 1 / t := by rw [Real.rpow_neg_one, one_div]
  have hrpow_le : t ^ (-1 : ℝ) ≤ t ^ (-α) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  rcases param_bounds_AK hα₀ hα₁ hK₀ hK₁ with ⟨hc_pos, hc_le, -, -, hc1pK, hcKK, -⟩
  rcases pCoeff_bounds hK₀ hK₁ hu_half with ⟨-, hp_m1, hp1, -⟩
  rcases aCoeff_bounds hK₀ hK₁ hu_half with ⟨-, ha1, -⟩
  rcases bCoeff_bounds hK₀ hK₁ hu_half with ⟨-, hb_m1, hb1, -⟩
  rcases rCoeff_bounds hα₀ hα₁ hK₀ hK₁ hu_half with ⟨-, hrv1, -, hrL1, -⟩
  have hb1' : |bCoeff₁ K u| ≤ 4 := hb1.trans (by linarith [hu_half])
  have hp1' : |pCoeff₁ K u| ≤ 1 := hp1.trans (by linarith [hu_half])
  have hu2_sq : u ^ 2 ≤ σ ^ 2 * S ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hu_bd 2; rwa [sq_abs, mul_pow] at this
  have hQu2 : u2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l1, sq_nonneg l2]
  have hQl2 : l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg l1]
  have hQu1u2 : u1 ^ 2 + u2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg l1, sq_nonneg l2]
  have hQu1l2 : u1 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u2, sq_nonneg l1]
  have hQu2l1 : u2 ^ 2 + l1 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg l2]
  have hQl1l2 : l1 ^ 2 + l2 ^ 2 ≤ Q := by dsimp [Q]; linarith [sq_nonneg u1, sq_nonneg u2]
  have hσS_nn : 0 ≤ σ * S := (abs_nonneg u1).trans hu1_bd
  have h_nn1 : 0 ≤ σ * t ^ (-α) * S := by
    rw [show σ * t ^ (-α) * S = (σ * S) * t ^ (-α) by ring]; positivity
  have h_nn2 : 0 ≤ σ ^ 2 * (S ^ 2 / t) := by positivity
  have hcwt : |c * t ^ (-(1 - α)) * w| ≤ (1 / 2) * t ^ (-α) := by
    rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hpow : t ^ (-(1 - α)) * t ^ (-α) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_left hw
      (mul_nonneg hc_pos.le (Real.rpow_nonneg ht_pos.le (-(1 - α))))
    rw [mul_assoc (energyCrossCoeff α K) (t ^ (-(1 - α))) (t ^ (-α)), hpow] at h1
    exact h1.trans (mul_le_mul hc_le hrpow_le (Real.rpow_nonneg ht_pos.le _) (by norm_num))
  have b18 : |(-c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1) * (u1 * l2)| ≤ σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1l2
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), mul_assoc (energyCrossCoeff α K * t ^ (-1 : ℝ))]
    exact (mul_le_mul (mul_le_mul hc_le hrpow_le (Real.rpow_nonneg ht_pos.le _) (by norm_num))
      (mul_le_mul ha1 hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b19 : |(c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1) * (u2 * l1)| ≤ σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu2l1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), mul_assoc (energyCrossCoeff α K * t ^ (-1 : ℝ))]
    exact (mul_le_mul (mul_le_mul hc_le hrpow_le (Real.rpow_nonneg ht_pos.le _) (by norm_num))
      (mul_le_mul ha1 hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b20 : |(-c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K u * u1) * (l1 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQl1l2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)),
      mul_assoc (energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)))]
    have hc1 : energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) ≤ (1 / 2) * t ^ (-α) := by
      rw [mul_right_comm]
      exact mul_le_mul hcKK hrpow_le (Real.rpow_nonneg ht_pos.le _) (by norm_num)
    exact (mul_le_mul hc1 (mul_le_mul hb1' hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b21 : |(c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K u * u1) * (u1 * u2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1u2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), abs_of_pos (by linarith : 0 < 1 + K),
      mul_assoc (energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K))]
    have hc1 : energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) ≤ (1 / 2) * t ^ (-α) := by
      rw [mul_right_comm]
      exact mul_le_mul hc1pK hrpow_le (Real.rpow_nonneg ht_pos.le _) (by norm_num)
    have h1 := mul_le_mul hc1 (mul_le_mul hp1' hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 2) * t ^ (-α) * (1 * (σ * S)) = (1 / 2) * (σ * t ^ (-α) * S) by ring]
    linarith [h_nn1]
  have b22 : |(-c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1)) * l2 ^ 2| ≤
      2 * σ ^ 2 * (S ^ 2 / t) * Q := by
    refine abs_term_sq ?_ hQl2
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K))]
    have hc1 : energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) ≤ (1 / 2) * (1 / t) := by
      rw [mul_right_comm]; exact mul_le_mul hcKK h1t (Real.rpow_nonneg ht_pos.le _) (by norm_num)
    exact (mul_le_mul hc1 (hb_m1.trans (mul_le_mul_of_nonneg_left hu2_sq (by norm_num)))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have b23 : |(c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1)) * u2 ^ 2| ≤
      σ ^ 2 * (S ^ 2 / t) * Q := by
    refine abs_term_sq ?_ hQu2
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), abs_of_pos (by linarith : 0 < 1 + K)]
    have hc1 : energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) ≤ (1 / 2) * (1 / t) := by
      rw [mul_right_comm]; exact mul_le_mul hc1pK h1t (Real.rpow_nonneg ht_pos.le _) (by norm_num)
    have h1 := mul_le_mul hc1 (hp_m1.trans hu2_sq) (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 2) * (1 / t) * (σ ^ 2 * S ^ 2) = (1 / 2) * (σ ^ 2 * (S ^ 2 / t)) by ring]
    linarith [h_nn2]
  have b24 : |(c * t ^ (-(1 - α)) * w * rvCoeff₁ α K u) * (u1 * l2)| ≤
      σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1l2
    rw [abs_mul]
    exact (mul_le_mul hcwt (hrv1.trans (mul_le_mul_of_nonneg_left hu_bd (by norm_num)))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have b25 : |(-c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u) * (u1 * u2)| ≤
      2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_mul' ?_ hQu1u2
    rw [show -c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u =
      -(c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u) by ring, abs_neg, abs_mul]
    have h1 := mul_le_mul hcwt (hrL1.trans (mul_le_mul_of_nonneg_left hu_bd (by norm_num)))
      (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show (1 / 2) * t ^ (-α) * (6 * (σ * S)) = 3 * (σ * t ^ (-α) * S) by ring,
      show 2 * (2 * σ * t ^ (-α) * S) = 4 * (σ * t ^ (-α) * S) by ring]; linarith [h_nn1]
  rw [show -c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1 ^ 2 * l2 +
      c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1 * u2 * l1 -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K u * u1 * l1 * l2 +
      c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K u * u1 ^ 2 * u2 -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1) * l2 ^ 2 +
      c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1) * u2 ^ 2 +
      c * t ^ (-(1 - α)) * w * rvCoeff₁ α K u * u1 * l2 -
      c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u * u1 * u2 =
      (-c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1) * (u1 * l2) +
      (c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1) * (u2 * l1) +
      (-c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K u * u1) * (l1 * l2) +
      (c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K u * u1) * (u1 * u2) +
      (-c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1)) * l2 ^ 2 +
      (c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1)) * u2 ^ 2 +
      (c * t ^ (-(1 - α)) * w * rvCoeff₁ α K u) * (u1 * l2) +
      (-c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u) * (u1 * u2) by ring]
  exact abs_sum8_le b18 b19 b20 b21 b22 b23 b24 b25 (by linarith)

private lemma order2_rem_pt {α K t w u u1 u2 l1 l2 S σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t) (hw : |w| ≤ t ^ (-α)) (hu_half : |u| ≤ 1 / 2)
    (hσ₀ : 0 ≤ σ) (hσ₃ : σ ≤ 3) (hS₀ : 0 ≤ S) (hS₁ : S ≤ 1)
    (hu_bd : |u| ≤ σ * S) (hu1_bd : |u1| ≤ σ * S) (hl1_bd : |l1| ≤ σ * S) :
    let c := energyCrossCoeff α K
    let Q := u1 ^ 2 + u2 ^ 2 + l1 ^ 2 + l2 ^ 2
    (1 / 2) * t ^ (-α) * (aCoeff₁ K u * u1 * u2 ^ 2) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1 * l2 ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 * u2 * l2) +
      (-t ^ (-α) * aCoeff₂ K u * u1 ^ 3 * u2 -
        3 * t ^ (-α) * aCoeff₁ K u * u1 * u2 ^ 2 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₂ K u * u1 ^ 2 * l1 * u2 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u2 ^ 2 * l1 -
        2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1 * u2 * l2 +
        w * rvCoeff₂ α K u * u1 ^ 2 * u2 +
        w * rvCoeff₁ α K u * u2 ^ 2 -
        t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₂ K u * u1 ^ 3 * l2 -
        3 * t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1 * u2 * l2 -
        t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₂ K u * u1 ^ 2 * l1 * l2 -
        t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u2 * l1 * l2 -
        2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1 * l2 ^ 2 +
        (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₂ α K u * u1 ^ 2 * l2 +
        (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u * u2 * l2 -
        c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1 ^ 2 * l2 +
        c * t ^ (-1 : ℝ) * aCoeff₁ K u * u1 * u2 * l1 -
        c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K u * u1 * l1 * l2 +
        c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K u * u1 ^ 2 * u2 -
        c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1) * l2 ^ 2 +
        c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1) * u2 ^ 2 +
        c * t ^ (-(1 - α)) * w * rvCoeff₁ α K u * u1 * l2 -
        c * t ^ (-(1 - α)) * w * rLCoeff₁ α K u * u1 * u2) ≤
      (3 * σ ^ 2 * (S ^ 2 / t) + 64 * σ * t ^ (-α) * S) * Q := by
  intro c Q
  have ht_pos : 0 < t := by linarith
  have hu1_sq : u1 ^ 2 ≤ 3 * σ * S := by
    have h1 : u1 ^ 2 ≤ σ ^ 2 * S ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hu1_bd 2; rwa [sq_abs, mul_pow] at this
    have h2 : σ ^ 2 ≤ 3 * σ := by nlinarith only [hσ₀, hσ₃]
    have h3 : S ^ 2 ≤ S := by nlinarith only [hS₀, hS₁]
    nlinarith only [h1, h2, h3, hσ₀, hS₀]
  have hA := (le_abs_self _).trans
    (order2_rem_pt_ibp (α := α) (u2 := u2) (l1 := l1) (l2 := l2) hK₀ hK₁ ht_pos hu_half hu1_bd)
  have hB := (le_abs_self _).trans
    (order2_rem_pt_vel (u2 := u2) (l2 := l2) hα₀ hα₁ hK₀ hK₁ ht_pos hw hu_half
      hu_bd hu1_bd hl1_bd hu1_sq)
  have hC := (le_abs_self _).trans
    (order2_rem_pt_logRho (u2 := u2) (l2 := l2) hα₀ hα₁ hK₀ hK₁ ht_pos hw hu_half
      hu_bd hu1_bd hl1_bd hu1_sq)
  have hD := (le_abs_self _).trans
    (order2_rem_pt_cross (u2 := u2) (l1 := l1) (l2 := l2) hα₀ hα₁ hK₀ hK₁ ht1 hw
      hu_half hu_bd hu1_bd)
  linarith [hA, hB, hC, hD]

/-! ### 4. Second-Order Weighted Energy Differential Inequality -/

/-- Second-order weighted energy differential inequality (component of `\eqref{354}`). -/
theorem order2_deriv_bound {wSrc : ℝ → ℝ} {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t) (hw : |wSrc t| ≤ t ^ (-α))
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi)) (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L)
    (hv_half : ∀ x, |v x| ≤ 1 / 2) (hsmall : perturbationH2Norm v L + |periodicMean2Pi v| ≤ 1) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv v) x * velRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
          (deriv (deriv (deriv L)) x)) +
      (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (1 - v x ^ 2) ^ 2 * deriv (deriv L) x *
          logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
            (deriv (deriv (deriv L)) x)) -
      (2 * K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (1 - v x ^ 2) * v x * eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) *
          deriv (deriv L) x ^ 2) -
      (energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v x * deriv (deriv L) x) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
          (deriv (deriv L) x) *
          deriv (deriv L) x) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv v x * logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
          (deriv (deriv (deriv L)) x)) ≤
    -(α * (1 - 3 * K) / t) * baseFluidEnergy K (deriv v) (deriv L) +
      (800 * (2 * Real.pi) / K) *
        (t ^ (-(1 - α)) + (|periodicMean2Pi v| + perturbationH2Norm v L) ^ 2) / t *
        baseFluidEnergy2 K v L +
      (800 * Real.sqrt (2 * Real.pi) / K) * t ^ (-α) *
        (perturbationH2Norm v L + |periodicMean2Pi v|) * baseFluidEnergy2 K v L +
      (4 * Real.sqrt (2 * Real.pi)) * t ^ (-α) * |periodicMean2Pi v| ^ 3 := by
  set u1 := deriv v; set u2 := deriv u1; set l1 := deriv L; set l2 := deriv l1
  set c := energyCrossCoeff α K
  set Fv := fun x ↦ eulerVelRhsWith wSrc α K t (v x) (u1 x) (l1 x)
  have ht_pos : 0 < t := by linarith
  have hden : ∀ x, 1 - K * v x ^ 2 ≠ 0 := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  have hv1 : ContDiff ℝ 1 v := hv3.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv3.of_le (by norm_num)
  have hL2 : ContDiff ℝ 2 L := hL3.of_le (by norm_num)
  rcases cont_derivs3 hv3 with ⟨cu', cu1', cu2', cu3'⟩
  rcases cont_derivs3 hL3 with ⟨-, cl1', cl2', cl3'⟩
  have hFv_c : Continuous Fv := by
    rcases contOn_eulerRhs (t := fun _ ↦ t) (w := fun _ ↦ wSrc t)
        continuousOn_const (fun _ _ ↦ ht_pos.ne') continuousOn_const continuousOn_const
        cu'.continuousOn cu1'.continuousOn cu2'.continuousOn cu3'.continuousOn
        cl1'.continuousOn cl2'.continuousOn cl3'.continuousOn
        (fun x _ ↦ hden x) with ⟨h, -⟩
    simpa only [Fv, eulerVelRhsWith_apply] using continuousOn_univ.mp h
  set σ := Real.sqrt (2 * Real.pi)
  set H := perturbationH2Norm v L; set M := |periodicMean2Pi v|; set S := H + M
  set E₀ := baseFluidEnergy2 K v L
  have hE₀_nn : 0 ≤ E₀ := baseFluidEnergy2_nonneg hK₀.le v L
  have hσ₀ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ₃ : σ ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hS_nn : 0 ≤ S := add_nonneg (perturbationH2Norm_nonneg v L) (abs_nonneg _)
  have ht_rpow_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have hsplit := order2_split_eq (wSrc := wSrc) (α := α) hK₀ hK₁ ht_pos hv_per hL_per hv3 hL3
    hv_half
  have hcomp := periodicL2Sq_comp_le_energy hK₀ hK₁ v L
  have hu1l2_bd : |∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * l2 x| ≤ (4 / K) * E₀ :=
    (abs_integral_mul_le_periodicL2Norm_mul cu1' cl2').trans
      (l2Norm_mul_le_of_sq_le hcomp.1 hcomp.2.2.2)
  have ht_cross_bd := cross_lin_dt_bound hα₀ hα₁ hK₀ hK₁ ht_pos hu1l2_bd
  have hwt_bd := wt_fv_int_bound (α := α) (t := t) (S := S) (E₀ := E₀) hK₀ cu' hFv_c cl2'
    (u_mul_fv_bound hα₀ hα₁ hK₀ hK₁ ht1 hw hv_per hL_per hv3 hL3 hv_half) hcomp.2.2.2
    (by positivity)
  have huv : ∀ x, |v x| ≤ σ * S := fun x ↦ by
    have h := abs_le_mean_add_perturbationH2Norm (L := L) hv_per hv1 x
    nlinarith [abs_nonneg (periodicMean2Pi v), perturbationH2Norm_nonneg v L,
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi] : 1 ≤ 2 * Real.pi)]
  have hu1_bd : ∀ x, |u1 x| ≤ σ * S := fun x ↦ by
    have h := abs_deriv_vel_le_perturbationH2Norm (L := L) hv_per hv2 x
    nlinarith [abs_nonneg (periodicMean2Pi v)]
  have hl1_bd : ∀ x, |l1 x| ≤ σ * S := fun x ↦ by
    have h := abs_deriv_logRho_le_perturbationH2Norm (v := v) hL_per hL2 x
    nlinarith [abs_nonneg (periodicMean2Pi v)]
  rcases contOn_coeffs (α := α) cu'.continuousOn (fun x _ ↦ hden x) with
    ⟨cp, cp1, cp2, ca, ca1, ca2, cb, cb1, cb2, -, crv1, crv2, -, crL1, crL2⟩
  have cp' := continuousOn_univ.mp cp; have cp1' := continuousOn_univ.mp cp1
  have cp2' := continuousOn_univ.mp cp2
  have ca' := continuousOn_univ.mp ca; have ca1' := continuousOn_univ.mp ca1
  have ca2' := continuousOn_univ.mp ca2
  have cb' := continuousOn_univ.mp cb; have cb1' := continuousOn_univ.mp cb1
  have cb2' := continuousOn_univ.mp cb2
  have crv1' := continuousOn_univ.mp crv1; have crv2' := continuousOn_univ.mp crv2
  have crL1' := continuousOn_univ.mp crL1; have crL2' := continuousOn_univ.mp crL2
  have c1mv2 : Continuous (fun x ↦ (1 - v x ^ 2) ^ 2) := by fun_prop
  have hc_t1 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x * u2 x ^ 2)) := by
    fun_prop
  have hc_t2 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
      ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
        u1 x * l2 x ^ 2)) := by fun_prop
  have hc_t3 : Continuous (fun x ↦
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x * u2 x * l2 x)) := by fun_prop
  have hc_e1 : Continuous (fun x ↦ -t ^ (-α) * aCoeff₂ K (v x) * u1 x ^ 3 * u2 x -
      3 * t ^ (-α) * aCoeff₁ K (v x) * u1 x * u2 x ^ 2 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₂ K (v x) * u1 x ^ 2 * l1 x * u2 x -
      t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u2 x ^ 2 * l1 x -
      2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x * u2 x * l2 x +
      wSrc t * rvCoeff₂ α K (v x) * u1 x ^ 2 * u2 x +
      wSrc t * rvCoeff₁ α K (v x) * u2 x ^ 2) := by fun_prop
  have hc_e2 : Continuous (fun x ↦
      -t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₂ K (v x) * u1 x ^ 3 * l2 x -
      3 * t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * u1 x * u2 x * l2 x -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₂ K (v x) * u1 x ^ 2 * l1 x * l2 x -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u2 x * l1 x * l2 x -
      2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u1 x * l2 x ^ 2 +
      (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₂ α K (v x) * u1 x ^ 2 * l2 x +
      (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * u2 x * l2 x) := by
    fun_prop
  have hc_e3 : Continuous (fun x ↦
      -c * t ^ (-1 : ℝ) * aCoeff₁ K (v x) * u1 x ^ 2 * l2 x +
      c * t ^ (-1 : ℝ) * aCoeff₁ K (v x) * u1 x * u2 x * l1 x -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x * l1 x * l2 x +
      c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K (v x) * u1 x ^ 2 * u2 x -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * l2 x ^ 2 +
      c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * u2 x ^ 2 +
      c * t ^ (-(1 - α)) * wSrc t * rvCoeff₁ α K (v x) * u1 x * l2 x -
      c * t ^ (-(1 - α)) * wSrc t * rLCoeff₁ α K (v x) * u1 x * u2 x) := by fun_prop
  let remFn : ℝ → ℝ := fun x ↦
    (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x * u2 x ^ 2) +
    (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
      ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
        u1 x * l2 x ^ 2) +
    t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x * u2 x * l2 x) +
    (-t ^ (-α) * aCoeff₂ K (v x) * u1 x ^ 3 * u2 x -
      3 * t ^ (-α) * aCoeff₁ K (v x) * u1 x * u2 x ^ 2 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₂ K (v x) * u1 x ^ 2 * l1 x * u2 x -
      t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u2 x ^ 2 * l1 x -
      2 * t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x * u2 x * l2 x +
      wSrc t * rvCoeff₂ α K (v x) * u1 x ^ 2 * u2 x +
      wSrc t * rvCoeff₁ α K (v x) * u2 x ^ 2 -
      t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₂ K (v x) * u1 x ^ 3 * l2 x -
      3 * t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * u1 x * u2 x * l2 x -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₂ K (v x) * u1 x ^ 2 * l1 x * l2 x -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u2 x * l1 x * l2 x -
      2 * t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u1 x * l2 x ^ 2 +
      (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₂ α K (v x) * u1 x ^ 2 * l2 x +
      (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * u2 x * l2 x -
      c * t ^ (-1 : ℝ) * aCoeff₁ K (v x) * u1 x ^ 2 * l2 x +
      c * t ^ (-1 : ℝ) * aCoeff₁ K (v x) * u1 x * u2 x * l1 x -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x * l1 x * l2 x +
      c * t ^ (-1 : ℝ) * (1 + K) * pCoeff₁ K (v x) * u1 x ^ 2 * u2 x -
      c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * l2 x ^ 2 +
      c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * u2 x ^ 2 +
      c * t ^ (-(1 - α)) * wSrc t * rvCoeff₁ α K (v x) * u1 x * l2 x -
      c * t ^ (-(1 - α)) * wSrc t * rLCoeff₁ α K (v x) * u1 x * u2 x)
  have hint_c : Continuous remFn := by
    convert (((hc_t1.fun_add hc_t2).fun_add hc_t3).fun_add
      ((hc_e1.fun_add hc_e2).fun_add hc_e3)) using 2; dsimp only [remFn]; ring
  have hrhs_c : Continuous (fun x ↦ (3 * σ ^ 2 * (S ^ 2 / t) + 64 * σ * t ^ (-α) * S) *
      (u1 x ^ 2 + u2 x ^ 2 + l1 x ^ 2 + l2 x ^ 2)) :=
    ((((cu1'.fun_pow 2).fun_add (cu2'.fun_pow 2)).fun_add
      (cl1'.fun_pow 2)).fun_add (cl2'.fun_pow 2)).const_mul _
  have hrem_int := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hint_c.intervalIntegrable _ _) (hrhs_c.intervalIntegrable _ _) fun x _ ↦
      order2_rem_pt hα₀ hα₁ hK₀ hK₁ ht1 hw (hv_half x) hσ₀ hσ₃ hS_nn hsmall
        (huv x) (hu1_bd x) (hl1_bd x)
  rw [intervalIntegral.integral_const_mul] at hrem_int
  have hsum4 := integral_sum4_sq_le_energy_ten hK₀ hK₁ hv3 hL3
  have hquad_bd : (3 * σ ^ 2 * (S ^ 2 / t) + 64 * σ * t ^ (-α) * S) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), u1 x ^ 2 + u2 x ^ 2 + l1 x ^ 2 + l2 x ^ 2) ≤
      (30 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (640 * σ / K) * t ^ (-α) * S * E₀ :=
    (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq (by ring)
  have hrem_bd := hrem_int.trans hquad_bd
  have hσ2 : σ ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
  have hdiv_le : (4 / K) * (t ^ (-(1 - α)) / t) * E₀ + (38 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ ≤
      (800 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) + (M + H) ^ 2) / t * E₀ := by
    have hS2 : (M + H) ^ 2 = S ^ 2 := by dsimp only [S]; ring
    rw [hS2, hσ2]
    have h4 : (4 / K) * (t ^ (-(1 - α)) / t) * E₀ ≤
        (800 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) / t) * E₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [Real.two_le_pi]) hK₀.le) (by positivity))
        hE₀_nn
    have h38 : (38 * (2 * Real.pi) / K) * (S ^ 2 / t) * E₀ ≤
        (800 * (2 * Real.pi) / K) * (S ^ 2 / t) * E₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [Real.two_le_pi]) hK₀.le) (by positivity))
        hE₀_nn
    have h_eq : (800 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) + S ^ 2) / t * E₀ =
        (800 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) / t) * E₀ +
          (800 * (2 * Real.pi) / K) * (S ^ 2 / t) * E₀ := by ring
    linarith only [h4, h38, h_eq]
  have hCb_le : (656 * σ / K) * t ^ (-α) * S * E₀ ≤ (800 * σ / K) * t ^ (-α) * S * E₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hσ₀]) hK₀.le)
      ht_rpow_nn) hS_nn) hE₀_nn
  have h38_eq : (30 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ =
      (38 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ := by ring
  have h656_eq : (640 * σ / K) * t ^ (-α) * S * E₀ + (16 * σ / K) * t ^ (-α) * S * E₀ =
      (656 * σ / K) * t ^ (-α) * S * E₀ := by ring
  have h_reassoc : ((30 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (640 * σ / K) * t ^ (-α) * S * E₀) +
      (4 / K) * (t ^ (-(1 - α)) / t) * E₀ +
      ((8 * σ ^ 2 / K) * (S ^ 2 / t) + (16 * σ / K) * t ^ (-α) * S) * E₀ =
      ((4 / K) * (t ^ (-(1 - α)) / t) * E₀ + ((30 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ +
        (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀)) +
      ((640 * σ / K) * t ^ (-α) * S * E₀ + (16 * σ / K) * t ^ (-α) * S * E₀) := by ring
  dsimp only [Fv, E₀, u1, u2, l1, l2, c] at ht_cross_bd hwt_bd hrem_bd h_reassoc hdiv_le hCb_le
  dsimp only [Fv, E₀, u1, u2, l1, l2, c] at h38_eq h656_eq
  have htot := (add_le_add (add_le_add hrem_bd ht_cross_bd) hwt_bd).trans_eq h_reassoc
  rw [h38_eq, h656_eq] at htot
  have htot2 := htot.trans (add_le_add hdiv_le hCb_le)
  have hM3_nn : 0 ≤ (4 * Real.sqrt (2 * Real.pi)) * t ^ (-α) * |periodicMean2Pi v| ^ 3 := by
    positivity
  have htot3 := add_le_add htot2 hM3_nn
  rw [add_zero] at htot3
  dsimp only [S, M, H, σ] at htot3
  have hsplit' :
      ((∫ x in (0 : ℝ)..(2 * Real.pi),
          deriv (deriv v) x * velRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
            (deriv (deriv (deriv L)) x)) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          (1 - v x ^ 2) ^ 2 * deriv (deriv L) x *
            logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
              (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
              (deriv (deriv (deriv L)) x)) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv L x) (deriv (deriv L) x) * deriv (deriv L) x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          deriv v x * logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
            (deriv (deriv (deriv L)) x))) =
      -(α * (1 - 3 * K) / t) * baseFluidEnergy K (deriv v) (deriv L) +
      (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v x * deriv (deriv L) x) +
      ∫ x in (0 : ℝ)..(2 * Real.pi), remFn x := hsplit
  dsimp only [u1, u2, l1, l2, c] at htot3 ⊢
  linarith only [hsplit', htot3]

end Papers.arxiv_2405_03431
