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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.EnergyEstimates
public import Papers.arxiv_2405_03431.EulerEnergyDecay
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section III Energy Differential Inequality and Bootstrap Closure

Formalizes the energy differential inequality for `linWeightedFluidEnergy2`, the weighted energy
differential inequality `(360)`, and the continuity-bootstrap closure on `[T₀, T]` in Section III
of `arXiv:2405.03431v1` under standard Lean axioms.

## Source correspondence
- Section III, Equations `(353)`--`(363)` of `fluid_instabilities.tex`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set

/-! ### 1. Regularity Unpacking, Differentiation Helpers, and Continuity -/

private lemma int_add2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (f x + g x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), f x) + ∫ x in (0 : ℝ)..(2 * Real.pi), g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 (2 * Real.pi))
    (hg.intervalIntegrable 0 (2 * Real.pi))

private lemma int_sub2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (f x - g x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), f x) - ∫ x in (0 : ℝ)..(2 * Real.pi), g x :=
  intervalIntegral.integral_sub (hf.intervalIntegrable 0 (2 * Real.pi))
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

private lemma cont_slice_of_univ {S : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry (S ×ˢ Set.univ)) {s : ℝ} (hs : s ∈ S) : Continuous (g s) :=
  continuousOn_univ.mp (hg.comp (Continuous.continuousOn (Continuous.prodMk_right s))
    (fun _ _ ↦ ⟨hs, Set.mem_univ _⟩))

private lemma abs_integral_mul_deriv_le_l2_mul_l2 {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 1 v) (hL_reg : ContDiff ℝ 1 L) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x| ≤
      periodicL2Norm (deriv v) * periodicL2Norm (deriv L) := by
  set μ : ℝ := periodicMean2Pi v; have hcv := hv_reg.continuous
  have hcdL := hL_reg.continuous_deriv (by norm_num)
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (v x - μ) * deriv L x by
    rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), (v x - μ) * deriv L x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (v x * deriv L x - μ * deriv L x) by
      congr 1; ext x; ring, int_sub2 (hcv.fun_mul hcdL) (continuous_const.fun_mul hcdL),
      intervalIntegral.integral_const_mul, integral_deriv_eq_zero_of_periodic hL_per hL_reg,
      mul_zero, sub_zero]]
  have hp := poincare_periodic_2pi hv_per hv_reg; rw [← periodicMean2Pi_apply] at hp
  exact (abs_integral_mul_le_periodicL2Norm_mul (hcv.sub continuous_const) hcdL).trans
    (mul_le_mul_of_nonneg_right (by
      rw [periodicL2Norm_apply, periodicL2Norm_apply, periodicL2Sq_apply, periodicL2Sq_apply]
      exact Real.sqrt_le_sqrt hp) (periodicL2Norm_nonneg _))

private lemma integral_abs_le_sqrt_two_pi_mul_l2 {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), |f x| ≤ Real.sqrt (2 * Real.pi) * periodicL2Norm f := by
  have h1 := abs_integral_weight_mul_le (h := fun _ ↦ (1 : ℝ)) (f := fun _ ↦ (1 : ℝ))
    (g := fun x ↦ |f x|) continuous_const continuous_const hf.abs zero_le_one
    (fun _ ↦ by norm_num)
  have h1n : periodicL2Norm (fun _ ↦ (1 : ℝ)) = Real.sqrt (2 * Real.pi) := by
    rw [periodicL2Norm_apply, periodicL2Sq_apply]; simp
  have hfn : periodicL2Norm (fun x ↦ |f x|) = periodicL2Norm f := by
    simp [periodicL2Norm_apply, periodicL2Sq_apply, sq_abs]
  simp only [one_mul] at h1; rw [h1n, hfn] at h1
  exact (le_abs_self _).trans h1

private lemma integral_sum4_sq_le_energy {K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    {v L : ℝ → ℝ} (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv v x ^ 2 + deriv (deriv v) x ^ 2 +
      deriv L x ^ 2 + deriv (deriv L) x ^ 2) ≤ (16 / K) * baseFluidEnergy2 K v L := by
  have hcomp := periodicL2Sq_comp_le_energy hK₀ hK₁ v L
  have c1 : Continuous (fun x ↦ deriv v x ^ 2) := (hv3.continuous_deriv (by norm_num)).fun_pow 2
  have c2 : Continuous (fun x ↦ deriv (deriv v) x ^ 2) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp hv3).2.2.continuous_deriv (by norm_num)).fun_pow 2
  have c3 : Continuous (fun x ↦ deriv L x ^ 2) := (hL3.continuous_deriv (by norm_num)).fun_pow 2
  have c4 : Continuous (fun x ↦ deriv (deriv L) x ^ 2) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp hL3).2.2.continuous_deriv (by norm_num)).fun_pow 2
  rw [int_add2 ((c1.fun_add c2).fun_add c3) c4, int_add2 (c1.fun_add c2) c3,
    int_add2 c1 c2, ← periodicL2Sq_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply,
    ← periodicL2Sq_apply]
  have hsum : 4 * (4 / K * baseFluidEnergy2 K v L) = 16 / K * baseFluidEnergy2 K v L := by ring
  linarith [hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2, hsum]

private lemma joint_cont_from_c3 {wSrc : ℝ → ℝ} {α K : ℝ} {S : Set ℝ} {v L : ℝ → ℝ → ℝ}
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (v p.1)) p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (v p.1))) p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ L p.1 p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (L p.1)) p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (L p.1))) p.2) (S ×ˢ Set.univ) := by
  rw [isC3ParameterizedEulerSolOn_iff] at hsol
  rcases hsol with ⟨-, -, hc, -⟩
  have h0 := hc 0 (by norm_num); have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num); have h3 := hc 3 (by norm_num)
  simp only [iteratedDeriv_zero, iteratedDeriv_succ] at h0 h1 h2 h3
  exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩

private lemma deriv_from_c3 {wSrc : ℝ → ℝ} {α K : ℝ} {S : Set ℝ} {v L : ℝ → ℝ → ℝ}
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L)
    (hden : ∀ t ∈ S, ∀ x, 1 - K * v t x ^ 2 ≠ 0) {t : ℝ} (ht : t ∈ S) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ v s x)
      (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (v s) x)
      (velRhs1 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
        (deriv (L t) x) (deriv (deriv (L t)) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (deriv (v s)) x)
      (velRhs2 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
        (deriv (deriv (deriv (v t))) x) (deriv (L t) x) (deriv (deriv (L t)) x)
        (deriv (deriv (deriv (L t))) x)) S t ∧
    HasDerivWithinAt (fun s ↦ L s x)
      (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (L s) x)
      (logRhoRhs1 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
        (deriv (L t) x) (deriv (deriv (L t)) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (deriv (L s)) x)
      (logRhoRhs2 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
        (deriv (deriv (deriv (v t))) x) (deriv (L t) x) (deriv (deriv (L t)) x)
        (deriv (deriv (deriv (L t))) x)) S t := by
  rw [isC3ParameterizedEulerSolOn_iff] at hsol
  rcases hsol with ⟨-, hcd, -, hd⟩
  have hsp := spatial_derivs_eulerRhs (wSrc := wSrc) (α := α) (t := t)
    (hcd t ht).1 (hcd t ht).2 (hden t ht)
  have hd0 := hd 0 (by norm_num) t ht x
  have hd1 := hd 1 (by norm_num) t ht x
  have hd2 := hd 2 (by norm_num) t ht x
  simp only [iteratedDeriv_zero, iteratedDeriv_succ] at hd0 hd1 hd2
  have h1v := hsp.1 x; have h2v := hsp.2.1 x; have h1L := hsp.2.2.1 x; have h2L := hsp.2.2.2.1 x
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h1v h2v h1L h2L
  exact ⟨hd0.1, h1v ▸ hd1.1, h2v ▸ hd2.1, hd0.2, h1L ▸ hd1.2, h2L ▸ hd2.2⟩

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

private lemma joint_cont_rhs {wSrc : ℝ → ℝ} {α K : ℝ} {S : Set ℝ} {v L : ℝ → ℝ → ℝ}
    (hS_pos : ∀ s ∈ S, 0 < s) (hw_cont : ContinuousOn wSrc S)
    (hden : ∀ s ∈ S, ∀ x, 1 - K * v s x ^ 2 ≠ 0)
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerVelRhsWith wSrc α K p.1 (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (L p.1) p.2)) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ velRhs1 α K p.1 (wSrc p.1) (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (deriv (v p.1)) p.2)
      (deriv (L p.1) p.2) (deriv (deriv (L p.1)) p.2)) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ velRhs2 α K p.1 (wSrc p.1) (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (deriv (v p.1)) p.2) (deriv (deriv (deriv (v p.1))) p.2)
      (deriv (L p.1) p.2) (deriv (deriv (L p.1)) p.2)
      (deriv (deriv (deriv (L p.1))) p.2)) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerLogRhoRhsWith wSrc α K p.1 (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (L p.1) p.2)) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ logRhoRhs1 α K p.1 (wSrc p.1) (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (deriv (v p.1)) p.2)
      (deriv (L p.1) p.2) (deriv (deriv (L p.1)) p.2)) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ logRhoRhs2 α K p.1 (wSrc p.1) (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (deriv (v p.1)) p.2) (deriv (deriv (deriv (v p.1))) p.2)
      (deriv (L p.1) p.2) (deriv (deriv (L p.1)) p.2)
      (deriv (deriv (deriv (L p.1))) p.2)) (S ×ˢ Set.univ) := by
  rcases joint_cont_from_c3 hsol with ⟨cv0, cv1, cv2, cv3, -, cL1, cL2, cL3⟩
  let U := S ×ˢ (Set.univ : Set ℝ)
  have ct : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) U := continuousOn_fst
  have hr : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α)) U :=
    ct.rpow_const (fun p hp ↦ Or.inl (hS_pos p.1 hp.1).ne')
  have cw : ContinuousOn (fun p : ℝ × ℝ ↦ wSrc p.1) U := hw_cont.comp ct (fun p hp ↦ hp.1)
  simpa only [eulerVelRhsWith_apply, eulerLogRhoRhsWith_apply] using
    contOn_eulerRhs ct (fun p hp ↦ (hS_pos p.1 hp.1).ne') hr cw cv0 cv1 cv2 cv3 cL1 cL2 cL3
      (fun p hp ↦ hden p.1 hp.1 p.2)

private lemma continuousOn_two_pi_int_of_univ {S : Set ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (S ×ˢ Set.univ)) :
    ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), g (s, x)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcomp : Continuous (Function.uncurry fun (s : S) (x : ℝ) ↦ g (s.1, x)) :=
    hg.comp_continuous (continuous_subtype_val.fst'.prodMk continuous_snd)
      (fun p ↦ ⟨p.1.2, Set.mem_univ _⟩)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 (2 * Real.pi)

private lemma hasDerivWithinAt_half_l2Sq {a b : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf_c : ContinuousOn f.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hf'_c : ContinuousOn f'.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hf_d : ∀ s ∈ Set.Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ f τ x) (f' s x) (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * periodicL2Sq (f s))
      (∫ x in (0 : ℝ)..(2 * Real.pi), f t x * f' t x) (Set.Icc a b) t := by
  have hsub : Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi) ⊆ Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  have hF_c : ∀ s ∈ Set.Icc a b, ContinuousOn (fun x ↦ (1 / 2 : ℝ) * f s x ^ 2)
      (Set.Icc 0 (2 * Real.pi)) := fun s hs ↦
    ((cont_slice_of_univ hf_c hs).fun_pow 2).const_mul (1 / 2 : ℝ) |>.continuousOn
  have hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2 * f' p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi)) := (hf_c.mono hsub).fun_mul (hf'_c.mono hsub)
  have hF_d : ∀ s ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * f τ x ^ 2) (f s x * f' s x) (Set.Icc a b) s :=
    fun s hs x _ ↦ (((hf_d s hs x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  refine (hasDerivWithinAt_integral_two_pi (convex_Icc a b) ht hF_c hF_d hF'_c).congr
    (fun s _ ↦ ?_) ?_
  · rw [periodicL2Sq_apply, ← intervalIntegral.integral_const_mul]
  · rw [periodicL2Sq_apply, ← intervalIntegral.integral_const_mul]

private lemma hasDerivWithinAt_weighted_l2Sq {a b K : ℝ} {u u' g g' : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn u.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hu'_c : ContinuousOn u'.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hg_c : ContinuousOn g.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hg'_c : ContinuousOn g'.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hu_d : ∀ s ∈ Set.Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ u τ x) (u' s x) (Set.Icc a b) s)
    (hg_d : ∀ s ∈ Set.Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ g τ x) (g' s x) (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt
      (fun s ↦ (K / (2 * (1 + K) ^ 2)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u s x ^ 2) ^ 2 * g s x ^ 2))
      ((K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u t x ^ 2) ^ 2 * g t x * g' t x) -
        (2 * K / (1 + K) ^ 2) *
          (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u t x ^ 2) * u t x * u' t x * g t x ^ 2))
      (Set.Icc a b) t := by
  have hsub : Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi) ⊆ Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  have hu_sub := hu_c.mono hsub; have hu'_sub := hu'_c.mono hsub
  have hg_sub := hg_c.mono hsub; have hg'_sub := hg'_c.mono hsub
  have hF_c : ∀ s ∈ Set.Icc a b, ContinuousOn (fun x ↦ (1 - u s x ^ 2) ^ 2 * g s x ^ 2)
      (Set.Icc 0 (2 * Real.pi)) := fun s hs ↦ by
    have hus := cont_slice_of_univ hu_c hs; have hgs := cont_slice_of_univ hg_c hs
    exact (((continuous_const.fun_sub (hus.fun_pow 2)).fun_pow 2).fun_mul
      (hgs.fun_pow 2)).continuousOn
  have hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦
      2 * (1 - u p.1 p.2 ^ 2) ^ 2 * g p.1 p.2 * g' p.1 p.2 -
        4 * (1 - u p.1 p.2 ^ 2) * u p.1 p.2 * u' p.1 p.2 * g p.1 p.2 ^ 2)
      (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi)) := by fun_prop
  have hF_d : ∀ s ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt (fun τ ↦ (1 - u τ x ^ 2) ^ 2 * g τ x ^ 2)
        (2 * (1 - u s x ^ 2) ^ 2 * g s x * g' s x -
          4 * (1 - u s x ^ 2) * u s x * u' s x * g s x ^ 2) (Set.Icc a b) s := fun s hs x _ ↦ by
    have hw : HasDerivWithinAt (fun τ ↦ (1 - u τ x ^ 2) ^ 2)
        (-4 * (1 - u s x ^ 2) * u s x * u' s x) (Set.Icc a b) s :=
      ((((hu_d s hs x).pow 2).const_sub 1).pow 2).congr_deriv (by
        dsimp only [Pi.pow_apply]; ring)
    exact (hw.mul ((hg_d s hs x).pow 2)).congr_deriv (by dsimp only [Pi.pow_apply]; ring)
  have hint := (hasDerivWithinAt_integral_two_pi (convex_Icc a b) ht hF_c hF_d hF'_c).const_mul
    (K / (2 * (1 + K) ^ 2))
  refine hint.congr_deriv ?_
  have hut := cont_slice_of_univ hu_c ht; have hu't := cont_slice_of_univ hu'_c ht
  have hgt := cont_slice_of_univ hg_c ht; have hg't := cont_slice_of_univ hg'_c ht
  have hi1 : Continuous (fun x ↦ 2 * (1 - u t x ^ 2) ^ 2 * g t x * g' t x) := by fun_prop
  have hi2 : Continuous (fun x ↦ 4 * (1 - u t x ^ 2) * u t x * u' t x * g t x ^ 2) := by fun_prop
  have hmul1 : ∫ x in (0 : ℝ)..(2 * Real.pi), 2 * (1 - u t x ^ 2) ^ 2 * g t x * g' t x =
      2 * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u t x ^ 2) ^ 2 * g t x * g' t x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have hmul2 : ∫ x in (0 : ℝ)..(2 * Real.pi), 4 * (1 - u t x ^ 2) * u t x * u' t x * g t x ^ 2 =
      4 * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u t x ^ 2) * u t x * u' t x * g t x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  rw [int_sub2 hi1 hi2, hmul1, hmul2]
  by_cases h1pK : (1 + K) ^ 2 = 0
  · simp [h1pK]
  · field_simp [h1pK]; ring

private lemma hasDerivWithinAt_cross_term {a b α K : ℝ} (ha : 1 ≤ a)
    {f f' g g' : ℝ → ℝ → ℝ}
    (hf_c : ContinuousOn f.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hf'_c : ContinuousOn f'.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hg_c : ContinuousOn g.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hg'_c : ContinuousOn g'.uncurry (Set.Icc a b ×ˢ Set.univ))
    (hf_d : ∀ s ∈ Set.Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ f τ x) (f' s x) (Set.Icc a b) s)
    (hg_d : ∀ s ∈ Set.Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ g τ x) (g' s x) (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt
      (fun s ↦ energyCrossCoeff α K * s ^ (-(1 - α)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), f s x * g s x))
      (-(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) *
          (∫ x in (0 : ℝ)..(2 * Real.pi), f t x * g t x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) *
          (∫ x in (0 : ℝ)..(2 * Real.pi), f' t x * g t x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) *
          (∫ x in (0 : ℝ)..(2 * Real.pi), f t x * g' t x))
      (Set.Icc a b) t := by
  have ht_pos : 0 < t := by linarith [ht.1]
  have hsub : Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi) ⊆ Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  have hf_sub := hf_c.mono hsub; have hf'_sub := hf'_c.mono hsub
  have hg_sub := hg_c.mono hsub; have hg'_sub := hg'_c.mono hsub
  have hF_c : ∀ s ∈ Set.Icc a b, ContinuousOn (fun x ↦ f s x * g s x)
      (Set.Icc 0 (2 * Real.pi)) := fun s hs ↦
    ((cont_slice_of_univ hf_c hs).fun_mul (cont_slice_of_univ hg_c hs)).continuousOn
  have hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2 * g p.1 p.2 + f p.1 p.2 * g' p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi)) := by fun_prop
  have hF_d : ∀ s ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt (fun τ ↦ f τ x * g τ x) (f' s x * g s x + f s x * g' s x)
        (Set.Icc a b) s := fun s hs x _ ↦ (hf_d s hs x).mul (hg_d s hs x)
  have hint := hasDerivWithinAt_integral_two_pi (convex_Icc a b) ht hF_c hF_d hF'_c
  have hrpow := ((Real.hasDerivAt_rpow_const (p := -(1 - α)) (Or.inl ht_pos.ne')).hasDerivWithinAt
    (s := Set.Icc a b)).const_mul (energyCrossCoeff α K)
  refine (hrpow.mul hint).congr_deriv ?_
  have hft := cont_slice_of_univ hf_c ht; have hf't := cont_slice_of_univ hf'_c ht
  have hgt := cont_slice_of_univ hg_c ht; have hg't := cont_slice_of_univ hg'_c ht
  rw [int_add2 (hf't.fun_mul hgt) (hft.fun_mul hg't),
    show -(1 - α) - 1 = -(1 - α) - (1 : ℝ) by ring, Real.rpow_sub ht_pos, Real.rpow_one]
  ring

private lemma cont_derivs3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) ∧
      Continuous (deriv (deriv (deriv f))) := by
  have h1 : ContDiff ℝ 2 (deriv f) := by simpa using (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := by simpa using (contDiff_succ_iff_deriv.mp h1).2.2
  exact ⟨hf.continuous, h1.continuous, h2.continuous, h2.continuous_deriv (by norm_num)⟩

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
    K / (1 + K) ≤ 1 ∧ K / (1 + K) ^ 2 ≤ 1 ∧ 2 * K / (1 + K) ^ 2 ≤ 2 ∧
    energyCrossCoeff α K * (1 + K) ≤ 1 / 2 ∧
    energyCrossCoeff α K * (K / (1 + K)) ≤ 1 / 2 ∧
    energyCrossCoeff α K * (α * (1 - 3 * K)) ≤ 1 / 2 := by
  have h1pK : 1 + K ≠ 0 := by linarith
  have hc_pos : 0 < energyCrossCoeff α K := by
    rw [energyCrossCoeff_apply]; exact div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have hc_le : energyCrossCoeff α K ≤ 1 / 2 := by
    rw [energyCrossCoeff_apply, div_le_iff₀ (by linarith)]; nlinarith
  have hKK : K / (1 + K) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hKK2 : K / (1 + K) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h2KK2 : 2 * K / (1 + K) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc1pK : energyCrossCoeff α K * (1 + K) ≤ 1 / 2 := by
    rw [energyCrossCoeff_apply]; field_simp [h1pK]; nlinarith
  have hcKK : energyCrossCoeff α K * (K / (1 + K)) ≤ 1 / 2 :=
    (mul_le_mul hc_le hKK (by positivity) (by norm_num)).trans (by norm_num)
  have h1m3K : 0 ≤ 1 - 3 * K := by linarith
  have hcα : energyCrossCoeff α K * (α * (1 - 3 * K)) ≤ 1 / 2 :=
    (mul_le_mul hc_le (by nlinarith : α * (1 - 3 * K) ≤ 1) (mul_nonneg hα₀.le h1m3K)
      (by norm_num)).trans (by norm_num)
  exact ⟨hc_pos, hc_le, hKK, hKK2, h2KK2, hc1pK, hcKK, hcα⟩

private lemma cross_lin_dt_bound {α K t E₀ I : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht_pos : 0 < t) (hI : |I| ≤ (4 / K) * E₀) :
    -(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I +
      (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) * I ≤
      (4 / K) * (t ^ (-(1 - α)) / t) * E₀ := by
  set c := energyCrossCoeff α K
  rcases param_bounds_AK hα₀ hα₁ hK₀ hK₁ with ⟨hc_pos, hc_le, -, -, -, -, -, hcα⟩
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

private lemma integral_eq_add5 {f g a b c d e : ℝ → ℝ}
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e) (hpt : ∀ x, f x = g x + a x + b x + c x + d x + e x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), f x =
      (∫ x in (0 : ℝ)..(2 * Real.pi), g x) + (∫ x in (0 : ℝ)..(2 * Real.pi), a x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), b x) + (∫ x in (0 : ℝ)..(2 * Real.pi), c x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), d x) + (∫ x in (0 : ℝ)..(2 * Real.pi), e x) := by
  rw [show f = fun x ↦ g x + a x + b x + c x + d x + e x from funext hpt,
    int_add2 ((((hg.fun_add ha).fun_add hb).fun_add hc).fun_add hd) he,
    int_add2 (((hg.fun_add ha).fun_add hb).fun_add hc) hd,
    int_add2 ((hg.fun_add ha).fun_add hb) hc, int_add2 (hg.fun_add ha) hb, int_add2 hg ha]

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

/-! ### 2. Order-1 and Order-2 Derivative Bounds and Energy Differential Inequality -/

private lemma order1_split_eq {wSrc : ℝ → ℝ} {α K t : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    (ht_pos : 0 < t) {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi)) (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L)
    (hv_half : ∀ x, |v x| ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv v x * velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv L x) (deriv (deriv L) x)) +
      (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (1 - v x ^ 2) ^ 2 * deriv L x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x)
          (deriv (deriv v) x) (deriv L x) (deriv (deriv L) x)) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) * deriv L x) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        v x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv L x) (deriv (deriv L) x)) =
    -(α * (1 - 3 * K) / t) * baseFluidEnergy K v L +
      (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x) +
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * deriv v x ^ 3) +
        (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
          ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
            deriv v x * deriv L x ^ 2) +
        t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x) +
        (-t ^ (-α) * aCoeff₁ K (v x) * deriv v x ^ 3 -
          t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x +
          wSrc t * rvCoeff₁ α K (v x) * deriv v x ^ 2 -
          t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) *
            deriv v x ^ 2 * deriv L x -
          t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) *
            deriv v x * deriv L x ^ 2 +
          (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) *
            deriv v x * deriv L x -
          energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) *
            deriv L x ^ 2 +
          energyCrossCoeff α K * t ^ (-(1 - α)) * wSrc t * rvCoeff α K (v x) * deriv L x +
          energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) *
            deriv v x ^ 2)) := by
  set u1 := deriv v; set u2 := deriv u1; set l1 := deriv L; set l2 := deriv l1
  set Fv := fun x ↦ eulerVelRhsWith wSrc α K t (v x) (u1 x) (l1 x)
  set Fv1 := fun x ↦ velRhs1 α K t (wSrc t) (v x) (u1 x) (u2 x) (l1 x) (l2 x)
  set FL1 := fun x ↦ logRhoRhs1 α K t (wSrc t) (v x) (u1 x) (u2 x) (l1 x) (l2 x)
  set c := energyCrossCoeff α K
  have h1pK : 1 + K ≠ 0 := by linarith
  have hden : ∀ x, 1 - K * v x ^ 2 ≠ 0 := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  have hv1 : ContDiff ℝ 1 v := hv3.of_le (by norm_num)
  have hu1_reg : ContDiff ℝ 1 u1 := ((contDiff_succ_iff_deriv (n := 2)).mp hv3).2.2.of_le
    (by norm_num)
  have hl1_reg : ContDiff ℝ 1 l1 := ((contDiff_succ_iff_deriv (n := 2)).mp hL3).2.2.of_le
    (by norm_num)
  have hu1_per : Function.Periodic u1 (2 * Real.pi) := periodic_deriv_two_pi hv_per
  have hl1_per : Function.Periodic l1 (2 * Real.pi) := periodic_deriv_two_pi hL_per
  rcases cont_derivs3 hv3 with ⟨cu', cu1', cu2', cu3'⟩
  rcases cont_derivs3 hL3 with ⟨-, cl1', cl2', cl3'⟩
  have hsp := spatial_derivs_eulerRhs (wSrc := wSrc) (α := α) (t := t) hv3 hL3 hden
  set FL := fun x ↦ eulerLogRhoRhsWith wSrc α K t (v x) (u1 x) (l1 x)
  have hFL_per : Function.Periodic FL (2 * Real.pi) := fun x ↦ by
    dsimp [FL]; rw [hv_per x, hu1_per x, hl1_per x]
  have hFL_deriv : ∀ x, deriv FL x = FL1 x := fun x ↦ by
    have h1 := hsp.2.2.1 x; rw [iteratedDeriv_one] at h1; exact h1
  have hibp_FL : ∫ x in (0 : ℝ)..(2 * Real.pi), v x * FL1 x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL x := by
    have h := integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic
      hv_per hFL_per hv1 hsp.2.2.2.2.1
    simpa [hFL_deriv, u1] using h
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), v x * FL1 x) =
    -∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL x from hibp_FL]
  rcases euler_ibp_weights hv_per hv1 hden with
    ⟨ha_reg, ha_per, hb_reg, hb_per, hwL_reg, hwL_per, hda_x, hdb_x, hdwL_x⟩
  rcases contOn_coeffs (α := α) cu'.continuousOn (fun x _ ↦ hden x) with
    ⟨cp, cp1, -, ca, ca1, -, cb, cb1, -, crv, crv1, -, -, crL1, -⟩
  have cp' := continuousOn_univ.mp cp; have cp1' := continuousOn_univ.mp cp1
  have ca' := continuousOn_univ.mp ca; have ca1' := continuousOn_univ.mp ca1
  have cb' := continuousOn_univ.mp cb; have cb1' := continuousOn_univ.mp cb1
  have crv' := continuousOn_univ.mp crv; have crv1' := continuousOn_univ.mp crv1
  have crL1' := continuousOn_univ.mp crL1
  rcases contOn_eulerRhs (t := fun _ ↦ t) (w := fun _ ↦ wSrc t)
      continuousOn_const (fun _ _ ↦ ht_pos.ne') continuousOn_const continuousOn_const
      cu'.continuousOn cu1'.continuousOn cu2'.continuousOn cu3'.continuousOn
      cl1'.continuousOn cl2'.continuousOn cl3'.continuousOn
      (fun x _ ↦ hden x) with ⟨hFv_c, hFv1_c, -, -, hFL1_c, -⟩
  have cFv : Continuous Fv := by
    simpa only [Fv, eulerVelRhsWith_apply] using continuousOn_univ.mp hFv_c
  have cFL : Continuous FL := hsp.2.2.2.2.1.continuous
  have cFv1 : Continuous Fv1 := continuousOn_univ.mp hFv1_c
  have cFL1 : Continuous FL1 := continuousOn_univ.mp hFL1_c
  let lin1 : ℝ → ℝ := fun x ↦ -(α * (1 - 3 * K) / t) *
    ((1 / 2) * u1 x ^ 2 + (K / (2 * (1 + K) ^ 2)) * l1 x ^ 2)
  let ibpA : ℝ → ℝ := fun x ↦ -t ^ (-α) * (aCoeff K (v x) * (u1 x * u2 x))
  let ibpB : ℝ → ℝ := fun x ↦ -t ^ (-α) * (K / (1 + K) ^ 2) *
    (((1 - v x ^ 2) ^ 2 * aCoeff K (v x)) * (l1 x * l2 x))
  let ibpC : ℝ → ℝ := fun x ↦ -t ^ (-α) * (K / (1 + K)) *
    (bCoeff K (v x) * (u1 x * l2 x + l1 x * u2 x))
  let ibpD : ℝ → ℝ := fun x ↦ -(c * t ^ (-(1 - α)) * wSrc t * (α * (1 + K) * (1 - 3 * K))) *
    ((v x ^ 2 / (1 - K * v x ^ 2)) * u1 x)
  let ulin : ℝ → ℝ := fun x ↦ -c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t) * (v x * l1 x)
  let err1₀ : ℝ → ℝ := fun x ↦
    -t ^ (-α) * aCoeff₁ K (v x) * u1 x ^ 3 -
    t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x ^ 2 * l1 x +
    wSrc t * rvCoeff₁ α K (v x) * u1 x ^ 2 -
    t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * u1 x ^ 2 * l1 x -
    t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u1 x * l1 x ^ 2 +
    (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * u1 x * l1 x -
    c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * l1 x ^ 2 +
    c * t ^ (-(1 - α)) * wSrc t * rvCoeff α K (v x) * l1 x +
    c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * u1 x ^ 2
  let err1 : ℝ → ℝ := fun x ↦ err1₀ x + ulin x
  have c1mv2 : Continuous (fun x ↦ (1 - v x ^ 2) ^ 2) := by fun_prop
  have clin1 : Continuous lin1 := by fun_prop
  have cibpA : Continuous ibpA := by fun_prop
  have cibpB : Continuous ibpB := by fun_prop
  have cibpC : Continuous ibpC := by fun_prop
  have cibpD : Continuous ibpD :=
    continuous_const.fun_mul (((cu'.fun_pow 2).div (by fun_prop) hden).fun_mul cu1')
  have culin : Continuous ulin := by fun_prop
  have cerr1₀ : Continuous err1₀ := by fun_prop
  have cerr1 : Continuous err1 := cerr1₀.fun_add culin
  have hmain_eq :
      (∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * Fv1 x) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v x ^ 2) ^ 2 * l1 x * FL1 x) +
        c * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), Fv x * l1 x) +
        c * t ^ (-(1 - α)) * (-∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (u1 x * Fv1 x + (K / (1 + K) ^ 2) * ((1 - v x ^ 2) ^ 2 * l1 x * FL1 x) +
          c * t ^ (-(1 - α)) * (Fv x * l1 x - u1 x * FL x)) := by
    have h1 : Continuous (fun x ↦ u1 x * Fv1 x) := cu1'.fun_mul cFv1
    have h2 : Continuous (fun x ↦ (K / (1 + K) ^ 2) * ((1 - v x ^ 2) ^ 2 * l1 x * FL1 x)) :=
      ((c1mv2.fun_mul cl1').fun_mul cFL1).const_mul (K / (1 + K) ^ 2)
    have h3 : Continuous (fun x ↦ c * t ^ (-(1 - α)) * (Fv x * l1 x)) :=
      (cFv.fun_mul cl1').const_mul (c * t ^ (-(1 - α)))
    have h4 : Continuous (fun x ↦ -(c * t ^ (-(1 - α))) * (u1 x * FL x)) :=
      (cu1'.fun_mul cFL).const_mul (-(c * t ^ (-(1 - α))))
    rw [← intervalIntegral.integral_const_mul (K / (1 + K) ^ 2),
      ← intervalIntegral.integral_const_mul (c * t ^ (-(1 - α))),
      show c * t ^ (-(1 - α)) * (-∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL x) =
        -(c * t ^ (-(1 - α))) * ∫ x in (0 : ℝ)..(2 * Real.pi), u1 x * FL x by ring,
      ← intervalIntegral.integral_const_mul (-(c * t ^ (-(1 - α)))),
      ← int_add2 h1 h2, ← int_add2 (h1.fun_add h2) h3,
      ← int_add2 ((h1.fun_add h2).fun_add h3) h4]
    congr 1; ext x; ring
  have hsplit := integral_eq_add5 clin1 cibpA cibpB cibpC cibpD cerr1 (f := fun x ↦
      u1 x * Fv1 x + (K / (1 + K) ^ 2) * ((1 - v x ^ 2) ^ 2 * l1 x * FL1 x) +
        c * t ^ (-(1 - α)) * (Fv x * l1 x - u1 x * FL x)) fun x ↦ by
    have ht_neg : t ^ (-(1 - α)) = t ^ α * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
    have ht_a : t ^ (-α) = (t ^ α)⁻¹ := Real.rpow_neg ht_pos.le α
    have ht_n1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    have hta_ne : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht_pos α).ne'
    have hdx := hden x
    dsimp only [Fv, Fv1, FL, FL1, lin1, ibpA, ibpB, ibpC, ibpD, err1, err1₀, ulin, c]
    rw [eulerVelRhsWith_eq_coeffs, eulerLogRhoRhsWith_eq_coeffs, velRhs1_apply, logRhoRhs1_apply,
      energyCrossCoeff_apply, pCoeff_apply, bCoeff_apply, rLCoeff_apply, ht_neg, ht_a, ht_n1]
    field_simp [h1pK, ht_pos.ne', hdx, hta_ne]; ring
  have hlin_int : ∫ x in (0 : ℝ)..(2 * Real.pi), lin1 x =
      -(α * (1 - 3 * K) / t) * baseFluidEnergy K v L := by
    dsimp only [lin1]
    rw [intervalIntegral.integral_const_mul,
      int_add2 (continuous_const.fun_mul (cu1'.fun_pow 2))
        (continuous_const.fun_mul (cl1'.fun_pow 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      baseFluidEnergy_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
  have hibpA_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpA x =
      (1 / 2) * t ^ (-α) * ∫ x in (0 : ℝ)..(2 * Real.pi), aCoeff₁ K (v x) * u1 x ^ 3 := by
    dsimp only [ibpA]; rw [intervalIntegral.integral_const_mul,
      integral_weight_mul_deriv_self ha_per hu1_per ha_reg hu1_reg,
      show (fun x ↦ deriv (fun y ↦ aCoeff K (v y)) x * u1 x ^ 2) =
        fun x ↦ aCoeff₁ K (v x) * u1 x ^ 3 from funext fun x ↦ by rw [hda_x x]; ring]; ring
  have hibpB_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpB x =
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l1 x ^ 2 := by
    dsimp only [ibpB]; rw [intervalIntegral.integral_const_mul,
      integral_weight_mul_deriv_self hwL_per hl1_per hwL_reg hl1_reg,
      show (fun x ↦ deriv (fun y ↦ (1 - v y ^ 2) ^ 2 * aCoeff K (v y)) x * l1 x ^ 2) =
        fun x ↦ (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l1 x ^ 2 from funext fun x ↦ by rw [hdwL_x x]]; ring
  have hibpC_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpC x =
      t ^ (-α) * (K / (1 + K)) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        bCoeff₁ K (v x) * u1 x ^ 2 * l1 x := by
    dsimp only [ibpC]; rw [intervalIntegral.integral_const_mul,
      integral_weight_mul_cross_deriv hb_per hu1_per hl1_per hb_reg hu1_reg hl1_reg,
      show (fun x ↦ deriv (fun y ↦ bCoeff K (v y)) x * (u1 x * l1 x)) =
        fun x ↦ bCoeff₁ K (v x) * u1 x ^ 2 * l1 x from funext fun x ↦ by rw [hdb_x x]; ring]; ring
  have hibpD_int : ∫ x in (0 : ℝ)..(2 * Real.pi), ibpD x = 0 := by
    dsimp only [ibpD]; rw [intervalIntegral.integral_const_mul,
      integral_vel_sq_div_mul_deriv_eq_zero hK₀ hK₁ hv_per hv1 hv_half, mul_zero]
  have herr_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), err1 x =
      (∫ x in (0 : ℝ)..(2 * Real.pi), err1₀ x) + ∫ x in (0 : ℝ)..(2 * Real.pi), ulin x :=
    int_add2 cerr1₀ culin
  have hulin_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), ulin x =
      (-c * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), v x * l1 x := by
    dsimp only [ulin]; rw [intervalIntegral.integral_const_mul]
  have hadd_ibp : (1 / 2) * t ^ (-α) * (∫ x in (0 : ℝ)..(2 * Real.pi), aCoeff₁ K (v x) * u1 x ^ 3) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l1 x ^ 2) +
      t ^ (-α) * (K / (1 +
        K)) * (∫ x in (0 : ℝ)..(2 * Real.pi), bCoeff₁ K (v x) * u1 x ^ 2 * l1 x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), err1₀ x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x ^ 3) +
        (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
          ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
            u1 x * l1 x ^ 2) +
        t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x ^ 2 * l1 x) + err1₀ x) := by
    have c1 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x ^ 3)) := by fun_prop
    have c2 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l1 x ^ 2)) := by fun_prop
    have c3 : Continuous (fun x ↦ t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x ^ 2 * l1 x)) :=
      by fun_prop
    have i1 := c1.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i2 := c2.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i3 := c3.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i4 := cerr1₀.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_const_mul ((1 / 2) * t ^ (-α)),
      ← intervalIntegral.integral_const_mul ((1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2)),
      ← intervalIntegral.integral_const_mul (t ^ (-α) * (K / (1 + K))),
      ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3,
      ← intervalIntegral.integral_add ((i1.add i2).add i3) i4]
  rw [hmain_eq, hsplit, hlin_int, hibpA_int, hibpB_int, hibpC_int, hibpD_int, herr_eq, hulin_eq]
  dsimp only [c, err1₀] at hadd_ibp ⊢
  linarith [hadd_ibp]

private lemma sum9_le_of_abs {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 R : ℝ}
    (h1 : |a1| ≤ b1) (h2 : |a2| ≤ b2) (h3 : |a3| ≤ b3) (h4 : |a4| ≤ b4) (h5 : |a5| ≤ b5)
    (h6 : |a6| ≤ b6) (h7 : |a7| ≤ b7) (h8 : |a8| ≤ b8) (h9 : |a9| ≤ b9)
    (hsum : b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 ≤ R) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ R := by
  have t1 := (le_abs_self a1).trans h1
  have t2 := (le_abs_self a2).trans h2
  have t3 := (le_abs_self a3).trans h3
  have t4 := (le_abs_self a4).trans h4
  have t5 := (le_abs_self a5).trans h5
  have t6 := (le_abs_self a6).trans h6
  have t7 := (le_abs_self a7).trans h7
  have t8 := (le_abs_self a8).trans h8
  have t9 := (le_abs_self a9).trans h9
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, hsum]

private lemma order1_rem_pt {α K t w u u_sub u1 l1 H M σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t) (hw : |w| ≤ t ^ (-α)) (hu_half : |u| ≤ 1 / 2)
    (hσ : 1 ≤ σ) (hH : 0 ≤ H) (hM : 0 ≤ M) (hu_bd : |u| ≤ σ * (H + M))
    (hsub_tri : |u| ≤ M + |u_sub|) (hsub_bd : |u_sub| ≤ σ * H) (hu1_bd : |u1| ≤ σ * (H + M)) :
    let S := H + M
    let c := energyCrossCoeff α K
    (1 / 2) * t ^ (-α) * (aCoeff₁ K u * u1 ^ 3) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1 * l1 ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 ^ 2 * l1) +
      (-t ^ (-α) * aCoeff₁ K u * u1 ^ 3 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1 ^ 2 * l1 +
        w * rvCoeff₁ α K u * u1 ^ 2 -
        t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1 ^ 2 * l1 -
        t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1 * l1 ^ 2 +
        (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u * u1 * l1 -
        c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1) * l1 ^ 2 +
        c * t ^ (-(1 - α)) * w * rvCoeff α K u * l1 +
        c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1) * u1 ^ 2) ≤
      (6 * σ ^ 2 * (S ^ 2 / t) + 21 * σ * t ^ (-α) * S) * (u1 ^ 2 + l1 ^ 2) +
        (2 * σ ^ 2 * (S ^ 2 / t)) * u_sub ^ 2 + (4 * t ^ (-α) * M ^ 3) * |l1| := by
  intro S c
  set Q := u1 ^ 2 + l1 ^ 2
  have ht_pos : 0 < t := by linarith
  have ht_rpow : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have h1t : t ^ (-1 : ℝ) ≤ 1 / t := by rw [Real.rpow_neg_one, one_div]
  have hrpow_le : t ^ (-1 : ℝ) ≤ t ^ (-α) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hS : 0 ≤ S := add_nonneg hH hM
  have hQ1 : u1 ^ 2 ≤ Q := le_add_of_nonneg_right (sq_nonneg _)
  have hQ2 : l1 ^ 2 ≤ Q := le_add_of_nonneg_left (sq_nonneg _)
  rcases param_bounds_AK hα₀ hα₁ hK₀ hK₁ with ⟨hc_pos, hc_le, hKK, hKK2, -, hc1pK, hcKK, -⟩
  rcases pCoeff_bounds hK₀ hK₁ hu_half with ⟨-, hp_m1, hp1, -⟩
  rcases aCoeff_bounds hK₀ hK₁ hu_half with ⟨ha, ha1, -⟩
  rcases bCoeff_bounds hK₀ hK₁ hu_half with ⟨-, hb_m1, -, -⟩
  rcases rCoeff_bounds hα₀ hα₁ hK₀ hK₁ hu_half with ⟨hrv, hrv1, -, hrL1, -⟩
  have h1mu : |1 - u ^ 2| ≤ 1 := by
    have := abs_le.mp hu_half; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1mu2 : |(1 - u ^ 2) ^ 2| ≤ 1 := by
    rw [abs_pow]; exact (pow_le_one₀ (abs_nonneg _) h1mu)
  have hu2_sq : u ^ 2 ≤ σ ^ 2 * S ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hu_bd 2; rwa [sq_abs, mul_pow] at this
  have h_alg : (1 / 2) * t ^ (-α) * (aCoeff₁ K u * u1 ^ 3) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1 * l1 ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 ^ 2 * l1) +
      (-t ^ (-α) * aCoeff₁ K u * u1 ^ 3 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₁ K u * u1 ^ 2 * l1 +
        w * rvCoeff₁ α K u * u1 ^ 2 -
        t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1 ^ 2 * l1 -
        t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1 * l1 ^ 2 +
        (K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u * u1 * l1 -
        c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1) * l1 ^ 2 +
        c * t ^ (-(1 - α)) * w * rvCoeff α K u * l1 +
        c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1) * u1 ^ 2) =
      (-(1 / 2) * t ^ (-α) * aCoeff₁ K u * u1) * u1 ^ 2 +
      ((1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        (-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1) * l1 ^ 2 +
      (w * rvCoeff₁ α K u) * u1 ^ 2 +
      (-t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1) * (u1 * l1) +
      (-t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1) * l1 ^ 2 +
      ((K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u) * (u1 * l1) +
      (-c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1)) * l1 ^ 2 +
      (c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1)) * u1 ^ 2 +
      c * t ^ (-(1 - α)) * w * rvCoeff α K u * l1 := by ring
  rw [h_alg]
  have b1 : |(-(1 / 2) * t ^ (-α) * aCoeff₁ K u * u1) * u1 ^ 2| ≤ 2 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQ1
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg ht_rpow,
      mul_assoc ((1 / 2 : ℝ) * t ^ (-α))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ha1 hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity)).trans_eq (by ring)
  have b2 : |((1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
      (-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u) * u1) * l1 ^ 2| ≤
      3 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQ2
    have hfac : |-4 * u * (1 - u ^ 2) * aCoeff K u + (1 - u ^ 2) ^ 2 * aCoeff₁ K u| ≤ 6 := by
      have ha_bd : |aCoeff K u| ≤ 1 := ha.trans (by linarith [abs_le.mp hu_half])
      have h4u : |-4 * u| ≤ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hu_half]
      have hp1' : |-4 * u * (1 - u ^ 2) * aCoeff K u| ≤ 2 :=
        (abs_mul3 h4u h1mu ha_bd).trans_eq (by norm_num)
      have hp2' : |(1 - u ^ 2) ^ 2 * aCoeff₁ K u| ≤ 4 :=
        (abs_mul2 h1mu2 ha1).trans_eq (by norm_num)
      exact (abs_add_le _ _).trans (by linarith [hp1', hp2'])
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2),
      mul_assoc ((1 / 2 : ℝ) * t ^ (-α) * (K / (1 + K) ^ 2))]
    have hpre := mul_le_mul_of_nonneg_left hKK2 (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ (-α))
    rw [mul_one] at hpre
    exact (mul_le_mul hpre (mul_le_mul hfac hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have b3 : |(w * rvCoeff₁ α K u) * u1 ^ 2| ≤ 4 * σ * t ^ (-α) * S * Q :=
    abs_term_sq ((abs_mul2 hw (hrv1.trans (mul_le_mul_of_nonneg_left hu_bd
      (by norm_num)))).trans_eq (by ring)) hQ1
  have b4 : |(-t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1) * (u1 * l1)| ≤
      σ * t ^ (-α) * S * Q := by
    have hX : |-t ^ (-α) * (K / (1 + K)) * (1 - u ^ 2) ^ 2 * pCoeff₁ K u * u1| ≤
        2 * σ * t ^ (-α) * S := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
        abs_of_nonneg (by positivity : 0 ≤ K / (1 + K)), mul_assoc (t ^ (-α) * (K / (1 + K)) * _)]
      have hpre : t ^ (-α) * (K / (1 + K)) * |(1 - u ^ 2) ^ 2| ≤ t ^ (-α) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hKK h1mu2 (abs_nonneg _) zero_le_one)
          ht_rpow).trans_eq (by ring)
      have hp1_bd : |pCoeff₁ K u| ≤ 2 := hp1.trans (by linarith [abs_le.mp hu_half])
      exact (mul_le_mul hpre (mul_le_mul hp1_bd hu1_bd (abs_nonneg _) (by norm_num))
        (by positivity) ht_rpow).trans_eq (by dsimp only [S]; ring)
    exact (abs_term_mul hX le_rfl).trans_eq (by ring)
  have b5 : |(-t ^ (-α) * (K / (1 + K) ^ 2) * (1 - u ^ 2) ^ 2 * aCoeff₁ K u * u1) * l1 ^ 2| ≤
      4 * σ * t ^ (-α) * S * Q := by
    refine abs_term_sq ?_ hQ2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_rpow,
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2),
      mul_assoc (t ^ (-α) * (K / (1 + K) ^ 2) * _)]
    have hpre : t ^ (-α) * (K / (1 + K) ^ 2) * |(1 - u ^ 2) ^ 2| ≤ t ^ (-α) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hKK2 h1mu2 (abs_nonneg _) zero_le_one)
        ht_rpow).trans_eq (by ring)
    exact (mul_le_mul hpre (mul_le_mul ha1 hu1_bd (abs_nonneg _) (by norm_num))
      (by positivity) ht_rpow).trans_eq (by ring)
  have b6 : |((K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u) * (u1 * l1)| ≤
      3 * σ * t ^ (-α) * S * Q := by
    have hX : |(K / (1 + K) ^ 2) * w * (1 - u ^ 2) ^ 2 * rLCoeff₁ α K u| ≤
        6 * σ * t ^ (-α) * S := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K / (1 + K) ^ 2)]
      have hpre : K / (1 + K) ^ 2 * |w| * |(1 - u ^ 2) ^ 2| ≤ t ^ (-α) :=
        (mul_le_mul (mul_le_mul hKK2 hw (abs_nonneg w) zero_le_one) h1mu2
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul hpre (hrL1.trans (mul_le_mul_of_nonneg_left hu_bd (by norm_num)))
        (abs_nonneg _) ht_rpow).trans_eq (by dsimp [S]; ring)
    exact (abs_term_mul hX le_rfl).trans_eq (by ring)
  have b7 : |(-c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K u - 1)) * l1 ^ 2| ≤
      2 * σ ^ 2 * (S ^ 2 / t) * Q := by
    refine abs_term_sq ?_ hQ2
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      abs_of_nonneg (by positivity : 0 ≤ K / (1 + K))]
    have hc1 : c * t ^ (-1 : ℝ) * (K / (1 + K)) ≤ (1 / 2) * (1 / t) := by
      rw [mul_right_comm]; exact mul_le_mul hcKK h1t (Real.rpow_nonneg ht_pos.le _) (by norm_num)
    exact (mul_le_mul hc1 (hb_m1.trans (mul_le_mul_of_nonneg_left hu2_sq (by norm_num)))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have b8 : |(c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K u - 1)) * u1 ^ 2| ≤
      σ ^ 2 * (S ^ 2 / t) * Q := by
    refine abs_term_sq ?_ hQ1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), abs_of_pos (by linarith : 0 < 1 + K)]
    have hc1 : c * t ^ (-1 : ℝ) * (1 + K) ≤ (1 / 2) * (1 / t) := by
      rw [mul_right_comm]; exact mul_le_mul hc1pK h1t (Real.rpow_nonneg ht_pos.le _) (by norm_num)
    have hp_ub := (mul_le_mul hc1 (hp_m1.trans hu2_sq) (abs_nonneg _) (by positivity)).trans_eq
      (by ring : (1 / 2) * (1 / t) * (σ ^ 2 * S ^ 2) = (1 / 2) * (σ ^ 2 * (S ^ 2 / t)))
    have hnn : 0 ≤ σ ^ 2 * (S ^ 2 / t) := by positivity
    linarith only [hp_ub, hnn]
  have b9 : |c * t ^ (-(1 - α)) * w * rvCoeff α K u * l1| ≤
      2 * σ ^ 2 * (S ^ 2 / t) * (u_sub ^ 2 + l1 ^ 2) + (4 * t ^ (-α) * M ^ 3) * |l1| := by
    have hcwt : |c * t ^ (-(1 - α)) * w| ≤ (1 / 2) * t ^ (-1 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      have hpow : t ^ (-(1 - α)) * t ^ (-α) = t ^ (-1 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have h1 : energyCrossCoeff α K * (t ^ (-(1 - α)) * |w|) ≤
          energyCrossCoeff α K * (t ^ (-(1 - α)) * t ^ (-α)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg ht_pos.le (-(1 - α)))) hc_pos.le
      rw [hpow, ← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg ht_pos.le _))
    have hu_cub : |u| ^ 3 ≤ 4 * M ^ 3 + 4 * |u_sub| ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) hsub_tri 3).trans (by
        have := mul_nonneg (sq_nonneg (M - |u_sub|)) (add_nonneg hM (abs_nonneg u_sub))
        linarith only [this])
    have hrv_bd : |c * t ^ (-(1 - α)) * w * rvCoeff α K u * l1| ≤
        t ^ (-1 : ℝ) * (4 * M ^ 3 * |l1| + 4 * |u_sub| ^ 3 * |l1|) := by
      rw [abs_mul, abs_mul]
      have h1 : |c * t ^ (-(1 - α)) * w| * |rvCoeff α K u| ≤
          t ^ (-1 : ℝ) * (4 * M ^ 3 + 4 * |u_sub| ^ 3) :=
        (mul_le_mul hcwt (hrv.trans (mul_le_mul_of_nonneg_left hu_cub (by norm_num)))
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg l1)).trans_eq (by ring)
    have hm_part : t ^ (-1 : ℝ) * (4 * M ^ 3 * |l1|) ≤ (4 * t ^ (-α) * M ^ 3) * |l1| :=
      (mul_le_mul_of_nonneg_right hrpow_le
        (mul_nonneg (by positivity : 0 ≤ 4 * M ^ 3) (abs_nonneg l1))).trans_eq (by ring)
    have hsub_part : t ^ (-1 : ℝ) * (4 * |u_sub| ^ 3 * |l1|) ≤
        2 * σ ^ 2 * (S ^ 2 / t) * (u_sub ^ 2 + l1 ^ 2) := by
      have hsub_sq : |u_sub| ^ 2 ≤ σ ^ 2 * S ^ 2 := by
        have hS_bd : |u_sub| ≤ σ * S := hsub_bd.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right hM) (by linarith [hσ]))
        have := pow_le_pow_left₀ (abs_nonneg _) hS_bd 2; rwa [mul_pow] at this
      have h_prod : 4 * |u_sub| ^ 3 * |l1| ≤ 2 * (σ ^ 2 * S ^ 2) * (u_sub ^ 2 + l1 ^ 2) := by
        have h1 : |u_sub| ^ 3 * |l1| = |u_sub| ^ 2 * |u_sub * l1| := by rw [abs_mul]; ring
        have h2 := mul_le_mul hsub_sq (abs_mul_le_half_sum_sq u_sub l1) (abs_nonneg _)
          (by positivity)
        rw [← h1] at h2; linarith only [h2]
      exact (mul_le_mul h1t h_prod (by positivity) (by positivity)).trans_eq (by ring)
    linarith only [hrv_bd, hm_part, hsub_part]
  refine sum9_le_of_abs b1 b2 b3 b4 b5 b6 b7 b8 b9 ?_
  have hnn_S2 : 0 ≤ σ ^ 2 * (S ^ 2 / t) * Q := by positivity
  have hnn_S1 : 0 ≤ σ * t ^ (-α) * S * Q := by positivity
  have hcoeff : 0 ≤ 2 * σ ^ 2 * (S ^ 2 / t) := by positivity
  have hl1_bd := mul_le_mul_of_nonneg_left hQ2 hcoeff
  have h1721 : 17 * σ * t ^ (-α) * S * Q ≤ 21 * σ * t ^ (-α) * S * Q := by linarith only [hnn_S1]
  have h56 : 5 * σ ^ 2 * (S ^ 2 / t) * Q ≤ 6 * σ ^ 2 * (S ^ 2 / t) * Q := by linarith only [hnn_S2]
  have h_alg1 : 2 * σ * t ^ (-α) * S * Q + 3 * σ * t ^ (-α) * S * Q + 4 * σ * t ^ (-α) * S * Q +
      σ * t ^ (-α) * S * Q + 4 * σ * t ^ (-α) * S * Q + 3 * σ * t ^ (-α) * S * Q +
      2 * σ ^ 2 * (S ^ 2 / t) * Q + σ ^ 2 * (S ^ 2 / t) * Q +
      (2 * σ ^ 2 * (S ^ 2 / t) * (u_sub ^ 2 + l1 ^ 2) + 4 * t ^ (-α) * M ^ 3 * |l1|) =
      17 * σ * t ^ (-α) * S * Q + 3 * σ ^ 2 * (S ^ 2 / t) * Q +
        (2 * σ ^ 2 * (S ^ 2 / t)) * l1 ^ 2 +
        (2 * σ ^ 2 * (S ^ 2 / t)) * u_sub ^ 2 + (4 * t ^ (-α) * M ^ 3) * |l1| := by ring
  have h_alg2 : 3 * σ ^ 2 * (S ^ 2 / t) * Q + (2 * σ ^ 2 * (S ^ 2 / t)) * Q =
      5 * σ ^ 2 * (S ^ 2 / t) * Q := by ring
  have h_alg3 : 6 * σ ^ 2 * (S ^ 2 / t) * Q + 21 * σ * t ^ (-α) * S * Q =
      (6 * σ ^ 2 * (S ^ 2 / t) + 21 * σ * t ^ (-α) * S) * Q := by ring
  linarith only [hl1_bd, h1721, h56, h_alg1, h_alg2, h_alg3]

/-- First-order weighted energy differential inequality (component of `\eqref{354}`). -/
theorem order1_deriv_bound {wSrc : ℝ → ℝ} {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t) (hw : |wSrc t| ≤ t ^ (-α))
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi)) (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L)
    (hv_half : ∀ x, |v x| ≤ 1 / 2) (hsmall : perturbationH2Norm v L + |periodicMean2Pi v| ≤ 1) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv v x * velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv L x) (deriv (deriv L) x)) +
      (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (1 - v x ^ 2) ^ 2 * deriv L x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x)
          (deriv (deriv v) x) (deriv L x) (deriv (deriv L) x)) -
      (2 * K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (1 - v x ^ 2) * v x * eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) *
          deriv L x ^ 2) -
      (energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) * deriv L x) +
      energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        v x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
          (deriv L x) (deriv (deriv L) x)) ≤
    -(α * (1 - 3 * K) / t) * baseFluidEnergy K v L +
      (200 * (2 * Real.pi) / K) *
        (t ^ (-(1 - α)) + (|periodicMean2Pi v| + perturbationH2Norm v L) ^ 2) / t *
        baseFluidEnergy2 K v L +
      (240 * Real.sqrt (2 * Real.pi) / K) * t ^ (-α) *
        (perturbationH2Norm v L + |periodicMean2Pi v|) * baseFluidEnergy2 K v L +
      (4 * Real.sqrt (2 * Real.pi)) * t ^ (-α) * |periodicMean2Pi v| ^ 3 := by
  set u1 := deriv v; set l1 := deriv L; set c := energyCrossCoeff α K
  set Fv := fun x ↦ eulerVelRhsWith wSrc α K t (v x) (u1 x) (l1 x)
  have ht_pos : 0 < t := by linarith
  have hden : ∀ x, 1 - K * v x ^ 2 ≠ 0 := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  have hv1 : ContDiff ℝ 1 v := hv3.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv3.of_le (by norm_num)
  have hL1 : ContDiff ℝ 1 L := hL3.of_le (by norm_num)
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
  have hσ_ge1 : 1 ≤ σ := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hS_nn : 0 ≤ S := add_nonneg (perturbationH2Norm_nonneg v L) (abs_nonneg _)
  have ht_rpow_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
  have hsplit := order1_split_eq (wSrc := wSrc) (α := α) hK₀ hK₁ ht_pos hv_per hL_per hv3 hL3
    hv_half
  have hcomp := periodicL2Sq_comp_le_energy hK₀ hK₁ v L
  have hul1_bd : |∫ x in (0 : ℝ)..(2 * Real.pi), v x * l1 x| ≤ (4 / K) * E₀ :=
    (abs_integral_mul_deriv_le_l2_mul_l2 hv_per hL_per hv1 hL1).trans
      (l2Norm_mul_le_of_sq_le hcomp.1 hcomp.2.2.1)
  have ht_cross_bd := cross_lin_dt_bound hα₀ hα₁ hK₀ hK₁ ht_pos hul1_bd
  have hwt_bd := wt_fv_int_bound (α := α) (t := t) (S := S) (E₀ := E₀) hK₀ cu' hFv_c cl1'
    (u_mul_fv_bound hα₀ hα₁ hK₀ hK₁ ht1 hw hv_per hL_per hv3 hL3 hv_half) hcomp.2.2.1
    (by positivity)
  have huv : ∀ x, |v x| ≤ σ * S := fun x ↦ by
    have h := abs_le_mean_add_perturbationH2Norm (L := L) hv_per hv1 x
    nlinarith [abs_nonneg (periodicMean2Pi v), perturbationH2Norm_nonneg v L]
  have huv_sub : ∀ x, |v x - periodicMean2Pi v| ≤ σ * H := fun x ↦
    abs_sub_periodicMean2Pi_le_perturbationH2Norm (L := L) hv_per hv1 x
  have hu1_bd : ∀ x, |u1 x| ≤ σ * S := fun x ↦ by
    have h := abs_deriv_vel_le_perturbationH2Norm (L := L) hv_per hv2 x
    nlinarith [abs_nonneg (periodicMean2Pi v)]
  rcases contOn_coeffs (α := α) cu'.continuousOn (fun x _ ↦ hden x) with
    ⟨cp, cp1, -, -, ca1, -, cb, cb1, -, crv, crv1, -, -, crL1, -⟩
  have cp' := continuousOn_univ.mp cp; have cp1' := continuousOn_univ.mp cp1
  have ca1' := continuousOn_univ.mp ca1
  have cb' := continuousOn_univ.mp cb; have cb1' := continuousOn_univ.mp cb1
  have crv' := continuousOn_univ.mp crv; have crv1' := continuousOn_univ.mp crv1
  have crL1' := continuousOn_univ.mp crL1
  have ca' : Continuous (fun x ↦ aCoeff K (v x)) := by
    simp_rw [aCoeff_apply]; exact (continuous_const.fun_mul cu').div (by fun_prop) hden
  have c1mv2 : Continuous (fun x ↦ (1 - v x ^ 2) ^ 2) := by fun_prop
  have hc_t1 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x ^ 3)) :=
    continuous_const.mul (ca1'.mul (cu1'.pow 3))
  have hc_t2 : Continuous (fun x ↦ (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
      ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
        u1 x * l1 x ^ 2)) := by
    have h1 : Continuous (fun x ↦ -4 * v x * (1 - v x ^ 2) * aCoeff K (v x)) :=
      (((cu'.const_mul (-4 : ℝ)).mul (continuous_const.sub (cu'.pow 2))).mul ca')
    have h2 : Continuous (fun x ↦ (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) := c1mv2.mul ca1'
    exact (((h1.add h2).mul cu1').mul (cl1'.pow 2)).const_mul _
  have hc_t3 : Continuous (fun x ↦
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x ^ 2 * l1 x)) :=
    ((cb1'.mul (cu1'.pow 2)).mul cl1').const_mul _
  have hc_e1 : Continuous (fun x ↦ -t ^ (-α) * aCoeff₁ K (v x) * u1 x ^ 3 -
      t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x ^ 2 * l1 x +
      wSrc t * rvCoeff₁ α K (v x) * u1 x ^ 2) :=
    (((ca1'.const_mul (-t ^ (-α))).mul (cu1'.pow 3)).sub
      (((cb1'.const_mul (t ^ (-α) * (K / (1 + K)))).mul (cu1'.pow 2)).mul cl1')).add
      ((crv1'.const_mul (wSrc t)).mul (cu1'.pow 2))
  have hc_e2 : Continuous (fun x ↦
      -t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * u1 x ^ 2 * l1 x -
      t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u1 x * l1 x ^ 2 +
      (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * u1 x * l1 x) :=
    (((((c1mv2.const_mul (-t ^ (-α) * (K / (1 + K)))).mul cp1').mul (cu1'.pow 2)).mul cl1').sub
      ((((c1mv2.const_mul (t ^ (-α) * (K / (1 + K) ^ 2))).mul ca1').mul cu1').mul
        (cl1'.pow 2))).add
      ((((c1mv2.const_mul ((K / (1 + K) ^ 2) * wSrc t)).mul crL1').mul cu1').mul cl1')
  have hc_e3 : Continuous (fun x ↦
      -c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * l1 x ^ 2 +
      c * t ^ (-(1 - α)) * wSrc t * rvCoeff α K (v x) * l1 x +
      c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * u1 x ^ 2) :=
    ((((cb'.sub continuous_const).const_mul (-c * t ^ (-1 : ℝ) * (K / (1 + K)))).mul
      (cl1'.pow 2)).add ((crv'.const_mul (c * t ^ (-(1 - α)) * wSrc t)).mul cl1')).add
      (((cp'.sub continuous_const).const_mul (c * t ^ (-1 : ℝ) * (1 + K))).mul (cu1'.pow 2))
  have hint_c : Continuous (fun x ↦
      (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * u1 x ^ 3) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          u1 x * l1 x ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * u1 x ^ 2 * l1 x) +
      (-t ^ (-α) * aCoeff₁ K (v x) * u1 x ^ 3 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * u1 x ^ 2 * l1 x +
        wSrc t * rvCoeff₁ α K (v x) * u1 x ^ 2 -
        t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * u1 x ^ 2 * l1 x -
        t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * u1 x * l1 x ^ 2 +
        (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * u1 x * l1 x -
        c * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * l1 x ^ 2 +
        c * t ^ (-(1 - α)) * wSrc t * rvCoeff α K (v x) * l1 x +
        c * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * u1 x ^ 2)) :=
    (by
      convert (((hc_t1.fun_add hc_t2).fun_add hc_t3).fun_add
        ((hc_e1.fun_add hc_e2).fun_add hc_e3)) using 2; ring)
  have hrhs_c1 : Continuous (fun x ↦ (6 * σ ^ 2 * (S ^ 2 / t) + 21 * σ * t ^ (-α) * S) *
      (u1 x ^ 2 + l1 x ^ 2)) :=
    ((cu1'.fun_pow 2).fun_add (cl1'.fun_pow 2)).const_mul _
  have hrhs_c2 : Continuous (fun x ↦ (2 * σ ^ 2 * (S ^ 2 / t)) * (v x - periodicMean2Pi v) ^ 2) :=
    ((cu'.fun_sub continuous_const).fun_pow 2).const_mul _
  have hrhs_c3 : Continuous (fun x ↦ (4 * t ^ (-α) * M ^ 3) * |l1 x|) :=
    cl1'.abs.const_mul _
  have hrem_int := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hint_c.intervalIntegrable _ _) (((hrhs_c1.fun_add hrhs_c2).fun_add hrhs_c3).intervalIntegrable
    _ _) fun x _ ↦ by
      have htri : |v x| ≤ M + |v x - periodicMean2Pi v| := by
        have := abs_add_le (v x - periodicMean2Pi v) (periodicMean2Pi v)
        rw [sub_add_cancel] at this; linarith
      exact order1_rem_pt hα₀ hα₁ hK₀ hK₁ ht1 hw (hv_half x) hσ_ge1
        (perturbationH2Norm_nonneg v L) (abs_nonneg _) (huv x) htri (huv_sub x) (hu1_bd x)
  rw [intervalIntegral.integral_add ((hrhs_c1.fun_add hrhs_c2).intervalIntegrable _ _)
      (hrhs_c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (hrhs_c1.intervalIntegrable _ _) (hrhs_c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_add2 (cu1'.fun_pow 2) (cl1'.fun_pow 2),
    ← periodicL2Sq_apply, ← periodicL2Sq_apply] at hrem_int
  have hpoin : ∫ x in (0 : ℝ)..(2 * Real.pi), (v x - periodicMean2Pi v) ^ 2 ≤ periodicL2Sq u1 := by
    have this := poincare_periodic_2pi hv_per hv1
    rw [← periodicMean2Pi_apply] at this
    rw [periodicL2Sq_apply]
    exact this
  have hcomp_u1 : periodicL2Sq u1 ≤ (4 / K) * E₀ := hcomp.1
  have hcomp_l1 : periodicL2Sq l1 ≤ (4 / K) * E₀ := hcomp.2.2.1
  have hM3 : (4 * t ^ (-α) * M ^ 3) * (∫ x in (0 : ℝ)..(2 * Real.pi), |l1 x|) ≤
      (4 * σ) * t ^ (-α) * M ^ 3 + (8 * σ / K) * t ^ (-α) * S * E₀ := by
    have hl1_int := integral_abs_le_sqrt_two_pi_mul_l2 cl1'
    have hnorm_sq : periodicL2Norm l1 ≤ (1 + periodicL2Sq l1) / 2 := by
      have hsq := sq_periodicL2Norm l1
      nlinarith only [hsq, sq_nonneg (1 - periodicL2Norm l1)]
    have hl2_e : periodicL2Norm l1 ≤ 1 / 2 + (2 / K) * E₀ := by
      have h1 := mul_le_mul_of_nonneg_left hcomp_l1 (by positivity : (0 : ℝ) ≤ 1 / 2)
      calc
        periodicL2Norm l1 ≤ 1 / 2 + (1 / 2) * periodicL2Sq l1 := by linarith only [hnorm_sq]
        _ ≤ 1 / 2 + (1 / 2) * ((4 / K) * E₀) := by linarith only [h1]
        _ = 1 / 2 + (2 / K) * E₀ := by ring
    have h1 := mul_le_mul_of_nonneg_left (hl1_int.trans (mul_le_mul_of_nonneg_left hl2_e
      (Real.sqrt_nonneg _))) (by positivity : 0 ≤ 4 * t ^ (-α) * M ^ 3)
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hM_le_S : M ≤ S := le_add_of_nonneg_left (perturbationH2Norm_nonneg v L)
    have hM1 : M ≤ 1 := hM_le_S.trans hsmall
    have hM3_le : M ^ 3 ≤ S := by
      have hM3_le_M : M ^ 3 ≤ M := by nlinarith only [hM_nn, hM1, sq_nonneg M]
      linarith only [hM3_le_M, hM_le_S]
    have h8 := mul_le_mul_of_nonneg_right hM3_le (by positivity : 0 ≤ 8 * σ * t ^ (-α) * E₀ / K)
    have h_alg1 : (4 * t ^ (-α) * M ^ 3) * (σ * (1 / 2 + (2 / K) * E₀)) =
        (2 * σ) * t ^ (-α) * M ^ 3 + M ^ 3 * (8 * σ * t ^ (-α) * E₀ / K) := by ring
    have h_alg2 : S * (8 * σ * t ^ (-α) * E₀ / K) = (8 * σ / K) * t ^ (-α) * S * E₀ := by ring
    have h24 : (2 * σ) * t ^ (-α) * M ^ 3 ≤ (4 * σ) * t ^ (-α) * M ^ 3 := by
      have : 0 ≤ σ * t ^ (-α) * M ^ 3 := by positivity
      linarith only [this]
    linarith only [h1, h8, h_alg1, h_alg2, h24]
  have hsum_sq_bd : periodicL2Sq u1 + periodicL2Sq l1 ≤ (8 / K) * E₀ :=
    (add_le_add hcomp_u1 hcomp_l1).trans_eq (by ring)
  have hp_bd : (2 * σ ^ 2 * (S ^ 2 / t)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
      (v x - periodicMean2Pi v) ^ 2) ≤ (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ :=
    (mul_le_mul_of_nonneg_left (hpoin.trans hcomp_u1) (by positivity)).trans_eq (by ring)
  have hquad_bd : (6 * σ ^ 2 * (S ^ 2 / t) + 21 * σ * t ^ (-α) * S) *
      (periodicL2Sq u1 + periodicL2Sq l1) ≤
      (48 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (168 * σ / K) * t ^ (-α) * S * E₀ :=
    (mul_le_mul_of_nonneg_left hsum_sq_bd (by positivity)).trans_eq (by ring)
  have hσ2 : σ ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
  have hdiv_le : (4 / K) * (t ^ (-(1 - α)) / t) * E₀ + (64 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ ≤
      (200 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) + (M + H) ^ 2) / t * E₀ := by
    have hS2 : (M + H) ^ 2 = S ^ 2 := by dsimp only [S]; ring
    rw [hS2, hσ2]
    have h4 : (4 / K) * (t ^ (-(1 - α)) / t) * E₀ ≤
        (200 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) / t) * E₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [Real.two_le_pi]) hK₀.le) (by positivity))
        hE₀_nn
    have h64 : (64 * (2 * Real.pi) / K) * (S ^ 2 / t) * E₀ ≤
        (200 * (2 * Real.pi) / K) * (S ^ 2 / t) * E₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [Real.two_le_pi]) hK₀.le) (by positivity))
        hE₀_nn
    have h_eq : (200 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) + S ^ 2) / t * E₀ =
        (200 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) / t) * E₀ +
          (200 * (2 * Real.pi) / K) * (S ^ 2 / t) * E₀ := by ring
    linarith only [h4, h64, h_eq]
  have hCb_le : (192 * σ / K) * t ^ (-α) * S * E₀ ≤ (240 * σ / K) * t ^ (-α) * S * E₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [Real.sqrt_nonneg (2 * Real.pi)]) hK₀.le)
      ht_rpow_nn) hS_nn) hE₀_nn
  have h64_eq : (48 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ +
      (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ = (64 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ := by ring
  have h192_eq : (168 * σ / K) * t ^ (-α) * S * E₀ + (16 * σ / K) * t ^ (-α) * S * E₀ +
      (8 * σ / K) * t ^ (-α) * S * E₀ = (192 * σ / K) * t ^ (-α) * S * E₀ := by ring
  dsimp only [u1, l1, c] at hrem_int
  have hrem_bd : ∫ x in (0 : ℝ)..(2 * Real.pi),
      (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * deriv v x ^ 3) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          deriv v x * deriv L x ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x) +
      (-t ^ (-α) * aCoeff₁ K (v x) * deriv v x ^ 3 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x +
        wSrc t * rvCoeff₁ α K (v x) * deriv v x ^ 2 -
        t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x -
        t ^ (-α) * (K / (1 +
          K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) * deriv v x * deriv L x ^ 2 +
        (K / (1 + K) ^ 2) * wSrc t * (1 -
          v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) * deriv v x * deriv L x -
        energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) * deriv L x ^ 2 +
        energyCrossCoeff α K * t ^ (-(1 - α)) * wSrc t * rvCoeff α K (v x) * deriv L x +
        energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) * deriv v x ^ 2) ≤
      ((48 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (168 * σ / K) * t ^ (-α) * S * E₀) +
      (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ +
      ((4 * σ) * t ^ (-α) * M ^ 3 + (8 * σ / K) * t ^ (-α) * S * E₀) :=
    hrem_int.trans (add_le_add (add_le_add hquad_bd hp_bd) hM3)
  have h_reassoc : ((48 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (168 * σ / K) * t ^ (-α) * S * E₀) +
      (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ +
      ((4 * σ) * t ^ (-α) * M ^ 3 + (8 * σ / K) * t ^ (-α) * S * E₀) +
      (4 / K) * (t ^ (-(1 - α)) / t) * E₀ +
      ((8 * σ ^ 2 / K) * (S ^ 2 / t) + (16 * σ / K) * t ^ (-α) * S) * E₀ =
      ((4 / K) * (t ^ (-(1 - α)) / t) * E₀ + ((48 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ +
        (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀ + (8 * σ ^ 2 / K) * (S ^ 2 / t) * E₀)) +
      ((168 * σ / K) * t ^ (-α) * S * E₀ + (16 * σ / K) * t ^ (-α) * S * E₀ +
        (8 * σ / K) * t ^ (-α) * S * E₀) + (4 * σ) * t ^ (-α) * M ^ 3 := by ring
  dsimp only [Fv, E₀, u1, l1,
    c] at ht_cross_bd hwt_bd h_reassoc hdiv_le hCb_le h64_eq h192_eq hrem_bd
  have htot := (add_le_add (add_le_add hrem_bd ht_cross_bd) hwt_bd).trans_eq h_reassoc
  rw [h64_eq, h192_eq] at htot
  have htot2 := htot.trans (add_le_add (add_le_add hdiv_le hCb_le) le_rfl)
  dsimp only [S, M, H, σ] at htot2
  set I_lin := -(α * (1 - 3 * K) / t) * baseFluidEnergy K v L
  set I_rem := ∫ x in (0 : ℝ)..(2 * Real.pi),
      (1 / 2) * t ^ (-α) * (aCoeff₁ K (v x) * deriv v x ^ 3) +
      (1 / 2) * t ^ (-α) * (K / (1 + K) ^ 2) *
        ((-4 * v x * (1 - v x ^ 2) * aCoeff K (v x) + (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x)) *
          deriv v x * deriv L x ^ 2) +
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x) +
      (-t ^ (-α) * aCoeff₁ K (v x) * deriv v x ^ 3 -
        t ^ (-α) * (K / (1 + K)) * bCoeff₁ K (v x) * deriv v x ^ 2 * deriv L x +
        wSrc t * rvCoeff₁ α K (v x) * deriv v x ^ 2 -
        t ^ (-α) * (K / (1 + K)) * (1 - v x ^ 2) ^ 2 * pCoeff₁ K (v x) *
          deriv v x ^ 2 * deriv L x -
        t ^ (-α) * (K / (1 + K) ^ 2) * (1 - v x ^ 2) ^ 2 * aCoeff₁ K (v x) *
          deriv v x * deriv L x ^ 2 +
        (K / (1 + K) ^ 2) * wSrc t * (1 - v x ^ 2) ^ 2 * rLCoeff₁ α K (v x) *
          deriv v x * deriv L x -
        energyCrossCoeff α K * t ^ (-1 : ℝ) * (K / (1 + K)) * (bCoeff K (v x) - 1) *
          deriv L x ^ 2 +
        energyCrossCoeff α K * t ^ (-(1 - α)) * wSrc t * rvCoeff α K (v x) * deriv L x +
        energyCrossCoeff α K * t ^ (-1 : ℝ) * (1 + K) * (pCoeff K (v x) - 1) *
          deriv v x ^ 2)
  set I_vl := ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x
  set I_wt := ∫ x in (0 : ℝ)..(2 * Real.pi),
      (1 - v x ^ 2) * v x * eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) * deriv L x ^ 2
  change I_rem +
      ((-(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I_vl) +
        -energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t) * I_vl) +
      -(2 * K / (1 + K) ^ 2) * I_wt ≤ _ at htot2
  have hfinal := add_le_add_left htot2 I_lin
  have hsplit' :
      ((∫ x in (0 : ℝ)..(2 * Real.pi),
          deriv v x * velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv L x) (deriv (deriv L) x)) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          (1 - v x ^ 2) ^ 2 * deriv L x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x)
            (deriv (deriv v) x) (deriv L x) (deriv (deriv L) x)) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) * deriv L x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          v x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv L x) (deriv (deriv L) x))) =
      I_lin + (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) * I_vl + I_rem :=
    hsplit
  have hgoal_eq :
      (I_rem +
        ((-(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I_vl) +
          -energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t) * I_vl) +
        -(2 * K / (1 + K) ^ 2) * I_wt) + I_lin =
      ((∫ x in (0 : ℝ)..(2 * Real.pi),
          deriv v x * velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv L x) (deriv (deriv L) x)) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          (1 - v x ^ 2) ^ 2 * deriv L x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x)
            (deriv (deriv v) x) (deriv L x) (deriv (deriv L) x)) -
        (2 * K / (1 + K) ^ 2) * I_wt -
        (energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I_vl +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x) * deriv L x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          v x * logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x)
            (deriv L x) (deriv (deriv L) x))) := by
    have h_alg :
        (I_rem +
          ((-(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I_vl) +
            -energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t) * I_vl) +
          -(2 * K / (1 + K) ^ 2) * I_wt) + I_lin =
        (I_lin + (-energyCrossCoeff α K * t ^ (-(1 - α)) * (α * (1 - 3 * K) / t)) * I_vl + I_rem) -
          (2 * K / (1 + K) ^ 2) * I_wt -
          (energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) * I_vl := by ring
    rw [h_alg, ← hsplit']
    ring
  have hrhs_eq :
      ((200 * (2 * Real.pi) / K) *
        (t ^ (-(1 - α)) + (|periodicMean2Pi v| + perturbationH2Norm v L) ^ 2) / t *
        baseFluidEnergy2 K v L +
      (240 * Real.sqrt (2 * Real.pi) / K) * t ^ (-α) *
        (perturbationH2Norm v L + |periodicMean2Pi v|) * baseFluidEnergy2 K v L +
      (4 * Real.sqrt (2 * Real.pi)) * t ^ (-α) * |periodicMean2Pi v| ^ 3) + I_lin =
      I_lin +
      (200 * (2 * Real.pi) / K) *
        (t ^ (-(1 - α)) + (|periodicMean2Pi v| + perturbationH2Norm v L) ^ 2) / t *
        baseFluidEnergy2 K v L +
      (240 * Real.sqrt (2 * Real.pi) / K) * t ^ (-α) *
        (perturbationH2Norm v L + |periodicMean2Pi v|) * baseFluidEnergy2 K v L +
      (4 * Real.sqrt (2 * Real.pi)) * t ^ (-α) * |periodicMean2Pi v| ^ 3 := by ring
  exact hgoal_eq ▸ hfinal.trans_eq hrhs_eq

end Papers.arxiv_2405_03431
