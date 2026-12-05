module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12322.AnisotropicCalculus
public import Papers.arxiv_2411_12322.Defs
public import Papers.arxiv_2411_12322.OptimalParameters

import PaperLib.Analysis.Asymptotics.LogCutoff
import PaperLib.MeasureTheory.Integral.CylindricalSpherical
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sharpness of the General-$k$ and Codimension-One $L^p$ Anisotropic Hardy Constants

This module proves the sharpness (optimality) of the constant
`sharpConstLp k p α = ((k + p * α) / p) ^ p` in the $L^p$ ($p \ge 1$) anisotropic Hardy inequality
for all `1 ≤ k < n`, `0 < k + p * α`, and `0 ≤ β`, together with the codimension-one
specialization `k = n - 1` (`projPrime n`) and `eLpNorm` formulations, corresponding to Section 3
(Theorem 1.2) and Section 5 (Theorem 5.1) of Xia Huang and Dong Ye,
*On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025,
DOI `10.1093/imrn/rnaf110`).

## Proof overview

For any `C > sharpConstLp k p α`, we construct a smooth compactly supported test function
`u ∈ C_c^1(ℝⁿ \ {projSub n k x = 0})` violating the inequality with constant `C`:
1. Choose an explicit small `σ > 0`, set `γ = gamma0Lp k p α + σ < 0` and
   `lam = -β - (n - k) / p - σ < 0`, and consider the unexcised profile
   `v_ε(x) = ‖projSub n k x‖ ^ γ * (‖x‖ ^ 2 + ε ^ 2) ^ (lam / 2) * Real.dyadicCutoff ‖x‖`.
2. Factor the denominator and angular perturbation integrals in cylindrical-spherical coordinates
   via `integral_anisotropic_spherical` and Euler Beta recurrences, and extract the leading
   `-Real.log ε` asymptotics via `lemma_log_cutoff_asymp_rpow_denom`.
3. Bound `‖∇v_ε‖ ^ p` on `Metric.ball 0 1` using `rpow_half_add_sub_le` (uniformly for all
   `p ≥ 1`, including `p = 1`) and uniformly on the annulus `1 ≤ ‖x‖ < 2`, obtaining an explicit
   `ε ∈ (0, 1)` where the weighted gradient integral of `v_ε` is strictly less than `C` times its
   weighted $L^p$ integral.
4. Smoothly excise `v_ε` around `{projSub n k x = 0}` using `excisionCutoff n k δ` and pass
   `δ → 0⁺` by dominated convergence to obtain a genuine `u ∈ C_c^1(anisotropicOpen n k)`.

## Main declarations

* `anisotropic_hardy_lp_general_sharp`, `anisotropic_hardy_lp_general_le_sharpConstLp`,
  `anisotropic_hardy_lp_general_sharp_eLpNorm`.
* `anisotropic_hardy_lp_prime_sharp`, `anisotropic_hardy_lp_prime_le_sharpConstLp`,
  `anisotropic_hardy_lp_prime_sharp_eLpNorm`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Cylindrical-Spherical Product Factorization and Radial Log Asymptotics -/

section SphericalFactorization

/-- Restricting Lebesgue volume to `anisotropicOpen n k` leaves it unchanged for `1 ≤ k ≤ n`. -/
private lemma restrict_anisotropicOpen_eq_self_opt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (anisotropicOpen n k) = volume := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn

/-- Product factorization in cylindrical-spherical coordinates for separable anisotropic weights
`‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖` when `1 ≤ k < n` and `-(k : ℝ) < A`. -/
private lemma integral_anisotropic_prod_factor {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {A B : ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g) (hA : -(k : ℝ) < A)
    (hR_int : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + A + B) * g r) (Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖ =
        TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
          ((1 / 2) * Real.betaIntegral (((k : ℝ) + A) / 2) (((n : ℝ) - k) / 2)) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + A + B) * g r := by
  have hn1 : 1 ≤ n := lt_of_le_of_lt hk1 hkn |>.le
  have hnk1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  let f : ℝ → ℝ → ℝ := fun s r ↦ s ^ A * r ^ B * g r
  have hf_meas : Measurable (Function.uncurry f) :=
    ((measurable_fst.pow_const A).mul (measurable_snd.pow_const B)).mul
      (hg_meas.comp measurable_snd)
  let R : ℝ → ℝ := fun r ↦ r ^ ((n : ℝ) - 1 + A + B) * g r
  let Φ : ℝ → ℝ := fun φ ↦
    Real.sin φ ^ ((k : ℝ) - 1 + A) * Real.cos φ ^ ((n - k - 1 : ℕ) : ℝ)
  have hΦ_int : IntegrableOn Φ (Ioo 0 (Real.pi / 2)) := by
    rw [Real.integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff]
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (n - k - 1)]⟩
  have hprod_eq : ∀ q : ℝ × ℝ, q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) →
      q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
          f (q.1 * Real.sin q.2) q.1 = R q.1 * Φ q.2 := fun q hq ↦ by
    have hr : 0 < q.1 := hq.1
    have hsin : 0 < Real.sin q.2 :=
      Real.sin_pos_of_pos_of_lt_pi hq.2.1 (by linarith [Real.pi_pos, hq.2.2])
    have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    dsimp only [f, R, Φ]
    rw [Real.mul_rpow hr.le hsin.le,
      ← Real.rpow_natCast q.1 (n - 1), hcast_n,
      ← Real.rpow_natCast (Real.sin q.2) (k - 1), hcast_k,
      ← Real.rpow_natCast (Real.cos q.2) (n - k - 1)]
    have hr_comb : q.1 ^ ((n : ℝ) - 1) * q.1 ^ A * q.1 ^ B =
        q.1 ^ ((n : ℝ) - 1 + A + B) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    have hs_comb : Real.sin q.2 ^ ((k : ℝ) - 1) * Real.sin q.2 ^ A =
        Real.sin q.2 ^ ((k : ℝ) - 1 + A) := by
      rw [← Real.rpow_add hsin]
    calc q.1 ^ ((n : ℝ) - 1) * Real.sin q.2 ^ ((k : ℝ) - 1) *
            Real.cos q.2 ^ ((n - k - 1 : ℕ) : ℝ) * (q.1 ^ A * Real.sin q.2 ^ A * q.1 ^ B * g q.1)
        = (q.1 ^ ((n : ℝ) - 1) * q.1 ^ A * q.1 ^ B * g q.1) *
            ((Real.sin q.2 ^ ((k : ℝ) - 1) * Real.sin q.2 ^ A) *
              Real.cos q.2 ^ ((n - k - 1 : ℕ) : ℝ)) := by ring
      _ = (q.1 ^ ((n : ℝ) - 1 + A + B) * g q.1) *
            (Real.sin q.2 ^ ((k : ℝ) - 1 + A) * Real.cos q.2 ^ ((n - k - 1 : ℕ) : ℝ)) := by
          rw [hr_comb, hs_comb]
  have hprod_int : IntegrableOn (fun q : ℝ × ℝ ↦ R q.1 * Φ q.2)
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hR_int.mul_prod hΦ_int
  have hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
        f (q.1 * Real.sin q.2) q.1) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) :=
    hprod_int.congr_fun (fun q hq ↦ (hprod_eq q hq).symm)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  refine ⟨(integrable_anisotropic_spherical_iff hk1 hkn hf_meas).mpr hf_int, ?_⟩
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖) =
      fun x ↦ f ‖projSub n k x‖ ‖x‖ from rfl,
    integral_anisotropic_spherical hk1 hkn hf_meas hf_int]
  have hiter :
      ∫ r in Ioi (0 : ℝ), ∫ φ in Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (n - 1) * Real.sin φ ^ (k - 1) * Real.cos φ ^ (n - k - 1) *
          f (r * Real.sin φ) r =
        (∫ r in Ioi (0 : ℝ), R r) * ∫ φ in Ioo (0 : ℝ) (Real.pi / 2), Φ φ := by
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ∫ φ in Ioo (0 : ℝ) (Real.pi / 2),
          r ^ (n - 1) * Real.sin φ ^ (k - 1) * Real.cos φ ^ (n - k - 1) *
            f (r * Real.sin φ) r =
          R r * ∫ φ in Ioo (0 : ℝ) (Real.pi / 2), Φ φ := fun r hr ↦ by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ hprod_eq (r, φ) ⟨hr, hφ⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  have hbeta : ∫ φ in Ioo (0 : ℝ) (Real.pi / 2), Φ φ =
      (1 / 2) * Real.betaIntegral (((k : ℝ) + A) / 2) (((n : ℝ) - k) / 2) := by
    dsimp only [Φ]
    rw [Real.integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two]
    congr 2
    · ring
    · have hsub1 : ((n - k - 1 : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hnk1, Nat.cast_one, sub_add_cancel]
      rw [hsub1, Nat.cast_sub hkn.le]
  rw [hiter, hbeta]
  ring

/-- Integrability and uniform `-Real.log ε + O(1)` asymptotic for the radial cutoff integral
`∫ r in Ioi 0, r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ p` when `1 ≤ p`, `-1 < b`,
and `2 * a + b = -1`. -/
private lemma radial_log_cutoff_integrable_and_asymp {p a b : ℝ} (hp : 1 ≤ p) (hb : -1 < b)
    (hab : 2 * a + b = -1) :
    (∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun r : ℝ ↦ r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ p) (Ioi 0)) ∧
    ∃ K > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      |(∫ r in Ioi (0 : ℝ), r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ p) +
          Real.log ε| ≤ K := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  constructor
  · intro ε hε
    rw [show Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 from (Ioc_union_Ioi_eq_Ioi zero_le_two).symm]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · have hrb : IntegrableOn (fun r : ℝ ↦ r ^ b) (Icc 0 2) := by
        have hiv : IntervalIntegrable (fun r : ℝ ↦ r ^ b) volume 0 2 :=
          intervalIntegral.intervalIntegrable_rpow' hb
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two).mp hiv).congr_set_ae
          Ioc_ae_eq_Icc.symm
      have hcont : ContinuousOn (fun r : ℝ ↦ (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ p)
          (Icc 0 2) := by
        have h1 : ContinuousOn (fun r : ℝ ↦ (r ^ 2 + ε ^ 2) ^ a) (Icc 0 2) :=
          ((continuousOn_id.pow 2).add continuousOn_const).rpow_const fun r _ ↦
            Or.inl (by positivity : r ^ 2 + ε ^ 2 ≠ 0)
        have h2 : ContinuousOn (fun r : ℝ ↦ Real.dyadicCutoff r ^ p) (Icc 0 2) :=
          (Real.continuous_dyadicCutoff.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
        exact h1.mul h2
      exact ((hrb.mul_continuousOn hcont isCompact_Icc).congr_fun
        (fun r _ ↦ by ring) measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · refine (integrableOn_zero (s := Ioi (2 : ℝ))).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hr2 : 2 ≤ r := le_of_lt hr
      rw [Real.dyadicCutoff_eq_zero_of_le hr2, Real.zero_rpow hp0.ne', mul_zero]
  · let ζ : ℝ → ℝ := fun r ↦ Real.dyadicCutoff |r| ^ p
    have hζ_cont : Continuous ζ :=
      (Real.continuous_dyadicCutoff.comp continuous_abs).rpow_const fun _ ↦ Or.inr hp0.le
    have hζ_supp : HasCompactSupport ζ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
        fun r hr ↦ ?_
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have habs : 2 ≤ |r| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hr (by
        dsimp only [ζ]
        rw [Real.dyadicCutoff_eq_zero_of_le habs, Real.zero_rpow hp0.ne'])
    have hζ_one : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = 1 := fun t ht ↦ by
      dsimp only [ζ]
      rw [abs_of_nonneg ht.1, Real.dyadicCutoff_eq_one_of_le ht.2, Real.one_rpow]
    obtain ⟨K, hK_pos, hK⟩ := lemma_log_cutoff_asymp_rpow_denom hb hab hζ_cont hζ_supp hζ_one
    refine ⟨K, hK_pos, fun ε hε ↦ ?_⟩
    have hε_pos : 0 < ε := hε.1
    have hsubst :
        ∫ r in Ioi (0 : ℝ), r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ p =
          ∫ t in Ioi (0 : ℝ), (t ^ 2 + 1) ^ a * t ^ b * ζ (ε * t) := by
      have hchg := integral_comp_mul_left_Ioi'
        (fun r : ℝ ↦ r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ p) 0 hε_pos
      simp only [mul_zero, smul_eq_mul] at hchg
      rw [← hchg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      have hεt_pos : 0 < ε * t := mul_pos hε_pos ht_pos
      dsimp only [ζ]
      rw [abs_of_pos hεt_pos, Real.mul_rpow hε_pos.le ht_pos.le]
      have hfac : (ε * t) ^ 2 + ε ^ 2 = ε ^ 2 * (t ^ 2 + 1) := by ring
      rw [hfac, Real.mul_rpow (sq_nonneg ε) (by positivity : 0 ≤ t ^ 2 + 1),
        show ε ^ 2 = ε ^ (2 : ℝ) from (Real.rpow_two ε).symm, ← Real.rpow_mul hε_pos.le]
      have hε_cancel : ε * (ε ^ b * ε ^ (2 * a)) = 1 := by
        calc ε * (ε ^ b * ε ^ (2 * a))
            = ε ^ (1 : ℝ) * ε ^ (b + 2 * a) := by rw [Real.rpow_one, Real.rpow_add hε_pos]
          _ = ε ^ (1 + (b + 2 * a)) := (Real.rpow_add hε_pos _ _).symm
          _ = 1 := by rw [show (1 : ℝ) + (b + 2 * a) = 0 by linarith, Real.rpow_zero]
      calc ε * (ε ^ b * t ^ b * (ε ^ (2 * a) * (t ^ 2 + 1) ^ a) * Real.dyadicCutoff (ε * t) ^ p)
          = (ε * (ε ^ b * ε ^ (2 * a))) *
              ((t ^ 2 + 1) ^ a * t ^ b * Real.dyadicCutoff (ε * t) ^ p) := by ring
        _ = (t ^ 2 + 1) ^ a * t ^ b * Real.dyadicCutoff (ε * t) ^ p := by rw [hε_cancel, one_mul]
    rw [hsubst]
    exact hK ε hε

end SphericalFactorization

/-! ### 2. Unexcised Test Profile, Gradient Bounds, and Smooth Excision Limit -/

section TestProfile

/-- Unexcised anisotropic test profile
`v(x) = ‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖`. -/
private def lpTestProfile (n k : ℕ) (γ lam ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖

/-- `lpTestProfile n k γ lam ε` is `C¹` on `anisotropicOpen n k` for `0 < ε`. -/
private lemma contDiffOn_lpTestProfile {n k : ℕ} {γ lam ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (lpTestProfile n k γ lam ε) (anisotropicOpen n k) := by
  have h1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ γ)
      (anisotropicOpen n k) :=
    contDiffOn_norm_projSub_rpow n k γ
  have h2 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ regNorm n ε x ^ lam)
      (anisotropicOpen n k) :=
    (contDiff_regNorm_rpow hε lam).contDiffOn
  have h3 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.dyadicCutoff ‖x‖)
      (anisotropicOpen n k) :=
    (Real.contDiff_dyadicCutoff (n := (1 : ℕ∞))).comp_contDiffOn
      (contDiffOn_id.norm ℝ fun _ hx ↦ ne_zero_of_mem_anisotropicOpen hx)
  exact (h1.mul h2).mul h3

/-- Exact gradient of `lpTestProfile n k γ lam ε` at every `x ∈ anisotropicOpen n k`. -/
private lemma hasGradientAt_lpTestProfile {n k : ℕ} {γ lam ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    HasGradientAt (lpTestProfile n k γ lam ε)
      ((γ * ‖projSub n k x‖ ^ (γ - 2) * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖) •
          projSub n k x +
        (‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam *
            (lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
              deriv Real.dyadicCutoff ‖x‖ / ‖x‖)) • x) x := by
  have hx_ne : x ≠ 0 := ne_zero_of_mem_anisotropicOpen hx
  have hg1 := hasGradientAt_norm_projSub_rpow (n := n) (k := k) (a := γ) hx
  have hg2 := hasGradientAt_regNorm_rpow (n := n) hε lam x
  have hg3 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.dyadicCutoff ‖y‖)
      ((deriv Real.dyadicCutoff ‖x‖ / ‖x‖) • x) x := by
    have hnorm1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ((‖x‖⁻¹) • x) x := by
      have h := hasGradientAt_norm_rpow (b := 1) hx_ne
      simpa only [Real.rpow_one, one_mul, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one] using h
    have hd : HasDerivAt Real.dyadicCutoff (deriv Real.dyadicCutoff ‖x‖) ‖x‖ :=
      ((Real.contDiff_dyadicCutoff (n := 1)).differentiable one_ne_zero ‖x‖).hasDerivAt
    have hcomp := hd.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) hnorm1
    simpa only [Function.comp_def, smul_smul, div_eq_mul_inv] using hcomp
  rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 hg3 ⊢
  refine ((hg1.mul hg2).mul hg3).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- Exact squared gradient norm of `lpTestProfile n k γ lam ε` inside the unit ball `‖x‖ < 1`. -/
private lemma norm_gradient_lpTestProfile_sq_ball {n k : ℕ} {γ lam ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) (hx1 : ‖x‖ < 1) :
    ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ 2 =
      ‖projSub n k x‖ ^ (2 * γ - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ lam *
        (γ ^ 2 + lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
          2 * γ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hden : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hgrad := (hasGradientAt_lpTestProfile (k := k) (γ := γ) (lam := lam) hε hx).gradient
  rw [Real.dyadicCutoff_eq_one_of_le hx1.le, Real.deriv_dyadicCutoff_eq_zero_of_le_one hx1.le,
    mul_one, mul_one, zero_div, add_zero] at hgrad
  rw [hgrad, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_projSub_self, mul_pow, mul_pow,
    sq_abs, sq_abs]
  have hreg_sq : (regNorm n ε x ^ lam) ^ 2 = (‖x‖ ^ 2 + ε ^ 2) ^ lam := by
    rw [regNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hden.le,
      ← Real.rpow_two, ← Real.rpow_mul hden.le]
    congr 1; ring
  have hs1 : (‖projSub n k x‖ ^ (γ - 2)) ^ 2 * ‖projSub n k x‖ ^ 2 =
      ‖projSub n k x‖ ^ (2 * γ - 2) := by
    rw [← Real.rpow_two (‖projSub n k x‖ ^ (γ - 2)), ← Real.rpow_mul hs.le,
      ← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
    congr 1; ring
  have hs2 : ‖projSub n k x‖ ^ (γ - 2) * ‖projSub n k x‖ ^ γ * ‖projSub n k x‖ ^ 2 =
      ‖projSub n k x‖ ^ (2 * γ - 2) * ‖projSub n k x‖ ^ 2 := by
    rw [← Real.rpow_add hs]
    congr 2; ring
  have hs3 : (‖projSub n k x‖ ^ γ) ^ 2 = ‖projSub n k x‖ ^ (2 * γ - 2) * ‖projSub n k x‖ ^ 2 := by
    rw [← Real.rpow_two (‖projSub n k x‖ ^ γ), ← Real.rpow_mul hs.le,
      ← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
    congr 1; ring
  calc (γ * ‖projSub n k x‖ ^ (γ - 2) * regNorm n ε x ^ lam) ^ 2 * ‖projSub n k x‖ ^ 2 +
        2 * ((γ * ‖projSub n k x‖ ^ (γ - 2) * regNorm n ε x ^ lam) *
          ((‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam * (lam / (‖x‖ ^ 2 + ε ^ 2))) *
            ‖projSub n k x‖ ^ 2)) +
        (‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam * (lam / (‖x‖ ^ 2 + ε ^ 2))) ^ 2 * ‖x‖ ^ 2
      = γ ^ 2 * ((‖projSub n k x‖ ^ (γ - 2)) ^ 2 * ‖projSub n k x‖ ^ 2) *
            (regNorm n ε x ^ lam) ^ 2 +
          2 * γ * lam * (‖projSub n k x‖ ^ (γ - 2) * ‖projSub n k x‖ ^ γ * ‖projSub n k x‖ ^ 2) *
            (regNorm n ε x ^ lam) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) +
          lam ^ 2 * (‖projSub n k x‖ ^ γ) ^ 2 * (regNorm n ε x ^ lam) ^ 2 * ‖x‖ ^ 2 /
            (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by simp only [mul_pow, div_pow]; ring
    _ = ‖projSub n k x‖ ^ (2 * γ - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ lam *
          (γ ^ 2 + lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
            2 * γ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
        rw [hs1, hs2, hs3, hreg_sq]; ring

/-- Vanishing of `gradient (lpTestProfile n k γ lam ε) x` on
`{x ∈ anisotropicOpen n k | 2 ≤ ‖x‖}`. -/
private lemma gradient_lpTestProfile_eq_zero_of_two_le {n k : ℕ} {γ lam ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) (hx2 : 2 ≤ ‖x‖) :
    gradient (lpTestProfile n k γ lam ε) x = 0 := by
  rw [(hasGradientAt_lpTestProfile (k := k) (γ := γ) (lam := lam) hε hx).gradient,
    Real.dyadicCutoff_eq_zero_of_le hx2, Real.deriv_dyadicCutoff_eq_zero_of_two_le hx2]
  simp

/-- Uniform gradient norm bound for `lpTestProfile n k γ lam ε` on the annulus `1 ≤ ‖x‖ < 2`,
independent of `ε ∈ (0, 1)`. -/
private lemma norm_gradient_lpTestProfile_annulus_le {n k : ℕ} {γ lam ε M_cut : ℝ}
    (hε : 0 < ε) (hlam : lam ≤ 0) (hM_cut : ∀ r : ℝ, |deriv Real.dyadicCutoff r| ≤ M_cut)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k)
    (hx1 : 1 ≤ ‖x‖) (hx2 : ‖x‖ < 2) :
    ‖gradient (lpTestProfile n k γ lam ε) x‖ ≤
      (|γ| + 4 * (|lam| + M_cut)) * ‖projSub n k x‖ ^ (γ - 1) := by
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hM0 : 0 ≤ M_cut := le_trans (abs_nonneg _) (hM_cut 0)
  have hreg_ge : (1 : ℝ) ≤ regNorm n ε x := le_trans hx1 (norm_le_regNorm n ε x)
  have hreg_le : regNorm n ε x ^ lam ≤ 1 := by
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hreg_ge hlam
    simpa only [Real.one_rpow] using h
  have hreg_nn : 0 ≤ regNorm n ε x ^ lam := Real.rpow_nonneg (regNorm_pos hε x).le lam
  have hden_ge : (1 : ℝ) ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hden_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := lt_of_lt_of_le zero_lt_one hden_ge
  rw [(hasGradientAt_lpTestProfile (k := k) (γ := γ) (lam := lam) hε hx).gradient]
  set c₁ := γ * ‖projSub n k x‖ ^ (γ - 2) * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖
  set c₂ := ‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam *
    (lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ + deriv Real.dyadicCutoff ‖x‖ / ‖x‖)
  have htri : ‖c₁ • projSub n k x + c₂ • x‖ ≤ |c₁| * ‖projSub n k x‖ + |c₂| * ‖x‖ := by
    calc ‖c₁ • projSub n k x + c₂ • x‖
        ≤ ‖c₁ • projSub n k x‖ + ‖c₂ • x‖ := norm_add_le _ _
      _ = |c₁| * ‖projSub n k x‖ + |c₂| * ‖x‖ := by simp only [norm_smul, Real.norm_eq_abs]
  have hc₁_bd : |c₁| * ‖projSub n k x‖ ≤ |γ| * ‖projSub n k x‖ ^ (γ - 1) := by
    dsimp only [c₁]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_nonneg hreg_nn,
      abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
    have hpow : ‖projSub n k x‖ ^ (γ - 2) * ‖projSub n k x‖ = ‖projSub n k x‖ ^ (γ - 1) := by
      rw [← Real.rpow_add_one hs.ne']; congr 1; ring
    have hprod_le : regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖ ≤ 1 := by
      calc regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖
          ≤ 1 * 1 := mul_le_mul hreg_le (Real.dyadicCutoff_le_one _)
            (Real.dyadicCutoff_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |γ| * ‖projSub n k x‖ ^ (γ - 2) * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖ *
            ‖projSub n k x‖
        = |γ| * (‖projSub n k x‖ ^ (γ - 2) * ‖projSub n k x‖) *
            (regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖) := by ring
      _ = |γ| * ‖projSub n k x‖ ^ (γ - 1) * (regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖) := by
            rw [hpow]
      _ ≤ |γ| * ‖projSub n k x‖ ^ (γ - 1) * 1 :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = |γ| * ‖projSub n k x‖ ^ (γ - 1) := mul_one _
  have hc₂_bd : |c₂| * ‖x‖ ≤ 4 * (|lam| + M_cut) * ‖projSub n k x‖ ^ (γ - 1) := by
    dsimp only [c₂]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_nonneg hreg_nn]
    have hbr : |lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
        deriv Real.dyadicCutoff ‖x‖ / ‖x‖| ≤ |lam| + M_cut := by
      have h1 : |lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖| ≤ |lam| := by
        rw [abs_mul, abs_div, abs_of_pos hden_pos, abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
        calc |lam| / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖
            ≤ |lam| / 1 * 1 := mul_le_mul
              (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge)
              (Real.dyadicCutoff_le_one _) (Real.dyadicCutoff_nonneg _) (by positivity)
          _ = |lam| := by ring
      have h2 : |deriv Real.dyadicCutoff ‖x‖ / ‖x‖| ≤ M_cut := by
        rw [abs_div, abs_of_pos hr]
        calc |deriv Real.dyadicCutoff ‖x‖| / ‖x‖
            ≤ M_cut / 1 := div_le_div₀ hM0 (hM_cut _) zero_lt_one hx1
          _ = M_cut := div_one _
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hs_split : ‖projSub n k x‖ ^ γ = ‖projSub n k x‖ ^ (γ - 1) * ‖projSub n k x‖ := by
      rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
    have hsr : ‖projSub n k x‖ * ‖x‖ ≤ 4 := by
      have hs2 : ‖projSub n k x‖ ≤ 2 := (norm_projSub_le n k x).trans hx2.le
      nlinarith [norm_nonneg (projSub n k x), norm_nonneg x]
    calc ‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam *
            |lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
              deriv Real.dyadicCutoff ‖x‖ / ‖x‖| * ‖x‖
        ≤ ‖projSub n k x‖ ^ γ * 1 * (|lam| + M_cut) * ‖x‖ := by
            have hinner : regNorm n ε x ^ lam *
                |lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
                  deriv Real.dyadicCutoff ‖x‖ / ‖x‖| ≤ 1 * (|lam| + M_cut) :=
              mul_le_mul hreg_le hbr (abs_nonneg _) zero_le_one
            have h1 := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hs.le γ)
            have h2 := mul_le_mul_of_nonneg_right h1 hr.le
            linarith
      _ = (|lam| + M_cut) * ‖projSub n k x‖ ^ (γ - 1) * (‖projSub n k x‖ * ‖x‖) := by
            rw [hs_split]; ring
      _ ≤ (|lam| + M_cut) * ‖projSub n k x‖ ^ (γ - 1) * 4 :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
      _ = 4 * (|lam| + M_cut) * ‖projSub n k x‖ ^ (γ - 1) := by ring
  linarith

/-- Elementary `L^p` triangle bound `‖a + b‖ ^ p ≤ 2 ^ p * (‖a‖ ^ p + ‖b‖ ^ p)` for `0 ≤ p`. -/
private lemma norm_add_rpow_le_opt {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 ≤ p)
    (a b : E) : ‖a + b‖ ^ p ≤ (2 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have h1 : ‖a + b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ max ‖a‖ ‖b‖ + max ‖a‖ ‖b‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖a‖ ‖b‖ := by ring
  calc ‖a + b‖ ^ p ≤ (2 * max ‖a‖ ‖b‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp
    _ = (2 : ℝ) ^ p * (max ‖a‖ ‖b‖) ^ p :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total ‖a‖ ‖b‖ with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg a) p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg b) p]

/-- Smooth excision limit (`δ → 0⁺`) for `u_δ = lpTestProfile n k γ lam ε * excisionCutoff n k δ`:
each `u_δ` belongs to `C_c^1(anisotropicOpen n k)`, and both the weighted $L^p$ and weighted
gradient energies converge to those of `lpTestProfile n k γ lam ε`. -/
private lemma lpTestProfile_excision_tendsto {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β γ lam ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |lpTestProfile n k γ lam ε x| ^ p))
    (hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
        ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p)) :
    let v := lpTestProfile n k γ lam ε
    (∀ δ : ℝ, 0 < δ →
      ContDiff ℝ 1 (fun x ↦ v x * excisionCutoff n k δ x) ∧
      HasCompactSupport (fun x ↦ v x * excisionCutoff n k δ x) ∧
      tsupport (fun x ↦ v x * excisionCutoff n k δ x) ⊆ anisotropicOpen n k) ∧
    Tendsto (fun δ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x * excisionCutoff n k δ x| ^ p)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p)) ∧
    Tendsto (fun δ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
          ‖gradient (fun y ↦ v y * excisionCutoff n k δ y) x‖ ^ p)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set v : EuclideanSpace ℝ (Fin n) → ℝ := lpTestProfile n k γ lam ε
  have hv_cd : ContDiffOn ℝ 1 v (anisotropicOpen n k) := contDiffOn_lpTestProfile hε
  have hΩ : IsOpen (anisotropicOpen n k) := isOpen_anisotropicOpen n k
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ anisotropicOpen n k := by
    rw [ae_iff]
    simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn.le
  have hreg : ∀ δ : ℝ, 0 < δ →
      ContDiff ℝ 1 (fun x ↦ v x * excisionCutoff n k δ x) ∧
      HasCompactSupport (fun x ↦ v x * excisionCutoff n k δ x) ∧
      tsupport (fun x ↦ v x * excisionCutoff n k δ x) ⊆ anisotropicOpen n k := by
    intro δ hδ
    have hsub := tsupport_mul_excisionCutoff_subset_anisotropicOpen (k := k) hδ v
    have hcd : ContDiff ℝ 1 (fun x ↦ v x * excisionCutoff n k δ x) := by
      refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      by_cases hx : x ∈ anisotropicOpen n k
      · exact (hv_cd.contDiffAt (hΩ.mem_nhds hx)).mul
          ((contDiff_excisionCutoff (m := 1) hδ).contDiffAt)
      · have h0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub h)
        exact contDiffAt_const.congr_of_eventuallyEq h0
    have hsupp : HasCompactSupport (fun x ↦ v x * excisionCutoff n k δ x) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      have hge : 2 ≤ ‖x‖ := le_of_lt (not_le.mp hgt)
      exact hx (by
        dsimp only [v, lpTestProfile]
        rw [Real.dyadicCutoff_eq_zero_of_le hge, mul_zero, zero_mul])
    exact ⟨hcd, hsupp, hsub⟩
  refine ⟨hreg, ?_, ?_⟩
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p) ?_ ?_ hint_u ?_
    · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
      have hcont := (hreg δ hδ).1.continuous
      exact ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const _).mul
        (continuous_norm.measurable.pow_const _)).mul
        (hcont.abs.measurable.pow_const _)).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun δ _ ↦ Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [abs_mul, abs_of_nonneg (excisionCutoff_nonneg n k δ x)]
      exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (excisionCutoff_nonneg n k δ x))
        (mul_le_of_le_one_right (abs_nonneg _) (excisionCutoff_le_one n k δ x)) hp0.le
    · filter_upwards [hae] with x hx
      have hpos : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
      have hcut : Tendsto (fun δ : ℝ ↦ excisionCutoff n k δ x) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ
        exact (excisionCutoff_eq_one_of_le hδ.1 (by linarith [hδ.2])).symm
      have h1 := ((tendsto_const_nhds (x := v x)).mul hcut).abs.rpow_const (p := p) (Or.inr hp0.le)
      simpa only [mul_one] using tendsto_const_nhds.mul h1
  · obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
    let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (2 : ℝ) ^ p * (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) +
        (2 : ℝ) ^ p * (2 * M) ^ p *
          (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p)
    have hdom_int : Integrable dom := (hint_g.const_mul _).add (hint_u.const_mul _)
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
      have hcd := (hreg δ hδ).1
      exact ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const _).mul
        (continuous_norm.measurable.pow_const _)).mul
        ((hcd.continuous_gradient one_ne_zero).norm.measurable.pow_const _)).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
      filter_upwards [hae] with x hx
      have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
      have hcd_cut : ContDiff ℝ 1 (excisionCutoff n k δ) := contDiff_excisionCutoff (m := 1) hδ
      have hgrad_prod : gradient (fun y ↦ v y * excisionCutoff n k δ y) x =
          excisionCutoff n k δ x • gradient v x + v x • gradient (excisionCutoff n k δ) x := by
        have hg1 := ((hv_cd.differentiableOn one_ne_zero).differentiableAt
          (hΩ.mem_nhds hx)).hasGradientAt
        have hg2 := (hcd_cut.differentiable one_ne_zero x).hasGradientAt
        rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2
        apply HasGradientAt.gradient
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (hg1.mul hg2).congr_fderiv ?_
        ext w
        simp only [add_apply, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (norm_nonneg _) _)), hgrad_prod]
      have htri := norm_add_rpow_le_opt hp0.le
        (excisionCutoff n k δ x • gradient v x) (v x • gradient (excisionCutoff n k δ) x)
      have hterm1 : ‖excisionCutoff n k δ x • gradient v x‖ ^ p ≤ ‖gradient v x‖ ^ p := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (excisionCutoff_nonneg n k δ x)]
        exact Real.rpow_le_rpow (mul_nonneg (excisionCutoff_nonneg n k δ x) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (excisionCutoff_le_one n k δ x)) hp0.le
      have hterm2 : ‖projSub n k x‖ ^ (p * (α + 1)) *
            ‖v x • gradient (excisionCutoff n k δ) x‖ ^ p ≤
          (2 * M) ^ p * (‖projSub n k x‖ ^ (p * α) * |v x| ^ p) := by
        have hsplit : ‖projSub n k x‖ ^ (p * (α + 1)) =
            ‖projSub n k x‖ ^ (p * α) * ‖projSub n k x‖ ^ p := by
          rw [← Real.rpow_add hs]; congr 1; ring
        rw [hsplit, mul_assoc, norm_smul, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        have hcol : ‖projSub n k x‖ * ‖gradient (excisionCutoff n k δ) x‖ ≤ 2 * M :=
          (norm_projSub_mul_norm_gradient_excisionCutoff_le hδ x).trans
            (mul_le_mul_of_nonneg_left (hM _) (by norm_num))
        have hcol_p : ‖projSub n k x‖ ^ p * ‖gradient (excisionCutoff n k δ) x‖ ^ p ≤
            (2 * M) ^ p := by
          rw [← Real.mul_rpow hs.le (norm_nonneg _)]
          exact Real.rpow_le_rpow (mul_nonneg hs.le (norm_nonneg _)) hcol hp0.le
        calc ‖projSub n k x‖ ^ (p * α) *
              (‖projSub n k x‖ ^ p * (|v x| ^ p * ‖gradient (excisionCutoff n k δ) x‖ ^ p))
            = (‖projSub n k x‖ ^ p * ‖gradient (excisionCutoff n k δ) x‖ ^ p) *
                (‖projSub n k x‖ ^ (p * α) * |v x| ^ p) := by ring
          _ ≤ (2 * M) ^ p * (‖projSub n k x‖ ^ (p * α) * |v x| ^ p) :=
              mul_le_mul_of_nonneg_right hcol_p
                (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (abs_nonneg _) _))
      have hw_nn : 0 ≤ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hr_nn : 0 ≤ ‖x‖ ^ (p * β) := Real.rpow_nonneg (norm_nonneg _) _
      have h2p_nn : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
      calc ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
            ‖excisionCutoff n k δ x • gradient v x + v x • gradient (excisionCutoff n k δ) x‖ ^ p
          ≤ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
              ((2 : ℝ) ^ p * (‖excisionCutoff n k δ x • gradient v x‖ ^ p +
                ‖v x • gradient (excisionCutoff n k δ) x‖ ^ p)) :=
            mul_le_mul_of_nonneg_left htri hw_nn
        _ = (2 : ℝ) ^ p * (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
              ‖excisionCutoff n k δ x • gradient v x‖ ^ p) +
            (2 : ℝ) ^ p * ‖x‖ ^ (p * β) *
              (‖projSub n k x‖ ^ (p * (α + 1)) *
                ‖v x • gradient (excisionCutoff n k δ) x‖ ^ p) := by ring
        _ ≤ (2 : ℝ) ^ p *
              (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) +
            (2 : ℝ) ^ p * ‖x‖ ^ (p * β) *
              ((2 * M) ^ p * (‖projSub n k x‖ ^ (p * α) * |v x| ^ p)) := by gcongr
        _ = dom x := by dsimp only [dom]; ring
    · filter_upwards [hae] with x hx
      have hpos : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 2 * δ < ‖projSub n k y‖} :=
        isOpen_Ioi.preimage (continuous_norm.comp (projSub n k).continuous)
      have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | 2 * δ < ‖projSub n k y‖} := by
        change 2 * δ < ‖projSub n k x‖
        linarith [hδ.2]
      have hev : (fun y ↦ v y * excisionCutoff n k δ y) =ᶠ[𝓝 x] v := by
        filter_upwards [hopen.mem_nhds hmem] with y hy
        rw [excisionCutoff_eq_one_of_le hδ.1 (le_of_lt hy), mul_one]
      have hgrad_eq : gradient (fun y ↦ v y * excisionCutoff n k δ y) x = gradient v x := by
        rw [gradient, gradient, hev.fderiv_eq]
      rw [hgrad_eq]

/-- Pointwise domination of the weighted gradient energy of `lpTestProfile n k γ lam ε` across
the unit ball `‖x‖ < 1`, the cutoff annulus `1 ≤ ‖x‖ < 2`, and the exterior `2 ≤ ‖x‖`. -/
private lemma lpTestProfile_weighted_grad_le_dom {n k : ℕ}
    {p α β γ lam ε c0 L₁ M₁ a₀ a₁ C_pert M_cut B_ann : ℝ}
    (hp0 : 0 < p) (hε_pos : 0 < ε) (hc0_pos : 0 < c0) (ha₀_pos : 0 < a₀) (hM₁_pos : 0 < M₁)
    (hC_pert_nn : 0 ≤ C_pert) (hM_cut0 : 0 ≤ M_cut) (hB_ann_nn : 0 ≤ B_ann)
    (ha₀_eq : a₀ = (c0 / 2) ^ 2) (ha₁_eq : a₁ = c0 ^ 2) (hM₁_eq : M₁ = L₁ ^ 2 + 2 * c0 * L₁)
    (hC_pert_eq : C_pert = (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) * M₁)
    (hB_ann_eq : B_ann = (|γ| + 4 * (|lam| + M_cut)) ^ p)
    (hγ_neg : γ < 0) (hγ_abs_ge : c0 / 2 ≤ |γ|) (hγ_abs_le : |γ| ≤ c0)
    (hlam_neg : lam < 0) (hlam_abs_le : |lam| ≤ L₁)
    (hM_cut : ∀ r : ℝ, |deriv Real.dyadicCutoff r| ≤ M_cut)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    let g_ε : ℝ → ℝ := fun r ↦ (r ^ 2 + ε ^ 2) ^ (p * lam / 2) * Real.dyadicCutoff r ^ p
    ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
        ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p ≤
      |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * g_ε ‖x‖) +
        C_pert * (‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) * g_ε ‖x‖) +
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
          (fun y ↦ B_ann * (‖projSub n k y‖ ^ (p * (α + γ)) * ‖y‖ ^ (p * β))) x := by
  intro g_ε
  set a_rad : ℝ := p * lam / 2
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
  have hden_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hgε_nn : 0 ≤ g_ε ‖x‖ :=
    mul_nonneg (Real.rpow_nonneg hden_pos.le _)
      (Real.rpow_nonneg (Real.dyadicCutoff_nonneg _) _)
  have hf0_nn : 0 ≤ |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * g_ε ‖x‖) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _)) hgε_nn)
  have hf2_nn : 0 ≤ C_pert *
      (‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) * g_ε ‖x‖) :=
    mul_nonneg hC_pert_nn
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _)) hgε_nn)
  have hind_nn : 0 ≤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
      (fun y ↦ B_ann * (‖projSub n k y‖ ^ (p * (α + γ)) * ‖y‖ ^ (p * β))) x :=
    Set.indicator_nonneg (fun y _ ↦ mul_nonneg hB_ann_nn
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))) x
  by_cases hx1 : ‖x‖ < 1
  · -- Region 1: ‖x‖ < 1
    have hgrad_sq := norm_gradient_lpTestProfile_sq_ball (k := k) (γ := γ) (lam := lam)
      hε_pos hx hx1
    set e : ℝ := lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
      2 * γ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)
    have hγlam_pos : 0 < γ * lam := mul_pos_of_neg_of_neg hγ_neg hlam_neg
    have he_nn : 0 ≤ e := by
      dsimp only [e]
      rw [show 2 * γ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) =
        2 * (γ * lam) * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) by ring]
      positivity
    have hr2_le : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith [sq_nonneg ε])
    have hs2_le : ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ 1 := by
      refine (div_le_one hden_pos).mpr ?_
      have hsq : ‖projSub n k x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_projSub_le n k x) 2
      linarith [sq_nonneg ε]
    have he_le_M : e ≤ (lam ^ 2 + 2 * γ * lam) * (‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
      have h1 : lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 =
          lam ^ 2 * (‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
            (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
        ring
      have h2 : lam ^ 2 * (‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
            (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ≤
          lam ^ 2 * (‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hr2_le (by positivity)
      have h3 : lam ^ 2 * (‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) * 1 +
            2 * γ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) =
          (lam ^ 2 + 2 * γ * lam) * (‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by ring
      dsimp only [e]
      rw [h1]
      linarith
    have hcoeff_nn : 0 ≤ lam ^ 2 + 2 * γ * lam := by linarith [sq_nonneg lam, hγlam_pos]
    have hcoeff_le : lam ^ 2 + 2 * γ * lam ≤ M₁ := by
      have h1 : lam ^ 2 ≤ L₁ ^ 2 := by
        rw [← sq_abs lam]
        exact pow_le_pow_left₀ (abs_nonneg lam) hlam_abs_le 2
      have h2 : γ * lam ≤ c0 * L₁ := by
        rw [show γ * lam = |γ| * |lam| by rw [abs_of_neg hγ_neg, abs_of_neg hlam_neg]; ring]
        exact mul_le_mul hγ_abs_le hlam_abs_le (abs_nonneg lam) hc0_pos.le
      rw [hM₁_eq]
      linarith
    have he_le_M1 : e ≤ M₁ :=
      he_le_M.trans ((mul_le_of_le_one_right hcoeff_nn hs2_le).trans hcoeff_le)
    have ha_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ_neg.ne
    have hmvt := (rpow_half_add_sub_le hp0 ha_pos he_nn he_le_M1).2
    have hγ2_pow : (γ ^ 2) ^ (p / 2) = |γ| ^ p := by
      rw [← sq_abs γ, ← Real.rpow_two |γ|, ← Real.rpow_mul (abs_nonneg γ)]
      congr 1; ring
    have ha_lo : a₀ ≤ γ ^ 2 := by
      rw [ha₀_eq, ← sq_abs γ]
      exact pow_le_pow_left₀ (by positivity) hγ_abs_ge 2
    have ha_hi : γ ^ 2 + M₁ ≤ a₁ + M₁ := by
      have : γ ^ 2 ≤ a₁ := by
        rw [ha₁_eq, ← sq_abs γ]
        exact pow_le_pow_left₀ (abs_nonneg γ) hγ_abs_le 2
      linarith
    have hmax_le :
        max ((γ ^ 2) ^ (p / 2 - 1)) ((γ ^ 2 + M₁) ^ (p / 2 - 1)) ≤
          max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) := by
      by_cases hexp : 0 ≤ p / 2 - 1
      · exact max_le
          ((Real.rpow_le_rpow ha_pos.le (by linarith [hM₁_pos]) hexp).trans (le_max_right _ _))
          ((Real.rpow_le_rpow (by positivity) ha_hi hexp).trans (le_max_right _ _))
      · have hle := le_of_not_ge hexp
        exact max_le
          ((Real.rpow_le_rpow_of_nonpos ha₀_pos ha_lo hle).trans (le_max_left _ _))
          ((Real.rpow_le_rpow_of_nonpos ha₀_pos (by linarith [hM₁_pos]) hle).trans
            (le_max_left _ _))
    have hpert_bd : (γ ^ 2 + e) ^ (p / 2) ≤
        |γ| ^ p + C_pert * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) := by
      have hratio_le : ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
          ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr) (by linarith [sq_nonneg ε])
      have he_final : e ≤ M₁ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) :=
        he_le_M.trans (mul_le_mul hcoeff_le hratio_le (by positivity) hM₁_pos.le)
      have hstep1 : (γ ^ 2 + e) ^ (p / 2) - |γ| ^ p ≤
          (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) * e := by
        rw [← hγ2_pow]
        exact hmvt.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax_le (by positivity)) he_nn)
      have hstep2 : (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) * e ≤
          C_pert * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) := by
        have hnn : 0 ≤ (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) :=
          mul_nonneg (by positivity) (le_max_of_le_left (Real.rpow_nonneg ha₀_pos.le _))
        calc (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) * e
            ≤ (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) *
                (M₁ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left he_final hnn
          _ = C_pert * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) := by rw [hC_pert_eq]; ring
      linarith
    have hgrad_p : ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p =
        ‖projSub n k x‖ ^ (p * (γ - 1)) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad * (γ ^ 2 + e) ^ (p / 2) := by
      have hp_rw : ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p =
          (‖gradient (lpTestProfile n k γ lam ε) x‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_two ‖gradient (lpTestProfile n k γ lam ε) x‖,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hp_rw, hgrad_sq]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hden_pos.le _))
          (by linarith [ha_pos, he_nn]),
        Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hden_pos.le _),
        ← Real.rpow_mul hs.le, ← Real.rpow_mul hden_pos.le]
      congr 2
      · congr 1; ring
      · congr 1; dsimp only [a_rad]; ring
      · dsimp only [e]; ring
    have hgε_ball : g_ε ‖x‖ = (‖x‖ ^ 2 + ε ^ 2) ^ a_rad := by
      dsimp only [g_ε, a_rad]
      rw [Real.dyadicCutoff_eq_one_of_le hx1.le, Real.one_rpow, mul_one]
    have hs_comb : ‖projSub n k x‖ ^ (p * (α + 1)) * ‖projSub n k x‖ ^ (p * (γ - 1)) =
        ‖projSub n k x‖ ^ (p * (α + γ)) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    have hs2_comb : ‖projSub n k x‖ ^ (p * (α + γ)) * ‖projSub n k x‖ ^ 2 =
        ‖projSub n k x‖ ^ (p * (α + γ) + 2) := by
      rw [← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
    have hr2_comb : ‖x‖ ^ (p * β) / ‖x‖ ^ 2 = ‖x‖ ^ (p * β - 2) := by
      rw [Real.rpow_sub hr, Real.rpow_two]
    have hmain : ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
          ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p ≤
        |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * g_ε ‖x‖) +
          C_pert * (‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) * g_ε ‖x‖) := by
      rw [hgrad_p, hgε_ball]
      have hfac_nn : 0 ≤ ‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) *
          (‖x‖ ^ 2 + ε ^ 2) ^ a_rad :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg hden_pos.le _)
      calc ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
            (‖projSub n k x‖ ^ (p * (γ - 1)) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad *
              (γ ^ 2 + e) ^ (p / 2))
          = (‖projSub n k x‖ ^ (p * (α + 1)) * ‖projSub n k x‖ ^ (p * (γ - 1))) *
              ‖x‖ ^ (p * β) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad * (γ ^ 2 + e) ^ (p / 2) := by ring
        _ = (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad) *
              (γ ^ 2 + e) ^ (p / 2) := by rw [hs_comb]
        _ ≤ (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad) *
              (|γ| ^ p + C_pert * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hpert_bd hfac_nn
        _ = |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) *
              (‖x‖ ^ 2 + ε ^ 2) ^ a_rad) +
            C_pert * ((‖projSub n k x‖ ^ (p * (α + γ)) * ‖projSub n k x‖ ^ 2) *
              (‖x‖ ^ (p * β) / ‖x‖ ^ 2) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad) := by ring
        _ = |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) *
              (‖x‖ ^ 2 + ε ^ 2) ^ a_rad) +
            C_pert * (‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) *
              (‖x‖ ^ 2 + ε ^ 2) ^ a_rad) := by rw [hs2_comb, hr2_comb]
    linarith
  · push Not at hx1
    by_cases hx2 : ‖x‖ < 2
    · -- Region 2: 1 ≤ ‖x‖ < 2
      have hgrad_bd := norm_gradient_lpTestProfile_annulus_le (k := k) (γ := γ) hε_pos hlam_neg.le
        hM_cut hx hx1 hx2
      have hgrad_p : ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p ≤
          B_ann * ‖projSub n k x‖ ^ (p * (γ - 1)) := by
        calc ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p
            ≤ ((|γ| + 4 * (|lam| + M_cut)) * ‖projSub n k x‖ ^ (γ - 1)) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hgrad_bd hp0.le
          _ = B_ann * (‖projSub n k x‖ ^ (γ - 1)) ^ p := by
              rw [hB_ann_eq]
              exact Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le _)
          _ = B_ann * ‖projSub n k x‖ ^ (p * (γ - 1)) := by
              rw [← Real.rpow_mul hs.le, mul_comm (γ - 1) p]
      have hs_comb : ‖projSub n k x‖ ^ (p * (α + 1)) * ‖projSub n k x‖ ^ (p * (γ - 1)) =
          ‖projSub n k x‖ ^ (p * (α + γ)) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      have hmem2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx2
      have hann : ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
            ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p ≤
          B_ann * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β)) := by
        calc ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
              ‖gradient (lpTestProfile n k γ lam ε) x‖ ^ p
            ≤ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
                (B_ann * ‖projSub n k x‖ ^ (p * (γ - 1))) :=
              mul_le_mul_of_nonneg_left hgrad_p
                (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
          _ = B_ann * ((‖projSub n k x‖ ^ (p * (α + 1)) * ‖projSub n k x‖ ^ (p * (γ - 1))) *
                ‖x‖ ^ (p * β)) := by ring
          _ = B_ann * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β)) := by rw [hs_comb]
      rw [Set.indicator_of_mem hmem2]
      linarith
    · -- Region 3: 2 ≤ ‖x‖
      push Not at hx2
      rw [gradient_lpTestProfile_eq_zero_of_two_le hε_pos hx hx2, norm_zero,
        Real.zero_rpow hp0.ne', mul_zero]
      linarith

end TestProfile

/-! ### 3. Sharpness of General-$k$ and Codimension-One $L^p$ Anisotropic Hardy Constants -/

section SharpnessTheorems

/-- Sharpness of the general-codimension $L^p$ anisotropic Hardy constant `sharpConstLp k p α`
for all `1 ≤ k < n`, `1 ≤ p`, `0 < k + p * α`, and `0 ≤ β`: for every `C > sharpConstLp k p α`,
there exists `u ∈ C_c^1(anisotropicOpen n k)` with positive weighted $L^p$ integral whose
weighted gradient energy is strictly less than `C` times its weighted $L^p$ integral. -/
theorem anisotropic_hardy_lp_general_sharp {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hβ : 0 ≤ β)
    (hC : sharpConstLp k p α < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n k ∧
      0 < (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ∧
      (∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) <
        C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set d : ℝ := (n : ℝ) - k
  have hd_pos : 0 < d := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  set c0 : ℝ := ((k : ℝ) + p * α) / p
  have hc0_pos : 0 < c0 := div_pos hα hp0
  have hsharp_eq : sharpConstLp k p α = c0 ^ p := rfl
  -- Uniform-in-σ perturbation constants for `rpow_half_add_sub_le`
  set a₀ : ℝ := (c0 / 2) ^ 2
  set a₁ : ℝ := c0 ^ 2
  set L₁ : ℝ := β + d / p + 1
  set M₁ : ℝ := L₁ ^ 2 + 2 * c0 * L₁
  set C_pert : ℝ := (p / 2) * max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) * M₁
  have ha₀_pos : 0 < a₀ := by positivity
  have hM₁_pos : 0 < M₁ := by positivity
  have hC_pert_nn : 0 ≤ C_pert := by
    have h1 : 0 ≤ a₀ ^ (p / 2 - 1) := Real.rpow_nonneg ha₀_pos.le _
    have hmax : 0 ≤ max (a₀ ^ (p / 2 - 1)) ((a₁ + M₁) ^ (p / 2 - 1)) := le_max_of_le_left h1
    positivity
  -- Explicit choice of σ > 0
  set η : ℝ := (C - sharpConstLp k p α) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hC)
  set σ : ℝ := min (min (1 / 4) (c0 / 4)) (η * d / (2 * p * (C_pert + 1)))
  have hσ_pos : 0 < σ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hσ_le_half : σ ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hσ_le_c0 : σ ≤ c0 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  have hσ_err : C_pert * (p * σ / (p * σ + d)) ≤ η / 2 := by
    have h1 : σ ≤ η * d / (2 * p * (C_pert + 1)) := min_le_right _ _
    have h2 : p * σ / (p * σ + d) ≤ p * σ / d :=
      div_le_div_of_nonneg_left (by positivity) hd_pos (by linarith [mul_pos hp0 hσ_pos])
    have h3 : (C_pert + 1) * (p * σ / d) ≤ η / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (C_pert + 1) * p / d)
      have hne : 2 * p * (C_pert + 1) ≠ 0 := by positivity
      calc (C_pert + 1) * (p * σ / d)
          = ((C_pert + 1) * p / d) * σ := by ring
        _ ≤ ((C_pert + 1) * p / d) * (η * d / (2 * p * (C_pert + 1))) := hmul
        _ = η / 2 := by field_simp [hd_pos.ne', hne]
    calc C_pert * (p * σ / (p * σ + d))
        ≤ C_pert * (p * σ / d) := mul_le_mul_of_nonneg_left h2 hC_pert_nn
      _ ≤ (C_pert + 1) * (p * σ / d) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ η / 2 := h3
  set γ : ℝ := gamma0Lp k p α + σ
  set lam : ℝ := -β - d / p - σ
  have hγ_eq : γ = -(c0 - σ) := by
    dsimp only [γ, c0]
    rw [gamma0Lp_def]
    ring
  have hγ_neg : γ < 0 := by rw [hγ_eq]; linarith
  have hγ_abs : |γ| = c0 - σ := by rw [hγ_eq, abs_neg, abs_of_pos (by linarith)]
  have hγ_abs_ge : c0 / 2 ≤ |γ| := by rw [hγ_abs]; linarith
  have hγ_abs_le : |γ| ≤ c0 := by rw [hγ_abs]; linarith
  have hγ_pow_le : |γ| ^ p ≤ sharpConstLp k p α := by
    rw [hsharp_eq]
    exact Real.rpow_le_rpow (abs_nonneg _) hγ_abs_le hp0.le
  have hlam_neg : lam < 0 := by
    dsimp only [lam]
    have : 0 < d / p := div_pos hd_pos hp0
    linarith
  have hlam_abs_le : |lam| ≤ L₁ := by
    rw [abs_of_neg hlam_neg]
    dsimp only [lam, L₁]
    linarith
  -- Exponent identities
  have hkαγ : (k : ℝ) + p * (α + γ) = p * σ := by
    dsimp only [γ]
    rw [gamma0Lp_def]
    field_simp [hp0.ne']
    ring
  have hA_gt : -(k : ℝ) < p * (α + γ) := by linarith [mul_pos hp0 hσ_pos]
  set b_rad : ℝ := (n : ℝ) - 1 + p * (α + γ) + p * β
  set a_rad : ℝ := p * lam / 2
  have hb_gt : -1 < b_rad := by
    dsimp only [b_rad]
    have hsum : (n : ℝ) + p * (α + γ) = d + p * σ := by dsimp only [d]; linarith
    have hpb : 0 ≤ p * β := mul_nonneg hp0.le hβ
    linarith [mul_pos hp0 hσ_pos]
  have hab_eq : 2 * a_rad + b_rad = -1 := by
    dsimp only [a_rad, b_rad, lam, d]
    have h1 : p * (-β - ((n : ℝ) - k) / p - σ) = -p * β - ((n : ℝ) - k) - p * σ := by
      field_simp [hp0.ne']
    linarith
  -- Radial log asymptotic and annulus uniform bound
  obtain ⟨hR_int_all, K_log, hK_log_pos, hK_log⟩ :=
    radial_log_cutoff_integrable_and_asymp hp hb_gt hab_eq
  obtain ⟨M_cut, hM_cut0, hM_cut⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  set B_ann : ℝ := (|γ| + 4 * (|lam| + M_cut)) ^ p
  have hB_ann_nn : 0 ≤ B_ann := Real.rpow_nonneg (by positivity) p
  have hw_ball2 : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β))
      (Metric.ball 0 2) := by
    refine (integrableOn_anisotropic_weight_ball_iff hk1 hkn two_pos).mpr ⟨hA_gt, ?_⟩
    have hpb : 0 ≤ p * β := mul_nonneg hp0.le hβ
    linarith [mul_pos hp0 hσ_pos]
  set C_ann : ℝ := B_ann *
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β)
  have hC_ann_nn : 0 ≤ C_ann :=
    mul_nonneg hB_ann_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  set c_ang : ℝ :=
    TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
      ((1 / 2) * Real.betaIntegral (p * σ / 2) (d / 2))
  have hc_ang_pos : 0 < c_ang := by
    have h1 := TauCeti.roundSphereVolume_pos (k - 1)
    have h2 := TauCeti.roundSphereVolume_pos (n - k - 1)
    have h3 := Real.betaIntegral_pos (div_pos (mul_pos hp0 hσ_pos) two_pos) (div_pos hd_pos two_pos)
    positivity
  -- Explicit choice of ε ∈ (0, 1)
  set T : ℝ := K_log + (C_ann + 1) / (c_ang * (η / 2)) + 1
  have hT_pos : 0 < T := by positivity
  set ε : ℝ := Real.exp (-T)
  have hε_pos : 0 < ε := Real.exp_pos (-T)
  have hε_lt_one : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT_pos)
  have hlog_ε : -Real.log ε = T := by
    dsimp only [ε]
    rw [Real.log_exp, neg_neg]
  -- Evaluate the denominator and angular-perturbation integrals at this ε
  let g_ε : ℝ → ℝ := fun r ↦ (r ^ 2 + ε ^ 2) ^ a_rad * Real.dyadicCutoff r ^ p
  have hg_meas : Measurable g_ε :=
    (((measurable_id.pow_const 2).add measurable_const).pow_const a_rad).mul
      (Real.continuous_dyadicCutoff.measurable.pow_const p)
  have hR_int : IntegrableOn (fun r : ℝ ↦ r ^ b_rad * g_ε r) (Ioi 0) := by
    simpa only [g_ε, mul_assoc] using hR_int_all ε hε_pos
  have hfac0 := integral_anisotropic_prod_factor hk1 hkn
    (A := p * (α + γ)) (B := p * β) hg_meas hA_gt (by simpa only [b_rad] using hR_int)
  have hfac2 := integral_anisotropic_prod_factor hk1 hkn
    (A := p * (α + γ) + 2) (B := p * β - 2) hg_meas (by linarith)
    (by
      have heq : (n : ℝ) - 1 + (p * (α + γ) + 2) + (p * β - 2) = b_rad := by
        dsimp only [b_rad]; ring
      simpa only [heq] using hR_int)
  set v : EuclideanSpace ℝ (Fin n) → ℝ := lpTestProfile n k γ lam ε
  have hres : volume.restrict (anisotropicOpen n k) = volume :=
    restrict_anisotropicOpen_eq_self_opt hk1 hkn.le
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ anisotropicOpen n k := by
    rw [ae_iff]
    simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn.le
  -- Identify the weighted L^p integrand of v with f_0 a.e.
  have hdenom_ae :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * g_ε ‖x‖ := by
    filter_upwards [hae] with x hx
    have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
    have hden_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
    dsimp only [v, lpTestProfile, g_ε]
    have hv_nn : 0 ≤ ‖projSub n k x‖ ^ γ * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
        (Real.rpow_nonneg (regNorm_pos hε_pos x).le _)) (Real.dyadicCutoff_nonneg _)
    rw [abs_of_nonneg hv_nn,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hs.le _)
        (Real.rpow_nonneg (regNorm_pos hε_pos x).le _)) (Real.dyadicCutoff_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (regNorm_pos hε_pos x).le _),
      ← Real.rpow_mul hs.le, mul_comm γ p]
    have hreg_p : (regNorm n ε x ^ lam) ^ p = (‖x‖ ^ 2 + ε ^ 2) ^ a_rad := by
      rw [regNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hden_pos.le,
        ← Real.rpow_mul hden_pos.le]
      congr 1; dsimp only [a_rad]; ring
    have hs_comb : ‖projSub n k x‖ ^ (p * α) * ‖projSub n k x‖ ^ (p * γ) =
        ‖projSub n k x‖ ^ (p * (α + γ)) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    rw [hreg_p]
    calc ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) *
            (‖projSub n k x‖ ^ (p * γ) * (‖x‖ ^ 2 + ε ^ 2) ^ a_rad * Real.dyadicCutoff ‖x‖ ^ p)
        = (‖projSub n k x‖ ^ (p * α) * ‖projSub n k x‖ ^ (p * γ)) * ‖x‖ ^ (p * β) *
            ((‖x‖ ^ 2 + ε ^ 2) ^ a_rad * Real.dyadicCutoff ‖x‖ ^ p) := by ring
      _ = ‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) *
            ((‖x‖ ^ 2 + ε ^ 2) ^ a_rad * Real.dyadicCutoff ‖x‖ ^ p) := by rw [hs_comb]
  have hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p) :=
    hfac0.1.congr hdenom_ae.symm
  set I_rad : ℝ := ∫ r in Ioi (0 : ℝ), r ^ b_rad * g_ε r
  set Denom : ℝ := ∫ x : EuclideanSpace ℝ (Fin n),
    ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p
  have hDenom_eq : Denom = c_ang * I_rad := by
    dsimp only [Denom, I_rad, c_ang, d]
    rw [integral_congr_ae hdenom_ae, hfac0.2, hkαγ]
  have hI_rad_gt : (C_ann + 1) / (c_ang * (η / 2)) < I_rad := by
    have hbd := hK_log ε ⟨hε_pos, hε_lt_one⟩
    have hI_eq : I_rad = ∫ r in Ioi (0 : ℝ),
        r ^ b_rad * (r ^ 2 + ε ^ 2) ^ a_rad * Real.dyadicCutoff r ^ p := by
      dsimp only [I_rad, g_ε]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
    rw [← hI_eq] at hbd
    have hlo : -Real.log ε - K_log ≤ I_rad := by linarith [(abs_le.mp hbd).1]
    rw [hlog_ε] at hlo
    dsimp only [T] at hlo
    linarith
  have hDenom_pos : 0 < Denom := by
    rw [hDenom_eq]
    exact mul_pos hc_ang_pos (lt_trans (by positivity) hI_rad_gt)
  have hC_ann_lt : C_ann < (η / 2) * Denom := by
    rw [hDenom_eq]
    have hmul := mul_lt_mul_of_pos_left hI_rad_gt (mul_pos hc_ang_pos (half_pos hη_pos))
    have hne : c_ang * (η / 2) ≠ 0 := by positivity
    have hlhs : c_ang * (η / 2) * ((C_ann + 1) / (c_ang * (η / 2))) = C_ann + 1 := by
      field_simp [hne]
    rw [hlhs] at hmul
    linarith
  -- Compute the integral of the angular perturbation term f_2
  have hInt_f2 :
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) * g_ε ‖x‖ =
        (p * σ / (p * σ + d)) * Denom := by
    rw [hfac2.2, hDenom_eq]
    have harg : ((k : ℝ) + (p * (α + γ) + 2)) / 2 = p * σ / 2 + 1 := by linarith
    have hrad_eq :
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + (p * (α + γ) + 2) + (p * β - 2)) * g_ε r =
          I_rad := by
      dsimp only [I_rad, b_rad]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by congr 2; ring
    rw [harg, hrad_eq, Real.betaIntegral_add_one_left (div_pos (mul_pos hp0 hσ_pos) two_pos)
      (div_pos hd_pos two_pos)]
    dsimp only [c_ang, d]
    have hne : p * σ + ((n : ℝ) - k) ≠ 0 := by linarith [mul_pos hp0 hσ_pos, hd_pos]
    field_simp [hne]
  -- Pointwise global dominator for the weighted gradient integrand of v
  let dom_g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * g_ε ‖x‖) +
      C_pert * (‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) * g_ε ‖x‖) +
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
        (fun y ↦ B_ann * (‖projSub n k y‖ ^ (p * (α + γ)) * ‖y‖ ^ (p * β))) x
  have hdom_g_int : Integrable dom_g := by
    have h1 := hfac0.1.const_mul (|γ| ^ p)
    have h2 := hfac2.1.const_mul C_pert
    have h3 : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
        (fun y ↦ B_ann * (‖projSub n k y‖ ^ (p * (α + γ)) * ‖y‖ ^ (p * β)))) :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hw_ball2.const_mul B_ann)
    exact (h1.add h2).add h3
  have hdom_g_pt : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p ≤ dom_g x := by
    filter_upwards [hae] with x hx
    exact lpTestProfile_weighted_grad_le_dom hp0 hε_pos hc0_pos ha₀_pos hM₁_pos hC_pert_nn
      hM_cut0 hB_ann_nn rfl rfl rfl rfl rfl hγ_neg hγ_abs_ge hγ_abs_le hlam_neg hlam_abs_le
      hM_cut hx
  have hmeas_g : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) volume := by
    rw [← hres]
    have hgrad_cont : ContinuousOn (gradient v) (anisotropicOpen n k) := by
      have hfd := (contDiffOn_lpTestProfile (n := n) (k := k) (γ := γ) (lam := lam)
        hε_pos).continuousOn_fderiv_of_isOpen (isOpen_anisotropicOpen n k) le_rfl
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn hfd
    have hcont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p)
        (anisotropicOpen n k) :=
      ((contDiffOn_norm_projSub_rpow (m := 0) n k _).continuousOn.mul
        (contDiffOn_norm_rpow_anisotropic (m := 0) n k _).continuousOn).mul
        (hgrad_cont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    exact hcont.aestronglyMeasurable (isOpen_anisotropicOpen n k).measurableSet
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) := by
    refine hdom_g_int.mono' hmeas_g ?_
    filter_upwards [hdom_g_pt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hx
  -- Strict inequality for the unexcised profile v
  have hv_strict :
      (∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) <
        C * Denom := by
    have h1 := integral_mono_ae hint_g hdom_g_int hdom_g_pt
    have hind_int : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
        (fun y ↦ B_ann * (‖projSub n k y‖ ^ (p * (α + γ)) * ‖y‖ ^ (p * β)))) :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hw_ball2.const_mul B_ann)
    have hdom_eval : ∫ x, dom_g x =
        |γ| ^ p * Denom + C_pert * ((p * σ / (p * σ + d)) * Denom) + C_ann := by
      dsimp only [dom_g]
      have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          |γ| ^ p * (‖projSub n k x‖ ^ (p * (α + γ)) * ‖x‖ ^ (p * β) * g_ε ‖x‖) +
            C_pert * (‖projSub n k x‖ ^ (p * (α + γ) + 2) * ‖x‖ ^ (p * β - 2) * g_ε ‖x‖)) :=
        (hfac0.1.const_mul _).add (hfac2.1.const_mul _)
      rw [integral_add h12 hind_int,
        integral_add (hfac0.1.const_mul _) (hfac2.1.const_mul _),
        integral_const_mul, integral_const_mul,
        ← integral_congr_ae hdenom_ae, hInt_f2,
        integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
    rw [hdom_eval] at h1
    have h2 : |γ| ^ p * Denom + C_pert * ((p * σ / (p * σ + d)) * Denom) ≤
        (sharpConstLp k p α + η / 2) * Denom := by
      have hcoeff : |γ| ^ p + C_pert * (p * σ / (p * σ + d)) ≤ sharpConstLp k p α + η / 2 :=
        add_le_add hγ_pow_le hσ_err
      have hmul := mul_le_mul_of_nonneg_right hcoeff hDenom_pos.le
      linarith
    have hC_le : sharpConstLp k p α + η / 2 + η / 2 ≤ C := by
      dsimp only [η]; linarith
    have hsum : (sharpConstLp k p α + η / 2) * Denom + (η / 2) * Denom ≤ C * Denom := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hC_le hDenom_pos.le
    linarith
  -- Smoothly excise v via excisionCutoff n k δ and take δ → 0⁺
  obtain ⟨hreg, hlim_u, hlim_g⟩ := lpTestProfile_excision_tendsto hk1 hkn hp hε_pos hint_u hint_g
  have hev_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < ∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) *
        |v x * excisionCutoff n k δ x| ^ p :=
    hlim_u.eventually (lt_mem_nhds hDenom_pos)
  have hev_lt : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
        ‖gradient (fun y ↦ v y * excisionCutoff n k δ y) x‖ ^ p) <
      C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) *
        |v x * excisionCutoff n k δ x| ^ p) := by
    set mid : ℝ :=
      ((∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) +
        C * Denom) / 2
    have hlt1 := hlim_g.eventually (gt_mem_nhds (show _ < mid by dsimp only [mid]; linarith))
    have hlt2 := (hlim_u.const_mul C).eventually
      (lt_mem_nhds (show mid < C * Denom by dsimp only [mid]; linarith))
    filter_upwards [hlt1, hlt2] with δ h1 h2
    exact h1.trans h2
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧
      0 < (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) *
        |v x * excisionCutoff n k δ x| ^ p) ∧
      (∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) *
        ‖gradient (fun y ↦ v y * excisionCutoff n k δ y) x‖ ^ p) <
      C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) *
        |v x * excisionCutoff n k δ x| ^ p) := by
    filter_upwards [self_mem_nhdsWithin, hev_pos, hev_lt] with δ hδ h1 h2
    exact ⟨hδ, h1, h2⟩
  obtain ⟨δ, hδ_pos, hδ_u_pos, hδ_lt⟩ := hev_δ.exists
  obtain ⟨hu_cd, hu_supp, hu_sub⟩ := hreg δ hδ_pos
  exact ⟨fun x ↦ v x * excisionCutoff n k δ x, hu_cd, hu_supp, hu_sub, hδ_u_pos, hδ_lt⟩

/-- Upper-bound optimality corollary of `anisotropic_hardy_lp_general_sharp`: any constant `C`
valid in the general-$k$ $L^p$ anisotropic Hardy inequality for all `u ∈ C_c^1(ℝⁿ)` satisfies
`C ≤ sharpConstLp k p α`. -/
theorem anisotropic_hardy_lp_general_le_sharpConstLp {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hβ : 0 ≤ β)
    (hC : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
        ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) :
    C ≤ sharpConstLp k p α := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, hsupp, _, _, hlt⟩ :=
    anisotropic_hardy_lp_general_sharp hk1 hkn hp hα hβ hgt
  exact not_lt_of_ge (hC u hu hsupp) hlt

/-- `eLpNorm` sharpness for the general-$k$ $L^p$ anisotropic Hardy inequality (`β ≥ 0`):
for every `C > (k + p * α) / p`, there exists `u ∈ C_c^1(anisotropicOpen n k)` violating the
`eLpNorm` inequality with constant `C`. -/
theorem anisotropic_hardy_lp_general_sharp_eLpNorm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hβ : 0 ≤ β)
    (hC : ((k : ℝ) + p * α) / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n k ∧
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x)
          (ENNReal.ofReal p) volume <
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hc_pos : 0 < ((k : ℝ) + p * α) / p := div_pos hα hp0
  have hC_pos : 0 < C := lt_trans hc_pos hC
  have hCp_gt : sharpConstLp k p α < C ^ p := by
    rw [sharpConstLp_def]
    exact Real.rpow_lt_rpow hc_pos.le hC hp0
  obtain ⟨u, hu, hsupp, hsub, _, hlt⟩ :=
    anisotropic_hardy_lp_general_sharp hk1 hkn hp hα hβ hCp_gt
  have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  have hαβ : -(n : ℝ) < p * (α + β) := by nlinarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x
  have hf_norm : (fun x ↦ ‖f x‖ ^ p) =
      fun x ↦ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p := by
    ext x
    have h1 : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ‖projSub n k x‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg h1 h2),
      Real.mul_rpow (mul_nonneg h1 h2) (abs_nonneg _), Real.mul_rpow h1 h2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm β p, mul_comm α p, mul_comm (‖x‖ ^ (p * β))]
  have hg_norm : (fun x ↦ ‖g x‖ ^ p) =
      fun x ↦ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
    ext x
    have h1 : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ‖projSub n k x‖ ^ (α + 1) := Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2),
      Real.mul_rpow (mul_nonneg h1 h2) (norm_nonneg _), Real.mul_rpow h1 h2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm β p, mul_comm (α + 1) p, mul_comm (‖x‖ ^ (p * β))]
  have hf_meas : AEStronglyMeasurable f volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const α)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const (α + 1))).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ p) volume := by
    rw [hf_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by linarith) (by linarith) (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']))
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) volume := by
    rw [hg_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by nlinarith) (by nlinarith)
      ((hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.mono_of_forall_gradient fun _ _ hgx ↦ by simp [hgx, Real.zero_rpow hp0.ne'])
  have hnot_le : ¬ ENNReal.ofReal ((C ^ p) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume ≤
      eLpNorm g (ENNReal.ofReal p) volume := by
    rw [eLpNorm_le_iff_integral_rpow_le hp0 (Real.rpow_nonneg hC_pos.le p) hf_meas hg_meas
      hf_int hg_int, hf_norm, hg_norm]
    exact not_le.mpr hlt
  have hCpow : (C ^ p) ^ (1 / p) = C := by
    rw [← Real.rpow_mul hC_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hCpow] at hnot_le
  exact ⟨u, hu, hsupp, hsub, lt_of_not_ge hnot_le⟩

/-- Codimension-one (`k = n - 1`, `projPrime n`) sharpness of the $L^p$ anisotropic Hardy
constant `((n - 1 + p * α) / p) ^ p` for `2 ≤ n`, `1 ≤ p`, `1 - n < p * α`, and `0 ≤ β`. -/
theorem anisotropic_hardy_lp_prime_sharp {n : ℕ} (hn : 2 ≤ n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hβ : 0 ≤ β)
    (hC : (((n : ℝ) - 1 + p * α) / p) ^ p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n (n - 1) ∧
      0 < (∫ x, ‖projPrime n x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ∧
      (∫ x, ‖projPrime n x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) <
        C * (∫ x, ‖projPrime n x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hC' : sharpConstLp (n - 1) p α < C := by
    simpa only [sharpConstLp_def, hcast] using hC
  simpa only [projPrime_def] using
    anisotropic_hardy_lp_general_sharp hk1 hkn hp (by linarith) hβ hC'

/-- Codimension-one upper-bound optimality corollary of `anisotropic_hardy_lp_prime_sharp`:
any constant `C` valid in the codimension-one $L^p$ anisotropic Hardy inequality for all
`u ∈ C_c^1(ℝⁿ)` satisfies `C ≤ ((n - 1 + p * α) / p) ^ p`. -/
theorem anisotropic_hardy_lp_prime_le_sharpConstLp {n : ℕ} (hn : 2 ≤ n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hβ : 0 ≤ β)
    (hC : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x, ‖projPrime n x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
        ∫ x, ‖projPrime n x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) :
    C ≤ (((n : ℝ) - 1 + p * α) / p) ^ p := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, hsupp, _, _, hlt⟩ :=
    anisotropic_hardy_lp_prime_sharp hn hp hα hβ hgt
  exact not_lt_of_ge (hC u hu hsupp) hlt

/-- Codimension-one `eLpNorm` sharpness of `(n - 1 + p * α) / p` for `2 ≤ n`, `1 ≤ p`,
`1 - n < p * α`, and `0 ≤ β`. -/
theorem anisotropic_hardy_lp_prime_sharp_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hβ : 0 ≤ β)
    (hC : ((n : ℝ) - 1 + p * α) / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n (n - 1) ∧
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projPrime n x‖ ^ (α + 1)) • gradient u x)
          (ENNReal.ofReal p) volume <
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projPrime n x‖ ^ α * u x) (ENNReal.ofReal p) volume := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simpa only [projPrime_def, hcast] using
    anisotropic_hardy_lp_general_sharp_eLpNorm hk1 hkn hp (by linarith) hβ (by rwa [hcast])

end SharpnessTheorems

end Papers.arxiv_2411_12322
