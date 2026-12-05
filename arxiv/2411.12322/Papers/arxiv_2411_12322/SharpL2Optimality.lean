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
# Sharpness of the General-$k$ and Codimension-One $L^2$ Anisotropic Hardy Constants

This module proves the optimality (sharpness) of the $L^2$ anisotropic Hardy constant
`sharpConstL2 n k α β` for all `1 ≤ k < n`, `0 < k + 2 * α`, and `-n < 2 * (α + β)`, together
with its codimension-one specializations (`k = n - 1`, `projPrime n`, `sharpConstL2Prime n α β`),
Remark 2.2 specializations (`α = β = -1 / 2`), and a genuine compactly supported $C^1$
counterexample to the printed general-codimension expression `mn2PrintedConst 3 1 0 0`,
corresponding to Section 2 (`main.tex`, lines 349–538) and
Section 5 (Theorem B, lines 728–748) of Xia Huang and Dong Ye,
*On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025,
DOI `10.1093/imrn/rnaf110`).

## Main declarations

* `anisotropic_hardy_l2_general_sharp`, `anisotropic_hardy_l2_general_le_sharpConstL2`,
  `anisotropic_hardy_l2_general_sharp_eLpNorm`: sharpness of `sharpConstL2 n k α β` for general
  `1 ≤ k < n` in integral and `eLpNorm` forms.
* `anisotropic_hardy_l2_sharp`, `anisotropic_hardy_l2_le_sharpConstL2Prime`,
  `anisotropic_hardy_l2_sharp_eLpNorm`: codimension-one sharpness (Theorem 1.1 optimality).
* `anisotropic_hardy_l2_neg_half_sharp`, `anisotropic_hardy_l2_three_neg_half_sharp`:
  Remark 2.2 sharpness at `α = β = -1 / 2` (`n ≥ 3` and `n = 3`).
* `mn2PrintedConst_counterexample_three_one_zero_zero`: explicit $C_c^1(\mathbb{R}^3)$
  counterexample showing the printed formula `\label{mn2}` fails at `(n, k, α, β) = (3, 1, 0, 0)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Cylindrical-Spherical Factorization and Radial Logarithmic Asymptotics -/

section SphericalFactorization

/-- Restricting Lebesgue volume to `anisotropicOpen n k` leaves it unchanged for `1 ≤ k ≤ n`. -/
private lemma restrict_anisotropicOpen_eq_self_l2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (anisotropicOpen n k) = volume := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn

/-- Product factorization in cylindrical-spherical coordinates for separable anisotropic weights
`‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖` when `1 ≤ k < n` and `-(k : ℝ) < A`. -/
private lemma integral_anisotropic_prod_factor_l2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {A B : ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g) (hA : -(k : ℝ) < A)
    (hR_int : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + A + B) * g r) (Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖projSub n k x‖ ^ A * ‖x‖ ^ B * g ‖x‖ =
        TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
          ((1 / 2) * Real.betaIntegral (((k : ℝ) + A) / 2) (((n : ℝ) - k) / 2)) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + A + B) * g r := by
  have hn1 : 1 ≤ n := (lt_of_le_of_lt hk1 hkn).le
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

/-- Integrability and uniform `-Real.log ε + O(1)` asymptotic for the $L^2$ radial cutoff integral
`∫ r in Ioi 0, r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ 2` when `-1 < b` and
`2 * a + b = -1`. -/
private lemma radial_log_cutoff_l2_integrable_and_asymp {a b : ℝ} (hb : -1 < b)
    (hab : 2 * a + b = -1) :
    (∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun r : ℝ ↦ r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ 2) (Ioi 0)) ∧
    ∃ K > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      |(∫ r in Ioi (0 : ℝ), r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ 2) +
          Real.log ε| ≤ K := by
  constructor
  · intro ε hε
    rw [show Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 from (Ioc_union_Ioi_eq_Ioi zero_le_two).symm]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · have hrb : IntegrableOn (fun r : ℝ ↦ r ^ b) (Icc 0 2) := by
        have hiv : IntervalIntegrable (fun r : ℝ ↦ r ^ b) volume 0 2 :=
          intervalIntegral.intervalIntegrable_rpow' hb
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two).mp hiv).congr_set_ae
          Ioc_ae_eq_Icc.symm
      have hcont : ContinuousOn (fun r : ℝ ↦ (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ 2)
          (Icc 0 2) := by
        have h1 : ContinuousOn (fun r : ℝ ↦ (r ^ 2 + ε ^ 2) ^ a) (Icc 0 2) :=
          ((continuousOn_id.pow 2).add continuousOn_const).rpow_const fun r _ ↦
            Or.inl (by positivity : r ^ 2 + ε ^ 2 ≠ 0)
        exact h1.mul (Real.continuous_dyadicCutoff.pow 2).continuousOn
      exact ((hrb.mul_continuousOn hcont isCompact_Icc).congr_fun
        (fun r _ ↦ by ring) measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · refine (integrableOn_zero (s := Ioi (2 : ℝ))).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Real.dyadicCutoff_eq_zero_of_le (le_of_lt hr)]
      ring
  · let ζ : ℝ → ℝ := fun r ↦ Real.dyadicCutoff |r| ^ 2
    have hζ_cont : Continuous ζ := (Real.continuous_dyadicCutoff.comp continuous_abs).pow 2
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
        rw [Real.dyadicCutoff_eq_zero_of_le habs]
        norm_num)
    have hζ_one : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = 1 := fun t ht ↦ by
      dsimp only [ζ]
      rw [abs_of_nonneg ht.1, Real.dyadicCutoff_eq_one_of_le ht.2, one_pow]
    obtain ⟨K, hK_pos, hK⟩ := lemma_log_cutoff_asymp_rpow_denom hb hab hζ_cont hζ_supp hζ_one
    refine ⟨K, hK_pos, fun ε hε ↦ ?_⟩
    have hε_pos : 0 < ε := hε.1
    have hsubst :
        ∫ r in Ioi (0 : ℝ), r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ 2 =
          ∫ t in Ioi (0 : ℝ), (t ^ 2 + 1) ^ a * t ^ b * ζ (ε * t) := by
      have hchg := integral_comp_mul_left_Ioi'
        (fun r : ℝ ↦ r ^ b * (r ^ 2 + ε ^ 2) ^ a * Real.dyadicCutoff r ^ 2) 0 hε_pos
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
            = ε ^ (1 : ℝ) * ε ^ (b + 2 * a) := by
              rw [Real.rpow_one, Real.rpow_add hε_pos]
          _ = ε ^ ((1 : ℝ) + (b + 2 * a)) := (Real.rpow_add hε_pos _ _).symm
          _ = 1 := by rw [show (1 : ℝ) + (b + 2 * a) = 0 by linarith, Real.rpow_zero]
      calc ε * (ε ^ b * t ^ b * (ε ^ (2 * a) * (t ^ 2 + 1) ^ a) * Real.dyadicCutoff (ε * t) ^ 2)
          = (ε * (ε ^ b * ε ^ (2 * a))) *
              ((t ^ 2 + 1) ^ a * t ^ b * Real.dyadicCutoff (ε * t) ^ 2) := by ring
        _ = (t ^ 2 + 1) ^ a * t ^ b * Real.dyadicCutoff (ε * t) ^ 2 := by rw [hε_cancel, one_mul]
    rw [hsubst]
    exact hK ε hε

end SphericalFactorization

/-! ### 2. Unexcised $L^2$ Test Profile, Gradient Identities, and Smooth Excision Limit -/

section TestProfile

/-- Unexcised anisotropic $L^2$ test profile
`v(x) = ‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖`. -/
private def l2TestProfile (n k : ℕ) (θ lam ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖

/-- `l2TestProfile n k θ lam ε` is `C¹` on `anisotropicOpen n k` for `0 < ε`. -/
private lemma contDiffOn_l2TestProfile {n k : ℕ} {θ lam ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (l2TestProfile n k θ lam ε) (anisotropicOpen n k) := by
  have h1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ θ)
      (anisotropicOpen n k) :=
    contDiffOn_norm_projSub_rpow n k θ
  have h2 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ regNorm n ε x ^ lam)
      (anisotropicOpen n k) :=
    (contDiff_regNorm_rpow hε lam).contDiffOn
  have h3 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.dyadicCutoff ‖x‖)
      (anisotropicOpen n k) :=
    (Real.contDiff_dyadicCutoff (n := (1 : ℕ∞))).comp_contDiffOn
      (contDiffOn_id.norm ℝ fun _ hx ↦ ne_zero_of_mem_anisotropicOpen hx)
  exact (h1.mul h2).mul h3

/-- Exact gradient of `l2TestProfile n k θ lam ε` at every `x ∈ anisotropicOpen n k`. -/
private lemma hasGradientAt_l2TestProfile {n k : ℕ} {θ lam ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    HasGradientAt (l2TestProfile n k θ lam ε)
      ((θ * ‖projSub n k x‖ ^ (θ - 2) * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖) •
          projSub n k x +
        (‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam *
            (lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
              deriv Real.dyadicCutoff ‖x‖ / ‖x‖)) • x) x := by
  have hx_ne : x ≠ 0 := ne_zero_of_mem_anisotropicOpen hx
  have hg1 := hasGradientAt_norm_projSub_rpow (n := n) (k := k) (a := θ) hx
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
  simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- Exact squared gradient norm of `l2TestProfile n k θ lam ε` inside `‖x‖ < 1`. -/
private lemma norm_gradient_l2TestProfile_sq_ball {n k : ℕ} {θ lam ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) (hx1 : ‖x‖ < 1) :
    ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2 =
      ‖projSub n k x‖ ^ (2 * θ - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ lam *
        (θ ^ 2 + lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
          2 * θ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hden : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hgrad := (hasGradientAt_l2TestProfile (k := k) (θ := θ) (lam := lam) hε hx).gradient
  rw [Real.dyadicCutoff_eq_one_of_le hx1.le, Real.deriv_dyadicCutoff_eq_zero_of_le_one hx1.le,
    mul_one, mul_one, zero_div, add_zero] at hgrad
  rw [hgrad, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_projSub_self, mul_pow, mul_pow,
    sq_abs, sq_abs]
  have hreg_sq : (regNorm n ε x ^ lam) ^ 2 = (‖x‖ ^ 2 + ε ^ 2) ^ lam := by
    rw [regNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hden.le,
      ← Real.rpow_two, ← Real.rpow_mul hden.le]
    congr 1; ring
  have hs1 : (‖projSub n k x‖ ^ (θ - 2)) ^ 2 * ‖projSub n k x‖ ^ 2 =
      ‖projSub n k x‖ ^ (2 * θ - 2) := by
    rw [← Real.rpow_two (‖projSub n k x‖ ^ (θ - 2)), ← Real.rpow_mul hs.le,
      ← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
    congr 1; ring
  have hs2 : ‖projSub n k x‖ ^ (θ - 2) * ‖projSub n k x‖ ^ θ * ‖projSub n k x‖ ^ 2 =
      ‖projSub n k x‖ ^ (2 * θ - 2) * ‖projSub n k x‖ ^ 2 := by
    rw [← Real.rpow_add hs]
    congr 2; ring
  have hs3 : (‖projSub n k x‖ ^ θ) ^ 2 = ‖projSub n k x‖ ^ (2 * θ - 2) * ‖projSub n k x‖ ^ 2 := by
    rw [← Real.rpow_two (‖projSub n k x‖ ^ θ), ← Real.rpow_mul hs.le,
      ← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
    congr 1; ring
  calc (θ * ‖projSub n k x‖ ^ (θ - 2) * regNorm n ε x ^ lam) ^ 2 * ‖projSub n k x‖ ^ 2 +
        2 * ((θ * ‖projSub n k x‖ ^ (θ - 2) * regNorm n ε x ^ lam) *
          ((‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam * (lam / (‖x‖ ^ 2 + ε ^ 2))) *
            ‖projSub n k x‖ ^ 2)) +
        (‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam * (lam / (‖x‖ ^ 2 + ε ^ 2))) ^ 2 * ‖x‖ ^ 2
      = θ ^ 2 * ((‖projSub n k x‖ ^ (θ - 2)) ^ 2 * ‖projSub n k x‖ ^ 2) *
            (regNorm n ε x ^ lam) ^ 2 +
          2 * θ * lam * (‖projSub n k x‖ ^ (θ - 2) * ‖projSub n k x‖ ^ θ * ‖projSub n k x‖ ^ 2) *
            (regNorm n ε x ^ lam) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) +
          lam ^ 2 * (‖projSub n k x‖ ^ θ) ^ 2 * (regNorm n ε x ^ lam) ^ 2 * ‖x‖ ^ 2 /
            (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by field_simp [hden.ne']
    _ = ‖projSub n k x‖ ^ (2 * θ - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ lam *
          (θ ^ 2 + lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
            2 * θ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
        rw [hs1, hs2, hs3, hreg_sq]; ring

/-- Vanishing of `gradient (l2TestProfile n k θ lam ε) x` for `2 ≤ ‖x‖`. -/
private lemma gradient_l2TestProfile_eq_zero_of_two_le {n k : ℕ} {θ lam ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) (hx2 : 2 ≤ ‖x‖) :
    gradient (l2TestProfile n k θ lam ε) x = 0 := by
  rw [(hasGradientAt_l2TestProfile (k := k) (θ := θ) (lam := lam) hε hx).gradient,
    Real.dyadicCutoff_eq_zero_of_le hx2, Real.deriv_dyadicCutoff_eq_zero_of_two_le hx2]
  simp

/-- Uniform gradient norm bound for `l2TestProfile n k θ lam ε` on the annulus `1 ≤ ‖x‖ < 2`,
independent of `ε > 0`, whenever `lam ≤ 0`. -/
private lemma norm_gradient_l2TestProfile_annulus_le {n k : ℕ} {θ lam ε M_cut : ℝ}
    (hε : 0 < ε) (hlam : lam ≤ 0) (hM_cut : ∀ r : ℝ, |deriv Real.dyadicCutoff r| ≤ M_cut)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k)
    (hx1 : 1 ≤ ‖x‖) (hx2 : ‖x‖ < 2) :
    ‖gradient (l2TestProfile n k θ lam ε) x‖ ≤
      (|θ| + 4 * (|lam| + M_cut)) * ‖projSub n k x‖ ^ (θ - 1) := by
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hM0 : 0 ≤ M_cut := le_trans (abs_nonneg _) (hM_cut 0)
  have hreg_ge : (1 : ℝ) ≤ regNorm n ε x := le_trans hx1 (norm_le_regNorm n ε x)
  have hreg_le : regNorm n ε x ^ lam ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hreg_ge hlam
  have hreg_nn : 0 ≤ regNorm n ε x ^ lam := Real.rpow_nonneg (regNorm_pos hε x).le lam
  have hden_ge : (1 : ℝ) ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hden_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := lt_of_lt_of_le zero_lt_one hden_ge
  rw [(hasGradientAt_l2TestProfile (k := k) (θ := θ) (lam := lam) hε hx).gradient]
  set c₁ := θ * ‖projSub n k x‖ ^ (θ - 2) * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖
  set c₂ := ‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam *
    (lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ + deriv Real.dyadicCutoff ‖x‖ / ‖x‖)
  have htri : ‖c₁ • projSub n k x + c₂ • x‖ ≤ |c₁| * ‖projSub n k x‖ + |c₂| * ‖x‖ := by
    calc ‖c₁ • projSub n k x + c₂ • x‖
        ≤ ‖c₁ • projSub n k x‖ + ‖c₂ • x‖ := norm_add_le _ _
      _ = |c₁| * ‖projSub n k x‖ + |c₂| * ‖x‖ := by simp only [norm_smul, Real.norm_eq_abs]
  have hc₁_bd : |c₁| * ‖projSub n k x‖ ≤ |θ| * ‖projSub n k x‖ ^ (θ - 1) := by
    dsimp only [c₁]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_nonneg hreg_nn,
      abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
    have hpow : ‖projSub n k x‖ ^ (θ - 2) * ‖projSub n k x‖ = ‖projSub n k x‖ ^ (θ - 1) := by
      rw [← Real.rpow_add_one hs.ne']; congr 1; ring
    have hprod_le : regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖ ≤ 1 := by
      calc regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖
          ≤ 1 * 1 := mul_le_mul hreg_le (Real.dyadicCutoff_le_one _)
            (Real.dyadicCutoff_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |θ| * ‖projSub n k x‖ ^ (θ - 2) * regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖ *
            ‖projSub n k x‖
        = |θ| * (‖projSub n k x‖ ^ (θ - 2) * ‖projSub n k x‖) *
            (regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖) := by ring
      _ = |θ| * ‖projSub n k x‖ ^ (θ - 1) * (regNorm n ε x ^ lam * Real.dyadicCutoff ‖x‖) := by
            rw [hpow]
      _ ≤ |θ| * ‖projSub n k x‖ ^ (θ - 1) * 1 :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = |θ| * ‖projSub n k x‖ ^ (θ - 1) := mul_one _
  have hc₂_bd : |c₂| * ‖x‖ ≤ 4 * (|lam| + M_cut) * ‖projSub n k x‖ ^ (θ - 1) := by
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
    have hs_split : ‖projSub n k x‖ ^ θ = ‖projSub n k x‖ ^ (θ - 1) * ‖projSub n k x‖ := by
      rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
    have hsr : ‖projSub n k x‖ * ‖x‖ ≤ 4 := by
      have hs2 : ‖projSub n k x‖ ≤ 2 := (norm_projSub_le n k x).trans hx2.le
      nlinarith [norm_nonneg (projSub n k x), norm_nonneg x]
    calc ‖projSub n k x‖ ^ θ * regNorm n ε x ^ lam *
            |lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
              deriv Real.dyadicCutoff ‖x‖ / ‖x‖| * ‖x‖
        ≤ ‖projSub n k x‖ ^ θ * 1 * (|lam| + M_cut) * ‖x‖ := by
            have hinner : regNorm n ε x ^ lam *
                |lam / (‖x‖ ^ 2 + ε ^ 2) * Real.dyadicCutoff ‖x‖ +
                  deriv Real.dyadicCutoff ‖x‖ / ‖x‖| ≤ 1 * (|lam| + M_cut) :=
              mul_le_mul hreg_le hbr (abs_nonneg _) zero_le_one
            have h1 := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hs.le θ)
            have h2 := mul_le_mul_of_nonneg_right h1 hr.le
            linarith
      _ = (|lam| + M_cut) * ‖projSub n k x‖ ^ (θ - 1) * (‖projSub n k x‖ * ‖x‖) := by
            rw [hs_split]; ring
      _ ≤ (|lam| + M_cut) * ‖projSub n k x‖ ^ (θ - 1) * 4 :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
      _ = 4 * (|lam| + M_cut) * ‖projSub n k x‖ ^ (θ - 1) := by ring
  linarith

/-- Smooth excision limit (`δ → 0⁺`) for `u_δ = l2TestProfile n k θ lam ε * excisionCutoff n k δ`:
each `u_δ` belongs to `C_c^1(anisotropicOpen n k)`, and both the weighted $L^2$ and weighted
gradient energies converge to those of `l2TestProfile n k θ lam ε`. -/
private lemma l2TestProfile_excision_tendsto {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {α β θ lam ε : ℝ} (hε : 0 < ε)
    (hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * l2TestProfile n k θ lam ε x ^ 2))
    (hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
        ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2)) :
    let v := l2TestProfile n k θ lam ε
    (∀ δ : ℝ, 0 < δ →
      ContDiff ℝ 1 (fun x ↦ v x * excisionCutoff n k δ x) ∧
      HasCompactSupport (fun x ↦ v x * excisionCutoff n k δ x) ∧
      tsupport (fun x ↦ v x * excisionCutoff n k δ x) ⊆ anisotropicOpen n k) ∧
    Tendsto (fun δ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * (v x * excisionCutoff n k δ x) ^ 2)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2)) ∧
    Tendsto (fun δ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
          ‖gradient (fun y ↦ v y * excisionCutoff n k δ y) x‖ ^ 2)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2)) := by
  set v : EuclideanSpace ℝ (Fin n) → ℝ := l2TestProfile n k θ lam ε
  have hv_cd : ContDiffOn ℝ 1 v (anisotropicOpen n k) := contDiffOn_l2TestProfile hε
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
        dsimp only [v, l2TestProfile]
        rw [Real.dyadicCutoff_eq_zero_of_le hge]
        ring)
    exact ⟨hcd, hsupp, hsub⟩
  refine ⟨hreg, ?_, ?_⟩
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2) ?_ ?_ hint_u ?_
    · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
      have hcont := (hreg δ hδ).1.continuous
      exact ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const _).mul
        (continuous_norm.measurable.pow_const _)).mul
        (hcont.pow 2).measurable).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun δ _ ↦ Filter.Eventually.of_forall fun x ↦ ?_
      have hw_nn : 0 ≤ ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn (sq_nonneg _)), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hcut_sq : excisionCutoff n k δ x ^ 2 ≤ 1 := by
        have h0 := excisionCutoff_nonneg n k δ x
        have h1 := excisionCutoff_le_one n k δ x
        nlinarith
      nlinarith [sq_nonneg (v x)]
    · filter_upwards [hae] with x hx
      have hpos : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
      have hcut : Tendsto (fun δ : ℝ ↦ excisionCutoff n k δ x) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ
        exact (excisionCutoff_eq_one_of_le hδ.1 (by linarith [hδ.2])).symm
      have h1 := ((tendsto_const_nhds (x := v x)).mul hcut).pow 2
      simpa only [mul_one] using tendsto_const_nhds.mul h1
  · obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
    let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      2 * (‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2) +
        2 * (2 * M) ^ 2 * (‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2)
    have hdom_int : Integrable dom := (hint_g.const_mul _).add (hint_u.const_mul _)
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
      have hcd := (hreg δ hδ).1
      exact ((((continuous_norm.comp (projSub n k).continuous).measurable.pow_const _).mul
        (continuous_norm.measurable.pow_const _)).mul
        ((hcd.continuous_gradient one_ne_zero).norm.pow 2).measurable).aestronglyMeasurable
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
      have hw_nn : 0 ≤ ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn (sq_nonneg _)), hgrad_prod]
      have htri : ‖excisionCutoff n k δ x • gradient v x +
            v x • gradient (excisionCutoff n k δ) x‖ ^ 2 ≤
          2 * ‖excisionCutoff n k δ x • gradient v x‖ ^ 2 +
            2 * ‖v x • gradient (excisionCutoff n k δ) x‖ ^ 2 := by
        have h1 := norm_add_le (excisionCutoff n k δ x • gradient v x)
          (v x • gradient (excisionCutoff n k δ) x)
        have h2 : (‖excisionCutoff n k δ x • gradient v x‖ +
            ‖v x • gradient (excisionCutoff n k δ) x‖) ^ 2 ≤
            2 * ‖excisionCutoff n k δ x • gradient v x‖ ^ 2 +
              2 * ‖v x • gradient (excisionCutoff n k δ) x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖excisionCutoff n k δ x • gradient v x‖ -
            ‖v x • gradient (excisionCutoff n k δ) x‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      have hterm1 : ‖excisionCutoff n k δ x • gradient v x‖ ^ 2 ≤ ‖gradient v x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (excisionCutoff_nonneg n k δ x), mul_pow]
        have hcut_sq : excisionCutoff n k δ x ^ 2 ≤ 1 := by
          have h0 := excisionCutoff_nonneg n k δ x
          have h1 := excisionCutoff_le_one n k δ x
          nlinarith
        nlinarith [sq_nonneg ‖gradient v x‖]
      have hterm2 : ‖projSub n k x‖ ^ (2 * α + 2) *
            ‖v x • gradient (excisionCutoff n k δ) x‖ ^ 2 ≤
          (2 * M) ^ 2 * (‖projSub n k x‖ ^ (2 * α) * v x ^ 2) := by
        have hsplit : ‖projSub n k x‖ ^ (2 * α + 2) =
            ‖projSub n k x‖ ^ (2 * α) * ‖projSub n k x‖ ^ 2 := by
          rw [← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
        rw [hsplit, mul_assoc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hcol : ‖projSub n k x‖ * ‖gradient (excisionCutoff n k δ) x‖ ≤ 2 * M :=
          (norm_projSub_mul_norm_gradient_excisionCutoff_le hδ x).trans
            (mul_le_mul_of_nonneg_left (hM _) (by norm_num))
        have hcol2 : ‖projSub n k x‖ ^ 2 * ‖gradient (excisionCutoff n k δ) x‖ ^ 2 ≤
            (2 * M) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hs.le (norm_nonneg _)) hcol 2
        calc ‖projSub n k x‖ ^ (2 * α) *
              (‖projSub n k x‖ ^ 2 * (v x ^ 2 * ‖gradient (excisionCutoff n k δ) x‖ ^ 2))
            = (‖projSub n k x‖ ^ 2 * ‖gradient (excisionCutoff n k δ) x‖ ^ 2) *
                (‖projSub n k x‖ ^ (2 * α) * v x ^ 2) := by ring
          _ ≤ (2 * M) ^ 2 * (‖projSub n k x‖ ^ (2 * α) * v x ^ 2) :=
              mul_le_mul_of_nonneg_right hcol2
                (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _))
      have hr_nn : 0 ≤ ‖x‖ ^ (2 * β) := Real.rpow_nonneg (norm_nonneg _) _
      calc ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
            ‖excisionCutoff n k δ x • gradient v x + v x • gradient (excisionCutoff n k δ) x‖ ^ 2
          ≤ ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
              (2 * ‖excisionCutoff n k δ x • gradient v x‖ ^ 2 +
                2 * ‖v x • gradient (excisionCutoff n k δ) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htri hw_nn
        _ = 2 * (‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
              ‖excisionCutoff n k δ x • gradient v x‖ ^ 2) +
            2 * ‖x‖ ^ (2 * β) *
              (‖projSub n k x‖ ^ (2 * α + 2) *
                ‖v x • gradient (excisionCutoff n k δ) x‖ ^ 2) := by ring
        _ ≤ 2 * (‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2) +
            2 * ‖x‖ ^ (2 * β) *
              ((2 * M) ^ 2 * (‖projSub n k x‖ ^ (2 * α) * v x ^ 2)) := by gcongr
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

/-- Pointwise domination of the weighted squared gradient of `l2TestProfile` on
`anisotropicOpen n k` by the leading ball terms plus an annulus indicator bound. -/
private lemma l2TestProfile_weighted_grad_le_dom {n k : ℕ}
    {α β θ lam ε M_cut : ℝ} (hθ_neg : θ < 0) (hlam_neg : lam < 0) (hε_pos : 0 < ε)
    (hM_cut : ∀ r : ℝ, |deriv Real.dyadicCutoff r| ≤ M_cut)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    let A := 2 * (α + θ)
    let B := 2 * β
    let g_ε : ℝ → ℝ := fun r ↦ (r ^ 2 + ε ^ 2) ^ lam * Real.dyadicCutoff r ^ 2
    let B_ann := (|θ| + 4 * (|lam| + M_cut)) ^ 2
    ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
        ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2 ≤
      θ ^ 2 * (‖projSub n k x‖ ^ A * ‖x‖ ^ B * g_ε ‖x‖) +
        (lam ^ 2 + 2 * θ * lam) * (‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * g_ε ‖x‖) +
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
          (fun y ↦ B_ann * (‖projSub n k y‖ ^ A * ‖y‖ ^ B)) x := by
  intro A B g_ε B_ann
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
  have hden_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hθlam_pos : 0 < θ * lam := mul_pos_of_neg_of_neg hθ_neg hlam_neg
  have hcross_nn : 0 ≤ lam ^ 2 + 2 * θ * lam := by linarith [sq_nonneg lam, hθlam_pos]
  have hB_ann_nn : 0 ≤ B_ann := sq_nonneg _
  have hgε_nn : 0 ≤ g_ε ‖x‖ :=
    mul_nonneg (Real.rpow_nonneg hden_pos.le _) (sq_nonneg _)
  have hf0_nn : 0 ≤ θ ^ 2 * (‖projSub n k x‖ ^ A * ‖x‖ ^ B * g_ε ‖x‖) :=
    mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _)) hgε_nn)
  have hf2_nn : 0 ≤ (lam ^ 2 + 2 * θ * lam) *
      (‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * g_ε ‖x‖) :=
    mul_nonneg hcross_nn
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _)) hgε_nn)
  have hind_nn : 0 ≤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
      (fun y ↦ B_ann * (‖projSub n k y‖ ^ A * ‖y‖ ^ B)) x :=
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hB_ann_nn
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))) x
  have hs_comb : ‖projSub n k x‖ ^ (2 * α + 2) * ‖projSub n k x‖ ^ (2 * θ - 2) =
      ‖projSub n k x‖ ^ A := by
    rw [← Real.rpow_add hs]; congr 1; dsimp only [A]; ring
  by_cases hx1 : ‖x‖ < 1
  · have hgrad_sq := norm_gradient_l2TestProfile_sq_ball (k := k) (θ := θ) (lam := lam)
      hε_pos hx hx1
    have hr4_le : ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤
        ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
        nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hr2_le : ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
        ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr) (by linarith [sq_nonneg ε])
    have hbr_le :
        θ ^ 2 + lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
          2 * θ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
        θ ^ 2 + (lam ^ 2 + 2 * θ * lam) * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) := by
      have h1 : lam ^ 2 * ‖projSub n k x‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤
          lam ^ 2 * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) := by
        rw [mul_assoc (lam ^ 2), mul_div_assoc (lam ^ 2)]
        exact mul_le_mul_of_nonneg_left hr4_le (sq_nonneg _)
      have h2 : 2 * θ * lam * ‖projSub n k x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
          2 * θ * lam * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) := by
        rw [mul_div_assoc (2 * θ * lam)]
        exact mul_le_mul_of_nonneg_left hr2_le (by linarith)
      linarith
    have hgε_ball : g_ε ‖x‖ = (‖x‖ ^ 2 + ε ^ 2) ^ lam := by
      dsimp only [g_ε]
      rw [Real.dyadicCutoff_eq_one_of_le hx1.le, one_pow, mul_one]
    have hs2_comb : ‖projSub n k x‖ ^ A * ‖projSub n k x‖ ^ 2 = ‖projSub n k x‖ ^ (A + 2) := by
      rw [← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs]
    have hr2_comb : ‖x‖ ^ B / ‖x‖ ^ 2 = ‖x‖ ^ (B - 2) := by
      rw [Real.rpow_sub hr, Real.rpow_two]
    have hfac_nn : 0 ≤ ‖projSub n k x‖ ^ A * ‖x‖ ^ B * (‖x‖ ^ 2 + ε ^ 2) ^ lam :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hden_pos.le _)
    have hmain : ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
          ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2 ≤
        θ ^ 2 * (‖projSub n k x‖ ^ A * ‖x‖ ^ B * g_ε ‖x‖) +
          (lam ^ 2 + 2 * θ * lam) *
            (‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * g_ε ‖x‖) := by
      rw [hgrad_sq, hgε_ball]
      have hrew1 : ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ B *
            (‖projSub n k x‖ ^ (2 * θ - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ lam) =
          ‖projSub n k x‖ ^ A * ‖x‖ ^ B * (‖x‖ ^ 2 + ε ^ 2) ^ lam := by
        rw [← hs_comb]; ring
      have hrew2 : (‖projSub n k x‖ ^ A * ‖x‖ ^ B * (‖x‖ ^ 2 + ε ^ 2) ^ lam) *
            (θ ^ 2 + (lam ^ 2 + 2 * θ * lam) * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) =
          θ ^ 2 * (‖projSub n k x‖ ^ A * ‖x‖ ^ B * (‖x‖ ^ 2 + ε ^ 2) ^ lam) +
            (lam ^ 2 + 2 * θ * lam) *
              (‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ lam) := by
        rw [← hs2_comb, ← hr2_comb]; ring
      change ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ B * _ ≤ _
      rw [← mul_assoc, hrew1, ← hrew2]
      exact mul_le_mul_of_nonneg_left hbr_le hfac_nn
    linarith
  · push Not at hx1
    by_cases hx2 : ‖x‖ < 2
    · have hgrad_bd := norm_gradient_l2TestProfile_annulus_le (k := k) (θ := θ) hε_pos hlam_neg.le
        hM_cut hx hx1 hx2
      have hgrad_sq : ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2 ≤
          B_ann * ‖projSub n k x‖ ^ (2 * θ - 2) := by
        calc ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2
            ≤ ((|θ| + 4 * (|lam| + M_cut)) * ‖projSub n k x‖ ^ (θ - 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hgrad_bd 2
          _ = B_ann * (‖projSub n k x‖ ^ (θ - 1)) ^ 2 := mul_pow _ _ 2
          _ = B_ann * ‖projSub n k x‖ ^ (2 * θ - 2) := by
              rw [← Real.rpow_two (‖projSub n k x‖ ^ (θ - 1)), ← Real.rpow_mul hs.le]
              congr 2; ring
      have hmem2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx2
      have hann : ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
            ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2 ≤
          B_ann * (‖projSub n k x‖ ^ A * ‖x‖ ^ B) := by
        change ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ B * _ ≤ _
        calc ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ B *
              ‖gradient (l2TestProfile n k θ lam ε) x‖ ^ 2
            ≤ ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ B *
                (B_ann * ‖projSub n k x‖ ^ (2 * θ - 2)) :=
              mul_le_mul_of_nonneg_left hgrad_sq
                (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
          _ = B_ann * ((‖projSub n k x‖ ^ (2 * α + 2) * ‖projSub n k x‖ ^ (2 * θ - 2)) *
                ‖x‖ ^ B) := by ring
          _ = B_ann * (‖projSub n k x‖ ^ A * ‖x‖ ^ B) := by rw [hs_comb]
      rw [Set.indicator_of_mem hmem2]
      linarith
    · push Not at hx2
      rw [gradient_l2TestProfile_eq_zero_of_two_le hε_pos hx hx2, norm_zero,
        zero_pow two_ne_zero, mul_zero]
      linarith

end TestProfile

/-! ### 3. Unified Parameter-to-Sharpness Engine and General-$k$ Sharpness Theorems -/

section GeneralL2Sharpness

/-- Core sharpness engine: for any negative exponents `(θ, lam)` satisfying the spherical
integrability conditions `-(k : ℝ) < 2 * (α + θ)`, `-1 < (n : ℝ) - 1 + 2 * (α + θ) + 2 * β`,
and the critical logarithmic scaling `2 * lam + ((n : ℝ) - 1 + 2 * (α + θ) + 2 * β) = -1`,
every `C` strictly above the leading Rayleigh coefficient
`θ ^ 2 + (lam ^ 2 + 2 * θ * lam) * ((k + 2 * (α + θ)) / (n + 2 * (α + θ)))`
is violated by a smooth compactly supported function `u ∈ C_c^1(anisotropicOpen n k)`. -/
private lemma anisotropic_hardy_l2_sharp_from_params {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {α β θ lam C : ℝ} (hθ_neg : θ < 0) (hlam_neg : lam < 0)
    (hA_gt : -(k : ℝ) < 2 * (α + θ))
    (hb_gt : -1 < (n : ℝ) - 1 + 2 * (α + θ) + 2 * β)
    (hab_eq : 2 * lam + ((n : ℝ) - 1 + 2 * (α + θ) + 2 * β) = -1)
    (hcoeff_lt :
      θ ^ 2 + (lam ^ 2 + 2 * θ * lam) *
        (((k : ℝ) + 2 * (α + θ)) / ((k : ℝ) + 2 * (α + θ) + ((n : ℝ) - k))) < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n k ∧
      0 < (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) ∧
      (∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2) <
        C * (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) := by
  set d : ℝ := (n : ℝ) - k
  have hd_pos : 0 < d := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  set A : ℝ := 2 * (α + θ)
  set B : ℝ := 2 * β
  set b_rad : ℝ := (n : ℝ) - 1 + A + B
  set kA : ℝ := (k : ℝ) + A
  have hkA_pos : 0 < kA := by dsimp only [kA, A]; linarith
  set coeff : ℝ := θ ^ 2 + (lam ^ 2 + 2 * θ * lam) * (kA / (kA + d))
  set η : ℝ := C - coeff
  have hη_pos : 0 < η := sub_pos.mpr hcoeff_lt
  -- Radial logarithmic asymptotic and ε-independent annulus bound
  obtain ⟨hR_int_all, K_log, hK_log_pos, hK_log⟩ :=
    radial_log_cutoff_l2_integrable_and_asymp hb_gt hab_eq
  obtain ⟨M_cut, hM_cut0, hM_cut⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  set B_ann : ℝ := (|θ| + 4 * (|lam| + M_cut)) ^ 2
  have hB_ann_nn : 0 ≤ B_ann := sq_nonneg _
  have hw_ball2 : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ A * ‖x‖ ^ B)
      (Metric.ball 0 2) :=
    (integrableOn_anisotropic_weight_ball_iff hk1 hkn two_pos).mpr ⟨hA_gt, by linarith⟩
  set C_ann : ℝ := B_ann *
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖projSub n k x‖ ^ A * ‖x‖ ^ B
  have hC_ann_nn : 0 ≤ C_ann :=
    mul_nonneg hB_ann_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  set c_ang : ℝ :=
    TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
      ((1 / 2) * Real.betaIntegral (kA / 2) (d / 2))
  have hc_ang_pos : 0 < c_ang := by
    have h1 := TauCeti.roundSphereVolume_pos (k - 1)
    have h2 := TauCeti.roundSphereVolume_pos (n - k - 1)
    have h3 := Real.betaIntegral_pos (div_pos hkA_pos two_pos) (div_pos hd_pos two_pos)
    positivity
  -- Explicit choice of ε ∈ (0, 1)
  set T : ℝ := K_log + (C_ann + 1) / (c_ang * η) + 1
  have hT_pos : 0 < T := by positivity
  set ε : ℝ := Real.exp (-T)
  have hε_pos : 0 < ε := Real.exp_pos (-T)
  have hε_lt_one : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT_pos)
  have hlog_ε : -Real.log ε = T := by
    dsimp only [ε]
    rw [Real.log_exp, neg_neg]
  -- Evaluate the denominator and angular-perturbation integrals at this ε
  let g_ε : ℝ → ℝ := fun r ↦ (r ^ 2 + ε ^ 2) ^ lam * Real.dyadicCutoff r ^ 2
  have hg_meas : Measurable g_ε :=
    (((measurable_id.pow_const 2).add measurable_const).pow_const lam).mul
      (Real.continuous_dyadicCutoff.pow 2).measurable
  have hR_int : IntegrableOn (fun r : ℝ ↦ r ^ b_rad * g_ε r) (Ioi 0) := by
    simpa only [g_ε, mul_assoc] using hR_int_all ε hε_pos
  have hfac0 := integral_anisotropic_prod_factor_l2 hk1 hkn
    (A := A) (B := B) hg_meas hA_gt (by simpa only [b_rad] using hR_int)
  have hfac2 := integral_anisotropic_prod_factor_l2 hk1 hkn
    (A := A + 2) (B := B - 2) hg_meas (by linarith)
    (by
      have heq : (n : ℝ) - 1 + (A + 2) + (B - 2) = b_rad := by dsimp only [b_rad]; ring
      simpa only [heq] using hR_int)
  set v : EuclideanSpace ℝ (Fin n) → ℝ := l2TestProfile n k θ lam ε
  have hres : volume.restrict (anisotropicOpen n k) = volume :=
    restrict_anisotropicOpen_eq_self_l2 hk1 hkn.le
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ anisotropicOpen n k := by
    rw [ae_iff]
    simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn.le
  -- Identify weighted L² integrand of v with f_0 a.e.
  have hdenom_ae :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ A * ‖x‖ ^ B * g_ε ‖x‖ := by
    filter_upwards [hae] with x hx
    have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
    have hden_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
    dsimp only [v, l2TestProfile, g_ε, A, B]
    rw [mul_pow, mul_pow]
    have hs_sq : (‖projSub n k x‖ ^ θ) ^ 2 = ‖projSub n k x‖ ^ (2 * θ) := by
      rw [← Real.rpow_two (‖projSub n k x‖ ^ θ), ← Real.rpow_mul hs.le, mul_comm]
    have hreg_sq : (regNorm n ε x ^ lam) ^ 2 = (‖x‖ ^ 2 + ε ^ 2) ^ lam := by
      rw [regNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hden_pos.le,
        ← Real.rpow_two, ← Real.rpow_mul hden_pos.le]
      congr 1; ring
    have hs_comb : ‖projSub n k x‖ ^ (2 * α) * ‖projSub n k x‖ ^ (2 * θ) =
        ‖projSub n k x‖ ^ (2 * (α + θ)) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    rw [hs_sq, hreg_sq]
    calc ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) *
            (‖projSub n k x‖ ^ (2 * θ) * (‖x‖ ^ 2 + ε ^ 2) ^ lam * Real.dyadicCutoff ‖x‖ ^ 2)
        = (‖projSub n k x‖ ^ (2 * α) * ‖projSub n k x‖ ^ (2 * θ)) * ‖x‖ ^ (2 * β) *
            ((‖x‖ ^ 2 + ε ^ 2) ^ lam * Real.dyadicCutoff ‖x‖ ^ 2) := by ring
      _ = ‖projSub n k x‖ ^ (2 * (α + θ)) * ‖x‖ ^ (2 * β) *
            ((‖x‖ ^ 2 + ε ^ 2) ^ lam * Real.dyadicCutoff ‖x‖ ^ 2) := by rw [hs_comb]
  have hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2) :=
    hfac0.1.congr hdenom_ae.symm
  set I_rad : ℝ := ∫ r in Ioi (0 : ℝ), r ^ b_rad * g_ε r
  set Denom : ℝ := ∫ x : EuclideanSpace ℝ (Fin n),
    ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2
  have hDenom_eq : Denom = c_ang * I_rad := by
    dsimp only [Denom, I_rad, c_ang, kA, d]
    rw [integral_congr_ae hdenom_ae, hfac0.2]
  have hI_rad_gt : (C_ann + 1) / (c_ang * η) < I_rad := by
    have hbd := hK_log ε ⟨hε_pos, hε_lt_one⟩
    have hI_eq : I_rad = ∫ r in Ioi (0 : ℝ),
        r ^ b_rad * (r ^ 2 + ε ^ 2) ^ lam * Real.dyadicCutoff r ^ 2 := by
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
  have hC_ann_lt : C_ann < η * Denom := by
    rw [hDenom_eq]
    have hmul := mul_lt_mul_of_pos_left hI_rad_gt (mul_pos hc_ang_pos hη_pos)
    have hne : c_ang * η ≠ 0 := by positivity
    have hlhs : c_ang * η * ((C_ann + 1) / (c_ang * η)) = C_ann + 1 := by field_simp [hne]
    rw [hlhs] at hmul
    linarith
  -- Compute integral of the angular perturbation term f_2
  have hInt_f2 :
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * g_ε ‖x‖ =
        (kA / (kA + d)) * Denom := by
    rw [hfac2.2, hDenom_eq]
    have harg : ((k : ℝ) + (A + 2)) / 2 = kA / 2 + 1 := by dsimp only [kA]; ring
    have hrad_eq :
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + (A + 2) + (B - 2)) * g_ε r = I_rad := by
      dsimp only [I_rad, b_rad]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by congr 2; ring
    rw [harg, hrad_eq, Real.betaIntegral_add_one_left (div_pos hkA_pos two_pos)
      (div_pos hd_pos two_pos)]
    dsimp only [c_ang, d]
    have hne : kA + ((n : ℝ) - k) ≠ 0 := by linarith
    field_simp [hne]
  -- Pointwise global dominator for the weighted gradient integrand of v
  let dom_g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    θ ^ 2 * (‖projSub n k x‖ ^ A * ‖x‖ ^ B * g_ε ‖x‖) +
      (lam ^ 2 + 2 * θ * lam) * (‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * g_ε ‖x‖) +
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
        (fun y ↦ B_ann * (‖projSub n k y‖ ^ A * ‖y‖ ^ B)) x
  have hind_int : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
      (fun y ↦ B_ann * (‖projSub n k y‖ ^ A * ‖y‖ ^ B))) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hw_ball2.const_mul B_ann)
  have hdom_g_int : Integrable dom_g :=
    ((hfac0.1.const_mul (θ ^ 2)).add (hfac2.1.const_mul (lam ^ 2 + 2 * θ * lam))).add hind_int
  have hdom_g_pt : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2 ≤ dom_g x := by
    filter_upwards [hae] with x hx
    exact l2TestProfile_weighted_grad_le_dom hθ_neg hlam_neg hε_pos hM_cut hx
  have hmeas_g : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2) volume := by
    rw [← hres]
    have hgrad_cont : ContinuousOn (gradient v) (anisotropicOpen n k) := by
      have hfd := (contDiffOn_l2TestProfile (n := n) (k := k) (θ := θ) (lam := lam)
        hε_pos).continuousOn_fderiv_of_isOpen (isOpen_anisotropicOpen n k) le_rfl
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn hfd
    have hcont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2)
        (anisotropicOpen n k) :=
      ((contDiffOn_norm_projSub_rpow (m := 0) n k _).continuousOn.mul
        (contDiffOn_norm_rpow_anisotropic (m := 0) n k _).continuousOn).mul
        (hgrad_cont.norm.pow 2)
    exact hcont.aestronglyMeasurable (isOpen_anisotropicOpen n k).measurableSet
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2) := by
    refine hdom_g_int.mono' hmeas_g ?_
    filter_upwards [hdom_g_pt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (sq_nonneg _))]
    exact hx
  -- Strict inequality for the unexcised profile v
  have hv_strict :
      (∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2) <
        C * Denom := by
    have h1 := integral_mono_ae hint_g hdom_g_int hdom_g_pt
    have hdom_eval : ∫ x, dom_g x = coeff * Denom + C_ann := by
      have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          θ ^ 2 * (‖projSub n k x‖ ^ A * ‖x‖ ^ B * g_ε ‖x‖) +
            (lam ^ 2 + 2 * θ * lam) * (‖projSub n k x‖ ^ (A + 2) * ‖x‖ ^ (B - 2) * g_ε ‖x‖)) :=
        (hfac0.1.const_mul (θ ^ 2)).add (hfac2.1.const_mul (lam ^ 2 + 2 * θ * lam))
      dsimp only [dom_g, coeff, C_ann]
      rw [integral_add h12 hind_int,
        integral_add (hfac0.1.const_mul (θ ^ 2)) (hfac2.1.const_mul (lam ^ 2 + 2 * θ * lam)),
        integral_const_mul, integral_const_mul,
        ← integral_congr_ae hdenom_ae, hInt_f2,
        integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
      ring
    rw [hdom_eval] at h1
    have hC_eq : coeff + η = C := by dsimp only [η]; ring
    nlinarith
  -- Smoothly excise v via excisionCutoff n k δ and take δ → 0⁺
  obtain ⟨hreg, hlim_u, hlim_g⟩ := l2TestProfile_excision_tendsto hk1 hkn hε_pos hint_u hint_g
  have hev_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < ∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) *
        (v x * excisionCutoff n k δ x) ^ 2 :=
    hlim_u.eventually (lt_mem_nhds hDenom_pos)
  have hev_lt : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
        ‖gradient (fun y ↦ v y * excisionCutoff n k δ y) x‖ ^ 2) <
      C * (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) *
        (v x * excisionCutoff n k δ x) ^ 2) := by
    have hdiff := ((hlim_u.const_mul C).sub hlim_g).eventually (lt_mem_nhds (sub_pos.mpr hv_strict))
    filter_upwards [hdiff] with δ hδ
    exact sub_pos.mp hδ
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧
      0 < (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) *
        (v x * excisionCutoff n k δ x) ^ 2) ∧
      (∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) *
        ‖gradient (fun y ↦ v y * excisionCutoff n k δ y) x‖ ^ 2) <
      C * (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) *
        (v x * excisionCutoff n k δ x) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hev_pos, hev_lt] with δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_pos, hδ_u_pos, hδ_lt⟩ := hev_δ.exists
  obtain ⟨hu_cd, hu_supp, hu_sub⟩ := hreg δ hδ_pos
  exact ⟨fun x ↦ v x * excisionCutoff n k δ x, hu_cd, hu_supp, hu_sub, hδ_u_pos, hδ_lt⟩

/-- Sharpness of the general-codimension $L^2$ anisotropic Hardy constant `sharpConstL2 n k α β`
for all `1 ≤ k < n`, `0 < k + 2 * α`, and `-n < 2 * (α + β)`: for every
`C > sharpConstL2 n k α β`, there exists `u ∈ C_c^1(anisotropicOpen n k)` with positive weighted
$L^2$ norm whose weighted gradient energy is strictly less than `C` times its weighted $L^2$
norm. -/
theorem anisotropic_hardy_l2_general_sharp {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {α β C : ℝ} (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hC : sharpConstL2 n k α β < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n k ∧
      0 < (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) ∧
      (∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2) <
        C * (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) := by
  set d : ℝ := (n : ℝ) - k
  have hd_pos : 0 < d := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  by_cases hK : d ^ 2 < hardyParamK n α β
  · -- Supercritical regime: K > (n - k)²
    have hK_pos : 0 < hardyParamK n α β := lt_of_le_of_lt (sq_nonneg d) hK
    have hnα : 0 < (n : ℝ) + 2 * α := by linarith
    have hrK_gt : d < Real.sqrt (hardyParamK n α β) := by
      rw [← Real.sqrt_sq hd_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg d) hK
    have h2βK : 0 < 2 * β + Real.sqrt (hardyParamK n α β) :=
      two_beta_add_sqrt_K_pos hnα hαβ hK_pos
    have hθ_neg : theta1 n α β < 0 := theta1_neg hnα hαβ
    have hlam_neg : lambda1 n α β < 0 := by rw [lambda1_def]; linarith
    have hkA : (k : ℝ) + 2 * (α + theta1 n α β) = Real.sqrt (hardyParamK n α β) - d := by
      rw [theta1_def]; dsimp only [d]; ring
    have hden_eq : (k : ℝ) + 2 * (α + theta1 n α β) + d = Real.sqrt (hardyParamK n α β) := by
      rw [hkA]; ring
    have hcoeff :
        theta1 n α β ^ 2 + (lambda1 n α β ^ 2 + 2 * theta1 n α β * lambda1 n α β) *
          (((k : ℝ) + 2 * (α + theta1 n α β)) /
            ((k : ℝ) + 2 * (α + theta1 n α β) + ((n : ℝ) - k))) =
          sharpConstL2 n k α β := by
      change theta1 n α β ^ 2 + (lambda1 n α β ^ 2 + 2 * theta1 n α β * lambda1 n α β) *
        (((k : ℝ) + 2 * (α + theta1 n α β)) / ((k : ℝ) + 2 * (α + theta1 n α β) + d)) = _
      rw [hden_eq, hkA]
      exact sharpness_coeff_eq_sharpConstL2_of_gt hK
    refine anisotropic_hardy_l2_sharp_from_params hk1 hkn (θ := theta1 n α β)
      (lam := lambda1 n α β) hθ_neg hlam_neg (by linarith) ?_ ?_ (by rwa [hcoeff])
    · rw [show (n : ℝ) - 1 + 2 * (α + theta1 n α β) + 2 * β =
        2 * β + Real.sqrt (hardyParamK n α β) - 1 by rw [theta1_def]; ring]
      linarith
    · rw [theta1_def, lambda1_def]; ring
  · -- Critical and subcritical regimes: K ≤ (n - k)²
    push Not at hK
    have h2β : -d < 2 * β := two_beta_gt_neg_codim_of_K_le hkn hα hαβ hK
    have hsharp : sharpConstL2 n k α β = ((k : ℝ) + 2 * α) ^ 2 / 4 :=
      sharpConstL2_eq_of_le hkn.le hK
    set c0 : ℝ := ((k : ℝ) + 2 * α) / 2
    have hc0_pos : 0 < c0 := half_pos hα
    have hsharp_sq : sharpConstL2 n k α β = c0 ^ 2 := by rw [hsharp]; dsimp only [c0]; ring
    set L0 : ℝ := β + d / 2
    have hL0_pos : 0 < L0 := by dsimp only [L0]; linarith
    set L1 : ℝ := L0 + 1
    have hL1_pos : 0 < L1 := by positivity
    set M1 : ℝ := L1 ^ 2 + 2 * c0 * L1
    have hM1_pos : 0 < M1 := by positivity
    set η : ℝ := C - sharpConstL2 n k α β
    have hη_pos : 0 < η := sub_pos.mpr hC
    set σ : ℝ := min (min (1 / 2) (c0 / 2)) (η * d / (4 * M1))
    have hσ_pos : 0 < σ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
    have hσ_le_half : σ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hσ_le_c0 : σ ≤ c0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hσ_le_err : σ ≤ η * d / (4 * M1) := min_le_right _ _
    set θ : ℝ := theta0 k α + σ
    set lam : ℝ := -L0 - σ
    have hθ_eq : θ = -(c0 - σ) := by dsimp only [θ, c0]; rw [theta0_def]; ring
    have hθ_neg : θ < 0 := by rw [hθ_eq]; linarith
    have hlam_neg : lam < 0 := by dsimp only [lam]; linarith
    have hθ_sq_le : θ ^ 2 ≤ c0 ^ 2 := by
      rw [hθ_eq, neg_sq]
      nlinarith
    have hlam_sq_le : lam ^ 2 ≤ L1 ^ 2 := by
      dsimp only [lam, L1]
      nlinarith
    have hθlam_le : θ * lam ≤ c0 * L1 := by
      rw [hθ_eq]
      dsimp only [lam, L1]
      nlinarith
    have hcross_le : lam ^ 2 + 2 * θ * lam ≤ M1 := by dsimp only [M1]; linarith
    have hkA : (k : ℝ) + 2 * (α + θ) = 2 * σ := by
      dsimp only [θ]; rw [theta0_def]; ring
    have hratio_le : (2 * σ) / (2 * σ + d) ≤ 2 * σ / d :=
      div_le_div_of_nonneg_left (by positivity) hd_pos (by linarith)
    have herr_le : (lam ^ 2 + 2 * θ * lam) * ((2 * σ) / (2 * σ + d)) ≤ η / 2 := by
      have h1 : (lam ^ 2 + 2 * θ * lam) * ((2 * σ) / (2 * σ + d)) ≤ M1 * (2 * σ / d) :=
        mul_le_mul hcross_le hratio_le (by positivity) hM1_pos.le
      have h2 : M1 * (2 * σ / d) ≤ η / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hσ_le_err (by positivity : 0 ≤ 2 * M1 / d)
        calc M1 * (2 * σ / d) = (2 * M1 / d) * σ := by ring
          _ ≤ (2 * M1 / d) * (η * d / (4 * M1)) := hmul
          _ = η / 2 := by field_simp [hd_pos.ne', hM1_pos.ne']; ring
      exact h1.trans h2
    refine anisotropic_hardy_l2_sharp_from_params hk1 hkn (θ := θ) (lam := lam)
      hθ_neg hlam_neg (by linarith) ?_ ?_ ?_
    · rw [show (n : ℝ) - 1 + 2 * (α + θ) + 2 * β = d + 2 * β + 2 * σ - 1 by
        dsimp only [d]; linarith]
      linarith
    · dsimp only [lam, L0, d]
      linarith
    · change θ ^ 2 + (lam ^ 2 + 2 * θ * lam) *
        (((k : ℝ) + 2 * (α + θ)) / ((k : ℝ) + 2 * (α + θ) + d)) < C
      rw [hkA]
      dsimp only [η] at herr_le
      linarith

/-- Upper-bound optimality corollary of `anisotropic_hardy_l2_general_sharp`: any constant `C`
valid in the general-codimension $L^2$ anisotropic Hardy inequality for all `u ∈ C_c^1(ℝⁿ)`
satisfies `C ≤ sharpConstL2 n k α β`. -/
theorem anisotropic_hardy_l2_general_le_sharpConstL2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {α β C : ℝ} (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hC : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) ≤
        ∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2) :
    C ≤ sharpConstL2 n k α β := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, hsupp, _, _, hlt⟩ :=
    anisotropic_hardy_l2_general_sharp hk1 hkn hα hαβ hgt
  exact not_lt_of_ge (hC u hu hsupp) hlt

/-- `eLpNorm` sharpness for the general-codimension $L^2$ anisotropic Hardy inequality: for every
`C > √(sharpConstL2 n k α β)`, there exists `u ∈ C_c^1(anisotropicOpen n k)` violating the
`eLpNorm` inequality with constant `C`. -/
theorem anisotropic_hardy_l2_general_sharp_eLpNorm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {α β C : ℝ} (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hC : Real.sqrt (sharpConstL2 n k α β) < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n k ∧
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x) 2 volume <
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) 2 volume := by
  have hS_pos : 0 < sharpConstL2 n k α β := sharpConstL2_pos hkn.le hα hαβ
  have hC_pos : 0 < C := lt_trans (Real.sqrt_pos.mpr hS_pos) hC
  have hCsq_gt : sharpConstL2 n k α β < C ^ 2 := by
    rw [← Real.sq_sqrt hS_pos.le]
    exact pow_lt_pow_left₀ hC (Real.sqrt_nonneg _) two_ne_zero
  obtain ⟨u, hu, hsupp, hsub, _, hlt⟩ :=
    anisotropic_hardy_l2_general_sharp hk1 hkn hα hαβ hCsq_gt
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x
  have hf_norm : (fun x ↦ ‖f x‖ ^ (2 : ℝ)) =
      fun x ↦ ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 := by
    ext x
    dsimp only [f]
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      show (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (2 * β) by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm],
      show (‖projSub n k x‖ ^ α) ^ 2 = ‖projSub n k x‖ ^ (2 * α) by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm]]
    ring
  have hg_norm : (fun x ↦ ‖g x‖ ^ (2 : ℝ)) =
      fun x ↦ ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 := by
    ext x
    dsimp only [g]
    rw [Real.rpow_two, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), mul_pow, mul_pow,
      show (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (2 * β) by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm],
      show (‖projSub n k x‖ ^ (α + 1)) ^ 2 = ‖projSub n k x‖ ^ (2 * α + 2) by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
    ring
  have hf_meas : AEStronglyMeasurable f volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const α)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const (α + 1))).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ (2 : ℝ)) volume := by
    rw [hf_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by linarith) (by linarith) (hu.continuous.pow 2)
      (hsupp.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ (2 : ℝ)) volume := by
    rw [hg_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by linarith) (by linarith)
      ((hu.continuous_gradient one_ne_zero).norm.pow 2)
      (hsupp.mono_of_forall_gradient fun _ _ hgx ↦ by simp [hgx])
  have hiff := eLpNorm_le_iff_integral_rpow_le (μ := volume) (p := 2) (C := C ^ 2)
    two_pos (sq_nonneg C) hf_meas hg_meas hf_int hg_int
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hCpow : (C ^ 2) ^ (1 / 2 : ℝ) = C := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hC_pos.le]
  rw [h2, hCpow, hf_norm, hg_norm] at hiff
  exact ⟨u, hu, hsupp, hsub, lt_of_not_ge (hiff.not.mpr (not_le.mpr hlt))⟩

end GeneralL2Sharpness

/-! ### 4. Codimension-One, Remark 2.2 Sharpness, and Printed `\label{mn2}` Counterexample -/

section CodimOneAndSpecialCases

/-- Codimension-one (`k = n - 1`, `projPrime n`) sharpness of `sharpConstL2Prime n α β` for
`2 ≤ n`, `1 - n < 2 * α`, and `-n < 2 * (α + β)`. -/
theorem anisotropic_hardy_l2_sharp {n : ℕ} (hn : 2 ≤ n)
    {α β C : ℝ} (hα : 1 - (n : ℝ) < 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hC : sharpConstL2Prime n α β < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n (n - 1) ∧
      0 < (∫ x, ‖projPrime n x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) ∧
      (∫ x, ‖projPrime n x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2) <
        C * (∫ x, ‖projPrime n x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← sharpConstL2_sub_one_eq hn α β] at hC
  simpa only [projPrime_def] using
    anisotropic_hardy_l2_general_sharp hk1 hkn (by linarith) hαβ hC

/-- Upper-bound optimality corollary of `anisotropic_hardy_l2_sharp`: any constant `C` valid in
the codimension-one $L^2$ anisotropic Hardy inequality for all `u ∈ C_c^1(ℝⁿ)` satisfies
`C ≤ sharpConstL2Prime n α β`. -/
theorem anisotropic_hardy_l2_le_sharpConstL2Prime {n : ℕ} (hn : 2 ≤ n)
    {α β C : ℝ} (hα : 1 - (n : ℝ) < 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hC : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x, ‖projPrime n x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) ≤
        ∫ x, ‖projPrime n x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2) :
    C ≤ sharpConstL2Prime n α β := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, hsupp, _, _, hlt⟩ := anisotropic_hardy_l2_sharp hn hα hαβ hgt
  exact not_lt_of_ge (hC u hu hsupp) hlt

/-- Codimension-one `eLpNorm` sharpness of `√(sharpConstL2Prime n α β)` for `2 ≤ n`,
`1 - n < 2 * α`, and `-n < 2 * (α + β)`. -/
theorem anisotropic_hardy_l2_sharp_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {α β C : ℝ} (hα : 1 - (n : ℝ) < 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hC : Real.sqrt (sharpConstL2Prime n α β) < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n (n - 1) ∧
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projPrime n x‖ ^ (α + 1)) • gradient u x) 2 volume <
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projPrime n x‖ ^ α * u x) 2 volume := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← sharpConstL2_sub_one_eq hn α β] at hC
  simpa only [projPrime_def] using
    anisotropic_hardy_l2_general_sharp_eLpNorm hk1 hkn (by linarith) hαβ hC

/-- Sharpness of the explicit $L^2$ anisotropic Hardy constant
`((n : ℝ) ^ 2 - 6 * n + 6) / 4 + √(2 * n - 3) / 2` for `3 ≤ n` and `α = β = -1 / 2`. -/
theorem anisotropic_hardy_l2_neg_half_sharp {n : ℕ} (hn : 3 ≤ n) {C : ℝ}
    (hC : ((n : ℝ) ^ 2 - 6 * n + 6) / 4 + Real.sqrt (2 * n - 3) / 2 < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen n (n - 1) ∧
      0 < (∫ x, u x ^ 2 / (‖projPrime n x‖ * ‖x‖)) ∧
      (∫ x, (‖projPrime n x‖ / ‖x‖) * ‖gradient u x‖ ^ 2) <
        C * (∫ x, u x ^ 2 / (‖projPrime n x‖ * ‖x‖)) := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [← sharpConstL2Prime_neg_half hn] at hC
  obtain ⟨u, hu, hsupp, hsub, hpos, hlt⟩ :=
    anisotropic_hardy_l2_sharp hn2 (α := -1 / 2) (β := -1 / 2) (by linarith) (by linarith) hC
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖projPrime n x‖ ^ (2 * (-1 / 2 : ℝ)) * ‖x‖ ^ (2 * (-1 / 2 : ℝ)) * u x ^ 2 =
        u x ^ 2 / (‖projPrime n x‖ * ‖x‖) := fun x ↦ by
    have hm1 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    rw [hm1, Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv, mul_inv]
    ring
  have h2 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖projPrime n x‖ ^ (2 * (-1 / 2 : ℝ) + 2) * ‖x‖ ^ (2 * (-1 / 2 : ℝ)) * ‖gradient u x‖ ^ 2 =
        (‖projPrime n x‖ / ‖x‖) * ‖gradient u x‖ ^ 2 := fun x ↦ by
    have hm1 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    have hp1 : (2 : ℝ) * (-1 / 2) + 2 = 1 := by norm_num
    rw [hp1, hm1, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  exact ⟨u, hu, hsupp, hsub, by simpa only [h1] using hpos, by simpa only [h1, h2] using hlt⟩

/-- Sharpness of the explicit constant `(2 * √3 - 3) / 4` at `n = 3` and `α = β = -1 / 2`. -/
theorem anisotropic_hardy_l2_three_neg_half_sharp {C : ℝ}
    (hC : (2 * Real.sqrt 3 - 3) / 4 < C) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen 3 2 ∧
      0 < (∫ x, u x ^ 2 / (‖projPrime 3 x‖ * ‖x‖)) ∧
      (∫ x, (‖projPrime 3 x‖ / ‖x‖) * ‖gradient u x‖ ^ 2) <
        C * (∫ x, u x ^ 2 / (‖projPrime 3 x‖ * ‖x‖)) := by
  have hC' : (((3 : ℕ) : ℝ) ^ 2 - 6 * (3 : ℕ) + 6) / 4 + Real.sqrt (2 * (3 : ℕ) - 3) / 2 < C := by
    convert hC using 1
    norm_num
    ring
  simpa only [Nat.reduceSub] using anisotropic_hardy_l2_neg_half_sharp (le_refl 3) hC'

/-- Compactly supported $C^1$ counterexample to `mn2PrintedConst` at `(n, k, α, β) = (3, 1, 0, 0)`:
since `sharpConstL2 3 1 0 0 = 1 / 4 < mn2PrintedConst 3 1 0 0 = (5 - √2) / 4`, there exists
`u ∈ C_c^1(anisotropicOpen 3 1)` violating the inequality with constant
`mn2PrintedConst 3 1 0 0`. -/
theorem mn2PrintedConst_counterexample_three_one_zero_zero :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ anisotropicOpen 3 1 ∧
      0 < (∫ x, u x ^ 2) ∧
      (∫ x, ‖projSub 3 1 x‖ ^ 2 * ‖gradient u x‖ ^ 2) <
        mn2PrintedConst 3 1 0 0 * (∫ x, u x ^ 2) := by
  obtain ⟨u, hu, hsupp, hsub, hpos, hlt⟩ :=
    anisotropic_hardy_l2_general_sharp (n := 3) (k := 1) (α := 0) (β := 0)
      (by omega) (by omega) (by norm_num) (by norm_num) mn2PrintedConst_three_one_zero_zero_gt
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖projSub 3 1 x‖ ^ (2 * (0 : ℝ)) * ‖x‖ ^ (2 * (0 : ℝ)) * u x ^ 2 = u x ^ 2 := fun x ↦ by
    simp [Real.rpow_zero]
  have h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖projSub 3 1 x‖ ^ (2 * (0 : ℝ) + 2) * ‖x‖ ^ (2 * (0 : ℝ)) * ‖gradient u x‖ ^ 2 =
        ‖projSub 3 1 x‖ ^ 2 * ‖gradient u x‖ ^ 2 := fun x ↦ by
    simp [Real.rpow_zero]
  exact ⟨u, hu, hsupp, hsub, by simpa only [h1] using hpos, by simpa only [h1, h2] using hlt⟩

end CodimOneAndSpecialCases

end Papers.arxiv_2411_12322
