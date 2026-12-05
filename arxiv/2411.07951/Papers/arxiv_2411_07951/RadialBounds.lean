module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.VoronoiSector

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Integrals, Outer Estimates, and Polygon Index Sums

Radial `lintegral` integration utilities, outer region estimates (`‖x‖ ≥ 2`), `t δ_β ∈ [1/2, 1)`
bounds, and regular polygon `minIndex` separation sums supporting the 3D Premoselli–Vétois
estimates for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in
dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.sphereVol`, `lintegral_radial_fin_ofReal`, `lintegral_Ioi_rpow_le`,
  `lintegral_Ioo_rpow_of_neg_one_lt`, `lintegral_Ioo_inv_eq`, `lintegral_Ioo_rpow_of_lt_neg_one`,
  `rpow_neg_half_sq_add_le_left`, `rpow_neg_half_sq_add_le_right`:
  radial `lintegral`, elementary radial comparison, and 1D power-law integral bounds.
* `pvIntegrand`, `pv_case_half_to_one`, `pv_outer_bound`, `Utj_le_of_ne`, `Utj_rpow_le_of_ne`,
  `constUBall`, `U_rpow_le_on_ball_two`:
  outer and large-concentration bounds for `pvIntegrand`.
* `minIndex`, `dist_Omega1_ge_min`, `sum_minIndex_inv_le`, `sum_minIndex_rpow_le`,
  `sum_Utj_Omega1_le`:
  cyclic Voronoi distance bounds and regular-polygon harmonic/power sums.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Helpers for Lemma `\ref{L.PremoselliVetois}` (L812–840).

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Elementary Logarithm, Harmonic, and 1D Radial Bounds -/

/-- Elementary bound `log x ≤ x ^ ε / ε` for `x > 0` and `ε > 0`. -/
theorem log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀' hε]; linarith

/-- Harmonic sum bound `∑_{m=1}^k m⁻¹ ≤ 1 + log k`. -/
theorem sum_Icc_inv_le (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ ≤ 1 + Real.log k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hlog_step : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
      have : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    rw [Finset.sum_Icc_succ_top (by omega)]; linarith

/-- Power sum bound `∑_{m=1}^k m^p ≤ C k^{p+1}` for `-1 < p`. -/
theorem sum_Icc_rpow_le_of_neg_one_lt {p : ℝ} (hp : -1 < p) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ p ≤ C * (k : ℝ) ^ (p + 1) := by
  by_cases hp0 : 0 ≤ p
  · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ p
        ≤ ∑ _m ∈ Finset.Icc 1 k, (k : ℝ) ^ p := Finset.sum_le_sum fun m hm ↦
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hp0
      _ = 1 * (k : ℝ) ^ (p + 1) := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, one_mul,
            Real.rpow_add hk0, Real.rpow_one]; ring
  · push Not at hp0
    have hq : 0 < p + 1 := by linarith
    refine ⟨(p + 1)⁻¹, inv_pos.mpr hq, fun k hk ↦ ?_⟩
    have hstep : ∀ m : ℕ, 1 ≤ m →
        (p + 1) * (m : ℝ) ^ p ≤ (m : ℝ) ^ (p + 1) - ((m - 1 : ℕ) : ℝ) ^ (p + 1) := by
      intro m hm
      have ha : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by rw [ha]; linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p + 1))
        (fun t : ℝ ↦ (p + 1) * t ^ p) hlt
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le) fun x hx ↦ by
          simpa only [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := p + 1)
            (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg _) hx.1).ne')
      have hpow :=
        Real.rpow_le_rpow_of_nonpos (lt_of_le_of_lt (Nat.cast_nonneg _) hc.1) hc.2.le hp0.le
      have hdiff : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by rw [ha]; ring
      rw [hdiff, div_one] at hslope; nlinarith
    refine (le_inv_mul_iff₀ hq).mpr ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).1).trans_eq ?_
    induction k, hk using Nat.le_induction with
    | base => simp [Real.zero_rpow hq.ne']
    | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp

/-- Comparison `k^{γ - 1} ≤ C f₁(k, ν, γ)` for `k ≥ 2` and `γ ≥ 0`. -/
theorem k_rpow_gamma_sub_one_le_f1 {ν γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C > 0, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ^ (γ - 1) ≤ C * f1 k ν γ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h1 : ν < 2
  · refine ⟨1, zero_lt_one, fun k _ ↦ ?_⟩
    rw [f1_def]; split_ifs; exact (one_mul _).ge
  · by_cases h2 : ν = 2
    · refine ⟨(Real.log 2 ^ (γ + 1))⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos hl2 _), fun k hk ↦ ?_⟩
      have hpow : Real.log 2 ^ (γ + 1) ≤ Real.log k ^ (γ + 1) := Real.rpow_le_rpow hl2.le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hk)) (by linarith)
      rw [f1_def]; split_ifs
      rw [inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hl2 _), mul_comm]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · refine ⟨(Real.log 2 ^ γ)⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos hl2 _), fun k hk ↦ ?_⟩
      have hgt : 2 < ν := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have hk_pow : (k : ℝ) ^ (γ - 1) ≤ (k : ℝ) ^ (ν + γ - 3) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by linarith)
      have hpow : Real.log 2 ^ γ ≤ Real.log k ^ γ := Real.rpow_le_rpow hl2.le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hk)) hγ
      rw [f1_def]; split_ifs
      rw [inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hl2 _), mul_comm]
      exact mul_le_mul hk_pow hpow (Real.rpow_nonneg hl2.le _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Surface area of the unit sphere `S^{d-1} ⊂ ℝ^d`. -/
def sphereVol (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ

/-- Unfolding lemma for `sphereVol`. -/
theorem sphereVol_def (d : ℕ) :
    sphereVol d = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by rfl

/-- Positivity `0 < sphereVol d` for `1 ≤ d`. -/
theorem sphereVol_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereVol d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hpos : (0 : ℝ) < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [sphereVol, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]; positivity

private lemma lintegral_radial_fin (d : ℕ) (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), g ‖y - c‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have htr : ∫⁻ y : EuclideanSpace ℝ (Fin d), g ‖y - c‖ =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), g ‖y‖ := by
    simpa only [sub_eq_add_neg] using
      lintegral_add_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦ g ‖y‖) (-c)
  rw [htr, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦ g ‖y‖) (hg.comp continuous_norm.measurable)]
  have hinner (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)) *
          g ‖r • (u : EuclideanSpace ℝ (Fin d))‖) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r := by
    rw [finrank_euclideanSpace_fin]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
  simp_rw [hinner, lintegral_const]; rw [mul_comm]

/-- Radial `lintegral` polar-coordinate identity on `ℝ^d` using `sphereVol d`. -/
theorem lintegral_radial_fin_ofReal (d : ℕ) (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), g ‖y - c‖ =
      ENNReal.ofReal (sphereVol d) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r := by
  rw [lintegral_radial_fin d hd c g hg, sphereVol, Measure.real_def,
    ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]

/-- Tail power integral `∫⁻_{r > c} r^s dr = ofReal (-c^{s+1}/(s+1))` for `s < -1`, `c > 0`. -/
theorem lintegral_Ioi_rpow_le {s c : ℝ} (hs : s < -1) (hc : 0 < c) :
    ∫⁻ r in Ioi c, ENNReal.ofReal (r ^ s) = ENNReal.ofReal (-c ^ (s + 1) / (s + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hs hc)
    (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ Real.rpow_nonneg (hc.trans hr).le _),
    integral_Ioi_rpow_of_lt hs hc]

/-- Interval power integral bound for `-1 < s`. -/
theorem lintegral_Ioo_rpow_of_neg_one_lt {s a b : ℝ} (hs : -1 < s) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal (b ^ (s + 1) / (s + 1)) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegral.intervalIntegrable_rpow' hs)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ Real.rpow_nonneg (ha.trans hr.1.le) _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hs)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hden : 0 < s + 1 := by linarith
  have ha0 : 0 ≤ a ^ (s + 1) := Real.rpow_nonneg ha _
  gcongr; linarith

/-- Interval inverse integral `∫⁻_{(a, b)} r⁻¹ dr = ofReal (log (b / a))` for `0 < a ≤ b`. -/
theorem lintegral_Ioo_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegrable_inv_iff.mpr (Or.inr (notMem_uIcc_of_lt ha (ha.trans_le hab))))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ inv_nonneg.mpr (ha.trans hr.1).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

/-- Interval power integral bound for `s < -1`, `0 < a`. -/
theorem lintegral_Ioo_rpow_of_lt_neg_one {s a b : ℝ} (hs : s < -1) (ha : 0 < a) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal (a ^ (s + 1) / (-(s + 1))) := by
  refine (lintegral_mono_set Ioo_subset_Ioi_self).trans_eq ((lintegral_Ioi_rpow_le hs ha).trans ?_)
  congr 1; have hne : s + 1 ≠ 0 := by linarith
  field_simp [hne]

/-- Elementary bound `(a² + b²)^{-p/2} ≤ a^{-p}` for `a > 0`, `p ≥ 0`. -/
theorem rpow_neg_half_sq_add_le_left {a b p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    (a ^ 2 + b ^ 2) ^ (-(p / 2)) ≤ a ^ (-p) := by
  calc (a ^ 2 + b ^ 2) ^ (-(p / 2))
      ≤ (a ^ 2) ^ (-(p / 2)) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha)
        (by linarith [sq_nonneg b]) (by linarith)
    _ = a ^ (-p) := by rw [← Real.rpow_two, ← Real.rpow_mul ha.le]; congr 1; ring

/-- Elementary bound `(a² + b²)^{-p/2} ≤ b^{-p}` for `b > 0`, `p ≥ 0`. -/
theorem rpow_neg_half_sq_add_le_right {a b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) :
    (a ^ 2 + b ^ 2) ^ (-(p / 2)) ≤ b ^ (-p) := by
  rw [add_comm]; exact rpow_neg_half_sq_add_le_left hb hp

/-! ### 2. Integrand, Large-Concentration Regime, and Outer Region Bound -/

/-- Premoselli–Vétois integrand `U^{6 - ν - γ} U_{t,0}^ν (∑_{j ≠ 0} U_{t,j})^γ`. -/
def pvIntegrand (k : ℕ) [NeZero k] (t β ν γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ

/-- Unfolding lemma for `pvIntegrand`. -/
theorem pvIntegrand_def (k : ℕ) [NeZero k] (t β ν γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pvIntegrand k t β ν γ x =
      U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ := by rfl

/-- Nonnegativity of `pvIntegrand`. -/
theorem pvIntegrand_nonneg {k : ℕ} [NeZero k] {t β : ℝ} (ht : 0 ≤ t)
    (hβ : β < -Real.sqrt 2) (ν γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ pvIntegrand k t β ν γ x :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
    (Real.rpow_nonneg (Utj_nonneg ht hβ 0 x) _))
    (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht hβ j x) _)

/-- Measurability of `pvIntegrand`. -/
theorem measurable_pvIntegrand (k : ℕ) [NeZero k] (t β ν γ : ℝ) :
    Measurable (pvIntegrand k t β ν γ) :=
  ((contDiff_U.continuous.measurable.pow_const _).mul ((measurable_Utj k t β 0).pow_const _)).mul
    ((Finset.measurable_sum _ fun j _ ↦ measurable_Utj k t β j).pow_const _)

/-- Unit-ball bound `‖ξ_{t,j}‖ ≤ 1` when `t² δ_β² ≤ 1`. -/
theorem norm_xi_le_one {k : ℕ} {t β : ℝ} (htδ2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1)
    (j : Fin k) : ‖xi k t β j‖ ≤ 1 := by
  have : ‖xi k t β j‖ ^ 2 ≤ 1 := by rw [norm_sq_xi htδ2 j]; linarith [sq_nonneg (t * deltaBeta β)]
  nlinarith [norm_nonneg (xi k t β j)]

/-- `Omega1 k t β = ∅` when `1 ≤ t δ_β` and `2 ≤ k`. -/
theorem Omega1_eq_empty_of_one_le {k : ℕ} (hk : 2 ≤ k) {t β : ℝ}
    (htδ : 1 ≤ t * deltaBeta β) : Omega1 k t β = ∅ := by
  have hsq : 1 - t ^ 2 * deltaBeta β ^ 2 ≤ 0 := by nlinarith
  have hxi : ∀ j : Fin k, xi k t β j = 0 := fun j ↦ by
    ext l; fin_cases l <;> simp [Real.sqrt_eq_zero'.mpr hsq]
  let _ : NeZero k := ⟨by omega⟩
  ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
  have hlt := (mem_Omega1_iff.mp hx) ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  rw [hxi 0, hxi ⟨1, by omega⟩] at hlt; exact lt_irrefl _ hlt

private lemma Utj_le_sqrt_twelve_mul_U {k : ℕ} {t β : ℝ} (htδ_lo : 1 / 2 ≤ t * deltaBeta β)
    (htδ_hi : t * deltaBeta β < 1) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    Utj k t β j x ≤ Real.sqrt 12 * U x := by
  have htd_pos : 0 < t * deltaBeta β := by linarith
  have hxi := norm_xi_le_one (j := j) (by nlinarith : t ^ 2 * deltaBeta β ^ 2 ≤ 1)
  have hnorm : 1 + ‖x‖ ^ 2 ≤ 12 * ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) := by
    have htr : ‖x‖ ≤ ‖x - xi k t β j‖ + ‖xi k t β j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - xi k t β j) (xi k t β j)
    have h4 : (1 : ℝ) / 4 ≤ (t * deltaBeta β) ^ 2 := by nlinarith
    nlinarith [norm_nonneg x, norm_nonneg (x - xi k t β j), sq_nonneg (‖x - xi k t β j‖ - 1)]
  have hrpow : ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      (12 : ℝ) ^ (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2) hnorm
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have h12 : (12 : ℝ) ^ (-(1 / 2 : ℝ)) * (12 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc _ = (12 : ℝ) ^ (1 / 2 : ℝ) * ((12 : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
          rw [← mul_assoc, mul_comm ((12 : ℝ) ^ (1 / 2 : ℝ)), h12, one_mul]
      _ ≤ _ := by gcongr
  rw [Utj_def, bubble_eq_sqrt_div htd_pos, U_def]
  have hsqtd : Real.sqrt (t * deltaBeta β) ≤ 1 := Real.sqrt_le_one.mpr htδ_hi.le
  calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (t * deltaBeta β) *
        ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ))
      ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * 1 *
          ((12 : ℝ) ^ (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = Real.sqrt 12 * ((3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.sqrt_eq_rpow]; ring

private lemma lintegral_Omega1_of_rot_symm {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hrot : ∀ x, g (rot (2 * Real.pi / k) x) = g x)
    {I : ℝ} (hfull : ∫⁻ x, g x = ENNReal.ofReal I) :
    ∫⁻ x in Omega1 k t β, g x = ENNReal.ofReal ((k : ℝ)⁻¹ * I) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs := lintegral_rot_symm_eq_mul_Omega1 hk ht hβ htδ (ae_of_all _ hrot)
  have hinv := congrArg ((k : ℝ≥0∞)⁻¹ * ·)
    (show (k : ℝ≥0∞) * ∫⁻ x in Omega1 k t β, g x = ENNReal.ofReal I by rw [← hs, hfull])
  change (k : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * _) = (k : ℝ≥0∞)⁻¹ * _ at hinv
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top k),
    one_mul, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_inv_of_pos hk_pos,
    ← ENNReal.ofReal_mul (by positivity)] at hinv

private lemma pvIntegrand_le_of_bounds {k : ℕ} [NeZero k] {t β ν γ a0 a1 a2 : ℝ}
    (ht : 0 ≤ t) (hβ : β < -Real.sqrt 2) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) {x : EuclideanSpace ℝ (Fin 3)}
    (hU : U x ≤ a0) (h0 : Utj k t β 0 x ≤ a1)
    (hj : ∀ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ≤ a2) :
    pvIntegrand k t β ν γ x ≤ a0 ^ (6 - ν - γ) * a1 ^ ν * ((k : ℝ) * a2) ^ γ := by
  have hcard : ((Finset.univ.erase (0 : Fin k)).card : ℝ) ≤ k := by
    exact_mod_cast Finset.card_erase_le.trans (by simp)
  have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ≤ (k : ℝ) * a2 :=
    (Finset.sum_le_sum hj).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard ha2)
  have h1 := Real.rpow_le_rpow (U_nonneg x) hU (show 0 ≤ 6 - ν - γ by linarith)
  have h2 := Real.rpow_le_rpow (Utj_nonneg ht hβ 0 x) h0 hν
  have h3 := Real.rpow_le_rpow
    (Finset.sum_nonneg fun (j : Fin k) _ ↦ Utj_nonneg ht hβ j x) hsum hγ
  have h0nn : 0 ≤ Utj k t β 0 x ^ ν := Real.rpow_nonneg (Utj_nonneg ht hβ 0 x) _
  have hsnn : 0 ≤ (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) ^ γ :=
    Real.rpow_nonneg (Finset.sum_nonneg fun (j : Fin k) _ ↦ Utj_nonneg ht hβ j x) _
  exact mul_le_mul (mul_le_mul h1 h2 h0nn (Real.rpow_nonneg ha0 _)) h3 hsnn
    (mul_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg ha1 _))

/-- Premoselli–Vétois estimate in the regime `1/2 ≤ t δ_β < 1`. -/
theorem pv_case_half_to_one {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ≤ b → 1 / 2 ≤ t * deltaBeta β → t * deltaBeta β < 1 →
      ∫⁻ x in Omega1 k t β, ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
        ENNReal.ofReal (C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) := by
  obtain ⟨C1, hC1, hk_f1⟩ := k_rpow_gamma_sub_one_le_f1 (ν := ν) hγ
  have hS3 : 0 < TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) :=
    Real.rpow_pos_of_pos (TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)) _
  let C := Real.sqrt 12 ^ (ν + γ) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) * C1 *
    (2 * b) ^ ((ν + γ) / 2)
  refine ⟨C, by positivity, fun k _ hk β hβ t htb hlo hhi ↦ ?_⟩
  have htd_pos : 0 < t * deltaBeta β := by linarith
  have ht : 0 < t := pos_of_mul_pos_left htd_pos (deltaBeta_pos hβ).le
  have hk_pos : (0 : ℝ) < k := by positivity
  have hpt : ∀ x, pvIntegrand k t β ν γ x ≤
      Real.sqrt 12 ^ (ν + γ) * (k : ℝ) ^ γ * U x ^ (6 : ℝ) := fun x ↦ by
    have hU_nn := U_nonneg x
    refine (pvIntegrand_le_of_bounds ht.le hβ hν hγ hνγ hU_nn (by positivity) (by positivity)
      le_rfl (Utj_le_sqrt_twelve_mul_U hlo hhi 0 x)
      fun j _ ↦ Utj_le_sqrt_twelve_mul_U hlo hhi j x).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hU_nn, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      Real.mul_rpow (by positivity) hU_nn]
    calc _ = (Real.sqrt 12 ^ ν * Real.sqrt 12 ^ γ) * (k : ℝ) ^ γ *
            (U x ^ (6 - ν - γ) * U x ^ ν * U x ^ γ) := by ring
      _ = Real.sqrt 12 ^ (ν + γ) * (k : ℝ) ^ γ * U x ^ (6 : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (U_pos x),
            ← Real.rpow_add (U_pos x)]; congr 1; congr 1; ring
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ U x ^ (6 : ℝ)) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (U_nonneg _)] using
      memLp_U.integrable_norm_rpow (by norm_num) (by norm_num)
  have hU6_Om : ∫⁻ x in Omega1 k t β, ENNReal.ofReal (U x ^ (6 : ℝ)) =
      ENNReal.ofReal ((k : ℝ)⁻¹ * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)) := by
    refine lintegral_Omega1_of_rot_symm hk ht hβ hhi (fun x ↦ by rw [U_rot_eq]) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (U_nonneg x) _), integral_U_pow_six]
  have h1_le : (1 : ℝ) ≤ (2 * b) ^ ((ν + γ) / 2) * deltaBeta β ^ ((ν + γ) / 2) := by
    have h2b : 1 ≤ 2 * b * deltaBeta β := by nlinarith [deltaBeta_pos hβ]
    exact (Real.one_rpow _).symm.trans_le ((Real.rpow_le_rpow zero_le_one h2b
      (by positivity)).trans_eq (Real.mul_rpow (by positivity) (deltaBeta_pos hβ).le))
  have hM0 : 0 ≤ Real.sqrt 12 ^ (ν + γ) * (k : ℝ) ^ γ := by positivity
  calc ∫⁻ x in Omega1 k t β, ENNReal.ofReal (pvIntegrand k t β ν γ x)
      ≤ ENNReal.ofReal (Real.sqrt 12 ^ (ν + γ) * (k : ℝ) ^ γ) *
          ∫⁻ x in Omega1 k t β, ENNReal.ofReal (U x ^ (6 : ℝ)) := by
        rw [← lintegral_const_mul (μ := volume.restrict (Omega1 k t β))
          (ENNReal.ofReal (Real.sqrt 12 ^ (ν + γ) * (k : ℝ) ^ γ))
          (contDiff_U.continuous.measurable.pow_const _).ennreal_ofReal]
        exact lintegral_mono fun x ↦
          (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq (ENNReal.ofReal_mul hM0)
    _ ≤ ENNReal.ofReal (C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) := by
        rw [hU6_Om, ← ENNReal.ofReal_mul hM0]; refine ENNReal.ofReal_le_ofReal ?_
        have hk_bd := hk_f1 k hk; have hf1p := (f1_pos hk ν γ).le
        have hkg : (k : ℝ) ^ γ * (k : ℝ)⁻¹ = (k : ℝ) ^ (γ - 1) := by
          rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, sub_eq_add_neg]
        calc Real.sqrt 12 ^ (ν + γ) * (k : ℝ) ^ γ *
              ((k : ℝ)⁻¹ * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ))
            = Real.sqrt 12 ^ (ν + γ) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) *
                (k : ℝ) ^ (γ - 1) := by
              linear_combination
                Real.sqrt 12 ^ (ν + γ) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) * hkg
          _ ≤ Real.sqrt 12 ^ (ν + γ) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) *
                (C1 * f1 k ν γ) := by gcongr
          _ ≤ (Real.sqrt 12 ^ (ν + γ) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) *
                (C1 * f1 k ν γ)) * ((2 * b) ^ ((ν + γ) / 2) * deltaBeta β ^ ((ν + γ) / 2)) :=
              le_mul_of_one_le_right (by positivity) h1_le
          _ = _ := by dsimp only [C]; ring

/-- Pointwise decay bound `U_{t,j}(x) ≤ 3^{1/4} √b √δ_β ‖x - ξ_{t,j}‖⁻¹` for `x ≠ ξ_{t,j}`. -/
theorem Utj_le_of_ne {k : ℕ} {t β b : ℝ} (ht : 0 < t) (htb : t ≤ b)
    (hβ : β < -Real.sqrt 2) (j : Fin k) {x : EuclideanSpace ℝ (Fin 3)}
    (hne : x ≠ xi k t β j) :
    Utj k t β j x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) *
      ‖x - xi k t β j‖⁻¹ := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hnorm_pos : 0 < ‖x - xi k t β j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hrpow : ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ‖x - xi k t β j‖⁻¹ := by
    simpa [Real.rpow_neg_one] using rpow_neg_half_sq_add_le_right (a := t * deltaBeta β) hnorm_pos
      zero_le_one
  have hsq : Real.sqrt (t * deltaBeta β) ≤ Real.sqrt b * Real.sqrt (deltaBeta β) := by
    rw [Real.sqrt_mul ht.le]; gcongr
  rw [Utj_def, bubble_eq_sqrt_div htd]
  exact (by gcongr : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (t * deltaBeta β) *
    ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤
    (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt b * Real.sqrt (deltaBeta β)) * ‖x - xi k t β j‖⁻¹).trans_eq
    (by ring)

/-- Power decay bound `U_{t,j}(x)^p ≤ (3^{1/4} √b)^p δ_β^{p/2} ‖x - ξ_{t,j}‖^{-p}`. -/
theorem Utj_rpow_le_of_ne {k : ℕ} {t β b p : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (htb : t ≤ b)
    (hβ : β < -Real.sqrt 2) (j : Fin k) {x : EuclideanSpace ℝ (Fin 3)}
    (hne : x ≠ xi k t β j) :
    Utj k t β j x ^ p ≤
      ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ p * deltaBeta β ^ (p / 2) *
        ‖x - xi k t β j‖ ^ (-p) := by
  have hδ := deltaBeta_pos hβ
  have h1 := Real.rpow_le_rpow (Utj_nonneg ht.le hβ j x)
    ((Utj_le_of_ne ht htb hβ j hne).trans_eq
      (show (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) * ‖x - xi k t β j‖⁻¹ =
        ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) *
          (Real.sqrt (deltaBeta β) * ‖x - xi k t β j‖⁻¹) by ring)) hp
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.sqrt_nonneg _) (inv_nonneg.mpr (norm_nonneg _)),
    Real.sqrt_eq_rpow (deltaBeta β), ← Real.rpow_mul hδ.le,
    Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
    show (1 / 2 : ℝ) * p = p / 2 by ring, ← mul_assoc] at h1
  exact h1

/-- Uniform bound constant for `U(x)^p` on `B(0, 2)`. -/
def constUBall (p : ℝ) : ℝ :=
  max (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ p)
    (((3 : ℝ) ^ (1 / 4 : ℝ) * (5 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p)

/-- Unfolding lemma for `constUBall`. -/
theorem constUBall_def (p : ℝ) :
    constUBall p = max (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ p)
      (((3 : ℝ) ^ (1 / 4 : ℝ) * (5 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p) := by rfl

/-- Positivity `0 < constUBall p`. -/
theorem constUBall_pos (p : ℝ) : 0 < constUBall p := lt_max_of_lt_left (by positivity)

/-- Pointwise bound `U(x)^p ≤ constUBall p` for `‖x‖ < 2`. -/
theorem U_rpow_le_on_ball_two {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 2) (p : ℝ) :
    U x ^ p ≤ constUBall p := by
  have hlo : (3 : ℝ) ^ (1 / 4 : ℝ) * (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ U x := by
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)
      (by nlinarith [norm_nonneg x] : 1 + ‖x‖ ^ 2 ≤ 5) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [U_def]; gcongr
  by_cases hp : 0 ≤ p
  · exact (Real.rpow_le_rpow (U_nonneg x) (U_le x) hp).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (not_le.mp hp).le).trans
      (le_max_right _ _)

/-- Outer estimate on `Ω₁ \ B(0, 2)` when `t δ_β < 1/2`. -/
theorem pv_outer_bound {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ≤ b → 0 < t → t * deltaBeta β < 1 / 2 →
      ∫⁻ x in Omega1 k t β \ ball 0 2, ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
        ENNReal.ofReal (C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) := by
  obtain ⟨C1, hC1, hk_f1⟩ := k_rpow_gamma_sub_one_le_f1 (ν := ν) hγ
  let M : ℝ := 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b
  let K : ℝ := ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (6 - ν - γ) * M ^ (ν + γ)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hsv : 0 < sphereVol 3 := sphereVol_pos (by omega)
  refine ⟨K * (sphereVol 3 / 3) * C1, by dsimp only [K, M]; positivity,
      fun k _ hk β hβ t htb ht htδ ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by nlinarith [mul_pos ht (deltaBeta_pos hβ)]
  have hpt : ∀ x ∈ Omega1 k t β \ ball 0 2,
      pvIntegrand k t β ν γ x ≤
        K * deltaBeta β ^ ((ν + γ) / 2) * (k : ℝ) ^ γ * ‖x‖ ^ (-6 : ℝ) := fun x hx ↦ by
    have h2x : 2 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx.2
    have hnorm_pos : 0 < ‖x‖ := by linarith
    have hU_bd : U x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ‖x‖⁻¹ := by
      have h1 : (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ‖x‖⁻¹ := by
        simpa [one_pow, Real.rpow_neg_one] using rpow_neg_half_sq_add_le_right (a := 1) hnorm_pos
          zero_le_one
      rw [U_def]; gcongr
    have hUtj_bd : ∀ j : Fin k,
        Utj k t β j x ≤ M * Real.sqrt (deltaBeta β) * ‖x‖⁻¹ := fun j ↦ by
      have hxi := norm_xi_le_one htd2 j
      have htr : ‖x‖ ≤ ‖x - xi k t β j‖ + ‖xi k t β j‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - xi k t β j) (xi k t β j)
      have hne : x ≠ xi k t β j := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
      have hinv : ‖x - xi k t β j‖⁻¹ ≤ 2 * ‖x‖⁻¹ := by
        rw [show 2 * ‖x‖⁻¹ = (‖x‖ / 2)⁻¹ by field_simp [hnorm_pos.ne']]
        exact inv_anti₀ (by linarith) (by linarith)
      exact (Utj_le_of_ne ht htb hβ j hne).trans
        ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by dsimp only [M]; ring))
    have hinv6 : (‖x‖⁻¹) ^ (6 - ν - γ) * (‖x‖⁻¹) ^ ν * (‖x‖⁻¹) ^ γ = ‖x‖ ^ (-6 : ℝ) := by
      rw [← Real.rpow_add (inv_pos.mpr hnorm_pos), ← Real.rpow_add (inv_pos.mpr hnorm_pos),
        Real.inv_rpow hnorm_pos.le, ← Real.rpow_neg hnorm_pos.le]; congr 1; ring
    have hδ : Real.sqrt (deltaBeta β) ^ ν * Real.sqrt (deltaBeta β) ^ γ =
        deltaBeta β ^ ((ν + γ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Real.rpow_pos_of_pos (deltaBeta_pos hβ) _),
        ← Real.rpow_mul (deltaBeta_pos hβ).le]; congr 1; ring
    refine (pvIntegrand_le_of_bounds ht.le hβ hν hγ hνγ (by positivity) (by positivity)
      (by positivity) hU_bd (hUtj_bd 0) fun j _ ↦ hUtj_bd j).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hnorm_pos.le),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hnorm_pos.le),
      Real.mul_rpow hM (Real.sqrt_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hnorm_pos.le),
      Real.mul_rpow hM (Real.sqrt_nonneg _)]
    calc _ = ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (6 - ν - γ) * (M ^ ν * M ^ γ) *
            (Real.sqrt (deltaBeta β) ^ ν * Real.sqrt (deltaBeta β) ^ γ) *
            (k : ℝ) ^ γ * ((‖x‖⁻¹) ^ (6 - ν - γ) * (‖x‖⁻¹) ^ ν * (‖x‖⁻¹) ^ γ) := by ring
      _ = K * deltaBeta β ^ ((ν + γ) / 2) * (k : ℝ) ^ γ * ‖x‖ ^ (-6 : ℝ) := by
          rw [← Real.rpow_add (by dsimp only [M]; positivity : 0 < M), hδ, hinv6]
  let G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun x ↦ (Ioi (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-6 : ℝ))) ‖x‖
  have hG_full : ∫⁻ x, G x = ENNReal.ofReal (sphereVol 3 / 3) := by
    have hm : Measurable fun r : ℝ ↦
        (Ioi (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-6 : ℝ))) r :=
      ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioi
    have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) *
          (Ioi (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-6 : ℝ))) r =
        ∫⁻ r in Ioi (0 : ℝ),
          (Ioi (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-4 : ℝ))) r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hr1 : 1 < r
      · rw [indicator_of_mem hr1, indicator_of_mem hr1,
          ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← Real.rpow_natCast r (3 - 1),
          ← Real.rpow_add hr]; norm_num
      · rw [indicator_of_notMem hr1, indicator_of_notMem hr1, mul_zero]
    rw [show G = fun x ↦ (Ioi (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-6 : ℝ))) ‖x - 0‖
        by ext x; simp [G], lintegral_radial_fin_ofReal 3 (by omega) 0 _ hm, hrew,
      setLIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_left.mpr fun _ hr ↦ zero_lt_one.trans hr,
      lintegral_Ioi_rpow_le (s := -4) (by norm_num) one_pos, ← ENNReal.ofReal_mul hsv.le]
    norm_num; ring_nf
  have hG_Om : ∫⁻ x in Omega1 k t β \ ball 0 2, ENNReal.ofReal (‖x‖ ^ (-6 : ℝ)) ≤
      ENNReal.ofReal ((k : ℝ)⁻¹ * (sphereVol 3 / 3)) := by
    have hOm := lintegral_Omega1_of_rot_symm hk ht hβ (by linarith)
      (fun x ↦ by simp only [G, LinearIsometryEquiv.norm_map]) hG_full
    refine (setLIntegral_mono' (measurableSet_Omega1 k t β |>.diff measurableSet_ball)
      fun x hx ↦ ?_).trans ((lintegral_mono_set Set.sdiff_subset).trans_eq hOm)
    have h2x : 2 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx.2
    simp only [G, indicator_of_mem (show ‖x‖ ∈ Ioi (1 : ℝ) by
      simp only [mem_Ioi]; linarith), le_refl]
  have hKδ : 0 ≤ K * deltaBeta β ^ ((ν + γ) / 2) * (k : ℝ) ^ γ :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (deltaBeta_pos hβ).le _)) (by positivity)
  calc ∫⁻ x in Omega1 k t β \ ball 0 2, ENNReal.ofReal (pvIntegrand k t β ν γ x)
      ≤ ENNReal.ofReal (K * deltaBeta β ^ ((ν + γ) / 2) * (k : ℝ) ^ γ) *
          ∫⁻ x in Omega1 k t β \ ball 0 2, ENNReal.ofReal (‖x‖ ^ (-6 : ℝ)) := by
        rw [← lintegral_const_mul (μ := volume.restrict (Omega1 k t β \ ball 0 2))
          _ (continuous_norm.measurable.pow_const _).ennreal_ofReal]
        exact setLIntegral_mono' (measurableSet_Omega1 k t β |>.diff measurableSet_ball)
          fun x hx ↦ (ENNReal.ofReal_le_ofReal (hpt x hx)).trans_eq (ENNReal.ofReal_mul hKδ)
    _ ≤ ENNReal.ofReal (K * (sphereVol 3 / 3) * C1 *
          (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) := by
        refine (mul_le_mul_of_nonneg_left hG_Om zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hKδ]; refine ENNReal.ofReal_le_ofReal ?_
        have hk_bd := hk_f1 k hk
        have hδp : 0 ≤ deltaBeta β ^ ((ν + γ) / 2) := Real.rpow_nonneg (deltaBeta_pos hβ).le _
        have hkg : (k : ℝ) ^ γ * (k : ℝ)⁻¹ = (k : ℝ) ^ (γ - 1) := by
          rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, sub_eq_add_neg]
        calc K * deltaBeta β ^ ((ν + γ) / 2) * (k : ℝ) ^ γ * ((k : ℝ)⁻¹ * (sphereVol 3 / 3))
            = K * (sphereVol 3 / 3) * (deltaBeta β ^ ((ν + γ) / 2) * (k : ℝ) ^ (γ - 1)) := by
              linear_combination K * deltaBeta β ^ ((ν + γ) / 2) * (sphereVol 3 / 3) * hkg
          _ ≤ K * (sphereVol 3 / 3) * (deltaBeta β ^ ((ν + γ) / 2) * (C1 * f1 k ν γ)) := by gcongr
          _ = _ := by ring

/-! ### 3. Cyclic Voronoi Distance Lower Bounds and Polygon Sums -/

/-- Cyclic distance `min j (k - j)` on `Fin k`. -/
def minIndex (k : ℕ) (j : Fin k) : ℕ := min (j : ℕ) (k - (j : ℕ))

/-- Unfolding lemma for `minIndex`. -/
theorem minIndex_def (k : ℕ) (j : Fin k) :
    minIndex k j = min (j : ℕ) (k - (j : ℕ)) := by rfl

/-- Voronoi separation `minIndex k j / k ≤ ‖x - ξ_{t,j}‖` on `Ω₁` for `x ∈ Ω₁`, `j ≠ 0`. -/
theorem dist_Omega1_ge_min {k : ℕ} (hk : 2 ≤ k) [NeZero k] {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1 / 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Omega1 k t β) {j : Fin k} (hj : j ≠ 0) :
    (minIndex k j : ℝ) / k ≤ ‖x - xi k t β j‖ := by
  have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by nlinarith [mul_pos ht (deltaBeta_pos hβ)]
  have hR : 1 / 2 ≤ Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hk0 : (0 : ℝ) < k := by positivity
  have hsin : 2 * (minIndex k j : ℝ) / k ≤ |Real.sin (Real.pi * (j : ℕ) / k)| := by
    by_cases hle : 2 * (j : ℕ) ≤ k
    · have hm : minIndex k j = (j : ℕ) := min_eq_left (by omega)
      have harg : Real.pi * (j : ℕ) / k ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hk0 two_pos]; have : (2 : ℝ) * (j : ℕ) ≤ k := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      rw [hm, show 2 * ((j : ℕ) : ℝ) / k = 2 / Real.pi * (Real.pi * (j : ℕ) / k) by
        field_simp [Real.pi_ne_zero]]
      exact (Real.mul_le_sin (by positivity) harg).trans (le_abs_self _)
    · have hm : minIndex k j = k - (j : ℕ) := min_eq_right (by omega)
      have hk_sub : ((k - (j : ℕ) : ℕ) : ℝ) = k - (j : ℕ) := Nat.cast_sub j.isLt.le
      have harg : Real.pi * ((k - (j : ℕ) : ℕ) : ℝ) / k ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hk0 two_pos, hk_sub]
        have : (k : ℝ) < 2 * (j : ℕ) := by exact_mod_cast (not_le.mp hle)
        nlinarith [Real.pi_pos]
      have hsin_eq : Real.sin (Real.pi * (j : ℕ) / k) =
          Real.sin (Real.pi * ((k - (j : ℕ) : ℕ) : ℝ) / k) := by
        rw [← Real.sin_pi_sub (Real.pi * ((k - (j : ℕ) : ℕ) : ℝ) / k)]
        congr 1; rw [hk_sub]; field_simp [hk0.ne']; ring
      rw [hm, hsin_eq, show 2 * ((k - (j : ℕ) : ℕ) : ℝ) / k =
        2 / Real.pi * (Real.pi * ((k - (j : ℕ) : ℕ) : ℝ) / k) by field_simp [Real.pi_ne_zero]]
      exact (Real.mul_le_sin (by positivity) harg).trans (le_abs_self _)
  have hdist : 2 * (minIndex k j : ℝ) / k ≤ ‖xi k t β 0 - xi k t β j‖ := by
    rw [xi_dist_eq (by omega) (by linarith) j]
    calc 2 * (minIndex k j : ℝ) / k = 2 * (1 / 2) * (2 * (minIndex k j : ℝ) / k) := by ring
      _ ≤ 2 * Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
            |Real.sin (Real.pi * (j : ℕ) / k)| := by gcongr
  have hlt : ‖x - xi k t β 0‖ < ‖x - xi k t β j‖ := (mem_Omega1_iff.mp hx) j hj
  have htr : ‖xi k t β 0 - xi k t β j‖ ≤ ‖x - xi k t β 0‖ + ‖x - xi k t β j‖ := by
    simpa only [norm_sub_rev (xi k t β 0) x, sub_add_sub_cancel] using
      norm_add_le (xi k t β 0 - x) (x - xi k t β j)
  linarith [show 2 * ((minIndex k j : ℝ) / k) = 2 * (minIndex k j : ℝ) / k by ring]

private lemma sum_minIndex_rpow_le_aux (k : ℕ) [NeZero k] (p : ℝ) :
    ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ) ^ p ≤
      2 * ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ p := by
  have hsub (g : Fin k → ℕ) (hinj : ∀ a ∈ Finset.univ.erase (0 : Fin k),
      ∀ b ∈ Finset.univ.erase (0 : Fin k), g a = g b → a = b)
      (hmem : ∀ j ∈ Finset.univ.erase (0 : Fin k), g j ∈ Finset.Icc 1 k) :
      ∑ j ∈ Finset.univ.erase (0 : Fin k), (g j : ℝ) ^ p ≤
        ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ p := by
    rw [← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ) ^ p) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
      fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩; exact hmem j hj
  have h1 := hsub (fun j ↦ (j : ℕ)) (fun a _ b _ h ↦ Fin.ext h) fun j hj ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1), j.isLt.le⟩
  have h2 := hsub (fun j ↦ k - (j : ℕ))
    (fun a _ b _ h ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega))
    fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt j.isLt, Nat.sub_le _ _⟩
  calc ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ) ^ p
      ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), ((j : ℝ) ^ p + ((k - (j : ℕ) : ℕ) : ℝ) ^ p) :=
        Finset.sum_le_sum fun j _ ↦ by
          unfold minIndex
          rcases le_total (j : ℕ) (k - (j : ℕ)) with h | h
          · rw [min_eq_left h]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · rw [min_eq_right h]
            exact le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := by rw [Finset.sum_add_distrib, two_mul]; exact add_le_add h1 h2

/-- Harmonic sum bound over cyclic polygon indices `j ≠ 0`. -/
theorem sum_minIndex_inv_le {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ)⁻¹ ≤
      2 * (1 + (Real.log 2)⁻¹) * Real.log k := by
  have h1 := sum_minIndex_rpow_le_aux k (-1)
  simp_rw [Real.rpow_neg_one] at h1
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log k := by
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  calc ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ)⁻¹
      ≤ 2 * ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ := h1
    _ ≤ 2 * (1 + Real.log k) := by gcongr; exact sum_Icc_inv_le k
    _ ≤ 2 * ((Real.log 2)⁻¹ * Real.log k + Real.log k) := by gcongr
    _ = _ := by ring

/-- Power sum bound over cyclic polygon indices `j ≠ 0` for `-1 < p`. -/
theorem sum_minIndex_rpow_le {p : ℝ} (hp : -1 < p) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k →
      ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ) ^ p ≤ C * (k : ℝ) ^ (p + 1) := by
  obtain ⟨C, _, hsum⟩ := sum_Icc_rpow_le_of_neg_one_lt hp
  exact ⟨2 * C, by positivity, fun k _ hk ↦ (sum_minIndex_rpow_le_aux k p).trans
    ((mul_le_mul_of_nonneg_left (hsum k (by omega)) zero_le_two).trans_eq (by ring))⟩

/-- Uniform `Ω₁` bound `∑_{j ≠ 0} U_{t,j}(x) ≤ C √δ_β k log k` for `t δ_β < 1/2`. -/
theorem sum_Utj_Omega1_le {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, 0 < t → t ≤ b → t * deltaBeta β < 1 / 2 →
      ∀ x ∈ Omega1 k t β,
      ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ≤
        C * Real.sqrt (deltaBeta β) * ((k : ℝ) * Real.log k) := by
  let C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * (2 * (1 + (Real.log 2)⁻¹))
  refine ⟨C, by positivity, fun k _ hk β hβ t ht htb htδ x hx ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have hterm : ∀ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ≤
      ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) * (k : ℝ)) *
        (minIndex k j : ℝ)⁻¹ := fun j hj ↦ by
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hm1 : 1 ≤ minIndex k j :=
      le_min (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)) (Nat.sub_pos_of_lt j.isLt)
    have hm_pos : (0 : ℝ) < minIndex k j := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
    have hdist := dist_Omega1_ge_min hk ht hβ htδ hx hj0
    have hne : x ≠ xi k t β j :=
      sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdist))
    have hinv : ‖x - xi k t β j‖⁻¹ ≤ (k : ℝ) * (minIndex k j : ℝ)⁻¹ := by
      rw [show (k : ℝ) * (minIndex k j : ℝ)⁻¹ = ((minIndex k j : ℝ) / k)⁻¹ by
        field_simp [hk_pos.ne', hm_pos.ne']]
      exact inv_anti₀ (by positivity) hdist
    exact (Utj_le_of_ne ht htb hβ j hne).trans
      ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring))
  calc ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x
      ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) * (k : ℝ)) *
          ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ)⁻¹ :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm
    _ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) * (k : ℝ)) *
          (2 * (1 + (Real.log 2)⁻¹) * Real.log k) := by gcongr; exact sum_minIndex_inv_le hk
    _ = _ := by dsimp only [C]; ring

end Papers.arxiv_2411_07951
