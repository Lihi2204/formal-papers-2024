module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2401_02507.BergmanProjectionNecessity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.TFAE
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Necessity and Main Characterization for the Bergman Projection

Formalization of the necessity direction `(a) ⇒ (c)` and main equivalences
(`\label{prop:main1}`, and `\label{thm:main1}`) from Section 3 and Section 1 of Jean-Marcel
Tanoh
Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection on some weighted
mixed norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`, ll. 175–187 and 390–476).

## Main declarations

* `param_lt_of_isBergmanProjBounded`:
  the necessity implication `(a) ⇒ (c)` (`\alpha + 1 < q(\beta + 1)`).
* `bergmanProj_bounded_iff_of_one_lt` (`prop:main1`),
  `bergmanProj_bounded_iff_of_eq_one` (`prop:largep`), and
  `bergmanProj_bounded_iff` (`thm:main1`):
  equivalence of boundedness of $P_\beta$, boundedness of $P_\beta^+$, and
  $\alpha + 1 < q(\beta + 1)$ for all $1 \le p, q < \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 1 (`ll. 175–187`): `\label{thm:main1}`.
* Section 3 (`ll. 390–476`): `\label{prop:main1}`, `\label{prop:largep}`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2401_02507
noncomputable section
open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 3. Necessity `(a) ⇒ (c)` and Main Theorems (`prop:main1`, `prop:largep`, `thm:main1`) -/

section Necessity

private lemma measurableSet_uhp : MeasurableSet UpperHalfPlane.upperHalfPlaneSet :=
  measurableSet_lt measurable_const Complex.continuous_im.measurable

private lemma case3_N_bound {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) {ε : Bool × Bool} {k p C : ℝ}
    (hp : 1 ≤ p) (hC0 : 0 < C)
    (hC : ∀ f : ℂ → ℂ,
      MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal 1) (ENNReal.ofReal p)
        (uhpVerticalMeasure (omegaWeight Φ ε k) β) volume →
      eMixedUhNorm (omegaWeight Φ ε k) β p 1 (bergmanProj β f) ≤
        ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) β p 1 f)
    (hk_or_ε : 0 ≤ k ∨ ε.1 = false)
    {δ M₀ W12 W_hi w_min c_α c_p c₁ C_R : ℝ}
    (hδ0 : 0 < δ) (hδ_def : δ = min (1 / 2) (1 / (5 * (2 + β)))) (hM₀ : 0 < M₀)
    (hW12 : W12 = 1 + max (Real.log (Φ 1)) 0 + max (Real.log (Φ 2)) 0)
    (hW_hi : W_hi = if 0 ≤ k then W12 ^ k else 1)
    (hw_min : w_min = if 0 ≤ k then 1 else (1 + max (Real.log (Φ 1)) 0) ^ k)
    (hWhi : 0 < W_hi) (hwmin : 0 < w_min)
    (hc_α : c_α = ((2 : ℝ) ^ (β + 1) - 1) / (β + 1)) (hcα : 0 < c_α)
    (hc_p : c_p = if p = 1 then Real.log 2 else (1 - (1 / 8 : ℝ) ^ (1 - 1 / p)) / (1 - 1 / p))
    (hc₁_def : c₁ = ‖bergmanConst β‖ * ((1 / 2) * (8 * M₀) ^ (-(2 + β))) *
      c_α ^ 2 * (2 * M₀) ^ (1 / p) * c_p * w_min)
    (hc₁ : 0 < c₁)
    (hCR_def : C_R = C * (Real.log (2 * M₀) + Real.log 2) ^ (1 / p) * (W_hi * c_α))
    (hCR : 0 < C_R)
    (hint_dyad : ∀ {r : ℝ}, 0 < r → ∫ y in Set.Ioo r (2 * r), y ^ β = c_α * r ^ (β + 1))
    (hM₀_def : M₀ = 4 / δ) (hM₀_ge : 8 ≤ M₀) :
    ∀ N : ℕ, 1 ≤ N →
      (if p = 1 then ((N * (N + 1) / 2 : ℕ) : ℝ) else (N : ℝ)) * c₁ ≤
        C_R * ((N : ℝ) + 1) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  intro N hN1
  let r₀ : ℝ := if 0 ≤ k then 1 else (4 * M₀ * (2 : ℝ) ^ (N + 1))⁻¹
  have hr₀ : 0 < r₀ := by dsimp [r₀]; split_ifs <;> positivity
  let S_v := Set.Ioo r₀ (2 * r₀)
  let S_u := Set.Ioo (2 * r₀) (4 * M₀ * (2 : ℝ) ^ (N + 1) * r₀)
  let gv : ℝ → ℝ := fun _ ↦ r₀ ^ (-(β + 1))
  let gu : ℝ → ℝ := fun u ↦ u ^ (-1 / p)
  have hgu_meas : Measurable gu := measurable_id.pow_const (-1 / p)
  have hgu_nn : ∀ u ∈ S_u, 0 ≤ gu u := fun u hu ↦
    Real.rpow_nonneg (lt_trans (by positivity) hu.1).le _
  have hgv_int : ∫ v in S_v, gv v * v ^ β = c_α := by
    dsimp [gv]; rw [integral_const_mul, hint_dyad hr₀, mul_left_comm,
      ← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero, mul_one]
  have hw_Sv : ∀ v ∈ S_v, (weightOmega Φ ε v) ^ k ≤ W_hi := by
    intro v hv; by_cases hk0 : 0 ≤ k
    · have hWhi_eq : W_hi = W12 ^ k := hW_hi ▸ ite_eq_left_iff.mpr fun h ↦ absurd hk0 h
      have hr01 : r₀ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hk0 h
      have hv' : v ∈ Set.Ioo (1 : ℝ) 2 := by simpa [S_v, hr01] using hv
      rw [hWhi_eq, hW12]
      exact Real.rpow_le_rpow (weightOmega_pos Φ ε v).le
        (weightOmega_le_of_Ioo_one_two hΦ ε hv'.1 hv'.2) hk0
    · have hWhi_eq : W_hi = 1 := hW_hi ▸ ite_eq_right_iff.mpr fun h ↦ absurd h hk0
      rw [hWhi_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_weightOmega Φ ε v) (not_le.mp hk0).le
  let f_N : ℂ → ℂ := fun w ↦
    (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ)) (w.im, w.re)
  have hIu_eq : (∫⁻ u in S_u, ENNReal.ofReal (gu u) ^ p) =
      ENNReal.ofReal (Real.log (2 * M₀ * (2 : ℝ) ^ (N + 1))) := by
    have hpow : ∀ u ∈ S_u, ENNReal.ofReal (gu u) ^ p = ENNReal.ofReal u⁻¹ := fun u hu ↦ by
      have hu0 : 0 < u := lt_trans (by positivity) hu.1
      rw [ENNReal.ofReal_rpow_of_nonneg (hgu_nn u hu) hp0.le]
      congr 1; dsimp [gu]; rw [← Real.rpow_mul hu0.le,
        show (-1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpow,
      lintegral_inv_Ioo_eq (by positivity) (by positivity)]
    congr 2; field_simp [hr₀.ne']; ring
  have hIv_le : (∫⁻ v in S_v,
      ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ β) * ENNReal.ofReal (gv v) ^ (1 : ℝ)) ≤
      ENNReal.ofReal (W_hi * c_α) := by
    simp only [ENNReal.rpow_one]
    have hle_ind : (∫⁻ v in S_v,
        ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ β) * ENNReal.ofReal (gv v)) ≤
        ∫⁻ v in S_v, ENNReal.ofReal (W_hi * (gv v * v ^ β)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun v ↦ ?_
      by_cases hv : v ∈ Set.Ioo r₀ (2 * r₀)
      · simp only [hv, Set.indicator_of_mem]
        have hv0 : 0 < v := hr₀.trans hv.1
        have hprod_nn : 0 ≤ (weightOmega Φ ε v) ^ k * v ^ β :=
          mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε v).le k) (Real.rpow_nonneg hv0.le β)
        rw [← ENNReal.ofReal_mul hprod_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (weightOmega Φ ε v) ^ k * v ^ β * gv v
            ≤ W_hi * v ^ β * gv v :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw_Sv v hv)
                (Real.rpow_nonneg hv0.le β)) (Real.rpow_nonneg hr₀.le _)
          _ = W_hi * (gv v * v ^ β) := by ring
      · simp [hv]
    refine hle_ind.trans_eq ?_
    dsimp [S_v, gv]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((((integrableOn_rpow_Ioo hβ (by linarith : (0 : ℝ) < 2 * r₀)).mono_set
        (Set.Ioo_subset_Ioo_left hr₀.le)).const_mul (r₀ ^ (-(β + 1)))).const_mul W_hi)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv ↦
        mul_nonneg hWhi.le (mul_nonneg (Real.rpow_nonneg hr₀.le _)
          (Real.rpow_nonneg (hr₀.trans hv.1).le β)))), integral_const_mul, hgv_int]
  have hf_eq := eMixedUhNorm_rect_eq hΦ.isGrowthFunction (ε := ε) (k := k) (α := β)
    (S_v := S_v) (S_u := S_u) (gv := gv) (gu := gu)
    hp le_rfl measurableSet_Ioo measurableSet_Ioo
    (fun _ hv ↦ hr₀.trans hv.1) measurable_const hgu_meas
    (fun _ _ ↦ Real.rpow_nonneg hr₀.le _) hgu_nn (hIu_eq ▸ ENNReal.ofReal_ne_top)
  have hf_lt : eMixedUhNorm (omegaWeight Φ ε k) β p 1 f_N < ∞ := by
    change eMixedUhNorm (omegaWeight Φ ε k) β p 1
      (fun w : ℂ ↦ (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ))
        (w.im, w.re)) < ∞
    rw [hf_eq]; exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
        (hIu_eq ▸ ENNReal.ofReal_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1)
        (lt_of_le_of_lt hIv_le ENNReal.ofReal_lt_top).ne)
  let S'_v : ℕ → Set ℝ := fun m ↦ Set.Ioo ((2 : ℝ) ^ m * r₀) ((2 : ℝ) ^ (m + 1) * r₀)
  let S'_u : ℕ → Set ℝ := fun m ↦
    Set.Ioo (-4 * M₀ * ((2 : ℝ) ^ m * r₀)) (-2 * M₀ * ((2 : ℝ) ^ m * r₀))
  have hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint S'_v := by
    intro m _ n _ hmn; refine Set.disjoint_left.mpr fun y hym hyn ↦ ?_
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have h2 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
      linarith [hym.2, hyn.1, mul_le_mul_of_nonneg_right h2 hr₀.le]
    · have h2 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
      linarith [hyn.2, hym.1, mul_le_mul_of_nonneg_right h2 hr₀.le]
  have hm_term : ∀ m ∈ Finset.Icc 1 N,
      ENNReal.ofReal ((if p = 1 then (m : ℝ) else 1) * c₁) ≤
        ∫⁻ y in S'_v m,
          eLpNorm (fun x : ℝ ↦ bergmanProj β f_N (uhpCoord (y, x)))
            (ENNReal.ofReal p) volume ∂(lineWeightMeasure Φ ε k β) := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    let a : ℝ := (2 : ℝ) ^ m * r₀
    have ha : 0 < a := by dsimp [a]; positivity
    have ha_ge : 2 * r₀ ≤ a := by
      dsimp [a]; have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hm1; nlinarith
    let T_u := Set.Ioo (2 * r₀) (M₀ * a)
    have hTu_lt : 2 * r₀ < M₀ * a := by nlinarith
    have hTu_sub : T_u ⊆ S_u := fun u hu ↦ ⟨hu.1, hu.2.trans_le (by
      dsimp [a]
      have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ one_le_two (by omega)
      calc M₀ * ((2 : ℝ) ^ m * r₀) ≤ (4 * M₀) * ((2 : ℝ) ^ (N + 1) * r₀) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h2m hr₀.le)
              (by positivity) (by positivity)
        _ = 4 * M₀ * (2 : ℝ) ^ (N + 1) * r₀ := by ring)⟩
    let L_m : ℝ := ‖bergmanConst β‖ * ((1 / 2) * (8 * M₀ * a) ^ (-(2 + β))) *
      (∫ v in S_v, gv v * v ^ β) * (∫ u in T_u, gu u)
    have hLm_nn : 0 ≤ L_m := by
      dsimp [L_m]; rw [hgv_int]
      exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) hcα.le)
        (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ hgu_nn u (hTu_sub hu))
    have hcg_cone : ∀ y ∈ S'_v m, ∀ x ∈ S'_u m, ∀ v ∈ S_v, ∀ u ∈ S_u,
        (M₀ * a ≤ (Complex.exp ((-Real.pi : ℝ) * Complex.I) *
            (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
          |(Complex.exp ((-Real.pi : ℝ) * Complex.I) *
            (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
            δ * (Complex.exp ((-Real.pi : ℝ) * Complex.I) *
              (uhpCoord (y, x) - star (uhpCoord (v, u)))).re) ∧
        (Complex.exp ((-Real.pi : ℝ) * Complex.I) *
          (uhpCoord (y, x) - star (uhpCoord (v, u)))).im ≤ 0 := by
      intro y hy x hx v hv u hu
      have hy_lt : y < 2 * a := hy.2.trans_eq (by dsimp [a]; rw [pow_succ', mul_assoc])
      have hv_lt : v < a := hv.2.trans_le ha_ge
      have hδMa : δ * (M₀ * a) = 4 * a := by rw [hM₀_def]; field_simp [hδ0.ne']
      have hc := cone_geom_pi (R_lo := M₀ * a) (R_up := (u - x) + (y + v)) hδ0.le
        (mul_nonneg hM₀.le ha.le) (by linarith [hx.2, hu.1])
        (by linarith [hy.1, hr₀.trans hv.1]) (by linarith [hy_lt, hv_lt, ha]) (le_refl _)
      exact ⟨hc.1, hc.2.1⟩
    have hcg_geom : ∀ y ∈ S'_v m, ∀ x ∈ S'_u m, ∀ v ∈ S_v, ∀ u ∈ T_u,
        ‖Complex.exp ((-Real.pi : ℝ) * Complex.I) *
          (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ 8 * M₀ * a := by
      intro y hy x hx v hv u hu
      have hy_lt : y < 2 * a := hy.2.trans_eq (by dsimp [a]; rw [pow_succ', mul_assoc])
      have hv_lt : v < a := hv.2.trans_le ha_ge
      have hδMa : δ * (M₀ * a) = 4 * a := by rw [hM₀_def]; field_simp [hδ0.ne']
      have h3a : 3 * a ≤ 3 * M₀ * a := by nlinarith
      exact (cone_geom_pi (R_lo := M₀ * a) (R_up := 8 * M₀ * a) hδ0.le
        (mul_nonneg hM₀.le ha.le) (by linarith [hx.2, hu.1])
        (by linarith [hy.1, hr₀.trans hv.1]) (by linarith [hy_lt, hv_lt, ha])
        (by linarith [hu.2, hx.1, hy_lt, hv_lt])).2.2
    have hgu_cont : ContinuousOn gu (Set.Icc (2 * r₀) (4 * M₀ * (2 : ℝ) ^ (N + 1) * r₀)) :=
      continuousOn_id.rpow_const fun u (hu : u ∈ Set.Icc (2 * r₀) _) ↦
        Or.inl (lt_of_lt_of_le (by positivity) hu.1).ne'
    have hgu_int : IntegrableOn gu S_u :=
      hgu_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hslice := eMixedUhNorm_lintegral_rect_ge hΦ.isGrowthFunction (ε := ε) (k := k)
      (α := β) hp measurableSet_Ioo measurableSet_Ioo (fun y hy ↦ ha.trans hy.1) hLm_nn
      fun y hy x hx ↦ by
        simpa [f_N, L_m] using bergmanProj_rect_lower hβ
          (S_v := S_v) (S_u := S_u) (T_u := T_u) (gv := gv) (gu := gu)
          (R_lo := M₀ * a) (R_up := 8 * M₀ * a)
          measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo hTu_sub
          measurable_const hgu_meas
          (fun _ _ ↦ Real.rpow_nonneg hr₀.le _) hgu_nn
          ((integrableOn_rpow_Ioo hβ (by linarith : (0 : ℝ) < 2 * r₀)).mono_set
            (Set.Ioo_subset_Ioo_left hr₀.le) |>.const_mul _)
          hgu_int (fun _ hv ↦ hr₀.trans hv.1) (Or.inr rfl) (mul_pos hM₀ ha)
          (fun v hv u hu ↦ by
            have h1 := (hcg_cone y hy x hx v hv u hu).1
            rwa [← hδ_def])
          (fun _ v hv u hu ↦ (hcg_cone y hy x hx v hv u hu).2)
          (fun v hv u hu ↦ hcg_geom y hy x hx v hv u hu)
    have hSv'_ge : ENNReal.ofReal (w_min * c_α * a ^ (β + 1)) ≤
        ∫⁻ y in S'_v m, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ β) := by
      have hw' : ∀ y ∈ S'_v m, w_min ≤ (weightOmega Φ ε y) ^ k := by
        intro y hy; by_cases hk0 : 0 ≤ k
        · rw [hw_min, ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
          exact Real.one_le_rpow (one_le_weightOmega Φ ε y) hk0
        · rw [hw_min, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
          have hk_neg : k < 0 := lt_of_not_ge hk0
          have hy_lt1 : y < 1 := by
            have h2 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (N + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hmN 1)
            have hmul : (2 : ℝ) ^ (m + 1) * r₀ < 1 := by
              dsimp [r₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), ← div_eq_mul_inv,
                div_lt_one (by positivity)]
              nlinarith [pow_pos (zero_lt_two (α := ℝ)) (N + 1)]
            linarith [hy.2]
          exact Real.rpow_le_rpow_of_nonpos (weightOmega_pos Φ ε y)
            (weightOmega_le_of_Ioo_zero_one_false hΦ (hk_or_ε.resolve_left hk0)
              (ha.trans hy.1) hy_lt1) hk_neg.le
      have ha2 : a < (2 : ℝ) ^ (m + 1) * r₀ := by
        rw [show (2 : ℝ) ^ (m + 1) * r₀ = 2 * a by dsimp [a]; rw [pow_succ', mul_assoc]]
        linarith
      refine (lintegral_weightOmega_Ioo_ge ha ha2 hβ hwmin.le hw').trans_eq' ?_
      rw [show (2 : ℝ) ^ (m + 1) * r₀ = 2 * a by dsimp [a]; rw [pow_succ', mul_assoc],
        Real.mul_rpow zero_le_two ha.le, hc_α]; ring_nf
    have hgu_int_ge : ((if p = 1 then (m : ℝ) else 1) * c_p) * a ^ (1 - 1 / p) ≤
        ∫ u in T_u, gu u := by
      rw [hc_p]; dsimp [gu, T_u]; split_ifs with hp1
      · subst hp1; simp only [neg_div, one_div, inv_one, Real.rpow_neg_one, sub_self,
          Real.rpow_zero, mul_one]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hTu_lt.le,
          integral_inv_of_pos (mul_pos zero_lt_two hr₀) (mul_pos hM₀ ha), ← Real.log_pow]
        exact Real.log_le_log (pow_pos zero_lt_two m) (by
          rw [le_div_iff₀ (mul_pos zero_lt_two hr₀)]; dsimp [a]
          nlinarith [pow_pos (zero_lt_two (α := ℝ)) m])
      · have h1p : 0 < 1 - 1 / p :=
          sub_pos.mpr (div_lt_one hp0 |>.mpr (lt_of_le_of_ne hp (Ne.symm hp1)))
        have hneg1p' : -1 < -1 / p := by
          have : 1 / p < 1 := (div_lt_one hp0).mpr (lt_of_le_of_ne hp (Ne.symm hp1))
          rw [neg_div]; linarith
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hTu_lt.le,
          integral_rpow (Or.inl hneg1p'), one_mul,
          show -1 / p + 1 = 1 - 1 / p by ring]
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ h1p.le
        have h2r_le : (2 * r₀) ^ (1 - 1 / p) ≤ a ^ (1 - 1 / p) :=
          Real.rpow_le_rpow (by positivity) ha_ge h1p.le
        have h8a_le : (8 * a) ^ (1 - 1 / p) ≤ (M₀ * a) ^ (1 - 1 / p) :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hM₀_ge ha.le) h1p.le
        have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (1 - 1 / p) := Real.one_le_rpow (by norm_num) h1p.le
        have h18_le1 : (1 / 8 : ℝ) ^ (1 - 1 / p) ≤ 1 :=
          Real.rpow_le_one (by norm_num) (by norm_num) h1p.le
        have h8_cancel : (8 : ℝ) ^ (1 - 1 / p) * (1 / 8 : ℝ) ^ (1 - 1 / p) = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num),
            show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.one_rpow]
        have hcoeff_le : 1 - (1 / 8 : ℝ) ^ (1 - 1 / p) ≤ (8 : ℝ) ^ (1 - 1 / p) - 1 := by
          have hmul : 1 * (1 - (1 / 8 : ℝ) ^ (1 - 1 / p)) ≤
              (8 : ℝ) ^ (1 - 1 / p) * (1 - (1 / 8 : ℝ) ^ (1 - 1 / p)) :=
            mul_le_mul_of_nonneg_right h8_ge1 (sub_nonneg.mpr h18_le1)
          rw [one_mul, mul_sub, mul_one, h8_cancel] at hmul
          exact hmul
        calc (1 - (1 / 8 : ℝ) ^ (1 - 1 / p)) * a ^ (1 - 1 / p)
            ≤ ((8 : ℝ) ^ (1 - 1 / p) - 1) * a ^ (1 - 1 / p) :=
              mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg ha.le _)
          _ = (8 * a) ^ (1 - 1 / p) - a ^ (1 - 1 / p) := by
              rw [sub_mul, one_mul, Real.mul_rpow (by norm_num) ha.le]
          _ ≤ (M₀ * a) ^ (1 - 1 / p) - (2 * r₀) ^ (1 - 1 / p) :=
              sub_le_sub h8a_le h2r_le
    have hLm_ge : ‖bergmanConst β‖ * ((1 / 2) * (8 * M₀) ^ (-(2 + β))) *
        c_α * ((if p = 1 then (m : ℝ) else 1) * c_p) * a ^ (-(2 + β) + (1 - 1 / p)) ≤ L_m := by
      dsimp [L_m]; rw [hgv_int, Real.mul_rpow (by positivity) ha.le, Real.rpow_add ha]
      calc ‖bergmanConst β‖ * ((1 / 2) * (8 * M₀) ^ (-(2 + β))) * c_α *
            ((if p = 1 then (m : ℝ) else 1) * c_p) * (a ^ (-(2 + β)) * a ^ (1 - 1 / p))
          = ‖bergmanConst β‖ * ((1 / 2) * ((8 * M₀) ^ (-(2 + β)) * a ^ (-(2 + β)))) *
              c_α * (((if p = 1 then (m : ℝ) else 1) * c_p) * a ^ (1 - 1 / p)) := by ring
        _ ≤ _ := by gcongr
    rw [show volume (S'_u m) = ENNReal.ofReal (2 * M₀ * a) by
      dsimp [S'_u]; rw [Real.volume_Ioo]; congr 1; ring,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
      ← ENNReal.ofReal_mul hLm_nn] at hslice
    have hslice' : ENNReal.ofReal (L_m * (2 * M₀ * a) ^ (1 / p)) *
        ∫⁻ y in S'_v m, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ β) ≤
        ∫⁻ y in S'_v m, eLpNorm (fun x : ℝ ↦ bergmanProj β f_N (uhpCoord (y, x)))
          (ENNReal.ofReal p) volume ∂(lineWeightMeasure Φ ε k β) := by
      simpa only [S'_v, a, pow_succ', mul_assoc, f_N, Complex.ofReal_mul] using hslice
    refine le_trans ?_ ((mul_le_mul_right hSv'_ge _).trans hslice')
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) ha.le]
    have hcancel_a : a ^ (-(2 + β) + (1 - 1 / p)) * a ^ (1 / p) * a ^ (β + 1) = 1 := by
      rw [← Real.rpow_add ha, ← Real.rpow_add ha,
        show -(2 + β) + (1 - 1 / p) + 1 / p + (β + 1) = 0 by ring, Real.rpow_zero]
    have hcoeff : (if p = 1 then (m : ℝ) else 1) * c₁ =
        (‖bergmanConst β‖ * ((1 / 2) * (8 * M₀) ^ (-(2 + β))) *
          c_α * ((if p = 1 then (m : ℝ) else 1) * c_p) * a ^ (-(2 + β) + (1 - 1 / p))) *
          ((2 * M₀) ^ (1 / p) * a ^ (1 / p)) * (w_min * c_α * a ^ (β + 1)) := by
      calc (if p = 1 then (m : ℝ) else 1) * c₁
          = ((if p = 1 then (m : ℝ) else 1) * c₁) *
              (a ^ (-(2 + β) + (1 - 1 / p)) * a ^ (1 / p) * a ^ (β + 1)) := by
            rw [hcancel_a, mul_one]
        _ = _ := by rw [hc₁_def]; ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLm_ge (by positivity)) (by positivity)
  have hsum_Icc : ∑ m ∈ Finset.Icc 1 N,
      ENNReal.ofReal ((if p = 1 then (m : ℝ) else 1) * c₁) =
      ENNReal.ofReal ((if p = 1 then ((N * (N + 1) / 2 : ℕ) : ℝ) else (N : ℝ)) * c₁) := by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (f := fun m : ℕ ↦ (if p = 1 then (m : ℝ) else 1) * c₁)
      (fun m _ ↦ mul_nonneg (by split_ifs <;> positivity) hc₁.le)]
    congr 1; rw [← Finset.sum_mul]; congr 1
    split_ifs with hp1
    · have hsum_nat : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Finset.Icc 1 M, m = M * (M + 1) / 2 := by
        intro M hM; induction M with
        | zero => omega
        | succ n ih =>
          rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega), ih hn]
            apply Nat.mul_right_cancel zero_lt_two
            rw [Nat.add_mul, Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd,
              Nat.div_mul_cancel (Nat.even_mul_succ_self (n + 1)).two_dvd]
            ring
      rw [← Nat.cast_sum, hsum_nat N hN1]
    · simp [Finset.sum_const, Nat.card_Icc]
  have hm_proj : AEStronglyMeasurable
      (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ bergmanProj β f_N (uhpCoord (y, x)))
        (ENNReal.ofReal p) volume) (lineWeightMeasure Φ ε k β) := by
    have hg_meas : Measurable (Function.uncurry fun (yx : ℝ × ℝ) (w : ℂ) ↦
        bergmanKernel β (uhpCoord yx) w * ((w.im ^ β : ℝ) : ℂ) * f_N w) :=
      (measurable_bergmanKernel_mul_im β).mul ((measurable_rect_indicator
        measurableSet_Ioo measurableSet_Ioo measurable_const hgu_meas).comp measurable_snd)
    have hproj_eq : (fun yx : ℝ × ℝ ↦ bergmanProj β f_N (uhpCoord yx)) =
        (fun yx : ℝ × ℝ ↦ ∫ w in UpperHalfPlane.upperHalfPlaneSet,
          bergmanKernel β (uhpCoord yx) w * ((w.im ^ β : ℝ) : ℂ) * f_N w) := by
      ext yx; simp only [bergmanProj_def]
      refine setIntegral_congr_fun measurableSet_uhp fun w _ ↦ ?_
      ring
    have hslice_meas := aestronglyMeasurable_slice_eLpNorm
      (μ := lineWeightMeasure Φ ε k β)
      (f := fun yx : ℝ × ℝ ↦ ∫ w in UpperHalfPlane.upperHalfPlaneSet,
        bergmanKernel β (uhpCoord yx) w * ((w.im ^ β : ℝ) : ℂ) * f_N w)
      hp (hg_meas.aestronglyMeasurable.integral_prod_right')
    exact hslice_meas.congr (Eventually.of_forall fun y ↦ by
      simp only; congr 1; funext x; exact (congr_fun hproj_eq (y, x)).symm)
  have htot : ENNReal.ofReal ((if p = 1 then ((N * (N + 1) / 2 : ℕ) : ℝ) else (N : ℝ)) * c₁) ≤
      ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) β p 1 f_N := by
    calc ENNReal.ofReal ((if p = 1 then ((N * (N + 1) / 2 : ℕ) : ℝ) else (N : ℝ)) * c₁)
        = ∑ m ∈ Finset.Icc 1 N, ENNReal.ofReal ((if p = 1 then (m : ℝ) else 1) * c₁) :=
          hsum_Icc.symm
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∫⁻ y in S'_v m,
            eLpNorm (fun x : ℝ ↦ bergmanProj β f_N (uhpCoord (y, x)))
              (ENNReal.ofReal p) volume ∂(lineWeightMeasure Φ ε k β) :=
          Finset.sum_le_sum hm_term
      _ = ∫⁻ y in ⋃ m ∈ Finset.Icc 1 N, S'_v m,
            eLpNorm (fun x : ℝ ↦ bergmanProj β f_N (uhpCoord (y, x)))
              (ENNReal.ofReal p) volume ∂(lineWeightMeasure Φ ε k β) :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm
      _ ≤ ∫⁻ y : ℝ, eLpNorm (fun x : ℝ ↦ bergmanProj β f_N (uhpCoord (y, x)))
            (ENNReal.ofReal p) volume ∂(lineWeightMeasure Φ ε k β) :=
          setLIntegral_le_lintegral _ _
      _ = eMixedUhNorm (omegaWeight Φ ε k) β p 1 (bergmanProj β f_N) := by
          rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
            uhpVerticalMeasure_omegaWeight_eq_lineWeightMeasure,
            ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hm_proj]
          simp only [eNorm_eq_self]
      _ ≤ ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) β p 1 f_N :=
          hC f_N (MeasureTheory.memProdLp_iff.mpr ⟨aestronglyMeasurable_uhp_rect_indicator _
            measurableSet_Ioo measurableSet_Ioo measurable_const hgu_meas, hf_lt⟩)
  have hrhs_fN : ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) β p 1 f_N ≤
      ENNReal.ofReal (C_R * ((N : ℝ) + 1) ^ (1 / p)) := by
    change ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) β p 1
      (fun w : ℂ ↦ (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ))
        (w.im, w.re)) ≤ _
    have h2N1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := one_le_pow₀ one_le_two
    have h2M0 : (1 : ℝ) ≤ 2 * M₀ := by linarith
    have h2M0_N : (1 : ℝ) ≤ 2 * M₀ * (2 : ℝ) ^ (N + 1) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ 2 * M₀ * (2 : ℝ) ^ (N + 1) := mul_le_mul h2M0 h2N1 zero_le_one (by positivity)
    have hlog_nn : 0 ≤ Real.log (2 * M₀ * (2 : ℝ) ^ (N + 1)) := Real.log_nonneg h2M0_N
    rw [hf_eq, hIu_eq, div_one, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hlog_nn (one_div_nonneg.mpr hp0.le)]
    refine (mul_le_mul_right (mul_le_mul_right hIv_le _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_2M0_nn : 0 ≤ Real.log (2 * M₀) := Real.log_nonneg h2M0
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlog_sum_pos : 0 ≤ Real.log (2 * M₀) + Real.log 2 := add_nonneg hlog_2M0_nn hlog2_nn
    have hN1_pos : (0 : ℝ) ≤ (N : ℝ) + 1 := Nat.cast_add_one_pos N |>.le
    have hlog_le : Real.log (2 * M₀ * (2 : ℝ) ^ (N + 1)) ≤
        (Real.log (2 * M₀) + Real.log 2) * ((N : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add_one]
      have h1 : Real.log (2 * M₀) ≤ Real.log (2 * M₀) * ((N : ℝ) + 1) :=
        le_mul_of_one_le_right hlog_2M0_nn (by linarith [Nat.cast_nonneg (α := ℝ) N])
      linarith
    have hpow_le := (Real.rpow_le_rpow hlog_nn hlog_le
      (one_div_nonneg.mpr hp0.le)).trans_eq (Real.mul_rpow hlog_sum_pos hN1_pos)
    rw [hCR_def]
    calc C * ((Real.log (2 * M₀ * (2 : ℝ) ^ (N + 1))) ^ (1 / p) * (W_hi * c_α))
        ≤ C * (((Real.log (2 * M₀) + Real.log 2) ^ (1 / p) * ((N : ℝ) + 1) ^ (1 / p)) *
            (W_hi * c_α)) := by gcongr
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCR.le
    (Real.rpow_nonneg (by positivity) _))).mp (htot.trans hrhs_fN)

/-- Necessity of `α + 1 < q * (β + 1)` for boundedness of $P_\beta$ on
$L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ (`1 ≤ p, q < ∞`). -/
theorem param_lt_of_isBergmanProjBounded {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) {ε : Bool × Bool} {k α p q : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hα : -1 < α)
    (hbound : IsBergmanProjBounded β Φ ε k α p q) :
    α + 1 < q * (β + 1) := by
  by_contra hnot
  have hle : q * (β + 1) ≤ α + 1 := not_lt.mp hnot
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hβ1 : 0 < β + 1 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨C, hC0, hC_all⟩ := hbound
  have hC : ∀ f : ℂ → ℂ,
      MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p)
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
      eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) ≤
        ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f :=
    fun f hf ↦ (hC_all f hf).2
  let δ : ℝ := min (1 / 2) (1 / (5 * (2 + β)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hint_const : ∀ {a b : ℝ}, a ≤ b → ∫ _ : ℝ in Set.Ioo a b, (1 : ℝ) = b - a := fun hab ↦ by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]
  by_cases hcase1 : q * (β + 1) < α + 1 ∨ (q = 1 ∧ β = α ∧ k < 0 ∧ ε.1 = true)
  · exact False.elim (param_lt_of_isBergmanProjBounded_case1 hΦ hβ hp hq hα hC0 hC hcase1)
  · push Not at hcase1
    obtain ⟨hge, hnot_special⟩ := hcase1
    have heq : q * (β + 1) = α + 1 := le_antisymm hle hge
    rcases eq_or_lt_of_le hq with rfl | hq1
    · -- Case 3: `q = 1 ∧ β = α ∧ ¬ (k < 0 ∧ ε.1 = true)`
      have hβα : β = α := by linarith
      subst hβα
      have hk_or_ε : 0 ≤ k ∨ ε.1 = false := by
        rcases le_or_gt 0 k with hk0 | hk0
        · exact Or.inl hk0
        · refine Or.inr ?_; cases hε : ε.1
          · rfl
          · exfalso; exact hnot_special rfl rfl hk0 hε
      let M₀ : ℝ := 4 / δ
      have hM₀_ge : 8 ≤ M₀ := by dsimp [M₀]; rw [le_div_iff₀ hδ0]; linarith
      have hM₀ : 0 < M₀ := by linarith
      let W12 : ℝ := 1 + max (Real.log (Φ 1)) 0 + max (Real.log (Φ 2)) 0
      have hW12 : 1 ≤ W12 := by
        dsimp [W12]; linarith [le_max_right (Real.log (Φ 1)) 0, le_max_right (Real.log (Φ 2)) 0]
      let W_hi : ℝ := if 0 ≤ k then W12 ^ k else 1
      let w_min : ℝ := if 0 ≤ k then 1 else (1 + max (Real.log (Φ 1)) 0) ^ k
      have hWhi : 0 < W_hi := by dsimp [W_hi]; split_ifs <;> positivity
      have hwmin : 0 < w_min := by
        dsimp [w_min]; split_ifs
        · exact zero_lt_one
        · exact Real.rpow_pos_of_pos (by linarith [le_max_right (Real.log (Φ 1)) 0]) k
      let c_α : ℝ := ((2 : ℝ) ^ (β + 1) - 1) / (β + 1)
      have hcα : 0 < c_α := div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hβ1)) hβ1
      have hint_dyad : ∀ {r : ℝ}, 0 < r → ∫ y in Set.Ioo r (2 * r), y ^ β = c_α * r ^ (β + 1) := by
        intro r hr
        have htot := integral_rpow_Ioo hβ (by linarith : (0 : ℝ) < 2 * r)
        have hlo := integral_rpow_Ioo hβ hr
        have hdisj_ioc : Disjoint (Set.Ioc 0 r) (Set.Ioc r (2 * r)) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
        have hunion : ∫ y in Set.Ioc 0 (2 * r), y ^ β =
            (∫ y in Set.Ioc 0 r, y ^ β) + ∫ y in Set.Ioc r (2 * r), y ^ β := by
          rw [← Set.Ioc_union_Ioc_eq_Ioc hr.le (by linarith),
            setIntegral_union hdisj_ioc measurableSet_Ioc
              ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_rpow_Ioo hβ hr))
              ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
                ((integrableOn_rpow_Ioo hβ (by linarith : (0 : ℝ) < 2 * r)).mono_set
                  (Set.Ioo_subset_Ioo_left hr.le)))]
        simp only [integral_Ioc_eq_integral_Ioo] at hunion
        rw [htot, hlo] at hunion
        have hsub : ∫ y in Set.Ioo r (2 * r), y ^ β =
            (2 * r) ^ (1 + β) / (1 + β) - r ^ (1 + β) / (1 + β) := by linarith
        rw [hsub, Real.mul_rpow zero_le_two hr.le, add_comm 1 β]; dsimp [c_α]; ring
      let c_p : ℝ := if p = 1 then Real.log 2 else (1 - (1 / 8 : ℝ) ^ (1 - 1 / p)) / (1 - 1 / p)
      have hcp : 0 < c_p := by
        dsimp [c_p]; split_ifs with hp1
        · exact Real.log_pos one_lt_two
        · have h1p : 0 < 1 - 1 / p :=
            sub_pos.mpr (div_lt_one hp0 |>.mpr (lt_of_le_of_ne hp (Ne.symm hp1)))
          exact div_pos (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) h1p)) h1p
      let c₁ : ℝ := ‖bergmanConst β‖ * ((1 / 2) * (8 * M₀) ^ (-(2 + β))) *
        c_α ^ 2 * (2 * M₀) ^ (1 / p) * c_p * w_min
      let C_R : ℝ := C * (Real.log (2 * M₀) + Real.log 2) ^ (1 / p) * (W_hi * c_α)
      have hc₁ : 0 < c₁ := by dsimp [c₁]; have := bergmanConst_ne_zero hβ; positivity
      have hCR : 0 < C_R := by
        dsimp [C_R]; have : 0 < Real.log (2 * M₀) + Real.log 2 :=
          add_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
        positivity
      have hN_bound : ∀ N : ℕ, 1 ≤ N →
          (if p = 1 then ((N * (N + 1) / 2 : ℕ) : ℝ) else (N : ℝ)) * c₁ ≤
            C_R * ((N : ℝ) + 1) ^ (1 / p) :=
        case3_N_bound hΦ hβ hp hC0 hC hk_or_ε hδ0 rfl hM₀ rfl rfl rfl hWhi hwmin rfl hcα rfl rfl
          hc₁ rfl hCR hint_dyad rfl hM₀_ge
      rcases eq_or_lt_of_le hp with rfl | hp1
      · have hN_bound' : ∀ N : ℕ, 1 ≤ N →
            ((N * (N + 1) / 2 : ℕ) : ℝ) * c₁ ≤ C_R * ((N : ℝ) + 1) := by
          intro N hN1
          have hb := hN_bound N hN1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), div_one, Real.rpow_one] at hb
          exact hb
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_R / c₁ + 2)
        have hN1 : 1 ≤ N := by
          by_contra h0; push Not at h0; interval_cases N
          have : 0 < 2 * C_R / c₁ + 2 := by positivity
          linarith
        have htri : (N : ℝ) * ((N : ℝ) + 1) ≤ 2 * ((N * (N + 1) / 2 : ℕ) : ℝ) := by
          have hcast : ((N * (N + 1) / 2 : ℕ) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) + 1) := by
            exact_mod_cast Nat.div_mul_cancel (Nat.even_mul_succ_self N).two_dvd
          linarith
        have hN_le : (N : ℝ) * c₁ ≤ 2 * C_R :=
          le_of_mul_le_mul_right (by have := hN_bound' N hN1; nlinarith) zero_lt_two
        have hN_gt : 2 * C_R < (N : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp (by linarith)
        linarith
      · have hN_bound' : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * c₁ ≤ C_R * ((N : ℝ) + 1) ^ (1 / p) := by
          intro N hN1
          have hb := hN_bound N hN1
          rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1.ne')] at hb
        let s : ℝ := 1 - 1 / p
        have hs : 0 < s := sub_pos.mpr (div_lt_one hp0 |>.mpr hp1)
        obtain ⟨N, hN1, hNs_gt⟩ := exists_nat_rpow_gt_div (by positivity : 0 < 2 * C_R) hc₁ hs
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
        have hpow_le : ((N : ℝ) + 1) ^ (1 / p) ≤ 2 * (N : ℝ) ^ (1 / p) := by
          calc ((N : ℝ) + 1) ^ (1 / p) ≤ (2 * (N : ℝ)) ^ (1 / p) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hp0.le)
            _ = (2 : ℝ) ^ (1 / p) * (N : ℝ) ^ (1 / p) :=
                Real.mul_rpow zero_le_two (Nat.cast_nonneg N)
            _ ≤ 2 * (N : ℝ) ^ (1 / p) :=
                mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_rpow_of_exponent_le one_le_two
                    ((div_le_one hp0).mpr hp1.le)).trans_eq (Real.rpow_one 2))
                  (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        have hb2 : (N : ℝ) * c₁ ≤ (2 * C_R) * (N : ℝ) ^ (1 / p) :=
          (hN_bound' N hN1).trans ((mul_le_mul_of_nonneg_left hpow_le hCR.le).trans_eq (by ring))
        conv_lhs at hb2 =>
          rw [show (N : ℝ) = (N : ℝ) ^ s * (N : ℝ) ^ (1 / p) by
            rw [← Real.rpow_add (by positivity), show s + 1 / p = 1 by dsimp [s]; ring,
              Real.rpow_one],
            mul_assoc, mul_comm ((N : ℝ) ^ (1 / p)), ← mul_assoc]
        have hNs : (N : ℝ) ^ s * c₁ ≤ 2 * C_R :=
          le_of_mul_le_mul_right hb2 (Real.rpow_pos_of_pos (by positivity) (1 / p))
        linarith
    · -- Case 2: `1 < q ∧ q * (β + 1) = α + 1`
      obtain ⟨M_w, hMw1, hMw⟩ := weightOmega_rpow_sq_bound hΦ
      have hMw_pos : 0 < M_w := zero_lt_one.trans_le hMw1
      let c_α : ℝ := (1 - (1 / 2 : ℝ) ^ (α + 1)) / (α + 1)
      have hcα : 0 < c_α :=
        div_pos (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα1)) hα1
      let c₁ : ℝ := ‖bergmanConst β‖ * ((1 / 2) * (3 : ℝ) ^ (-(2 + β))) *
        (δ / 2) * (M_w ^ (-|k|) * c_α) ^ (1 / q)
      let C_R : ℝ := C * (M_w ^ |k|) ^ (1 / q)
      have hc₁ : 0 < c₁ := by dsimp [c₁]; have := bergmanConst_ne_zero hβ; positivity
      have hCR : 0 < C_R := mul_pos hC0 (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hMw_pos _) _)
      have hlog_bound : ∀ r : ℝ, 0 < r → r < 1 / 4 →
          c₁ * Real.log r⁻¹ ≤ C_R * (Real.log r⁻¹) ^ (1 / q) := by
        intro r hr hr4
        have hr1 : r < 1 := by linarith
        have hr_sq_lt : r ^ 2 < r := by nlinarith
        have hhalf_lt : r / 2 < r := by linarith
        let S_v := Set.Ioo (r ^ 2) r
        let S_u := Set.Ioo (-(δ / 4) * r) ((δ / 4) * r)
        let S'_v := Set.Ioo (r / 2) r
        have hSu_vol : volume S_u = ENNReal.ofReal ((δ / 2) * r) := by
          dsimp [S_u]; rw [Real.volume_Ioo]; congr 1; ring
        let gv : ℝ → ℝ := fun v ↦ v ^ (-(β + 1))
        have hgv_int : ∫ v in S_v, gv v * v ^ β = Real.log r⁻¹ := by
          dsimp [S_v, gv]
          rw [setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ by
              have hv0 : 0 < v := (sq_pos_of_pos hr).trans hv.1
              rw [← Real.rpow_add hv0, show -(β + 1) + β = -1 by ring, Real.rpow_neg_one]),
            ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hr_sq_lt.le,
            integral_inv_of_pos (sq_pos_of_pos hr) hr]
          congr 1; field_simp [hr.ne']
        have hIv_le : (∫⁻ v in S_v,
            ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) * ENNReal.ofReal (gv v) ^ q) ≤
            ENNReal.ofReal (M_w ^ |k| * (weightOmega Φ ε r) ^ k * Real.log r⁻¹) := by
          dsimp [S_v, gv]
          have hle_ind : (∫⁻ v in Set.Ioo (r ^ 2) r,
              ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
                ENNReal.ofReal (v ^ (-(β + 1))) ^ q) ≤
              ∫⁻ v in Set.Ioo (r ^ 2) r,
                ENNReal.ofReal (M_w ^ |k| * (weightOmega Φ ε r) ^ k * v⁻¹) := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_mono fun v ↦ ?_
            by_cases hv : v ∈ Set.Ioo (r ^ 2) r
            · simp only [hv, Set.indicator_of_mem]
              have hv0 : 0 < v := (sq_pos_of_pos hr).trans hv.1
              have hw_v_nn : 0 ≤ (weightOmega Φ ε v) ^ k * v ^ α :=
                mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε v).le k)
                  (Real.rpow_nonneg hv0.le α)
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hv0.le (-(β + 1))) hq0.le,
                ← ENNReal.ofReal_mul hw_v_nn]
              refine ENNReal.ofReal_le_ofReal ?_
              have hwk : (weightOmega Φ ε v) ^ k ≤ M_w ^ |k| * (weightOmega Φ ε r) ^ k := by
                obtain ⟨h1, h2⟩ := hMw ε r v hr hr1 hv.1.le hv.2.le
                rcases le_or_gt 0 k with hk0 | hk0
                · rw [abs_of_nonneg hk0, ← Real.mul_rpow hMw_pos.le (weightOmega_pos Φ ε r).le]
                  exact Real.rpow_le_rpow (weightOmega_pos Φ ε v).le h2 hk0
                · rw [abs_of_neg hk0, Real.rpow_neg hMw_pos.le, ← Real.inv_rpow hMw_pos.le,
                    ← Real.mul_rpow (inv_nonneg.mpr hMw_pos.le) (weightOmega_pos Φ ε r).le]
                  exact Real.rpow_le_rpow_of_nonpos
                    (mul_pos (inv_pos.mpr hMw_pos) (weightOmega_pos Φ ε r)) h1 hk0.le
              have hpow_v : v ^ α * (v ^ (-(β + 1))) ^ q = v⁻¹ := by
                rw [← Real.rpow_mul hv0.le, ← Real.rpow_add hv0,
                  show α + -(β + 1) * q = -1 by linarith, Real.rpow_neg_one]
              exact (mul_le_mul_of_nonneg_right hwk (inv_nonneg.mpr hv0.le)).trans_eq'
                (by calc (weightOmega Φ ε v) ^ k * v⁻¹
                      = (weightOmega Φ ε v) ^ k * (v ^ α * (v ^ (-(β + 1))) ^ q) := by rw [hpow_v]
                    _ = (weightOmega Φ ε v) ^ k * v ^ α * (v ^ (-(β + 1))) ^ q := by ring)
            · simp [hv]
          refine hle_ind.trans_eq ?_
          have hMw_wk_nn : 0 ≤ M_w ^ |k| * (weightOmega Φ ε r) ^ k :=
            mul_nonneg (Real.rpow_nonneg hMw_pos.le |k|)
              (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k)
          simp_rw [ENNReal.ofReal_mul hMw_wk_nn]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_inv_Ioo_eq (sq_pos_of_pos hr) hr, ← ENNReal.ofReal_mul hMw_wk_nn]
          congr 2; field_simp [hr.ne']
        have hSv'_ge : ENNReal.ofReal (M_w ^ (-|k|) * (weightOmega Φ ε r) ^ k *
            (c_α * r ^ (α + 1))) ≤
            ∫⁻ y in S'_v, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) := by
          dsimp [S'_v]
          have hw' : ∀ y ∈ Set.Ioo (r / 2) r,
              M_w ^ (-|k|) * (weightOmega Φ ε r) ^ k ≤ (weightOmega Φ ε y) ^ k := by
            intro y hy
            obtain ⟨h1, h2⟩ := hMw ε r y hr hr1 (by nlinarith [hy.1]) hy.2.le
            rcases le_or_gt 0 k with hk0 | hk0
            · rw [abs_of_nonneg hk0, Real.rpow_neg hMw_pos.le, ← Real.inv_rpow hMw_pos.le,
                ← Real.mul_rpow (inv_nonneg.mpr hMw_pos.le) (weightOmega_pos Φ ε r).le]
              exact Real.rpow_le_rpow
                (mul_nonneg (inv_nonneg.mpr hMw_pos.le) (weightOmega_pos Φ ε r).le) h1 hk0
            · rw [abs_of_neg hk0, neg_neg, ← Real.mul_rpow hMw_pos.le (weightOmega_pos Φ ε r).le]
              exact Real.rpow_le_rpow_of_nonpos (weightOmega_pos Φ ε y) h2 hk0.le
          refine (lintegral_weightOmega_Ioo_ge (by positivity) hhalf_lt hα
            (by positivity [weightOmega_pos Φ ε r]) hw').trans_eq' ?_
          rw [Real.div_rpow hr.le zero_le_two,
            show r ^ (α + 1) / (2 : ℝ) ^ (α + 1) = r ^ (α + 1) * (1 / 2 : ℝ) ^ (α + 1) by
              rw [one_div, Real.inv_rpow zero_le_two, div_eq_mul_inv]]
          congr 1; dsimp [c_α]; ring
        have hcg : ∀ y ∈ S'_v, ∀ x ∈ S_u, ∀ v ∈ S_v, ∀ u ∈ S_u,
            (r / 2 ≤ (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
                (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
              |(Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
                (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
                δ * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
                  (uhpCoord (y, x) - star (uhpCoord (v, u)))).re) ∧
            ‖Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
              (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ 3 * r := by
          intro y hy x hx v hv u hu; dsimp [S'_v, S_u, S_v] at hy hx hv hu
          have hux : |u - x| ≤ (δ / 2) * r :=
            abs_le.mpr ⟨by linarith [hx.2, hu.1], by linarith [hx.1, hu.2]⟩
          exact cone_geom_pi2 hδ0.le (by positivity) (by linarith [hy.1, hv.1, sq_pos_of_pos hr])
            (hux.trans_eq (by ring)) (by nlinarith [hy.2, hv.2])
        have hinv_cont : ContinuousOn (fun v : ℝ ↦ v⁻¹) (Set.Icc (r ^ 2) r) :=
          continuousOn_inv₀.mono fun v hv ↦ ((sq_pos_of_pos hr).trans_le hv.1).ne'
        have hgv_int_on :
            IntegrableOn (fun v : ℝ ↦ id v ^ (-(β + 1)) * v ^ β) (Set.Ioo (r ^ 2) r) :=
          (hinv_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
            (fun v hv ↦ by
              have hv0 : 0 < v := (sq_pos_of_pos hr).trans hv.1
              dsimp only [id]; rw [← Real.rpow_add hv0, show -(β + 1) + β = -1 by ring,
                Real.rpow_neg_one]) measurableSet_Ioo
        have hb := bergmanProj_box_bound hβ hΦ.isGrowthFunction (ε := ε) (k := k) (α := α)
          hp hq hC (S_v := Set.Ioo (r ^ 2) r) (S_u := S_u) (T_u := S_u)
          (S'_v := Set.Ioo (r / 2) r) (S'_u := S_u) (R_up := 3 * r)
          measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo Subset.rfl
          measurableSet_Ioo measurableSet_Ioo (fun _ hv ↦ (sq_pos_of_pos hr).trans hv.1)
          (fun _ hy ↦ lt_trans (by positivity) hy.1) (hSu_vol ▸ ENNReal.ofReal_ne_top)
          (measurable_id.pow_const _) measurable_const
          (fun _ hv ↦ Real.rpow_nonneg ((sq_pos_of_pos hr).trans hv.1).le _) (fun _ _ ↦ zero_le_one)
          hgv_int_on
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (by simp [hSu_vol])
          (lt_of_le_of_lt hIv_le ENNReal.ofReal_lt_top).ne (Or.inl rfl) (by positivity)
          (fun y hy x hx v hv u hu ↦ (hcg y hy x hx v hv u hu).1)
          (fun hπ ↦ absurd hπ (by linarith [Real.pi_pos]))
          (fun y hy x hx v hv u hu ↦ (hcg y hy x hx v hv u hu).2)
        change ENNReal.ofReal (‖bergmanConst β‖ * ((1 / 2) * (3 * r) ^ (-(2 + β))) *
            (∫ v in S_v, gv v * v ^ β) * (∫ u in S_u, (1 : ℝ))) *
          ((volume S_u) ^ (1 / p) *
            (∫⁻ y in S'_v, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α)) ^ (1 / q)) ≤
          ENNReal.ofReal C *
            ((∫⁻ u in S_u, ENNReal.ofReal (1 : ℝ) ^ p) ^ (1 / p) *
              (∫⁻ v in S_v, ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
                ENNReal.ofReal (gv v) ^ q) ^ (1 / q))
          at hb
        rw [hgv_int, hint_const (by nlinarith : -(δ / 4) * r ≤ (δ / 4) * r),
          show (δ / 4) * r - -(δ / 4) * r = (δ / 2) * r by ring] at hb
        simp only [ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
          Measure.restrict_apply, Set.univ_inter, one_mul, hSu_vol] at hb
        have hIv_pow : (∫⁻ v in S_v, ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
            ENNReal.ofReal (gv v) ^ q) ^ (1 / q) ≤
            ENNReal.ofReal ((M_w ^ |k| * (weightOmega Φ ε r) ^ k * Real.log r⁻¹) ^ (1 / q)) :=
          (ENNReal.rpow_le_rpow hIv_le (one_div_nonneg.mpr hq0.le)).trans_eq
            (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg
              (mul_nonneg (Real.rpow_nonneg hMw_pos.le |k|)
                (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k))
              (Real.log_nonneg (one_le_inv₀ hr |>.mpr hr1.le))) (one_div_nonneg.mpr hq0.le))
        have hSv'_pow : ENNReal.ofReal ((M_w ^ (-|k|) * (weightOmega Φ ε r) ^ k *
            (c_α * r ^ (α + 1))) ^ (1 / q)) ≤
            (∫⁻ y in S'_v, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α)) ^ (1 / q) :=
          (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hMw_pos.le (-|k|))
              (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k))
            (mul_nonneg hcα.le (Real.rpow_nonneg hr.le (α + 1))))
            (one_div_nonneg.mpr hq0.le)).symm.le.trans
            (ENNReal.rpow_le_rpow hSv'_ge (one_div_nonneg.mpr hq0.le))
        have hchain := (mul_le_mul_right (mul_le_mul_right hSv'_pow _) _).trans
          (hb.trans (mul_le_mul_right (mul_le_mul_right hIv_pow _) _))
        have hlog_pos : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv₀ hr |>.mpr hr1)
        rw [mul_left_comm _ (ENNReal.ofReal ((δ / 2) * r) ^ (1 / p)),
          ← ENNReal.ofReal_mul (by positivity),
          mul_left_comm _ (ENNReal.ofReal ((δ / 2) * r) ^ (1 / p)), ← ENNReal.ofReal_mul hC0.le]
          at hchain
        have hchain' := (ENNReal.mul_le_mul_iff_right
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (mul_pos (half_pos hδ0) hr))
            ENNReal.ofReal_ne_top).ne'
          (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) ENNReal.ofReal_ne_top)).mp
          hchain
        have hreal :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity [weightOmega_pos Φ ε r])).mp hchain'
        rw [Real.mul_rpow zero_le_three hr.le,
          show (M_w ^ (-|k|) * (weightOmega Φ ε r) ^ k * (c_α * r ^ (α + 1))) ^ (1 / q) =
              (M_w ^ (-|k|) * c_α) ^ (1 / q) * ((weightOmega Φ ε r) ^ k) ^ (1 / q) * r ^ (β + 1) by
            rw [show M_w ^ (-|k|) * (weightOmega Φ ε r) ^ k * (c_α * r ^ (α + 1)) =
                (M_w ^ (-|k|) * c_α) * ((weightOmega Φ ε r) ^ k) * r ^ (α + 1) by ring,
              Real.mul_rpow (by positivity [weightOmega_pos Φ ε r]) (Real.rpow_nonneg hr.le _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg (weightOmega_pos Φ ε r).le _),
              ← Real.rpow_mul hr.le,
              show (α + 1) * (1 / q) = β + 1 by field_simp [hq0.ne']; linarith],
          Real.mul_rpow (by positivity [weightOmega_pos Φ ε r]) hlog_pos.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (weightOmega_pos Φ ε r).le _)] at hreal
        have hcancel_r : r ^ (-(2 + β)) * r * r ^ (β + 1) = 1 := by
          calc r ^ (-(2 + β)) * r * r ^ (β + 1)
              = (r ^ (-(2 + β)) * r ^ (β + 1)) * r := by ring
            _ = r ^ (-(2 + β) + (β + 1)) * r := by rw [← Real.rpow_add hr]
            _ = r ^ (-1 : ℝ) * r := by congr 2; ring
            _ = r⁻¹ * r := by rw [Real.rpow_neg_one]
            _ = 1 := inv_mul_cancel₀ hr.ne'
        have hreal' : (c₁ * Real.log r⁻¹) * ((weightOmega Φ ε r) ^ k) ^ (1 / q) ≤
            (C_R * (Real.log r⁻¹) ^ (1 / q)) * ((weightOmega Φ ε r) ^ k) ^ (1 / q) := by
          have h1 : (c₁ * Real.log r⁻¹) * ((weightOmega Φ ε r) ^ k) ^ (1 / q) =
              (‖bergmanConst β‖ * ((1 / 2) * ((3 : ℝ) ^ (-(2 + β)) * r ^ (-(2 + β)))) *
                Real.log r⁻¹ * ((δ / 2) * r)) *
                ((M_w ^ (-|k|) * c_α) ^ (1 / q) * ((weightOmega Φ ε r) ^ k) ^ (1 / q) *
                  r ^ (β + 1)) := by
            calc (c₁ * Real.log r⁻¹) * ((weightOmega Φ ε r) ^ k) ^ (1 / q)
                = ((c₁ * Real.log r⁻¹) * ((weightOmega Φ ε r) ^ k) ^ (1 / q)) *
                    (r ^ (-(2 + β)) * r * r ^ (β + 1)) := by rw [hcancel_r, mul_one]
              _ = _ := by dsimp [c₁]; ring
          exact h1.trans_le (hreal.trans_eq (by dsimp [C_R]; ring))
        exact le_of_mul_le_mul_right hreal'
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε r) k) _)
      let s : ℝ := 1 - 1 / q
      have hs : 0 < s := sub_pos.mpr (div_lt_one hq0 |>.mpr hq1)
      obtain ⟨N, hN1, hNs_gt⟩ := exists_nat_rpow_gt_div (by positivity : 0 < 2 * C_R) hc₁ hs
      let L : ℝ := max 2 (N : ℝ)
      have hL2 : 2 ≤ L := le_max_left _ _
      let r : ℝ := Real.exp (-L)
      have hr4 : r < 1 / 4 := by
        have hexp4 : (4 : ℝ) < Real.exp L := by
          have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ L by linarith) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum; nlinarith
        dsimp [r]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos L) (by norm_num)]; linarith
      have hb := hlog_bound r (Real.exp_pos _) hr4
      rw [show Real.log r⁻¹ = L by dsimp [r]; rw [← Real.exp_neg, neg_neg, Real.log_exp]] at hb
      conv_lhs at hb =>
        rw [show L = L ^ s * L ^ (1 / q) by
          rw [← Real.rpow_add (by linarith), show s + 1 / q = 1 by dsimp [s]; ring, Real.rpow_one],
          ← mul_assoc, mul_comm c₁ (L ^ s)]
      have hLs : L ^ s * c₁ ≤ C_R :=
        le_of_mul_le_mul_right hb (Real.rpow_pos_of_pos (by linarith) _)
      have hLs_gt : 2 * C_R < L ^ s * c₁ :=
        hNs_gt.trans_le (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg N) (le_max_right _ _) hs.le) hc₁.le)
      linarith

end Necessity

/-- **Proposition 3.1** (`\label{prop:main1}`, `ll. 394–406`): for $1 < p, q < \infty$,
$\alpha, \beta > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and $k \in \mathbb{R}$,
boundedness of $P_\beta$ on $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, boundedness of $P_\beta^+$
on $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $\alpha + 1 < q(\beta + 1)$ are equivalent. -/
theorem bergmanProj_bounded_iff_of_one_lt {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hα : -1 < α) (hβ : -1 < β) (ε : Bool × Bool) (k : ℝ) :
    [ IsBergmanProjBounded β Φ ε k α p q, IsBergmanProjPosBounded β Φ ε k α p q,
      α + 1 < q * (β + 1) ].TFAE := by
  tfae_have 1 → 3 := param_lt_of_isBergmanProjBounded hΦ hβ hp.le hq.le hα
  tfae_have 3 → 2 := isBergmanProjPosBounded_of_param_lt hΦ hα hβ hp.le hq.le ε k
  tfae_have 2 → 1 := isBergmanProjBounded_of_pos hΦ.isGrowthFunction; tfae_finish

/-- **Proposition 3.2** (`\label{prop:largep}`, `ll. 459–470`): for $1 \le p < \infty$,
$\alpha, \beta > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and $k \in \mathbb{R}$,
boundedness of $P_\beta$ on $L^{p,1}_{\omega^k,\alpha}(\mathbb{C}_+)$, boundedness of $P_\beta^+$
on $L^{p,1}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $\alpha < \beta$ are equivalent. -/
theorem bergmanProj_bounded_iff_of_eq_one {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < α) (hβ : -1 < β) (ε : Bool × Bool) (k : ℝ) :
    [ IsBergmanProjBounded β Φ ε k α p 1, IsBergmanProjPosBounded β Φ ε k α p 1, α < β ].TFAE := by
  have hrel : (α < β) ↔ (α + 1 < 1 * (β + 1)) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  tfae_have 1 → 3 := fun h ↦ hrel.mpr (param_lt_of_isBergmanProjBounded hΦ hβ hp le_rfl hα h)
  tfae_have 3 → 2 := fun h ↦ isBergmanProjPosBounded_of_param_lt hΦ hα hβ hp le_rfl ε k (hrel.mp h)
  tfae_have 2 → 1 := isBergmanProjBounded_of_pos hΦ.isGrowthFunction; tfae_finish

/-- **Theorem 1.1** (`\label{thm:main1}`, `ll. 175–187`): for $1 \le p, q < \infty$,
$\alpha, \beta > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and $k \in \mathbb{R}$,
boundedness of $P_\beta$ on $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, boundedness of $P_\beta^+$
on $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $\alpha + 1 < q(\beta + 1)$ are equivalent. -/
theorem bergmanProj_bounded_iff {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hα : -1 < α) (hβ : -1 < β) (ε : Bool × Bool) (k : ℝ) :
    [ IsBergmanProjBounded β Φ ε k α p q, IsBergmanProjPosBounded β Φ ε k α p q,
      α + 1 < q * (β + 1) ].TFAE := by
  tfae_have 1 → 3 := param_lt_of_isBergmanProjBounded hΦ hβ hp hq hα
  tfae_have 3 → 2 := isBergmanProjPosBounded_of_param_lt hΦ hα hβ hp hq ε k
  tfae_have 2 → 1 := isBergmanProjBounded_of_pos hΦ.isGrowthFunction; tfae_finish

/-- Intended-domain non-vacuity witness for Theorems `thm:main1` and `thm:main2`:
for the admissible growth function $\Phi(t) = \max(t, 0) \in \mathscr{L} \cup \mathscr{U}$,
logarithmic weight exponents $\vec{\varepsilon} = (\mathrm{true}, \mathrm{true})$, $k = 1$,
and parameters $\alpha = 0, \beta = 1, p = 2, q = 2$ (where $\alpha + 1 = 1 < 4 = q(\beta + 1)$),
$P_\beta$, $P_\beta^+$, and $H_\beta$ are all bounded on the corresponding weighted spaces. -/
theorem exists_witness_bergmanProj_and_hilbertOp_bounded :
    ∃ (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α β p q : ℝ),
      IsAdmissibleGrowth Φ ∧ 1 < p ∧ 1 < q ∧ -1 < α ∧ -1 < β ∧
      IsBergmanProjBounded β Φ ε k α p q ∧
      IsBergmanProjPosBounded β Φ ε k α p q ∧
      IsHilbertOpBounded Φ ε k α β q := by
  refine ⟨fun t : ℝ ↦ max t 0, (true, true), 1, 0, 1, 2, 2,
    isAdmissibleGrowth_max_zero, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact ((bergmanProj_bounded_iff isAdmissibleGrowth_max_zero
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 1)
      (true, true) 1).out 3 1).mp (by norm_num)
  · exact ((bergmanProj_bounded_iff isAdmissibleGrowth_max_zero
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 1)
      (true, true) 1).out 3 2).mp (by norm_num)
  · exact (hilbertOp_bounded_iff isAdmissibleGrowth_max_zero
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2) (true, true) 1).mpr (by norm_num)

end
end Papers.arxiv_2401_02507
