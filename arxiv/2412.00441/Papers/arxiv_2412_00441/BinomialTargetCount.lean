module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.BinomialSectorCases
public import Papers.arxiv_2412_00441.ForwardTargetSector

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Binomial Line Cox Process Forward Sector Target Count

Formalizes the planar forward radar sector `radarSector`, proves its exact set equality with
`forwardTargetSector`, evaluates the 2D integral of `blpPlanarDensity` over `radarSector` to
`blpSectorLengthIntegral`, and proves the expected vehicular target count identity
$n_{\mathrm{B}}(R) = \lambda_v \, l_{\mathrm{B}}(R)$ (`\label{def:def_3}`, `\label{eq:n_R}`)
across all six regimes from `arXiv:2412.00441v1` (Section 3.2, Definition 3 and Theorem 2).

## Main declarations

- `radarSector`, `radarSector_def`, `mem_radarSector_iff`, `radarSector_eq_forwardTargetSector`:
  forward radar sector $\mathcal{N}_{(0, r_0)}^+(R) \subseteq \mathbb{R}^2$ and equivalence with
  `forwardTargetSector`.
- `integral_radarSector_blpPlanarDensity_eq`: 2D Lebesgue integral of `blpPlanarDensity` over
  `radarSector` equals `blpSectorLengthIntegral`.
- `blpExpectedTargetCount`, `blpExpectedTargetCount_eq`, `blpExpectedTargetCount_eq_closedForm`:
  expected vehicular target count $n_{\mathrm{B}}(R) = \lambda_v \, l_{\mathrm{B}}(R)$ and its
  closed-form evaluation across all six regimes.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 3.2, Definition 3 (`\label{def:def_3}`, `\label{eq:n_R}`) and Theorem 2
    (`\label{th:theo2}`): `radarSector`, `radarSector_eq_forwardTargetSector`,
    `integral_radarSector_blpPlanarDensity_eq`, `blpExpectedTargetCount`,
    `blpExpectedTargetCount_eq`, `blpExpectedTargetCount_eq_closedForm`.
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory Set

section RadarSectorAndTargetCount

/-- Forward radar sector $\mathcal{N}_{(0, r_0)}^+(R) \subseteq \mathbb{R}^2$ centered at
$(0, r_0)$ with boresight $(0, 1)$, half-beamwidth $\Omega$, and maximum range $R$. -/
def radarSector (r₀ R Ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ‖q - !₂[0, r₀]‖ * Real.cos Ω < q 1 - r₀ ∧ ‖q - !₂[0, r₀]‖ ≤ R}

/-- Unfolding formula for `radarSector`. -/
lemma radarSector_def (r₀ R Ω : ℝ) :
    radarSector r₀ R Ω =
      {q | ‖q - !₂[0, r₀]‖ * Real.cos Ω < q 1 - r₀ ∧ ‖q - !₂[0, r₀]‖ ≤ R} := (rfl)

/-- Membership characterization for `radarSector`. -/
@[simp, grind =]
theorem mem_radarSector_iff {r₀ R Ω : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ radarSector r₀ R Ω ↔
      ‖q - !₂[0, r₀]‖ * Real.cos Ω < q 1 - r₀ ∧ ‖q - !₂[0, r₀]‖ ≤ R := Iff.rfl

/-- Exact set equality identifying `radarSector r₀ R Ω` with `forwardTargetSector r₀ R Ω`
(since $q = (0, r_0)$ makes `‖q - (0, r₀)‖ * cos Ω < q₁ - r₀` reduce to $0 < 0$). -/
theorem radarSector_eq_forwardTargetSector (r₀ R Ω : ℝ) :
    radarSector r₀ R Ω = forwardTargetSector r₀ R Ω := by
  ext q
  rw [mem_radarSector_iff, mem_forwardTargetSector_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rintro rfl; simp at h1, ?_, h2⟩
    rw [gt_iff_lt, mul_comm]; exact h1
  · rintro ⟨_, h1, h2⟩
    exact ⟨by rw [mul_comm]; exact h1, h2⟩

private lemma mem_radarSector_pair_iff {r₀ R Ω x y : ℝ} (hR : 0 < R)
    (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2) :
    !₂[x, y] ∈ radarSector r₀ R Ω ↔
      |x| < R * Real.sin Ω ∧ Real.cot Ω * |x| + r₀ < y ∧ y ≤ √(R ^ 2 - x ^ 2) + r₀ := by
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hnorm : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[0, r₀]‖ = √(x ^ 2 + (y - r₀) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [mem_radarSector_iff, hnorm]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have htrig : Real.sin Ω ^ 2 + Real.cos Ω ^ 2 = 1 := Real.sin_sq_add_cos_sq Ω
  constructor
  · rintro ⟨h1, h2⟩
    have hy_pos : 0 < y - r₀ := by nlinarith [Real.sqrt_nonneg (x ^ 2 + (y - r₀) ^ 2)]
    have hsq1 : (x ^ 2 + (y - r₀) ^ 2) * Real.cos Ω ^ 2 < (y - r₀) ^ 2 := by
      have hsq := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (x ^ 2 + (y - r₀) ^ 2)]) h1
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hsq_xc : x ^ 2 * Real.cos Ω ^ 2 < (y - r₀) ^ 2 * Real.sin Ω ^ 2 := by nlinarith
    have hxc : |x| * Real.cos Ω < (y - r₀) * Real.sin Ω := by
      rw [← abs_of_pos hcos, ← abs_of_pos hy_pos, ← abs_of_pos hsin, ← abs_mul, ← abs_mul,
        ← sq_lt_sq]
      linarith
    have hcot : Real.cot Ω * |x| + r₀ < y := by
      rw [Real.cot_eq_cos_div_sin, div_mul_eq_mul_div, ← lt_sub_iff_add_lt, div_lt_iff₀ hsin]
      linarith
    have hsq2 : x ^ 2 + (y - r₀) ^ 2 ≤ R ^ 2 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (x ^ 2 + (y - r₀) ^ 2)]) h2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hy_ub : y ≤ √(R ^ 2 - x ^ 2) + r₀ := by
      linarith [Real.le_sqrt_of_sq_le (by linarith : (y - r₀) ^ 2 ≤ R ^ 2 - x ^ 2)]
    have hxB : |x| < R * Real.sin Ω := by
      rw [← abs_of_pos (mul_pos hR hsin), ← sq_lt_sq]; nlinarith
    exact ⟨hxB, hcot, hy_ub⟩
  · rintro ⟨hxB, hcot, hy_ub⟩
    have hm0 : 0 ≤ Real.cot Ω := by
      rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos.le hsin.le
    have hy_pos : 0 < y - r₀ := by nlinarith [abs_nonneg x]
    have hxc : |x| * Real.cos Ω < (y - r₀) * Real.sin Ω := by
      rw [Real.cot_eq_cos_div_sin, div_mul_eq_mul_div, ← lt_sub_iff_add_lt, div_lt_iff₀ hsin]
        at hcot
      linarith
    have hsq_xc : x ^ 2 * Real.cos Ω ^ 2 < (y - r₀) ^ 2 * Real.sin Ω ^ 2 := by
      have hsq := sq_lt_sq' (by nlinarith [abs_nonneg x]) hxc
      rw [mul_pow, mul_pow, sq_abs] at hsq; exact hsq
    have h1 : √(x ^ 2 + (y - r₀) ^ 2) * Real.cos Ω < y - r₀ := by
      rw [← lt_div_iff₀ hcos]
      refine (Real.sqrt_lt' (div_pos hy_pos hcos)).mpr ?_
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hcos)]; nlinarith
    have hx_sq : x ^ 2 < (R * Real.sin Ω) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [abs_nonneg x]) hxB; rwa [sq_abs] at hsq
    have hxR2 : x ^ 2 ≤ R ^ 2 := by nlinarith [Real.sin_sq_le_one Ω]
    have hy_sq : (y - r₀) ^ 2 ≤ R ^ 2 - x ^ 2 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (R ^ 2 - x ^ 2)])
        (by linarith : y - r₀ ≤ √(R ^ 2 - x ^ 2))
      rwa [Real.sq_sqrt (by linarith)] at hsq
    exact ⟨h1, Real.sqrt_le_iff.mpr ⟨hR.le, by linarith⟩⟩

private lemma integrable_radarSector_pair (n_B : ℕ) {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2) :
    Integrable (fun p : ℝ × ℝ ↦
      if |p.1| < R * Real.sin Ω ∧ Real.cot Ω * |p.1| + r₀ < p.2 ∧
          p.2 ≤ √(R ^ 2 - p.1 ^ 2) + r₀
      then blpPlanarDensity n_B R_g p.1 p.2 else 0) (volume.prod volume) := by
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  let b := R * Real.sin Ω
  let box := Set.Icc (-b) b ×ˢ Set.Icc r₀ (R + r₀)
  have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ blpPlanarDensity n_B R_g p.1 p.2)
      box (volume.prod volume) :=
    (continuous_blpPlanarDensity hRg).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ |p.1|) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |p.1|).measurable
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ Real.cot Ω * |p.1| + r₀) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cot Ω * |p.1| + r₀).measurable
  have hm3 : Measurable (fun p : ℝ × ℝ ↦ √(R ^ 2 - p.1 ^ 2) + r₀) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ √(R ^ 2 - p.1 ^ 2) + r₀).measurable
  refine (hint_box.integrable_indicator (isClosed_Icc.prod isClosed_Icc).measurableSet).mono'
    (Measurable.aestronglyMeasurable
      (Measurable.ite ((measurableSet_lt hm1 measurable_const).inter
        ((measurableSet_lt hm2 measurable_snd).inter (measurableSet_le measurable_snd hm3)))
        (continuous_blpPlanarDensity hRg).measurable measurable_const)) ?_
  filter_upwards with p
  split_ifs with hp
  · have hx := abs_lt.mp hp.1
    have hm0 : 0 ≤ Real.cot Ω := by
      rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos.le hsin.le
    have hrt : √(R ^ 2 - p.1 ^ 2) ≤ R :=
      Real.sqrt_le_iff.mpr ⟨hR.le, by linarith [sq_nonneg p.1]⟩
    have hp_box : p ∈ box :=
      ⟨⟨hx.1.le, hx.2.le⟩, ⟨by nlinarith [abs_nonneg p.1], by linarith⟩⟩
    rw [Set.indicator_of_mem hp_box,
      Real.norm_of_nonneg (blpPlanarDensity_nonneg n_B hRg p.1 p.2)]
  · have h0 : 0 ≤ box.indicator (fun q : ℝ × ℝ ↦ blpPlanarDensity n_B R_g q.1 q.2) p :=
      Set.indicator_nonneg (fun q _ ↦ blpPlanarDensity_nonneg n_B hRg q.1 q.2) p
    simpa only [norm_zero] using h0

/-- The 2D Lebesgue integral of `blpPlanarDensity n_B R_g` over `radarSector r₀ R Ω` equals
`blpSectorLengthIntegral n_B R_g r₀ R Ω`. -/
theorem integral_radarSector_blpPlanarDensity_eq (n_B : ℕ) {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2) :
    ∫ q in radarSector r₀ R Ω, blpPlanarDensity n_B R_g (q 0) (q 1) =
      blpSectorLengthIntegral n_B R_g r₀ R Ω := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    Complex.measurableEquivRealProd.symm.trans complexEuclideanEquiv.toMeasurableEquiv
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    measurePreserving_complexEuclideanEquiv.comp Complex.volume_preserving_equiv_real_prod.symm
  have he_apply : ∀ p : ℝ × ℝ, e p = !₂[p.1, p.2] := fun p ↦ by
    change complexEuclideanEquiv (Complex.measurableEquivRealProd.symm p) = !₂[p.1, p.2]
    have hsymm : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsymm, complexEuclideanEquiv_apply]; simp
  have hmeas_S : MeasurableSet (radarSector r₀ R Ω) := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - !₂[0, r₀]‖ * Real.cos Ω) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).mul continuous_const
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 - r₀) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub continuous_const
    have hc3 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - !₂[0, r₀]‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    rw [radarSector_def, Set.ofPred_and]
    exact (measurableSet_lt hc1.measurable hc2.measurable).inter
      (measurableSet_le hc3.measurable measurable_const)
  rw [← MeasureTheory.integral_indicator hmeas_S,
    ← he_mp.integral_comp' (g := (radarSector r₀ R Ω).indicator
      fun q : EuclideanSpace ℝ (Fin 2) ↦ blpPlanarDensity n_B R_g (q 0) (q 1))]
  let b := R * Real.sin Ω
  have hb0 : 0 < b := mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos]))
  have hint_prod := integrable_radarSector_pair n_B (r₀ := r₀) hRg hR hΩ0 hΩpi
  have hcongr : (fun p : ℝ × ℝ ↦ (radarSector r₀ R Ω).indicator
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ blpPlanarDensity n_B R_g (q 0) (q 1)) (e p)) =
      fun p : ℝ × ℝ ↦
        if |p.1| < b ∧ Real.cot Ω * |p.1| + r₀ < p.2 ∧ p.2 ≤ √(R ^ 2 - p.1 ^ 2) + r₀
        then blpPlanarDensity n_B R_g p.1 p.2 else 0 := by
    ext ⟨x, y⟩; rw [he_apply]
    by_cases h : !₂[x, y] ∈ radarSector r₀ R Ω
    · have h' := (mem_radarSector_pair_iff hR hΩ0 hΩpi).mp h
      rw [Set.indicator_of_mem h, ite_eq_left h']; simp
    · have h' : ¬ (|x| < b ∧ Real.cot Ω * |x| + r₀ < y ∧ y ≤ √(R ^ 2 - x ^ 2) + r₀) := by
        simpa [b, mem_radarSector_pair_iff hR hΩ0 hΩpi] using h
      rw [Set.indicator_of_notMem h, ite_eq_right h']
  rw [hcongr, MeasureTheory.integral_prod _ hint_prod]
  have hx_eq : (fun x : ℝ ↦ ∫ y : ℝ,
      if |x| < b ∧ Real.cot Ω * |x| + r₀ < y ∧ y ≤ √(R ^ 2 - x ^ 2) + r₀
      then blpPlanarDensity n_B R_g x y else 0) =
      (Set.Ioo (-b) b).indicator fun x : ℝ ↦
        ∫ y in (Real.cot Ω * |x| + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
          blpPlanarDensity n_B R_g x y := by
    ext x
    by_cases hx : |x| < b
    · rw [Set.indicator_of_mem (abs_lt.mp hx)]
      have hle : Real.cot Ω * |x| + r₀ ≤ √(R ^ 2 - x ^ 2) + r₀ := by
        have h1 := sector_bot_le_top hΩ0 hΩpi (abs_nonneg x) hx.le
        rw [sq_abs] at h1; linarith
      rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext y; simp only [Set.indicator_apply, Set.mem_Ioc, hx, true_and]
    · rw [Set.indicator_of_notMem (fun h ↦ hx (abs_lt.mpr h))]; simp [hx]
  rw [hx_eq, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  have hcont_x : Continuous (fun x : ℝ ↦
      ∫ y in (Real.cot Ω * |x| + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
        blpPlanarDensity n_B R_g x y) :=
    continuous_parametric_intervalIntegral (continuous_blpPlanarDensity hRg)
      (by fun_prop) (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_x.intervalIntegrable (-b) 0) (hcont_x.intervalIntegrable 0 b)]
  have hneg : ∫ x in (-b)..0,
      ∫ y in (Real.cot Ω * |x| + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
        blpPlanarDensity n_B R_g x y =
      ∫ x in (0 : ℝ)..b,
        ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
          blpPlanarDensity n_B R_g x y := by
    let f : ℝ → ℝ := fun x ↦
      ∫ y in (Real.cot Ω * |x| + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y
    have heven : ∀ x, f (-x) = f x := fun x ↦ by
      simp only [f, abs_neg, neg_sq]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [blpPlanarDensity_def, blpPlanarDensity_def, neg_sq]
    have hcomp := intervalIntegral.integral_comp_neg (a := -b) (b := 0) f
    simp only [neg_zero, neg_neg, heven] at hcomp
    change ∫ x in (-b)..0, f x = _
    rw [hcomp]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hb0.le] at hx; dsimp only [f]; rw [abs_of_nonneg hx.1]
  have hpos : ∫ x in (0 : ℝ)..b,
      ∫ y in (Real.cot Ω * |x| + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
        blpPlanarDensity n_B R_g x y =
      ∫ x in (0 : ℝ)..b,
        ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
          blpPlanarDensity n_B R_g x y := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hb0.le] at hx; rw [abs_of_nonneg hx.1]
  rw [hneg, hpos, blpSectorLengthIntegral_def]; ring

/-- Expected number of potential vehicular targets $n_{\mathrm{B}}(R)$ inside the forward radar
sector $\mathcal{N}_{(0, r_0)}^+(R)$ for a Binomial Line Cox Process with 1D vehicular intensity
$\lambda_v$ and $n_{\mathrm{B}}$ streets in a disk of radius $R_g$. -/
noncomputable def blpExpectedTargetCount (lamV : ℝ) (n_B : ℕ) (R_g r₀ R Ω : ℝ) : ℝ :=
  ∫ q in radarSector r₀ R Ω, lamV * blpPlanarDensity n_B R_g (q 0) (q 1)

/-- Unfolding formula for `blpExpectedTargetCount`. -/
lemma blpExpectedTargetCount_def (lamV : ℝ) (n_B : ℕ) (R_g r₀ R Ω : ℝ) :
    blpExpectedTargetCount lamV n_B R_g r₀ R Ω =
      ∫ q in radarSector r₀ R Ω, lamV * blpPlanarDensity n_B R_g (q 0) (q 1) := (rfl)

/-- Expected vehicular target count identity $n_{\mathrm{B}}(R) = \lambda_v \,
l_{\mathrm{B}}(R)$. -/
theorem blpExpectedTargetCount_eq (lamV : ℝ) (n_B : ℕ) {R_g r₀ R Ω : ℝ}
    (hRg : 0 < R_g) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2) :
    blpExpectedTargetCount lamV n_B R_g r₀ R Ω =
      lamV * blpSectorLengthIntegral n_B R_g r₀ R Ω := by
  rw [blpExpectedTargetCount_def, MeasureTheory.integral_const_mul,
    integral_radarSector_blpPlanarDensity_eq n_B hRg hR hΩ0 hΩpi]

/-- Closed-form evaluation of `blpExpectedTargetCount` across all six regimes of $r_0$. -/
theorem blpExpectedTargetCount_eq_closedForm (lamV : ℝ) (n_B : ℕ) {R_g r₀ R Ω : ℝ}
    (hRg : 0 < R_g) (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hbeam : R * Real.sin Ω ≤ R_g * Real.cos Ω) :
    blpExpectedTargetCount lamV n_B R_g r₀ R Ω =
      lamV * blpSectorLengthClosedForm n_B R_g r₀ R Ω := by
  rw [blpExpectedTargetCount_eq lamV n_B hRg hR0 hΩ0 hΩpi,
    blpSectorLengthIntegral_eq_closedForm hRg hR0 hRRg hΩ0 hΩpi hbeam]

end RadarSectorAndTargetCount

end Papers.arxiv_2412_00441

end
