module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_16441.PLCPModel
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Poisson Line Intersections and Intersection Count Laws Along $L_0$

This module formalizes the geometric intersection formulas and intersection-count Poisson laws
for `arXiv:2411.16441v3` (Sections 2 and 3, eq. `eq:intersection-rate`) on the canonical spatial
carriers of `Papers.«arxiv-2411.16441».Defs` and `Papers.«arxiv-2411.16441».PLCPModel`:

1. **Euclidean Line Intersection Geometry (`EuclideanSpace ℝ (Fin 2)`)**:
   Origin membership characterization on `Geometry.planarLineCarrier`, and the unique intersection
   point `lineIntersection θ₁ r₁ θ₂ r₂ : EuclideanSpace ℝ (Fin 2)` of two non-parallel lines.
2. **Intersection Count Law Along $L_0$ (eq. `eq:intersection-rate`)**:
   Connecting the 1D intersection coordinates `xAxisIntersectionCoord` of a spatial PLP
   `IsPlanarPoissonLineProcess P Φ_L lam` to `intersectionPoissonPMF lam t k` on `[0, t]`
   (mean `2λt`) and `intersectionPoissonPMF (2 * lam) t k` on `[-t, t]` (mean `4λt`), together
   with the two-sided void probability $\exp(-4\lambda t)$ and Poisson generating-function
   identities.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Euclidean Line Intersection Geometry on `EuclideanSpace ℝ (Fin 2)` -/

/-- A line `Geometry.planarLineCarrier θ r` passes through `(0 : EuclideanSpace ℝ (Fin 2))`
if and only if its signed distance is `r = 0`. -/
theorem origin_mem_planarLineCarrier_iff (θ r : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Geometry.planarLineCarrier θ r ↔ r = 0 := by
  simp [Geometry.mem_planarLineCarrier_iff, eq_comm]

/-- The point of intersection of two lines `Geometry.planarLineCarrier θ₁ r₁` and
`Geometry.planarLineCarrier θ₂ r₂` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineIntersection (θ₁ r₁ θ₂ r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(r₁ * sin θ₂ - r₂ * sin θ₁) / sin (θ₂ - θ₁),
     (r₂ * cos θ₁ - r₁ * cos θ₂) / sin (θ₂ - θ₁)]

@[simp]
theorem lineIntersection_apply_zero (θ₁ r₁ θ₂ r₂ : ℝ) :
    lineIntersection θ₁ r₁ θ₂ r₂ 0 = (r₁ * sin θ₂ - r₂ * sin θ₁) / sin (θ₂ - θ₁) := by
  simp [lineIntersection]

@[simp]
theorem lineIntersection_apply_one (θ₁ r₁ θ₂ r₂ : ℝ) :
    lineIntersection θ₁ r₁ θ₂ r₂ 1 = (r₂ * cos θ₁ - r₁ * cos θ₂) / sin (θ₂ - θ₁) := by
  simp [lineIntersection]

/-- When $\sin(\theta_2 - \theta_1) \neq 0$, `lineIntersection θ₁ r₁ θ₂ r₂` lies on the first line
`Geometry.planarLineCarrier θ₁ r₁`. -/
theorem lineIntersection_mem_left {θ₁ r₁ θ₂ r₂ : ℝ} (h : sin (θ₂ - θ₁) ≠ 0) :
    lineIntersection θ₁ r₁ θ₂ r₂ ∈ Geometry.planarLineCarrier θ₁ r₁ := by
  rw [Geometry.mem_planarLineCarrier_iff, lineIntersection_apply_zero, lineIntersection_apply_one]
  have hsin : sin (θ₂ - θ₁) = sin θ₂ * cos θ₁ - cos θ₂ * sin θ₁ := sin_sub θ₂ θ₁
  have hnum :
      (r₁ * sin θ₂ - r₂ * sin θ₁) * cos θ₁ + (r₂ * cos θ₁ - r₁ * cos θ₂) * sin θ₁ =
        r₁ * sin (θ₂ - θ₁) := by
    rw [hsin]
    ring
  calc
    (r₁ * sin θ₂ - r₂ * sin θ₁) / sin (θ₂ - θ₁) * cos θ₁ +
        (r₂ * cos θ₁ - r₁ * cos θ₂) / sin (θ₂ - θ₁) * sin θ₁
      = ((r₁ * sin θ₂ - r₂ * sin θ₁) * cos θ₁ +
          (r₂ * cos θ₁ - r₁ * cos θ₂) * sin θ₁) / sin (θ₂ - θ₁) := by ring
    _ = r₁ * sin (θ₂ - θ₁) / sin (θ₂ - θ₁) := by rw [hnum]
    _ = r₁ := mul_div_cancel_right₀ r₁ h

/-- When $\sin(\theta_2 - \theta_1) \neq 0$, `lineIntersection θ₁ r₁ θ₂ r₂` lies on the second line
`Geometry.planarLineCarrier θ₂ r₂`. -/
theorem lineIntersection_mem_right {θ₁ r₁ θ₂ r₂ : ℝ} (h : sin (θ₂ - θ₁) ≠ 0) :
    lineIntersection θ₁ r₁ θ₂ r₂ ∈ Geometry.planarLineCarrier θ₂ r₂ := by
  rw [Geometry.mem_planarLineCarrier_iff, lineIntersection_apply_zero, lineIntersection_apply_one]
  have hsin : sin (θ₂ - θ₁) = sin θ₂ * cos θ₁ - cos θ₂ * sin θ₁ := sin_sub θ₂ θ₁
  have hnum :
      (r₁ * sin θ₂ - r₂ * sin θ₁) * cos θ₂ + (r₂ * cos θ₁ - r₁ * cos θ₂) * sin θ₂ =
        r₂ * sin (θ₂ - θ₁) := by
    rw [hsin]
    ring
  calc
    (r₁ * sin θ₂ - r₂ * sin θ₁) / sin (θ₂ - θ₁) * cos θ₂ +
        (r₂ * cos θ₁ - r₁ * cos θ₂) / sin (θ₂ - θ₁) * sin θ₂
      = ((r₁ * sin θ₂ - r₂ * sin θ₁) * cos θ₂ +
          (r₂ * cos θ₁ - r₁ * cos θ₂) * sin θ₂) / sin (θ₂ - θ₁) := by ring
    _ = r₂ * sin (θ₂ - θ₁) / sin (θ₂ - θ₁) := by rw [hnum]
    _ = r₂ := mul_div_cancel_right₀ r₂ h

/-- Two non-parallel lines `Geometry.planarLineCarrier θ₁ r₁` and `Geometry.planarLineCarrier θ₂ r₂`
intersect at the unique point `lineIntersection θ₁ r₁ θ₂ r₂`. -/
theorem planarLineCarrier_inter_eq_singleton {θ₁ r₁ θ₂ r₂ : ℝ} (h : sin (θ₂ - θ₁) ≠ 0) :
    Geometry.planarLineCarrier θ₁ r₁ ∩ Geometry.planarLineCarrier θ₂ r₂ =
      {lineIntersection θ₁ r₁ θ₂ r₂} := by
  ext p
  simp only [mem_inter_iff, Geometry.mem_planarLineCarrier_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hsin : sin (θ₂ - θ₁) = sin θ₂ * cos θ₁ - cos θ₂ * sin θ₁ := sin_sub θ₂ θ₁
    have hx : p 0 * sin (θ₂ - θ₁) = r₁ * sin θ₂ - r₂ * sin θ₁ := by
      calc
        p 0 * sin (θ₂ - θ₁) =
            (p 0 * cos θ₁ + p 1 * sin θ₁) * sin θ₂ -
              (p 0 * cos θ₂ + p 1 * sin θ₂) * sin θ₁ := by
          rw [hsin]; ring
        _ = r₁ * sin θ₂ - r₂ * sin θ₁ := by rw [h₁, h₂]
    have hy : p 1 * sin (θ₂ - θ₁) = r₂ * cos θ₁ - r₁ * cos θ₂ := by
      calc
        p 1 * sin (θ₂ - θ₁) =
            (p 0 * cos θ₂ + p 1 * sin θ₂) * cos θ₁ -
              (p 0 * cos θ₁ + p 1 * sin θ₁) * cos θ₂ := by
          rw [hsin]; ring
        _ = r₂ * cos θ₁ - r₁ * cos θ₂ := by rw [h₁, h₂]
    ext i
    fin_cases i
    · simpa [lineIntersection_apply_zero] using (eq_div_iff h).mpr hx
    · simpa [lineIntersection_apply_one] using (eq_div_iff h).mpr hy
  · rintro rfl
    exact ⟨Geometry.mem_planarLineCarrier_iff.mp (lineIntersection_mem_left h),
      Geometry.mem_planarLineCarrier_iff.mp (lineIntersection_mem_right h)⟩

/-! ## Poisson Intersection Law Along $L_0$ (eq. `eq:intersection-rate`) -/

/-- The probability mass function $p_k(t) = \exp(-2\lambda t) \frac{(2\lambda t)^k}{k!}$
for $k$ intersections of the PLP along a segment of length $t$ (intensity $2\lambda$,
eq. `eq:intersection-rate`). -/
noncomputable def intersectionPoissonPMF (lam t : ℝ) (k : ℕ) : ℝ :=
  exp (-(2 * lam * t)) * (2 * lam * t) ^ k / (k.factorial : ℝ)

theorem intersectionPoissonPMF_def (lam t : ℝ) (k : ℕ) :
    intersectionPoissonPMF lam t k =
      exp (-(2 * lam * t)) * (2 * lam * t) ^ k / (k.factorial : ℝ) := by
  unfold intersectionPoissonPMF; rfl

theorem intersectionPoissonPMF_nonneg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ intersectionPoissonPMF lam t k := by
  unfold intersectionPoissonPMF
  positivity

/-- For $\lambda, t \ge 0$, `intersectionPoissonPMF lam t k` coincides with the singleton mass
`Po(2 * lam * t).real {k}` of the canonical `ProbabilityTheory.poissonMeasure`. -/
theorem intersectionPoissonPMF_eq_poissonMeasure_real {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : ℕ) :
    intersectionPoissonPMF lam t k =
      (poissonMeasure (Real.toNNReal (2 * lam * t))).real {k} := by
  have hlt : 0 ≤ 2 * lam * t := by positivity
  rw [ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal _ hlt,
    intersectionPoissonPMF_def]

/-- For a spatial PLP `IsPlanarPoissonLineProcess P Φ_L lam`, the number of line intersections
with $L_0$ falling in $[a, b]$ ($a \le b$) is Poisson distributed with mean
$2\lambda(b - a)$ (Section 3, eq. `eq:intersection-rate`). -/
theorem IsPlanarPoissonLineProcess.hasLaw_xAxisIntersection_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam a b : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    HasLaw
      (fun ω ↦ ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc a b)).toNNReal⌋₊)
      (poissonMeasure (Real.toNNReal (2 * lam * (b - a)))) P := by
  have hPRM := isPoissonRandomMeasure_xAxisIntersectionCoord h
  have hfin : (ENNReal.ofReal (2 * lam) • (volume : Measure ℝ)) (Icc a b) < ∞ := by
    simp only [smul_apply, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hlaw := hPRM.hasLaw_natFloor measurableSet_Icc hfin
  have hmass :
      (ENNReal.ofReal (2 * lam) • (volume : Measure ℝ)) (Icc a b) =
        ENNReal.ofReal (2 * lam * (b - a)) := by
    rw [smul_apply, Real.volume_Icc, smul_eq_mul,
      ← ENNReal.ofReal_mul (by linarith [h.nonneg])]
  rwa [hmass] at hlaw

/-- Under `IsPlanarPoissonLineProcess P Φ_L lam`, the count of $L_0$-intersections in
$[0, t]$ ($t \ge 0$) has PMF `intersectionPoissonPMF lam t k`. -/
theorem IsPlanarPoissonLineProcess.xAxisIntersection_prob_Icc_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam t : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (ht : 0 ≤ t) (k : ℕ) :
    P.real
        {ω | ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc 0 t)).toNNReal⌋₊ = k} =
      intersectionPoissonPMF lam t k := by
  have hlaw := h.hasLaw_xAxisIntersection_Icc (a := 0) (b := t)
  simp only [sub_zero] at hlaw
  have hpre :
      {ω | ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc 0 t)).toNNReal⌋₊ = k} =
        (fun ω ↦
          ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc 0 t)).toNNReal⌋₊) ⁻¹'
            ({k} : Set ℕ) := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton k),
    hlaw.map_eq, ← Measure.real_def, ← intersectionPoissonPMF_eq_poissonMeasure_real h.nonneg ht]

/-- Under `IsPlanarPoissonLineProcess P Φ_L lam`, the two-sided count of
$L_0$-intersections in $[-t, t]$ ($t \ge 0$) has mean $4\lambda t$ and PMF
`intersectionPoissonPMF (2 * lam) t k`. -/
theorem IsPlanarPoissonLineProcess.xAxisIntersection_prob_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam t : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (ht : 0 ≤ t) (k : ℕ) :
    P.real
        {ω | ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc (-t) t)).toNNReal⌋₊ = k} =
      intersectionPoissonPMF (2 * lam) t k := by
  have hlaw := h.hasLaw_xAxisIntersection_Icc (a := -t) (b := t)
  have harg : 2 * lam * (t - -t) = 2 * (2 * lam) * t := by ring
  rw [harg] at hlaw
  have hpre :
      {ω | ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc (-t) t)).toNNReal⌋₊ = k} =
        (fun ω ↦
          ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc (-t) t)).toNNReal⌋₊) ⁻¹'
            ({k} : Set ℕ) := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton k),
    hlaw.map_eq, ← Measure.real_def,
    ← intersectionPoissonPMF_eq_poissonMeasure_real (by linarith [h.nonneg]) ht]

/-- Under `IsPlanarPoissonLineProcess P Φ_L lam`, the probability that no line intersects
$L_0$ within $[-t, t]$ ($t \ge 0$) is $\exp(-4\lambda t)$ (matching $S \sim \mathrm{Exp}(4\lambda)$
in Section 5, eq. `eq:S-law`). -/
theorem IsPlanarPoissonLineProcess.xAxisIntersection_void_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam t : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (ht : 0 ≤ t) :
    P.real {ω | (Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc (-t) t) = 0} =
      exp (-(4 * lam * t)) := by
  have hPRM := isPoissonRandomMeasure_xAxisIntersectionCoord h
  have hfin : (ENNReal.ofReal (2 * lam) • (volume : Measure ℝ)) (Icc (-t) t) < ∞ := by
    simp only [smul_apply, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae :
      ({ω | (Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc (-t) t) = 0} : Set Ω) =ᵐ[P]
        {ω | ⌊((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2)
          (Icc (-t) t)).toNNReal⌋₊ = 0} := by
    filter_upwards [hPRM.ae_natCast_natFloor_eq measurableSet_Icc hfin] with ω hω
    conv_lhs => rw [← hω, Nat.cast_eq_zero]
  rw [measureReal_congr hae, h.xAxisIntersection_prob_symmetric ht 0, intersectionPoissonPMF_def]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  ring_nf

/-- Weighted by the Poisson intersection probabilities $p_k(t)$, the powers $z^k$ sum to
$\exp(2\lambda t(z - 1))$. -/
theorem hasSum_intersectionPoissonPMF_mul_pow (lam t z : ℝ) :
    HasSum (fun k : ℕ ↦ intersectionPoissonPMF lam t k * z ^ k)
      (exp (2 * lam * t * (z - 1))) := by
  unfold intersectionPoissonPMF
  convert (NormedSpace.expSeries_div_hasSum_exp (2 * lam * t * z)).mul_left
    (exp (-(2 * lam * t))) using 1
  · funext k
    rw [mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring_nf

@[simp]
theorem tsum_intersectionPoissonPMF_mul_pow (lam t z : ℝ) :
    (∑' k : ℕ, intersectionPoissonPMF lam t k * z ^ k) = exp (2 * lam * t * (z - 1)) :=
  (hasSum_intersectionPoissonPMF_mul_pow lam t z).tsum_eq

@[simp]
theorem tsum_intersectionPoissonPMF (lam t : ℝ) :
    (∑' k : ℕ, intersectionPoissonPMF lam t k) = 1 := by
  simpa using tsum_intersectionPoissonPMF_mul_pow lam t 1

end Papers.arxiv_2411_16441
