module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.BallMass
public import Papers.arxiv_2412_03080.PappusEuclidean

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Solid Tori in Three Geometries: Intrinsic Definitions and Euclidean Volume

Intrinsic solid tori `solidTorus G R r` around the radius-`R` center circle `torusCenterCircle G R`
in $\mathbb{E}^3$, $\mathbb{S}^3$, and $\mathbb{H}^3$, coordinate characterizations across all three
geometries, shared trigonometric helpers, and the Euclidean solid torus volume
$2\pi^2 R r^2$ realized through `EuclideanPappusSolid 2` and `totalMass_solid_eq_intervalIntegral`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.torusCenterCircle`, `Papers.arxiv_2412_03080.solidTorus`,
  `Papers.arxiv_2412_03080.mem_solidTorus_euclidean_iff`,
  `Papers.arxiv_2412_03080.mem_solidTorus_spherical_iff`,
  `Papers.arxiv_2412_03080.mem_solidTorus_hyperbolic_iff`:
  intrinsic center circle, metric tube `solidTorus`, and explicit coordinate characterizations.
* `Papers.arxiv_2412_03080.torusEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.torusPappusSolid_euclidean`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_solidTorus_euclidean`:
  Euclidean solid torus realization and volume $2\pi^2 R r^2$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  5.4.1 (lines 2295–2311).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Shared Trigonometric Helpers and Intrinsic Solid Torus -/

lemma torusPoint_mem_modelSet (G : GeometryKind) (R u₀ u₁ : ℝ) (hu : u₀ ^ 2 + u₁ ^ 2 = 1) :
    WithLp.toLp 2 ![sinX G R * u₀, sinX G R * u₁, 0, cosX G R] ∈ modelSet G 3 := by
  have hbil (a₀ a₁ a₂ a₃ : ℝ) :
      ambientBilin G 3 (WithLp.toLp 2 ![a₀, a₁, a₂, a₃]) (WithLp.toLp 2 ![a₀, a₁, a₂, a₃]) =
        a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + deltaSign G * a₃ ^ 2 := by
    rw [ambientBilin_apply, Fin.sum_univ_three]
    change a₀ * a₀ + a₁ * a₁ + a₂ * a₂ + deltaSign G * (a₃ * a₃) = _
    ring
  cases G
  · rw [mem_modelSet_euclidean, cosX_euclidean]; rfl
  · rw [mem_modelSet_spherical, hbil, deltaSign_spherical, sinX_spherical, cosX_spherical]
    linear_combination Real.sin R ^ 2 * hu + Real.sin_sq_add_cos_sq R
  · rw [mem_modelSet_hyperbolic, hbil, deltaSign_hyperbolic, sinX_hyperbolic, cosX_hyperbolic]
    refine ⟨?_, by rw [WithLp.ofLp_toLp]; exact Real.cosh_pos R⟩
    linear_combination Real.sinh R ^ 2 * hu - Real.cosh_sq_sub_sinh_sq R

lemma eq_of_sin_eq_cos_eq_of_mem_Ioo_two_pi {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Ioo 0 (2 * Real.pi))
    (hsin : Real.sin θ₁ = Real.sin θ₂) (hcos : Real.cos θ₁ = Real.cos θ₂) : θ₁ = θ₂ := by
  have hmem : ∀ {θ : ℝ}, θ ∈ Ioo 0 (2 * Real.pi) → (fun _ : Fin 1 ↦ θ) ∈ angularOpenBox 1 :=
    fun h ↦ mem_angularOpenBox.mpr fun j ↦ by
      rw [Subsingleton.elim j (Fin.last 0), angularUpper_last]; exact h
  have heq : unitSphereParam 1 (fun _ ↦ θ₁) = unitSphereParam 1 (fun _ ↦ θ₂) := by
    ext i; fin_cases i
    · change unitSphereParam 1 (fun _ ↦ θ₁) (0 : Fin 1).castSucc =
        unitSphereParam 1 (fun _ ↦ θ₂) (0 : Fin 1).castSucc
      rw [unitSphereParam_succ_castSucc, unitSphereParam_succ_castSucc,
        unitSphereParam_zero, unitSphereParam_zero, hsin]
    · change unitSphereParam 1 (fun _ ↦ θ₁) (Fin.last 1) =
        unitSphereParam 1 (fun _ ↦ θ₂) (Fin.last 1)
      rw [unitSphereParam_succ_last, unitSphereParam_succ_last, hcos]
  exact congrFun
    (injOn_unitSphereParam_angularOpenBox (m := 1) le_rfl (hmem h₁) (hmem h₂) heq) 0

lemma eq_of_scaled_cos_sin_div_eq {S p₁ p₂ t₁ t₂ : ℝ} (hS : 0 < S) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (h₁ : t₁ ∈ Ioo 0 (2 * Real.pi * S)) (h₂ : t₂ ∈ Ioo 0 (2 * Real.pi * S))
    (hcos : p₁ * Real.cos (t₁ / S) = p₂ * Real.cos (t₂ / S))
    (hsin : p₁ * Real.sin (t₁ / S) = p₂ * Real.sin (t₂ / S)) : p₁ = p₂ ∧ t₁ = t₂ := by
  have hsq : p₁ ^ 2 = p₂ ^ 2 := by
    calc p₁ ^ 2
        = (p₁ * Real.cos (t₁ / S)) ^ 2 + (p₁ * Real.sin (t₁ / S)) ^ 2 := by
            linear_combination -p₁ ^ 2 * Real.cos_sq_add_sin_sq (t₁ / S)
      _ = (p₂ * Real.cos (t₂ / S)) ^ 2 + (p₂ * Real.sin (t₂ / S)) ^ 2 := by rw [hcos, hsin]
      _ = p₂ ^ 2 := by linear_combination p₂ ^ 2 * Real.cos_sq_add_sin_sq (t₂ / S)
  have hp : p₁ = p₂ := by nlinarith
  have hθ := eq_of_sin_eq_cos_eq_of_mem_Ioo_two_pi
    ⟨div_pos h₁.1 hS, (div_lt_iff₀ hS).mpr h₁.2⟩ ⟨div_pos h₂.1 hS, (div_lt_iff₀ hS).mpr h₂.2⟩
    (mul_left_cancel₀ hp₂.ne' (hp ▸ hsin)) (mul_left_cancel₀ hp₂.ne' (hp ▸ hcos))
  exact ⟨hp, by rw [← div_mul_cancel₀ t₁ hS.ne', ← div_mul_cancel₀ t₂ hS.ne', hθ]⟩

lemma exists_polar_xy (x y : ℝ) :
    ∃ θ ∈ Icc 0 (2 * Real.pi),
      Real.sqrt (x ^ 2 + y ^ 2) * Real.cos θ = x ∧
      Real.sqrt (x ^ 2 + y ^ 2) * Real.sin θ = y := by
  set ρ := Real.sqrt (x ^ 2 + y ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (x ^ 2 + y ^ 2)) with hρ0 | hρ_pos
  · have hsum : x ^ 2 + y ^ 2 = 0 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2), ← hρ0, zero_pow two_ne_zero]
    have hx : x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y])
    have hy : y = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x])
    exact ⟨0, ⟨le_rfl, by positivity⟩, by simp [show ρ = 0 from hρ0.symm, hx],
      by simp [show ρ = 0 from hρ0.symm, hy]⟩
  · have hsq : ∑ i : Fin 2, (![y / ρ, x / ρ] : Fin 2 → ℝ) i ^ 2 = 1 := by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      rw [div_pow, div_pow, ← add_div]
      exact (div_eq_one_iff_eq (pow_ne_zero 2 hρ_pos.ne')).mpr (by linarith [hρ2])
    obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_mem_angularBox_unitSphereParam_eq (m := 1) le_rfl hsq
    have hθ_mem := mem_angularBox.mp hψ_mem (Fin.last 0)
    rw [angularUpper_last 0] at hθ_mem
    have hcos : Real.cos (ψ 0) = x / ρ := by
      have hc := congrFun hψ_eq (Fin.last 1)
      rwa [unitSphereParam_succ_last] at hc
    have hsin : Real.sin (ψ 0) = y / ρ := by
      have hs := congrFun hψ_eq (0 : Fin 1).castSucc
      simp only [unitSphereParam_succ_castSucc, unitSphereParam_zero, mul_one] at hs
      exact hs
    exact ⟨ψ 0, hθ_mem, by rw [hcos, mul_div_cancel₀ _ hρ_pos.ne'],
      by rw [hsin, mul_div_cancel₀ _ hρ_pos.ne']⟩

/-- Radius-`R` center circle in the $(x_0, x_1)$ plane of `ModelSpace G 3`. -/
def torusCenterCircle (G : GeometryKind) (R : ℝ) : Set (ModelSpace G 3) :=
  {p | p.val 2 = 0 ∧ p.val 3 = cosX G R ∧ p.val 0 ^ 2 + p.val 1 ^ 2 = sinX G R ^ 2}

theorem torusCenterCircle_def (G : GeometryKind) (R : ℝ) :
    torusCenterCircle G R =
      {p | p.val 2 = 0 ∧ p.val 3 = cosX G R ∧ p.val 0 ^ 2 + p.val 1 ^ 2 = sinX G R ^ 2} := by
  rfl

@[simp, grind =] theorem mem_torusCenterCircle (G : GeometryKind) (R : ℝ)
    (p : ModelSpace G 3) : p ∈ torusCenterCircle G R ↔
      p.val 2 = 0 ∧ p.val 3 = cosX G R ∧ p.val 0 ^ 2 + p.val 1 ^ 2 = sinX G R ^ 2 := by rfl

/-- Intrinsic solid torus of cross-sectional radius `r` around `torusCenterCircle G R`. -/
def solidTorus (G : GeometryKind) (R r : ℝ) : Set (ModelSpace G 3) :=
  {q | ∃ p ∈ torusCenterCircle G R, dist q p ≤ r}

theorem solidTorus_def (G : GeometryKind) (R r : ℝ) :
    solidTorus G R r = {q | ∃ p ∈ torusCenterCircle G R, dist q p ≤ r} := by rfl

@[simp, grind =] theorem mem_solidTorus (G : GeometryKind) (R r : ℝ) (q : ModelSpace G 3) :
    q ∈ solidTorus G R r ↔ ∃ p ∈ torusCenterCircle G R, dist q p ≤ r := by rfl

private lemma torusCenterCircle_dot_le_and_exists_eq {G : GeometryKind} {R : ℝ}
    (hsR : 0 ≤ sinX G R) (q : ModelSpace G 3) :
    (∀ p ∈ torusCenterCircle G R, q.val 0 * p.val 0 + q.val 1 * p.val 1 ≤
      sinX G R * Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2)) ∧
    ∃ p ∈ torusCenterCircle G R, q.val 0 * p.val 0 + q.val 1 * p.val 1 =
      sinX G R * Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) := by
  set ρ := Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2)
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hcs : (q.val 0 * p.val 0 + q.val 1 * p.val 1) ^ 2 ≤
        (q.val 0 ^ 2 + q.val 1 ^ 2) * (p.val 0 ^ 2 + p.val 1 ^ 2) := by
      nlinarith [sq_nonneg (q.val 0 * p.val 1 - q.val 1 * p.val 0)]
    rw [hp.2.2, ← Real.sq_sqrt (by positivity : 0 ≤ q.val 0 ^ 2 + q.val 1 ^ 2)] at hcs
    exact le_of_sq_le_sq (by nlinarith) (mul_nonneg hsR (Real.sqrt_nonneg _))
  · obtain ⟨θ, _, hcos, hsin⟩ := exists_polar_xy (q.val 0) (q.val 1)
    let v : Ambient 3 :=
      WithLp.toLp 2 ![sinX G R * Real.cos θ, sinX G R * Real.sin θ, 0, cosX G R]
    refine ⟨⟨v, torusPoint_mem_modelSet G R _ _ (Real.cos_sq_add_sin_sq θ)⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
    · change (sinX G R * Real.cos θ) ^ 2 + (sinX G R * Real.sin θ) ^ 2 = sinX G R ^ 2
      linear_combination sinX G R ^ 2 * Real.cos_sq_add_sin_sq θ
    · change q.val 0 * (sinX G R * Real.cos θ) + q.val 1 * (sinX G R * Real.sin θ) = sinX G R * ρ
      calc q.val 0 * (sinX G R * Real.cos θ) + q.val 1 * (sinX G R * Real.sin θ)
          = (ρ * Real.cos θ) * (sinX G R * Real.cos θ) +
              (ρ * Real.sin θ) * (sinX G R * Real.sin θ) := by rw [hcos, hsin]
        _ = sinX G R * ρ := by linear_combination sinX G R * ρ * Real.cos_sq_add_sin_sq θ

/-- Coordinate characterization of the Euclidean solid torus (`0 ≤ R`, `0 ≤ r`). -/
theorem mem_solidTorus_euclidean_iff {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (q : ModelSpace .euclidean 3) :
    q ∈ solidTorus .euclidean R r ↔
      (Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) - R) ^ 2 + q.val 2 ^ 2 ≤ r ^ 2 := by
  have hdist_sq (p : ModelSpace .euclidean 3) (hp : p ∈ torusCenterCircle .euclidean R) :
      dist q p ^ 2 = q.val 0 ^ 2 + q.val 1 ^ 2 + R ^ 2 -
        2 * (q.val 0 * p.val 0 + q.val 1 * p.val 1) + q.val 2 ^ 2 := by
    rw [ModelSpace.dist_euclidean_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hp2 : p.val 2 = 0 := hp.1
    have hp3 : p.val 3 = 1 := hp.2.1.trans (cosX_euclidean R)
    have hq3 : q.val 3 = 1 := q.last_val_euclidean
    have hp01 : p.val 0 ^ 2 + p.val 1 ^ 2 = R ^ 2 := hp.2.2.trans (by rw [sinX_euclidean])
    change (q.val 0 - p.val 0) ^ 2 + (q.val 1 - p.val 1) ^ 2 + (q.val 2 - p.val 2) ^ 2 +
      (q.val 3 - p.val 3) ^ 2 = _
    rw [hp2, hp3, hq3]; linear_combination hp01
  obtain ⟨hle, p₀, hp₀, heq⟩ :=
    torusCenterCircle_dot_le_and_exists_eq (G := .euclidean) (R := R)
      (by rw [sinX_euclidean]; exact hR) q
  rw [sinX_euclidean] at hle heq
  have hρ2 : Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) ^ 2 = q.val 0 ^ 2 + q.val 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨fun ⟨p, hp, hdp⟩ ↦ ?_, fun hle_coord ↦ ⟨p₀, hp₀, ?_⟩⟩
  · have hdp2 : dist q p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hdp 2
    rw [hdist_sq p hp] at hdp2; nlinarith [hle p hp]
  · refine (sq_le_sq₀ dist_nonneg hr).mp ?_
    rw [hdist_sq p₀ hp₀, heq]; nlinarith

/-- Coordinate characterization of the spherical solid torus (`0 ≤ R ≤ π`, `0 ≤ r ≤ π`). -/
theorem mem_solidTorus_spherical_iff {R r : ℝ} (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi)
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) (q : ModelSpace .spherical 3) :
    q ∈ solidTorus .spherical R r ↔
      Real.cos r ≤ Real.sin R * Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) +
        Real.cos R * q.val 3 := by
  have hcos (p : ModelSpace .spherical 3) (hp : p ∈ torusCenterCircle .spherical R) :
      Real.cos (dist q p) = q.val 0 * p.val 0 + q.val 1 * p.val 1 + Real.cos R * q.val 3 := by
    rw [ModelSpace.cos_dist_spherical, ambientBilin_apply, Fin.sum_univ_three]
    have hp2 : p.val 2 = 0 := hp.1
    have hp3 : p.val 3 = Real.cos R := hp.2.1.trans (cosX_spherical R)
    change q.val 0 * p.val 0 + q.val 1 * p.val 1 + q.val 2 * p.val 2 +
      deltaSign .spherical * (q.val 3 * p.val 3) = _
    rw [hp2, hp3, deltaSign_spherical]; ring
  obtain ⟨hle, p₀, hp₀, heq⟩ := torusCenterCircle_dot_le_and_exists_eq (G := .spherical) (R := R)
    (by rw [sinX_spherical]; exact Real.sin_nonneg_of_mem_Icc ⟨hR0, hRpi⟩) q
  rw [sinX_spherical] at hle heq
  refine ⟨fun ⟨p, hp, hdp⟩ ↦ ?_, fun hle_coord ↦ ⟨p₀, hp₀, ?_⟩⟩
  · have hle_cos := Real.strictAntiOn_cos.antitoneOn
      (ModelSpace.dist_spherical_mem_Icc q p) ⟨hr0, hrpi⟩ hdp
    rw [hcos p hp] at hle_cos; linarith [hle p hp]
  · refine (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
      (ModelSpace.dist_spherical_mem_Icc q p₀)).mp ?_
    rw [hcos p₀ hp₀, heq]; exact hle_coord

/-- Coordinate characterization of the hyperbolic solid torus (`0 ≤ R`, `0 ≤ r`). -/
theorem mem_solidTorus_hyperbolic_iff {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (q : ModelSpace .hyperbolic 3) :
    q ∈ solidTorus .hyperbolic R r ↔
      Real.cosh R * q.val 3 - Real.sinh R * Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) ≤
        Real.cosh r := by
  have hcosh (p : ModelSpace .hyperbolic 3) (hp : p ∈ torusCenterCircle .hyperbolic R) :
      Real.cosh (dist q p) =
        Real.cosh R * q.val 3 - (q.val 0 * p.val 0 + q.val 1 * p.val 1) := by
    rw [ModelSpace.cosh_dist_hyperbolic, ambientBilin_apply, Fin.sum_univ_three]
    have hp2 : p.val 2 = 0 := hp.1
    have hp3 : p.val 3 = Real.cosh R := hp.2.1.trans (cosX_hyperbolic R)
    change -(q.val 0 * p.val 0 + q.val 1 * p.val 1 + q.val 2 * p.val 2 +
      deltaSign .hyperbolic * (q.val 3 * p.val 3)) = _
    rw [hp2, hp3, deltaSign_hyperbolic]; ring
  obtain ⟨hle, p₀, hp₀, heq⟩ := torusCenterCircle_dot_le_and_exists_eq (G := .hyperbolic) (R := R)
    (by rw [sinX_hyperbolic]; exact Real.sinh_nonneg_iff.mpr hR) q
  rw [sinX_hyperbolic] at hle heq
  refine ⟨fun ⟨p, hp, hdp⟩ ↦ ?_, fun hle_coord ↦ ⟨p₀, hp₀, ?_⟩⟩
  · have hle_cosh : Real.cosh (dist q p) ≤ Real.cosh r :=
      Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr])
    rw [hcosh p hp] at hle_cosh; linarith [hle p hp]
  · have habs : |dist q p₀| ≤ |r| :=
      Real.cosh_le_cosh.mp (by rw [hcosh p₀ hp₀, heq]; exact hle_coord)
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at habs

/-! ### 2. Euclidean Solid Torus (`0 < r < R`) -/

/-- Arclength-parametrized center circle $\mathbf{c}(t)$ of radius `R` in $\mathbb{E}^3$. -/
def torusEuclideanCurve (R t : ℝ) : ModelSpace .euclidean 3 :=
  ⟨WithLp.toLp 2 ![R * Real.cos (t / R), R * Real.sin (t / R), 0, 1], by
    rw [mem_modelSet_euclidean]; rfl⟩

/-- Unit velocity vector $\mathbf{c}'(t)$ along `torusEuclideanCurve R t`. -/
def torusEuclideanCurveDeriv (R t : ℝ) : Ambient 3 :=
  WithLp.toLp 2 ![-Real.sin (t / R), Real.cos (t / R), 0, 0]

/-- Moving orthonormal frame $F_t$ along `torusEuclideanCurve R t` in $\mathbb{E}^3$. -/
def torusEuclideanFrame (R t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-Real.sin (t / R), Real.cos (t / R), 0, 0;
      Real.cos (t / R), Real.sin (t / R), 0, 0;
      0,                0,                1, 0;
      0,                0,                0, 1]

/-- Entrywise derivative matrix $F_t'$ of `torusEuclideanFrame R`. -/
def torusEuclideanFrameDeriv (R t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-Real.cos (t / R) / R, -Real.sin (t / R) / R, 0, 0;
     -Real.sin (t / R) / R,  Real.cos (t / R) / R, 0, 0;
      0,                     0,                    0, 0;
      0,                     0,                    0, 0]

private lemma torusEuclideanFrame_eq_cols (R t : ℝ) (j : Fin 4) :
    colVec (torusEuclideanFrame R t) j =
      ![WithLp.toLp 2 ![-Real.sin (t / R), Real.cos (t / R), 0, 0],
        WithLp.toLp 2 ![Real.cos (t / R), Real.sin (t / R), 0, 0],
        WithLp.toLp 2 ![0, 0, 1, 0],
        eucLastBasis 2] j := by
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [colVec_apply, torusEuclideanFrame, eucLastBasis_def]

private lemma colVec_torusEuclideanFrame_last (R t : ℝ) :
    colVec (torusEuclideanFrame R t) (Fin.last 3) = eucLastBasis 2 :=
  torusEuclideanFrame_eq_cols R t 3

private lemma hasDerivAt_torusEuclideanCurve {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (torusEuclideanCurve R s).val) (torusEuclideanCurveDeriv R t) t := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.mpr fun i ↦ ?_)
  have hd : HasDerivAt (fun s ↦ s / R) (1 / R) t := (hasDerivAt_id t).div_const R
  have h0 : HasDerivAt (fun s ↦ R * Real.cos (s / R)) (-Real.sin (t / R)) t := by
    refine (((Real.hasDerivAt_cos (t / R)).comp t hd).const_mul R).congr_deriv ?_
    rw [mul_left_comm, one_div, mul_inv_cancel₀ hR, mul_one]
  have h1 : HasDerivAt (fun s ↦ R * Real.sin (s / R)) (Real.cos (t / R)) t := by
    refine (((Real.hasDerivAt_sin (t / R)).comp t hd).const_mul R).congr_deriv ?_
    rw [mul_left_comm, one_div, mul_inv_cancel₀ hR, mul_one]
  refine Fin.cases h0 (Fin.cases h1 (Fin.cases (hasDerivAt_const t _)
    (Fin.cases (hasDerivAt_const t _) fun k ↦ k.elim0))) i

private lemma hasDerivAt_torusEuclideanFrame (R t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ torusEuclideanFrame R s i j) (torusEuclideanFrameDeriv R t i j) t := by
  have hd : HasDerivAt (fun s ↦ s / R) (1 / R) t := (hasDerivAt_id t).div_const R
  have hc : HasDerivAt (fun s ↦ Real.cos (s / R)) (-Real.sin (t / R) / R) t := by
    refine ((Real.hasDerivAt_cos (t / R)).comp t hd).congr_deriv ?_; ring
  have hs : HasDerivAt (fun s ↦ Real.sin (s / R)) (Real.cos (t / R) / R) t := by
    refine ((Real.hasDerivAt_sin (t / R)).comp t hd).congr_deriv ?_; ring
  have hns : HasDerivAt (fun s ↦ -Real.sin (s / R)) (-Real.cos (t / R) / R) t := by
    refine hs.neg.congr_deriv ?_; ring
  fin_cases i <;> fin_cases j <;>
    simp only [torusEuclideanFrame, torusEuclideanFrameDeriv, Matrix.of_apply] <;>
    first | exact hns | exact hc | exact hs | exact hasDerivAt_const t _

private lemma isJOrthonormal_torusEuclideanFrame (R t : ℝ) :
    IsJOrthonormal .euclidean (torusEuclideanFrame R t) := by
  rw [isJOrthonormal_def, gramMatrix_eq_one_of_ne_hyperbolic (G := .euclidean) (by decide),
    Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, torusEuclideanFrame, Matrix.of_apply, Matrix.one_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first | ring1 | linear_combination Real.sin_sq_add_cos_sq (t / R)

private lemma torusEuclidean_inner_t_n (R t : ℝ) :
    ⟪torusEuclideanCurveDeriv R t, colVec (torusEuclideanFrame R t) 0⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [torusEuclideanCurveDeriv, torusEuclideanFrame, colVec_apply, RCLike.inner_apply,
    conj_trivial, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    WithLp.ofLp_toLp]
  linear_combination Real.sin_sq_add_cos_sq (t / R)

private lemma torusEuclidean_normalSpeed_pos {R r : ℝ} (hr : 0 < r) (hRr : r < R) (t : ℝ)
    {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2) :
    0 < eucNormalSpeed (torusEuclideanCurveDeriv R t) (torusEuclideanFrame R t)
      (torusEuclideanFrameDeriv R t) x := by
  have hR : 0 < R := lt_trans hr hRr
  have heq : eucNormalSpeed (torusEuclideanCurveDeriv R t) (torusEuclideanFrame R t)
      (torusEuclideanFrameDeriv R t) x = (R + x 0) / R := by
    rw [eucNormalSpeed_def, Fin.sum_univ_two, frameAlpha_eq_ambientBilin,
      frameAlpha_eq_ambientBilin, torusEuclidean_inner_t_n]
    have h1 : ambientBilin .euclidean 3
        (colVec (torusEuclideanFrameDeriv R t) (0 : Fin 2).castSucc.succ)
        (colVec (torusEuclideanFrame R t) 0) = 1 / R := by
      rw [ambientBilin_apply, Fin.sum_univ_three]
      simp [torusEuclideanFrame, torusEuclideanFrameDeriv, colVec_apply, deltaSign_euclidean]
      linear_combination (1 / R) * Real.sin_sq_add_cos_sq (t / R)
    have h2 : ambientBilin .euclidean 3
        (colVec (torusEuclideanFrameDeriv R t) (1 : Fin 2).castSucc.succ)
        (colVec (torusEuclideanFrame R t) 0) = 0 := by
      rw [ambientBilin_apply, Fin.sum_univ_three]
      simp [torusEuclideanFrame, torusEuclideanFrameDeriv, colVec_apply]
    change _ + (ambientBilin .euclidean 3 _ _ * x 0 + ambientBilin .euclidean 3 _ _ * x 1) = _
    rw [h1, h2]; field_simp [hR.ne']; ring
  have hx0_sq : x 0 ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (x 1)]
  have hx0_abs : |x 0| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt hx0_sq
  have hx0 : -r ≤ x 0 := (abs_le.mp hx0_abs).1
  rw [heq]; exact div_pos (by linarith) hR

private lemma val_eucLeafParam_torus (R t : ℝ) (x : Fin 2 → ℝ) :
    (eucLeafParam (torusEuclideanCurve R t) (torusEuclideanFrame R t) x).val =
      WithLp.toLp 2 ![(R + x 0) * Real.cos (t / R), (R + x 0) * Real.sin (t / R), x 1, 1] := by
  rw [val_eucLeafParam_of_isJOrthonormal _ (isJOrthonormal_torusEuclideanFrame R t)
    (colVec_torusEuclideanFrame_last R t), eucLeafAmbientParam_def]
  have h0 : eucLeafCoordVec x 0 = 0 := eucLeafCoordVec_zero x
  have h1 : eucLeafCoordVec x 1 = x 0 := eucLeafCoordVec_castSucc_succ x 0
  have h2 : eucLeafCoordVec x 2 = x 1 := eucLeafCoordVec_castSucc_succ x 1
  have h3 : eucLeafCoordVec x 3 = 0 := eucLeafCoordVec_last x
  ext i; fin_cases i <;>
    simp [torusEuclideanCurve, torusEuclideanFrame, dotProduct, Fin.sum_univ_four, h0, h1, h2,
      h3] <;> ring

private lemma torusEuclidean_leaf_props {R r : ℝ} (hr : 0 < r) (t : ℝ) :
    let c := torusEuclideanCurve R t
    let L := eucLeafParam c (torusEuclideanFrame R t) ''
      {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2}
    μHE[2] L = ENNReal.ofReal (Real.pi * r ^ 2) ∧ pointInvolution c '' L = L ∧
      L = Metric.closedBall c r ∩
        {q | ⟪q.val - c.val, colVec (torusEuclideanFrame R t) 0⟫ = 0} ∧
      manifoldIntegralVec .euclidean 2 L 1 = (Real.pi * r ^ 2) • c.val := by
  dsimp only; set c := torusEuclideanCurve R t; set F := torusEuclideanFrame R t
  set D : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2}
  have hF := isJOrthonormal_torusEuclideanFrame R t
  have hlast := colVec_torusEuclideanFrame_last R t
  have hD_meas : MeasurableSet D :=
    (isClosed_le ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2))
      continuous_const).measurableSet
  have hval_eq : (fun x ↦ (eucLeafParam c F x).val) = fun x ↦ c.val + eucLeafAffineCLM F x :=
    funext fun x ↦ by
      rw [val_eucLeafParam_of_isJOrthonormal c hF hlast x, eucLeafAmbientParam_eq_add_CLM]
  have hmeas_L : μHE[2] (eucLeafParam c F '' D) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [euclideanHausdorffMeasure_image_modelSpace_eq .euclidean hD_meas
      (fun x _ ↦ hval_eq ▸ ((hasFDerivAt_const c.val x).add
        (eucLeafAffineCLM F).hasFDerivAt).differentiableAt)
      (fun x _ ↦ by rw [hval_eq, fderiv_const_add, ContinuousLinearMap.fderiv]
                    exact eucLeafAffineCLM_injective hF)
      (fun x₁ _ x₂ _ heq ↦ eucLeafAffineCLM_injective hF (add_left_cancel <| by
        have hv := congrArg ModelSpace.val heq
        rwa [congrFun hval_eq x₁, congrFun hval_eq x₂] at hv))]
    have hD_pre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r = D := by
      ext x; simp only [mem_preimage, mem_closedBall_zero_iff, D, Set.mem_ofPred_eq]
      rw [← sq_le_sq₀ (norm_nonneg (_ : EuclideanSpace ℝ (Fin 2))) hr.le, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hD_vol : volume D = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [← hD_pre]
      have hmp := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
        (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
        measurableSet_closedBall.nullMeasurableSet
      have heq_v : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
          ENNReal.ofReal (Real.pi * r ^ 2) := by
        rw [volume_closedBall_eq_unitBallVolConst 0 hr.le, unitBallVolConst_two]
      exact hmp.trans heq_v
    rw [setLIntegral_congr_fun hD_meas fun x _ ↦ by
        rw [hval_eq, ← funext (eucLeafAmbientParam_eq_add_CLM c F),
          paramVolumeElem_eucLeafAmbientParam c hF x, ENNReal.ofReal_one],
      setLIntegral_one]
    exact hD_vol
  have hinv_L : pointInvolution c '' (eucLeafParam c F '' D) = eucLeafParam c F '' D := by
    have hpt (x : Fin 2 → ℝ) : pointInvolution c (eucLeafParam c F x) = eucLeafParam c F (-x) :=
      ModelSpace.ext (by
        rw [val_pointInvolution_euclidean, congrFun hval_eq x, congrFun hval_eq (-x), map_neg]
        module)
    have himg : ∀ {y}, y ∈ eucLeafParam c F '' D → pointInvolution c y ∈ eucLeafParam c F '' D :=
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hpt x ▸ mem_image_of_mem _ (by simpa [D] using hx)
    exact Subset.antisymm (fun _ ⟨y, hy, hyz⟩ ↦ hyz ▸ himg hy)
      (fun y hy ↦ ⟨pointInvolution c y, himg hy, pointInvolution_apply_pointInvolution c y⟩)
  have hset_L : eucLeafParam c F '' D =
      Metric.closedBall c r ∩ {q | ⟪q.val - c.val, colVec F 0⟫ = 0} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; refine ⟨?_, ?_⟩
      · change x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 at hx
        rw [mem_closedBall, ModelSpace.dist_euclidean_eq, val_eucLeafParam_torus]
        have hsq : ‖(WithLp.toLp 2 ![(R + x 0) * Real.cos (t / R),
            (R + x 0) * Real.sin (t / R), x 1, 1] : Ambient 3) - c.val‖ ^ 2 ≤ r ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, c, torusEuclideanCurve]
          linear_combination x 0 ^ 2 * Real.cos_sq_add_sin_sq (t / R) + hx
        exact (sq_le_sq₀ (norm_nonneg (_ : Ambient 3)) hr.le).mp hsq
      · rw [Set.mem_ofPred_eq, val_eucLeafParam_of_isJOrthonormal c hF hlast x]
        exact (eucLeafAmbientParam_mem_modelSet c hF hlast x).2
    · rintro q ⟨hq_ball, hq_hyp⟩
      rw [mem_closedBall, ModelSpace.dist_euclidean_eq] at hq_ball
      rw [Set.mem_ofPred_eq] at hq_hyp
      let x : Fin 2 → ℝ := fun i ↦ ⟪q.val - c.val, colVec F i.castSucc.succ⟫
      have hF_inv : F * Fᵀ = 1 :=
        mul_eq_one_comm.mpr (by
          simpa [isJOrthonormal_def, gramMatrix_eq_one_of_ne_hyperbolic (G := .euclidean)
            (by decide) 3] using hF)
      have hq_val : (eucLeafParam c F x).val = q.val := by
        rw [val_eucLeafParam_of_isJOrthonormal c hF hlast x, eucLeafAmbientParam_def]
        have hcoord : eucLeafCoordVec x = Fᵀ *ᵥ WithLp.ofLp (q.val - c.val) := by
          have hmul (j : Fin 4) : (Fᵀ *ᵥ WithLp.ofLp (q.val - c.val)) j =
              ⟪q.val - c.val, colVec F j⟫ := by
            rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.transpose_apply, RCLike.inner_apply, colVec_apply]
          ext j; refine Fin.cases ?_ (Fin.lastCases ?_ fun k ↦ ?_) j <;> rw [hmul]
          · rw [eucLeafCoordVec_zero, hq_hyp]
          · rw [Fin.succ_last, eucLeafCoordVec_last, hlast, PiLp.inner_apply,
              Fin.sum_univ_castSucc,
              Finset.sum_eq_zero (fun k _ ↦ by
                rw [RCLike.inner_apply, conj_trivial, eucLastBasis_apply_castSucc, zero_mul]),
              zero_add, RCLike.inner_apply, conj_trivial, eucLastBasis_apply_last, one_mul,
              PiLp.sub_apply]
            change 0 = q.val (Fin.last (2 + 1)) - c.val (Fin.last (2 + 1))
            rw [q.last_val_euclidean, c.last_val_euclidean, sub_self]
          · exact eucLeafCoordVec_castSucc_succ x k
        have hexp : F *ᵥ eucLeafCoordVec x = WithLp.ofLp (q.val - c.val) := by
          rw [hcoord, Matrix.mulVec_mulVec, hF_inv, Matrix.one_mulVec]
        ext i; change c.val i + (F *ᵥ eucLeafCoordVec x) i = q.val i
        rw [hexp, PiLp.sub_apply]; ring
      refine ⟨x, ?_, ModelSpace.ext hq_val⟩
      change x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2
      have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖q.val - c.val‖ ^ 2 := by
        rw [show q.val - c.val = eucLeafAffineCLM F x by
            rw [← hq_val, congrFun hval_eq x, add_sub_cancel_left],
          eucLeafAffineCLM_apply, EuclideanSpace.norm_sq_eq]
        have hbilin := ambientBilin_mulVec_of_isJOrthonormal (G := .euclidean) hF
          (WithLp.toLp 2 (eucLeafCoordVec x)) (WithLp.toLp 2 (eucLeafCoordVec x))
        rw [ambientBilin_euclidean, ambientBilin_euclidean, PiLp.inner_apply, PiLp.inner_apply]
          at hbilin
        change x 0 ^ 2 + x 1 ^ 2 = ∑ i, ‖(F *ᵥ eucLeafCoordVec x) i‖ ^ 2
        have hsum_x : ∑ i : Fin 4, ‖(WithLp.toLp 2 (eucLeafCoordVec x) : Ambient 3) i‖ ^ 2 =
            x 0 ^ 2 + x 1 ^ 2 := by
          rw [Fin.sum_univ_four]
          change ‖eucLeafCoordVec x 0‖ ^ 2 + ‖eucLeafCoordVec x (0 : Fin 2).castSucc.succ‖ ^ 2 +
            ‖eucLeafCoordVec x (1 : Fin 2).castSucc.succ‖ ^ 2 +
            ‖eucLeafCoordVec x (Fin.last 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2
          rw [eucLeafCoordVec_zero, eucLeafCoordVec_castSucc_succ, eucLeafCoordVec_castSucc_succ,
            eucLeafCoordVec_last]
          simp [Real.norm_eq_abs, sq_abs]
        rw [← hsum_x]
        simpa [Real.norm_eq_abs, sq_abs, pow_two] using hbilin.symm
      rw [hnorm]; exact pow_le_pow_left₀ (norm_nonneg (_ : Ambient 3)) hq_ball 2
  refine ⟨hmeas_L, hinv_L, hset_L, ?_⟩
  have hbdd_L : IsBounded (eucLeafParam c F '' D) :=
    hset_L ▸ Metric.isBounded_closedBall.subset inter_subset_left
  rw [manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution hinv_L hbdd_L
    (by rw [hmeas_L]; exact ENNReal.ofReal_ne_top)]
  simp only [cosX_euclidean]
  have htm := manifoldTotalMass_one_of_measure (by positivity : 0 ≤ Real.pi * r ^ 2) hmeas_L
  rw [manifoldTotalMass_def] at htm; simpa only [Pi.one_apply] using congrArg (· • c.val) htm

private lemma torusEuclidean_solid_subset_closedBall {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (⋃ t ∈ Icc 0 (2 * Real.pi * R),
      eucLeafParam (torusEuclideanCurve R t) (torusEuclideanFrame R t) ''
        {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2}) ⊆
      Metric.closedBall (ModelSpace.basePoint .euclidean 3) (R + r) := by
  rintro q hq; rw [mem_iUnion₂] at hq; rcases hq with ⟨t, _, x, hx, rfl⟩
  have hq_ball : dist (eucLeafParam (torusEuclideanCurve R t) (torusEuclideanFrame R t) x)
      (torusEuclideanCurve R t) ≤ r :=
    ((torusEuclidean_leaf_props hr t).2.2.1.subset ⟨x, hx, rfl⟩).1
  have hc_dist : dist (torusEuclideanCurve R t) (ModelSpace.basePoint .euclidean 3) ≤ R := by
    have hsub (i : Fin 4) : (torusEuclideanCurve R t).val i -
        (ModelSpace.basePoint .euclidean 3).val i =
        ![R * Real.cos (t / R), R * Real.sin (t / R), 0, 0] i := by
      fin_cases i <;> simp [torusEuclideanCurve, ModelSpace.val_basePoint]
    have hsum : ‖(torusEuclideanCurve R t).val - (ModelSpace.basePoint .euclidean 3).val‖ ^ 2 =
        (R * Real.cos (t / R)) ^ 2 + (R * Real.sin (t / R)) ^ 2 := by
      calc ‖(torusEuclideanCurve R t).val - (ModelSpace.basePoint .euclidean 3).val‖ ^ 2
          = ∑ i : Fin 4, ‖(torusEuclideanCurve R t).val i -
              (ModelSpace.basePoint .euclidean 3).val i‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; rfl
        _ = (R * Real.cos (t / R)) ^ 2 + (R * Real.sin (t / R)) ^ 2 := by
            simp_rw [hsub, Real.norm_eq_abs, sq_abs]
            rw [Fin.sum_univ_four]
            change (R * Real.cos (t / R)) ^ 2 + (R * Real.sin (t / R)) ^ 2 + 0 ^ 2 + 0 ^ 2 = _
            ring
    rw [ModelSpace.dist_euclidean_eq, ← sq_le_sq₀ (norm_nonneg _) (lt_trans hr hRr).le, hsum]
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (t / R)
  exact mem_closedBall.mpr ((dist_triangle _ _ _).trans (by linarith))

/-- Genuine `EuclideanPappusSolid 2` realizing the Euclidean solid torus (`0 < r < R`). -/
def torusEuclideanPappusSolid {R r : ℝ} (hr : 0 < r) (hRr : r < R) : EuclideanPappusSolid 2 where
  a := 0
  b := 2 * Real.pi * R
  hab := by have hR : 0 < R := lt_trans hr hRr; positivity
  c := torusEuclideanCurve R
  cDeriv := torusEuclideanCurveDeriv R
  hc_deriv t _ := (hasDerivAt_torusEuclideanCurve (by linarith : R ≠ 0) t).hasDerivWithinAt
  hcDeriv_cont := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact (Real.continuous_sin.comp (continuous_id.div_const R)).neg
    · exact Real.continuous_cos.comp (continuous_id.div_const R)
    · exact continuous_const
    · exact continuous_const
  hc_inj t₁ ht₁ t₂ ht₂ heq := by
    have hv := congrArg ModelSpace.val heq
    have hv0 := congrArg (fun v : Ambient 3 ↦ v 0) hv
    have hv1 := congrArg (fun v : Ambient 3 ↦ v 1) hv
    simp only [torusEuclideanCurve, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hv0 hv1
    have hR : 0 < R := lt_trans hr hRr
    exact (eq_of_scaled_cos_sin_div_eq hR hR hR ht₁ ht₂ hv0 hv1).2
  F := torusEuclideanFrame R
  FDeriv := torusEuclideanFrameDeriv R
  hF_deriv t _ i j :=
    (hasDerivAt_torusEuclideanFrame R t i j).hasDerivWithinAt
  hFDeriv_cont := by
    refine Continuous.continuousOn (continuous_matrix fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp only [torusEuclideanFrameDeriv, Matrix.of_apply]
    · exact ((Real.continuous_cos.comp (continuous_id.div_const R)).neg).div_const R
    · exact ((Real.continuous_sin.comp (continuous_id.div_const R)).neg).div_const R
    · exact continuous_const
    · exact continuous_const
    · exact ((Real.continuous_sin.comp (continuous_id.div_const R)).neg).div_const R
    · exact (Real.continuous_cos.comp (continuous_id.div_const R)).div_const R
    all_goals exact continuous_const
  hF_orth t _ := isJOrthonormal_torusEuclideanFrame R t
  hF_last t _ := colVec_torusEuclideanFrame_last R t
  ht_tan t _ := by rw [mem_tangentSpaceAt_euclidean]; rfl
  ht_unit t _ := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [torusEuclideanCurveDeriv, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.sin_sq_add_cos_sq (t / R)
  hpolar_nonneg t _ := zero_le_one.trans (torusEuclidean_inner_t_n R t).ge
  D _ := {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2}
  hΩ_meas := (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2))
      continuous_const) |>.measurableSet
  Z_leaf _ := ∅
  hZ_leaf_meas _ _ := MeasurableSet.empty
  hZ_leaf_vol _ _ := by simp
  Z_solid := ∅
  hZ_solid_meas := MeasurableSet.empty
  hZ_solid_vol := by simp
  hsolid_reg u hu := by
    have hR : 0 < R := lt_trans hr hRr
    rw [← Fin.cons_self_tail u]
    refine (injective_fderiv_eucPappusAmbientParam_cons_iff
      (I := Icc 0 (2 * Real.pi * R)) (Icc_mem_nhds hu.1.1.1 hu.1.1.2)
      (fun s _ ↦ isJOrthonormal_torusEuclideanFrame R s)
      (fun s _ ↦ colVec_torusEuclideanFrame_last R s)
      (hasDerivAt_torusEuclideanCurve hR.ne' (u 0)) (by rw [mem_tangentSpaceAt_euclidean]; rfl)
      (hasDerivAt_torusEuclideanFrame R (u 0))
      (by ext i; fin_cases i <;> simp [torusEuclideanFrameDeriv, colVec_apply])
      (Fin.tail u)).mpr (torusEuclidean_normalSpeed_pos hr hRr (u 0) hu.1.2).ne'
  hsolid_inj := by
    rw [Set.sdiff_empty]
    intro u₁ hu₁ u₂ hu₂ heq
    have hv := congrArg ModelSpace.val heq
    simp only [eucPappusSolidParam_def, val_eucLeafParam_torus] at hv
    have hv0 := congrArg (fun v : Ambient 3 ↦ v 0) hv
    have hv1 := congrArg (fun v : Ambient 3 ↦ v 1) hv
    have hv2 := congrArg (fun v : Ambient 3 ↦ v 2) hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1 hv2
    have hR : 0 < R := lt_trans hr hRr
    have hsq1 : u₁ 1 ^ 2 + u₁ 2 ^ 2 ≤ r ^ 2 := by simpa using hu₁.2
    have hsq2 : u₂ 1 ^ 2 + u₂ 2 ^ 2 ≤ r ^ 2 := by simpa using hu₂.2
    have hbd1 : |u₁ 1| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u₁ 2)])
    have hbd2 : |u₂ 1| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u₂ 2)])
    have hp₁ : 0 < R + u₁ 1 := by linarith [(abs_le.mp hbd1).1]
    have hp₂ : 0 < R + u₂ 1 := by linarith [(abs_le.mp hbd2).1]
    obtain ⟨hru, hu0⟩ := eq_of_scaled_cos_sin_div_eq hR hp₁ hp₂ hu₁.1 hu₂.1 hv0 hv1
    have hu1 : u₁ 1 = u₂ 1 := by linarith
    have hu2 : u₁ 2 = u₂ 2 := by simpa using hv2
    ext i; exact Fin.cases hu0 (Fin.cases hu1 (Fin.cases hu2 fun j ↦ j.elim0)) i
  hspeed_sign t _ := Or.inl fun x hx ↦
    (torusEuclidean_normalSpeed_pos hr hRr t hx.1).le
  ρ := 1
  hρ_nonneg _ _ := zero_le_one
  hsolid_bdd := Metric.isBounded_closedBall.subset (torusEuclidean_solid_subset_closedBall hr hRr)
  hρ_solid_int := (MeasureTheory.integrableOn_const (hs := by
    have hR : 0 < R := lt_trans hr hRr
    rw [euclideanHausdorffMeasure_closedBall_euclidean _ (by positivity)]
    exact ENNReal.ofReal_ne_top)).mono_set (torusEuclidean_solid_subset_closedBall hr hRr)
  hρ_leaf_int t _ := MeasureTheory.integrableOn_const (hs := by
    rw [(torusEuclidean_leaf_props hr t).1]; exact ENNReal.ofReal_ne_top)
  hleaf_centroid t _ := by
    have hprops := (torusEuclidean_leaf_props (R := R) hr t).2.2.2
    rw [hprops, manifoldCenteredMass_eq_of_integralVec_nonneg _ (c := torusEuclideanCurve R t)
      (by positivity) hprops]

@[simp, grind =] theorem torusEuclideanPappusSolid_a {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).a = 0 := by rfl

@[simp, grind =] theorem torusEuclideanPappusSolid_b {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).b = 2 * Real.pi * R := by rfl

@[simp, grind =] theorem torusEuclideanPappusSolid_c {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).c = torusEuclideanCurve R := by rfl

@[simp, grind =] theorem torusEuclideanPappusSolid_cDeriv {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).cDeriv = torusEuclideanCurveDeriv R := by rfl

@[simp, grind =] theorem torusEuclideanPappusSolid_F {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).F = torusEuclideanFrame R := by rfl

@[simp, grind =] theorem torusEuclideanPappusSolid_D {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).D = fun _ ↦ {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2} :=
  by rfl

@[simp, grind =] theorem torusEuclideanPappusSolid_rho {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).ρ = 1 := by rfl

/-- Unified `PappusSolid .euclidean 2` wrapper for `torusEuclideanPappusSolid`. -/
def torusPappusSolid_euclidean {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    PappusSolid .euclidean 2 :=
  PappusSolid.euclidean (torusEuclideanPappusSolid hr hRr)

/-- Each Euclidean leaf equals `Metric.closedBall (P.c t) r` intersected with the normal
hyperplane through `P.c t`. -/
theorem leaf_torusEuclideanPappusSolid {R r : ℝ} (hr : 0 < r) (hRr : r < R) {t : ℝ}
    (ht : t ∈ Icc (torusEuclideanPappusSolid hr hRr).a (torusEuclideanPappusSolid hr hRr).b) :
    (torusEuclideanPappusSolid hr hRr).leaf t =
      Metric.closedBall ((torusEuclideanPappusSolid hr hRr).c t) r ∩
        {q | ⟪q.val - ((torusEuclideanPappusSolid hr hRr).c t).val,
          (torusEuclideanPappusSolid hr hRr).nVec t⟫ = 0} := by
  let P := torusEuclideanPappusSolid hr hRr
  have hlp : P.leafParam t = eucLeafParam (torusEuclideanCurve R t) (torusEuclideanFrame R t) :=
    funext fun x ↦ by rw [P.leafParam_def, torusEuclideanPappusSolid_c, torusEuclideanPappusSolid_F]
  rw [P.leaf_of_mem_Icc ht, hlp, P.nVec_def, torusEuclideanPappusSolid_c,
    torusEuclideanPappusSolid_F, torusEuclideanPappusSolid_D]
  exact (torusEuclidean_leaf_props hr t).2.2.1

/-- The Pappus solid `torusEuclideanPappusSolid hr hRr` equals `solidTorus .euclidean R r`. -/
theorem solid_torusEuclideanPappusSolid {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    (torusEuclideanPappusSolid hr hRr).solid = solidTorus .euclidean R r := by
  rw [EuclideanPappusSolid.solid_def]
  have hR : 0 < R := lt_trans hr hRr
  refine Subset.antisymm ?_ ?_
  · rintro q hq; rw [mem_iUnion₂] at hq; rcases hq with ⟨t, _, x, hx, rfl⟩
    refine ⟨torusEuclideanCurve R t, ⟨rfl, cosX_euclidean R ▸ rfl, ?_⟩, ?_⟩
    · rw [sinX_euclidean]
      change (R * Real.cos (t / R)) ^ 2 + (R * Real.sin (t / R)) ^ 2 = R ^ 2
      linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (t / R)
    · rw [EuclideanPappusSolid.leafParam_def, torusEuclideanPappusSolid_c,
        torusEuclideanPappusSolid_F]
      rw [torusEuclideanPappusSolid_D] at hx
      exact ((torusEuclidean_leaf_props hr t).2.2.1.subset ⟨x, hx, rfl⟩).1
  · intro q hq; rw [mem_solidTorus_euclidean_iff hR.le hr.le] at hq
    set ρ := Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2)
    obtain ⟨θ, hθ, hcos, hsin⟩ := exists_polar_xy (q.val 0) (q.val 1)
    set t := R * θ
    refine mem_iUnion₂.mpr ⟨t, ?_, ![ρ - R, q.val 2],
      by simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hq, ModelSpace.ext ?_⟩
    · rw [torusEuclideanPappusSolid_a, torusEuclideanPappusSolid_b]
      exact ⟨mul_nonneg hR.le hθ.1, by nlinarith [hθ.2]⟩
    · rw [EuclideanPappusSolid.leafParam_def, torusEuclideanPappusSolid_c,
        torusEuclideanPappusSolid_F, val_eucLeafParam_torus]
      have htR : t / R = θ := mul_div_cancel_left₀ θ hR.ne'
      ext i; fin_cases i
      · change (R + (ρ - R)) * Real.cos (t / R) = q.val 0
        rw [htR, show (R + (ρ - R)) * Real.cos θ = ρ * Real.cos θ by ring,
          show ρ = Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) from rfl, hcos]
      · change (R + (ρ - R)) * Real.sin (t / R) = q.val 1
        rw [htR, show (R + (ρ - R)) * Real.sin θ = ρ * Real.sin θ by ring,
          show ρ = Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2) from rfl, hsin]
      · rfl
      · exact q.last_val_euclidean.symm

/-- **Euclidean Solid Torus Volume (Subsection 5.4.1)**: for $0 < r < R$,
$\mathrm{Vol}(\text{solid torus in } \mathbb{E}^3) = 2\pi^2 R r^2$. -/
theorem manifoldTotalMass_solidTorus_euclidean {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    manifoldTotalMass .euclidean 3 (solidTorus .euclidean R r) 1 = 2 * Real.pi ^ 2 * R * r ^ 2 := by
  let P := torusEuclideanPappusSolid hr hRr
  have hp := P.totalMass_solid_eq_intervalIntegral
  rw [solid_torusEuclideanPappusSolid hr hRr] at hp
  have hconst : ∀ t ∈ uIcc P.a P.b,
      manifoldCenteredMass .euclidean 2 (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t =
        Real.pi * r ^ 2 := fun t ht ↦ by
    have ht_cc : t ∈ Icc P.a P.b := Set.uIcc_of_le P.hab ▸ ht
    have hmc : manifoldCenteredMass .euclidean 2 (P.leaf t) P.ρ (P.rho_nonneg_leaf t) =
        Real.pi * r ^ 2 := by
      have hlp : P.leafParam t = eucLeafParam (torusEuclideanCurve R t) (torusEuclideanFrame R t) :=
        funext fun x ↦ by
          rw [P.leafParam_def, torusEuclideanPappusSolid_c, torusEuclideanPappusSolid_F]
      refine manifoldCenteredMass_eq_of_integralVec_nonneg _ (c := torusEuclideanCurve R t)
        (by positivity) ?_
      rw [P.leaf_of_mem_Icc ht_cc, hlp, torusEuclideanPappusSolid_rho, torusEuclideanPappusSolid_D]
      exact (torusEuclidean_leaf_props hr t).2.2.2
    have hcs : P.cosSlant t = 1 := by
      rw [EuclideanPappusSolid.cosSlant_def, EuclideanPappusSolid.tVec_def,
        EuclideanPappusSolid.nVec_def]
      exact torusEuclidean_inner_t_n R t
    rw [hmc, hcs, mul_one]
  change manifoldTotalMass .euclidean (2 + 1) (solidTorus .euclidean R r) P.ρ = _
  rw [hp, intervalIntegral.integral_congr hconst, intervalIntegral.integral_const,
    torusEuclideanPappusSolid_a, torusEuclideanPappusSolid_b, sub_zero, smul_eq_mul]
  ring

end Papers.arxiv_2412_03080
