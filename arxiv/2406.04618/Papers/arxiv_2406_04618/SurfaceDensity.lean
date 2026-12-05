module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Thompson, "Density estimates and the
   fractional Sobolev inequality for sets of zero $s$-mean curvature", arXiv:2406.04618v2,
   https://arxiv.org/abs/2406.04618, DOI: https://doi.org/10.1007/s00526-025-03137-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.FractionalPerimeter.ExtensionMonotonicity
public import PaperLib.Geometry.FractionalPerimeter.ExtensionTrace
public import Papers.arxiv_2406_04618.HalfSpaceEnergy
public import Papers.arxiv_2406_04618.Interpolation
public import Papers.arxiv_2406_04618.SobolevInequality

import PaperLib.Geometry.FractionalPerimeter.HalfSpace
import PaperLib.Geometry.FractionalPerimeter.HalfSpaceStationary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Papers.arxiv_2406_04618.SobolevCounterexample
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Lower Surface Density Estimates and the Fractional Sobolev Inequality

This module completes the formalization of Sections 4, 5, and 1 of Thompson (`arXiv:2406.04618v2`)
under standard Lean axioms:

1. **Extension--trace and blow-up propositions**: Euclidean-space statements for the
   Caffarelli--Roquejoffre--Savin extension--trace inequality on `B_{2R}(x)` (both sharp `s⁻¹`
   and literal `s⁻²` forms) and the blow-up limit `lim_{R → 0⁺} Φ_{E₀, x}(R) = Φ_{ℝ^n_+, 0}(1) ≥
   C s / (1 - s)` at reduced boundary points. Proposition 4.1 (monotonicity of `Φ_{E₀, x}` from
   the unrefereed preprint `arXiv:2402.04076`, Theorem 3.4) is passed directly as the explicit
   hypothesis `MeasureTheory.FractionalStationaryMonotonicityHypothesis`.
2. **Main surface density theorem**: explicit construction of `surfaceDensityConst n s > 0` (with
   two-sided uniform positive bounds as `s → 1⁻`), the unconditional density estimate from
   monotonicity of `Φ_{E₀, x}`, the fractional-stationary surface density estimate
   `Per(E₀, B_R(x)) ≥ C(n, s) R^{n - 1}` via epsilon-absorption and dilation rescaling, and its
   uniform version for `s ∈ [s₀, 1)`.
3. **Fractional Sobolev inequality on reduced boundaries**: deduction of the `L^{p^*}`--`W^{α, p}`
   Sobolev inequality on `∂* E₀` for `s`-stationary sets of locally finite perimeter with two
   independent fractional exponents `s, α ∈ (0, 1)` and a set-independent constant `C(n, s, α, p)
   > 0`, together with a sharpness counterexample showing that no constant independent of
   `p ∈ [1, n / α)` exists across `s`-stationary sets.
4. **Half-space stationarity, sharpness counterexamples, and joint intended-domain non-vacuity**:
   stationarity of the upper half-space, counterexamples to omitting `x ∈ ∂* E₀` in Theorem 1.1
   and to centering `B_{2R}` at the origin in Proposition 4.2, plus a joint two-parameter witness
   (`s = 1 / 2 ≠ α = 1 / 3`) on the flat upper half-space.

## Main declarations

* `Papers.arxiv_2406_04618.exists_csPhi_le_fractionalPerimeter_ball_two_mul`,
  `Papers.arxiv_2406_04618.exists_csPhi_le_sq_inv_fractionalPerimeter_ball_two_mul`
* `Papers.arxiv_2406_04618.tendsto_csPhi_nhdsGT_zero_eq_csHalfSpacePhiConst_and_ge`
* `Papers.arxiv_2406_04618.surfaceDensityConst`,
  `Papers.arxiv_2406_04618.surfaceDensityConst_def`,
  `Papers.arxiv_2406_04618.surfaceDensityConst_pos`,
  `Papers.arxiv_2406_04618.exists_surfaceDensityConst_bounds_near_one`
* `Papers.arxiv_2406_04618.perimeter_ball_ge_of_monotoneOn_csPhi`,
  `Papers.arxiv_2406_04618.perimeter_ball_ge_of_isFractionalStationary`,
  `Papers.arxiv_2406_04618.perimeter_ball_origin_ge_of_isFractionalStationary`,
  `Papers.arxiv_2406_04618.exists_perimeter_ball_ge_uniform_of_isFractionalStationary`
* Fractional Sobolev inequality on `∂* E₀`:
  `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary`,
  `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary_smooth`,
  `not_exists_fractionalSobolev_const_independent_of_p_stationary`
* `Papers.arxiv_2406_04618.isFractionalStationary_upperHalfSpace`
* `Papers.arxiv_2406_04618.perimeter_ball_origin_shifted_halfSpace_eq_zero`,
  `Papers.arxiv_2406_04618.not_exists_csPhi_le_origin_ball_fractionalPerimeter`
* `Papers.arxiv_2406_04618.upperHalfSpace_joint_nonvacuity`

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`):
  * Section 1, Theorem 1.1 (`\thlabel{jG1dQXin}`, lines 201--205; proof Section 5, lines 558--574):
    `Papers.arxiv_2406_04618.surfaceDensityConst`,
    `Papers.arxiv_2406_04618.surfaceDensityConst_pos`,
    `Papers.arxiv_2406_04618.exists_surfaceDensityConst_bounds_near_one`,
    `Papers.arxiv_2406_04618.perimeter_ball_ge_of_monotoneOn_csPhi`,
    `Papers.arxiv_2406_04618.perimeter_ball_ge_of_isFractionalStationary`,
    `Papers.arxiv_2406_04618.perimeter_ball_origin_ge_of_isFractionalStationary`,
    `Papers.arxiv_2406_04618.exists_perimeter_ball_ge_uniform_of_isFractionalStationary`.
  * Section 1, Corollary 1.2 (lines 234--238):
    `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary`,
    `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary_smooth`,
    `not_exists_fractionalSobolev_const_independent_of_p_stationary`.
  * Section 4, Proposition 4.1 (`\thlabel{uUBAsC54}`, lines 371--373): external unrefereed
    preprint input (`arXiv:2402.04076`, Theorem 3.4), represented directly as the hypothesis
    `MeasureTheory.FractionalStationaryMonotonicityHypothesis`.
  * Section 4, Proposition 4.2 (`\thlabel{Qu1H6WRf}`, lines 377--381):
    `Papers.arxiv_2406_04618.exists_csPhi_le_fractionalPerimeter_ball_two_mul`,
    `Papers.arxiv_2406_04618.exists_csPhi_le_sq_inv_fractionalPerimeter_ball_two_mul`,
    `Papers.arxiv_2406_04618.not_exists_csPhi_le_origin_ball_fractionalPerimeter`.
  * Section 4, Proposition 4.3 (`\thlabel{GeFXLo81}`, lines 429--437):
    `Papers.arxiv_2406_04618.tendsto_csPhi_nhdsGT_zero_eq_csHalfSpacePhiConst_and_ge`.
-/

public section

namespace MeasureTheory

/-- Monotonicity hypothesis for the normalized Caffarelli--Roquejoffre--Savin extension energy
`R ↦ Φ_{E₀, x}(R)` along globally `s`-stationary sets (`arXiv:2402.04076`, Theorem 3.4). -/
def FractionalStationaryMonotonicityHypothesis : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    ∀ {s : ℝ}, 0 < s → s < 1 →
    ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
      IsFractionalStationary s E₀ →
      ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
        MonotoneOn (csPhi s E₀ x) (Set.Ioi 0)

/-- Characterization of `MeasureTheory.FractionalStationaryMonotonicityHypothesis`. -/
theorem fractionalStationaryMonotonicityHypothesis_iff :
    FractionalStationaryMonotonicityHypothesis ↔
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {s : ℝ}, 0 < s → s < 1 →
        ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
          IsFractionalStationary s E₀ →
          ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
            MonotoneOn (csPhi s E₀ x) (Set.Ioi 0) :=
  Iff.rfl

end MeasureTheory

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open PaperLib PaperLib.MeasureTheory PaperLib.Geometry.FractionalPerimeter
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Extension--trace and blow-up limit on `ℝ^n` -/

section ExtensionResults

/-- **Extension--trace inequality on `ℝ^n` (sharp `s⁻¹` form)**: for every dimension `n ≥ 1`,
there exists `C > 0` depending only on `n` such that for all `s ∈ (0, 1)`, every set
`E₀ ⊆ EuclideanSpace ℝ (Fin n)` of locally finite perimeter, every `x ∈ ∂* E₀`, and every
`R > 0`, `Φ_{E₀, x}(R) ≤ C s⁻¹ R^{s - n} Per_s(E₀, B_{2R}(x))`. -/
theorem exists_csPhi_le_fractionalPerimeter_ball_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
        TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
      ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
      ∀ {R : ℝ}, 0 < R →
        csPhi s E₀ x R ≤
          ENNReal.ofReal (C * s⁻¹ * R ^ (s - (n : ℝ))) *
            fractionalPerimeter s E₀ (ball x (2 * R)) := by
  obtain ⟨C, hC_pos, hC⟩ := caffarelli_roquejoffre_savin_extension_trace hn
  exact ⟨C, hC_pos, fun {s} hs0 hs1 {E₀} hper _ hx {R} hR ↦ hC hs0 hs1 hper hx hR⟩

/-- **Extension--trace inequality on `ℝ^n` (`s⁻²` form)**: corollary of
`exists_csPhi_le_fractionalPerimeter_ball_two_mul` using `s⁻¹ ≤ s⁻²` for `s ∈ (0, 1)`, giving
`Φ_{E₀, x}(R) ≤ C s⁻² R^{s - n} Per_s(E₀, B_{2R}(x))`. -/
theorem exists_csPhi_le_sq_inv_fractionalPerimeter_ball_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
        TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
      ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
      ∀ {R : ℝ}, 0 < R →
        csPhi s E₀ x R ≤
          ENNReal.ofReal (C * (s ^ 2)⁻¹ * R ^ (s - (n : ℝ))) *
            fractionalPerimeter s E₀ (ball x (2 * R)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_csPhi_le_fractionalPerimeter_ball_two_mul hn
  refine ⟨C, hC_pos, fun {s} hs0 hs1 {E₀} hper x hx {R} hR ↦ (hC hs0 hs1 hper x hx hR).trans ?_⟩
  have hs_inv : s⁻¹ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs0) (by nlinarith)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_inv hC_pos.le)
      (Real.rpow_nonneg hR.le _))) _

/-- **Reduced-boundary blow-up limit and `s / (1 - s)` lower bound on `ℝ^n`**: for every `n ≥ 1`,
there exists `C > 0` depending only on `n` such that for all `s ∈ (0, 1)`, every set
`E₀ ⊆ EuclideanSpace ℝ (Fin n)` of locally finite perimeter, and every `x ∈ ∂* E₀`,
`lim_{R → 0⁺} Φ_{E₀, x}(R) = Φ_{ℝ^n_+, 0}(1) > 0` and `C s / (1 - s) ≤ Φ_{ℝ^n_+, 0}(1)`. -/
theorem tendsto_csPhi_nhdsGT_zero_eq_csHalfSpacePhiConst_and_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
        TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
      ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
        Tendsto (csPhi s E₀ x) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (csHalfSpacePhiConst n s))) ∧
          0 < csHalfSpacePhiConst n s ∧
          ENNReal.ofReal (C * s / (1 - s)) ≤ ENNReal.ofReal (csHalfSpacePhiConst n s) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_csHalfSpacePhiConst_ge hn
  refine ⟨C, hC_pos, fun {s} hs0 hs1 {E₀} hper x hx ↦ ?_⟩
  let ν : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have htend := caffarelli_roquejoffre_savin_blowup_phi_limit hs0 hs1 hper x hx hν
  rw [csPhi_halfSpace_eq hν hs0 hs1 zero_lt_one, finrank_euclideanSpace_fin] at htend
  exact ⟨htend, csHalfSpacePhiConst_pos hn hs0 hs1, ENNReal.ofReal_le_ofReal (hC s ⟨hs0, hs1⟩)⟩

end ExtensionResults

/-! ### 2. Lower surface density constant and main density theorem -/

section SurfaceDensity

/-- Explicit lower surface density constant `C(n, s)` depending only on the ambient dimension `n`
and fractional exponent `s`, constructed via epsilon-absorption and dilation rescaling. -/
def surfaceDensityConst (n : ℕ) (s : ℝ) : ℝ :=
  let c₁ := Classical.choose (exists_csHalfSpacePhiConst_ge (Nat.le_max_right n 1))
  let c₂ := Classical.choose (caffarelli_roquejoffre_savin_extension_trace (Nat.le_max_right n 1))
  let c₃ := Classical.choose
    (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n)))
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let ε := (1 / 2) * min (c₁ * s ^ 3 / (c₂ * c₃ * (2 : ℝ) ^ n * (1 - s))) ((3 : ℝ) ^ (-s))
  (c₁ * s ^ 3 / (2 * c₂ * c₃ * ωₙ ^ (1 - s) * (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s))) ^ (1 / s)

/-- Unfolding definition of `surfaceDensityConst`. -/
theorem surfaceDensityConst_def (n : ℕ) (s : ℝ) :
    surfaceDensityConst n s =
      let c₁ := Classical.choose (exists_csHalfSpacePhiConst_ge (Nat.le_max_right n 1))
      let c₂ := Classical.choose
        (caffarelli_roquejoffre_savin_extension_trace (Nat.le_max_right n 1))
      let c₃ := Classical.choose
        (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n)))
      let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      let ε := (1 / 2) * min (c₁ * s ^ 3 / (c₂ * c₃ * (2 : ℝ) ^ n * (1 - s))) ((3 : ℝ) ^ (-s))
      (c₁ * s ^ 3 /
        (2 * c₂ * c₃ * ωₙ ^ (1 - s) * (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s))) ^ (1 / s) := by
  rfl

private theorem choose_phiLower_eq {n : ℕ} (hn : 1 ≤ n) :
    Classical.choose (exists_csHalfSpacePhiConst_ge (Nat.le_max_right n 1)) =
      Classical.choose (exists_csHalfSpacePhiConst_ge hn) :=
  congr_arg (a₁ := ⟨max n 1, Nat.le_max_right n 1⟩) (a₂ := ⟨n, hn⟩)
    (fun m : {k : ℕ // 1 ≤ k} ↦ Classical.choose (exists_csHalfSpacePhiConst_ge m.2))
    (Subtype.ext (Nat.max_eq_left hn))

private theorem choose_extTrace_eq {n : ℕ} (hn : 1 ≤ n) :
    Classical.choose (caffarelli_roquejoffre_savin_extension_trace (Nat.le_max_right n 1)) =
      Classical.choose (caffarelli_roquejoffre_savin_extension_trace hn) :=
  congr_arg (a₁ := ⟨max n 1, Nat.le_max_right n 1⟩) (a₂ := ⟨n, hn⟩)
    (fun m : {k : ℕ // 1 ≤ k} ↦ Classical.choose (caffarelli_roquejoffre_savin_extension_trace m.2))
    (Subtype.ext (Nat.max_eq_left hn))

private theorem unitBall_volumeReal_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Strict positivity of `surfaceDensityConst n s` for `n ≥ 1` and `s ∈ (0, 1)`. -/
theorem surfaceDensityConst_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < surfaceDensityConst n s := by
  rw [surfaceDensityConst_def, choose_phiLower_eq hn, choose_extTrace_eq hn]
  dsimp only
  have hc₁ : 0 < Classical.choose (exists_csHalfSpacePhiConst_ge hn) :=
    (Classical.choose_spec (exists_csHalfSpacePhiConst_ge hn)).1
  have hc₂ : 0 < Classical.choose (caffarelli_roquejoffre_savin_extension_trace hn) :=
    (Classical.choose_spec (caffarelli_roquejoffre_savin_extension_trace hn)).1
  have hc₃ : 0 < Classical.choose
      (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n))) :=
    (Classical.choose_spec
      (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n)))).1
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := unitBall_volumeReal_pos n
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  set ε := (1 / 2) * min
    (Classical.choose (exists_csHalfSpacePhiConst_ge hn) * s ^ 3 /
      (Classical.choose (caffarelli_roquejoffre_savin_extension_trace hn) *
        Classical.choose
          (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n))) *
        (2 : ℝ) ^ n * (1 - s)))
    ((3 : ℝ) ^ (-s))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact mul_pos (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
  have hωp : 0 < (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 - s) :=
    Real.rpow_pos_of_pos hω _
  have hδp : 0 < (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s) :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hε _)) _
  exact Real.rpow_pos_of_pos (by positivity) _

/-- **Uniform positive lower and upper bounds near `s = 1`**: for every `n ≥ 1` and `s₀ ∈ (0, 1)`,
there exist `c₁ > 0` and `c₂` such that `c₁ ≤ surfaceDensityConst n s ≤ c₂` for all `s ∈ [s₀, 1)`,
showing that `surfaceDensityConst n s` remains both bounded away from `0` and bounded above as
`s → 1⁻`. -/
theorem exists_surfaceDensityConst_bounds_near_one {n : ℕ} (hn : 1 ≤ n)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧
      ∀ s ∈ Ico s₀ 1, c₁ ≤ surfaceDensityConst n s ∧ surfaceDensityConst n s ≤ c₂ := by
  simp_rw [surfaceDensityConst_def, choose_phiLower_eq hn, choose_extTrace_eq hn]
  generalize ha₁_eq : Classical.choose (exists_csHalfSpacePhiConst_ge hn) = a₁
  generalize ha₂_eq : Classical.choose (caffarelli_roquejoffre_savin_extension_trace hn) = a₂
  generalize ha₃_eq : Classical.choose
    (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n))) = a₃
  set ωₙ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have ha₁ : 0 < a₁ := ha₁_eq ▸ (Classical.choose_spec (exists_csHalfSpacePhiConst_ge hn)).1
  have ha₂ : 0 < a₂ :=
    ha₂_eq ▸ (Classical.choose_spec (caffarelli_roquejoffre_savin_extension_trace hn)).1
  have ha₃ : 0 < a₃ := ha₃_eq ▸ (Classical.choose_spec
    (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n)))).1
  have hω : 0 < ωₙ := unitBall_volumeReal_pos n
  have hs₀_pos : 0 < s₀ := hs₀.1
  let ε₀ : ℝ := (1 / 2) * min (a₁ * s₀ ^ 3 / (a₂ * a₃ * (2 : ℝ) ^ n)) ((3 : ℝ) ^ (-1 : ℝ))
  have hε₀_pos : 0 < ε₀ :=
    mul_pos (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
  have h3_neg1_le1 : (3 : ℝ) ^ (-1 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : (-1 : ℝ) ≤ 0)
  have hε₀_le1 : ε₀ ≤ 1 := by
    have hle : ε₀ ≤ (1 / 2) * 1 :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h3_neg1_le1) (by norm_num)
    linarith
  let M_pow : ℝ := ε₀ ^ (-1 / s₀)
  have hM_ge1 : 1 ≤ M_pow := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε₀_pos hε₀_le1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs₀_pos.le)
  have hM_pos : 0 < M_pow := zero_lt_one.trans_le hM_ge1
  let ω_lo : ℝ := min 1 ωₙ
  let ω_hi : ℝ := max 1 ωₙ
  have hω_lo_pos : 0 < ω_lo := lt_min zero_lt_one hω
  have hω_hi_pos : 0 < ω_hi := lt_of_lt_of_le zero_lt_one (le_max_left 1 ωₙ)
  let A_lo : ℝ := a₁ * s₀ ^ 3 / (2 * a₂ * a₃ * ω_hi * (4 * M_pow) ^ n)
  let A_hi : ℝ := a₁ / (2 * a₂ * a₃ * ω_lo)
  have hA_lo_pos : 0 < A_lo := by positivity
  have hA_hi_pos : 0 < A_hi := by positivity
  let B_lo : ℝ := min 1 A_lo
  let B_hi : ℝ := max 1 A_hi
  have hB_lo_pos : 0 < B_lo := lt_min zero_lt_one hA_lo_pos
  have hB_lo_le1 : B_lo ≤ 1 := min_le_left _ _
  have hB_hi_ge1 : 1 ≤ B_hi := le_max_left _ _
  refine ⟨B_lo ^ (1 / s₀), B_hi ^ (1 / s₀), Real.rpow_pos_of_pos hB_lo_pos _, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hs₀_pos.trans_le hs.1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have h1s_le1 : 1 - s ≤ 1 := by linarith
  have hns_nn : 0 ≤ (n : ℝ) - s := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hs.2]
  have hns_le : (n : ℝ) - s ≤ (n : ℝ) := by linarith
  generalize hε_eq :
    (1 / 2) * min (a₁ * s ^ 3 / (a₂ * a₃ * (2 : ℝ) ^ n * (1 - s))) ((3 : ℝ) ^ (-s)) = ε
  have hε_pos : 0 < ε := hε_eq ▸
    mul_pos (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
  have h3s_le1 : (3 : ℝ) ^ (-s) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : -s ≤ 0)
  have hε_le1 : ε ≤ 1 := by
    have hle : ε ≤ (1 / 2) * 1 := hε_eq ▸
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h3s_le1) (by norm_num)
    linarith
  have hε₀_le_ε : ε₀ ≤ ε := by
    rw [← hε_eq]
    refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (by norm_num)
    · have hnum : a₁ * s₀ ^ 3 ≤ a₁ * s ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hs.1 3) ha₁.le
      have hden : a₂ * a₃ * (2 : ℝ) ^ n * (1 - s) ≤ a₂ * a₃ * (2 : ℝ) ^ n :=
        mul_le_of_le_one_right (by positivity) h1s_le1
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
        (div_le_div_of_nonneg_right hnum (by positivity))
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
  have hexp_ord : -1 / s₀ ≤ -1 / s := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le hs₀_pos hs.1
  have hε_inv_ge1 : 1 ≤ ε ^ (-1 / s) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs_pos.le)
  have hε_inv_le : ε ^ (-1 / s) ≤ M_pow := by
    have hneg : -1 / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hs_pos.le
    calc ε ^ (-1 / s) ≤ ε₀ ^ (-1 / s) :=
          Real.rpow_le_rpow_of_nonpos hε₀_pos hε₀_le_ε hneg
      _ ≤ ε₀ ^ (-1 / s₀) := Real.rpow_le_rpow_of_exponent_ge hε₀_pos hε₀_le1 hexp_ord
  have h4δ_ge1 : 1 ≤ (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s) := by
    have h4ge1 : (1 : ℝ) ≤ 4 * ε ^ (-1 / s) := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_le h4ge1 hns_nn
  have h4δ_le : (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s) ≤ (4 * M_pow) ^ n := by
    have h4M_ge1 : (1 : ℝ) ≤ 4 * M_pow := by linarith
    calc (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s)
        ≤ (4 * M_pow) ^ ((n : ℝ) - s) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hns_nn
      _ ≤ (4 * M_pow) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le h4M_ge1 hns_le
      _ = (4 * M_pow) ^ n := Real.rpow_natCast _ _
  have hω_bounds : ω_lo ≤ ωₙ ^ (1 - s) ∧ ωₙ ^ (1 - s) ≤ ω_hi := by
    rcases le_total ωₙ 1 with hle | hge
    · constructor
      · calc ω_lo ≤ ωₙ := min_le_right _ _
          _ = ωₙ ^ (1 : ℝ) := (Real.rpow_one ωₙ).symm
          _ ≤ ωₙ ^ (1 - s) := Real.rpow_le_rpow_of_exponent_ge hω hle h1s_le1
      · calc ωₙ ^ (1 - s) ≤ ωₙ ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hω hle h1s_pos.le
          _ = 1 := Real.rpow_zero ωₙ
          _ ≤ ω_hi := le_max_left _ _
    · constructor
      · calc ω_lo ≤ 1 := min_le_left _ _
          _ = ωₙ ^ (0 : ℝ) := (Real.rpow_zero ωₙ).symm
          _ ≤ ωₙ ^ (1 - s) := Real.rpow_le_rpow_of_exponent_le hge h1s_pos.le
      · calc ωₙ ^ (1 - s) ≤ ωₙ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge h1s_le1
          _ = ωₙ := Real.rpow_one ωₙ
          _ ≤ ω_hi := le_max_right _ _
  set A : ℝ := a₁ * s ^ 3 / (2 * a₂ * a₃ * ωₙ ^ (1 - s) * (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s))
  have hA_ge : A_lo ≤ A := by
    have hden_le :
        2 * a₂ * a₃ * ωₙ ^ (1 - s) * (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s) ≤
          2 * a₂ * a₃ * ω_hi * (4 * M_pow) ^ n := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hω_bounds.2 (by positivity)) h4δ_le
        (by positivity) (by positivity)
    have hnum_ge : a₁ * s₀ ^ 3 ≤ a₁ * s ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hs.1 3) ha₁.le
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
      (div_le_div_of_nonneg_right hnum_ge (by positivity))
  have hA_le : A ≤ A_hi := by
    have hden_ge :
        2 * a₂ * a₃ * ω_lo ≤
          2 * a₂ * a₃ * ωₙ ^ (1 - s) * (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s) := by
      calc 2 * a₂ * a₃ * ω_lo = 2 * a₂ * a₃ * ω_lo * 1 := by ring
        _ ≤ 2 * a₂ * a₃ * ωₙ ^ (1 - s) * (4 * ε ^ (-1 / s)) ^ ((n : ℝ) - s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hω_bounds.1 (by positivity)) h4δ_ge1
            zero_le_one (by positivity)
    have hnum_le : a₁ * s ^ 3 ≤ a₁ := by
      have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs_pos.le hs.2.le
      linarith [mul_le_of_le_one_right ha₁.le hs3]
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left ha₁.le (by positivity) hden_ge)
  have hinv_s_le : 1 / s ≤ 1 / s₀ := one_div_le_one_div_of_le hs₀_pos hs.1
  constructor
  · calc B_lo ^ (1 / s₀) ≤ B_lo ^ (1 / s) :=
          Real.rpow_le_rpow_of_exponent_ge hB_lo_pos hB_lo_le1 hinv_s_le
      _ ≤ A ^ (1 / s) :=
          Real.rpow_le_rpow hB_lo_pos.le ((min_le_right _ _).trans hA_ge) (by positivity)
  · calc A ^ (1 / s) ≤ B_hi ^ (1 / s) :=
          Real.rpow_le_rpow (hA_lo_pos.le.trans hA_ge) (hA_le.trans (le_max_right _ _))
            (by positivity)
      _ ≤ B_hi ^ (1 / s₀) := Real.rpow_le_rpow_of_exponent_le hB_hi_ge1 hinv_s_le

/-- **Unconditional lower surface density bound from monotonicity of `Φ_{E₀, x}`**: for `n ≥ 1`,
`s ∈ (0, 1)`, any set `E₀ ⊆ EuclideanSpace ℝ (Fin n)` of locally finite perimeter, any `x ∈ ∂* E₀`,
and any `R > 0`, if `r ↦ Φ_{E₀, x}(r)` is monotone nondecreasing on `(0, ∞)`, then
`surfaceDensityConst n s * R ^ (n - 1) ≤ Per(E₀, B_R(x))`. -/
theorem perimeter_ball_ge_of_monotoneOn_csPhi {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hper : TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.reducedBoundary volume ⊤ E₀)
    (hmono : MonotoneOn (csPhi s E₀ x) (Ioi 0))
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (surfaceDensityConst n s * R ^ (n - 1)) ≤
      TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ := by
  rcases eq_or_ne (TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  rw [surfaceDensityConst_def, choose_phiLower_eq hn, choose_extTrace_eq hn]
  dsimp only
  have hc₁_spec := Classical.choose_spec (exists_csHalfSpacePhiConst_ge hn)
  have hc₂_spec := Classical.choose_spec (caffarelli_roquejoffre_savin_extension_trace hn)
  have hc₃_spec := Classical.choose_spec
    (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n)))
  generalize hc₁_eq : Classical.choose (exists_csHalfSpacePhiConst_ge hn) = c₁ at hc₁_spec ⊢
  generalize hc₂_eq : Classical.choose (caffarelli_roquejoffre_savin_extension_trace hn) = c₂
    at hc₂_spec ⊢
  generalize hc₃_eq : Classical.choose
    (fractionalPerimeter_ball_center_le_interpolation (E := EuclideanSpace ℝ (Fin n))) = c₃
    at hc₃_spec ⊢
  set ωₙ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hc₁_pos : 0 < c₁ := hc₁_spec.1
  have hc₂_pos : 0 < c₂ := hc₂_spec.1
  have hc₃_pos : 0 < c₃ := hc₃_spec.1
  have hω_pos : 0 < ωₙ := unitBall_volumeReal_pos n
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  generalize hε_eq :
    (1 / 2) * min (c₁ * s ^ 3 / (c₂ * c₃ * (2 : ℝ) ^ n * (1 - s))) ((3 : ℝ) ^ (-s)) = ε
  have h3_pos : 0 < (3 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  have hε_pos : 0 < ε := hε_eq ▸ mul_pos (by norm_num) (lt_min (by positivity) h3_pos)
  have hε_lt3 : ε < (3 : ℝ) ^ (-s) := by
    have hle : ε ≤ (1 / 2) * (3 : ℝ) ^ (-s) :=
      hε_eq ▸ mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  set δ : ℝ := 4 * ε ^ (-1 / s)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hε_pos _)
  set r : ℝ := R / δ
  have hr_pos : 0 < r := div_pos hR hδ_pos
  have hball_eq : 2 * ε ^ (-1 / s) * (2 * r) = R := by
    dsimp only [r, δ]; field_simp [(Real.rpow_pos_of_pos hε_pos (-1 / s)).ne']; ring
  -- Step 1: Lower bound `c₁ * s / (1 - s) ≤ csPhi s E₀ x r` from blow-up + monotonicity.
  let ν : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hlow_phi : ENNReal.ofReal (c₁ * s / (1 - s)) ≤ csPhi s E₀ x r := by
    calc ENNReal.ofReal (c₁ * s / (1 - s))
        ≤ ENNReal.ofReal (csHalfSpacePhiConst n s) :=
          ENNReal.ofReal_le_ofReal (hc₁_spec.2 s ⟨hs0, hs1⟩)
      _ = csPhi s {y : EuclideanSpace ℝ (Fin n) | 0 < ⟪y, ν⟫_ℝ} 0 1 := by
          rw [csPhi_halfSpace_eq hν hs0 hs1 zero_lt_one, finrank_euclideanSpace_fin]
      _ ≤ csPhi s E₀ x r := csPhi_halfSpace_le_of_monotoneOn hs0 hs1 hper hx hmono hν hr_pos
  -- Step 2: Extension--trace bound on `ball x (2 * r)`.
  have htrace : csPhi s E₀ x r ≤
      ENNReal.ofReal (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
        fractionalPerimeter s E₀ (ball x (2 * r)) :=
    hc₂_spec.2 hs0 hs1 hper hx hr_pos
  -- Step 3: Interpolation bound on `ball x (2 * r)` with `2 * ε ^ (-1 / s) * (2 * r) = R`.
  have hvol_le :
      (min (volume (E₀ ∩ ball x R)) (volume (ball x R \ E₀))) ^ (1 - s) ≤
        ENNReal.ofReal (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) := by
    have hball_vol : volume (ball x R) = ENNReal.ofReal (R ^ n * ωₙ) := by
      rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
        show volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ωₙ from
          (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
        ← ENNReal.ofReal_mul (pow_nonneg hR.le n)]
    have hmin_le : min (volume (E₀ ∩ ball x R)) (volume (ball x R \ E₀)) ≤
        ENNReal.ofReal (R ^ n * ωₙ) :=
      (min_le_left _ _).trans ((measure_mono inter_subset_right).trans_eq hball_vol)
    calc (min (volume (E₀ ∩ ball x R)) (volume (ball x R \ E₀))) ^ (1 - s)
        ≤ (ENNReal.ofReal (R ^ n * ωₙ)) ^ (1 - s) := ENNReal.rpow_le_rpow hmin_le h1s.le
      _ = ENNReal.ofReal ((R ^ n * ωₙ) ^ (1 - s)) :=
          ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hR n) hω_pos)
      _ = ENNReal.ofReal (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) := by
          rw [Real.mul_rpow (pow_nonneg hR.le n) hω_pos.le,
            ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le]
  have hinterp : fractionalPerimeter s E₀ (ball x (2 * r)) ≤
      ENNReal.ofReal (c₃ / s) *
        (ENNReal.ofReal (1 / (1 - s)) *
            ENNReal.ofReal (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) *
            (TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀) ^ s +
          ENNReal.ofReal (ε * (2 * r) ^ ((n : ℝ) - s))) := by
    have h3 := hc₃_spec.2 s ⟨hs0, hs1⟩ x (2 * r) (by positivity) E₀ hper ε ⟨hε_pos, hε_lt3⟩
    rw [finrank_euclideanSpace_fin, hball_eq] at h3
    exact h3.trans (mul_le_mul_right
      (add_le_add_left (mul_le_mul_left (mul_le_mul_right hvol_le _) _) _) _)
  -- Combine Steps 1--3 and pass to `ℝ` via `.toReal`.
  set P : ℝ := (TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀).toReal
  have hP_nn : 0 ≤ P := ENNReal.toReal_nonneg
  have hcomb : ENNReal.ofReal (c₁ * s / (1 - s)) ≤
      ENNReal.ofReal
        ((c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
          ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s +
            ε * (2 * r) ^ ((n : ℝ) - s)))) := by
    have h1 := hlow_phi.trans (htrace.trans (mul_le_mul_right hinterp _))
    have heq :
        ENNReal.ofReal (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
          (ENNReal.ofReal (c₃ / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                ENNReal.ofReal (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) *
                (TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀) ^ s +
              ENNReal.ofReal (ε * (2 * r) ^ ((n : ℝ) - s)))) =
        ENNReal.ofReal
          ((c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
            ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s +
              ε * (2 * r) ^ ((n : ℝ) - s)))) := by
      have hP_eq : TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ = ENNReal.ofReal P :=
        (ENNReal.ofReal_toReal hfin).symm
      rw [hP_eq, ENNReal.ofReal_rpow_of_nonneg hP_nn hs0.le,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    rwa [heq] at h1
  have hreal_ineq : c₁ * s / (1 - s) ≤
      (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
        ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s +
          ε * (2 * r) ^ ((n : ℝ) - s))) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  -- Step 4: Absorb the error term by `(1 / 2) * (c₁ * s / (1 - s))`.
  have herr_le :
      (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) * ((c₃ / s) * (ε * (2 * r) ^ ((n : ℝ) - s))) ≤
        (1 / 2) * (c₁ * s / (1 - s)) := by
    have h2r_ns : (2 * r) ^ ((n : ℝ) - s) = (2 : ℝ) ^ ((n : ℝ) - s) * r ^ ((n : ℝ) - s) :=
      Real.mul_rpow zero_le_two hr_pos.le
    have hr_cancel : r ^ (s - (n : ℝ)) * r ^ ((n : ℝ) - s) = 1 := by
      rw [← Real.rpow_add hr_pos, show s - (n : ℝ) + ((n : ℝ) - s) = 0 by ring, Real.rpow_zero]
    have h2_le : (2 : ℝ) ^ ((n : ℝ) - s) ≤ (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast 2 n]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hε_bound : ε ≤ (1 / 2) * (c₁ * s ^ 3 / (c₂ * c₃ * (2 : ℝ) ^ n * (1 - s))) :=
      hε_eq ▸ mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    calc (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) * ((c₃ / s) * (ε * (2 * r) ^ ((n : ℝ) - s)))
        = c₂ * c₃ * (2 : ℝ) ^ ((n : ℝ) - s) * ε / s ^ 2 *
            (r ^ (s - (n : ℝ)) * r ^ ((n : ℝ) - s)) := by rw [h2r_ns]; ring
      _ = c₂ * c₃ * (2 : ℝ) ^ ((n : ℝ) - s) * ε / s ^ 2 := by rw [hr_cancel, mul_one]
      _ ≤ c₂ * c₃ * (2 : ℝ) ^ n *
            ((1 / 2) * (c₁ * s ^ 3 / (c₂ * c₃ * (2 : ℝ) ^ n * (1 - s)))) / s ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2_le (by positivity)) hε_bound
            hε_pos.le (by positivity)
      _ = (1 / 2) * (c₁ * s / (1 - s)) := by
          field_simp [hc₂_pos.ne', hc₃_pos.ne', hs0.ne', h1s.ne',
            (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
  have habsorb :
      (1 / 2) * (c₁ * s / (1 - s)) ≤
        (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
          ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s)) := by
    have hexpand :
        (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
            ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s +
              ε * (2 * r) ^ ((n : ℝ) - s))) =
          (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
              ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s)) +
            (c₂ * s⁻¹ * r ^ (s - (n : ℝ))) * ((c₃ / s) * (ε * (2 * r) ^ ((n : ℝ) - s))) := by
      ring
    linarith [hreal_ineq, hexpand, herr_le]
  -- Step 5: Rearrange to `A * R ^ (s * (n - 1)) ≤ P ^ s` and raise to `1 / s`.
  have hr_split : r ^ (s - (n : ℝ)) = R ^ (s - (n : ℝ)) * δ ^ ((n : ℝ) - s) := by
    dsimp only [r]
    rw [Real.div_rpow hR.le hδ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hδ_pos.le]
    congr 2; ring
  have hR_cancel :
      R ^ (s - (n : ℝ)) * R ^ ((n : ℝ) * (1 - s)) * R ^ (s * ((n : ℝ) - 1)) = 1 := by
    rw [← Real.rpow_add hR, ← Real.rpow_add hR,
      show s - (n : ℝ) + (n : ℝ) * (1 - s) + s * ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
  have hscale_pos :
      0 < s ^ 2 * (1 - s) * R ^ (s * ((n : ℝ) - 1)) /
        (c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s)) := by
    have hωp : 0 < ωₙ ^ (1 - s) := Real.rpow_pos_of_pos hω_pos _
    have hδp : 0 < δ ^ ((n : ℝ) - s) := Real.rpow_pos_of_pos hδ_pos _
    have hRp : 0 < R ^ (s * ((n : ℝ) - 1)) := Real.rpow_pos_of_pos hR _
    positivity
  have hmul := mul_le_mul_of_nonneg_left habsorb hscale_pos.le
  have hωp_ne : ωₙ ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
  have hδp_ne : δ ^ ((n : ℝ) - s) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
  have hlhs_eq :
      (s ^ 2 * (1 - s) * R ^ (s * ((n : ℝ) - 1)) /
          (c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s))) * ((1 / 2) * (c₁ * s / (1 - s))) =
        (c₁ * s ^ 3 / (2 * c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s))) *
          R ^ (s * ((n : ℝ) - 1)) := by
    field_simp [hc₂_pos.ne', hc₃_pos.ne', hωp_ne, hδp_ne, h1s.ne']
  have hrhs_eq :
      (s ^ 2 * (1 - s) * R ^ (s * ((n : ℝ) - 1)) /
          (c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s))) *
        ((c₂ * s⁻¹ * r ^ (s - (n : ℝ))) *
          ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s))) =
        P ^ s := by
    rw [hr_split]
    calc (s ^ 2 * (1 - s) * R ^ (s * ((n : ℝ) - 1)) /
            (c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s))) *
          ((c₂ * s⁻¹ * (R ^ (s - (n : ℝ)) * δ ^ ((n : ℝ) - s))) *
            ((c₃ / s) * ((1 / (1 - s)) * (R ^ ((n : ℝ) * (1 - s)) * ωₙ ^ (1 - s)) * P ^ s)))
        = (s ^ 2 * (1 - s) / (c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s)) *
            (c₂ * s⁻¹ * δ ^ ((n : ℝ) - s) * (c₃ / s) * (1 / (1 - s)) * ωₙ ^ (1 - s))) *
            (R ^ (s - (n : ℝ)) * R ^ ((n : ℝ) * (1 - s)) * R ^ (s * ((n : ℝ) - 1))) * P ^ s := by
          ring
      _ = P ^ s := by
          rw [hR_cancel, mul_one]
          field_simp [hc₂_pos.ne', hc₃_pos.ne', hωp_ne, hδp_ne, hs0.ne', h1s.ne']
  rw [hlhs_eq, hrhs_eq] at hmul
  have hpow := Real.rpow_le_rpow
    (by
      have hωp : 0 < ωₙ ^ (1 - s) := Real.rpow_pos_of_pos hω_pos _
      have hδp : 0 < δ ^ ((n : ℝ) - s) := Real.rpow_pos_of_pos hδ_pos _
      have hRp : 0 < R ^ (s * ((n : ℝ) - 1)) := Real.rpow_pos_of_pos hR _
      positivity)
    hmul (by positivity : 0 ≤ 1 / s)
  have hfinal_real :
      (c₁ * s ^ 3 / (2 * c₂ * c₃ * ωₙ ^ (1 - s) * δ ^ ((n : ℝ) - s))) ^ (1 / s) *
        R ^ (n - 1) ≤ P := by
    have hRp_eq : (R ^ (s * ((n : ℝ) - 1))) ^ (1 / s) = R ^ (n - 1) := by
      rw [← Real.rpow_mul hR.le,
        show s * ((n : ℝ) - 1) * (1 / s) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hs0.ne'],
        Real.rpow_natCast]
    have hPp_eq : (P ^ s) ^ (1 / s) = P := by
      rw [← Real.rpow_mul hP_nn, mul_one_div_cancel hs0.ne', Real.rpow_one]
    rw [Real.mul_rpow (by
        have hωp : 0 < ωₙ ^ (1 - s) := Real.rpow_pos_of_pos hω_pos _
        have hδp : 0 < δ ^ ((n : ℝ) - s) := Real.rpow_pos_of_pos hδ_pos _
        positivity)
      (Real.rpow_nonneg hR.le _), hRp_eq, hPp_eq] at hpow
    exact hpow
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hfinal_real

/-- **Lower surface density estimate for `s`-stationary sets**: under
`MeasureTheory.FractionalStationaryMonotonicityHypothesis`, for `n ≥ 1`, `s ∈ (0, 1)`, any
`s`-stationary set `E₀ ⊆ EuclideanSpace ℝ (Fin n)` of locally finite perimeter, any `x ∈ ∂* E₀`,
and any `R > 0`, `surfaceDensityConst n s * R ^ (n - 1) ≤ Per(E₀, B_R(x))`. -/
theorem perimeter_ball_ge_of_isFractionalStationary {n : ℕ} (hn : 1 ≤ n)
    (hmono : FractionalStationaryMonotonicityHypothesis)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hper : TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀)
    (hstat : IsFractionalStationary s E₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.reducedBoundary volume ⊤ E₀)
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (surfaceDensityConst n s * R ^ (n - 1)) ≤
      TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ :=
  perimeter_ball_ge_of_monotoneOn_csPhi hn hs0 hs1 hper hx
    (fractionalStationaryMonotonicityHypothesis_iff.mp hmono hn hs0 hs1 hstat x hx) hR

/-- Origin-centered specialization of `perimeter_ball_ge_of_isFractionalStationary` when
`0 ∈ ∂* E₀`. -/
theorem perimeter_ball_origin_ge_of_isFractionalStationary {n : ℕ} (hn : 1 ≤ n)
    (hmono : FractionalStationaryMonotonicityHypothesis)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hper : TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀)
    (hstat : IsFractionalStationary s E₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ TauCeti.reducedBoundary volume ⊤ E₀)
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (surfaceDensityConst n s * R ^ (n - 1)) ≤
      TauCeti.perimeter volume ⟨ball 0 R, isOpen_ball⟩ E₀ :=
  perimeter_ball_ge_of_isFractionalStationary hn hmono hs0 hs1 hper hstat h0 hR

/-- **Uniform lower surface density estimate for `s ∈ [s₀, 1)`**: under
`MeasureTheory.FractionalStationaryMonotonicityHypothesis`, for `n ≥ 1` and `s₀ ∈ (0, 1)`, there
exists `C > 0` depending only on `n` and `s₀` such that for every `s ∈ [s₀, 1)`, every
`s`-stationary set `E₀ ⊆ EuclideanSpace ℝ (Fin n)` of locally finite perimeter, every `x ∈ ∂* E₀`,
and every `R > 0`, `C * R ^ (n - 1) ≤ Per(E₀, B_R(x))`. -/
theorem exists_perimeter_ball_ge_uniform_of_isFractionalStationary {n : ℕ} (hn : 1 ≤ n)
    (hmono : FractionalStationaryMonotonicityHypothesis)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Ico s₀ 1,
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
        TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
        IsFractionalStationary s E₀ →
        ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
        ∀ {R : ℝ}, 0 < R →
          ENNReal.ofReal (C * R ^ (n - 1)) ≤
            TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ := by
  obtain ⟨c₁, _, hc₁_pos, hc₁⟩ := exists_surfaceDensityConst_bounds_near_one hn hs₀
  refine ⟨c₁, hc₁_pos, fun s hs {E₀} hper hstat x hx {R} hR ↦ ?_⟩
  have hs0 : 0 < s := hs₀.1.trans_le hs.1
  calc ENNReal.ofReal (c₁ * R ^ (n - 1))
      ≤ ENNReal.ofReal (surfaceDensityConst n s * R ^ (n - 1)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hc₁ s hs).1 (pow_nonneg hR.le _))
    _ ≤ TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ :=
        perimeter_ball_ge_of_isFractionalStationary hn hmono hs0 hs.2 hper hstat hx hR

end SurfaceDensity

/-! ### 3. Fractional Sobolev inequality on `∂* E₀` for `s`-stationary sets -/

section FractionalSobolevCorollary

/-- **Fractional Sobolev inequality on `∂* E₀` for `s`-stationary sets**: under
`MeasureTheory.FractionalStationaryMonotonicityHypothesis`, for `n ≥ 1`, independent
`s, α ∈ (0, 1)`, `1 ≤ p`, and `α * p < n`, there exists `C > 0` depending only on `n`, `s`, `α`,
and `p` (independent of `E₀`) such that for every `s`-stationary set
`E₀ ⊆ EuclideanSpace ℝ (Fin (n + 1))` of locally finite perimeter and every essentially bounded
`μHE[n]`-a.e. measurable function `u` with bounded support on `∂* E₀`,
`‖u‖_{L^{p^*}(∂* E₀)} ≤ C [u]_{W^{α, p}(∂* E₀)}` with `p^* = n p / (n - α p)`. -/
theorem exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary
    {n : ℕ} (hn : 1 ≤ n) {s α p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (_hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p < (n : ℝ)) (hmono : FractionalStationaryMonotonicityHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        TauCeti.HasLocallyFinitePerimeterOn volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀ →
        IsFractionalStationary s E₀ →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          AEMeasurable u (μHE[n].restrict
            (TauCeti.reducedBoundary volume
              (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀)) →
          (∃ K : ℝ, ∀ᵐ x ∂(μHE[n].restrict
            (TauCeti.reducedBoundary volume
              (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀)),
              |u x| ≤ K) →
          Bornology.IsBounded
            (TauCeti.reducedBoundary volume
              (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀ ∩ Function.support u) →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n α p))
              (μHE[n].restrict (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀)) ≤
            ENNReal.ofReal C * gagliardoSeminorm n
              (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀) α p u := by
  have hn1 : 1 ≤ n + 1 := Nat.le_add_right_of_le hn
  have hc₀ : 0 < surfaceDensityConst (n + 1) s := surfaceDensityConst_pos hn1 hs0 hs1
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density hα0
      (zero_lt_one.trans_le hp) hαp hc₀
  refine ⟨C, hC_pos, fun {E₀} hper hstat u hu hK hsupp ↦
    hC E₀ hper (fun x hx R hR ↦ ?_) u hu hK hsupp⟩
  simpa using perimeter_ball_ge_of_isFractionalStationary hn1 hmono hs0 hs1 hper hstat hx hR

/-- **Smooth compactly supported fractional Sobolev inequality on `∂* E₀`**: under
`MeasureTheory.FractionalStationaryMonotonicityHypothesis`, for `n ≥ 1`, independent
`s, α ∈ (0, 1)`, `1 ≤ p`, and `α * p < n`, there exists `C > 0` depending only on `n`, `s`, `α`,
and `p` (independent of `E₀`) such that for every `s`-stationary set
`E₀ ⊆ EuclideanSpace ℝ (Fin (n + 1))` of locally finite perimeter and every
`u ∈ C_c^∞(ℝ^{n + 1})`, `‖u‖_{L^{p^*}(∂* E₀)} ≤ C [u]_{W^{α, p}(∂* E₀)}`. -/
theorem exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary_smooth
    {n : ℕ} (hn : 1 ≤ n) {s α p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (_hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p < (n : ℝ)) (hmono : FractionalStationaryMonotonicityHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        TauCeti.HasLocallyFinitePerimeterOn volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀ →
        IsFractionalStationary s E₀ →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          ContDiff ℝ ∞ u → HasCompactSupport u →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n α p))
              (μHE[n].restrict (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀)) ≤
            ENNReal.ofReal C * gagliardoSeminorm n
              (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀) α p u := by
  have hn1 : 1 ≤ n + 1 := Nat.le_add_right_of_le hn
  have hc₀ : 0 < surfaceDensityConst (n + 1) s := surfaceDensityConst_pos hn1 hs0 hs1
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density_smooth hα0
      (zero_lt_one.trans_le hp) hαp hc₀
  refine ⟨C, hC_pos, fun {E₀} hper hstat u hu_cd hu_hc ↦
    hC E₀ hper (fun x hx R hR ↦ ?_) u hu_cd hu_hc⟩
  simpa using perimeter_ball_ge_of_isFractionalStationary hn1 hmono hs0 hs1 hper hstat hx hR

end FractionalSobolevCorollary

/-! ### 4. Half-space stationarity, sharpness counterexamples, and joint non-vacuity -/

section CounterexamplesAndNonvacuity

private theorem abs_apply_le_norm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |y i| ≤ ‖y‖ := by
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  simpa [EuclideanSpace.inner_single_right, he] using
    abs_real_inner_le_norm y (EuclideanSpace.single i (1 : ℝ))

private theorem hasLocallyFinitePerimeterOn_shiftedHalfSpace (m : ℕ) (c : ℝ) :
    TauCeti.HasLocallyFinitePerimeterOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))
      {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} := by
  let ν : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) (-1)
  let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) c
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have heq : {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | ⟪y, ν⟫_ℝ < ⟪x₀, ν⟫_ℝ} := by
    ext y; simp [ν, x₀, EuclideanSpace.inner_single_right]
  rw [heq]
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin (m + 1)) | ⟪y, ν⟫_ℝ < ⟪x₀, ν⟫_ℝ} :=
    measurableSet_lt (by fun_prop) measurable_const
  refine ⟨((locallyIntegrable_const (1 : ℝ)).indicator hmeas).locallyIntegrableOn _,
    fun K hK _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  refine ⟨⟨ball x₀ R', isOpen_ball⟩,
    hR.trans (closedBall_subset_ball (by dsimp only [R']; linarith [le_max_left R 0])), ?_⟩
  rw [← TauCeti.perimeter_def, TauCeti.perimeter_ball_setOf_inner_lt hν x₀ hR'_pos]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne

private theorem mem_reducedBoundary_shiftedHalfSpace (m : ℕ) (c : ℝ) :
    EuclideanSpace.single (Fin.last m) c ∈
      TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))
        {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} := by
  let v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) c
  have h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈
      TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))
        {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y (Fin.last m)} := by
    rw [reducedBoundary_upperHalfSpace m]; simp
  have hpre : (· + (-v)) ⁻¹' {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y (Fin.last m)} =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} := by
    ext y
    change 0 < y (Fin.last m) + (-v) (Fin.last m) ↔ c < y (Fin.last m)
    simp [v]
  have htop : Opens.comap (ContinuousMap.addRight (-v))
      (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) = ⊤ := by ext y; simp
  have hmem := (TauCeti.mem_reducedBoundary_preimage_addRight (μ := volume) (-v)
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))))
    (s := {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y (Fin.last m)}) (x := v)).mpr
    (by simpa using h0)
  rwa [htop, hpre] at hmem

/-- The open upper half-space `{x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}` is
globally `s`-stationary for every `s ∈ (0, 1)`. -/
theorem isFractionalStationary_upperHalfSpace {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsFractionalStationary s {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have heq : {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < ⟪x, e⟫_ℝ} := by
    ext x; simp [e, EuclideanSpace.inner_single_right]
  rw [heq]
  exact isFractionalStationary_halfSpace_gt hs0 hs1 he

/-- **Counterexample to omitting `x ∈ ∂* E₀` in the lower surface density bound**: the shifted open
half-space `H₂ := {y : EuclideanSpace ℝ (Fin (m + 1)) | 2 < y (Fin.last m)}` (`0 < s < 1`) has
locally finite perimeter on `⊤`, is globally `s`-stationary, and has nonempty reduced boundary, yet
`Per(H₂, B_1(0)) = 0 < surfaceDensityConst (m + 1) s * 1 ^ m`. -/
theorem perimeter_ball_origin_shifted_halfSpace_eq_zero (m : ℕ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    let H₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | 2 < y (Fin.last m)}
    TauCeti.HasLocallyFinitePerimeterOn volume ⊤ H₂ ∧
      IsFractionalStationary s H₂ ∧
      (TauCeti.reducedBoundary volume ⊤ H₂).Nonempty ∧
      TauCeti.perimeter volume ⟨ball 0 1, isOpen_ball⟩ H₂ = 0 ∧
      TauCeti.perimeter volume ⟨ball 0 1, isOpen_ball⟩ H₂ <
        ENNReal.ofReal (surfaceDensityConst (m + 1) s * (1 : ℝ) ^ m) := by
  intro H₂
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hH₂_stat : IsFractionalStationary s H₂ := by
    have heq : H₂ = {y : EuclideanSpace ℝ (Fin (m + 1)) | 2 < ⟪y, e⟫_ℝ} := by
      ext y; simp [H₂, e, EuclideanSpace.inner_single_right]
    rw [heq]
    exact isFractionalStationary_halfSpace_gt_const hs0 hs1 he 2
  have hper0 : TauCeti.perimeter volume ⟨ball 0 1, isOpen_ball⟩ H₂ = 0 := by
    have hae : H₂ =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
        (∅ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [mem_ball_zero_iff] at hy
      have hyl : y (Fin.last m) ≤ 1 := (le_abs_self _).trans ((abs_apply_le_norm y _).trans hy.le)
      simp only [H₂, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith
    rw [TauCeti.perimeter_congr_ae hae, TauCeti.perimeter_empty]
  refine ⟨hasLocallyFinitePerimeterOn_shiftedHalfSpace m 2, hH₂_stat,
    ⟨_, mem_reducedBoundary_shiftedHalfSpace m 2⟩, hper0, ?_⟩
  rw [hper0, one_pow, mul_one]
  exact ENNReal.ofReal_pos.mpr (surfaceDensityConst_pos (Nat.le_add_left 1 m) hs0 hs1)

private theorem setLIntegral_compl_ball_inv_rpow_le (m : ℕ) {s M : ℝ} (hs0 : 0 < s) (hM : 0 < M) :
    (∫⁻ w in (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) M)ᶜ,
        (ENNReal.ofReal ‖w‖)⁻¹ ^ (((m + 1 : ℕ) : ℝ) + s)) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) *
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1 : ℕ) / (1 - (2 : ℝ) ^ (-s)) * (M / 2) ^ (-s)) := by
  set d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hpt : ∀ w ∈ (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) M)ᶜ,
      (ENNReal.ofReal ‖w‖)⁻¹ ^ (d + s) ≤ ENNReal.ofReal (‖w‖ ^ (-(d + s))) := fun w hw ↦ by
    have hw_pos : 0 < ‖w‖ := hM.trans_le (by simpa [mem_ball_zero_iff] using hw)
    rw [← ENNReal.ofReal_inv_of_pos hw_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hw_pos),
      Real.inv_rpow hw_pos.le, Real.rpow_neg hw_pos.le]
  have hsub : (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) M)ᶜ ⊆
      {w : EuclideanSpace ℝ (Fin (m + 1)) | M / 2 < ‖w‖} := fun w hw ↦ by
    have hMw : M ≤ ‖w‖ := by simpa [mem_ball_zero_iff] using hw
    change M / 2 < ‖w‖; linarith
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) : ℝ) < d + s := by
    rw [finrank_euclideanSpace_fin]; linarith
  refine (setLIntegral_mono' measurableSet_ball.compl hpt).trans
    ((lintegral_mono_set hsub).trans ?_)
  simpa only [finrank_euclideanSpace_fin, d, sub_add_cancel_left, Real.rpow_natCast] using
    Measure.setLIntegral_ofReal_norm_rpow_neg_le
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) hfin (half_pos hM)

/-- **Counterexample to centering `B_{2R}` at the origin in the extension--trace inequality**:
for every `m : ℕ` and `s ∈ (0, 1)`, no constant `C > 0` satisfies
`Φ_{E₀, x}(R) ≤ C s⁻² R^{s - (m + 1)} Per_s(E₀, B_{2R}(0))` across `s`-stationary sets
`E₀ ⊆ EuclideanSpace ℝ (Fin (m + 1))` of locally finite perimeter and `x ∈ ∂* E₀`, witnessed by
the translated half-spaces `{y | c < y (Fin.last m)}` as `c → +∞` at `R = 1`. -/
theorem not_exists_csPhi_le_origin_ball_fractionalPerimeter (m : ℕ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))},
        TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
        IsFractionalStationary s E₀ →
        ∀ x ∈ TauCeti.reducedBoundary volume ⊤ E₀,
        ∀ {R : ℝ}, 0 < R →
          csPhi s E₀ x R ≤
            ENNReal.ofReal (C * (s ^ 2)⁻¹ * R ^ (s - ((m + 1 : ℕ) : ℝ))) *
              fractionalPerimeter s E₀ (ball 0 (2 * R)) := by
  rintro ⟨C, hC_pos, hC⟩
  set d : ℝ := ((m + 1 : ℕ) : ℝ)
  let H_c (c : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | c < y (Fin.last m)}
  let x_c (c : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) c
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hphi_pos : 0 < csHalfSpacePhiConst (m + 1) s :=
    csHalfSpacePhiConst_pos (Nat.le_add_left 1 m) hs0 hs1
  -- `Per_s(H_c c, ball 0 2) → 0` as `c → +∞`.
  have hper_tend : Tendsto
      (fun c : ℝ ↦ fractionalPerimeter s (H_c c) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2))
      atTop (𝓝 0) := by
    let B0_2 : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 2
    let A_const : ℝ≥0∞ := volume B0_2 *
      (ENNReal.ofReal ((2 : ℝ) ^ (d + s)) * volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    have hA_fin : A_const ≠ ⊤ := ENNReal.mul_ne_top measure_ball_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    let K_tail : ℝ := (2 : ℝ) ^ (m + 1 : ℕ) / (1 - (2 : ℝ) ^ (-s))
    have hbound : ∀ᶠ c : ℝ in atTop,
        fractionalPerimeter s (H_c c) B0_2 ≤
          A_const * ENNReal.ofReal (K_tail * (c / 2) ^ (-s)) := by
      filter_upwards [Ici_mem_atTop (4 : ℝ)] with c hc4
      have hc4' : (4 : ℝ) ≤ c := hc4
      have hc_pos : 0 < c := by linarith
      have hinter_empty : H_c c ∩ B0_2 = ∅ := by
        ext y; simp only [H_c, B0_2, mem_inter_iff, mem_ball_zero_iff, mem_empty_iff_false,
          iff_false, not_and, not_lt]
        intro hyc
        have h1 : c ≤ ‖y‖ := le_trans (le_of_lt hyc)
          ((le_abs_self _).trans (abs_apply_le_norm y _))
        linarith
      rw [fractionalPerimeter_def, hinter_empty]
      simp only [nonlocalInteraction_def, setLIntegral_empty, lintegral_zero, zero_add,
        finrank_euclideanSpace_fin]
      have hsub1 : H_c c \ B0_2 ⊆ (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c)ᶜ := fun x hx ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
        exact le_trans (le_of_lt hx.1) ((le_abs_self _).trans (abs_apply_le_norm x _))
      have hsub2 : (H_c c)ᶜ ∩ B0_2 ⊆ B0_2 := inter_subset_right
      have hy_pt : ∀ y ∈ B0_2,
          (∫⁻ x in (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c)ᶜ,
              (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (d + s)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (d + s)) *
              ∫⁻ x in (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c)ᶜ,
                (ENNReal.ofReal ‖x‖)⁻¹ ^ (d + s) := fun y hy ↦ by
        rw [mem_ball_zero_iff] at hy
        have hx_pt : ∀ x ∈ (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c)ᶜ,
            (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (d + s) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (d + s)) * (ENNReal.ofReal ‖x‖)⁻¹ ^ (d + s) :=
          fun x hx ↦ by
            have hxc : c ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
            have hx_pos : 0 < ‖x‖ := hc_pos.trans_le hxc
            have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
              have htri := norm_add_le (x - y) y
              rw [sub_add_cancel] at htri; linarith
            have hxy_pos : 0 < ‖x - y‖ := (half_pos hx_pos).trans_le hxy_ge
            rw [← ENNReal.ofReal_inv_of_pos hxy_pos,
              ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hxy_pos),
              ← ENNReal.ofReal_inv_of_pos hx_pos,
              ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hx_pos),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv : (‖x - y‖)⁻¹ ≤ 2 * (‖x‖)⁻¹ := by
              rw [show 2 * (‖x‖)⁻¹ = (‖x‖ / 2)⁻¹ by ring]
              exact inv_anti₀ (half_pos hx_pos) hxy_ge
            calc (‖x - y‖)⁻¹ ^ (d + s) ≤ (2 * (‖x‖)⁻¹) ^ (d + s) :=
                  Real.rpow_le_rpow (inv_nonneg.mpr hxy_pos.le) hinv (by dsimp [d]; positivity)
              _ = (2 : ℝ) ^ (d + s) * (‖x‖)⁻¹ ^ (d + s) :=
                  Real.mul_rpow zero_le_two (inv_nonneg.mpr hx_pos.le)
        exact (setLIntegral_mono' measurableSet_ball.compl hx_pt).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      calc (∫⁻ y in (H_c c)ᶜ ∩ B0_2,
              ∫⁻ x in H_c c \ B0_2, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (d + s))
          ≤ ∫⁻ y in B0_2,
              ∫⁻ x in (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c)ᶜ,
                (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (d + s) :=
            (lintegral_mono_set hsub2).trans (lintegral_mono fun _ ↦ lintegral_mono_set hsub1)
        _ ≤ volume B0_2 *
              (ENNReal.ofReal ((2 : ℝ) ^ (d + s)) *
                ∫⁻ x in (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c)ᶜ,
                  (ENNReal.ofReal ‖x‖)⁻¹ ^ (d + s)) := by
            refine (setLIntegral_mono' measurableSet_ball hy_pt).trans_eq ?_
            rw [lintegral_const, Measure.restrict_apply_univ]; ring
        _ ≤ volume B0_2 *
              (ENNReal.ofReal ((2 : ℝ) ^ (d + s)) *
                (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) *
                  ENNReal.ofReal (K_tail * (c / 2) ^ (-s)))) :=
            mul_le_mul_right (mul_le_mul_right
              (setLIntegral_compl_ball_inv_rpow_le m hs0 hc_pos) _) _
        _ = A_const * ENNReal.ofReal (K_tail * (c / 2) ^ (-s)) := by dsimp only [A_const]; ring
    have ht0 : Tendsto (fun c : ℝ ↦ A_const * ENNReal.ofReal (K_tail * (c / 2) ^ (-s)))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun c : ℝ ↦ c / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
      have hreal : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (K_tail * (c / 2) ^ (-s))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        simpa [mul_zero] using ((tendsto_rpow_neg_atTop hs0).comp hdiv).const_mul K_tail
      simpa [mul_zero] using ENNReal.Tendsto.const_mul hreal (Or.inr hA_fin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (Eventually.of_forall fun _ ↦ bot_le) hbound
  have hprod_tend : Tendsto
      (fun c : ℝ ↦ ENNReal.ofReal (C * (s ^ 2)⁻¹ * (1 : ℝ) ^ (s - d)) *
        fractionalPerimeter s (H_c c) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * 1)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hper_tend (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨c, hc_lt⟩ := (hprod_tend.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hphi_pos))).exists
  have hH_stat : IsFractionalStationary s (H_c c) := by
    have heq : H_c c = {y : EuclideanSpace ℝ (Fin (m + 1)) | c < ⟪y, e⟫_ℝ} := by
      ext y; simp [H_c, e, EuclideanSpace.inner_single_right]
    rw [heq]
    exact isFractionalStationary_halfSpace_gt_const hs0 hs1 he c
  have hphi_eq : csPhi s (H_c c) (x_c c) 1 = ENNReal.ofReal (csHalfSpacePhiConst (m + 1) s) := by
    have hpre : (· + (-x_c c)) ⁻¹' stdHalfSpace m = H_c c := by
      ext y
      simp only [mem_preimage, mem_stdHalfSpace, H_c, x_c]
      change 0 < y (Fin.last m) + (-EuclideanSpace.single (Fin.last m) c) (Fin.last m) ↔
        c < y (Fin.last m)
      simp
    rw [← hpre, csPhi_preimage_addRight, add_neg_cancel, csPhi_stdHalfSpace_eq m hs0 hs1]
  have hle := hC (hasLocallyFinitePerimeterOn_shiftedHalfSpace m c) hH_stat (x_c c)
    (mem_reducedBoundary_shiftedHalfSpace m c) zero_lt_one
  rw [hphi_eq] at hle
  exact not_lt_of_ge hle hc_lt

/-- **No `p`-independent fractional Sobolev constant exists across `s`-stationary sets**:
for every `n ≥ 1` and independent `s, α ∈ (0, 1)`, no constant `C > 0` depending only on
`n`, `s`, and `α` satisfies `‖u‖_{L^{p^*}(∂* E₀)} ≤ C [u]_{W^{α, p}(∂* E₀)}` simultaneously
across all `p ∈ [1, n / α)`, all `s`-stationary sets `E₀ ⊆ EuclideanSpace ℝ (Fin (n + 1))` of
locally finite perimeter, and all `u ∈ C_c^∞(ℝ^{n + 1})`. -/
theorem not_exists_fractionalSobolev_const_independent_of_p_stationary {n : ℕ} (hn : 1 ≤ n)
    {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ), 1 ≤ p → p < (n : ℝ) / α →
        ∀ {E₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))},
          TauCeti.HasLocallyFinitePerimeterOn volume
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀ →
          IsFractionalStationary s E₀ →
          ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
            ContDiff ℝ ∞ u → HasCompactSupport u →
            eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n α p))
                (μHE[n].restrict (TauCeti.reducedBoundary volume
                  (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀)) ≤
              ENNReal.ofReal C * gagliardoSeminorm n
                (TauCeti.reducedBoundary volume
                  (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E₀) α p u := by
  rintro ⟨C, hC_pos, hC⟩
  exact not_exists_fractionalSobolev_const_independent_of_p hn hα0 hα1
    ⟨C, hC_pos, fun p hp1 hp_lt u hu_cd hu_hc ↦
      hC p hp1 hp_lt (hasLocallyFinitePerimeterOn_upperHalfSpace n)
        (isFractionalStationary_upperHalfSpace hs0 hs1) u hu_cd hu_hc⟩

/-- **Joint intended-domain non-vacuity witness**: in ambient dimension `n + 1` (`1 ≤ n`) with two
distinct fractional exponents `s = 1 / 2` and `α = 1 / 3` (`s ≠ α`) and `p = 1`, the flat open
upper half-space `H := {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}` jointly
satisfies locally finite perimeter on `⊤`, global `s`-stationarity, `0 ∈ ∂* H`, unconditional
monotonicity of `R ↦ Φ_{H, 0}(R)` on `(0, ∞)`, strict positivity of
`surfaceDensityConst (n + 1) s`, and admits a smooth compactly supported test function
`u ∈ C_c^∞(ℝ^{n + 1})` with `0 < ‖u‖_{L^{p^*}(∂* H)} < ⊤` for
`p^* = Real.fractionalSobolevExp n α 1`. -/
theorem upperHalfSpace_joint_nonvacuity {n : ℕ} (hn : 1 ≤ n) :
    let H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x (Fin.last n)}
    let s : ℝ := 1 / 2
    let α : ℝ := 1 / 3
    let pStar : ℝ := Real.fractionalSobolevExp n α 1
    s ≠ α ∧
      TauCeti.HasLocallyFinitePerimeterOn volume ⊤ H ∧
      IsFractionalStationary s H ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume ⊤ H ∧
      MonotoneOn (csPhi s H 0) (Ioi 0) ∧
      0 < surfaceDensityConst (n + 1) s ∧
      ∃ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        0 < eLpNorm u (ENNReal.ofReal pStar)
          (μHE[n].restrict (TauCeti.reducedBoundary volume ⊤ H)) ∧
        eLpNorm u (ENNReal.ofReal pStar)
          (μHE[n].restrict (TauCeti.reducedBoundary volume ⊤ H)) < ⊤ := by
  intro H s α pStar
  have hs0 : (0 : ℝ) < s := by dsimp only [s]; norm_num
  have hs1 : s < 1 := by dsimp only [s]; norm_num
  have hne : s ≠ α := by dsimp only [s, α]; norm_num
  have hn_pos : 0 < n := hn
  have hαp : α * 1 < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [α]; linarith
  have hpStar_pos : 0 < pStar := Real.fractionalSobolevExp_pos hn_pos zero_lt_one hαp
  have h0_rb : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume ⊤ H := by
    dsimp only [H]
    rw [reducedBoundary_upperHalfSpace n]; simp
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have hH_eq : H = {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < ⟪x, e⟫_ℝ} := by
    ext x; simp [H, e, EuclideanSpace.inner_single_right]
  have hmono_H : MonotoneOn (csPhi s H 0) (Ioi 0) := by
    rw [hH_eq]
    exact monotoneOn_csPhi_halfSpace s e (inner_zero_left e)
  refine ⟨hne, hasLocallyFinitePerimeterOn_upperHalfSpace n,
    isFractionalStationary_upperHalfSpace hs0 hs1, h0_rb, hmono_H,
    surfaceDensityConst_pos (Nat.le_add_right_of_le hn) hs0 hs1, ?_⟩
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set μM := μHE[n].restrict (TauCeti.reducedBoundary volume
    (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) H)
  let ν : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (-1)
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hH_lt : {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫_ℝ < ⟪(0 : _), ν⟫_ℝ} := by
    ext x; simp [ν, EuclideanSpace.inner_single_right]
  have hlt_int : (∫⁻ x, ‖(b : _ → ℝ) x‖ₑ ^ pStar ∂μM) < ⊤ := by
    have hpt (x : EuclideanSpace ℝ (Fin (n + 1))) :
        ‖(b : _ → ℝ) x‖ₑ ^ pStar ≤
          (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).indicator
            (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) x := by
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      · rw [indicator_of_mem hx, Pi.one_apply]
        have hle1 : ‖(b : _ → ℝ) x‖ₑ ≤ 1 := by
          rw [Real.eNorm_eq_ofReal b.nonneg]
          exact ENNReal.ofReal_le_one.mpr b.le_one
        exact (ENNReal.rpow_le_rpow hle1 hpStar_pos.le).trans_eq (ENNReal.one_rpow pStar)
      · have hb0 : (b : _ → ℝ) x = 0 := by
          rw [← b.support_eq] at hx
          exact Function.notMem_support.mp hx
        simp [hx, hb0, ENNReal.zero_rpow_of_pos hpStar_pos]
    have hlt_top : μM (ball 0 1) < ⊤ := by
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      dsimp only [H]
      rw [euclideanHausdorffMeasure_reducedBoundary_inter_ball_eq_perimeter
          (hasLocallyFinitePerimeterOn_upperHalfSpace n) 0 1,
        hH_lt, TauCeti.perimeter_ball_setOf_inner_lt hν 0 zero_lt_one]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
    exact ((lintegral_mono hpt).trans_eq
      (lintegral_indicator_one measurableSet_ball)).trans_lt hlt_top
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
      ENNReal.ofReal_ne_top b.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpStar_pos.le]
    refine ENNReal.rpow_pos ?_ hlt_int.ne
    have hmeas_pos : 0 < μM (ball 0 (1 / 2)) := by
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      dsimp only [H]
      rw [euclideanHausdorffMeasure_reducedBoundary_inter_ball_eq_perimeter
          (hasLocallyFinitePerimeterOn_upperHalfSpace n) 0 (1 / 2),
        hH_lt, TauCeti.perimeter_ball_setOf_inner_lt hν 0 (by norm_num : (0 : ℝ) < 1 / 2)]
      exact ENNReal.mul_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) _).ne'
        (measure_ball_pos volume _ (by norm_num)).ne'
    calc (0 : ℝ≥0∞) < μM (ball 0 (1 / 2)) := hmeas_pos
      _ = ∫⁻ _ in ball 0 (1 / 2), (1 : ℝ≥0∞) ∂μM := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ x in ball 0 (1 / 2), ‖(b : _ → ℝ) x‖ₑ ^ pStar ∂μM := by
            refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
            have hb1 : (b : _ → ℝ) x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
            simp [hb1]
      _ ≤ ∫⁻ x, ‖(b : _ → ℝ) x‖ₑ ^ pStar ∂μM := setLIntegral_le_lintegral _ _
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
      ENNReal.ofReal_ne_top b.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpStar_pos.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_int.ne

end CounterexamplesAndNonvacuity

end Papers.arxiv_2406_04618

end
