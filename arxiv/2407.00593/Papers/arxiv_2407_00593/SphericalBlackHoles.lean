module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import PaperLib.Geometry.Lorentzian.TrappedSurface
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Papers.arxiv_2407_00593.CanonicalGauge
public import Papers.arxiv_2407_00593.TimelikeQLE
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Spherically Symmetric Black Hole Examples for Quasi-Local Mass

Formalization (in Lean 4 with standard Lean axioms) of the spherically symmetric analysis and
black hole examples in Section 3.4 and Figures 1–3 of Zhao, Yau, and Andersson, *"A proposal of
quasi-local mass for 2-surfaces of timelike mean curvature"* (`arXiv:2407.00593v1`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* **Stationary and axisymmetric constant-$\tau$ reduction**:
  - `divergence_spacelikeCurrent_const_eq_zero`, `divergence_timelikeCurrent_const_eq_zero`.
  - `efNullIn`, `efNullOut`, `isNullNormalPair_ef`, `nullExpansion_efNullOut`,
    `nullExpansion_efNullIn`, `efSphereMeanCurvatureVec`,
    `efQuadraticForm_efSphereMeanCurvatureVec`, `norm_efSphereMeanCurvatureVec`,
    `isSpacelikeVec_efSphereMeanCurvatureVec_iff`, `isNullVec_efSphereMeanCurvatureVec_iff`,
    `isTimelikeVec_efSphereMeanCurvatureVec_iff`, `roundSphereTwo_area`,
    `roundSphereTwo_constant_qlm_outside`, `roundSphereTwo_constant_qlm_inside`,
    `sphericallySymmetric_qlm_formula_outside`, `sphericallySymmetric_qlm_formula_inside`.
* **Schwarzschild black hole ($M > 0$)**:
  - `schwarzschildQLM`, `schwarzschildQLM_eq_sub_abs`, `schwarzschildQLM_eq_add_abs`,
    `schwarzschildQLM_horizon`, `continuousOn_schwarzschildQLM`,
    `roundSphereTwo_constant_qlm_schwarzschild_outside`,
    `roundSphereTwo_constant_qlm_schwarzschild_inside`.
  - `tendsto_slope_schwarzschildQLM_horizon_right`,
    `tendsto_slope_schwarzschildQLM_horizon_left`.
  - `schwarzschildMaxRadius`, `schwarzschildMaxRadius_mem_trapped`,
    `schwarzschildQLM_at_maxRadius`, `schwarzschildQLM_lt_max`, `schwarzschildQLM_le_max`,
    `tendsto_schwarzschildQLM_zero_right`, `tendsto_schwarzschildQLM_atTop`.
* **Reissner–Nordström and extremal Reissner–Nordström ($0 < |Q| \le M$)**:
  - `rnOuterHorizon`, `rnInnerHorizon`, `rnLapse`, `rnQLM`, `rnLapse_eq_mul_horizons`,
    `rnInnerHorizon_pos`, `rnInnerHorizon_lt_mass`, `mass_lt_rnOuterHorizon`,
    `rnOuterHorizon_lt_two_mul_mass`, `rnLapse_pos_of_lt_innerHorizon`,
    `rnLapse_neg_of_between_horizons`, `rnLapse_pos_of_gt_outerHorizon`.
  - `rnQLM_eq_sub_abs_of_ge_outerHorizon`, `rnQLM_eq_add_abs_of_between_horizons`,
    `rnQLM_eq_sub_abs_of_le_innerHorizon`, `roundSphereTwo_constant_qlm_rn_outside`,
    `roundSphereTwo_constant_qlm_rn_between_horizons`, `roundSphereTwo_constant_qlm_rn_inside`.
  - `continuousOn_rnQLM`, `rnQLM_innerHorizon`, `rnQLM_outerHorizon`, `rnZeroRadius`,
    `rnZeroRadius_pos_and_lt_innerHorizon`, `rnQLM_eq_zero_iff`, `rnQLM_neg_iff`,
    `rnQLM_pos_iff`, `rnQLM_neg_iff_textbook_mass_neg`, `tendsto_rnQLM_zero_right`,
    `tendsto_rnQLM_atTop`.
  - `rnQLM_extremal_eq`, `rnQLM_extremal_eq_zero_iff`, `tendsto_rnQLM_extremal_zero_right`.

## Source correspondence

* `Main.tex` (`arXiv:2407.00593v1`):
  - Section 3.4 (lines 344–354): constant-$\tau$ gauge angles, densities, currents, optimal
    embedding equations, Eddington–Finkelstein null expansions and mean curvature norm, and
    round $2$-sphere reduction (`spacelikeQLE`, `timelikeQLE`).
  - Section 3.4 (lines 354–361) and Figure 1 (`Schwarzschild-QLM.pdf`, lines 384–389):
    Schwarzschild quasi-local mass, horizon vertical slope, unique global maximum
    $(1 + \sqrt2)M$ at $(1 + 1/\sqrt2)M$, and $r \to 0^+, +\infty$ limits.
  - Section 3.4 (lines 362–369) and Figures 2–3 (`RN-QLM.pdf`, `ExtremalRN-QLM.pdf`,
    lines 392–407): Reissner–Nordström horizons, lapse sign, continuity, unique zero at
    $Q^2/(2M) < r_-$, comparison with $M - Q^2/(2r)$, singularity limit $-|Q|$, ADM limit $M$,
    and extremal Reissner–Nordström specialization.

## Formalization notes

* In `Main.tex` (`arXiv:2407.00593v1`), Section 3.4, line 365,
  the domain of the middle branch of the Reissner–Nordström quasi-local mass is printed as
  $r_- \le r \ge r_+$. Because $r_- < r_+$ for $|Q| < M$ and the outer and inner branches cover
  $r \ge r_+$ and $r \le r_-$, this is a typographical misprint for $r_- \le r \le r_+$, which
  we use in `rnQLM` (and which agrees with Figure 2).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2407_00593

local instance instFactFinrankThreeSBH :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩

private lemma continuousAt_of_left_right {f g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (hg₁ : ContinuousAt g₁ x₀) (hg₂ : ContinuousAt g₂ x₀)
    (heq₁ : g₁ x₀ = f x₀) (heq₂ : g₂ x₀ = f x₀)
    (hleft : f =ᶠ[𝓝[≤] x₀] g₁) (hright : f =ᶠ[𝓝[≥] x₀] g₂) :
    ContinuousAt f x₀ := by
  have h1 : ContinuousWithinAt f (Iic x₀) x₀ :=
    hg₁.continuousWithinAt.congr_of_eventuallyEq hleft heq₁.symm
  have h2 : ContinuousWithinAt f (Ici x₀) x₀ :=
    hg₂.continuousWithinAt.congr_of_eventuallyEq hright heq₂.symm
  exact (h1.union h2).continuousAt (by rw [Iic_union_Ici]; exact univ_mem)

private lemma mem_nhdsWithin_Iic_Ioc {a b : ℝ} (hab : a < b) : Ioc a b ∈ 𝓝[≤] b :=
  mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun _ hs ↦ hs⟩

private lemma mem_nhdsWithin_Ici_Ico {a b : ℝ} (hab : a < b) : Ico a b ∈ 𝓝[≥] a :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun _ hs ↦ ⟨hs.2, hs.1⟩⟩

private lemma rationalize_one_sub_sqrt {r x : ℝ} (hx : 0 ≤ x) :
    r * (1 - Real.sqrt x) = r * (1 - x) / (1 + Real.sqrt x) := by
  have hpos : 0 < 1 + Real.sqrt x := by positivity
  have hmul : (1 - Real.sqrt x) * (1 + Real.sqrt x) = 1 - x := by
    calc (1 - Real.sqrt x) * (1 + Real.sqrt x)
        = 1 - Real.sqrt x ^ 2 := by ring
      _ = 1 - x := by rw [Real.sq_sqrt hx]
  calc r * (1 - Real.sqrt x)
      = r * ((1 - Real.sqrt x) * (1 + Real.sqrt x)) / (1 + Real.sqrt x) := by
        rw [mul_div_assoc, mul_div_cancel_right₀ _ hpos.ne']
    _ = r * (1 - x) / (1 + Real.sqrt x) := by rw [hmul]

/-! ### Section 1: Stationary & Axisymmetric Constant-$\tau$ Reduction -/

section ConstantTauReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- When `α_{v_0} = 0` and `div α_v = 0`, any constant time function `τ = c` solves the
spacelike optimal embedding equation `div j = 0`. -/
theorem divergence_spacelikeCurrent_const_eq_zero (normH₀ normH : M → ℝ)
    {αv₀ αv : (x : M) → TangentSpace I x} (hαv₀ : αv₀ = 0)
    (hdiv : ∀ x, divergence I αv x = 0) (c : ℝ) (x : M) :
    divergence I (spacelikeCurrent I normH₀ normH (fun _ ↦ c) αv₀ αv) x = 0 := by
  have hj : spacelikeCurrent I normH₀ normH (fun _ ↦ c) αv₀ αv = αv := by
    funext y; rw [spacelikeCurrent_const, hαv₀, Pi.zero_apply, neg_zero, zero_add]
  rw [hj, hdiv x]

/-- When `α_{H₀} = 0` and `-div α_J = 0`, any constant time function `τ = c` solves the extended
optimal embedding equation `div j^{new} = 0`. -/
theorem divergence_timelikeCurrent_const_eq_zero (absH0 absH : M → ℝ)
    {αH0 αJ : (x : M) → TangentSpace I x} (hαH0 : αH0 = 0)
    (hdivJ : ∀ x, -divergence I αJ x = 0) (c : ℝ) (x : M) :
    divergence I (timelikeCurrent I absH0 absH αH0 αJ (fun _ ↦ c)) x = 0 := by
  have hj : timelikeCurrent I absH0 absH αH0 αJ (fun _ ↦ c) = αJ := by
    funext y; rw [timelikeCurrent_const, hαH0, Pi.zero_apply, neg_zero, zero_add]
  rw [hj]; linarith [hdivJ x]

end ConstantTauReduction

/-! #### Spherically Symmetric Eddington–Finkelstein Coordinate Spheres -/

/-- Ingoing radial null normal vector `(0, -1, 0, 0)` on coordinate spheres in ingoing
Eddington–Finkelstein coordinates (`κ = 1`). -/
def efNullIn : Fin 4 → ℝ := ![0, -1, 0, 0]

/-- Outgoing radial null normal vector `(2, f(r), 0, 0)` on coordinate spheres of radius `r` in
ingoing Eddington–Finkelstein coordinates (`κ = 1`) with lapse `f`. -/
def efNullOut (f : ℝ → ℝ) (r : ℝ) : Fin 4 → ℝ := ![2, f r, 0, 0]

private theorem vec4_two (a b c d : ℝ) : ![a, b, c, d] 2 = c := rfl
private theorem vec4_three (a b c d : ℝ) : ![a, b, c, d] 3 = d := rfl

/-- `(efNullIn, efNullOut f (x 1))` forms a null normal pair for the spherically symmetric
Eddington–Finkelstein metric `Lorentzian.efMetric 1 (fun _ r ↦ f r)`. -/
theorem isNullNormalPair_ef (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    IsNullNormalPair (Lorentzian.efBilinForm 1 (fun _ r ↦ f r) x)
      efNullIn (efNullOut f (x 1)) := by
  simp only [isNullNormalPair_iff, Lorentzian.efBilinForm_apply, Lorentzian.efBilin_eq,
    efNullIn, efNullOut, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
  exact ⟨by ring, by ring, by ring⟩

private theorem efSphereNullSecondFundForm_radial (f ft fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    (v₀ v₁ : ℝ) :
    efSphereNullSecondFundForm f ft fr x ![v₀, v₁, 0, 0] = (v₁ / x 1) • efSphereMetric x := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun w ↦ ?_
  have hc1 : Lorentzian.efChristoffel 1 f ft fr x 2 2 0 = 0 := rfl
  have hc2 : Lorentzian.efChristoffel 1 f ft fr x 2 2 1 = 1 / x 1 := rfl
  have hc3 : Lorentzian.efChristoffel 1 f ft fr x 2 3 0 = 0 := rfl
  have hc4 : Lorentzian.efChristoffel 1 f ft fr x 2 3 1 = 0 := rfl
  have hc5 : Lorentzian.efChristoffel 1 f ft fr x 3 2 0 = 0 := rfl
  have hc6 : Lorentzian.efChristoffel 1 f ft fr x 3 2 1 = 0 := rfl
  have hc7 : Lorentzian.efChristoffel 1 f ft fr x 3 3 0 = 0 := rfl
  have hc8 : Lorentzian.efChristoffel 1 f ft fr x 3 3 1 = 1 / x 1 := rfl
  change _ = (v₁ / x 1) * efSphereMetric x u w
  rw [efSphereNullSecondFundForm_apply, Lorentzian.efBilin_eq, efSphereMetric_apply]
  simp only [efSphereVec_apply_zero, efSphereVec_apply_one, efSphereVec_apply_two,
    efSphereVec_apply_three, mul_zero, zero_mul, add_zero, zero_add, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  ring

/-- Outgoing null expansion `Θ_+ = 2 f(r) / r` of the coordinate sphere of radius `r > 0` in the
spherically symmetric Eddington–Finkelstein spacetime `Lorentzian.efMetric 1 (fun _ r ↦ f r)`. -/
theorem nullExpansion_efNullOut (f : ℝ → ℝ) (fr : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) :
    nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (fun _ r ↦ f r) (fun _ _ ↦ 0) fr x (efNullOut f (x 1))) =
      2 * f (x 1) / x 1 := by
  change nullExpansion _ _ (efSphereNullSecondFundForm _ _ _ x ![2, f (x 1), 0, 0]) = _
  rw [efSphereNullSecondFundForm_radial, nullExpansion_smul, nullExpansion_self]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Ingoing null expansion `Θ_- = -2 / r` of the coordinate sphere of radius `r > 0` in the
spherically symmetric Eddington–Finkelstein spacetime `Lorentzian.efMetric 1 (fun _ r ↦ f r)`. -/
theorem nullExpansion_efNullIn (f : ℝ → ℝ) (fr : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) :
    nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (fun _ r ↦ f r) (fun _ _ ↦ 0) fr x efNullIn) =
      -2 / x 1 := by
  change nullExpansion _ _ (efSphereNullSecondFundForm _ _ _ x ![0, -1, 0, 0]) = _
  rw [efSphereNullSecondFundForm_radial, nullExpansion_smul, nullExpansion_self]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Mean curvature vector `H = (Θ_- / 2) l^+ + (Θ_+ / 2) l^- = (-2 / r, -2 f(r) / r, 0, 0)` of
the coordinate sphere of radius `r` in ingoing Eddington–Finkelstein coordinates. -/
def efSphereMeanCurvatureVec (f : ℝ → ℝ) (r : ℝ) : Fin 4 → ℝ :=
  ![-(2 / r), -(2 * f r / r), 0, 0]

/-- Null-basis decomposition `H = (Θ_- / 2) l^+ + (Θ_+ / 2) l^-`. -/
theorem efSphereMeanCurvatureVec_eq_nullCombo (f : ℝ → ℝ) (r : ℝ) :
    efSphereMeanCurvatureVec f r =
      ((-2 / r) / 2) • efNullOut f r + ((2 * f r / r) / 2) • efNullIn := by
  ext i
  fin_cases i <;> simp [efSphereMeanCurvatureVec, efNullOut, efNullIn] <;> ring

/-- `efSphereMeanCurvatureVec f (x 1)` is orthogonal to the coordinate sphere tangent space. -/
theorem efBilin_efSphereMeanCurvatureVec_efSphereVec (f : ℝ → ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    Lorentzian.efBilin 1 (fun _ r ↦ f r) x (efSphereMeanCurvatureVec f (x 1)) (efSphereVec u) =
      0 := by
  simp [Lorentzian.efBilin_eq, efSphereMeanCurvatureVec, efSphereVec_apply_zero,
    efSphereVec_apply_one, efSphereVec_apply_two, efSphereVec_apply_three]

/-- Pairing of `H` with the outgoing null normal equals `-Θ_+ = -2 f(r) / r`. -/
theorem efBilin_efSphereMeanCurvatureVec_efNullOut (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Lorentzian.efBilin 1 (fun _ r ↦ f r) x (efSphereMeanCurvatureVec f (x 1))
        (efNullOut f (x 1)) =
      -(2 * f (x 1) / x 1) := by
  simp only [Lorentzian.efBilin_eq, efSphereMeanCurvatureVec, efNullOut,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
  ring

/-- Pairing of `H` with the ingoing null normal equals `-Θ_- = 2 / r`. -/
theorem efBilin_efSphereMeanCurvatureVec_efNullIn (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Lorentzian.efBilin 1 (fun _ r ↦ f r) x (efSphereMeanCurvatureVec f (x 1)) efNullIn =
      -(-2 / x 1) := by
  simp only [Lorentzian.efBilin_eq, efSphereMeanCurvatureVec, efNullIn,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
  ring

/-- Squared Lorentzian norm `⟨H, H⟩ = -Θ_+ Θ_- = 4 f(r) / r²` of the mean curvature vector on the
coordinate sphere of radius `r`. -/
theorem efQuadraticForm_efSphereMeanCurvatureVec (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x (efSphereMeanCurvatureVec f (x 1)) =
      4 * f (x 1) / (x 1) ^ 2 := by
  simp only [Lorentzian.efQuadraticForm_eq, efSphereMeanCurvatureVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
  ring

/-- Identity `⟨H, H⟩ = -Θ_+ Θ_-` in terms of the two null expansions. -/
theorem efQuadraticForm_efSphereMeanCurvatureVec_eq_neg_mul_nullExpansion (f : ℝ → ℝ)
    (fr : ℝ → ℝ → ℝ) {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efExteriorDomain) :
    Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x (efSphereMeanCurvatureVec f (x 1)) =
      -(nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
          (efSphereNullSecondFundForm (fun _ r ↦ f r) (fun _ _ ↦ 0) fr x (efNullOut f (x 1))) *
        nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
          (efSphereNullSecondFundForm (fun _ r ↦ f r) (fun _ _ ↦ 0) fr x efNullIn)) := by
  rw [efQuadraticForm_efSphereMeanCurvatureVec, nullExpansion_efNullOut f fr hx,
    nullExpansion_efNullIn f fr hx]
  ring

/-- Pseudo-Euclidean norm `|H| = √|⟨H, H⟩| = 2 √|f(r)| / r` for `r > 0`. -/
theorem norm_efSphereMeanCurvatureVec (f : ℝ → ℝ) {x : Fin 4 → ℝ} (hr : 0 < x 1) :
    Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x
        (efSphereMeanCurvatureVec f (x 1))| =
      2 * Real.sqrt |f (x 1)| / x 1 := by
  rw [efQuadraticForm_efSphereMeanCurvatureVec, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (pow_pos hr 2),
    Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_sq hr.le]

/-- `H` is spacelike on the coordinate sphere of radius `r > 0` if and only if `f(r) > 0`. -/
theorem isSpacelikeVec_efSphereMeanCurvatureVec_iff (f : ℝ → ℝ) {x : Fin 4 → ℝ} (hr : 0 < x 1) :
    IsSpacelikeVec (Lorentzian.efBilinForm 1 (fun _ r ↦ f r) x)
        (efSphereMeanCurvatureVec f (x 1)) ↔
      0 < f (x 1) := by
  rw [isSpacelikeVec_iff, Lorentzian.efBilinForm_apply, ← Lorentzian.efQuadraticForm_eq_efBilin,
    efQuadraticForm_efSphereMeanCurvatureVec]
  exact ⟨fun h ↦ by
      have hm := mul_pos h (pow_pos hr 2)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')] at hm
      linarith,
    fun h ↦ div_pos (by linarith) (pow_pos hr 2)⟩

/-- `H` is null on the coordinate sphere of radius `r > 0` if and only if `f(r) = 0`. -/
theorem isNullVec_efSphereMeanCurvatureVec_iff (f : ℝ → ℝ) {x : Fin 4 → ℝ} (hr : 0 < x 1) :
    IsNullVec (Lorentzian.efBilinForm 1 (fun _ r ↦ f r) x) (efSphereMeanCurvatureVec f (x 1)) ↔
      f (x 1) = 0 := by
  rw [isNullVec_iff, Lorentzian.efBilinForm_apply, ← Lorentzian.efQuadraticForm_eq_efBilin,
    efQuadraticForm_efSphereMeanCurvatureVec, div_eq_zero_iff]
  simp [hr.ne']

/-- `H` is timelike on the coordinate sphere of radius `r > 0` if and only if `f(r) < 0`. -/
theorem isTimelikeVec_efSphereMeanCurvatureVec_iff (f : ℝ → ℝ) {x : Fin 4 → ℝ} (hr : 0 < x 1) :
    IsTimelikeVec (Lorentzian.efBilinForm 1 (fun _ r ↦ f r) x)
        (efSphereMeanCurvatureVec f (x 1)) ↔
      f (x 1) < 0 := by
  rw [isTimelikeVec_iff, Lorentzian.efBilinForm_apply, ← Lorentzian.efQuadraticForm_eq_efBilin,
    efQuadraticForm_efSphereMeanCurvatureVec]
  exact ⟨fun h ↦ by
      have hm := mul_neg_of_neg_of_pos h (pow_pos hr 2)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')] at hm
      linarith,
    fun h ↦ div_neg_of_neg_of_pos (by linarith) (pow_pos hr 2)⟩

private lemma riemannianTotalVolume_withMetric_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = g₂.inner x v w) :
    riemannianTotalVolume I (WithMetric g₁) = riemannianTotalVolume I (WithMetric g₂) := by
  let e : WithMetric g₁ ≃ₜ WithMetric g₂ :=
    (WithMetric.homeomorph g₁).trans (WithMetric.homeomorph g₂).symm
  have he : (⇑e : WithMetric g₁ → WithMetric g₂) =
      WithMetric.toWithMetric g₂ ∘ WithMetric.ofWithMetric := by
    ext x
    simp [e]
  have hd : ∀ x : WithMetric g₁,
      HasMFDerivAt I I e x (ContinuousLinearMap.id ℝ (TangentSpace I x)) := fun x ↦ by
    rw [he, ← ContinuousLinearMap.id_comp (ContinuousLinearMap.id ℝ (TangentSpace I x))]
    exact (WithMetric.hasMFDerivAt_toWithMetric x.ofWithMetric).comp x
      (WithMetric.hasMFDerivAt_ofWithMetric x)
  have hmf (y : WithMetric g₁) (u : TangentSpace I y) :
      mfderiv I I WithMetric.ofWithMetric (e y) u = u :=
    WithMetric.mfderiv_ofWithMetric_apply (e y) u
  apply e.riemannianTotalVolume_eq
  intro x v w
  rw [WithMetric.inner_def (g := g₂) (e x), WithMetric.inner_def (g := g₁) x v w,
    (hd x).mfderiv]
  change g₂.inner (e x).ofWithMetric (mfderiv I I WithMetric.ofWithMetric (e x) v)
      (mfderiv I I WithMetric.ofWithMetric (e x) w) =
    g₁.inner x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x v)
      (mfderiv I I WithMetric.ofWithMetric x w)
  rw [hmf x v, hmf x w, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  have hex : (e x).ofWithMetric = x.ofWithMetric := by simp [e]
  rw [hex]
  exact (hinner x.ofWithMetric v w).symm

/-- The total Riemannian surface area of the round $2$-sphere of radius `r > 0` is `4π r²`. -/
theorem roundSphereTwo_area {r : ℝ} (hr : 0 < r) :
    riemannianTotalVolume (𝓡 2)
        (WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr)) =
      4 * Real.pi * r ^ 2 := by
  let g₀ := (sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
    (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hvol₀ : riemannianTotalVolume (𝓡 2) (WithMetric g₀) = 4 * Real.pi := by
    have hiso : riemannianTotalVolume (𝓡 2) (WithMetric g₀) =
        riemannianTotalVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      apply (WithMetric.homeomorph g₀).riemannianTotalVolume_eq
      intro x v w
      rw [WithMetric.coe_homeomorph, WithMetric.inner_def x v w,
        ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
        inner_tangentSpace_sphere]
    rw [hiso, riemannianTotalVolume_sphere_eq_roundSphereVolume,
      roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
    have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt_ne]; ring
  let g₁ := g₀.rescale (fun _ ↦ r ^ 2) contMDiff_const (fun _ ↦ pow_pos hr 2)
  have hvol₁ : riemannianTotalVolume (𝓡 2) (WithMetric g₁) = 4 * Real.pi * r ^ 2 := by
    rw [WithMetric.riemannianTotalVolume_rescale]
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 = 1 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    simp only [hdim, Real.rpow_one, integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
      hvol₀]
  rw [← hvol₁]
  refine riemannianTotalVolume_withMetric_eq _ _ fun x v w ↦ ?_
  rw [sphereRoundMetricOfRadius_inner hr, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]

/-- Algebraic spherical-symmetry reduction outside the horizon:
`(1 / 8π) · (4π r²) · (2 / r - 2 √|f(r)| / r) = r (1 - √|f(r)|)`. -/
theorem sphericallySymmetric_qlm_formula_outside (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (1 / (8 * Real.pi)) * (4 * Real.pi * r ^ 2) * (2 / r - 2 * Real.sqrt |f r| / r) =
      r * (1 - Real.sqrt |f r|) := by
  field_simp [hr.ne', Real.pi_ne_zero]; ring

/-- Algebraic spherical-symmetry reduction inside the horizon:
`(1 / 8π) · (4π r²) · (2 / r + 2 √|f(r)| / r) = r (1 + √|f(r)|)`. -/
theorem sphericallySymmetric_qlm_formula_inside (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (1 / (8 * Real.pi)) * (4 * Real.pi * r ^ 2) * (2 / r + 2 * Real.sqrt |f r| / r) =
      r * (1 + Real.sqrt |f r|) := by
  field_simp [hr.ne', Real.pi_ne_zero]; ring

/-- Evaluation of the constant-`τ` Wang–Yau quasi-local energy `spacelikeQLE` on the round
$2$-sphere of radius `r > 0` with `|H₀| = 2 / r` and `|H| = 2 √|f(r)| / r` outside the horizon
gives `r (1 - √|f(r)|)`. -/
theorem roundSphereTwo_constant_qlm_outside (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    spacelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr))
        (fun _ ↦ 2 / r) (fun _ ↦ 2 * Real.sqrt |f r| / r) (fun _ ↦ c) 0 0 =
      r * (1 - Real.sqrt |f r|) := by
  have h0 : ∀ _ : WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
      (n := 2) r hr), 0 ≤ 2 / r := fun _ ↦ div_nonneg zero_le_two hr.le
  have h : ∀ _ : WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
      (n := 2) r hr), 0 ≤ 2 * Real.sqrt |f r| / r :=
    fun _ ↦ div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr.le
  refine (spacelikeQLE_const_eq (𝓡 2) h0 h 0 0 c).trans ?_
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, roundSphereTwo_area hr, ← mul_assoc]
  exact sphericallySymmetric_qlm_formula_outside f hr

/-- Evaluation of the constant-`τ` extended quasi-local energy `timelikeQLE` on the round
$2$-sphere of radius `r > 0` with `|H₀| = 2 / r` and `|H| = 2 √|f(r)| / r` inside the horizon
gives `r (1 + √|f(r)|)`. -/
theorem roundSphereTwo_constant_qlm_inside (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    timelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr))
        (fun _ ↦ 2 / r) (fun _ ↦ 2 * Real.sqrt |f r| / r) 0 0 (fun _ ↦ c) =
      r * (1 + Real.sqrt |f r|) := by
  refine (timelikeQLE_const_eq _ _ 0 0 c).trans ?_
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, roundSphereTwo_area hr, ← mul_assoc]
  exact sphericallySymmetric_qlm_formula_inside f hr

private lemma roundSphereTwo_ef_constant_qlm_outside (f : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (c : ℝ) :
    spacelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1)
        (fun _ ↦ Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x
          (efSphereMeanCurvatureVec f (x 1))|)
        (fun _ ↦ c) 0 0 =
      x 1 * (1 - Real.sqrt |f (x 1)|) := by
  rw [norm_efSphereMeanCurvatureVec f hr, roundSphereTwo_constant_qlm_outside f hr c]

private lemma roundSphereTwo_ef_constant_qlm_inside (f : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (c : ℝ) :
    timelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1)
        (fun _ ↦ Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x
          (efSphereMeanCurvatureVec f (x 1))|)
        0 0 (fun _ ↦ c) =
      x 1 * (1 + Real.sqrt |f (x 1)|) := by
  rw [norm_efSphereMeanCurvatureVec f hr, roundSphereTwo_constant_qlm_inside f hr c]

/-! ### Section 2: Schwarzschild Black Hole (`M > 0`) -/

section Schwarzschild

/-- Quasi-local mass of the coordinate sphere of area radius `r` in a Schwarzschild black hole
spacetime of mass `M`: `r (1 - √(1 - 2M/r))` for `r ≥ 2M` and `r (1 + √(2M/r - 1))` for
`r < 2M`. -/
def schwarzschildQLM (M r : ℝ) : ℝ :=
  if 2 * M ≤ r then r * (1 - Real.sqrt (1 - 2 * M / r))
  else r * (1 + Real.sqrt (2 * M / r - 1))

theorem schwarzschildQLM_def (M r : ℝ) :
    schwarzschildQLM M r =
      if 2 * M ≤ r then r * (1 - Real.sqrt (1 - 2 * M / r))
      else r * (1 + Real.sqrt (2 * M / r - 1)) := rfl

/-- Outside the Schwarzschild horizon (`r ≥ 2M`, `r > 0`), `schwarzschildQLM` agrees with
`r (1 - √|1 - 2M / r|)`. -/
theorem schwarzschildQLM_eq_sub_abs {M r : ℝ} (hr : 0 < r) (hge : 2 * M ≤ r) :
    schwarzschildQLM M r = r * (1 - Real.sqrt |1 - 2 * M / r|) := by
  have hnonneg : 0 ≤ 1 - 2 * M / r := by rw [sub_nonneg, div_le_one hr]; exact hge
  simp [schwarzschildQLM_def, hge, abs_of_nonneg hnonneg]

/-- Inside or on the Schwarzschild horizon (`0 < r ≤ 2M`), `schwarzschildQLM` agrees with
`r (1 + √|1 - 2M / r|)`. -/
theorem schwarzschildQLM_eq_add_abs {M r : ℝ} (hr : 0 < r) (hle : r ≤ 2 * M) :
    schwarzschildQLM M r = r * (1 + Real.sqrt |1 - 2 * M / r|) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp [schwarzschildQLM_def, div_self hr.ne']
  · have hneg : 1 - 2 * M / r < 0 := by rw [sub_neg, one_lt_div hr]; exact hlt
    simp [schwarzschildQLM_def, not_le.mpr hlt, abs_of_neg hneg]

/-- At the Schwarzschild event horizon `r = 2M` (`M > 0`), `schwarzschildQLM M (2M) = 2M`. -/
@[simp]
theorem schwarzschildQLM_horizon {M : ℝ} (hM : 0 < M) :
    schwarzschildQLM M (2 * M) = 2 * M := by
  simp [schwarzschildQLM_def, div_self (by positivity : 2 * M ≠ 0)]

/-- Outside the Schwarzschild horizon (`r ≥ 2M`, `r > 0`), the constant-`τ` Wang–Yau quasi-local
energy `spacelikeQLE` evaluated on the round $2$-sphere of area radius `r` using the
Eddington–Finkelstein mean curvature norm `|H|` equals `schwarzschildQLM M r`. -/
theorem roundSphereTwo_constant_qlm_schwarzschild_outside {M : ℝ} {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (hge : 2 * M ≤ x 1) (c : ℝ) :
    let f : ℝ → ℝ := fun r ↦ 1 - 2 * M / r
    let absH : ℝ := Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x
      (efSphereMeanCurvatureVec f (x 1))|
    spacelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1) (fun _ ↦ absH) (fun _ ↦ c) 0 0 =
      schwarzschildQLM M (x 1) := by
  dsimp only
  rw [roundSphereTwo_ef_constant_qlm_outside (fun r ↦ 1 - 2 * M / r) hr c,
    schwarzschildQLM_eq_sub_abs hr hge]

/-- Inside or on the Schwarzschild horizon (`0 < r ≤ 2M`), the constant-`τ` extended quasi-local
energy `timelikeQLE` evaluated on the round $2$-sphere of area radius `r` using the
Eddington–Finkelstein mean curvature norm `|H|` equals `schwarzschildQLM M r`. -/
theorem roundSphereTwo_constant_qlm_schwarzschild_inside {M : ℝ} {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (hle : x 1 ≤ 2 * M) (c : ℝ) :
    let f : ℝ → ℝ := fun r ↦ 1 - 2 * M / r
    let absH : ℝ := Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ f r) x
      (efSphereMeanCurvatureVec f (x 1))|
    timelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1) (fun _ ↦ absH) 0 0 (fun _ ↦ c) =
      schwarzschildQLM M (x 1) := by
  dsimp only
  rw [roundSphereTwo_ef_constant_qlm_inside (fun r ↦ 1 - 2 * M / r) hr c,
    schwarzschildQLM_eq_add_abs hr hle]

/-- `schwarzschildQLM M` is continuous on `(0, ∞)`. -/
theorem continuousOn_schwarzschildQLM (M : ℝ) :
    ContinuousOn (schwarzschildQLM M) (Ioi 0) := by
  let f₁ : ℝ → ℝ := fun r ↦ r * (1 - Real.sqrt (1 - 2 * M / r))
  let f₂ : ℝ → ℝ := fun r ↦ r * (1 + Real.sqrt (2 * M / r - 1))
  have hf₁ : ContinuousOn f₁ (Ioi 0) :=
    continuousOn_id.mul (continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id
        fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'))))
  have hf₂ : ContinuousOn f₂ (Ioi 0) :=
    continuousOn_id.mul (continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.div continuousOn_id
        fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').sub continuousOn_const)))
  rcases le_or_gt M 0 with hM | hM
  · exact hf₁.congr fun r hr ↦ by
      simp [schwarzschildQLM_def, show 2 * M ≤ r by linarith [hr.out], f₁]
  · intro r hr
    rcases lt_trichotomy r (2 * M) with hlt | hEq | hgt
    · refine ((hf₂.continuousAt (Ioi_mem_nhds hr)).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hr hlt] with s hs
      simp [schwarzschildQLM_def, not_le.mpr hs.2, f₂]
    · subst hEq
      have h2M : (2 * M : ℝ) ∈ Ioi 0 := Set.mem_Ioi.mpr (by positivity)
      have heq_f₁ : f₁ (2 * M) = schwarzschildQLM M (2 * M) := by
        simp [f₁, schwarzschildQLM_horizon hM, div_self h2M.ne']
      have heq_f₂ : f₂ (2 * M) = schwarzschildQLM M (2 * M) := by
        simp [f₂, schwarzschildQLM_horizon hM, div_self h2M.ne']
      refine (continuousAt_of_left_right (hf₂.continuousAt (Ioi_mem_nhds h2M))
        (hf₁.continuousAt (Ioi_mem_nhds h2M)) heq_f₂ heq_f₁ ?_ ?_).continuousWithinAt
      · filter_upwards [mem_nhdsWithin_Iic_Ioc h2M] with s hs
        rcases hs.2.eq_or_lt with rfl | hslt
        · exact heq_f₂.symm
        · simp [schwarzschildQLM_def, not_le.mpr hslt, f₂]
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 2 * M ≤ s)
        simp [schwarzschildQLM_def, hs, f₁]
    · refine ((hf₁.continuousAt (Ioi_mem_nhds hr)).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [schwarzschildQLM_def, hs.le, f₁]

private lemma tendsto_one_sub_sqrt_div_sqrt_zero {g : ℝ → ℝ} {a : ℝ} {l : Filter ℝ}
    (hg_tend : Tendsto g l (𝓝[>] 0)) (hg_pos : ∀ᶠ r in l, 0 < g r)
    (ha_pos : 0 < a) (hsqrt_num : Tendsto Real.sqrt l (𝓝 (Real.sqrt a))) :
    Tendsto (fun r ↦ 1 - Real.sqrt r / Real.sqrt (g r)) l atBot := by
  have hden_tend : Tendsto (fun r ↦ Real.sqrt (g r)) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hg_pos.mono fun _ hr ↦ Real.sqrt_pos.mpr hr⟩
    have h0 : Tendsto (fun r ↦ Real.sqrt (g r)) l (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_nhdsWithin_iff.mp hg_tend).1
    rwa [Real.sqrt_zero] at h0
  have hinv : Tendsto (fun r ↦ (Real.sqrt (g r))⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_tend
  have hquot : Tendsto (fun r ↦ Real.sqrt r / Real.sqrt (g r)) l atTop := by
    simpa only [div_eq_mul_inv] using Tendsto.pos_mul_atTop
      (Real.sqrt_pos.mpr ha_pos) hsqrt_num hinv
  have hneg : Tendsto (fun r ↦ -(Real.sqrt r / Real.sqrt (g r))) l atBot :=
    tendsto_neg_atTop_atBot.comp hquot
  simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg

/-- Right-hand slope of `schwarzschildQLM M` at the event horizon `r = 2M` tends to `-∞`. -/
theorem tendsto_slope_schwarzschildQLM_horizon_right {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ (schwarzschildQLM M r - 2 * M) / (r - 2 * M))
      (𝓝[>] (2 * M)) atBot := by
  have hev : (fun r ↦ (schwarzschildQLM M r - 2 * M) / (r - 2 * M)) =ᶠ[𝓝[>] (2 * M)]
      fun r ↦ 1 - Real.sqrt r / Real.sqrt (r - 2 * M) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 2 * M < r)
    have hr0 : 0 < r := by linarith
    have hsub : 0 < r - 2 * M := sub_pos.mpr hr
    have hsqrt_sub : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr hsub
    simp only [schwarzschildQLM_def, hr.le, ↓reduceIte]
    have h1 : 1 - 2 * M / r = (r - 2 * M) / r := by field_simp [hr0.ne']
    have h2 : r * Real.sqrt ((r - 2 * M) / r) = Real.sqrt r * Real.sqrt (r - 2 * M) := by
      calc r * Real.sqrt ((r - 2 * M) / r)
          = Real.sqrt (r ^ 2) * Real.sqrt ((r - 2 * M) / r) := by rw [Real.sqrt_sq hr0.le]
        _ = Real.sqrt (r ^ 2 * ((r - 2 * M) / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
        _ = Real.sqrt (r * (r - 2 * M)) := by congr 1; field_simp [hr0.ne']
        _ = Real.sqrt r * Real.sqrt (r - 2 * M) := Real.sqrt_mul hr0.le _
    rw [h1, mul_sub, mul_one, h2]
    have hms := Real.mul_self_sqrt hsub.le
    field_simp [hsub.ne', hsqrt_sub.ne']; linear_combination -Real.sqrt r * hms
  rw [tendsto_congr' hev]
  refine tendsto_one_sub_sqrt_div_sqrt_zero ?_ ?_ (by positivity)
    ((Real.continuous_sqrt.tendsto (2 * M)).mono_left nhdsWithin_le_nhds)
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun r hr ↦ sub_pos.mpr hr⟩
    simpa using ((tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun r : ℝ ↦ r - 2 * M) (𝓝 (2 * M)) (𝓝 (2 * M - 2 * M))).mono_left
      nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr

/-- Left-hand slope of `schwarzschildQLM M` at the event horizon `r = 2M` tends to `-∞`. -/
theorem tendsto_slope_schwarzschildQLM_horizon_left {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ (schwarzschildQLM M r - 2 * M) / (r - 2 * M))
      (𝓝[<] (2 * M)) atBot := by
  have hev : (fun r ↦ (schwarzschildQLM M r - 2 * M) / (r - 2 * M)) =ᶠ[𝓝[<] (2 * M)]
      fun r ↦ 1 - Real.sqrt r / Real.sqrt (2 * M - r) := by
    filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < 2 * M)] with r ⟨hr0, hr⟩
    have hsub : 0 < 2 * M - r := sub_pos.mpr hr
    have hsqrt_sub : 0 < Real.sqrt (2 * M - r) := Real.sqrt_pos.mpr hsub
    simp only [schwarzschildQLM_def, not_le.mpr hr, ↓reduceIte]
    have h1 : 2 * M / r - 1 = (2 * M - r) / r := by field_simp [hr0.ne']
    have h2 : r * Real.sqrt ((2 * M - r) / r) = Real.sqrt r * Real.sqrt (2 * M - r) := by
      calc r * Real.sqrt ((2 * M - r) / r)
          = Real.sqrt (r ^ 2) * Real.sqrt ((2 * M - r) / r) := by rw [Real.sqrt_sq hr0.le]
        _ = Real.sqrt (r ^ 2 * ((2 * M - r) / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
        _ = Real.sqrt (r * (2 * M - r)) := by congr 1; field_simp [hr0.ne']
        _ = Real.sqrt r * Real.sqrt (2 * M - r) := Real.sqrt_mul hr0.le _
    rw [h1, mul_add, mul_one, h2]
    have hms := Real.mul_self_sqrt hsub.le
    field_simp [sub_ne_zero.mpr hr.ne, hsqrt_sub.ne']; linear_combination Real.sqrt r * hms
  rw [tendsto_congr' hev]
  refine tendsto_one_sub_sqrt_div_sqrt_zero ?_ ?_ (by positivity)
    ((Real.continuous_sqrt.tendsto (2 * M)).mono_left nhdsWithin_le_nhds)
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun r hr ↦ sub_pos.mpr hr⟩
    simpa using ((tendsto_const_nhds.sub tendsto_id :
      Tendsto (fun r : ℝ ↦ 2 * M - r) (𝓝 (2 * M)) (𝓝 (2 * M - 2 * M))).mono_left
      nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr

/-- Radius `r_{\max} = (1 + 1/\sqrt{2})M` where `schwarzschildQLM M` attains its global maximum. -/
def schwarzschildMaxRadius (M : ℝ) : ℝ :=
  (1 + 1 / Real.sqrt 2) * M

/-- For `M > 0`, `schwarzschildMaxRadius M` lies strictly inside the trapped region `(0, 2M)`. -/
theorem schwarzschildMaxRadius_mem_trapped {M : ℝ} (hM : 0 < M) :
    0 < schwarzschildMaxRadius M ∧ schwarzschildMaxRadius M < 2 * M := by
  have hs2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h1 : 0 < 1 + 1 / Real.sqrt 2 := by positivity
  have h2 : 1 + 1 / Real.sqrt 2 < 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hs2
    linarith
  rw [schwarzschildMaxRadius]
  exact ⟨mul_pos h1 hM, by nlinarith⟩

/-- At `r = (1 + 1/\sqrt{2})M` (`M > 0`), `schwarzschildQLM` equals `(1 + \sqrt{2})M`. -/
theorem schwarzschildQLM_at_maxRadius {M : ℝ} (hM : 0 < M) :
    schwarzschildQLM M (schwarzschildMaxRadius M) = (1 + Real.sqrt 2) * M := by
  have hmem := schwarzschildMaxRadius_mem_trapped hM
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp only [schwarzschildQLM_def, not_le.mpr hmem.2, ↓reduceIte]
  have hrad : 2 * M / schwarzschildMaxRadius M - 1 = (Real.sqrt 2 - 1) ^ 2 := by
    rw [schwarzschildMaxRadius]; field_simp [hmem.1.ne', hs2.ne']; nlinarith [hsq]
  have hs1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [hrad, Real.sqrt_sq (by linarith), schwarzschildMaxRadius]
  field_simp [hs2.ne']; nlinarith [hsq]

/-- Strict global maximality: for all `r > 0` with `r ≠ (1 + 1/\sqrt{2})M`,
`schwarzschildQLM M r < (1 + \sqrt{2})M`. -/
theorem schwarzschildQLM_lt_max {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hne : r ≠ schwarzschildMaxRadius M) :
    schwarzschildQLM M r < (1 + Real.sqrt 2) * M := by
  have hs1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rcases le_or_gt (2 * M) r with hge | hlt
  · simp only [schwarzschildQLM_def, hge, ↓reduceIte]
    have hnonneg : 0 ≤ 1 - 2 * M / r := by rw [sub_nonneg, div_le_one hr]; exact hge
    rw [rationalize_one_sub_sqrt hnonneg,
      show r * (1 - (1 - 2 * M / r)) = 2 * M by field_simp [hr.ne']; ring]
    have hle2M : 2 * M / (1 + Real.sqrt (1 - 2 * M / r)) ≤ 2 * M :=
      div_le_self (by positivity) (by linarith [Real.sqrt_nonneg (1 - 2 * M / r)])
    nlinarith
  · simp only [schwarzschildQLM_def, not_le.mpr hlt, ↓reduceIte]
    set u : ℝ := Real.sqrt (2 * M / r - 1)
    have hrad_pos : 0 < 2 * M / r - 1 := by rw [sub_pos, one_lt_div hr]; exact hlt
    have hu_sq : u ^ 2 = 2 * M / r - 1 := Real.sq_sqrt hrad_pos.le
    have hpos' : 0 < 1 + u ^ 2 := by positivity
    have h2M : 2 * M = r * (1 + u ^ 2) := by
      have : 1 + u ^ 2 = 2 * M / r := by linarith
      rw [this, mul_div_cancel₀ _ hr.ne']
    have hr_eq : r = 2 * M / (1 + u ^ 2) := by rw [h2M, mul_div_cancel_right₀ _ hpos'.ne']
    have hdiff : (1 + Real.sqrt 2) * M - r * (1 + u) =
        M * (1 + Real.sqrt 2) * (u - (Real.sqrt 2 - 1)) ^ 2 / (1 + u ^ 2) := by
      rw [hr_eq]; field_simp [hpos'.ne']; nlinarith [hsq]
    have hu_ne : u ≠ Real.sqrt 2 - 1 := by
      intro heq; apply hne
      rw [hr_eq, heq, schwarzschildMaxRadius]
      have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
      have hden1 : 1 + (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by positivity
      field_simp [hs2_ne, hden1]; nlinarith [hsq]
    have : 0 < (u - (Real.sqrt 2 - 1)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)
    linarith [show 0 < M * (1 + Real.sqrt 2) * (u - (Real.sqrt 2 - 1)) ^ 2 / (1 + u ^ 2) by
      positivity]

/-- Global maximum bound: `schwarzschildQLM M r ≤ (1 + \sqrt{2})M` for all `r > 0` (`M > 0`). -/
theorem schwarzschildQLM_le_max {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    schwarzschildQLM M r ≤ (1 + Real.sqrt 2) * M := by
  rcases eq_or_ne r (schwarzschildMaxRadius M) with rfl | hne
  · exact (schwarzschildQLM_at_maxRadius hM).le
  · exact (schwarzschildQLM_lt_max hM hr hne).le

/-- As `r → 0^+`, `schwarzschildQLM M r → 0` (`M > 0`). -/
theorem tendsto_schwarzschildQLM_zero_right {M : ℝ} (hM : 0 < M) :
    Tendsto (schwarzschildQLM M) (𝓝[>] 0) (𝓝 0) := by
  have hev : schwarzschildQLM M =ᶠ[𝓝[>] 0] fun r ↦ r + Real.sqrt (2 * M * r - r ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * M)] with r ⟨hr0, hr⟩
    simp only [schwarzschildQLM_def, not_le.mpr hr, ↓reduceIte]
    have hmul : r * Real.sqrt (2 * M / r - 1) = Real.sqrt (2 * M * r - r ^ 2) := by
      calc r * Real.sqrt (2 * M / r - 1)
          = Real.sqrt (r ^ 2) * Real.sqrt (2 * M / r - 1) := by rw [Real.sqrt_sq hr0.le]
        _ = Real.sqrt (r ^ 2 * (2 * M / r - 1)) := (Real.sqrt_mul (sq_nonneg r) _).symm
        _ = Real.sqrt (2 * M * r - r ^ 2) := by congr 1; field_simp [hr0.ne']
    rw [mul_add, mul_one, hmul]
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun r : ℝ ↦ r + Real.sqrt (2 * M * r - r ^ 2)) :=
    continuous_id.add (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).sub
      (continuous_id.pow 2)))
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `r → +∞`, `schwarzschildQLM M r → M`. -/
theorem tendsto_schwarzschildQLM_atTop (M : ℝ) :
    Tendsto (schwarzschildQLM M) atTop (𝓝 M) := by
  have hev : schwarzschildQLM M =ᶠ[atTop]
      fun r ↦ 2 * M / (1 + Real.sqrt (1 - 2 * M / r)) := by
    filter_upwards [eventually_ge_atTop (max (2 * M) 1)] with r hr
    have hge : 2 * M ≤ r := (le_max_left _ _).trans hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hr)
    simp only [schwarzschildQLM_def, hge, ↓reduceIte]
    have hnonneg : 0 ≤ 1 - 2 * M / r := by rw [sub_nonneg, div_le_one hr0]; exact hge
    rw [rationalize_one_sub_sqrt hnonneg,
      show r * (1 - (1 - 2 * M / r)) = 2 * M by field_simp [hr0.ne']; ring]
  rw [tendsto_congr' hev]
  have hdiv : Tendsto (fun r : ℝ ↦ 2 * M / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun r : ℝ ↦ 1 - 2 * M / r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiv
  have hsqrt : Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r)) atTop (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp hsub
    rwa [Real.sqrt_one] at h1
  have hden : Tendsto (fun r ↦ 1 + Real.sqrt (1 - 2 * M / r)) atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using tendsto_const_nhds (x := (1 : ℝ)).add hsqrt
  have hlim : Tendsto (fun r ↦ 2 * M / (1 + Real.sqrt (1 - 2 * M / r))) atTop (𝓝 (2 * M / 2)) :=
    Tendsto.div (tendsto_const_nhds (x := 2 * M)) hden two_ne_zero
  simpa [mul_div_cancel_left₀ M two_ne_zero] using hlim

end Schwarzschild

/-! ### Section 3: Reissner–Nordström & Extremal Reissner–Nordström (`0 < |Q| ≤ M`) -/

section ReissnerNordstrom

/-- Outer horizon radius `r_+ = M + √(M² - Q²)` of a Reissner–Nordström black hole. -/
def rnOuterHorizon (M Q : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - Q ^ 2)

/-- Inner (Cauchy) horizon radius `r_- = M - √(M² - Q²)` of a Reissner–Nordström black hole. -/
def rnInnerHorizon (M Q : ℝ) : ℝ :=
  M - Real.sqrt (M ^ 2 - Q ^ 2)

/-- Lapse function `f_{RN}(r) = 1 - 2M/r + Q²/r²` of a Reissner–Nordström spacetime. -/
def rnLapse (M Q r : ℝ) : ℝ :=
  1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- Quasi-local mass of the coordinate sphere of area radius `r` in a Reissner–Nordström
spacetime of mass `M` and charge `Q` (with the middle branch domain `r_- ≤ r ≤ r_+`). -/
def rnQLM (M Q r : ℝ) : ℝ :=
  if rnOuterHorizon M Q ≤ r then r * (1 - Real.sqrt (rnLapse M Q r))
  else if rnInnerHorizon M Q ≤ r then r * (1 + Real.sqrt (-rnLapse M Q r))
  else r * (1 - Real.sqrt (rnLapse M Q r))

theorem rnOuterHorizon_def (M Q : ℝ) :
    rnOuterHorizon M Q = M + Real.sqrt (M ^ 2 - Q ^ 2) := rfl

theorem rnInnerHorizon_def (M Q : ℝ) :
    rnInnerHorizon M Q = M - Real.sqrt (M ^ 2 - Q ^ 2) := rfl

theorem rnLapse_def (M Q r : ℝ) :
    rnLapse M Q r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := rfl

/-- Factorization `f_{RN}(r) = (r - r_-)(r - r_+) / r²` for `|Q| ≤ M` and `r ≠ 0`. -/
theorem rnLapse_eq_mul_horizons {M Q r : ℝ} (hQ : |Q| ≤ M) (hr : r ≠ 0) :
    rnLapse M Q r = (r - rnInnerHorizon M Q) * (r - rnOuterHorizon M Q) / r ^ 2 := by
  have hMQ : 0 ≤ M ^ 2 - Q ^ 2 := by nlinarith [abs_le.mp hQ]
  have hsq : Real.sqrt (M ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - Q ^ 2 := Real.sq_sqrt hMQ
  rw [rnLapse_def, rnInnerHorizon_def, rnOuterHorizon_def]
  field_simp [hr]
  nlinarith [hsq]

/-- For `0 < M`, `|Q| < M`, and `Q ≠ 0`, the inner horizon is strictly positive: `0 < r_-`. -/
theorem rnInnerHorizon_pos {M Q : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) :
    0 < rnInnerHorizon M Q := by
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ0
  have hMQ : 0 ≤ M ^ 2 - Q ^ 2 := by nlinarith [abs_lt.mp hQ]
  have hlt : Real.sqrt (M ^ 2 - Q ^ 2) < M := by
    calc Real.sqrt (M ^ 2 - Q ^ 2) < Real.sqrt (M ^ 2) := Real.sqrt_lt_sqrt hMQ (by linarith)
      _ = M := Real.sqrt_sq hM.le
  rw [rnInnerHorizon_def]; linarith

/-- For `|Q| < M`, `r_- < M`. -/
theorem rnInnerHorizon_lt_mass {M Q : ℝ} (hQ : |Q| < M) :
    rnInnerHorizon M Q < M := by
  have hMQ : 0 < M ^ 2 - Q ^ 2 := by nlinarith [abs_lt.mp hQ]
  rw [rnInnerHorizon_def]; linarith [Real.sqrt_pos.mpr hMQ]

/-- For `|Q| < M`, `M < r_+`. -/
theorem mass_lt_rnOuterHorizon {M Q : ℝ} (hQ : |Q| < M) :
    M < rnOuterHorizon M Q := by
  have hMQ : 0 < M ^ 2 - Q ^ 2 := by nlinarith [abs_lt.mp hQ]
  rw [rnOuterHorizon_def]; linarith [Real.sqrt_pos.mpr hMQ]

/-- For `0 < M`, `|Q| < M`, and `Q ≠ 0`, `r_+ < 2M`. -/
theorem rnOuterHorizon_lt_two_mul_mass {M Q : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) :
    rnOuterHorizon M Q < 2 * M := by
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ0
  have hMQ : 0 ≤ M ^ 2 - Q ^ 2 := by nlinarith [abs_lt.mp hQ]
  have hlt : Real.sqrt (M ^ 2 - Q ^ 2) < M := by
    calc Real.sqrt (M ^ 2 - Q ^ 2) < Real.sqrt (M ^ 2) := Real.sqrt_lt_sqrt hMQ (by linarith)
      _ = M := Real.sqrt_sq hM.le
  rw [rnOuterHorizon_def]; linarith

/-- Inside the inner horizon (`0 < r < r_-`), `rnLapse M Q r > 0` (spacelike mean curvature). -/
theorem rnLapse_pos_of_lt_innerHorizon {M Q r : ℝ} (hQ : |Q| ≤ M) (hr : 0 < r)
    (hlt : r < rnInnerHorizon M Q) :
    0 < rnLapse M Q r := by
  have hle : rnInnerHorizon M Q ≤ rnOuterHorizon M Q := by
    rw [rnInnerHorizon_def, rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
  rw [rnLapse_eq_mul_horizons hQ hr.ne']
  exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hlt.trans_le hle)))
    (pow_pos hr 2)

/-- Between the inner and outer horizons (`r_- < r < r_+`), `rnLapse M Q r < 0` (timelike mean
curvature / trapped region). -/
theorem rnLapse_neg_of_between_horizons {M Q r : ℝ} (hQ : |Q| ≤ M)
    (hgt : rnInnerHorizon M Q < r) (hlt : r < rnOuterHorizon M Q) :
    rnLapse M Q r < 0 := by
  have hM : 0 ≤ M := (abs_nonneg Q).trans hQ
  have hr_nonneg : 0 ≤ rnInnerHorizon M Q := by
    rw [rnInnerHorizon_def]
    have hMQ : 0 ≤ M ^ 2 - Q ^ 2 := by nlinarith [abs_le.mp hQ]
    have hle : Real.sqrt (M ^ 2 - Q ^ 2) ≤ M := by
      calc Real.sqrt (M ^ 2 - Q ^ 2) ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = M := Real.sqrt_sq hM
    linarith
  have hr : 0 < r := hr_nonneg.trans_lt hgt
  rw [rnLapse_eq_mul_horizons hQ hr.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (sub_neg.mpr hlt))
    (pow_pos hr 2)

/-- Outside the outer horizon (`r_+ < r`), `rnLapse M Q r > 0` (spacelike mean curvature). -/
theorem rnLapse_pos_of_gt_outerHorizon {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| ≤ M)
    (hgt : rnOuterHorizon M Q < r) :
    0 < rnLapse M Q r := by
  have hle : rnInnerHorizon M Q ≤ rnOuterHorizon M Q := by
    rw [rnInnerHorizon_def, rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
  have hr : 0 < r := by
    have : 0 < rnOuterHorizon M Q := by
      rw [rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
    exact this.trans hgt
  rw [rnLapse_eq_mul_horizons hQ hr.ne']
  exact div_pos (mul_pos (sub_pos.mpr (hle.trans_lt hgt)) (sub_pos.mpr hgt)) (pow_pos hr 2)

private lemma rnLapse_lt_one_of_gt_outerHorizon {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M)
    (hgt : rnOuterHorizon M Q < r) :
    rnLapse M Q r < 1 := by
  have hr : 0 < r := (hM.trans (mass_lt_rnOuterHorizon hQ)).trans hgt
  have hrM : M < r := (mass_lt_rnOuterHorizon hQ).trans hgt
  have hQ2 : Q ^ 2 < M ^ 2 := by nlinarith [abs_lt.mp hQ]
  rw [rnLapse_def]
  have hid : 2 * M / r - Q ^ 2 / r ^ 2 = (2 * M * r - Q ^ 2) / r ^ 2 := by
    field_simp [hr.ne']
  have hsub : 0 < 2 * M / r - Q ^ 2 / r ^ 2 := by
    rw [hid]; exact div_pos (by nlinarith) (pow_pos hr 2)
  linarith

/-- At the inner horizon `r = r_- > 0`, `rnQLM M Q r_- = r_-`. -/
@[simp]
theorem rnQLM_innerHorizon {M Q : ℝ} (hM : 0 < M) (hQ : |Q| ≤ M) (hQ0 : Q ≠ 0) :
    rnQLM M Q (rnInnerHorizon M Q) = rnInnerHorizon M Q := by
  have hr : 0 < rnInnerHorizon M Q := by
    rcases hQ.eq_or_lt with rfl | hlt
    · rw [rnInnerHorizon_def, sq_abs, sub_self, Real.sqrt_zero, sub_zero]; exact hM
    · exact rnInnerHorizon_pos hM hlt hQ0
  have hlapse : rnLapse M Q (rnInnerHorizon M Q) = 0 := by
    rw [rnLapse_eq_mul_horizons hQ hr.ne', sub_self, zero_mul, zero_div]
  rw [rnQLM]
  by_cases h1 : rnOuterHorizon M Q ≤ rnInnerHorizon M Q <;> simp [h1, hlapse]

/-- At the outer horizon `r = r_+`, `rnQLM M Q r_+ = r_+`. -/
@[simp]
theorem rnQLM_outerHorizon {M Q : ℝ} (hM : 0 < M) (hQ : |Q| ≤ M) :
    rnQLM M Q (rnOuterHorizon M Q) = rnOuterHorizon M Q := by
  have hr : 0 < rnOuterHorizon M Q := by
    rw [rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
  have hlapse : rnLapse M Q (rnOuterHorizon M Q) = 0 := by
    rw [rnLapse_eq_mul_horizons hQ hr.ne', sub_self, mul_zero, zero_div]
  simp [rnQLM, hlapse]

/-- For `|Q| = M` (extremal Reissner–Nordström) and `0 < r`, `rnQLM M Q r` simplifies to `M` for
`r ≥ M` and `2r - M` for `0 < r < M`. -/
theorem rnQLM_extremal_eq {M Q r : ℝ} (hQ : |Q| = M) (hr : 0 < r) :
    rnQLM M Q r = if M ≤ r then M else 2 * r - M := by
  have hrp : rnOuterHorizon M Q = M := by
    rw [rnOuterHorizon_def, ← hQ, sq_abs, sub_self, Real.sqrt_zero, add_zero]
  have hrm : rnInnerHorizon M Q = M := by
    rw [rnInnerHorizon_def, ← hQ, sq_abs, sub_self, Real.sqrt_zero, sub_zero]
  have hlapse : rnLapse M Q r = ((r - M) / r) ^ 2 := by
    rw [rnLapse_def, ← hQ, ← sq_abs]; field_simp [hr.ne']; ring
  rw [rnQLM, hrp, hrm]
  rcases le_or_gt M r with hge | hlt
  · simp only [hge, ↓reduceIte, hlapse, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hge) hr.le)]
    field_simp [hr.ne']; ring
  · simp only [not_le.mpr hlt, ↓reduceIte]
    have hlapse' : rnLapse M Q r = ((M - r) / r) ^ 2 := by rw [hlapse]; ring
    rw [hlapse', Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hlt.le) hr.le)]
    field_simp [hr.ne']; ring

/-- Outside or on the outer Reissner–Nordström horizon (`r ≥ r_+`, `|Q| ≤ M`, `r > 0`),
`rnQLM M Q r` agrees with `r (1 - √|f_{RN}(r)|)`. -/
theorem rnQLM_eq_sub_abs_of_ge_outerHorizon {M Q r : ℝ} (hQ : |Q| ≤ M) (hr : 0 < r)
    (hge : rnOuterHorizon M Q ≤ r) :
    rnQLM M Q r = r * (1 - Real.sqrt |rnLapse M Q r|) := by
  have hhor : rnInnerHorizon M Q ≤ rnOuterHorizon M Q := by
    rw [rnInnerHorizon_def, rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
  have hlapse : 0 ≤ rnLapse M Q r := by
    rw [rnLapse_eq_mul_horizons hQ hr.ne']
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hhor.trans hge)) (sub_nonneg.mpr hge))
      (sq_nonneg r)
  simp [rnQLM, hge, abs_of_nonneg hlapse]

/-- Between the inner and outer Reissner–Nordström horizons (`r_- ≤ r ≤ r_+`, `|Q| ≤ M`, `r > 0`),
`rnQLM M Q r` agrees with `r (1 + √|f_{RN}(r)|)`. -/
theorem rnQLM_eq_add_abs_of_between_horizons {M Q r : ℝ} (hQ : |Q| ≤ M) (hr : 0 < r)
    (hge : rnInnerHorizon M Q ≤ r) (hle : r ≤ rnOuterHorizon M Q) :
    rnQLM M Q r = r * (1 + Real.sqrt |rnLapse M Q r|) := by
  rcases hle.eq_or_lt with rfl | hlt
  · have hlapse : rnLapse M Q (rnOuterHorizon M Q) = 0 := by
      rw [rnLapse_eq_mul_horizons hQ hr.ne', sub_self, mul_zero, zero_div]
    simp [rnQLM, hlapse]
  · have hlapse : rnLapse M Q r ≤ 0 := by
      rw [rnLapse_eq_mul_horizons hQ hr.ne']
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr hle)) (sq_nonneg r)
    simp [rnQLM, not_le.mpr hlt, hge, abs_of_nonpos hlapse]

/-- Inside or on the inner Reissner–Nordström horizon (`0 < r ≤ r_-`, `|Q| ≤ M`), `rnQLM M Q r`
agrees with `r (1 - √|f_{RN}(r)|)`. -/
theorem rnQLM_eq_sub_abs_of_le_innerHorizon {M Q r : ℝ} (hQ : |Q| ≤ M) (hr : 0 < r)
    (hle : r ≤ rnInnerHorizon M Q) :
    rnQLM M Q r = r * (1 - Real.sqrt |rnLapse M Q r|) := by
  have hhor : rnInnerHorizon M Q ≤ rnOuterHorizon M Q := by
    rw [rnInnerHorizon_def, rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
  have hlapse : 0 ≤ rnLapse M Q r := by
    rw [rnLapse_eq_mul_horizons hQ hr.ne']
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (sub_nonpos.mpr (hle.trans hhor))) (sq_nonneg r)
  rcases hle.eq_or_lt with rfl | hlt
  · have hl0 : rnLapse M Q (rnInnerHorizon M Q) = 0 := by
      rw [rnLapse_eq_mul_horizons hQ hr.ne', sub_self, zero_mul, zero_div]
    rw [rnQLM]
    split_ifs <;> simp [hl0]
  · simp [rnQLM, not_le.mpr (hlt.trans_le hhor), not_le.mpr hlt, abs_of_nonneg hlapse]

/-- Outside the outer Reissner–Nordström horizon (`r ≥ r_+`, `|Q| ≤ M`), constant-`τ`
`spacelikeQLE` on the round $2$-sphere of radius `r` equals `rnQLM M Q r`. -/
theorem roundSphereTwo_constant_qlm_rn_outside {M Q : ℝ} (hQ : |Q| ≤ M) {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (hge : rnOuterHorizon M Q ≤ x 1) (c : ℝ) :
    let absH : ℝ := Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ rnLapse M Q r) x
      (efSphereMeanCurvatureVec (rnLapse M Q) (x 1))|
    spacelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1) (fun _ ↦ absH) (fun _ ↦ c) 0 0 =
      rnQLM M Q (x 1) := by
  dsimp only
  rw [roundSphereTwo_ef_constant_qlm_outside (rnLapse M Q) hr c,
    rnQLM_eq_sub_abs_of_ge_outerHorizon hQ hr hge]

/-- Between the inner and outer Reissner–Nordström horizons (`r_- ≤ r ≤ r_+`, `|Q| ≤ M`),
constant-`τ` `timelikeQLE` on the round $2$-sphere of radius `r` equals `rnQLM M Q r`. -/
theorem roundSphereTwo_constant_qlm_rn_between_horizons {M Q : ℝ} (hQ : |Q| ≤ M) {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (hge : rnInnerHorizon M Q ≤ x 1) (hle : x 1 ≤ rnOuterHorizon M Q) (c : ℝ) :
    let absH : ℝ := Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ rnLapse M Q r) x
      (efSphereMeanCurvatureVec (rnLapse M Q) (x 1))|
    timelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1) (fun _ ↦ absH) 0 0 (fun _ ↦ c) =
      rnQLM M Q (x 1) := by
  dsimp only
  rw [roundSphereTwo_ef_constant_qlm_inside (rnLapse M Q) hr c,
    rnQLM_eq_add_abs_of_between_horizons hQ hr hge hle]

/-- Inside the inner Reissner–Nordström horizon (`0 < r ≤ r_-`, `|Q| ≤ M`), constant-`τ`
`spacelikeQLE` on the round $2$-sphere of radius `r` equals `rnQLM M Q r`. -/
theorem roundSphereTwo_constant_qlm_rn_inside {M Q : ℝ} (hQ : |Q| ≤ M) {x : Fin 4 → ℝ}
    (hr : 0 < x 1) (hle : x 1 ≤ rnInnerHorizon M Q) (c : ℝ) :
    let absH : ℝ := Real.sqrt |Lorentzian.efQuadraticForm 1 (fun _ r ↦ rnLapse M Q r) x
      (efSphereMeanCurvatureVec (rnLapse M Q) (x 1))|
    spacelikeQLE (𝓡 2)
        (M := WithMetric (sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3))
          (n := 2) (x 1) hr))
        (fun _ ↦ 2 / x 1) (fun _ ↦ absH) (fun _ ↦ c) 0 0 =
      rnQLM M Q (x 1) := by
  dsimp only
  rw [roundSphereTwo_ef_constant_qlm_outside (rnLapse M Q) hr c,
    rnQLM_eq_sub_abs_of_le_innerHorizon hQ hr hle]

/-- `rnQLM M Q` is continuous on `(0, ∞)` for `0 < M` and `|Q| ≤ M`. -/
theorem continuousOn_rnQLM {M Q : ℝ} (hM : 0 < M) (hQ : |Q| ≤ M) :
    ContinuousOn (rnQLM M Q) (Ioi 0) := by
  rcases hQ.eq_or_lt with hQeq | hQlt
  · refine ContinuousOn.congr ?_ (fun r hr ↦ rnQLM_extremal_eq hQeq hr)
    let lin : ℝ → ℝ := fun r ↦ 2 * r - M
    have hlin : Continuous lin := (continuous_const.mul continuous_id).sub continuous_const
    intro r _
    rcases lt_trichotomy r M with hlt | hEq | hgt
    · refine (hlin.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [not_le.mpr hs, lin]
    · subst r
      have hite : (if M ≤ M then M else 2 * M - M) = M := by
        split_ifs with h
        · rfl
        · exact absurd le_rfl h
      have heq : lin M = if M ≤ M then M else 2 * M - M := by
        rw [hite]; dsimp only [lin]; ring
      refine (continuousAt_of_left_right
        (f := fun s ↦ if M ≤ s then M else 2 * s - M) (x₀ := M)
        hlin.continuousAt (continuousAt_const (y := M)) heq hite.symm ?_ ?_).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ M)
        rcases hs.eq_or_lt with rfl | hslt
        · exact heq.symm
        · simp [not_le.mpr hslt, lin]
      · filter_upwards [self_mem_nhdsWithin] with s (hs : M ≤ s); simp [hs]
    · refine ((continuousAt_const (y := M)).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [hs.le]
  · let g₁ : ℝ → ℝ := fun r ↦ r * (1 - Real.sqrt (rnLapse M Q r))
    let g₂ : ℝ → ℝ := fun r ↦ r * (1 + Real.sqrt (-rnLapse M Q r))
    have hlapse_cont : ContinuousOn (rnLapse M Q) (Ioi 0) :=
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id
        fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).add (continuousOn_const.div (continuousOn_id.pow 2)
        fun _ hx ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne')
    have hg₁ : ContinuousOn g₁ (Ioi 0) :=
      continuousOn_id.mul (continuousOn_const.sub
        (Real.continuous_sqrt.comp_continuousOn hlapse_cont))
    have hg₂ : ContinuousOn g₂ (Ioi 0) :=
      continuousOn_id.mul (continuousOn_const.add
        (Real.continuous_sqrt.comp_continuousOn hlapse_cont.neg))
    have hlt_hor : rnInnerHorizon M Q < rnOuterHorizon M Q :=
      (rnInnerHorizon_lt_mass hQlt).trans (mass_lt_rnOuterHorizon hQlt)
    have hrp_pos : 0 < rnOuterHorizon M Q := hM.trans (mass_lt_rnOuterHorizon hQlt)
    have hg₁_rp : g₁ (rnOuterHorizon M Q) = rnQLM M Q (rnOuterHorizon M Q) := by
      have : rnLapse M Q (rnOuterHorizon M Q) = 0 := by
        rw [rnLapse_eq_mul_horizons hQ hrp_pos.ne', sub_self, mul_zero, zero_div]
      rw [rnQLM_outerHorizon hM hQ]; simp [g₁, this]
    have hg₂_rp : g₂ (rnOuterHorizon M Q) = rnQLM M Q (rnOuterHorizon M Q) := by
      have : rnLapse M Q (rnOuterHorizon M Q) = 0 := by
        rw [rnLapse_eq_mul_horizons hQ hrp_pos.ne', sub_self, mul_zero, zero_div]
      rw [rnQLM_outerHorizon hM hQ]; simp [g₂, this]
    intro r hr
    rcases lt_trichotomy r (rnInnerHorizon M Q) with hlt_m | hEq_m | hgt_m
    · refine ((hg₁.continuousAt (Ioi_mem_nhds hr)).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hr hlt_m] with s hs
      simp [rnQLM, not_le.mpr (hs.2.trans hlt_hor), not_le.mpr hs.2, g₁]
    · have hrm_pos : 0 < rnInnerHorizon M Q := hEq_m ▸ hr
      rw [hEq_m]
      have hrm_lapse : rnLapse M Q (rnInnerHorizon M Q) = 0 := by
        rw [rnLapse_eq_mul_horizons hQ hrm_pos.ne', sub_self, zero_mul, zero_div]
      have hrm_val : rnQLM M Q (rnInnerHorizon M Q) = rnInnerHorizon M Q := by
        simp [rnQLM, not_le.mpr hlt_hor, hrm_lapse]
      have hg₁_rm : g₁ (rnInnerHorizon M Q) = rnQLM M Q (rnInnerHorizon M Q) := by
        rw [hrm_val]; simp [g₁, hrm_lapse]
      have hg₂_rm : g₂ (rnInnerHorizon M Q) = rnQLM M Q (rnInnerHorizon M Q) := by
        rw [hrm_val]; simp [g₂, hrm_lapse]
      refine (continuousAt_of_left_right (hg₁.continuousAt (Ioi_mem_nhds hrm_pos))
        (hg₂.continuousAt (Ioi_mem_nhds hrm_pos)) hg₁_rm hg₂_rm ?_ ?_).continuousWithinAt
      · filter_upwards [mem_nhdsWithin_Iic_Ioc hrm_pos] with s hs
        rcases hs.2.eq_or_lt with rfl | hslt
        · exact hg₁_rm.symm
        · simp [rnQLM, not_le.mpr (hslt.trans hlt_hor), not_le.mpr hslt, g₁]
      · filter_upwards [mem_nhdsWithin_Ici_Ico hlt_hor] with s hs
        simp [rnQLM, not_le.mpr hs.2, hs.1, g₂]
    · rcases lt_trichotomy r (rnOuterHorizon M Q) with hlt_p | hEq_p | hgt_p
      · refine ((hg₂.continuousAt (Ioi_mem_nhds hr)).congr_of_eventuallyEq ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds hgt_m hlt_p] with s hs
        simp [rnQLM, not_le.mpr hs.2, hs.1.le, g₂]
      · rw [hEq_p]
        refine (continuousAt_of_left_right (hg₂.continuousAt (Ioi_mem_nhds hrp_pos))
          (hg₁.continuousAt (Ioi_mem_nhds hrp_pos)) hg₂_rp hg₁_rp ?_ ?_).continuousWithinAt
        · filter_upwards [mem_nhdsWithin_Iic_Ioc hlt_hor] with s hs
          rcases hs.2.eq_or_lt with rfl | hslt
          · exact hg₂_rp.symm
          · simp [rnQLM, not_le.mpr hslt, hs.1.le, g₂]
        · filter_upwards [self_mem_nhdsWithin] with s (hs : rnOuterHorizon M Q ≤ s)
          simp [rnQLM, hs, g₁]
      · refine ((hg₁.continuousAt (Ioi_mem_nhds hr)).congr_of_eventuallyEq ?_).continuousWithinAt
        filter_upwards [Ioi_mem_nhds hgt_p] with s hs
        simp [rnQLM, hs.le, g₁]

/-- Zero radius `r₀ = Q² / (2M)` of the Reissner–Nordström quasi-local mass. -/
def rnZeroRadius (M Q : ℝ) : ℝ :=
  Q ^ 2 / (2 * M)

/-- For `0 < M`, `|Q| < M`, and `Q ≠ 0`, `0 < r₀ < r_-`. -/
theorem rnZeroRadius_pos_and_lt_innerHorizon {M Q : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) :
    0 < rnZeroRadius M Q ∧ rnZeroRadius M Q < rnInnerHorizon M Q := by
  have hQ2_pos : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ0
  have hQ2_lt : Q ^ 2 < M ^ 2 := by nlinarith [abs_lt.mp hQ]
  have hMQ : 0 < M ^ 2 - Q ^ 2 := sub_pos.mpr hQ2_lt
  refine ⟨div_pos hQ2_pos (by positivity), ?_⟩
  rw [rnZeroRadius, rnInnerHorizon_def]
  have hrhs_pos : 0 < M - Q ^ 2 / (2 * M) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  have hsq_lt : Real.sqrt (M ^ 2 - Q ^ 2) < M - Q ^ 2 / (2 * M) := by
    rw [← Real.sqrt_sq hrhs_pos.le]
    refine Real.sqrt_lt_sqrt hMQ.le ?_
    have h4 : 0 < Q ^ 4 / (4 * M ^ 2) := by positivity
    have hid : (M - Q ^ 2 / (2 * M)) ^ 2 = M ^ 2 - Q ^ 2 + Q ^ 4 / (4 * M ^ 2) := by
      field_simp [hM.ne']; ring
    linarith
  linarith

private lemma rnQLM_lt_zero_of_lt_zeroRadius {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M)
    (hQ0 : Q ≠ 0) (hr : 0 < r) (hlt : r < rnZeroRadius M Q) :
    rnQLM M Q r < 0 := by
  have hr0_lt : rnZeroRadius M Q < rnInnerHorizon M Q :=
    (rnZeroRadius_pos_and_lt_innerHorizon hM hQ hQ0).2
  have hlt_m : r < rnInnerHorizon M Q := hlt.trans hr0_lt
  have hlt_hor : rnInnerHorizon M Q < rnOuterHorizon M Q :=
    (rnInnerHorizon_lt_mass hQ).trans (mass_lt_rnOuterHorizon hQ)
  simp only [rnQLM, not_le.mpr (hlt_m.trans hlt_hor), not_le.mpr hlt_m, ↓reduceIte]
  rw [rnZeroRadius, lt_div_iff₀ (by positivity)] at hlt
  have hmul : 0 < (Q ^ 2 - 2 * M * r) / r ^ 2 := div_pos (by linarith) (pow_pos hr 2)
  have hid : (Q ^ 2 - 2 * M * r) / r ^ 2 = -2 * M / r + Q ^ 2 / r ^ 2 := by
    field_simp [hr.ne']; ring
  have hlapse_gt : 1 < rnLapse M Q r := by
    rw [rnLapse_def]
    linarith [show 1 - 2 * M / r + Q ^ 2 / r ^ 2 = 1 + (-2 * M / r + Q ^ 2 / r ^ 2) by ring]
  have hsqrt_gt : 1 < Real.sqrt (rnLapse M Q r) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlapse_gt
  exact mul_neg_of_pos_of_neg hr (sub_neg.mpr hsqrt_gt)

private lemma rnQLM_at_zeroRadius {M Q : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) :
    rnQLM M Q (rnZeroRadius M Q) = 0 := by
  obtain ⟨hr0_pos, hr0_lt⟩ := rnZeroRadius_pos_and_lt_innerHorizon hM hQ hQ0
  have hlt_hor : rnInnerHorizon M Q < rnOuterHorizon M Q :=
    (rnInnerHorizon_lt_mass hQ).trans (mass_lt_rnOuterHorizon hQ)
  simp only [rnQLM, not_le.mpr (hr0_lt.trans hlt_hor), not_le.mpr hr0_lt, ↓reduceIte]
  have hlapse1 : rnLapse M Q (rnZeroRadius M Q) = 1 := by
    rw [rnLapse_def, rnZeroRadius]; field_simp [hM.ne', pow_ne_zero 2 hQ0]; ring
  simp [hlapse1]

private lemma rnQLM_pos_of_gt_zeroRadius {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M)
    (hQ0 : Q ≠ 0) (hgt : rnZeroRadius M Q < r) :
    0 < rnQLM M Q r := by
  have hr : 0 < r := (rnZeroRadius_pos_and_lt_innerHorizon hM hQ hQ0).1.trans hgt
  have hlt_hor : rnInnerHorizon M Q < rnOuterHorizon M Q :=
    (rnInnerHorizon_lt_mass hQ).trans (mass_lt_rnOuterHorizon hQ)
  rcases lt_trichotomy r (rnInnerHorizon M Q) with hlt_m | rfl | hgt_m
  · simp only [rnQLM, not_le.mpr (hlt_m.trans hlt_hor), not_le.mpr hlt_m, ↓reduceIte]
    have hlapse_pos : 0 < rnLapse M Q r := rnLapse_pos_of_lt_innerHorizon hQ.le hr hlt_m
    rw [rnZeroRadius, div_lt_iff₀ (by positivity)] at hgt
    have hid : 2 * M / r - Q ^ 2 / r ^ 2 = (2 * M * r - Q ^ 2) / r ^ 2 := by
      field_simp [hr.ne']
    have hsub : 0 < 2 * M / r - Q ^ 2 / r ^ 2 := by
      rw [hid]; exact div_pos (by linarith) (pow_pos hr 2)
    have hlapse_lt : rnLapse M Q r < 1 := by rw [rnLapse_def]; linarith
    have hsqrt_lt : Real.sqrt (rnLapse M Q r) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hlapse_pos.le hlapse_lt
    exact mul_pos hr (sub_pos.mpr hsqrt_lt)
  · rw [rnQLM_innerHorizon hM hQ.le hQ0]; exact hr
  · rcases lt_trichotomy r (rnOuterHorizon M Q) with hlt_p | rfl | hgt_p
    · simp only [rnQLM, not_le.mpr hlt_p, hgt_m.le, ↓reduceIte]
      exact mul_pos hr (by linarith [Real.sqrt_nonneg (-rnLapse M Q r)])
    · rw [rnQLM_outerHorizon hM hQ.le]; exact hr
    · simp only [rnQLM, hgt_p.le, ↓reduceIte]
      have hlapse_pos : 0 < rnLapse M Q r := rnLapse_pos_of_gt_outerHorizon hM hQ.le hgt_p
      have hsqrt_lt : Real.sqrt (rnLapse M Q r) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt hlapse_pos.le (rnLapse_lt_one_of_gt_outerHorizon hM hQ hgt_p)
      exact mul_pos hr (sub_pos.mpr hsqrt_lt)

/-- Sign characterization of `rnQLM M Q r` for `0 < M`, `|Q| < M`, `Q ≠ 0`, and `r > 0`:
`rnQLM M Q r < 0 ↔ r < Q² / (2M)`. -/
theorem rnQLM_neg_iff {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) (hr : 0 < r) :
    rnQLM M Q r < 0 ↔ r < rnZeroRadius M Q := by
  rcases lt_trichotomy r (rnZeroRadius M Q) with hlt | rfl | hgt
  · exact iff_of_true (rnQLM_lt_zero_of_lt_zeroRadius hM hQ hQ0 hr hlt) hlt
  · exact iff_of_false (by rw [rnQLM_at_zeroRadius hM hQ hQ0]; exact lt_irrefl 0) (lt_irrefl _)
  · exact iff_of_false
      (not_lt.mpr (rnQLM_pos_of_gt_zeroRadius hM hQ hQ0 hgt).le) (not_lt.mpr hgt.le)

/-- Unique zero on `(0, ∞)`: `rnQLM M Q r = 0 ↔ r = Q² / (2M)`. -/
theorem rnQLM_eq_zero_iff {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) (hr : 0 < r) :
    rnQLM M Q r = 0 ↔ r = rnZeroRadius M Q := by
  rcases lt_trichotomy r (rnZeroRadius M Q) with hlt | rfl | hgt
  · exact iff_of_false (rnQLM_lt_zero_of_lt_zeroRadius hM hQ hQ0 hr hlt).ne hlt.ne
  · exact iff_of_true (rnQLM_at_zeroRadius hM hQ hQ0) rfl
  · exact iff_of_false (rnQLM_pos_of_gt_zeroRadius hM hQ hQ0 hgt).ne' hgt.ne'

/-- Positivity characterization on `(0, ∞)`: `0 < rnQLM M Q r ↔ Q² / (2M) < r`. -/
theorem rnQLM_pos_iff {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0) (hr : 0 < r) :
    0 < rnQLM M Q r ↔ rnZeroRadius M Q < r := by
  rcases lt_trichotomy r (rnZeroRadius M Q) with hlt | rfl | hgt
  · exact iff_of_false (not_lt.mpr (rnQLM_lt_zero_of_lt_zeroRadius hM hQ hQ0 hr hlt).le)
      (not_lt.mpr hlt.le)
  · exact iff_of_false (by rw [rnQLM_at_zeroRadius hM hQ hQ0]; exact lt_irrefl 0) (lt_irrefl _)
  · exact iff_of_true (rnQLM_pos_of_gt_zeroRadius hM hQ hQ0 hgt) hgt

/-- The region where `rnQLM M Q r < 0` coincides with the region where the textbook mass
function `M - Q² / (2r)` is negative. -/
theorem rnQLM_neg_iff_textbook_mass_neg {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| < M) (hQ0 : Q ≠ 0)
    (hr : 0 < r) :
    rnQLM M Q r < 0 ↔ M - Q ^ 2 / (2 * r) < 0 := by
  rw [rnQLM_neg_iff hM hQ hQ0 hr, rnZeroRadius]
  constructor
  · intro hlt
    rw [lt_div_iff₀ (by positivity)] at hlt
    rw [sub_neg, lt_div_iff₀ (by positivity)]
    linarith
  · intro hlt
    rw [sub_neg, lt_div_iff₀ (by positivity)] at hlt
    rw [lt_div_iff₀ (by positivity)]
    linarith

/-- Extremal Reissner–Nordström (`0 < M`, `|Q| = M`) has unique zero on `(0, ∞)` at `r = M / 2`. -/
theorem rnQLM_extremal_eq_zero_iff {M Q r : ℝ} (hM : 0 < M) (hQ : |Q| = M) (hr : 0 < r) :
    rnQLM M Q r = 0 ↔ r = M / 2 := by
  rw [rnQLM_extremal_eq hQ hr]
  split_ifs with hge
  · refine ⟨fun h ↦ absurd h hM.ne', fun h ↦ by linarith⟩
  · constructor <;> intro h <;> linarith

/-- Singularity limit: as `r → 0^+`, `rnQLM M Q r → -|Q|` for `0 < M` and `|Q| ≤ M`. -/
theorem tendsto_rnQLM_zero_right {M Q : ℝ} (hM : 0 < M) (hQ : |Q| ≤ M) :
    Tendsto (rnQLM M Q) (𝓝[>] 0) (𝓝 (-|Q|)) := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp only [abs_zero, neg_zero]
    have hev : rnQLM M 0 =ᶠ[𝓝[>] 0] schwarzschildQLM M := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hrp : rnOuterHorizon M 0 = 2 * M := by
        rw [rnOuterHorizon_def]; norm_num [Real.sqrt_sq hM.le]; ring
      have hrm : rnInnerHorizon M 0 = 0 := by
        rw [rnInnerHorizon_def]; norm_num [Real.sqrt_sq hM.le]
      have hlapse : rnLapse M 0 r = 1 - 2 * M / r := by simp [rnLapse_def]
      rw [rnQLM, schwarzschildQLM_def, hrp, hrm, hlapse]
      rcases le_or_gt (2 * M) r with hge | hlt
      · simp [hge]
      · simp [not_le.mpr hlt, hr.le]
    exact (tendsto_schwarzschildQLM_zero_right hM).congr' hev.symm
  · have hrm_pos : 0 < rnInnerHorizon M Q := by
      rcases hQ.eq_or_lt with hQeq | hQlt
      · rw [rnInnerHorizon_def, ← hQeq, sq_abs, sub_self, Real.sqrt_zero, sub_zero]
        linarith [abs_pos.mpr hQ0]
      · exact rnInnerHorizon_pos hM hQlt hQ0
    have hlt_hor : rnInnerHorizon M Q ≤ rnOuterHorizon M Q := by
      rw [rnInnerHorizon_def, rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
    have hev : rnQLM M Q =ᶠ[𝓝[>] 0] fun r ↦ r - Real.sqrt (r ^ 2 - 2 * M * r + Q ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT hrm_pos] with r ⟨hr0, hrm⟩
      simp only [rnQLM, not_le.mpr (hrm.trans_le hlt_hor), not_le.mpr hrm, ↓reduceIte]
      have hsqrt : r * Real.sqrt (rnLapse M Q r) = Real.sqrt (r ^ 2 - 2 * M * r + Q ^ 2) := by
        calc r * Real.sqrt (rnLapse M Q r)
            = Real.sqrt (r ^ 2) * Real.sqrt (rnLapse M Q r) := by rw [Real.sqrt_sq hr0.le]
          _ = Real.sqrt (r ^ 2 * rnLapse M Q r) := (Real.sqrt_mul (sq_nonneg r) _).symm
          _ = Real.sqrt (r ^ 2 - 2 * M * r + Q ^ 2) := by
              congr 1; rw [rnLapse_def]; field_simp [hr0.ne']
      rw [mul_sub, mul_one, hsqrt]
    rw [tendsto_congr' hev]
    have hcont : Continuous (fun r : ℝ ↦ r - Real.sqrt (r ^ 2 - 2 * M * r + Q ^ 2)) :=
      continuous_id.sub (Real.continuous_sqrt.comp (((continuous_id.pow 2).sub
        (continuous_const.mul continuous_id)).add continuous_const))
    have hval : (0 : ℝ) - Real.sqrt (0 ^ 2 - 2 * M * 0 + Q ^ 2) = -|Q| := by
      simp [Real.sqrt_sq_eq_abs]
    rw [← hval]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Extremal Reissner–Nordström singularity limit: as `r → 0^+`, `rnQLM M Q r → -M`. -/
theorem tendsto_rnQLM_extremal_zero_right {M Q : ℝ} (hM : 0 < M) (hQ : |Q| = M) :
    Tendsto (rnQLM M Q) (𝓝[>] 0) (𝓝 (-M)) := by
  simpa [hQ] using tendsto_rnQLM_zero_right hM hQ.le

/-- Asymptotic ADM limit: as `r → +∞`, `rnQLM M Q r → M` for `|Q| ≤ M`. -/
theorem tendsto_rnQLM_atTop {M Q : ℝ} (hQ : |Q| ≤ M) :
    Tendsto (rnQLM M Q) atTop (𝓝 M) := by
  have hev : rnQLM M Q =ᶠ[atTop]
      fun r ↦ (2 * M - Q ^ 2 / r) / (1 + Real.sqrt (rnLapse M Q r)) := by
    filter_upwards [eventually_gt_atTop (max (rnOuterHorizon M Q) 1)] with r hr
    have hgt : rnOuterHorizon M Q < r := (le_max_left _ _).trans_lt hr
    have hr0 : 0 < r := zero_lt_one.trans ((le_max_right _ _).trans_lt hr)
    simp only [rnQLM, hgt.le, ↓reduceIte]
    have hle : rnInnerHorizon M Q ≤ rnOuterHorizon M Q := by
      rw [rnInnerHorizon_def, rnOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
    have hlapse_nonneg : 0 ≤ rnLapse M Q r := by
      rw [rnLapse_eq_mul_horizons hQ hr0.ne']
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hle.trans hgt.le)) (sub_nonneg.mpr hgt.le))
        (sq_nonneg r)
    rw [rationalize_one_sub_sqrt hlapse_nonneg,
      show r * (1 - rnLapse M Q r) = 2 * M - Q ^ 2 / r by
        rw [rnLapse_def]; field_simp [hr0.ne']; ring]
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun r : ℝ ↦ 2 * M / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun r : ℝ ↦ Q ^ 2 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun r : ℝ ↦ Q ^ 2 / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hnum : Tendsto (fun r : ℝ ↦ 2 * M - Q ^ 2 / r) atTop (𝓝 (2 * M)) := by
    simpa using tendsto_const_nhds (x := 2 * M).sub h2
  have hlapse_tend : Tendsto (fun r ↦ rnLapse M Q r) atTop (𝓝 1) := by
    simpa only [rnLapse, sub_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ)).sub h1).add h3
  have hsqrt : Tendsto (fun r ↦ Real.sqrt (rnLapse M Q r)) atTop (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp hlapse_tend
    rwa [Real.sqrt_one] at h1
  have hden : Tendsto (fun r ↦ 1 + Real.sqrt (rnLapse M Q r)) atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using tendsto_const_nhds (x := (1 : ℝ)).add hsqrt
  have hlim :
      Tendsto (fun r ↦ (2 * M - Q ^ 2 / r) / (1 + Real.sqrt (rnLapse M Q r)))
        atTop (𝓝 (2 * M / 2)) :=
    Tendsto.div hnum hden two_ne_zero
  simpa [mul_div_cancel_left₀ M two_ne_zero] using hlim

end ReissnerNordstrom

end Papers.arxiv_2407_00593

end
