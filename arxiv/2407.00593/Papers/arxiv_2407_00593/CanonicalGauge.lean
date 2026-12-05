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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.TrappedSurface
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Wang–Yau Reference, Spacelike Canonical Gauge, and Timelike-$H$ Obstruction

This module formalizes Section 2 and the opening obstruction of Section 3 of Zhao, Yau, and
Andersson (`arXiv:2407.00593v1`), building directly on the Lorentzian causality, null-splitting,
Eddington--Finkelstein, pullback Riemannian metric, and Riemannian divergence-theorem
foundations:

1. **Induced Riemannian metric on a smooth spacelike submanifold**
   (`inducedSpacelikeRiemannianMetric`): pulls back a smooth Lorentzian metric along a smooth
   spacelike embedding to a smooth Riemannian metric (`ContMDiffRiemannianMetric`).
2. **Boost-invariant reflection across the ingoing light cone** (`lightConeReflect`): defines the
   conjugate normal vector $J$ in a null normal pair $(l_+, l_-)$, proves invariance under null
   boosts $(s l_+, s^{-1} l_-)$, involution and norm reversal on the normal plane, and causal
   character in the future-untrapped ($\Theta_+ > 0, \Theta_- < 0$) and future-trapped
   ($\Theta_+ < 0, \Theta_- < 0$) regimes.
3. **Section 2 Wang--Yau reference and canonical frame for spacelike mean curvature**
   (`spacelikeCanonicalV`, `spacelikeCanonicalU`, `spacelikeRegimeGaugeVector`,
   `spacelikeSurfaceAngle`, `normalConnectionOneForm`,
   `normalConnectionOneForm_spacelikeCanonicalV`, `spacelikeMassDensity`, `spacelikeCurrent`,
   `spacelikeQLE`, `spacelikeQLM`): establishes
   orthonormality of the boosted canonical normal frame, characterizes the canonical gauge
   $\langle T, H \rangle = -\Delta\tau$ via
   $\sinh\theta = -\Delta\tau / (|H|\sqrt{1 + |\nabla\tau|^2})$, proves the connection
   transformation $\alpha_v = \alpha_H + \nabla\theta$, and proves that the Wang--Yau quasi-local
   energy reduces to the quasi-local mass under $\nabla \cdot j = 0$ on a closed Riemannian
   manifold.
4. **Section 3 obstruction and Schwarzschild trapped-sphere witness**
   (`schwarzschildTrappedH`): proves pointwise sign-definiteness $\langle T, H \rangle = -Np > 0$
   for future-timelike normal-tangential observers $T = N u + \vec{N}$ ($N > 0$) when $p < 0$ (in
   particular on future-trapped surfaces $\Theta_\pm < 0$), deduces the global obstruction on any
   closed Riemannian manifold from $\int_\Sigma \Delta\tau \, dV = 0$, and instantiates the
   obstruction on the trapped coordinate $2$-sphere $r = 1 < 2M$ ($M = 1$) in Schwarzschild
   ingoing Eddington--Finkelstein spacetime.

## Main declarations

* `Papers.«arxiv-2407.00593».inducedSpacelikeRiemannianMetric`,
  `Papers.«arxiv-2407.00593».inducedSpacelikeRiemannianMetric_inner`
* `Papers.«arxiv-2407.00593».lightConeReflect`,
  `Papers.«arxiv-2407.00593».lightConeReflect_smul_inv`,
  `Papers.«arxiv-2407.00593».lightConeReflect_linear_combo`,
  `Papers.«arxiv-2407.00593».lightConeReflect_involutive_combo`,
  `Papers.«arxiv-2407.00593».apply_lightConeReflect_combo_eq_zero`,
  `Papers.«arxiv-2407.00593».apply_lightConeReflect_combo_self`,
  `Papers.«arxiv-2407.00593».apply_nullExpansion_combo_self`,
  `Papers.«arxiv-2407.00593».lightConeReflect_nullExpansion_combo`,
  `Papers.«arxiv-2407.00593».untrapped_spacelike_and_reflect_futureTimelike`,
  `Papers.«arxiv-2407.00593».trapped_timelike_and_reflect_spacelike`
* `Papers.«arxiv-2407.00593».spacelikeCanonicalV`,
  `Papers.«arxiv-2407.00593».spacelikeCanonicalU`,
  `Papers.«arxiv-2407.00593».spacelikeCanonical_orthonormal`,
  `Papers.«arxiv-2407.00593».spacelikeRegimeGaugeVector`,
  `Papers.«arxiv-2407.00593».spacelikeRegimeGaugeVector_orthonormal`,
  `Papers.«arxiv-2407.00593».spacelike_canonical_gauge_iff`,
  `Papers.«arxiv-2407.00593».normalConnectionOneForm`,
  `Papers.«arxiv-2407.00593».normalConnectionOneForm_spacelikeCanonicalV`,
  `Papers.«arxiv-2407.00593».spacelikeSurfaceAngle`,
  `Papers.«arxiv-2407.00593».spacelikeMassDensity`,
  `Papers.«arxiv-2407.00593».spacelikeCurrent`,
  `Papers.«arxiv-2407.00593».spacelikeQLE`,
  `Papers.«arxiv-2407.00593».spacelikeQLM`,
  `Papers.«arxiv-2407.00593».spacelikeQLE_eq_spacelikeQLM_of_divergence_eq_zero`
* `Papers.«arxiv-2407.00593».timelike_observer_pairing_pos`,
  `Papers.«arxiv-2407.00593».timelike_observer_pairing_pos_of_trapped`,
  `Papers.«arxiv-2407.00593».not_forall_neg_laplaceBeltrami_pos`,
  `Papers.«arxiv-2407.00593».no_timelike_canonical_gauge_on_closed`,
  `Papers.«arxiv-2407.00593».schwarzschildTrappedH`,
  `Papers.«arxiv-2407.00593».schwarzschildTrappedH_timelike_and_neg_future`,
  `Papers.«arxiv-2407.00593».no_timelike_canonical_gauge_schwarzschild_sphere`

## Source correspondence

* `Main.tex` (Section 2, lines 86--167):
  - Reference frame $\{e_{H_0}, e_{J_0}\}$, conjugate vector $J_0$, and hyperbolic frame rotation
    $v_0, u_0, v, u$: `lightConeReflect`, `spacelikeCanonicalV`, `spacelikeCanonicalU`.
  - Canonical gauge condition, hyperbolic angle formula, and normal connection boost law:
    `spacelikeRegimeGaugeVector`, `spacelike_canonical_gauge_iff`,
    `normalConnectionOneForm_spacelikeCanonicalV`.
  - Optimal embedding current $j$, surface mass density $\rho$, $\mathrm{QLE}$, and $\mathrm{QLM}$:
    `spacelikeSurfaceAngle`, `spacelikeMassDensity`, `spacelikeCurrent`, `spacelikeQLE`,
    `spacelikeQLM`, `spacelikeQLE_eq_spacelikeQLM_of_divergence_eq_zero`.
* `Main.tex` (Section 3, lines 168--195):
  - Pointwise positivity $\langle H, T \rangle = -Np > 0$ on future-trapped surfaces and
    incompatibility with $\langle T_0, H_0 \rangle = -\Delta\tau$ on closed $2$-surfaces:
    `timelike_observer_pairing_pos`, `timelike_observer_pairing_pos_of_trapped`,
    `not_forall_neg_laplaceBeltrami_pos`, `no_timelike_canonical_gauge_on_closed`, and the
    Schwarzschild $r = 1 < 2M$ trapped-sphere witness
    `no_timelike_canonical_gauge_schwarzschild_sphere`.

## Formalization notes

* In `Main.tex` (Section 2, line 161, `arXiv:2407.00593v1`), the
  expanded formula for the Wang--Yau mass surface density $\rho$ writes $\Delta\tau / (1 +
  |\nabla\tau|^2)$ inside both square roots instead of $(\Delta\tau)^2 / (1 + |\nabla\tau|^2)$.
  Substituting $\sinh\theta = -\Delta\tau / (|H|\sqrt{1 + |\nabla\tau|^2})$ into $|H|\cosh\theta
  = |H|\sqrt{1 + \sinh^2\theta}$ yields $\sqrt{|H|^2 + (\Delta\tau)^2 / (1 + |\nabla\tau|^2)}$
  (matching the squared numerator in Section 3.2, line 288); `spacelikeMassDensity` uses the
  squared $(\Delta\tau)^2$ expression.
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

/-! ### 1. Induced Riemannian Metric on a Smooth Spacelike Submanifold -/

section InducedMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J 1 S]

/-- A positive-definite continuous bilinear form on a finite-dimensional real normed space has
von Neumann bounded sublevel set `{v | B v v < 1}`. -/
private theorem isVonNBounded_sublevel_of_posDef {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : V | B v v < 1} := by
  by_cases hs : (Metric.sphere (0 : V) 1).Nonempty
  · have hcont : Continuous (fun v : V ↦ B v v) :=
      B.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hs hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    set m : ℝ := B u₀ u₀
    have hm : 0 < m := hpos u₀ hu₀_ne
    have hsub : {v : V | B v v < 1} ⊆ Metric.closedBall (0 : V) (max 1 m⁻¹) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hv1 : ‖v‖ ≤ 1
      · exact hv1.trans (le_max_left 1 m⁻¹)
      · push Not at hv1
        have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
        have hle : m ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hu₀_min hunit
        simp only [map_smul, smul_apply, smul_eq_mul] at hle
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hquad : m * ‖v‖ ^ 2 ≤ B v v := by
          have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
          have hcancel : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) = B v v := by
            field_simp [hv_pos.ne']
          linarith
        have hsq : ‖v‖ ≤ ‖v‖ ^ 2 := by nlinarith
        have hmv : m * ‖v‖ < 1 := by
          have h1 : m * ‖v‖ ≤ m * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hm.le
          have hv_lt : B v v < 1 := hv
          linarith
        have hlt : ‖v‖ < m⁻¹ := by
          calc ‖v‖ = m⁻¹ * (m * ‖v‖) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
            _ < m⁻¹ * 1 := mul_lt_mul_of_pos_left hmv (inv_pos.mpr hm)
            _ = m⁻¹ := mul_one _
        exact hlt.le.trans (le_max_right 1 m⁻¹)
    exact NormedSpace.isVonNBounded_of_isBounded ℝ (Metric.isBounded_closedBall.subset hsub)
  · have hsub : {v : V | B v v < 1} ⊆ Metric.closedBall (0 : V) 0 := by
      intro v _
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hnot
      push Not at hnot
      have hv0 : v ≠ 0 := norm_ne_zero_iff.mp hnot.ne'
      refine hs ⟨‖v‖⁻¹ • v, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    exact NormedSpace.isVonNBounded_of_isBounded ℝ (Metric.isBounded_closedBall.subset hsub)

/-- The smooth Riemannian metric on a smooth spacelike submanifold `ι : S → M` induced by pulling
back a smooth nondegenerate metric `g` along `ι`. -/
def inducedSpacelikeRiemannianMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : S → M}
    (hι : TauCeti.Manifold.IsSpacelikeEmbedding g (J := J) ι)
    (hι_smooth : ContMDiff J I ∞ ι) :
    ContMDiffRiemannianMetric J ∞ F (fun s : S ↦ TangentSpace J s) where
  inner s :=
    (ContinuousLinearMap.precomp ℝ (mfderiv J I ι s)).comp
      ((g (ι s)).comp (mfderiv J I ι s))
  symm s u v := by
    simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] using
      g.apply_comm (ι s) (mfderiv J I ι s u) (mfderiv J I ι s v)
  pos s u hu := by
    exact ((TauCeti.Manifold.isSpacelikeEmbedding_iff g ι).mp hι).2.2 s u hu
  isVonNBounded s := by
    let _ : NormedAddCommGroup (TangentSpace J s) := inferInstanceAs (NormedAddCommGroup F)
    let _ : NormedSpace ℝ (TangentSpace J s) := inferInstanceAs (NormedSpace ℝ F)
    let _ : NormedAddCommGroup (TangentSpace I (ι s)) := inferInstanceAs (NormedAddCommGroup E)
    let _ : NormedSpace ℝ (TangentSpace I (ι s)) := inferInstanceAs (NormedSpace ℝ E)
    exact isVonNBounded_sublevel_of_posDef
      ((ContinuousLinearMap.precomp ℝ (mfderiv J I ι s)).comp
        ((g (ι s)).comp (mfderiv J I ι s)))
      (fun u hu ↦ ((TauCeti.Manifold.isSpacelikeEmbedding_iff g ι).mp hι).2.2 s u hu)
  contMDiff s := by
    exact Bundle.contMDiffAt_bilinearForm_pullback (n := ∞)
      (g.contMDiff (ι s)) ((hι_smooth s).of_le (by simp))

/-- Evaluation of `inducedSpacelikeRiemannianMetric` on tangent vectors equals `g` evaluated on
their pushforwards along `ι`. -/
@[simp, grind =]
theorem inducedSpacelikeRiemannianMetric_inner
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : S → M}
    (hι : TauCeti.Manifold.IsSpacelikeEmbedding g (J := J) ι)
    (hι_smooth : ContMDiff J I ∞ ι) (s : S) (u v : TangentSpace J s) :
    (inducedSpacelikeRiemannianMetric g hι hι_smooth).inner s u v =
      g (ι s) (mfderiv J I ι s u) (mfderiv J I ι s v) :=
  rfl

/-- The fibrewise bilinear form of `inducedSpacelikeRiemannianMetric` coincides with
`TauCeti.Manifold.inducedMetric`. -/
theorem inducedSpacelikeRiemannianMetric_toBilinForm
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : S → M}
    (hι : TauCeti.Manifold.IsSpacelikeEmbedding g (J := J) ι)
    (hι_smooth : ContMDiff J I ∞ ι) (s : S) :
    ((inducedSpacelikeRiemannianMetric g hι hι_smooth).inner s).toBilinForm =
      TauCeti.Manifold.inducedMetric g (J := J) ι s := by
  ext u v
  rw [ContinuousLinearMap.toBilinForm_apply, inducedSpacelikeRiemannianMetric_inner,
    TauCeti.Manifold.inducedMetric_apply]

end InducedMetric

/-! ### 2. Boost-Invariant Reflection Across the Ingoing Light Cone -/

section LightConeReflect

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Reflection of a normal vector `H` across the ingoing null direction `lMinus` in the normal
plane spanned by a null normal pair `(lPlus, lMinus)`. -/
def lightConeReflect (B : LinearMap.BilinForm ℝ V) (lPlus lMinus H : V) : V :=
  (B H lMinus / 2) • lPlus - (B H lPlus / 2) • lMinus

/-- Unfolding lemma for `lightConeReflect`. -/
theorem lightConeReflect_def (B : LinearMap.BilinForm ℝ V) (lPlus lMinus H : V) :
    lightConeReflect B lPlus lMinus H =
      (B H lMinus / 2) • lPlus - (B H lPlus / 2) • lMinus :=
  rfl

/-- Invariance of `lightConeReflect` under a null boost `(s • lPlus, s⁻¹ • lMinus)` (`s ≠ 0`). -/
theorem lightConeReflect_smul_inv (B : LinearMap.BilinForm ℝ V) (lPlus lMinus H : V)
    {s : ℝ} (hs : s ≠ 0) :
    lightConeReflect B (s • lPlus) (s⁻¹ • lMinus) H = lightConeReflect B lPlus lMinus H := by
  simp only [lightConeReflect_def, map_smul, smul_eq_mul, smul_smul]
  have h1 : s⁻¹ * B H lMinus / 2 * s = B H lMinus / 2 := by field_simp [hs]
  have h2 : s * B H lPlus / 2 * s⁻¹ = B H lPlus / 2 := by field_simp [hs]
  rw [h1, h2]

/-- On the null plane spanned by a null normal pair `(lPlus, lMinus)`, `lightConeReflect`
negates the `lPlus`-component and fixes the `lMinus`-component. -/
theorem lightConeReflect_linear_combo {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (a b : ℝ) :
    lightConeReflect B lPlus lMinus (a • lPlus + b • lMinus) = -(a • lPlus) + b • lMinus := by
  obtain ⟨hplus, hminus, hpm⟩ := (TauCeti.Manifold.isNullNormalPair_iff B lPlus lMinus).mp hp
  have hmp : B lMinus lPlus = -2 := (hB.eq lMinus lPlus).trans hpm
  have h1 : B (a • lPlus + b • lMinus) lMinus = -2 * a := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hpm, hminus]
    ring
  have h2 : B (a • lPlus + b • lMinus) lPlus = -2 * b := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hplus, hmp]
    ring
  rw [lightConeReflect_def, h1, h2]
  have hd1 : -2 * a / 2 = -a := by ring
  have hd2 : -2 * b / 2 = -b := by ring
  rw [hd1, hd2, neg_smul, neg_smul, sub_neg_eq_add]

/-- Applying `lightConeReflect` twice to any vector in the null plane returns the original
vector. -/
theorem lightConeReflect_involutive_combo {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (a b : ℝ) :
    lightConeReflect B lPlus lMinus (lightConeReflect B lPlus lMinus (a • lPlus + b • lMinus)) =
      a • lPlus + b • lMinus := by
  rw [lightConeReflect_linear_combo hB hp, ← neg_smul, lightConeReflect_linear_combo hB hp,
    neg_smul, neg_neg]

private theorem apply_null_combo {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus)
    (a₁ b₁ a₂ b₂ : ℝ) :
    B (a₁ • lPlus + b₁ • lMinus) (a₂ • lPlus + b₂ • lMinus) =
      -2 * (a₁ * b₂ + b₁ * a₂) := by
  obtain ⟨hplus, hminus, hpm⟩ := (TauCeti.Manifold.isNullNormalPair_iff B lPlus lMinus).mp hp
  have hmp : B lMinus lPlus = -2 := (hB.eq lMinus lPlus).trans hpm
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hplus, hminus, hpm, hmp]
  ring

/-- Any vector in the null plane is orthogonal to its reflection under `lightConeReflect`. -/
theorem apply_lightConeReflect_combo_eq_zero {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (a b : ℝ) :
    B (a • lPlus + b • lMinus) (lightConeReflect B lPlus lMinus (a • lPlus + b • lMinus)) = 0 := by
  rw [lightConeReflect_linear_combo hB hp, ← neg_smul, apply_null_combo hB hp]
  ring

/-- Reflection across the ingoing light cone reverses the squared norm on the null plane. -/
theorem apply_lightConeReflect_combo_self {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (a b : ℝ) :
    B (lightConeReflect B lPlus lMinus (a • lPlus + b • lMinus))
        (lightConeReflect B lPlus lMinus (a • lPlus + b • lMinus)) =
      -B (a • lPlus + b • lMinus) (a • lPlus + b • lMinus) := by
  rw [lightConeReflect_linear_combo hB hp, ← neg_smul, apply_null_combo hB hp,
    apply_null_combo hB hp]
  ring

/-- Squared norm of `H = (θMinus / 2) • lPlus + (θPlus / 2) • lMinus` in a null normal pair:
`B H H = -θPlus * θMinus`. -/
theorem apply_nullExpansion_combo_self {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus)
    (θPlus θMinus : ℝ) :
    B ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)
        ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus) =
      -θPlus * θMinus := by
  rw [apply_null_combo hB hp]
  ring

/-- Action of `lightConeReflect` on `H = (θMinus / 2) • lPlus + (θPlus / 2) • lMinus`. -/
theorem lightConeReflect_nullExpansion_combo {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {lPlus lMinus : V} (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus)
    (θPlus θMinus : ℝ) :
    lightConeReflect B lPlus lMinus ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus) =
      -(θMinus / 2) • lPlus + (θPlus / 2) • lMinus := by
  rw [lightConeReflect_linear_combo hB hp, neg_smul]

/-- In the future-untrapped regime (`0 < θPlus` and `θMinus < 0`), `H` is spacelike (`0 < B H H`)
and its reflection `J = lightConeReflect B lPlus lMinus H` is future-pointing timelike
(`B J J < 0 ∧ B uRef J < 0`). -/
theorem untrapped_spacelike_and_reflect_futureTimelike {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {uRef lPlus lMinus : V}
    (hp : TauCeti.Manifold.IsFutureNullNormalPair B uRef lPlus lMinus)
    {θPlus θMinus : ℝ} (hPlus : 0 < θPlus) (hMinus : θMinus < 0) :
    let H := (θMinus / 2) • lPlus + (θPlus / 2) • lMinus
    let J := lightConeReflect B lPlus lMinus H
    0 < B H H ∧ B J J < 0 ∧ B uRef J < 0 := by
  obtain ⟨hnull, hu_plus, hu_minus⟩ :=
    (TauCeti.Manifold.isFutureNullNormalPair_iff B uRef lPlus lMinus).mp hp
  dsimp only
  have hHH : 0 < B ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)
      ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus) := by
    rw [apply_nullExpansion_combo_self hB hnull]
    nlinarith
  have hJJ : B (lightConeReflect B lPlus lMinus ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus))
      (lightConeReflect B lPlus lMinus ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)) < 0 := by
    rw [apply_lightConeReflect_combo_self hB hnull]
    linarith
  have huJ : B uRef
      (lightConeReflect B lPlus lMinus ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)) < 0 := by
    rw [lightConeReflect_nullExpansion_combo hB hnull, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    have ht1 : -(θMinus / 2) * B uRef lPlus < 0 := by
      have hm : 0 < -(θMinus / 2) := by linarith
      nlinarith
    have ht2 : θPlus / 2 * B uRef lMinus < 0 := by
      have hp2 : 0 < θPlus / 2 := by linarith
      nlinarith
    linarith
  exact ⟨hHH, hJJ, huJ⟩

/-- In the future-trapped regime (`θPlus < 0` and `θMinus < 0`), `H` is past-pointing timelike
(`B H H < 0 ∧ 0 < B uRef H`, so `-H` is future-pointing timelike) and its reflection
`J = lightConeReflect B lPlus lMinus H` is spacelike (`0 < B J J`). -/
theorem trapped_timelike_and_reflect_spacelike {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {uRef lPlus lMinus : V}
    (hp : TauCeti.Manifold.IsFutureNullNormalPair B uRef lPlus lMinus)
    {θPlus θMinus : ℝ} (hPlus : θPlus < 0) (hMinus : θMinus < 0) :
    let H := (θMinus / 2) • lPlus + (θPlus / 2) • lMinus
    let J := lightConeReflect B lPlus lMinus H
    (B H H < 0 ∧ 0 < B uRef H) ∧ (B (-H) (-H) < 0 ∧ B uRef (-H) < 0) ∧ 0 < B J J := by
  obtain ⟨hnull, hu_plus, hu_minus⟩ :=
    (TauCeti.Manifold.isFutureNullNormalPair_iff B uRef lPlus lMinus).mp hp
  dsimp only
  have hHH : B ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)
      ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus) < 0 := by
    rw [apply_nullExpansion_combo_self hB hnull]
    nlinarith
  have huH : 0 < B uRef ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hm1 : θMinus / 2 < 0 := by linarith
    have hm2 : θPlus / 2 < 0 := by linarith
    nlinarith
  have hJJ : 0 < B (lightConeReflect B lPlus lMinus ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus))
      (lightConeReflect B lPlus lMinus ((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)) := by
    rw [apply_lightConeReflect_combo_self hB hnull]
    linarith
  have hnegHH : B (-((θMinus / 2) • lPlus + (θPlus / 2) • lMinus))
      (-((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)) < 0 := by
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hHH
  have hunegH : B uRef (-((θMinus / 2) • lPlus + (θPlus / 2) • lMinus)) < 0 := by
    rw [map_neg]
    linarith
  exact ⟨⟨hHH, huH⟩, ⟨hnegHH, hunegH⟩, hJJ⟩

end LightConeReflect

/-! ### 3. Section 2 Wang–Yau Reference & Canonical Frame (Spacelike Mean Curvature) -/

section SpacelikeFrame

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The spacelike unit vector `v = cosh θ • eH - sinh θ • eJ` of the Wang--Yau canonical normal
frame in the spacelike mean curvature regime. -/
def spacelikeCanonicalV (eH eJ : V) (θ : ℝ) : V :=
  Real.cosh θ • eH - Real.sinh θ • eJ

/-- Unfolding lemma for `spacelikeCanonicalV`. -/
theorem spacelikeCanonicalV_def (eH eJ : V) (θ : ℝ) :
    spacelikeCanonicalV eH eJ θ = Real.cosh θ • eH - Real.sinh θ • eJ :=
  rfl

/-- The timelike unit vector `u = -sinh θ • eH + cosh θ • eJ` of the Wang--Yau canonical normal
frame in the spacelike mean curvature regime. -/
def spacelikeCanonicalU (eH eJ : V) (θ : ℝ) : V :=
  -Real.sinh θ • eH + Real.cosh θ • eJ

/-- Unfolding lemma for `spacelikeCanonicalU`. -/
theorem spacelikeCanonicalU_def (eH eJ : V) (θ : ℝ) :
    spacelikeCanonicalU eH eJ θ = -Real.sinh θ • eH + Real.cosh θ • eJ :=
  rfl

private theorem apply_ortho_combo {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {eH eJ : V} (heH : B eH eH = 1) (heJ : B eJ eJ = -1) (heHJ : B eH eJ = 0)
    (a₁ b₁ a₂ b₂ : ℝ) :
    B (a₁ • eH + b₁ • eJ) (a₂ • eH + b₂ • eJ) = a₁ * a₂ - b₁ * b₂ := by
  have heJH : B eJ eH = 0 := (hB.eq eJ eH).trans heHJ
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    heH, heJ, heHJ, heJH]
  ring

/-- Orthonormality of `(spacelikeCanonicalV eH eJ θ, spacelikeCanonicalU eH eJ θ)` when
`(eH, eJ)` is an orthonormal spacelike-timelike normal frame (`B eH eH = 1`, `B eJ eJ = -1`,
`B eH eJ = 0`). -/
theorem spacelikeCanonical_orthonormal {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {eH eJ : V} (heH : B eH eH = 1) (heJ : B eJ eJ = -1) (heHJ : B eH eJ = 0) (θ : ℝ) :
    B (spacelikeCanonicalV eH eJ θ) (spacelikeCanonicalV eH eJ θ) = 1 ∧
      B (spacelikeCanonicalU eH eJ θ) (spacelikeCanonicalU eH eJ θ) = -1 ∧
      B (spacelikeCanonicalV eH eJ θ) (spacelikeCanonicalU eH eJ θ) = 0 := by
  have hhyp : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hv_eq : spacelikeCanonicalV eH eJ θ = Real.cosh θ • eH + (-Real.sinh θ) • eJ := by
    rw [spacelikeCanonicalV_def, sub_eq_add_neg, neg_smul]
  have hu_eq : spacelikeCanonicalU eH eJ θ = (-Real.sinh θ) • eH + Real.cosh θ • eJ := by
    rw [spacelikeCanonicalU_def]
  rw [hv_eq, hu_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ortho_combo hB heH heJ heHJ]
    linarith [sq (Real.cosh θ), sq (Real.sinh θ)]
  · rw [apply_ortho_combo hB heH heJ heHJ]
    linarith [sq (Real.cosh θ), sq (Real.sinh θ)]
  · rw [apply_ortho_combo hB heH heJ heHJ]
    ring

/-- The Wang--Yau unit timelike observer vector `T = √(1 + B gradTau gradTau) • u - gradTau`
determined by a canonical timelike normal `u` and surface time gradient `gradTau` in the spacelike
mean curvature regime. -/
def spacelikeRegimeGaugeVector (B : LinearMap.BilinForm ℝ V) (u gradTau : V) : V :=
  Real.sqrt (1 + B gradTau gradTau) • u - gradTau

/-- Unfolding lemma for `spacelikeRegimeGaugeVector`. -/
theorem spacelikeRegimeGaugeVector_def (B : LinearMap.BilinForm ℝ V) (u gradTau : V) :
    spacelikeRegimeGaugeVector B u gradTau = Real.sqrt (1 + B gradTau gradTau) • u - gradTau :=
  rfl

/-- Unit timelike normalization and orthogonality properties of `spacelikeRegimeGaugeVector`. -/
theorem spacelikeRegimeGaugeVector_orthonormal {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {u v gradTau : V} (huu : B u u = -1) (huv : B u v = 0)
    (hgu : B gradTau u = 0) (hgv : B gradTau v = 0) (hgnn : 0 ≤ B gradTau gradTau) :
    let T := spacelikeRegimeGaugeVector B u gradTau
    B T T = -1 ∧ B v T = 0 ∧ B u T = -Real.sqrt (1 + B gradTau gradTau) := by
  have hug : B u gradTau = 0 := (hB.eq u gradTau).trans hgu
  have hvu : B v u = 0 := (hB.eq v u).trans huv
  have hvg : B v gradTau = 0 := (hB.eq v gradTau).trans hgv
  have hsq : Real.sqrt (1 + B gradTau gradTau) ^ 2 = 1 + B gradTau gradTau :=
    Real.sq_sqrt (by linarith)
  dsimp only
  rw [spacelikeRegimeGaugeVector_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, hug, hgu]
    linarith [sq (Real.sqrt (1 + B gradTau gradTau))]
  · simp only [map_sub, map_smul, smul_eq_mul, hvu, hvg]
    ring
  · simp only [map_sub, map_smul, smul_eq_mul, huu, hug]
    ring

/-- **Canonical gauge equivalence.** For `H = -absH • eH` (`0 < absH`) and `gradTau` orthogonal
to `eH` (`0 ≤ B gradTau gradTau`), the Wang--Yau canonical gauge `B T H = -lapTau` is
equivalent to `B u H = -lapTau / √(1 + B gradTau gradTau)` and to
`Real.sinh θ = -lapTau / (absH * √(1 + B gradTau gradTau))`. -/
theorem spacelike_canonical_gauge_iff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {eH eJ gradTau : V} (heH : B eH eH = 1) (heHJ : B eH eJ = 0)
    (hgH : B gradTau eH = 0) (hgnn : 0 ≤ B gradTau gradTau)
    {absH : ℝ} (habsH : 0 < absH) (θ lapTau : ℝ) :
    let u := spacelikeCanonicalU eH eJ θ
    let T := spacelikeRegimeGaugeVector B u gradTau
    let H := -absH • eH
    (B T H = -lapTau ↔ B u H = -lapTau / Real.sqrt (1 + B gradTau gradTau)) ∧
      (B u H = -lapTau / Real.sqrt (1 + B gradTau gradTau) ↔
        Real.sinh θ = -lapTau / (absH * Real.sqrt (1 + B gradTau gradTau))) := by
  have heJH : B eJ eH = 0 := (hB.eq eJ eH).trans heHJ
  have hs_pos : 0 < Real.sqrt (1 + B gradTau gradTau) := Real.sqrt_pos.mpr (by linarith)
  have hs_ne : Real.sqrt (1 + B gradTau gradTau) ≠ 0 := hs_pos.ne'
  have huH : B (spacelikeCanonicalU eH eJ θ) (-absH • eH) = absH * Real.sinh θ := by
    rw [spacelikeCanonicalU_def]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      heH, heJH]
    ring
  have hTH : B (spacelikeRegimeGaugeVector B (spacelikeCanonicalU eH eJ θ) gradTau) (-absH • eH) =
      Real.sqrt (1 + B gradTau gradTau) * B (spacelikeCanonicalU eH eJ θ) (-absH • eH) := by
    rw [spacelikeRegimeGaugeVector_def]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hgH]
    ring
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hTH, eq_div_iff hs_ne, mul_comm]
  · rw [huH]
    constructor
    · intro h
      have hmul : -lapTau = absH * Real.sinh θ * Real.sqrt (1 + B gradTau gradTau) :=
        (div_eq_iff hs_ne).mp h.symm
      rw [eq_div_iff (mul_ne_zero habsH.ne' hs_ne)]
      linarith
    · intro h
      have hmul : -lapTau = Real.sinh θ * (absH * Real.sqrt (1 + B gradTau gradTau)) :=
        (div_eq_iff (mul_ne_zero habsH.ne' hs_ne)).mp h.symm
      symm
      rw [div_eq_iff hs_ne]
      linarith

end SpacelikeFrame

section ConnectionForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

variable (I) in
/-- The normal-bundle connection `1`-form `Y ↦ B_x(∇_Y σ, τ_x)` associated with two normal
sections `σ, τ` and a symmetric fibrewise-continuous bilinear form `B`. -/
def normalConnectionOneForm (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (σ τ : ∀ x : M, V x) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  ({ toLinearMap := (B x).flip (τ x)
     cont := by
       have hc : Continuous (fun w ↦ B x w (τ x)) := by
         convert hB_cont x (τ x) using 2 with w
         exact hB_symm x w (τ x)
       exact hc } :
    V x →L[ℝ] ℝ).comp (cov σ x)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Evaluation formula for `normalConnectionOneForm`. -/
@[simp]
theorem normalConnectionOneForm_apply (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (σ τ : ∀ x : M, V x) (x : M) (Y : TangentSpace I x) :
    normalConnectionOneForm I cov B hB_symm hB_cont σ τ x Y = B x (cov σ x Y) (τ x) :=
  rfl

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Pairing the Riesz dual of `normalConnectionOneForm` with a tangent vector `Y` evaluates the
connection `1`-form on `Y`. -/
theorem inner_rieszDual_normalConnectionOneForm (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (σ τ : ∀ x : M, V x) (x : M) (Y : TangentSpace I x) :
    inner ℝ (Riemannian.Tensor.rieszDual (I := I) x
        (normalConnectionOneForm I cov B hB_symm hB_cont σ τ x)) Y =
      normalConnectionOneForm I cov B hB_symm hB_cont σ τ x Y :=
  Riemannian.Tensor.inner_rieszDual _ Y

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma metric_compat_unit_self {cov : CovariantDerivative I F V}
    {B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {σ : ∀ x : M, V x} (hσ : MDiff (T% σ)) {c : ℝ} (hc : ∀ y, B y (σ y) (σ y) = c)
    (x : M) (Y : TangentSpace I x) :
    B x (cov σ x Y) (σ x) = 0 := by
  have hd := hcov_metric σ σ x (hσ x) (hσ x) Y
  have hconst : (fun y ↦ B y (σ y) (σ y)) = fun _ ↦ c := funext hc
  rw [hconst, mvfderiv_const, zero_apply, hB_symm x (σ x) (cov σ x Y)] at hd
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma metric_compat_ortho {cov : CovariantDerivative I F V}
    {B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {σ τ : ∀ x : M, V x} (hσ : MDiff (T% σ)) (hτ : MDiff (T% τ))
    (hortho : ∀ y, B y (σ y) (τ y) = 0) (x : M) (Y : TangentSpace I x) :
    B x (cov τ x Y) (σ x) = -B x (cov σ x Y) (τ x) := by
  have hd := hcov_metric σ τ x (hσ x) (hτ x) Y
  have hconst : (fun y ↦ B y (σ y) (τ y)) = fun _ ↦ (0 : ℝ) := funext hortho
  rw [hconst, mvfderiv_const, zero_apply, hB_symm x (σ x) (cov τ x Y)] at hd
  linarith

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **Connection 1-form transformation under a hyperbolic normal boost (spacelike regime).**
If `{e_H, e_J}` is a differentiable Lorentzian normal frame (`B(e_H, e_H) = 1`, `B(e_J, e_J) = -1`,
`B(e_H, e_J) = 0`) for a metric-compatible connection `cov`, and
`v = cosh θ · e_H - sinh θ · e_J`, `u = -sinh θ · e_H + cosh θ · e_J`, then
`α_v(Y) = α_H(Y) + ⟪∇θ, Y⟫`. -/
theorem normalConnectionOneForm_spacelikeCanonicalV [VectorBundle ℝ F V]
    (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {eH eJ : ∀ x : M, V x} (heH : MDiff (T% eH)) (heJ : MDiff (T% eJ))
    (hH : ∀ x, B x (eH x) (eH x) = 1) (hJ : ∀ x, B x (eJ x) (eJ x) = -1)
    (hHJ : ∀ x, B x (eH x) (eJ x) = 0)
    {θ : M → ℝ} (hθ : MDiff θ) (x : M) (Y : TangentSpace I x) :
    normalConnectionOneForm I cov B hB_symm hB_cont
        (fun y ↦ spacelikeCanonicalV (eH y) (eJ y) (θ y))
        (fun y ↦ spacelikeCanonicalU (eH y) (eJ y) (θ y)) x Y =
      normalConnectionOneForm I cov B hB_symm hB_cont eH eJ x Y +
        inner ℝ (TauCeti.Manifold.mgradient I θ x) Y := by
  have hcosh_md : MDiff (fun y ↦ Real.cosh (θ y)) :=
    ((Real.contDiff_cosh (n := 1)).contMDiff.mdifferentiable one_ne_zero).comp hθ
  have hsinh_md : MDiff (fun y ↦ Real.sinh (θ y)) :=
    ((Real.contDiff_sinh (n := 1)).contMDiff.mdifferentiable one_ne_zero).comp hθ
  have h1_md : MDiff (T% ((fun y ↦ Real.cosh (θ y)) • eH)) :=
    mdifferentiable_smul_section hcosh_md heH
  have h2_md : MDiff (T% ((fun y ↦ Real.sinh (θ y)) • eJ)) :=
    mdifferentiable_smul_section hsinh_md heJ
  have hv_eq : (fun y ↦ spacelikeCanonicalV (eH y) (eJ y) (θ y)) =
      (fun y ↦ Real.cosh (θ y)) • eH - (fun y ↦ Real.sinh (θ y)) • eJ := rfl
  have hcov_v : cov (fun y ↦ spacelikeCanonicalV (eH y) (eJ y) (θ y)) x Y =
      (Real.cosh (θ x) • cov eH x Y + d% (fun y ↦ Real.cosh (θ y)) x Y • eH x) -
        (Real.sinh (θ x) • cov eJ x Y + d% (fun y ↦ Real.sinh (θ y)) x Y • eJ x) := by
    rw [hv_eq, cov.isCovariantDerivativeOnUniv.sub (h1_md x) (h2_md x)]
    simp only [sub_apply,
      cov.covariantDerivative_smul_section_apply (hcosh_md x) (heH x) Y,
      cov.covariantDerivative_smul_section_apply (hsinh_md x) (heJ x) Y]
  have hd_cosh : d% (fun y ↦ Real.cosh (θ y)) x Y = Real.sinh (θ x) * mvfderiv I θ x Y := by
    change mvfderiv I (Real.cosh ∘ θ) x Y = _
    rw [TauCeti.mvfderiv_scalar_comp (hθ x) (Real.hasDerivAt_cosh (θ x)).differentiableAt,
      (Real.hasDerivAt_cosh (θ x)).deriv, smul_apply, smul_eq_mul]
  have hd_sinh : d% (fun y ↦ Real.sinh (θ y)) x Y = Real.cosh (θ x) * mvfderiv I θ x Y := by
    change mvfderiv I (Real.sinh ∘ θ) x Y = _
    rw [TauCeti.mvfderiv_scalar_comp (hθ x) (Real.hasDerivAt_sinh (θ x)).differentiableAt,
      (Real.hasDerivAt_sinh (θ x)).deriv, smul_apply, smul_eq_mul]
  have heH_self : B x (cov eH x Y) (eH x) = 0 :=
    metric_compat_unit_self hB_symm hcov_metric heH hH x Y
  have heJ_self : B x (cov eJ x Y) (eJ x) = 0 :=
    metric_compat_unit_self hB_symm hcov_metric heJ hJ x Y
  have heJ_eH : B x (cov eJ x Y) (eH x) = -B x (cov eH x Y) (eJ x) :=
    metric_compat_ortho hB_symm hcov_metric heH heJ hHJ x Y
  have hJH : B x (eJ x) (eH x) = 0 := (hB_symm x (eJ x) (eH x)).trans (hHJ x)
  have hch := Real.cosh_sq_sub_sinh_sq (θ x)
  rw [normalConnectionOneForm_apply, hcov_v, hd_cosh, hd_sinh,
    spacelikeCanonicalU_def, TauCeti.Manifold.inner_mgradient]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul,
    hH x, hJ x, hHJ x, hJH, heH_self, heJ_self, heJ_eH]
  calc _ = (Real.cosh (θ x) ^ 2 - Real.sinh (θ x) ^ 2) *
          (B x (cov eH x Y) (eJ x) + mvfderiv I θ x Y) := by ring
    _ = B x (cov eH x Y) (eJ x) + mvfderiv I θ x Y := by rw [hch, one_mul]

end ConnectionForm

section WangYauSpacelike

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)

section ManifoldDefs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J 1 F (fun x : M ↦ TangentSpace J x)]

/-- The hyperbolic boost angle `θ = arsinh(-Δτ / (|H| √(1 + |∇τ|²)))` of the canonical normal
frame in the spacelike mean curvature regime. -/
def spacelikeSurfaceAngle (absH τ : M → ℝ) (x : M) : ℝ :=
  Real.arsinh (-TauCeti.Manifold.laplaceBeltrami J τ x /
    (absH x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient J τ x‖ ^ 2)))

/-- Unfolding lemma for `spacelikeSurfaceAngle`. -/
theorem spacelikeSurfaceAngle_def (absH τ : M → ℝ) (x : M) :
    spacelikeSurfaceAngle J absH τ x =
      Real.arsinh (-TauCeti.Manifold.laplaceBeltrami J τ x /
        (absH x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient J τ x‖ ^ 2))) :=
  rfl

/-- For a constant time function `τ = c`, `spacelikeSurfaceAngle` vanishes. -/
@[simp]
theorem spacelikeSurfaceAngle_const (absH : M → ℝ) (c : ℝ) (x : M) :
    spacelikeSurfaceAngle J absH (fun _ ↦ c) x = 0 := by
  simp [spacelikeSurfaceAngle_def, TauCeti.Manifold.laplaceBeltrami_const]

/-- The Wang--Yau mass surface density `ρ` for a $2$-surface with spacelike mean curvature,
using the squared $(\Delta\tau)^2$ term inside each radical. -/
def spacelikeMassDensity (normH₀ normH τ : M → ℝ) (x : M) : ℝ :=
  let gradSq := inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x)
  let lap := TauCeti.Manifold.laplaceBeltrami J τ x
  (Real.sqrt (normH₀ x ^ 2 + lap ^ 2 / (1 + gradSq)) -
    Real.sqrt (normH x ^ 2 + lap ^ 2 / (1 + gradSq))) /
    Real.sqrt (1 + gradSq)

/-- Unfolding lemma for `spacelikeMassDensity`. -/
theorem spacelikeMassDensity_def (normH₀ normH τ : M → ℝ) (x : M) :
    spacelikeMassDensity J normH₀ normH τ x =
      (Real.sqrt (normH₀ x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami J τ x ^ 2 /
            (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x))) -
        Real.sqrt (normH x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami J τ x ^ 2 /
            (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x)))) /
        Real.sqrt (1 +
          inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x)) :=
  rfl

/-- For a constant time function `τ = c` and `0 ≤ |H₀|`, `0 ≤ |H|`, `spacelikeMassDensity`
reduces to `|H₀| - |H|`. -/
theorem spacelikeMassDensity_const {normH₀ normH : M → ℝ} {x : M}
    (h0 : 0 ≤ normH₀ x) (h : 0 ≤ normH x) (c : ℝ) :
    spacelikeMassDensity J normH₀ normH (fun _ ↦ c) x = normH₀ x - normH x := by
  simp [spacelikeMassDensity_def, TauCeti.Manifold.laplaceBeltrami_const,
    TauCeti.Manifold.mgradient_const, Real.sqrt_sq h0, Real.sqrt_sq h]

/-- The Wang--Yau optimal-embedding current vector field `j = ρ ∇τ - α_{v_0} + α_v`. -/
def spacelikeCurrent (normH₀ normH τ : M → ℝ)
    (αv₀ αv : (x : M) → TangentSpace J x) (x : M) : TangentSpace J x :=
  spacelikeMassDensity J normH₀ normH τ x • TauCeti.Manifold.mgradient J τ x - αv₀ x + αv x

/-- Unfolding lemma for `spacelikeCurrent`. -/
theorem spacelikeCurrent_def (normH₀ normH τ : M → ℝ)
    (αv₀ αv : (x : M) → TangentSpace J x) (x : M) :
    spacelikeCurrent J normH₀ normH τ αv₀ αv x =
      spacelikeMassDensity J normH₀ normH τ x • TauCeti.Manifold.mgradient J τ x - αv₀ x + αv x :=
  rfl

/-- For a constant time function `τ = c`, `spacelikeCurrent` reduces to `-α_{v_0} + α_v`. -/
theorem spacelikeCurrent_const (normH₀ normH : M → ℝ)
    (αv₀ αv : (x : M) → TangentSpace J x) (c : ℝ) (x : M) :
    spacelikeCurrent J normH₀ normH (fun _ ↦ c) αv₀ αv x = -αv₀ x + αv x := by
  simp [spacelikeCurrent_def, TauCeti.Manifold.mgradient_const]

/-- Expansion of `spacelikeCurrent` in the reference frame connections
`α_{v_0} = α_{H_0} + ∇θ_0` and `α_v = α_H + ∇θ`. -/
theorem spacelikeCurrent_eq_ref_frame (normH₀ normH τ θ₀ θ : M → ℝ)
    (αH₀ αH αv₀ αv : (x : M) → TangentSpace J x)
    (hα₀ : ∀ x, αv₀ x = αH₀ x + TauCeti.Manifold.mgradient J θ₀ x)
    (hα : ∀ x, αv x = αH x + TauCeti.Manifold.mgradient J θ x) (x : M) :
    spacelikeCurrent J normH₀ normH τ αv₀ αv x =
      spacelikeMassDensity J normH₀ normH τ x • TauCeti.Manifold.mgradient J τ x -
        αH₀ x - TauCeti.Manifold.mgradient J θ₀ x + αH x + TauCeti.Manifold.mgradient J θ x := by
  rw [spacelikeCurrent_def, hα₀ x, hα x]
  abel

private theorem absH_mul_cosh_eq_sqrt {absH lap gradSq : ℝ} (habsH : 0 < absH)
    (hgrad : 0 ≤ gradSq) {θ : ℝ}
    (hsinh : Real.sinh θ = -lap / (absH * Real.sqrt (1 + gradSq))) :
    absH * Real.cosh θ = Real.sqrt (absH ^ 2 + lap ^ 2 / (1 + gradSq)) := by
  have hs_pos : 0 < Real.sqrt (1 + gradSq) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 + gradSq) ^ 2 = 1 + gradSq := Real.sq_sqrt (by linarith)
  have hcosh_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hhyp : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hsq_eq : (absH * Real.cosh θ) ^ 2 = absH ^ 2 + lap ^ 2 / (1 + gradSq) := by
    calc (absH * Real.cosh θ) ^ 2
        = absH ^ 2 * Real.cosh θ ^ 2 := by ring
      _ = absH ^ 2 * (1 + (-lap / (absH * Real.sqrt (1 + gradSq))) ^ 2) := by rw [hhyp, hsinh]
      _ = absH ^ 2 + lap ^ 2 / Real.sqrt (1 + gradSq) ^ 2 := by
        have habs_ne : absH ≠ 0 := habsH.ne'
        have hs_ne : Real.sqrt (1 + gradSq) ≠ 0 := hs_pos.ne'
        field_simp [habs_ne, hs_ne]
      _ = absH ^ 2 + lap ^ 2 / (1 + gradSq) := by rw [hs_sq]
  rw [← hsq_eq, Real.sqrt_sq (mul_nonneg habsH.le hcosh_pos.le)]

/-- Pointwise agreement of `spacelikeMassDensity` with `(normH₀ * cosh θ₀ - normH * cosh θ) /
√(1 + |∇τ|²)` when `θ₀` and `θ` solve the hyperbolic canonical gauge equations. -/
theorem spacelikeMassDensity_eq_canonical_cosh {normH₀ normH τ θ₀ θ : M → ℝ} {x : M}
    (h0 : 0 < normH₀ x) (h : 0 < normH x)
    (hθ₀ : Real.sinh (θ₀ x) = -TauCeti.Manifold.laplaceBeltrami J τ x /
      (normH₀ x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x))))
    (hθ : Real.sinh (θ x) = -TauCeti.Manifold.laplaceBeltrami J τ x /
      (normH x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x)))) :
    spacelikeMassDensity J normH₀ normH τ x =
      (normH₀ x * Real.cosh (θ₀ x) - normH x * Real.cosh (θ x)) /
        Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
          (TauCeti.Manifold.mgradient J τ x)) := by
  have hgnn : 0 ≤ inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x) :=
    real_inner_self_nonneg
  rw [spacelikeMassDensity_def, absH_mul_cosh_eq_sqrt h0 hgnn hθ₀,
    absH_mul_cosh_eq_sqrt h hgnn hθ]

/-- Pointwise Hamiltonian decomposition `ρ + ⟪j, ∇τ⟫ = (√(1 + |∇τ|²) |H₀| cosh θ₀ - ⟪α_{v_0}, ∇τ⟫)
- (√(1 + |∇τ|²) |H| cosh θ - ⟪α_v, ∇τ⟫)` in the canonical gauge. -/
theorem spacelikeMassDensity_add_inner_current_eq {normH₀ normH τ θ₀ θ : M → ℝ}
    {αv₀ αv : (x : M) → TangentSpace J x} {x : M}
    (h0 : 0 < normH₀ x) (h : 0 < normH x)
    (hθ₀ : Real.sinh (θ₀ x) = -TauCeti.Manifold.laplaceBeltrami J τ x /
      (normH₀ x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x))))
    (hθ : Real.sinh (θ x) = -TauCeti.Manifold.laplaceBeltrami J τ x /
      (normH x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x)))) :
    spacelikeMassDensity J normH₀ normH τ x +
        inner ℝ (spacelikeCurrent J normH₀ normH τ αv₀ αv x) (TauCeti.Manifold.mgradient J τ x) =
      (Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x)) * normH₀ x * Real.cosh (θ₀ x) -
        inner ℝ (αv₀ x) (TauCeti.Manifold.mgradient J τ x)) -
      (Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x)) * normH x * Real.cosh (θ x) -
        inner ℝ (αv x) (TauCeti.Manifold.mgradient J τ x)) := by
  set gradSq := inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x)
  have hgnn : 0 ≤ gradSq := real_inner_self_nonneg
  have hs_pos : 0 < Real.sqrt (1 + gradSq) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 + gradSq) ^ 2 = 1 + gradSq := Real.sq_sqrt (by linarith)
  rw [spacelikeCurrent_def, inner_add_left, inner_sub_left, real_inner_smul_left,
    spacelikeMassDensity_eq_canonical_cosh J h0 h hθ₀ hθ]
  have hdiv : (1 + gradSq) / Real.sqrt (1 + gradSq) = Real.sqrt (1 + gradSq) := by
    calc (1 + gradSq) / Real.sqrt (1 + gradSq)
        = Real.sqrt (1 + gradSq) ^ 2 / Real.sqrt (1 + gradSq) := by rw [hs_sq]
      _ = Real.sqrt (1 + gradSq) := by rw [sq, mul_div_cancel_right₀ _ hs_pos.ne']
  have hcancel :
      (normH₀ x * Real.cosh (θ₀ x) - normH x * Real.cosh (θ x)) / Real.sqrt (1 + gradSq) +
        (normH₀ x * Real.cosh (θ₀ x) - normH x * Real.cosh (θ x)) / Real.sqrt (1 + gradSq) *
          gradSq =
      Real.sqrt (1 + gradSq) * normH₀ x * Real.cosh (θ₀ x) -
        Real.sqrt (1 + gradSq) * normH x * Real.cosh (θ x) := by
    have hfactor :
        (normH₀ x * Real.cosh (θ₀ x) - normH x * Real.cosh (θ x)) / Real.sqrt (1 + gradSq) +
          (normH₀ x * Real.cosh (θ₀ x) - normH x * Real.cosh (θ x)) / Real.sqrt (1 + gradSq) *
            gradSq =
        (normH₀ x * Real.cosh (θ₀ x) - normH x * Real.cosh (θ x)) *
          ((1 + gradSq) / Real.sqrt (1 + gradSq)) := by ring
    rw [hfactor, hdiv]
    ring
  linarith

/-- Continuity of `spacelikeMassDensity` when `normH₀` and `normH` are continuous and `τ` is
`C²`. -/
theorem continuous_spacelikeMassDensity {normH₀ normH τ : M → ℝ}
    (hnormH₀ : Continuous normH₀) (hnormH : Continuous normH)
    (hτ : ContMDiff J 𝓘(ℝ) 2 τ) :
    Continuous (spacelikeMassDensity J normH₀ normH τ) := by
  let _ : IsManifold J (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold J 2 M)
  let _ : IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  have hgrad : Continuous (fun x ↦
      (⟨x, TauCeti.Manifold.mgradient J τ x⟩ : TangentBundle J M)) := by
    have h1 : ContMDiff J 𝓘(ℝ) (1 + 1) τ := by simpa only [one_add_one_eq_two] using hτ
    exact (TauCeti.Manifold.contMDiff_mgradient (I := J) (n := 1) h1).continuous
  have hgradSq : Continuous (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x)) :=
    hgrad.inner_bundle hgrad
  have h1grad : Continuous (fun x ↦
      1 + inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x)) :=
    continuous_const.add hgradSq
  have h1grad_ne : ∀ x,
      1 + inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x) ≠ 0 := by
    intro x
    have hnn : 0 ≤ inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x) :=
      real_inner_self_nonneg
    linarith
  have hsqrt1_ne : ∀ x,
      Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x)) ≠ 0 :=
    fun x ↦ (Real.sqrt_pos.mpr (by
      have hnn : 0 ≤ inner ℝ (TauCeti.Manifold.mgradient J τ x)
          (TauCeti.Manifold.mgradient J τ x) := real_inner_self_nonneg
      linarith)).ne'
  have hlap : Continuous (TauCeti.Manifold.laplaceBeltrami J τ) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hτ
  have hquot : Continuous (fun x ↦
      TauCeti.Manifold.laplaceBeltrami J τ x ^ 2 /
        (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x) (TauCeti.Manifold.mgradient J τ x))) :=
    (hlap.pow 2).div h1grad h1grad_ne
  exact (((hnormH₀.pow 2).add hquot).sqrt.sub ((hnormH.pow 2).add hquot).sqrt).div
    h1grad.sqrt hsqrt1_ne

section ClosedManifoldQLE

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x)]

/-- The Wang--Yau quasi-local energy `QLE = (1 / 8π) ∫_M (ρ + ⟪j, ∇τ⟫) dV` on a closed
Riemannian manifold `M`. -/
def spacelikeQLE (normH₀ normH τ : M → ℝ)
    (αv₀ αv : (x : M) → TangentSpace J x) : ℝ :=
  (1 / (8 * Real.pi)) *
    ∫ x : M,
      (spacelikeMassDensity J normH₀ normH τ x +
        inner ℝ (spacelikeCurrent J normH₀ normH τ αv₀ αv x) (TauCeti.Manifold.mgradient J τ x))
      ∂TauCeti.riemannianVolume J M

/-- Unfolding lemma for `spacelikeQLE`. -/
theorem spacelikeQLE_def (normH₀ normH τ : M → ℝ)
    (αv₀ αv : (x : M) → TangentSpace J x) :
    spacelikeQLE J normH₀ normH τ αv₀ αv =
      (1 / (8 * Real.pi)) *
        ∫ x : M,
          (spacelikeMassDensity J normH₀ normH τ x +
            inner ℝ (spacelikeCurrent J normH₀ normH τ αv₀ αv x)
              (TauCeti.Manifold.mgradient J τ x))
          ∂TauCeti.riemannianVolume J M :=
  rfl

/-- The Wang--Yau quasi-local mass `QLM = (1 / 8π) ∫_M ρ dV` on a closed Riemannian manifold `M`. -/
def spacelikeQLM (normH₀ normH τ : M → ℝ) : ℝ :=
  (1 / (8 * Real.pi)) *
    ∫ x : M, spacelikeMassDensity J normH₀ normH τ x ∂TauCeti.riemannianVolume J M

/-- Unfolding lemma for `spacelikeQLM`. -/
theorem spacelikeQLM_def (normH₀ normH τ : M → ℝ) :
    spacelikeQLM J normH₀ normH τ =
      (1 / (8 * Real.pi)) *
        ∫ x : M, spacelikeMassDensity J normH₀ normH τ x ∂TauCeti.riemannianVolume J M :=
  rfl

/-- Reference spacetime vanishing: when `normH = normH₀` and `αv = αv₀`, `spacelikeQLE` and
`spacelikeQLM` both vanish. -/
theorem spacelikeQLE_and_spacelikeQLM_eq_zero_of_ref (normH₀ τ : M → ℝ)
    (αv₀ : (x : M) → TangentSpace J x) :
    spacelikeQLE J normH₀ normH₀ τ αv₀ αv₀ = 0 ∧
      spacelikeQLM J normH₀ normH₀ τ = 0 := by
  have hρ : ∀ x : M, spacelikeMassDensity J normH₀ normH₀ τ x = 0 := by
    intro x
    rw [spacelikeMassDensity_def, sub_self, zero_div]
  have hj : ∀ x : M, spacelikeCurrent J normH₀ normH₀ τ αv₀ αv₀ x = 0 := by
    intro x
    rw [spacelikeCurrent_def, hρ x, zero_smul, zero_sub, neg_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [spacelikeQLE_def]
    simp only [hρ, hj, inner_zero_left, add_zero, integral_zero, mul_zero]
  · rw [spacelikeQLM_def]
    simp only [hρ, integral_zero, mul_zero]

/-- Evaluating `spacelikeQLE` at a constant time function `τ = c` yields
`(1 / 8π) ∫_M (|H₀| - |H|) dV`. -/
theorem spacelikeQLE_const_eq {normH₀ normH : M → ℝ}
    (h0 : ∀ x, 0 ≤ normH₀ x) (h : ∀ x, 0 ≤ normH x)
    (αv₀ αv : (x : M) → TangentSpace J x) (c : ℝ) :
    spacelikeQLE J normH₀ normH (fun _ ↦ c) αv₀ αv =
      (1 / (8 * Real.pi)) * ∫ x, (normH₀ x - normH x) ∂TauCeti.riemannianVolume J M := by
  simp only [spacelikeQLE_def, TauCeti.Manifold.mgradient_const, Pi.zero_apply,
    inner_zero_right, add_zero]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    spacelikeMassDensity_const J (h0 x) (h x) c)

end ClosedManifoldQLE

end ManifoldDefs

section ClosedManifoldDivFree

/-- **Reduction of QLE to QLM under the optimal embedding equation.** On a closed Riemannian
manifold `M`, when `j = spacelikeCurrent J normH₀ normH τ αv₀ αv` is divergence-free
(`divergence J j = 0`), `spacelikeQLE` reduces to `spacelikeQLM`. -/
theorem spacelikeQLE_eq_spacelikeQLM_of_divergence_eq_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
    [J.Boundaryless] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J 1 F (fun x : M ↦ TangentSpace J x)]
    [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x)]
    {normH₀ normH τ : M → ℝ}
    {αv₀ αv : (x : M) → TangentSpace J x}
    (hnormH₀ : Continuous normH₀) (hnormH : Continuous normH)
    (hτ : ContMDiff J 𝓘(ℝ) 2 τ)
    (hj : ContMDiff J J.tangent 1 (T% (spacelikeCurrent J normH₀ normH τ αv₀ αv)))
    (hdiv : ∀ x : M,
      TauCeti.Manifold.divergence J (spacelikeCurrent J normH₀ normH τ αv₀ αv) x = 0) :
    spacelikeQLE J normH₀ normH τ αv₀ αv = spacelikeQLM J normH₀ normH τ := by
  let _ : IsManifold J (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold J 2 M)
  have hρ_int : Integrable (spacelikeMassDensity J normH₀ normH τ)
      (TauCeti.riemannianVolume J M) :=
    (continuous_spacelikeMassDensity J hnormH₀ hnormH hτ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad_cont : Continuous (fun x : M ↦
      (⟨x, TauCeti.Manifold.mgradient J τ x⟩ : TangentBundle J M)) := by
    have h1 : ContMDiff J 𝓘(ℝ) (1 + 1) τ := by simpa only [one_add_one_eq_two] using hτ
    exact (TauCeti.Manifold.contMDiff_mgradient (I := J) (n := 1) h1).continuous
  have hinner_int : Integrable (fun x : M ↦
      inner ℝ (spacelikeCurrent J normH₀ normH τ αv₀ αv x) (TauCeti.Manifold.mgradient J τ x))
      (TauCeti.riemannianVolume J M) :=
    (hj.continuous.inner_bundle hgrad_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hτ1 : ContMDiff J 𝓘(ℝ) 1 τ := hτ.of_le one_le_two
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := J) hτ1
    (HasCompactSupport.of_compactSpace τ) hj
  have hdiv_zero : ∫ x : M,
      τ x * TauCeti.Manifold.divergence J (spacelikeCurrent J normH₀ normH τ αv₀ αv) x
      ∂TauCeti.riemannianVolume J M = 0 := by
    simp only [hdiv, mul_zero, integral_zero]
  have hinner_eq : (fun x : M ↦
      mvfderiv J τ x (spacelikeCurrent J normH₀ normH τ αv₀ αv x)) =
      fun x : M ↦
        inner ℝ (spacelikeCurrent J normH₀ normH τ αv₀ αv x)
          (TauCeti.Manifold.mgradient J τ x) := by
    funext x
    exact (TauCeti.Manifold.inner_mgradient_right
      (spacelikeCurrent J normH₀ normH τ αv₀ αv x)).symm
  have hinner_zero : ∫ x : M,
      inner ℝ (spacelikeCurrent J normH₀ normH τ αv₀ αv x) (TauCeti.Manifold.mgradient J τ x)
      ∂TauCeti.riemannianVolume J M = 0 := by
    rw [← hinner_eq]
    linarith
  rw [spacelikeQLE_def, spacelikeQLM_def, integral_add hρ_int hinner_int, hinner_zero, add_zero]

end ClosedManifoldDivFree

end WangYauSpacelike

/-! ### 4. Section 3 Obstruction & Concrete Schwarzschild Trapped-Sphere Witness -/

section Obstruction

/-- Pointwise sign-definiteness of `B T H` for a normal-tangential vector `T = N • u + vecN`
(`N > 0`) paired with a timelike-component mean curvature vector `H = -k • v + p • u` (`p < 0`):
`B T H = -N * p > 0`. -/
theorem timelike_observer_pairing_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {u v vecN : V}
    (huu : B u u = -1) (huv : B u v = 0)
    (hNu : B vecN u = 0) (hNv : B vecN v = 0)
    {N k p : ℝ} (hN : 0 < N) (hp : p < 0) :
    let T := N • u + vecN
    let H := -k • v + p • u
    B T H = -N * p ∧ 0 < B T H := by
  dsimp only
  have hval : B (N • u + vecN) (-k • v + p • u) = -N * p := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hNu, hNv]
    ring
  exact ⟨hval, by rw [hval]; nlinarith⟩

/-- For a future-trapped surface (`θPlus < 0` and `θMinus < 0`) with mean curvature vector
`H = (θMinus / 2) • lPlus + (θPlus / 2) • lMinus` in a null normal pair `(lPlus, lMinus)`,
setting `u = (1 / 2) • (lPlus + lMinus)` yields `B T H = -N * ((θPlus + θMinus) / 2) > 0` for
any `T = N • u + vecN` with `N > 0`. -/
theorem timelike_observer_pairing_pos_of_trapped {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {lPlus lMinus vecN : V}
    (hp : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus)
    (hN_plus : B vecN lPlus = 0) (hN_minus : B vecN lMinus = 0)
    {N θPlus θMinus : ℝ} (hN : 0 < N) (hPlus : θPlus < 0) (hMinus : θMinus < 0) :
    let u := (1 / 2 : ℝ) • (lPlus + lMinus)
    let T := N • u + vecN
    let H := (θMinus / 2) • lPlus + (θPlus / 2) • lMinus
    B T H = -N * ((θPlus + θMinus) / 2) ∧ 0 < B T H := by
  obtain ⟨hplus, hminus, hpm⟩ := (TauCeti.Manifold.isNullNormalPair_iff B lPlus lMinus).mp hp
  have hmp : B lMinus lPlus = -2 := (hB.eq lMinus lPlus).trans hpm
  let u := (1 / 2 : ℝ) • (lPlus + lMinus)
  let v := (1 / 2 : ℝ) • (lPlus - lMinus)
  have huu : B u u = -1 := by
    dsimp only [u]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hplus, hminus, hpm, hmp]
    ring
  have huv : B u v = 0 := by
    dsimp only [u, v]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hplus, hminus, hpm, hmp]
    ring
  have hNu : B vecN u = 0 := by
    dsimp only [u]
    simp only [map_add, map_smul, smul_eq_mul, hN_plus, hN_minus]
    ring
  have hNv : B vecN v = 0 := by
    dsimp only [v]
    simp only [map_sub, map_smul, smul_eq_mul, hN_plus, hN_minus]
    ring
  have hH_eq : (θMinus / 2) • lPlus + (θPlus / 2) • lMinus =
      -((θPlus - θMinus) / 2) • v + ((θPlus + θMinus) / 2) • u := by
    dsimp only [u, v]
    simp only [smul_sub, smul_add, smul_smul]
    module
  have hp_neg : (θPlus + θMinus) / 2 < 0 := by linarith
  have hres := timelike_observer_pairing_pos (k := (θPlus - θMinus) / 2)
    huu huv hNu hNv hN hp_neg
  dsimp only at hres ⊢
  rw [hH_eq]
  exact hres

/-- On any nonempty closed Riemannian manifold `M`, `-laplaceBeltrami J τ` cannot be strictly
positive everywhere for any `C²` function `τ : M → ℝ`. -/
theorem not_forall_neg_laplaceBeltrami_pos_manifold
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J 1 F (fun x : M ↦ TangentSpace J x)]
    [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x)]
    {τ : M → ℝ} (hτ : ContMDiff J 𝓘(ℝ) 2 τ) :
    ¬ ∀ x : M, 0 < -TauCeti.Manifold.laplaceBeltrami J τ x := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  intro hpos
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hcont : Continuous (fun x : M ↦ -TauCeti.Manifold.laplaceBeltrami J τ x) :=
    (TauCeti.Manifold.continuous_laplaceBeltrami hτ).neg
  have hint : Integrable (fun x : M ↦ -TauCeti.Manifold.laplaceBeltrami J τ x)
      (TauCeti.riemannianVolume J M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint_pos : 0 < ∫⁻ x : M, ENNReal.ofReal (-TauCeti.Manifold.laplaceBeltrami J τ x)
      ∂TauCeti.riemannianVolume J M :=
    TauCeti.lintegral_riemannianVolume_pos hcont ⟨x₀, hpos x₀⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (hpos x).le),
    ENNReal.ofReal_pos] at hlint_pos
  have hint_zero : ∫ x : M, (-TauCeti.Manifold.laplaceBeltrami J τ x)
      ∂TauCeti.riemannianVolume J M = 0 := by
    rw [integral_neg,
      TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hτ (HasCompactSupport.of_compactSpace τ),
      neg_zero]
  linarith

/-- On a nonempty closed Riemannian manifold `(S, σ)`, `-laplaceBeltrami J τ` cannot be strictly
positive everywhere for any `C²` function `τ : WithMetric σ → ℝ`. -/
theorem not_forall_neg_laplaceBeltrami_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
    [CompactSpace S] [T2Space S] [Nonempty S]
    (σ : ContMDiffRiemannianMetric J ∞ F (fun s : S ↦ TangentSpace J s))
    {τ : TauCeti.WithMetric σ → ℝ} (hτ : ContMDiff J 𝓘(ℝ) 2 τ) :
    ¬ ∀ x : TauCeti.WithMetric σ, 0 < -TauCeti.Manifold.laplaceBeltrami J τ x := by
  let _ : T2Space (TauCeti.WithMetric σ) := (TauCeti.WithMetric.homeomorph σ).symm.t2Space
  let _ : Nonempty (TauCeti.WithMetric σ) :=
    Nonempty.map (TauCeti.WithMetric.toWithMetric σ) ‹Nonempty S›
  exact not_forall_neg_laplaceBeltrami_pos_manifold J hτ

/-- **Breakdown of the timelike-`T` canonical gauge on closed timelike-`H` surfaces**: on a
nonempty closed Riemannian manifold `(S, σ)` with a family of normal planes `(u x, v x)` and
mean curvature vectors `H x = -k x • v x + p x • u x` having `p x < 0` everywhere, for any `C²`
function `τ : WithMetric σ → ℝ` there exists no normal-tangential vector field
`T x = N x • u x + vecN x` (`N x > 0`) satisfying `B x (T x) (H x) = -laplaceBeltrami J τ x`
everywhere. -/
theorem no_timelike_canonical_gauge_on_closed
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
    [CompactSpace S] [T2Space S] [Nonempty S]
    (σ : ContMDiffRiemannianMetric J ∞ F (fun s : S ↦ TangentSpace J s))
    {V : TauCeti.WithMetric σ → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (B : ∀ x, LinearMap.BilinForm ℝ (V x))
    (u v : ∀ x, V x)
    (huu : ∀ x, B x (u x) (u x) = -1) (huv : ∀ x, B x (u x) (v x) = 0)
    (k p : TauCeti.WithMetric σ → ℝ) (hp : ∀ x, p x < 0)
    (τ : TauCeti.WithMetric σ → ℝ) (hτ : ContMDiff J 𝓘(ℝ) 2 τ) :
    ¬ ∃ (N : TauCeti.WithMetric σ → ℝ) (vecN : ∀ x, V x),
      (∀ x, 0 < N x) ∧ (∀ x, B x (vecN x) (u x) = 0) ∧ (∀ x, B x (vecN x) (v x) = 0) ∧
        ∀ x, B x (N x • u x + vecN x) (-(k x) • v x + (p x) • u x) =
          -TauCeti.Manifold.laplaceBeltrami J τ x := by
  rintro ⟨N, vecN, hN, hNu, hNv, hgauge⟩
  refine not_forall_neg_laplaceBeltrami_pos J σ hτ fun x ↦ ?_
  rw [← hgauge x]
  exact (timelike_observer_pairing_pos (huu x) (huv x) (hNu x) (hNv x) (hN x) (hp x)).2

/-- **Breakdown of the timelike-`T` canonical gauge on closed future-trapped surfaces**: on a
nonempty closed Riemannian manifold `(S, σ)` with null normal pairs `(lPlus x, lMinus x)` and
future-trapped null expansions `θPlus x < 0` and `θMinus x < 0` everywhere, for any `C²`
function `τ : WithMetric σ → ℝ` there exists no normal-tangential vector field
`T x = N x • ((1 / 2) • (lPlus x + lMinus x)) + vecN x` (`N x > 0`) satisfying the Wang--Yau
canonical gauge everywhere. -/
theorem no_timelike_canonical_gauge_of_trapped_on_closed
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
    [CompactSpace S] [T2Space S] [Nonempty S]
    (σ : ContMDiffRiemannianMetric J ∞ F (fun s : S ↦ TangentSpace J s))
    {V : TauCeti.WithMetric σ → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (B : ∀ x, LinearMap.BilinForm ℝ (V x)) (hB : ∀ x, (B x).IsSymm)
    (lPlus lMinus : ∀ x, V x)
    (hnull : ∀ x, TauCeti.Manifold.IsNullNormalPair (B x) (lPlus x) (lMinus x))
    (θPlus θMinus : TauCeti.WithMetric σ → ℝ)
    (hPlus : ∀ x, θPlus x < 0) (hMinus : ∀ x, θMinus x < 0)
    (τ : TauCeti.WithMetric σ → ℝ) (hτ : ContMDiff J 𝓘(ℝ) 2 τ) :
    ¬ ∃ (N : TauCeti.WithMetric σ → ℝ) (vecN : ∀ x, V x),
      (∀ x, 0 < N x) ∧ (∀ x, B x (vecN x) (lPlus x) = 0) ∧
        (∀ x, B x (vecN x) (lMinus x) = 0) ∧
        ∀ x, B x (N x • ((1 / 2 : ℝ) • (lPlus x + lMinus x)) + vecN x)
          ((θMinus x / 2) • lPlus x + (θPlus x / 2) • lMinus x) =
            -TauCeti.Manifold.laplaceBeltrami J τ x := by
  rintro ⟨N, vecN, hN, hNp, hNm, hgauge⟩
  refine not_forall_neg_laplaceBeltrami_pos J σ hτ fun x ↦ ?_
  rw [← hgauge x]
  exact (timelike_observer_pairing_pos_of_trapped (hB x) (hnull x) (hNp x) (hNm x)
    (hN x) (hPlus x) (hMinus x)).2

/-! #### Concrete Schwarzschild Trapped-Sphere Witness (`r = 1 < 2M`, `M = 1`) -/

section SchwarzschildWitness

private theorem vec4_two (a b c d : ℝ) : ![a, b, c, d] 2 = c := rfl
private theorem vec4_three (a b c d : ℝ) : ![a, b, c, d] 3 = d := rfl

/-- The Schwarzschild trapped mean curvature vector `(-1) • lPlus + (-1) • lMinus` at `M = 1`,
`r = 1` in ingoing Eddington--Finkelstein coordinates (`Θ_+ = Θ_- = -2`). -/
def schwarzschildTrappedH : Fin 4 → ℝ :=
  (-1 : ℝ) • TauCeti.Manifold.schwarzschildNullOut 1 1 +
    (-1 : ℝ) • TauCeti.Manifold.schwarzschildNullIn

/-- Unfolding lemma for `schwarzschildTrappedH`. -/
theorem schwarzschildTrappedH_def :
    schwarzschildTrappedH =
      (-1 : ℝ) • TauCeti.Manifold.schwarzschildNullOut 1 1 +
        (-1 : ℝ) • TauCeti.Manifold.schwarzschildNullIn :=
  rfl

/-- Symmetry of the Eddington--Finkelstein bilinear form `Matrix.toBilin' (efMetric κ f x)`. -/
theorem isSymm_efMetric_toBilin' (κ : ℝ) (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Matrix.toBilin' (Lorentzian.efMetric κ f x)).IsSymm := by
  constructor
  intro u w
  change Lorentzian.efBilinForm κ f x u w = Lorentzian.efBilinForm κ f x w u
  simp only [Lorentzian.efBilinForm_apply, Lorentzian.efBilin_eq]
  ring

/-- At `r = 1 < 2` (`M = 1`), the Schwarzschild trapped mean curvature vector
`schwarzschildTrappedH` is strictly timelike (`B H H = -4 < 0`) and past-pointing with respect to
`TauCeti.Manifold.schwarzschildTimeVec 1 1` (`B uRef H = 2 > 0`), so `-schwarzschildTrappedH` is
strictly future-pointing timelike (`B (-H) (-H) = -4 < 0 ∧ B uRef (-H) = -2 < 0`) and every
future-pointing timelike vector `T` has `0 < B T schwarzschildTrappedH`. -/
theorem schwarzschildTrappedH_timelike_and_neg_future {x : Fin 4 → ℝ} (hr : x 1 = 1) :
    let B := Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
    let uRef := TauCeti.Manifold.schwarzschildTimeVec 1 1
    let H := schwarzschildTrappedH
    B H H = -4 ∧ B uRef H = 2 ∧
      (B (-H) (-H) < 0 ∧ B uRef (-H) < 0) ∧
      ∀ T : Fin 4 → ℝ, B T T < 0 → B uRef T < 0 → 0 < B T H := by
  have heval : ∀ u w : Fin 4 → ℝ,
      Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x) u w =
        u 0 * w 0 + (u 0 * w 1 + u 1 * w 0) +
          (u 2 * w 2 + Real.sin (x 2) ^ 2 * (u 3 * w 3)) := by
    intro u w
    change Lorentzian.efBilinForm 1 (fun _ r ↦ 1 - 2 * 1 / r) x u w = _
    rw [Lorentzian.efBilinForm_apply, Lorentzian.efBilin_eq, hr]
    ring
  have hOut : TauCeti.Manifold.schwarzschildNullOut 1 1 = ![2, 1 - 2 * 1 / 1, 0, 0] := rfl
  have hIn : TauCeti.Manifold.schwarzschildNullIn = ![0, -1, 0, 0] := rfl
  have hTime : TauCeti.Manifold.schwarzschildTimeVec 1 1 =
      ![1, ((1 - 2 * 1 / 1) - 1) / 2, 0, 0] := rfl
  have hH_coords : schwarzschildTrappedH = ![-2, 2, 0, 0] := by
    rw [schwarzschildTrappedH_def, hOut, hIn]
    ext i
    fin_cases i <;> simp
  have huRef_coords : TauCeti.Manifold.schwarzschildTimeVec 1 1 = ![1, -1, 0, 0] := by
    rw [hTime]
    ext i
    fin_cases i <;> simp
  dsimp only
  have hHH : Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
      schwarzschildTrappedH schwarzschildTrappedH = -4 := by
    rw [heval, hH_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
    norm_num
  have huH : Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
      (TauCeti.Manifold.schwarzschildTimeVec 1 1) schwarzschildTrappedH = 2 := by
    rw [heval, huRef_coords, hH_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
    norm_num
  refine ⟨hHH, huH, ⟨?_, ?_⟩, ?_⟩
  · simp only [map_neg, LinearMap.neg_apply, neg_neg, hHH]
    norm_num
  · rw [map_neg, huH]
    norm_num
  · intro T _ huT
    rw [heval, huRef_coords] at huT
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three] at huT
    rw [heval, hH_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
    linarith

local instance instFactFinrankThreeCG :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem ortho_null_of_ortho_uv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {lPlus lMinus vecN : V}
    (h1 : B vecN ((1 / 2 : ℝ) • (lPlus + lMinus)) = 0)
    (h2 : B vecN ((1 / 2 : ℝ) • (lPlus - lMinus)) = 0) :
    B vecN lPlus = 0 ∧ B vecN lMinus = 0 := by
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Concrete Schwarzschild Trapped-Sphere Obstruction.** On the trapped coordinate $2$-sphere
$r = 1 < 2M$ ($M = 1$) in Schwarzschild ingoing Eddington--Finkelstein spacetime, modeled on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with `TauCeti.sphereRoundMetric`, for every `C²`
function `τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ`, no future-timelike
normal-tangential vector field `T` satisfies the Wang--Yau canonical gauge. -/
theorem no_timelike_canonical_gauge_schwarzschild_sphere
    {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efExteriorDomain) (hr : x 1 = 1)
    {τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hτ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 τ) :
    let B := Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
    let lPlus := TauCeti.Manifold.schwarzschildNullOut 1 1
    let lMinus := TauCeti.Manifold.schwarzschildNullIn
    let u := (1 / 2 : ℝ) • (lPlus + lMinus)
    let v := (1 / 2 : ℝ) • (lPlus - lMinus)
    TauCeti.Manifold.IsTrappedAt
      (TauCeti.Manifold.nullExpansion (TauCeti.Manifold.efSphereMetric x)
        (TauCeti.Manifold.efSphereMetric_nondegenerate hx)
        (TauCeti.Manifold.efSphereNullSecondFundForm (TauCeti.Manifold.schwarzschildLapse 1)
          TauCeti.Manifold.schwarzschildLapseDt (TauCeti.Manifold.schwarzschildLapseDr 1) x
          (TauCeti.Manifold.schwarzschildNullOut 1 (x 1))))
      (TauCeti.Manifold.nullExpansion (TauCeti.Manifold.efSphereMetric x)
        (TauCeti.Manifold.efSphereMetric_nondegenerate hx)
        (TauCeti.Manifold.efSphereNullSecondFundForm (TauCeti.Manifold.schwarzschildLapse 1)
          TauCeti.Manifold.schwarzschildLapseDt (TauCeti.Manifold.schwarzschildLapseDr 1) x
          TauCeti.Manifold.schwarzschildNullIn)) ∧
    ¬ ∃ (N : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
        (vecN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Fin 4 → ℝ),
      (∀ p, 0 < N p) ∧ (∀ p, B (vecN p) u = 0) ∧ (∀ p, B (vecN p) v = 0) ∧
        ∀ p, B (N p • u + vecN p) schwarzschildTrappedH =
          -TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ p := by
  have htrap := TauCeti.Manifold.isTrappedAt_schwarzschild (M := 1) hx (by linarith)
  refine ⟨htrap, ?_⟩
  let B := Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
  have hB : B.IsSymm := isSymm_efMetric_toBilin' 1 (TauCeti.Manifold.schwarzschildLapse 1) x
  have hnull_pair : TauCeti.Manifold.IsNullNormalPair B
      (TauCeti.Manifold.schwarzschildNullOut 1 1) TauCeti.Manifold.schwarzschildNullIn := by
    have hp := TauCeti.Manifold.isNullNormalPair_schwarzschild 1 x
    rw [hr] at hp
    exact TauCeti.Manifold.IsNullNormalPair.symm hB hp
  have hH_expand : schwarzschildTrappedH =
      ((-2 : ℝ) / 2) • TauCeti.Manifold.schwarzschildNullOut 1 1 +
        ((-2 : ℝ) / 2) • TauCeti.Manifold.schwarzschildNullIn := by
    rw [schwarzschildTrappedH_def]
    norm_num
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  rintro ⟨N, vecN, hN, hNu, hNv, hgauge⟩
  refine not_forall_neg_laplaceBeltrami_pos_manifold (𝓡 2) hτ fun p ↦ ?_
  rw [← hgauge p, hH_expand]
  obtain ⟨hNp, hNm⟩ := ortho_null_of_ortho_uv B (hNu p) (hNv p)
  exact (timelike_observer_pairing_pos_of_trapped hB hnull_pair hNp hNm (hN p)
    (by norm_num : (-2 : ℝ) < 0) (by norm_num : (-2 : ℝ) < 0)).2

/-- Variant of `no_timelike_canonical_gauge_schwarzschild_sphere` formulated via
`TauCeti.WithMetric` applied to `TauCeti.sphereRoundMetric` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem no_timelike_canonical_gauge_schwarzschild_withMetric_sphere
    {x : Fin 4 → ℝ} (hr : x 1 = 1)
    {τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hτ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 τ) :
    let σ := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
      (m := ∞) le_top
    let B := Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
    let u := (1 / 2 : ℝ) •
      (TauCeti.Manifold.schwarzschildNullOut 1 1 + TauCeti.Manifold.schwarzschildNullIn)
    let v := (1 / 2 : ℝ) •
      (TauCeti.Manifold.schwarzschildNullOut 1 1 - TauCeti.Manifold.schwarzschildNullIn)
    ¬ ∃ (N : TauCeti.WithMetric σ → ℝ) (vecN : TauCeti.WithMetric σ → Fin 4 → ℝ),
      (∀ q, 0 < N q) ∧ (∀ q, B (vecN q) u = 0) ∧ (∀ q, B (vecN q) v = 0) ∧
        ∀ q, B (N q • u + vecN q) schwarzschildTrappedH =
          -TauCeti.Manifold.laplaceBeltrami (𝓡 2) (τ ∘ TauCeti.WithMetric.ofWithMetric) q := by
  let σ := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
    (m := ∞) le_top
  let B := Matrix.toBilin' (Lorentzian.efMetric 1 (TauCeti.Manifold.schwarzschildLapse 1) x)
  have hB : B.IsSymm := isSymm_efMetric_toBilin' 1 (TauCeti.Manifold.schwarzschildLapse 1) x
  have hnull_pair : TauCeti.Manifold.IsNullNormalPair B
      (TauCeti.Manifold.schwarzschildNullOut 1 1) TauCeti.Manifold.schwarzschildNullIn := by
    have hp := TauCeti.Manifold.isNullNormalPair_schwarzschild 1 x
    rw [hr] at hp
    exact TauCeti.Manifold.IsNullNormalPair.symm hB hp
  have hH_expand : schwarzschildTrappedH =
      ((-2 : ℝ) / 2) • TauCeti.Manifold.schwarzschildNullOut 1 1 +
        ((-2 : ℝ) / 2) • TauCeti.Manifold.schwarzschildNullIn := by
    rw [schwarzschildTrappedH_def]
    norm_num
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hτ_comp : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (τ ∘ TauCeti.WithMetric.ofWithMetric) :=
    hτ.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := σ))
  dsimp only
  rintro ⟨N, vecN, hN, hNu, hNv, hgauge⟩
  refine no_timelike_canonical_gauge_of_trapped_on_closed (𝓡 2)
    (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) σ
    (fun _ ↦ B) (fun _ ↦ hB)
    (fun _ ↦ TauCeti.Manifold.schwarzschildNullOut 1 1)
    (fun _ ↦ TauCeti.Manifold.schwarzschildNullIn)
    (fun _ ↦ hnull_pair) (fun _ ↦ -2) (fun _ ↦ -2)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (τ ∘ TauCeti.WithMetric.ofWithMetric) hτ_comp
    ⟨N, vecN, hN, fun q ↦ (ortho_null_of_ortho_uv B (hNu q) (hNv q)).1,
      fun q ↦ (ortho_null_of_ortho_uv B (hNu q) (hNv q)).2, fun q ↦ ?_⟩
  rw [← hH_expand]
  exact hgauge q

end SchwarzschildWitness

end Obstruction

end Papers.arxiv_2407_00593

end
