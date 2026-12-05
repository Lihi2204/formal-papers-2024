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

public import PaperLib.Probability.PointProcess.Conditioning
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Cox
public import PaperLib.Probability.RandomMeasure.CoxRandomTest
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Spatial PLCP Carriers, Canonical Measure Bridges, and Palm Models

This module establishes the spatial stochastic-geometry carriers on `EuclideanSpace ℝ (Fin 2)`
for the formalization of `arXiv:2411.16441v3` (*Line-constrained nearest-neighbor distance
distributions and two-turn bounds for Poisson line Cox processes*, Section 2):

1. **Line Parameterization and Measure Bridges**:
   - The parameter domain `def1ParamSpace = [0, π) × ℝ` with intensity
     `def1PlpIntensity lam = ENNReal.ofReal lam • (volume.restrict (Ico 0 π)).prod volume`
     (Definition 2.1, eq. `eq:line-intensity`).
   - Equivalence with `ProbabilityTheory.isotropicCroftonIntensity` via `carrierToNormalParam`,
     secant intersection pushforward along `L_0` via `secantCoord 0`, and equivalence with
     `ProbabilityTheory.plpIntensityMeasure` on `[0, 2π) × (0, ∞)` via `domainParamMap`
     (connecting Definition 2.1 to `ProbabilityTheory.integral_totalChordLength_poissonLineProcess`,
     giving eq. `eq:line-length-density`).
2. **Spatial PLCP Palm Models**:
   - `IsTypicalPointPLCP` (reduced Palm setting of a typical PLCP point, Section 2.2(a)),
   - `IsTypicalIntersectionPLCP` (fixed-angle conditional typical PLP intersection, Section 4.2),
   - `intersectionAngleMeasure` (vertex-Palm angle law with density $\frac{1}{2}\sin\theta$ on
     $(0, \pi)$, Lemma 4.1) and `IsRandomAngleTypicalIntersectionPLCP` (typical PLP intersection
     with random sine-weighted angle $\Theta$, Section 2.2(b) and Theorem 4.2).
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ## Line Parameter Space, Axis Embeddings, and Canonical Measure Bridges -/

/-- The line parameter domain $[0, \pi) \times (-\infty, \infty)$ from Section 2.1 of
`arXiv:2411.16441v3`. -/
noncomputable def def1ParamSpace : Set (ℝ × ℝ) :=
  Ico 0 π ×ˢ univ

@[simp]
theorem mem_def1ParamSpace_iff {p : ℝ × ℝ} :
    p ∈ def1ParamSpace ↔ 0 ≤ p.1 ∧ p.1 < π := by
  simp [def1ParamSpace]

/-- The homogeneous intensity measure of density $\lambda$ on `[0, π) × ℝ`
(Definition 2.1, eq. `eq:line-intensity`). -/
noncomputable def def1PlpIntensity (lam : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal lam • (volume.restrict (Ico 0 π)).prod volume

theorem def1PlpIntensity_def (lam : ℝ) :
    def1PlpIntensity lam = ENNReal.ofReal lam • (volume.restrict (Ico 0 π)).prod volume := by
  unfold def1PlpIntensity; rfl

theorem def1PlpIntensity_eq_isotropicCrofton (lam : ℝ) :
    def1PlpIntensity lam = isotropicCroftonIntensity (ENNReal.ofReal lam) := by
  rw [def1PlpIntensity_def, isotropicCroftonIntensity_eq_smul]

scoped instance instSigmaFiniteDef1PlpIntensity (lam : ℝ) :
    SigmaFinite (def1PlpIntensity lam) := by
  rw [def1PlpIntensity_eq_isotropicCrofton]
  infer_instance

scoped instance instNullSingletonClassDef1PlpIntensity (lam : ℝ) :
    NullSingletonClass (def1PlpIntensity lam) := by
  refine ⟨fun q ↦ ?_⟩
  rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, ← singleton_prod_singleton,
    Measure.prod_prod]
  simp

/-- **Definition 2.1** (`arXiv:2411.16441v3`, Section 2.1, eq. `eq:line-intensity`): A random
measure `Φ_L` on `[0, π) × ℝ` is an isotropic stationary planar Poisson line process (PLP) of
density `lam ≥ 0` if it is a Poisson random measure with intensity `def1PlpIntensity lam`. -/
def IsPlanarPoissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ_L : Ω → Measure (ℝ × ℝ)) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ TauCeti.Probability.IsPoissonRandomMeasure P Φ_L (def1PlpIntensity lam)

theorem isPlanarPoissonLineProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ} :
    IsPlanarPoissonLineProcess P Φ_L lam ↔
      0 ≤ lam ∧ TauCeti.Probability.IsPoissonRandomMeasure P Φ_L (def1PlpIntensity lam) :=
  Iff.rfl

theorem IsPlanarPoissonLineProcess.nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) : 0 ≤ lam :=
  h.1

theorem IsPlanarPoissonLineProcess.isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    TauCeti.Probability.IsPoissonRandomMeasure P Φ_L (def1PlpIntensity lam) :=
  h.2

theorem IsPlanarPoissonLineProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) : IsProbabilityMeasure P :=
  h.2.isProbabilityMeasure

theorem IsPlanarPoissonLineProcess.measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) : Measurable Φ_L :=
  h.2.measurable

/-- A 1D homogeneous Poisson point process `Φ` of linear intensity `mu ≥ 0` on a line identified
with `ℝ` (`arXiv:2411.16441v3`, Section 2.1). -/
def IsLinePointProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ : Ω → Measure ℝ) (mu : ℝ) : Prop :=
  0 ≤ mu ∧ TauCeti.Probability.IsPoissonRandomMeasure P Φ (ENNReal.ofReal mu • volume)

theorem isLinePointProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu : ℝ} :
    IsLinePointProcess P Φ mu ↔
      0 ≤ mu ∧ TauCeti.Probability.IsPoissonRandomMeasure P Φ (ENNReal.ofReal mu • volume) :=
  Iff.rfl

theorem IsLinePointProcess.nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu : ℝ} (h : IsLinePointProcess P Φ mu) :
    0 ≤ mu :=
  h.1

theorem IsLinePointProcess.isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu : ℝ} (h : IsLinePointProcess P Φ mu) :
    TauCeti.Probability.IsPoissonRandomMeasure P Φ (ENNReal.ofReal mu • volume) :=
  h.2

theorem IsLinePointProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu : ℝ} (h : IsLinePointProcess P Φ mu) :
    IsProbabilityMeasure P :=
  h.2.isProbabilityMeasure

theorem IsLinePointProcess.measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu : ℝ} (h : IsLinePointProcess P Φ mu) :
    Measurable Φ :=
  h.2.measurable

theorem sigmaFinite_linePointIntensity (mu : ℝ) :
    SigmaFinite (ENNReal.ofReal mu • (volume : Measure ℝ)) := by
  refine ⟨⟨⟨fun n ↦ Icc (-(n : ℝ)) n, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · simp only [smul_apply, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · ext x
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, (abs_le.mp hn).1, (abs_le.mp hn).2⟩

theorem IsLinePointProcess.hasLaw_natCount_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu a b : ℝ} (h : IsLinePointProcess P Φ mu) :
    HasLaw (fun ω ↦ ⌊(Φ ω (Icc a b)).toNNReal⌋₊)
      (poissonMeasure (Real.toNNReal (mu * (b - a)))) P := by
  have hfin : (ENNReal.ofReal mu • (volume : Measure ℝ)) (Icc a b) < ∞ := by
    simp only [smul_apply, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hlaw := h.2.hasLaw_natFloor measurableSet_Icc hfin
  have hmass : (ENNReal.ofReal mu • (volume : Measure ℝ)) (Icc a b) =
      ENNReal.ofReal (mu * (b - a)) := by
    simp [Real.volume_Icc, ENNReal.ofReal_mul h.1]
  rwa [hmass] at hlaw

theorem IsLinePointProcess.void_prob_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu a b : ℝ}
    (h : IsLinePointProcess P Φ mu) (hab : a ≤ b) :
    P.real {ω | Φ ω (Icc a b) = 0} = exp (-(mu * (b - a))) := by
  have := h.2.isProbabilityMeasure
  have hfin : (ENNReal.ofReal mu • (volume : Measure ℝ)) (Icc a b) < ∞ := by
    simp only [smul_apply, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae : ({ω | Φ ω (Icc a b) = 0} : Set Ω) =ᵐ[P]
      {ω | ⌊(Φ ω (Icc a b)).toNNReal⌋₊ = 0} := by
    filter_upwards [h.2.ae_natCast_natFloor_eq measurableSet_Icc hfin] with ω hω
    conv_lhs => rw [← hω, Nat.cast_eq_zero]
  rw [measureReal_congr hae]
  have hlaw := h.hasLaw_natCount_Icc (a := a) (b := b)
  have hpre :
      {ω | ⌊(Φ ω (Icc a b)).toNNReal⌋₊ = 0} =
        (fun ω ↦ ⌊(Φ ω (Icc a b)).toNNReal⌋₊) ⁻¹' ({0} : Set ℕ) := rfl
  have hlen : 0 ≤ mu * (b - a) := mul_nonneg h.1 (sub_nonneg.mpr hab)
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq, ← Measure.real_def, TauCeti.Probability.poissonMeasure_real_singleton_zero,
    Real.coe_toNNReal _ hlen]

theorem IsLinePointProcess.void_prob_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {mu r : ℝ}
    (h : IsLinePointProcess P Φ mu) (hr : 0 ≤ r) :
    P.real {ω | Φ ω (Icc (-r) r) = 0} = exp (-(2 * mu * r)) := by
  have hvoid := h.void_prob_Icc (a := -r) (b := r) (by linarith)
  have harg : -(mu * (r - -r)) = -(2 * mu * r) := by ring
  rwa [harg] at hvoid

/-- Isometry embedding `ℝ → EuclideanSpace ℝ (Fin 2)` along the horizontal axis $L_{\mathrm{x}}$. -/
noncomputable def xAxisEmbed (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[s, 0]

@[simp]
theorem xAxisEmbed_apply_zero (s : ℝ) : xAxisEmbed s 0 = s := by
  simp [xAxisEmbed]

@[simp]
theorem xAxisEmbed_apply_one (s : ℝ) : xAxisEmbed s 1 = 0 := by
  simp [xAxisEmbed]

@[simp]
theorem xAxisEmbed_zero : xAxisEmbed 0 = 0 := by
  ext i
  fin_cases i <;> simp

theorem isometry_xAxisEmbed : Isometry xAxisEmbed := by
  intro a b
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

@[fun_prop]
theorem measurable_xAxisEmbed : Measurable xAxisEmbed :=
  isometry_xAxisEmbed.continuous.measurable

/-- Isometry embedding `ℝ → EuclideanSpace ℝ (Fin 2)` along the line $L_{\mathrm{y}}$ making
angle $\theta$ with the positive $x$-axis. -/
noncomputable def yAxisEmbed (θ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[s * cos θ, s * sin θ]

@[simp]
theorem yAxisEmbed_apply_zero (θ s : ℝ) : yAxisEmbed θ s 0 = s * cos θ := by
  simp [yAxisEmbed]

@[simp]
theorem yAxisEmbed_apply_one (θ s : ℝ) : yAxisEmbed θ s 1 = s * sin θ := by
  simp [yAxisEmbed]

@[simp]
theorem yAxisEmbed_zero (θ : ℝ) : yAxisEmbed θ 0 = 0 := by
  ext i
  fin_cases i <;> simp

theorem isometry_yAxisEmbed (θ : ℝ) : Isometry (yAxisEmbed θ) := by
  intro a b
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, yAxisEmbed_apply_zero, yAxisEmbed_apply_one,
    Real.dist_eq]
  have hsq :
      |a * cos θ - b * cos θ| ^ 2 + |a * sin θ - b * sin θ| ^ 2 = (a - b) ^ 2 := by
    rw [sq_abs, sq_abs]
    calc
      (a * cos θ - b * cos θ) ^ 2 + (a * sin θ - b * sin θ) ^ 2
        = (a - b) ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
      _ = (a - b) ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq_eq_abs]

@[fun_prop]
theorem measurable_yAxisEmbed (θ : ℝ) : Measurable (yAxisEmbed θ) :=
  (isometry_yAxisEmbed θ).continuous.measurable

/-- The canonical horizontal line $L_{\mathrm{x}} = \{(x, y) \in \mathbb{R}^2 : y = 0\}$ represented
on `EuclideanSpace ℝ (Fin 2)` via `Geometry.planarLineCarrier (π / 2) 0`. -/
noncomputable def xAxisLine : Set (EuclideanSpace ℝ (Fin 2)) :=
  Geometry.planarLineCarrier (π / 2) 0

@[simp]
theorem mem_xAxisLine_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ xAxisLine ↔ z 1 = 0 := by
  simp [xAxisLine, Geometry.mem_planarLineCarrier_iff]

theorem xAxisEmbed_mem_xAxisLine (s : ℝ) : xAxisEmbed s ∈ xAxisLine := by
  simp

/-- The line $L_{\mathrm{y}}$ at angle $\theta$ through the origin on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def yAxisLine (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (yAxisEmbed θ)

@[simp]
theorem yAxisEmbed_mem_yAxisLine (θ s : ℝ) : yAxisEmbed θ s ∈ yAxisLine θ :=
  ⟨s, rfl⟩

/-- The $x$-coordinate $r / \cos\theta$ at which `Geometry.planarLineCarrier θ r` intersects
$L_{\mathrm{x}}$. -/
noncomputable def xAxisIntersectionCoord (θ r : ℝ) : ℝ :=
  r / cos θ

theorem xAxisIntersectionCoord_def (θ r : ℝ) :
    xAxisIntersectionCoord θ r = r / cos θ := by
  unfold xAxisIntersectionCoord; rfl

@[fun_prop]
theorem measurable_xAxisIntersectionCoord :
    Measurable fun q : ℝ × ℝ ↦ xAxisIntersectionCoord q.1 q.2 := by
  unfold xAxisIntersectionCoord
  fun_prop

theorem xAxisIntersection_mem {θ r : ℝ} (h : cos θ ≠ 0) :
    xAxisEmbed (xAxisIntersectionCoord θ r) ∈
      Geometry.planarLineCarrier θ r ∩ xAxisLine := by
  refine ⟨?_, by simp⟩
  simp [Geometry.mem_planarLineCarrier_iff, xAxisIntersectionCoord_def, div_mul_cancel₀ _ h]

/-- Involution converting the paper's normal-angle parameterization `(θ, r) ∈ [0, π) × ℝ` of
`Geometry.planarLineCarrier θ r` to `ProbabilityTheory.planarNormalLine φ p` coordinates
`(φ, p) ∈ [0, π) × ℝ`. -/
noncomputable def carrierToNormalParam (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 ≤ π / 2 then (π / 2 - q.1, q.2) else (3 * π / 2 - q.1, -q.2)

@[fun_prop]
theorem measurable_carrierToNormalParam : Measurable carrierToNormalParam := by
  unfold carrierToNormalParam
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    ((measurable_const.sub measurable_fst).prodMk measurable_snd.neg)

theorem planarNormalLine_carrierToNormalParam (q : ℝ × ℝ) :
    planarNormalLine (carrierToNormalParam q).1 (carrierToNormalParam q).2 =
      Geometry.planarLineCarrier q.1 q.2 := by
  ext z
  rw [mem_planarNormalLine_iff, Geometry.mem_planarLineCarrier_iff]
  unfold carrierToNormalParam
  split_ifs with h
  · dsimp only
    rw [sin_pi_div_two_sub, cos_pi_div_two_sub]
  · dsimp only
    have hsin : sin (3 * π / 2 - q.1) = -cos q.1 := by
      rw [show 3 * π / 2 - q.1 = (π / 2 - q.1) + π by ring, sin_add_pi, sin_pi_div_two_sub]
    have hcos : cos (3 * π / 2 - q.1) = -sin q.1 := by
      rw [show 3 * π / 2 - q.1 = (π / 2 - q.1) + π by ring, cos_add_pi, cos_pi_div_two_sub]
    rw [hsin, hcos]
    constructor <;> intro hz <;> linarith

theorem secantCoord_zero_carrierToNormalParam (q : ℝ × ℝ) :
    secantCoord 0 (carrierToNormalParam q) = xAxisIntersectionCoord q.1 q.2 := by
  rw [secantCoord_def]
  unfold carrierToNormalParam xAxisIntersectionCoord
  split_ifs with h
  · simp [sin_pi_div_two_sub]
  · simp only [zero_mul, sub_zero]
    have hsin : sin (3 * π / 2 - q.1) = -cos q.1 := by
      rw [show 3 * π / 2 - q.1 = (π / 2 - q.1) + π by ring, sin_add_pi, sin_pi_div_two_sub]
    rw [hsin, neg_div_neg_eq]

theorem carrierToNormalParam_involutive {q : ℝ × ℝ} (hq0 : 0 ≤ q.1) (hqpi : q.1 < π) :
    carrierToNormalParam (carrierToNormalParam q) = q := by
  unfold carrierToNormalParam
  split_ifs with h1 h2 h3
  · exact Prod.ext (by dsimp only; linarith) rfl
  · exfalso; dsimp only at h2; linarith
  · exfalso; dsimp only at h3; linarith
  · exact Prod.ext (by dsimp only; linarith) (by dsimp only; simp)


theorem map_carrierToNormalParam_def1PlpIntensity (lam : ℝ) :
    (def1PlpIntensity lam).map carrierToNormalParam =
      isotropicCroftonIntensity (ENNReal.ofReal lam) := by
  rw [def1PlpIntensity_def, isotropicCroftonIntensity_eq_smul]
  ext S hS
  rw [Measure.map_apply measurable_carrierToNormalParam hS, smul_apply, smul_apply]
  congr 1
  have hunion : Ico (0 : ℝ) π = Icc 0 (π / 2) ∪ Ioo (π / 2) π := by
    ext x
    simp only [mem_Ico, mem_union, mem_Icc, mem_Ioo]
    constructor
    · intro ⟨hx0, hxpi⟩
      rcases le_or_gt x (π / 2) with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hxpi⟩
    · rintro (⟨hx0, h⟩ | ⟨h, hxpi⟩)
      · exact ⟨hx0, lt_of_le_of_lt h (half_lt_self pi_pos)⟩
      · exact ⟨le_of_lt (lt_trans (half_pos pi_pos) h), hxpi⟩
  have hdisj : Disjoint (Icc (0 : ℝ) (π / 2)) (Ioo (π / 2) π) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hsplit (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      ((volume.restrict (Ico (0 : ℝ) π)).prod (volume : Measure ℝ)) A =
        ((volume.restrict (Icc 0 (π / 2))).prod (volume : Measure ℝ)) A +
          ((volume.restrict (Ioo (π / 2) π)).prod (volume : Measure ℝ)) A := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA, Measure.prod_apply hA,
      hunion, Measure.restrict_union hdisj measurableSet_Ioo, lintegral_add_measure]
  rw [hsplit _ (measurable_carrierToNormalParam hS), hsplit S hS]
  have hleft :
      ((volume.restrict (Icc (0 : ℝ) (π / 2))).prod (volume : Measure ℝ))
          (carrierToNormalParam ⁻¹' S) =
        ((volume.restrict (Icc (0 : ℝ) (π / 2))).prod (volume : Measure ℝ)) S := by
    have hpre :
        ((volume.restrict (Icc (0 : ℝ) (π / 2))).prod (volume : Measure ℝ))
            (carrierToNormalParam ⁻¹' S) =
          ((volume.restrict (Icc (0 : ℝ) (π / 2))).prod (volume : Measure ℝ))
            (Prod.map (fun θ : ℝ ↦ π / 2 - θ) (id : ℝ → ℝ) ⁻¹' S) := by
      have hm : Measurable (Prod.map (fun θ : ℝ ↦ π / 2 - θ) (id : ℝ → ℝ)) :=
        (measurable_const.sub measurable_id).prodMap measurable_id
      rw [Measure.prod_apply (measurable_carrierToNormalParam hS), Measure.prod_apply (hm hS)]
      refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
      congr 1
      ext r
      simp [carrierToNormalParam, hθ.2]
    rw [hpre]
    have hm1 : Measurable (fun θ : ℝ ↦ π / 2 - θ) := measurable_const.sub measurable_id
    have hm_prod : Measurable (Prod.map (fun θ : ℝ ↦ π / 2 - θ) (id : ℝ → ℝ)) :=
      hm1.prodMap measurable_id
    rw [Measure.prod_apply (hm_prod hS), Measure.prod_apply hS]
    have heq_inner :
        (fun θ ↦ (volume : Measure ℝ) (Prod.mk θ ⁻¹' (Prod.map (fun θ ↦ π / 2 - θ) id ⁻¹' S))) =
          fun θ ↦ (volume : Measure ℝ) (Prod.mk (π / 2 - θ) ⁻¹' S) := by
      ext θ
      rfl
    rw [heq_inner]
    have hmap1 :
        (volume.restrict (Icc (0 : ℝ) (π / 2))).map (fun θ : ℝ ↦ π / 2 - θ) =
          volume.restrict (Icc (0 : ℝ) (π / 2)) := by
      ext A hA
      rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA), Measure.restrict_apply hA]
      have hset :
          (fun θ : ℝ ↦ π / 2 - θ) ⁻¹' A ∩ Icc 0 (π / 2) =
            (fun θ : ℝ ↦ π / 2 - θ) ⁻¹' (A ∩ Icc 0 (π / 2)) := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Icc]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, by linarith, by linarith⟩
      rw [hset]
      exact (Measure.measurePreserving_sub_left volume (π / 2)).measure_preimage
        (hA.inter measurableSet_Icc).nullMeasurableSet
    conv_rhs => rw [← hmap1]
    rw [lintegral_map (measurable_measure_prodMk_left hS) hm1]
  have hright :
      ((volume.restrict (Ioo (π / 2) π)).prod (volume : Measure ℝ))
          (carrierToNormalParam ⁻¹' S) =
        ((volume.restrict (Ioo (π / 2) π)).prod (volume : Measure ℝ)) S := by
    have hm1 : Measurable (fun θ : ℝ ↦ 3 * π / 2 - θ) := measurable_const.sub measurable_id
    have hm2 : Measurable (fun r : ℝ ↦ -r) := measurable_neg
    have hm_prod : Measurable (Prod.map (fun θ : ℝ ↦ 3 * π / 2 - θ) (fun r : ℝ ↦ -r)) :=
      hm1.prodMap hm2
    have hpre :
        ((volume.restrict (Ioo (π / 2) π)).prod (volume : Measure ℝ))
            (carrierToNormalParam ⁻¹' S) =
          ((volume.restrict (Ioo (π / 2) π)).prod (volume : Measure ℝ))
            (Prod.map (fun θ : ℝ ↦ 3 * π / 2 - θ) (fun r : ℝ ↦ -r) ⁻¹' S) := by
      rw [Measure.prod_apply (measurable_carrierToNormalParam hS), Measure.prod_apply (hm_prod hS)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      congr 1
      ext r
      simp [carrierToNormalParam, not_le_of_gt hθ.1]
    rw [hpre, Measure.prod_apply (hm_prod hS), Measure.prod_apply hS]
    have heq_inner :
        (fun θ ↦
            (volume : Measure ℝ)
              (Prod.mk θ ⁻¹' (Prod.map (fun θ ↦ 3 * π / 2 - θ) (fun r : ℝ ↦ -r) ⁻¹' S))) =
          fun θ ↦ (volume : Measure ℝ) (Prod.mk (3 * π / 2 - θ) ⁻¹' S) := by
      ext θ
      have hneg_pre :
          (Prod.mk θ ⁻¹' (Prod.map (fun θ ↦ 3 * π / 2 - θ) (fun r : ℝ ↦ -r) ⁻¹' S)) =
            (fun r : ℝ ↦ -r) ⁻¹' (Prod.mk (3 * π / 2 - θ) ⁻¹' S) := by
        ext r
        simp
      rw [hneg_pre]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        (measurable_prodMk_left hS).nullMeasurableSet
    rw [heq_inner]
    have hmap1 :
        (volume.restrict (Ioo (π / 2) π)).map (fun θ : ℝ ↦ 3 * π / 2 - θ) =
          volume.restrict (Ioo (π / 2) π) := by
      ext A hA
      rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA), Measure.restrict_apply hA]
      have hset :
          (fun θ : ℝ ↦ 3 * π / 2 - θ) ⁻¹' A ∩ Ioo (π / 2) π =
            (fun θ : ℝ ↦ 3 * π / 2 - θ) ⁻¹' (A ∩ Ioo (π / 2) π) := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Ioo]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, by linarith, by linarith⟩
      rw [hset]
      exact (Measure.measurePreserving_sub_left volume (3 * π / 2)).measure_preimage
        (hA.inter measurableSet_Ioo).nullMeasurableSet
    conv_rhs => rw [← hmap1]
    rw [lintegral_map (measurable_measure_prodMk_left hS) hm1]
  rw [hleft, hright]

theorem isPoissonRandomMeasure_map_carrierToNormalParam {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (Φ_L ω).map carrierToNormalParam)
      (isotropicCroftonIntensity (ENNReal.ofReal lam)) := by
  rw [← map_carrierToNormalParam_def1PlpIntensity lam]
  exact h.2.map measurable_carrierToNormalParam

theorem isPoissonRandomMeasure_xAxisSecant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (Φ_L ω).map (secantMarkMap 0 ∘ carrierToNormalParam))
      (volume.prod ((volume.restrict (Ioo 0 π)).withDensity
        fun φ ↦ ENNReal.ofReal lam * ENNReal.ofReal (sin φ))) := by
  have h1 := isPoissonRandomMeasure_map_carrierToNormalParam h
  rw [isotropicCroftonIntensity_def, ← restrict_Ioo_prod_univ_croftonIntensity] at h1
  have h2 := isPoissonRandomMeasure_map_secantMarkMap (F := fun _ ↦ ENNReal.ofReal lam)
    measurable_const 0 h1
  convert h2 using 2 with ω
  rw [Measure.map_map (measurable_secantMarkMap 0) measurable_carrierToNormalParam]

theorem isPoissonRandomMeasure_xAxisIntersectionCoord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2))
      (ENNReal.ofReal (2 * lam) • volume) := by
  have h1 := isPoissonRandomMeasure_map_carrierToNormalParam h
  rw [isotropicCroftonIntensity_def, ← restrict_Ioo_prod_univ_croftonIntensity] at h1
  have h2 := isPoissonRandomMeasure_map_secantCoord (F := fun _ ↦ ENNReal.ofReal lam)
    measurable_const 0 h1
  have hcomp : (fun q ↦ secantCoord 0 (carrierToNormalParam q)) =
      fun q ↦ xAxisIntersectionCoord q.1 q.2 := by
    ext q
    exact secantCoord_zero_carrierToNormalParam q
  have hrhs :
      (∫⁻ φ in Ioo 0 π, ENNReal.ofReal lam * ENNReal.ofReal (sin φ) ∂volume) =
        ENNReal.ofReal (2 * lam) := by
    rw [lintegral_const_mul _ (by fun_prop)]
    have hsin_eq :
        (∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ)) = ENNReal.ofReal (∫ φ in (0 : ℝ)..π, sin φ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [intervalIntegral.integral_of_le pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      · exact Continuous.integrableOn_Icc continuous_sin |>.mono_set Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
        exact le_of_lt (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
    have htwo : (1 - -1 : ℝ) = 2 := by norm_num
    rw [hsin_eq, integral_sin, cos_pi, cos_zero, htwo, mul_comm,
      ← ENNReal.ofReal_mul (by norm_num)]
  rw [hrhs] at h2
  convert h2 using 2 with ω
  rw [Measure.map_map (measurable_secantCoord 0) measurable_carrierToNormalParam]
  congr 1
  exact hcomp.symm

/-- Measurable map sending `[0, π) × ℝ` onto `[0, 2π) × (0, ∞)` (up to the null line `{r = 0}`)
preserving the geometric line `Geometry.planarLineCarrier`. -/
noncomputable def domainParamMap (q : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < q.2 then q else (q.1 + π, -q.2)

@[fun_prop]
theorem measurable_domainParamMap : Measurable domainParamMap := by
  unfold domainParamMap
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    measurable_id
    ((measurable_fst.add measurable_const).prodMk measurable_snd.neg)

theorem planarChordLengthENN_domainParamMap (S : Set (EuclideanSpace ℝ (Fin 2))) (q : ℝ × ℝ) :
    Geometry.planarChordLengthENN S (domainParamMap q).1 (domainParamMap q).2 =
      Geometry.planarChordLengthENN S q.1 q.2 := by
  unfold domainParamMap
  split_ifs with h
  · rfl
  · exact Geometry.planarChordLengthENN_add_pi S q.1 q.2

theorem map_domainParamMap_def1PlpIntensity (lam : ℝ) :
    (def1PlpIntensity lam).map domainParamMap = ProbabilityTheory.plpIntensityMeasure lam := by
  rw [def1PlpIntensity_def, plpIntensityMeasure_def, plpParameterDomain_def]
  ext S hS
  rw [Measure.map_apply measurable_domainParamMap hS, smul_apply, smul_apply]
  congr 1
  have huniv_ae : (univ : Set ℝ) =ᵐ[volume] Iio 0 ∪ Ioi 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hae] with x hx
    exact ⟨fun _ ↦ ne_iff_lt_or_gt.mp hx, fun _ ↦ mem_univ x⟩
  have hr_eq : (volume : Measure ℝ) = volume.restrict (Iio 0) + volume.restrict (Ioi 0) := by
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_gt hx2 (mem_Iio.mp hx1)
    rw [← Measure.restrict_union hdisj measurableSet_Ioi,
      ← Measure.restrict_congr_set huniv_ae, Measure.restrict_univ]
  have hsplit (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      ((volume.restrict (Ico (0 : ℝ) π)).prod (volume : Measure ℝ)) A =
        ((volume.restrict (Ico 0 π)).prod (volume.restrict (Iio 0))) A +
          ((volume.restrict (Ico 0 π)).prod (volume.restrict (Ioi 0))) A := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA, Measure.prod_apply hA,
      ← lintegral_add_left']
    · refine lintegral_congr fun θ ↦ ?_
      conv_lhs => rw [hr_eq]
      rfl
    · exact (measurable_measure_prodMk_left hA).aemeasurable
  rw [hsplit _ (measurable_domainParamMap hS)]
  have hneg_side :
      ((volume.restrict (Ico (0 : ℝ) π)).prod (volume.restrict (Iio 0)))
          (domainParamMap ⁻¹' S) =
        ((volume.restrict (Ico π (2 * π))).prod (volume.restrict (Ioi 0))) S := by
    have hm1 : Measurable (fun θ : ℝ ↦ θ + π) := measurable_id.add measurable_const
    have hm2 : Measurable (fun r : ℝ ↦ -r) := measurable_neg
    have hm_prod : Measurable (Prod.map (fun θ : ℝ ↦ θ + π) (fun r : ℝ ↦ -r)) :=
      hm1.prodMap hm2
    have hpre :
        ((volume.restrict (Ico (0 : ℝ) π)).prod (volume.restrict (Iio 0)))
            (domainParamMap ⁻¹' S) =
          ((volume.restrict (Ico (0 : ℝ) π)).prod (volume.restrict (Iio 0)))
            (Prod.map (fun θ : ℝ ↦ θ + π) (fun r : ℝ ↦ -r) ⁻¹' S) := by
      rw [Measure.prod_apply (measurable_domainParamMap hS), Measure.prod_apply (hm_prod hS)]
      refine lintegral_congr fun θ ↦ ?_
      rw [Measure.restrict_apply (measurable_prodMk_left (measurable_domainParamMap hS)),
        Measure.restrict_apply (measurable_prodMk_left (hm_prod hS))]
      congr 1
      ext r
      simp only [mem_inter_iff, mem_preimage, mem_Iio, Prod.map_apply]
      constructor <;> rintro ⟨h1, hr⟩ <;> refine ⟨?_, hr⟩
      · simpa [domainParamMap, not_lt.mpr (le_of_lt hr)] using h1
      · simpa [domainParamMap, not_lt.mpr (le_of_lt hr)] using h1
    rw [hpre, Measure.prod_apply (hm_prod hS), Measure.prod_apply hS]
    have heq_inner :
        (fun θ ↦
            (volume.restrict (Iio (0 : ℝ)))
              (Prod.mk θ ⁻¹' (Prod.map (fun θ : ℝ ↦ θ + π) (fun r : ℝ ↦ -r) ⁻¹' S))) =
          fun θ ↦ (volume.restrict (Ioi (0 : ℝ))) (Prod.mk (θ + π) ⁻¹' S) := by
      ext θ
      have hmap2 :
          (volume.restrict (Iio (0 : ℝ))).map (fun r : ℝ ↦ -r) = volume.restrict (Ioi 0) := by
        ext A hA
        rw [Measure.map_apply hm2 hA, Measure.restrict_apply (hm2 hA), Measure.restrict_apply hA]
        have hset : (fun r : ℝ ↦ -r) ⁻¹' A ∩ Iio 0 = (fun r : ℝ ↦ -r) ⁻¹' (A ∩ Ioi 0) := by
          ext r
          simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, neg_pos.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, neg_pos.mp h2⟩⟩
        rw [hset]
        exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
          (hA.inter measurableSet_Ioi).nullMeasurableSet
      rw [← hmap2, Measure.map_apply hm2 (measurable_prodMk_left hS)]
      rfl
    rw [heq_inner]
    have hmap1 :
        (volume.restrict (Ico (0 : ℝ) π)).map (fun θ : ℝ ↦ θ + π) =
          volume.restrict (Ico π (2 * π)) := by
      ext A hA
      rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA), Measure.restrict_apply hA]
      have hset :
          (fun θ : ℝ ↦ θ + π) ⁻¹' A ∩ Ico 0 π =
            (fun θ : ℝ ↦ θ + π) ⁻¹' (A ∩ Ico π (2 * π)) := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Ico]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, by linarith, by linarith⟩
      rw [hset]
      exact (measurePreserving_add_right volume π).measure_preimage
        (hA.inter measurableSet_Ico).nullMeasurableSet
    conv_rhs => rw [← hmap1]
    rw [lintegral_map (measurable_measure_prodMk_left hS) hm1]
  have hpos_side :
      ((volume.restrict (Ico (0 : ℝ) π)).prod (volume.restrict (Ioi 0)))
          (domainParamMap ⁻¹' S) =
        ((volume.restrict (Ico (0 : ℝ) π)).prod (volume.restrict (Ioi 0))) S := by
    rw [Measure.prod_apply (measurable_domainParamMap hS), Measure.prod_apply hS]
    refine lintegral_congr fun θ ↦ ?_
    rw [Measure.restrict_apply (measurable_prodMk_left (measurable_domainParamMap hS)),
      Measure.restrict_apply (measurable_prodMk_left hS)]
    congr 1
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    constructor <;> rintro ⟨h1, hr⟩ <;> refine ⟨?_, hr⟩
    · simpa [domainParamMap, hr] using h1
    · simpa [domainParamMap, hr] using h1
  rw [hneg_side, hpos_side]
  have hIco_union : Ico (0 : ℝ) (2 * π) = Ico 0 π ∪ Ico π (2 * π) :=
    (Ico_union_Ico_eq_Ico pi_pos.le (by linarith [pi_pos])).symm
  have hIco_disj : Disjoint (Ico (0 : ℝ) π) (Ico π (2 * π)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [← Measure.prod_restrict, hIco_union, Measure.restrict_union hIco_disj measurableSet_Ico,
    Measure.prod_apply hS, Measure.prod_apply hS, Measure.prod_apply hS,
    lintegral_add_measure, add_comm]

theorem isPoissonLineProcess_map_domainParamMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    ProbabilityTheory.IsPoissonLineProcess P (fun ω ↦ (Φ_L ω).map domainParamMap) lam := by
  rw [ProbabilityTheory.isPoissonLineProcess_iff, ← map_domainParamMap_def1PlpIntensity lam]
  exact h.2.map measurable_domainParamMap

/-- Expected total chord length in a measurable planar region `S` under a Definition 2.1 PLP
equals `π * lam * volume.real S` (`arXiv:2411.16441v3`, eq. `eq:line-length-density`). -/
theorem lintegral_totalChordLength_def1PLP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    ∫⁻ ω, (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω) ∂P =
      ENNReal.ofReal (π * lam) * volume S := by
  have hPLP := isPoissonLineProcess_map_domainParamMap h
  have hbase := ProbabilityTheory.lintegral_totalChordLength_poissonLineProcess h.nonneg hPLP hS
  have heq :
      (fun ω ↦
          ∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN S p.1 p.2 ∂(Φ_L ω).map domainParamMap) =
        fun ω ↦ ∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω := by
    ext ω
    rw [lintegral_map (Geometry.measurable_planarChordLengthENN hS) measurable_domainParamMap]
    refine lintegral_congr fun q ↦ ?_
    exact planarChordLengthENN_domainParamMap S q
  rwa [heq] at hbase

theorem integral_totalChordLength_def1PLP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) (hfin : volume S ≠ ∞) :
    ∫ ω, (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω).toReal ∂P =
      π * lam * volume.real S := by
  have hPLP := isPoissonLineProcess_map_domainParamMap h
  have hbase :=
    ProbabilityTheory.integral_totalChordLength_poissonLineProcess h.nonneg hPLP hS hfin
  have heq :
      (fun ω ↦
        (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN S p.1 p.2
          ∂(Φ_L ω).map domainParamMap).toReal) =
        fun ω ↦ (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω).toReal := by
    ext ω
    congr 1
    rw [lintegral_map (Geometry.measurable_planarChordLengthENN hS) measurable_domainParamMap]
    refine lintegral_congr fun q ↦ ?_
    exact planarChordLengthENN_domainParamMap S q
  rwa [heq] at hbase

theorem plcpDirectedMeasure_closedBall_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ} (mu : ℝ)
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (R : ℝ) :
    ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) < ∞ := by
  have hlt :
      ∫⁻ ω, plcpDirectedMeasure mu (Φ_L ω)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∂P < ∞ := by
    have heq :
        (fun ω ↦ plcpDirectedMeasure mu (Φ_L ω) (Metric.closedBall 0 R)) =
          fun ω ↦ ENNReal.ofReal mu *
            ∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN (Metric.closedBall 0 R) p.1 p.2
              ∂Φ_L ω := by
      ext ω
      exact plcpDirectedMeasure_apply mu (Φ_L ω) measurableSet_closedBall
    have hm_chord :
        Measurable fun ω ↦
          ∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN (Metric.closedBall 0 R) p.1 p.2 ∂Φ_L ω :=
      (Measure.measurable_lintegral (Geometry.measurable_planarChordLengthENN
        measurableSet_closedBall)).comp h.measurable
    rw [heq, lintegral_const_mul _ hm_chord,
      lintegral_totalChordLength_def1PLP h measurableSet_closedBall]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
  exact ae_lt_top ((Measure.measurable_coe measurableSet_closedBall).comp
    ((measurable_plcpDirectedMeasure mu).comp h.measurable)) hlt.ne

/-! ## Spatial PLCP Models and Existence Witnesses -/

/-- A **spatial typical-point Poisson line Cox process (PLCP)** on `EuclideanSpace ℝ (Fin 2)`
with line density `lam ≥ 0` and linear point intensity `mu ≥ 0`
(`arXiv:2411.16441v3`, Section 2.2(a)). -/
def IsTypicalPointPLCP {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (lam mu : ℝ)
    (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (Φ_x : Ω → Measure ℝ) : Prop :=
  IsPlanarPoissonLineProcess P Φ_L lam ∧
    IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) ∧
    IsLinePointProcess P Φ_x mu ∧
    IndepFun Φ_x (fun ω ↦ (Φ_L ω, Φ_branches ω)) P

theorem isTypicalPointPLCP_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ} :
    IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x ↔
      IsPlanarPoissonLineProcess P Φ_L lam ∧
        IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) ∧
        IsLinePointProcess P Φ_x mu ∧
        IndepFun Φ_x (fun ω ↦ (Φ_L ω, Φ_branches ω)) P :=
  Iff.rfl

theorem IsTypicalPointPLCP.isPlanarPoissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    IsPlanarPoissonLineProcess P Φ_L lam :=
  h.1

theorem IsTypicalPointPLCP.isDirectedPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) :=
  h.2.1

theorem IsTypicalPointPLCP.isLinePointProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    IsLinePointProcess P Φ_x mu :=
  h.2.2.1

theorem IsTypicalPointPLCP.indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    IndepFun Φ_x (fun ω ↦ (Φ_L ω, Φ_branches ω)) P :=
  h.2.2.2

theorem IsTypicalPointPLCP.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    IsProbabilityMeasure P :=
  h.1.isProbabilityMeasure

theorem IsTypicalPointPLCP.lam_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    0 ≤ lam :=
  h.1.nonneg

theorem IsTypicalPointPLCP.mu_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    0 ≤ mu :=
  h.2.2.1.nonneg

/-- A **spatial typical-intersection Poisson line Cox process (PLCP)** with fixed intersection
angle `θ ∈ (0, π)` between $L_0$ and $L_\theta$ (`arXiv:2411.16441v3`, Section 2.2(b)). -/
def IsTypicalIntersectionPLCP {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (lam mu θ : ℝ)
    (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (Φ_x Φ_y : Ω → Measure ℝ) : Prop :=
  θ ∈ Ioo 0 π ∧
    IsPlanarPoissonLineProcess P Φ_L lam ∧
    IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) ∧
    IsLinePointProcess P Φ_x mu ∧
    IsLinePointProcess P Φ_y mu ∧
    IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) P ∧
    IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_branches ω)) P

theorem isTypicalIntersectionPLCP_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ} :
    IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y ↔
      θ ∈ Ioo 0 π ∧
        IsPlanarPoissonLineProcess P Φ_L lam ∧
        IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) ∧
        IsLinePointProcess P Φ_x mu ∧
        IsLinePointProcess P Φ_y mu ∧
        IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) P ∧
        IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_branches ω)) P :=
  Iff.rfl

theorem IsTypicalIntersectionPLCP.theta_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    θ ∈ Ioo 0 π :=
  h.1

theorem IsTypicalIntersectionPLCP.isPlanarPoissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IsPlanarPoissonLineProcess P Φ_L lam :=
  h.2.1

theorem IsTypicalIntersectionPLCP.isDirectedPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) :=
  h.2.2.1

theorem IsTypicalIntersectionPLCP.isLinePointProcess_x {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IsLinePointProcess P Φ_x mu :=
  h.2.2.2.1

theorem IsTypicalIntersectionPLCP.isLinePointProcess_y {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IsLinePointProcess P Φ_y mu :=
  h.2.2.2.2.1

theorem IsTypicalIntersectionPLCP.indepFun_x {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) P :=
  h.2.2.2.2.2.1

theorem IsTypicalIntersectionPLCP.indepFun_y {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_branches ω)) P :=
  h.2.2.2.2.2.2

theorem IsTypicalIntersectionPLCP.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    IsProbabilityMeasure P :=
  h.2.1.isProbabilityMeasure

theorem IsTypicalIntersectionPLCP.lam_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    0 ≤ lam :=
  h.2.1.nonneg

theorem IsTypicalIntersectionPLCP.mu_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) :
    0 ≤ mu :=
  h.2.2.2.1.nonneg

/-- Vertex-Palm intersection angle density $f_\Theta(\theta) = \frac{1}{2}\sin\theta$ on
$(0, \pi)$ (`arXiv:2411.16441v3`, Lemma 4.1, eq. `eq:angle-density`). -/
noncomputable def intersectionAngleDensity (θ : ℝ) : ℝ :=
  if θ ∈ Ioo 0 π then (1 / 2) * sin θ else 0

theorem intersectionAngleDensity_of_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    intersectionAngleDensity θ = (1 / 2) * sin θ := by
  simp [intersectionAngleDensity, hθ]

theorem intersectionAngleDensity_of_notMem {θ : ℝ} (hθ : θ ∉ Ioo 0 π) :
    intersectionAngleDensity θ = 0 := by
  simp [intersectionAngleDensity, hθ]

theorem intersectionAngleDensity_nonneg (θ : ℝ) : 0 ≤ intersectionAngleDensity θ := by
  unfold intersectionAngleDensity
  split_ifs with h
  · exact mul_nonneg (by positivity) (sin_pos_of_pos_of_lt_pi h.1 h.2).le
  · exact le_rfl

/-- Vertex-Palm intersection angle distribution on $\mathbb{R}$ supported on $(0, \pi)$ with
Lebesgue density $\frac{1}{2}\sin\theta$ (`arXiv:2411.16441v3`, Lemma 4.1, eq. `eq:angle-density`).
-/
noncomputable def intersectionAngleMeasure : Measure ℝ :=
  (volume.restrict (Ioo 0 π)).withDensity fun θ ↦ ENNReal.ofReal ((1 / 2) * sin θ)

theorem intersectionAngleMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    intersectionAngleMeasure s =
      ∫⁻ θ in s ∩ Ioo 0 π, ENNReal.ofReal ((1 / 2) * sin θ) ∂volume := by
  rw [intersectionAngleMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

theorem lintegral_intersectionAngleMeasure {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f θ ∂intersectionAngleMeasure =
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal ((1 / 2) * sin θ) * f θ ∂volume := by
  rw [intersectionAngleMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem integral_intersectionAngleMeasure {f : ℝ → ℝ} :
    ∫ θ, f θ ∂intersectionAngleMeasure =
      ∫ θ in (0 : ℝ)..π, ((1 / 2) * sin θ) * f θ := by
  rw [intersectionAngleMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le pi_pos.le]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le pi_pos.le] at hθ
  have hnn : 0 ≤ (1 / 2) * sin θ := mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hθ)
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]

theorem ae_mem_Ioo_intersectionAngleMeasure :
    ∀ᵐ θ ∂intersectionAngleMeasure, θ ∈ Ioo 0 π := by
  rw [ae_iff]
  change intersectionAngleMeasure (Ioo 0 π)ᶜ = 0
  rw [intersectionAngleMeasure_apply measurableSet_Ioo.compl]
  simp

theorem isProbabilityMeasure_intersectionAngleMeasure :
    IsProbabilityMeasure intersectionAngleMeasure := by
  refine ⟨?_⟩
  rw [intersectionAngleMeasure_apply MeasurableSet.univ, univ_inter]
  have hint : IntegrableOn (fun θ : ℝ ↦ (1 / 2) * sin θ) (Ioo 0 π) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ θ ∂volume.restrict (Ioo 0 π), 0 ≤ (1 / 2) * sin θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg (by positivity) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_zero]
  norm_num

/-- A **spatial typical-intersection PLCP with random vertex-Palm angle $\Theta$**
(`arXiv:2411.16441v3`, Section 2.2(b) and Theorem 4.2):
the intersection angle $\Theta$ has law `intersectionAngleMeasure` (density $\frac{1}{2}\sin\theta$
on $(0, \pi)$) and is independent of the residual PLP $\Phi_L$, the Cox points
$\Phi_{\text{branches}}$ on residual lines, and the two independent 1D PPPs $\Phi_x, \Phi_y$ on
the Palm lines $L_0$ and $L_\Theta$. -/
def IsRandomAngleTypicalIntersectionPLCP {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (lam mu : ℝ)
    (Θ : Ω → ℝ)
    (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (Φ_x Φ_y : Ω → Measure ℝ) : Prop :=
  HasLaw Θ intersectionAngleMeasure P ∧
    IsPlanarPoissonLineProcess P Φ_L lam ∧
    IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) ∧
    IsLinePointProcess P Φ_x mu ∧
    IsLinePointProcess P Φ_y mu ∧
    IndepFun Θ (fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω)) P ∧
    IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) P ∧
    IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_branches ω)) P

theorem isRandomAngleTypicalIntersectionPLCP_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ} :
    IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y ↔
      HasLaw Θ intersectionAngleMeasure P ∧
        IsPlanarPoissonLineProcess P Φ_L lam ∧
        IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) ∧
        IsLinePointProcess P Φ_x mu ∧
        IsLinePointProcess P Φ_y mu ∧
        IndepFun Θ (fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω)) P ∧
        IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) P ∧
        IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_branches ω)) P :=
  Iff.rfl

theorem IsRandomAngleTypicalIntersectionPLCP.hasLaw_angle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    HasLaw Θ intersectionAngleMeasure P :=
  h.1

theorem IsRandomAngleTypicalIntersectionPLCP.isPlanarPoissonLineProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IsPlanarPoissonLineProcess P Φ_L lam :=
  h.2.1

theorem IsRandomAngleTypicalIntersectionPLCP.isDirectedPoisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu) :=
  h.2.2.1

theorem IsRandomAngleTypicalIntersectionPLCP.isLinePointProcess_x
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IsLinePointProcess P Φ_x mu :=
  h.2.2.2.1

theorem IsRandomAngleTypicalIntersectionPLCP.isLinePointProcess_y
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IsLinePointProcess P Φ_y mu :=
  h.2.2.2.2.1

theorem IsRandomAngleTypicalIntersectionPLCP.indepFun_angle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IndepFun Θ (fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω)) P :=
  h.2.2.2.2.2.1

theorem IsRandomAngleTypicalIntersectionPLCP.indepFun_x
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) P :=
  h.2.2.2.2.2.2.1

theorem IsRandomAngleTypicalIntersectionPLCP.indepFun_y
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_branches ω)) P :=
  h.2.2.2.2.2.2.2

theorem IsRandomAngleTypicalIntersectionPLCP.isProbabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    IsProbabilityMeasure P :=
  h.2.1.isProbabilityMeasure

theorem IsRandomAngleTypicalIntersectionPLCP.lam_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    0 ≤ lam :=
  h.2.1.nonneg

theorem IsRandomAngleTypicalIntersectionPLCP.mu_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    0 ≤ mu :=
  h.2.2.2.1.nonneg

theorem IsRandomAngleTypicalIntersectionPLCP.toFixedAngle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu θ : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y)
    (hθ : θ ∈ Ioo 0 π) :
    IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y :=
  ⟨hθ, h.isPlanarPoissonLineProcess, h.isDirectedPoisson,
    h.isLinePointProcess_x, h.isLinePointProcess_y, h.indepFun_x, h.indepFun_y⟩

end Papers.arxiv_2411_16441
