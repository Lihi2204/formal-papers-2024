module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04948.EuclideanLift

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Euclidean Weak Tiling, Positive-Definite Measures, and Atomic Lifting

This module formalizes Euclidean weak tiling and positive-definite tiling on
`EuclideanSpace ℝ (Fin d)` from Sections 2 and 3 (`main.tex:164, 180, 409`) of Kiss, Londner,
Matolcsi, and Somlai, *A lonely weak tile* (`arXiv:2410.04948`), under standard Lean axioms:

1. **Definitions**: `WeaklyTilesR`, `WeaklyTilesComplementR`, `IsPositiveDefiniteMeasureR`,
   `PdTilesR`, and `PdTilesR.weaklyTilesComplementR` (removing the unit Dirac mass at the origin).
2. **Discrete Atomic Measures**: `atomicMeasureZ`, local finiteness
   (`isLocallyFiniteMeasure_atomicMeasureZ`), exact pointwise convolution identity
   (`lintegral_indicator_sub_atomicMeasureZ`), and transfer of positive definiteness from
   $\mathbb{Z}^d$ to $\mathbb{R}^d$ (`isPositiveDefiniteMeasureR_atomicMeasureZ`).
3. **Transfer and Null-Set Invariance**: `pdTilesR_cubeUnion_of_pdTilesZ`,
   `weaklyTilesComplementR_cubeUnion_of_weaklyTilesComplementZ`, and
   `weaklyTilesComplementR_congr_ae`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2410_04948

section EuclideanWeakTiling

variable {d : ℕ}

/-- A bounded measurable set $X \subseteq \mathbb{R}^d$ weakly tiles $D \subseteq \mathbb{R}^d$
(`main.tex:164`) if there exists a locally finite Borel measure $\mu$ on $\mathbb{R}^d$ such that
$(1_X * \mu)(x) = \int 1_X(x - y)\,d\mu(y) = 1_D(x)$ for a.e. $x \in \mathbb{R}^d$. -/
def WeaklyTilesR (X D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet X ∧ Bornology.IsBounded X ∧
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
      ∀ᵐ x ∂volume,
        (∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) =
          D.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x

theorem weaklyTilesR_def (X D : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesR X D =
      (MeasurableSet X ∧ Bornology.IsBounded X ∧
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
          ∀ᵐ x ∂volume,
            (∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) =
              D.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x) := by rfl

@[simp]
theorem weaklyTilesR_iff (X D : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesR X D ↔
      MeasurableSet X ∧ Bornology.IsBounded X ∧
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
          ∀ᵐ x ∂volume,
            (∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) =
              D.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x := by rfl

/-- A bounded measurable set $X \subseteq \mathbb{R}^d$ weakly tiles its complement $X^c$
(`main.tex:164, 180`). -/
def WeaklyTilesComplementR (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  WeaklyTilesR X Xᶜ

theorem weaklyTilesComplementR_def (X : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesComplementR X = WeaklyTilesR X Xᶜ := by rfl

@[simp]
theorem weaklyTilesComplementR_iff (X : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesComplementR X ↔ WeaklyTilesR X Xᶜ := by rfl

/-- Positive definiteness of a Borel measure $\mu$ on $\mathbb{R}^d$ in the sense of
Bochner/distributions: for every continuous compactly supported $\varphi : \mathbb{R}^d \to
\mathbb{C}$, $\int_{\mathbb{R}^d} (\int_{\mathbb{R}^d} \varphi(x)\overline{\varphi(x - y)}\,dx)\,
d\mu(y)$ is real and nonnegative. -/
def IsPositiveDefiniteMeasureR (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, Continuous φ → HasCompactSupport φ →
    0 ≤ (∫ y, (∫ x, φ x * star (φ (x - y))) ∂μ).re ∧
      (∫ y, (∫ x, φ x * star (φ (x - y))) ∂μ).im = 0

theorem isPositiveDefiniteMeasureR_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsPositiveDefiniteMeasureR μ =
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, Continuous φ → HasCompactSupport φ →
        0 ≤ (∫ y, (∫ x, φ x * star (φ (x - y))) ∂μ).re ∧
          (∫ y, (∫ x, φ x * star (φ (x - y))) ∂μ).im = 0) := by rfl

@[simp]
theorem isPositiveDefiniteMeasureR_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsPositiveDefiniteMeasureR μ ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, Continuous φ → HasCompactSupport φ →
        0 ≤ (∫ y, (∫ x, φ x * star (φ (x - y))) ∂μ).re ∧
          (∫ y, (∫ x, φ x * star (φ (x - y))) ∂μ).im = 0 := by rfl

/-- A bounded measurable set $X \subseteq \mathbb{R}^d$ pd-tiles $\mathbb{R}^d$ (`main.tex:409`)
if there exists a locally finite positive-definite Borel measure $\mu$ with $\mu(\{0\}) = 1$ and
$1_X * \mu = 1_{\mathbb{R}^d}$ a.e. -/
def PdTilesR (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet X ∧ Bornology.IsBounded X ∧
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
      μ ({0} : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧
      IsPositiveDefiniteMeasureR μ ∧
      ∀ᵐ x ∂volume,
        (∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) = 1

theorem pdTilesR_def (X : Set (EuclideanSpace ℝ (Fin d))) :
    PdTilesR X =
      (MeasurableSet X ∧ Bornology.IsBounded X ∧
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
          μ ({0} : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧
          IsPositiveDefiniteMeasureR μ ∧
          ∀ᵐ x ∂volume,
            (∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) = 1) := by rfl

@[simp]
theorem pdTilesR_iff (X : Set (EuclideanSpace ℝ (Fin d))) :
    PdTilesR X ↔
      MeasurableSet X ∧ Bornology.IsBounded X ∧
        ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
          μ ({0} : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧
          IsPositiveDefiniteMeasureR μ ∧
          ∀ᵐ x ∂volume,
            (∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) = 1 := by rfl

/-- Removing the unit mass at the origin from a pd-tiling measure yields a locally finite Borel
measure weakly tiling $X^c$ (`main.tex:409`). -/
theorem PdTilesR.weaklyTilesComplementR {X : Set (EuclideanSpace ℝ (Fin d))}
    (hpd : PdTilesR X) : WeaklyTilesComplementR X := by
  rcases hpd with ⟨hmeas, hbdd, μ, hloc, hμ0, _, hae⟩
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))
  have hν_loc : IsLocallyFiniteMeasure ν := inferInstance
  refine ⟨hmeas, hbdd, ν, hν_loc, ?_⟩
  filter_upwards [hae] with x hx
  have hsplit : μ = μ.restrict ({0} : Set (EuclideanSpace ℝ (Fin d))) + ν := by
    simpa [ν] using (Measure.restrict_add_restrict_compl (μ := μ)
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d)))).symm
  have hdirac : μ.restrict ({0} : Set (EuclideanSpace ℝ (Fin d))) = Measure.dirac 0 := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ s
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0), Set.indicator_of_mem h0,
        Pi.one_apply, hμ0]
    · rw [(Set.disjoint_singleton_right.mpr h0).inter_eq, Set.indicator_of_notMem h0, measure_empty]
  have hf_meas : Measurable fun a : EuclideanSpace ℝ (Fin d) ↦
      X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - a) :=
    (measurable_const.indicator hmeas).comp (measurable_const.sub measurable_id)
  rw [hsplit, hdirac, lintegral_add_measure, lintegral_dirac' _ hf_meas, sub_zero] at hx
  by_cases hxX : x ∈ X
  · rw [Set.indicator_of_mem hxX, Pi.one_apply] at hx
    rw [Set.indicator_of_notMem (by simpa using hxX)]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hx)
  · rw [Set.indicator_of_notMem hxX, zero_add] at hx
    rw [Set.indicator_of_mem (by simpa using hxX), Pi.one_apply]
    exact hx

/-- Locally finite atomic Borel measure $\mu_w = \sum_{z \in \mathbb{Z}^d} w(z)\,\delta_z$ on
$\mathbb{R}^d$ associated to a weight $w : \mathbb{Z}^d \to \mathbb{R}$. -/
noncomputable def atomicMeasureZ (w : (Fin d → ℤ) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun z : Fin d → ℤ ↦ ENNReal.ofReal (w z) • Measure.dirac (zLatticeVec z)

theorem atomicMeasureZ_def (w : (Fin d → ℤ) → ℝ) :
    atomicMeasureZ w =
      Measure.sum fun z : Fin d → ℤ ↦ ENNReal.ofReal (w z) • Measure.dirac (zLatticeVec z) := by
  rfl

theorem atomicMeasureZ_singleton_zero {w : (Fin d → ℤ) → ℝ} (hw0 : w 0 = 1) :
    atomicMeasureZ w ({0} : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [atomicMeasureZ_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single (0 : Fin d → ℤ)]
  · simp [zLatticeVec_zero, hw0]
  · intro z hz
    have hne : zLatticeVec z ≠ (0 : EuclideanSpace ℝ (Fin d)) := by
      rw [← zLatticeVec_zero d]
      exact fun h ↦ hz (zLatticeVec_injective d h)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

private theorem finite_zLatticeVec_in_ball (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    {z : Fin d → ℤ | zLatticeVec z ∈ Metric.ball x r}.Finite := by
  have hsub : {z : Fin d → ℤ | zLatticeVec z ∈ Metric.ball x r} ⊆
      (Fintype.piFinset fun i : Fin d ↦ Finset.Icc ⌊x i - r⌋ ⌈x i + r⌉ : Set (Fin d → ℤ)) := by
    intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    change zLatticeVec z ∈ Metric.ball x r at hz
    rw [Metric.mem_ball] at hz
    have hcoord : |zLatticeVec z i - x i| < r := by
      have hle : |zLatticeVec z i - x i| ≤ ‖zLatticeVec z - x‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (zLatticeVec z - x) i
      exact lt_of_le_of_lt hle (by simpa [dist_eq_norm] using hz)
    rw [zLatticeVec_apply, abs_lt] at hcoord
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Int.floor_le_iff.mpr (by linarith)
    · exact Int.le_ceil_iff.mpr (by linarith)
  exact (Finset.finite_toSet _).subset hsub

theorem isLocallyFiniteMeasure_atomicMeasureZ (w : (Fin d → ℤ) → ℝ) :
    IsLocallyFiniteMeasure (atomicMeasureZ w) := by
  refine ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  rw [atomicMeasureZ_def, Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
  have hfin := finite_zLatticeVec_in_ball x 1
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · refine ENNReal.sum_lt_top.mpr fun z _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    by_cases h : zLatticeVec z ∈ Metric.ball x 1 <;> simp [h]
  · intro z hz
    have hnot : zLatticeVec z ∉ Metric.ball x 1 := fun h ↦ hz (hfin.mem_toFinset.mpr h)
    simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hnot]

/-- Exact pointwise convolution identity $(1_{Q + [0, 1)^d} * \mu_w)(x) = \sum_{q \in Q}
w(\lfloor x \rfloor - q)$ for every $x \in \mathbb{R}^d$. -/
theorem lintegral_indicator_sub_atomicMeasureZ {Qf : Finset (Fin d → ℤ)}
    {w : (Fin d → ℤ) → ℝ} (hw_nn : ∀ z, 0 ≤ w z) (x : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ y, (cubeUnion (Qf : Set (Fin d → ℤ))).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂(atomicMeasureZ w)) =
      ENNReal.ofReal (∑ q ∈ Qf, w (floorVec x - q)) := by
  have hf_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      (cubeUnion (Qf : Set (Fin d → ℤ))).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) :=
    (measurable_const.indicator (measurableSet_cubeUnion _)).comp
      (measurable_const.sub measurable_id)
  rw [atomicMeasureZ_def, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hf_meas]
  have hfin_supp :
      (∑' z : Fin d → ℤ,
        ENNReal.ofReal (w z) *
          (cubeUnion (Qf : Set (Fin d → ℤ))).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - zLatticeVec z)) =
      ∑ z ∈ Qf.image (fun q ↦ floorVec x - q),
        ENNReal.ofReal (w z) *
          (cubeUnion (Qf : Set (Fin d → ℤ))).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - zLatticeVec z) := by
    refine tsum_eq_sum fun z hz ↦ ?_
    have hnot : x - zLatticeVec z ∉ cubeUnion (Qf : Set (Fin d → ℤ)) := by
      rw [mem_cubeUnion_iff, floorVec_sub_zLatticeVec]
      intro hmem
      apply hz
      refine Finset.mem_image.mpr ⟨floorVec x - z, Finset.mem_coe.mp hmem, ?_⟩
      abel
    rw [Set.indicator_of_notMem hnot, mul_zero]
  rw [hfin_supp, Finset.sum_image (fun q₁ _ q₂ _ h ↦ sub_right_injective h),
    ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hw_nn _]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hmem : x - zLatticeVec (floorVec x - q) ∈ cubeUnion (Qf : Set (Fin d → ℤ)) := by
    rw [mem_cubeUnion_iff, floorVec_sub_zLatticeVec, sub_sub_cancel]
    exact hq
  rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]

private theorem integrableOn_finset_sum' {ι : Type*}
    {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin d) → ℂ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_finset_sum' {ι : Type*}
    {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin d) → ℂ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    ∫ x in A, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Positive definiteness of a weight on $\mathbb{Z}^d$ transfers to distributional positive
definiteness of its discrete atomic measure $\mu_w$ on $\mathbb{R}^d$. -/
theorem isPositiveDefiniteMeasureR_atomicMeasureZ {w : (Fin d → ℤ) → ℝ}
    (hw_nn : ∀ z, 0 ≤ w z) (hw_pd : IsPositiveDefiniteZ w) :
    IsPositiveDefiniteMeasureR (atomicMeasureZ w) := by
  classical
  intro φ hφ_cont hφ_supp
  obtain ⟨r, hr⟩ := hφ_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let F : Finset (Fin d → ℤ) :=
    (finite_zLatticeVec_in_ball (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d + 1)).toFinset
  have hsupp_F (x : EuclideanSpace ℝ (Fin d)) (hx : φ x ≠ 0) : floorVec x ∈ F := by
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r :=
      hr (subset_tsupport φ hx)
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    rw [Set.Finite.mem_toFinset]
    change zLatticeVec (floorVec x) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d + 1)
    rw [Metric.mem_ball, dist_zero_right]
    have hdiff_le : ‖zLatticeVec (floorVec x) - x‖ ≤ Real.sqrt d := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ i : Fin d, ‖(zLatticeVec (floorVec x) - x) i‖ ^ 2
            ≤ ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [PiLp.sub_apply, zLatticeVec_apply, floorVec_apply, Real.norm_eq_abs, sq_abs]
              have h1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
              have h2 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
              nlinarith
        _ = (d : ℝ) := by simp
    have htri : ‖zLatticeVec (floorVec x)‖ ≤ ‖zLatticeVec (floorVec x) - x‖ + ‖x‖ := by
      simpa using norm_add_le (zLatticeVec (floorVec x) - x) x
    linarith
  let Z : Finset (Fin d → ℤ) := F.biUnion fun n ↦ F.image fun m ↦ n - m
  let corr : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∫ x, φ x * star (φ (x - y))
  have hcorr_zero (z : Fin d → ℤ) (hz : z ∉ Z) : corr (zLatticeVec z) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : φ x = 0
    · simp [h1]
    · by_cases h2 : φ (x - zLatticeVec z) = 0
      · simp [h2]
      · exfalso
        apply hz
        refine Finset.mem_biUnion.mpr ⟨floorVec x, hsupp_F x h1, Finset.mem_image.mpr ?_⟩
        refine ⟨floorVec (x - zLatticeVec z), hsupp_F _ h2, ?_⟩
        rw [floorVec_sub_zLatticeVec]
        abel
  have hcorr_eq (z : Fin d → ℤ) :
      corr (zLatticeVec z) =
        ∑ n ∈ F, ∫ u in unitCubeIco d,
          φ (u + zLatticeVec n) * star (φ (u + zLatticeVec (n - z))) := by
    have hU_eq : ∫ x, φ x * star (φ (x - zLatticeVec z)) =
        ∫ x in cubeUnion (F : Set (Fin d → ℤ)), φ x * star (φ (x - zLatticeVec z)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      by_cases h1 : φ x = 0
      · simp [h1]
      · exfalso
        exact hx ((mem_cubeUnion_iff _ x).mpr (Finset.mem_coe.mpr (hsupp_F x h1)))
    have hint_all : Integrable (fun x ↦ φ x * star (φ (x - zLatticeVec z))) volume := by
      have hcont : Continuous (fun x ↦ φ x * star (φ (x - zLatticeVec z))) :=
        hφ_cont.mul ((hφ_cont.comp (continuous_id.sub continuous_const)).star)
      have hsupp : HasCompactSupport (fun x ↦ φ x * star (φ (x - zLatticeVec z))) :=
        hφ_supp.mul_right
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hEqF : cubeUnion (F : Set (Fin d → ℤ)) = ⋃ n ∈ F, zLatticeVec n +ᵥ unitCubeIco d := by
      simp [cubeUnion_def]
    rw [show corr (zLatticeVec z) = ∫ x, φ x * star (φ (x - zLatticeVec z)) from rfl,
      hU_eq, hEqF, integral_biUnion_finset F
        (fun n _ ↦ (measurableSet_unitCubeIco d).const_vadd (zLatticeVec n))
        (pairwiseDisjoint_vadd_unitCubeIco _)
        (fun n _ ↦ hint_all.integrableOn)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun u ↦ (unitCubeIco d).indicator
        (fun v ↦ φ (v + zLatticeVec n) * star (φ (v + zLatticeVec (n - z)))) u)
      (-zLatticeVec n)
    rw [← integral_indicator (measurableSet_unitCubeIco d),
      ← integral_indicator ((measurableSet_unitCubeIco d).const_vadd (zLatticeVec n)),
      ← hshift]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hmem : u + (-zLatticeVec n) ∈ unitCubeIco d ↔ u ∈ zLatticeVec n +ᵥ unitCubeIco d := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    by_cases hu : u ∈ zLatticeVec n +ᵥ unitCubeIco d
    · dsimp only
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
      have h1 : u + -zLatticeVec n + zLatticeVec n = u := by abel
      have h2 : u + -zLatticeVec n + zLatticeVec (n - z) = u - zLatticeVec z := by
        rw [zLatticeVec_sub]; abel
      rw [h1, h2]
    · dsimp only
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
  have hint_mu :
      ∫ y, corr y ∂(atomicMeasureZ w) = ∑ z ∈ Z, (w z : ℂ) * corr (zLatticeVec z) := by
    have hK1 : IsCompact (tsupport φ) := hφ_supp
    have hK : IsCompact
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2) ''
          (tsupport φ ×ˢ tsupport φ)) := (hK1.prod hK1).image continuous_sub
    have hsupp_corr : HasCompactSupport corr := by
      refine HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ ?_
      by_contra hnot
      apply hy
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases h1 : φ x = 0
      · simp [h1]
      · by_cases h2 : φ (x - y) = 0
        · simp [h2]
        · exfalso
          apply hnot
          exact ⟨(x, x - y), ⟨subset_tsupport φ h1, subset_tsupport φ h2⟩, sub_sub_cancel x y⟩
    obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    let B : ℝ := max C 0
    have hB_nn : 0 ≤ B := le_max_right C 0
    have hB_le (u : EuclideanSpace ℝ (Fin d)) : ‖φ u‖ ≤ B := le_trans (hC u) (le_max_left C 0)
    have hcont_corr : Continuous corr := by
      refine continuous_of_dominated
        (bound := fun x ↦ (tsupport φ).indicator (fun _ ↦ B * B) x) ?_ ?_ ?_ ?_
      · exact fun y ↦ (hφ_cont.mul
          ((hφ_cont.comp (continuous_id.sub continuous_const)).star)).aestronglyMeasurable
      · intro y
        refine Eventually.of_forall fun x ↦ ?_
        by_cases hx : x ∈ tsupport φ
        · rw [Set.indicator_of_mem hx, norm_mul, norm_star]
          exact mul_le_mul (hB_le x) (hB_le (x - y)) (norm_nonneg _) hB_nn
        · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
      · exact (integrableOn_const (hs := hK1.measure_lt_top.ne)).integrable_indicator
          hK1.isClosed.measurableSet
      · refine Eventually.of_forall fun x ↦ ?_
        exact continuous_const.mul ((hφ_cont.comp (continuous_const.sub continuous_id)).star)
    have hsm_int : Integrable corr (atomicMeasureZ w) := by
      have : IsLocallyFiniteMeasure (atomicMeasureZ w) := isLocallyFiniteMeasure_atomicMeasureZ w
      exact hcont_corr.integrable_of_hasCompactSupport hsupp_corr
    rw [atomicMeasureZ_def, integral_sum_measure (by simpa [atomicMeasureZ_def] using hsm_int)]
    rw [tsum_eq_sum (s := Z)]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [integral_smul_measure, integral_dirac' _ _ hcont_corr.stronglyMeasurable,
        ENNReal.toReal_ofReal (hw_nn z), Complex.real_smul]
    · intro z hz
      rw [integral_smul_measure, integral_dirac' _ _ hcont_corr.stronglyMeasurable,
        hcorr_zero z hz, smul_zero]
  have hsum_eq :
      (∑ z ∈ Z, (w z : ℂ) * corr (zLatticeVec z)) =
        ∫ u in unitCubeIco d,
          ∑ n ∈ F, ∑ m ∈ F, φ (u + zLatticeVec n) * star (φ (u + zLatticeVec m)) *
            (w (n - m) : ℂ) := by
    have hint_nm (n m : Fin d → ℤ) :
        IntegrableOn
          (fun u ↦ φ (u + zLatticeVec n) * star (φ (u + zLatticeVec m)) * (w (n - m) : ℂ))
          (unitCubeIco d) volume := by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
          φ (u + zLatticeVec n) * star (φ (u + zLatticeVec m)) * (w (n - m) : ℂ)) :=
        ((hφ_cont.comp (continuous_id.add continuous_const)).mul
          ((hφ_cont.comp (continuous_id.add continuous_const)).star)).mul continuous_const
      exact (hcont.continuousOn.integrableOn_compact (isCompact_unitCube d)).mono_set
        (unitCubeIco_subset_unitCube d)
    rw [setIntegral_finset_sum' fun n _ ↦ integrableOn_finset_sum' fun m _ ↦ hint_nm n m]
    simp_rw [setIntegral_finset_sum' fun m _ ↦ hint_nm _ m, integral_mul_const]
    have hinner (n : Fin d → ℤ) (hn : n ∈ F) :
        (∑ m ∈ F, (∫ u in unitCubeIco d,
          φ (u + zLatticeVec n) * star (φ (u + zLatticeVec m))) * (w (n - m) : ℂ)) =
        ∑ z ∈ Z, (w z : ℂ) * ∫ u in unitCubeIco d,
          φ (u + zLatticeVec n) * star (φ (u + zLatticeVec (n - z))) := by
      rw [← Finset.sum_subset (s₁ := F.image (fun m ↦ n - m)) (s₂ := Z)
        (fun z hz ↦ Finset.mem_biUnion.mpr ⟨n, hn, hz⟩)]
      · rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ sub_right_injective h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sub_sub_cancel, mul_comm]
      · intro z _ hz
        have h0 : ∀ u ∈ unitCubeIco d, φ (u + zLatticeVec (n - z)) = 0 := by
          intro u hu
          by_contra hne
          have hmem : floorVec (u + zLatticeVec (n - z)) ∈ F := hsupp_F _ hne
          have hfl0 : floorVec u = 0 := by
            rw [← mem_vadd_unitCubeIco_iff_floorVec, zLatticeVec_zero, zero_vadd]; exact hu
          rw [floorVec_add_zLatticeVec, hfl0, zero_add] at hmem
          exact hz (Finset.mem_image.mpr ⟨n - z, hmem, by abel⟩)
        rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by rw [h0 u hu, star_zero, mul_zero],
          mul_zero]
    simp_rw [hcorr_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun n hn ↦ hinner n hn).symm
  rw [hint_mu, hsum_eq]
  have hint_total :
      IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ∑ n ∈ F, ∑ m ∈ F, φ (u + zLatticeVec n) * star (φ (u + zLatticeVec m)) * (w (n - m) : ℂ))
        (unitCubeIco d) volume :=
    integrableOn_finset_sum' fun n _ ↦ integrableOn_finset_sum' fun m _ ↦ by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
          φ (u + zLatticeVec n) * star (φ (u + zLatticeVec m)) * (w (n - m) : ℂ)) :=
        ((hφ_cont.comp (continuous_id.add continuous_const)).mul
          ((hφ_cont.comp (continuous_id.add continuous_const)).star)).mul continuous_const
      exact (hcont.continuousOn.integrableOn_compact (isCompact_unitCube d)).mono_set
        (unitCubeIco_subset_unitCube d)
  rw [isPositiveDefiniteZ_iff] at hw_pd
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_total,
    ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_total]
  constructor
  · exact setIntegral_nonneg (measurableSet_unitCubeIco d) fun u _ ↦
      (hw_pd F fun n ↦ φ (u + zLatticeVec n)).1
  · exact setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦
      (hw_pd F fun n ↦ φ (u + zLatticeVec n)).2

theorem pdTilesR_cubeUnion_of_pdTilesZ {Q : Set (Fin d → ℤ)} (hpd : PdTilesZ Q) :
    PdTilesR (cubeUnion Q) := by
  rw [pdTilesZ_iff] at hpd
  rcases hpd with ⟨w, hw⟩
  rw [isPdTilingWeightZ_iff] at hw
  rcases hw with ⟨hw_nn, hw0, ⟨Qf, hQf, hconv⟩, hw_pd⟩
  have hQ_fin : Q.Finite := hQf ▸ Qf.finite_toSet
  refine ⟨measurableSet_cubeUnion Q, isBounded_cubeUnion hQ_fin, atomicMeasureZ w,
    isLocallyFiniteMeasure_atomicMeasureZ w, atomicMeasureZ_singleton_zero hw0,
    isPositiveDefiniteMeasureR_atomicMeasureZ hw_nn hw_pd, Eventually.of_forall fun x ↦ ?_⟩
  rw [← hQf, lintegral_indicator_sub_atomicMeasureZ hw_nn x, hconv (floorVec x), ENNReal.ofReal_one]

theorem weaklyTilesComplementR_cubeUnion_of_weaklyTilesComplementZ {Q : Set (Fin d → ℤ)}
    (hw : WeaklyTilesComplementZ Q) : WeaklyTilesComplementR (cubeUnion Q) := by
  rw [weaklyTilesComplementZ_iff, weaklyTilesZ_iff] at hw
  rcases hw with ⟨Qf, w, hQf, hw_nn, hconv⟩
  have hQ_fin : Q.Finite := hQf ▸ Qf.finite_toSet
  refine ⟨measurableSet_cubeUnion Q, isBounded_cubeUnion hQ_fin, atomicMeasureZ w,
    isLocallyFiniteMeasure_atomicMeasureZ w, Eventually.of_forall fun x ↦ ?_⟩
  rw [← hQf, lintegral_indicator_sub_atomicMeasureZ hw_nn x, hconv (floorVec x), ← hQf]
  by_cases hx : floorVec x ∈ (Qf : Set (Fin d → ℤ))
  · have hxC : x ∈ cubeUnion (Qf : Set (Fin d → ℤ)) := (mem_cubeUnion_iff _ x).mpr hx
    rw [Set.indicator_of_notMem (by simpa using hx), ENNReal.ofReal_zero,
      Set.indicator_of_notMem (by simpa using hxC)]
  · have hxC : x ∉ cubeUnion (Qf : Set (Fin d → ℤ)) := by rwa [mem_cubeUnion_iff]
    rw [Set.indicator_of_mem (by simpa using hx), Pi.one_apply, ENNReal.ofReal_one,
      Set.indicator_of_mem (by simpa using hxC), Pi.one_apply]

theorem weaklyTilesComplementR_congr_ae {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY_meas : MeasurableSet Y) (hY_bdd : Bornology.IsBounded Y) (hae : X =ᵐ[volume] Y)
    (hX : WeaklyTilesComplementR X) : WeaklyTilesComplementR Y := by
  rcases hX with ⟨hX_meas, _, μ, hloc, hconv⟩
  refine ⟨hY_meas, hY_bdd, μ, hloc, ?_⟩
  have : IsLocallyFiniteMeasure μ := hloc
  have : SigmaFinite μ := inferInstance
  have hdiff_null : volume (symmDiff X Y) = 0 := by
    have h := ae_eq_set.mp hae
    rw [Set.symmDiff_def]
    exact measure_union_null h.1 h.2
  have hprod_null :
      ∫⁻ x, (∫⁻ y, (symmDiff X Y).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) = 0 := by
    have hmeas_ind : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (symmDiff X Y).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (p.1 - p.2) :=
      (measurable_const.indicator (hX_meas.symmDiff hY_meas)).comp
        (measurable_fst.sub measurable_snd)
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_left' hmeas_ind)).mpr
      (Eventually.of_forall fun y ↦ ?_)
    have hsub :
        ∫⁻ x, (symmDiff X Y).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) =
          volume (symmDiff X Y) := by
      rw [lintegral_sub_right_eq_self _ y, lintegral_indicator (hX_meas.symmDiff hY_meas)]
      simp only [Pi.one_apply, setLIntegral_one]
    exact hsub.trans hdiff_null
  have hae_diff :
      ∀ᵐ x ∂volume, ∫⁻ y, (symmDiff X Y).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ = 0 :=
    (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
      ((measurable_const.indicator (hX_meas.symmDiff hY_meas)).comp
        (measurable_fst.sub measurable_snd)))).mp hprod_null
  have hae_compl : ∀ᵐ x ∂volume,
      Xᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x =
        Yᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x := by
    filter_upwards [hae] with x hx
    by_cases h : x ∈ X
    · rw [Set.indicator_of_notMem (by simp [h]), Set.indicator_of_notMem (by simp [← hx, h])]
    · rw [Set.indicator_of_mem (by simp [h]), Set.indicator_of_mem (by simp [← hx, h])]
  filter_upwards [hconv, hae_diff, hae_compl] with x hx h0 hc
  have hmu_eq :
      (∫⁻ y, Y.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ) =
        ∫⁻ y, X.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) ∂μ := by
    refine lintegral_congr_ae ?_
    have hnull_y :
        ∀ᵐ y ∂μ, (symmDiff X Y).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x - y) = 0 :=
      (lintegral_eq_zero_iff ((measurable_const.indicator (hX_meas.symmDiff hY_meas)).comp
        (measurable_const.sub measurable_id))).mp h0
    filter_upwards [hnull_y] with y hy
    by_cases hmem : x - y ∈ symmDiff X Y
    · rw [Set.indicator_of_mem hmem, Pi.one_apply] at hy; exact (one_ne_zero hy).elim
    · rw [Set.mem_symmDiff, not_or] at hmem
      by_cases hX' : x - y ∈ X
      · have hY' : x - y ∈ Y := by tauto
        rw [Set.indicator_of_mem hY', Set.indicator_of_mem hX']
      · have hY' : x - y ∉ Y := by tauto
        rw [Set.indicator_of_notMem hY', Set.indicator_of_notMem hX']
  rw [hmu_eq, hx, hc]

end EuclideanWeakTiling

end Papers.arxiv_2410_04948
