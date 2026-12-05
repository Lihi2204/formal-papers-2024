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

public import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
public import PaperLib.Analysis.FractionalSobolev.NonlocalMeanCurvature
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Papers.arxiv_2406_04618.Defs

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Papers.arxiv_2406_04618.SobolevInequality
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Counterexample to a `p`-Independent Fractional Sobolev Constant on the Half-Space

This module proves under standard Lean axioms that the upper half-space
`H := {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}` has locally finite perimeter on
`⊤` with reduced boundary hyperplane `{x | x (Fin.last n) = 0}`, and constructs a family of smooth
compactly supported bump towers `u_N` showing that for every `n ≥ 1` and `s ∈ (0, 1)`, no positive
constant `C` independent of `p ∈ [1, n / s)` satisfies the fractional Sobolev inequality
`eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p)) (μHE[n].restrict (∂* H))
  ≤ ENNReal.ofReal C * gagliardoSeminorm n (∂* H) s p u`
for all `u ∈ C_0^∞`.

## Main declarations

* `Papers.arxiv_2406_04618.hasLocallyFinitePerimeterOn_upperHalfSpace`: locally finite perimeter
  of the upper half-space `{x | 0 < x (Fin.last n)}` on `⊤`.
* `Papers.arxiv_2406_04618.reducedBoundary_upperHalfSpace`: exact identification of the reduced
  boundary of the upper half-space with the coordinate hyperplane `{x | x (Fin.last n) = 0}`.
* `Papers.arxiv_2406_04618.not_exists_fractionalSobolev_const_independent_of_p`: counterexample
  showing that the fractional Sobolev constant on the half-space cannot be chosen independently
  of `p`.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`, Section 1, Corollary 1.2,
  lines 234–238):
  * Sharpness of constant dependence on `p ∈ [1, n / α)` (parameter named `s` below) in the
    fractional Sobolev corollary on `∂* H`:
    `Papers.arxiv_2406_04618.hasLocallyFinitePerimeterOn_upperHalfSpace`,
    `Papers.arxiv_2406_04618.reducedBoundary_upperHalfSpace`,
    `Papers.arxiv_2406_04618.not_exists_fractionalSobolev_const_independent_of_p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open PaperLib PaperLib.MeasureTheory
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Locally finite perimeter and reduced boundary of the upper half-space -/

section UpperHalfSpace

private noncomputable def negLastBasis (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) (-1)

private lemma norm_negLastBasis (n : ℕ) : ‖negLastBasis n‖ = 1 := by
  simp [negLastBasis, PiLp.norm_single]

private lemma upperHalfSpace_eq_setOf_inner_lt (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, negLastBasis n⟫ < 0} := by
  ext x; simp [negLastBasis, EuclideanSpace.inner_single_right]

/-- The open upper half-space `{x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}` has
locally finite perimeter on `⊤`. -/
theorem hasLocallyFinitePerimeterOn_upperHalfSpace (n : ℕ) :
    TauCeti.HasLocallyFinitePerimeterOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} := by
  rw [upperHalfSpace_eq_setOf_inner_lt]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, negLastBasis n⟫ < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  refine ⟨(LocallyIntegrable.indicator₀ (locallyIntegrable_const (1 : ℝ))
    hmeas.nullMeasurableSet).locallyIntegrableOn _, fun K hK _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  refine ⟨⟨Metric.ball 0 R', Metric.isOpen_ball⟩,
    hR.trans (Metric.closedBall_subset_ball (by dsimp only [R']; linarith [le_max_left R 0])), ?_⟩
  rw [← TauCeti.perimeter_def]
  have hper := TauCeti.perimeter_ball_setOf_inner_lt (norm_negLastBasis n)
    (0 : EuclideanSpace ℝ (Fin (n + 1))) hR'_pos
  rw [inner_zero_left] at hper; rw [hper]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne

/-- The reduced boundary of the upper half-space
`{x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}` is the coordinate hyperplane
`{x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0}`. -/
theorem reducedBoundary_upperHalfSpace (n : ℕ) :
    TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} := by
  set H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x (Fin.last n)}
  set H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x (Fin.last n) = 0}
  have hH_open : IsOpen H := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last n))
  have hsub : TauCeti.reducedBoundary volume (⊤ : Opens _) H ⊆ H₀ := fun x hx ↦ by
    have hfr : x ∈ frontier H := TauCeti.reducedBoundary_subset_frontier hx
    have hnot : x ∉ H := by simpa [hH_open.interior_eq] using hfr.2
    have hge : 0 ≤ x (Fin.last n) := closure_minimal
      (fun _ hy ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy)))
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (Fin.last n))) hfr.1
    exact le_antisymm (not_lt.mp hnot) hge
  refine Set.Subset.antisymm hsub ?_
  have hmeas_pos :
      0 < μHE[n] (TauCeti.reducedBoundary volume (⊤ : Opens _) H ∩ Metric.ball 0 1) := by
    rw [euclideanHausdorffMeasure_reducedBoundary_inter_ball_eq_perimeter
        (hasLocallyFinitePerimeterOn_upperHalfSpace n) 0 1, upperHalfSpace_eq_setOf_inner_lt n]
    have hper := TauCeti.perimeter_ball_setOf_inner_lt (norm_negLastBasis n)
      (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos
    rw [inner_zero_left] at hper
    rw [hper, ENNReal.ofReal_one, one_pow, one_mul]
    exact measure_ball_pos volume _ one_pos
  have hne : (TauCeti.reducedBoundary volume (⊤ : Opens _) H).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hmeas_pos
  obtain ⟨x₀, hx₀⟩ := hne
  intro x hx
  set h : EuclideanSpace ℝ (Fin (n + 1)) := x₀ - x
  have hh_last : h (Fin.last n) = 0 := by
    change x₀ (Fin.last n) - x (Fin.last n) = 0; rw [hsub hx₀, hx, sub_self]
  have hpre : (· + h) ⁻¹' H = H := by
    ext y; change 0 < y (Fin.last n) + h (Fin.last n) ↔ 0 < y (Fin.last n); rw [hh_last, add_zero]
  have htop : Opens.comap (ContinuousMap.addRight h)
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by ext y; simp
  have hmem := (TauCeti.mem_reducedBoundary_preimage_addRight (μ := volume) h
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) (s := H) (x := x)).mpr
    (by simpa [h] using hx₀)
  rwa [htop, hpre] at hmem

end UpperHalfSpace

/-! ### 2. Hyperplane identification and radial integrability helpers -/

section HyperplaneHelpers

private noncomputable def embedHyperplane (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometry.mk
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.snoc x.ofLp 0)
      map_add' := fun _ _ ↦ by
        ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.snoc]
      map_smul' := fun _ _ ↦ by
        ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.snoc] }
    (fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      rw [Fin.sum_univ_castSucc]; simp [Fin.snoc])

private lemma range_embedHyperplane (n : ℕ) :
    Set.range (embedHyperplane n) =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; simp [embedHyperplane, Fin.snoc], fun hy ↦ ?_⟩
  refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ y i.castSucc), ?_⟩
  ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · simpa [embedHyperplane, Fin.snoc] using hy.symm
  · simp [embedHyperplane, Fin.snoc]

private lemma restrict_hyperplane_eq_map_volume (n : ℕ) :
    μHE[n].restrict {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).map (embedHyperplane n) := by
  rw [← range_embedHyperplane n, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
    (embedHyperplane n).isometry.map_euclideanHausdorffMeasure]

private lemma gagliardoEnergy_hyperplane_eq_volume (n : ℕ) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoEnergy n {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} s p u =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        (ENNReal.ofReal |u (embedHyperplane n x) - u (embedHyperplane n y)|) ^ p /
          (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) := by
  have hemb := (embedHyperplane n).isometry.isClosedEmbedding.measurableEmbedding
  rw [gagliardoEnergy_def, restrict_hyperplane_eq_map_volume, hemb.lintegral_map]
  refine lintegral_congr fun x ↦ ?_
  rw [hemb.lintegral_map]
  exact lintegral_congr fun y ↦ by rw [← map_sub, (embedHyperplane n).norm_map]

private lemma nontrivial_euclideanSpace_fin {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)

private lemma lintegral_ball_norm_rpow_lt_top {n : ℕ} (hn : 0 < n) {α R : ℝ}
    (hα : -(n : ℝ) < α) :
    (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, (ENNReal.ofReal ‖z‖) ^ α) < ⊤ := by
  have := nontrivial_euclideanSpace_fin hn
  have h_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
    refine (integrableOn_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun t : ℝ ↦ t ^ α) (r := R)).mpr ?_
    rw [finrank_euclideanSpace_fin]
    have hgt : (-1 : ℝ) < ((n - 1 : ℕ) : ℝ) + α := by
      rw [Nat.cast_sub hn, Nat.cast_one]; linarith
    refine ((intervalIntegral.intervalIntegrable_rpow' hgt).1.mono_set
      Set.Ioo_subset_Ioc_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]; rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht.1]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h_int.hasFiniteIntegral
  filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by
    have h0 : ({x : EuclideanSpace ℝ (Fin n) | ¬ x ≠ 0}) = {0} := by ext x; simp
    rw [h0]; exact measure_singleton 0))] with z hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hz_pos.le α), ENNReal.ofReal_rpow_of_pos hz_pos]

private lemma lintegral_compl_ball_norm_rpow_lt_top {n : ℕ} (hn : 0 < n) {β R : ℝ}
    (hβ : β < -(n : ℝ)) (hR : 0 < R) :
    (∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, (ENNReal.ofReal ‖z‖) ^ β) < ⊤ := by
  have := nontrivial_euclideanSpace_fin hn
  have h_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ β)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have hEq : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator (fun z ↦ ‖z‖ ^ β) =
        fun z ↦ (Set.Ici R).indicator (fun t : ℝ ↦ t ^ β) ‖z‖ := by
      ext z; by_cases hz : R ≤ ‖z‖
      · simp [hz, show z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ by
          simp [mem_ball, not_lt.mpr hz]]
      · simp [hz, show z ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ by
          simp [mem_ball, lt_of_not_ge hz]]
    rw [hEq, integrable_fun_norm_addHaar (μ := volume), finrank_euclideanSpace_fin]
    have hlt : ((n - 1 : ℕ) : ℝ) + β < -1 := by rw [Nat.cast_sub hn, Nat.cast_one]; linarith
    have hIci : IntegrableOn (fun t : ℝ ↦ t ^ (((n - 1 : ℕ) : ℝ) + β)) (Set.Ici R) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hlt hR)
    refine ((integrable_indicator_iff measurableSet_Ici).mpr hIci).integrableOn.congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    by_cases htR : R ≤ t
    · simp only [indicator_of_mem (show t ∈ Set.Ici R from htR), smul_eq_mul]
      rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht]
    · simp [htR]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h_int.hasFiniteIntegral
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have hz_pos : 0 < ‖z‖ := hR.trans_le (by simpa [mem_ball] using hz)
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hz_pos.le β), ENNReal.ofReal_rpow_of_pos hz_pos]

private lemma inv_ofReal_div_two_rpow {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal (a / 2)) ^ r)⁻¹ = (2 : ℝ≥0∞) ^ r * (ENNReal.ofReal a) ^ (-r) := by
  have h20 : (2 : ℝ≥0∞) ^ r ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2t : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofNat_ne_top
  rw [div_eq_mul_inv, ENNReal.ofReal_mul ha, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.inv_rpow,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr h20)) (Or.inr (ENNReal.inv_ne_zero.mpr h2t)),
    inv_inv, ENNReal.rpow_neg, mul_comm]

private lemma lintegral_compl_ball_scale {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
        (ENNReal.ofReal ‖y‖) ^ (-((n : ℝ) + α))) =
      (ENNReal.ofReal r) ^ (-α) *
        ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + α)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.smulOfNeZero r hr.ne'
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ =
      ((ENNReal.ofReal r) ^ n) •
        ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ).map e) := by
    ext A hA
    rw [Measure.restrict_apply hA, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (e.continuous.measurable hA)]
    have hpre : A ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ =
        r • (e ⁻¹' A ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ) := by
      ext y; constructor
      · rintro ⟨hyA, hyB⟩
        refine ⟨r⁻¹ • y, ⟨by simpa [e, smul_inv_smul₀ hr.ne'] using hyA, ?_⟩,
          smul_inv_smul₀ hr.ne' y⟩
        simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), not_lt] at hyB ⊢
        rw [inv_mul_eq_div, one_le_div hr]; exact hyB
      · rintro ⟨z, ⟨hzA, hzB⟩, rfl⟩
        refine ⟨hzA, ?_⟩
        simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg hr.le, not_lt] at hzB ⊢; nlinarith
    rw [hpre, Measure.addHaar_smul_of_nonneg volume hr.le,
      finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le]
  rw [hmap, lintegral_smul_measure, smul_eq_mul, e.measurableEmbedding.lintegral_map]
  have hpt (z : EuclideanSpace ℝ (Fin n)) :
      (ENNReal.ofReal ‖e z‖) ^ (-((n : ℝ) + α)) =
        (ENNReal.ofReal r) ^ (-((n : ℝ) + α)) * (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + α)) := by
    change (ENNReal.ofReal ‖r • z‖) ^ _ = _
    rw [norm_smul, Real.norm_of_nonneg hr.le, ENNReal.ofReal_mul hr.le]
    by_cases hz0 : ENNReal.ofReal ‖z‖ = 0
    · rw [hz0, mul_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne']
    · exact ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top), ← mul_assoc]
  congr 1
  rw [← ENNReal.rpow_natCast,
    ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
  congr 1; ring

end HyperplaneHelpers

/-! ### 3. Dyadic bump tower and uniform energy upper bound -/

section BumpTower

private noncomputable def stdBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bumpTower (n N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ k ∈ Finset.range N, (stdBump n) (((4 : ℝ) ^ k) • x)

private lemma contDiff_bumpTower (n N : ℕ) : ContDiff ℝ ∞ (bumpTower n N) :=
  ContDiff.sum fun k _ ↦ (stdBump n).contDiff.comp (contDiff_id.const_smul ((4 : ℝ) ^ k))

private lemma hasCompactSupport_bumpTower (n N : ℕ) : HasCompactSupport (bumpTower n N) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 1)
    fun x hx ↦ ?_
  rw [Function.mem_support, ne_eq] at hx
  rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt; apply hx
  refine Finset.sum_eq_zero fun k _ ↦ Function.notMem_support.mp fun h ↦ ?_
  rw [(stdBump n).support_eq, mem_ball_zero_iff, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (by norm_num) k)] at h
  have : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  change (4 : ℝ) ^ k * ‖x‖ < 1 at h; nlinarith

private lemma bumpTower_eq_nat_on_ball (n N : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ‖x‖ ≤ (4 : ℝ) ^ (-(N : ℤ))) : bumpTower n N x = (N : ℝ) := by
  dsimp only [bumpTower]
  have h1 : ∀ k ∈ Finset.range N, (stdBump n) (((4 : ℝ) ^ k) • x) = 1 := fun k hk ↦ by
    have hkN : (k : ℤ) - (N : ℤ) ≤ -1 := by have := Finset.mem_range.mp hk; omega
    refine (stdBump n).one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) k)]
    change (4 : ℝ) ^ k * ‖x‖ ≤ 1 / 2
    calc (4 : ℝ) ^ k * ‖x‖ ≤ (4 : ℝ) ^ (k : ℤ) * (4 : ℝ) ^ (-(N : ℤ)) := by
          rw [zpow_natCast]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (4 : ℝ) ^ ((k : ℤ) - (N : ℤ)) := by rw [← zpow_add₀ (by norm_num), sub_eq_add_neg]
      _ ≤ (4 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hkN
      _ ≤ 1 / 2 := by norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma gagliardoEnergy_stdBump_lt_top {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) :
    gagliardoEnergy n {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} s p
      (stdBump n) < ⊤ := by
  have := nontrivial_euclideanSpace_fin hn
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (stdBump n) (embedHyperplane n x)
  have hg_cd : ContDiff ℝ 1 g :=
    (stdBump n).contDiff.comp (embedHyperplane n).contDiff
  have hg_hc : HasCompactSupport g :=
    (stdBump n).hasCompactSupport.comp_isClosedEmbedding
      (embedHyperplane n).isometry.isClosedEmbedding
  obtain ⟨L₀, hL₀⟩ := (hg_hc.fderiv ℝ).exists_bound_of_continuous
    (hg_cd.continuous_fderiv one_ne_zero)
  set L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlip (x y : EuclideanSpace ℝ (Fin n)) : |g x - g y| ≤ L * ‖x - y‖ := by
    simpa [Real.norm_eq_abs, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun z _ ↦ hg_cd.differentiable one_ne_zero z)
      (fun z _ ↦ (hL₀ z).trans (le_max_left _ _)) convex_univ (mem_univ y) (mem_univ x)
  have hbd (x y : EuclideanSpace ℝ (Fin n)) : |g x - g y| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [(stdBump n).le_one (x := embedHyperplane n x),
        (stdBump n).nonneg (x := embedHyperplane n y)],
     by linarith [(stdBump n).le_one (x := embedHyperplane n y),
        (stdBump n).nonneg (x := embedHyperplane n x)]⟩
  have hsupp_g (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ Metric.ball 0 1) : g x = 0 :=
    Function.notMem_support.mp fun h ↦ by
      have h1 : embedHyperplane n x ∈ Function.support (stdBump n) := h
      rw [(stdBump n).support_eq] at h1
      exact hx (by simpa [stdBump, mem_ball_zero_iff, (embedHyperplane n).norm_map] using h1)
  have hI_near : (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (ENNReal.ofReal ‖z‖) ^ ((1 - s) * p - (n : ℝ))) < ⊤ :=
    lintegral_ball_norm_rpow_lt_top hn (by linarith [mul_pos (sub_pos.mpr hs1) hp])
  have hI_far : (∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + s * p))) < ⊤ :=
    lintegral_compl_ball_norm_rpow_lt_top hn (by linarith [mul_pos hs0 hp]) one_pos
  have htr_sub (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
      ∫⁻ y in (fun y ↦ y - x) ⁻¹' A, (ENNReal.ofReal ‖y - x‖) ^ α =
        ∫⁻ z in A, (ENNReal.ofReal ‖z‖) ^ α :=
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
      x).setLIntegral_comp_preimage_emb (Homeomorph.subRight x).measurableEmbedding
      (fun z ↦ (ENNReal.ofReal ‖z‖) ^ α) A
  have hker (x : EuclideanSpace ℝ (Fin n)) :
      (∫⁻ y : EuclideanSpace ℝ (Fin n),
        (ENNReal.ofReal |g x - g y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) ≤
        ENNReal.ofReal (L ^ p) * (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ENNReal.ofReal ‖z‖) ^ ((1 - s) * p - (n : ℝ))) +
        (∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + s * p))) := by
    rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1))]
    refine add_le_add ?_ ?_
    · refine (lintegral_mono_ae (g := fun y ↦ ENNReal.ofReal (L ^ p) *
          (ENNReal.ofReal ‖y - x‖) ^ ((1 - s) * p - (n : ℝ))) ?_).trans ?_
      · filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by
          rw [show ({y : EuclideanSpace ℝ (Fin n) | ¬ y ≠ x}) = {x} by ext y; simp]
          exact measure_singleton x))] with y hy
        have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
        rw [norm_sub_rev x y]
        have hnum : (ENNReal.ofReal |g x - g y|) ^ p ≤
            ENNReal.ofReal (L ^ p) * (ENNReal.ofReal ‖y - x‖) ^ p :=
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (norm_sub_rev x y ▸ hlip x y))
            hp.le).trans_eq (by rw [ENNReal.ofReal_mul hL_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hL_pos])
        calc _ ≤ (ENNReal.ofReal (L ^ p) * (ENNReal.ofReal ‖y - x‖) ^ p) /
                (ENNReal.ofReal ‖y - x‖) ^ ((n : ℝ) + s * p) := by gcongr
          _ = ENNReal.ofReal (L ^ p) * (ENNReal.ofReal ‖y - x‖) ^ ((1 - s) * p - (n : ℝ)) := by
              rw [mul_div_assoc, div_eq_mul_inv, ← ENNReal.rpow_neg,
                ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
              congr 2; ring
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          show Metric.ball x 1 = (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x) ⁻¹' Metric.ball 0 1
            by ext y; simp [mem_ball, dist_eq_norm], htr_sub x (Metric.ball 0 1)]
    · refine (lintegral_mono_ae (g := fun y ↦ (ENNReal.ofReal ‖y - x‖) ^ (-((n : ℝ) + s * p)))
          ((ae_restrict_mem measurableSet_ball.compl).mono fun y _ ↦ ?_)).trans ?_
      · rw [norm_sub_rev x y, div_eq_mul_inv, ← ENNReal.rpow_neg]
        calc _ ≤ 1 * (ENNReal.ofReal ‖y - x‖) ^ (-((n : ℝ) + s * p)) := by
              gcongr; exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (hbd x y)) hp.le
          _ = _ := one_mul _
      · rw [show (Metric.ball x 1)ᶜ = (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x) ⁻¹'
            (Metric.ball 0 1)ᶜ by ext y; simp [mem_ball, dist_eq_norm],
          htr_sub x (Metric.ball 0 1)ᶜ]
  rw [gagliardoEnergy_hyperplane_eq_volume,
    ← lintegral_add_compl _ (measurableSet_ball (x := 0) (ε := 2))]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine lt_of_le_of_lt ((lintegral_mono hker).trans_eq (setLIntegral_const _ _)) ?_
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_near, hI_far⟩) measure_ball_lt_top
  · have hout : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ,
        (∫⁻ y : EuclideanSpace ℝ (Fin n),
          (ENNReal.ofReal |g x - g y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) ≤
          (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            (ENNReal.ofReal ‖x‖) ^ (-((n : ℝ) + s * p)) := fun x hx ↦ by
      have hx_ge : 2 ≤ ‖x‖ := by simpa [mem_ball] using hx
      have hgx : g x = 0 := hsupp_g x (by simp [mem_ball]; linarith)
      have hzero : ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          (ENNReal.ofReal |g x - g y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) = 0 :=
        (lintegral_congr_ae ((ae_restrict_mem measurableSet_ball.compl).mono fun y hy ↦ by
          simp [hgx, hsupp_g y hy, ENNReal.zero_rpow_of_pos hp])).trans lintegral_zero
      rw [← lintegral_add_compl _ measurableSet_ball, hzero, add_zero]
      have hpt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ENNReal.ofReal |g x - g y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ≤
            (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * (ENNReal.ofReal ‖x‖) ^ (-((n : ℝ) + s * p)) :=
        fun y hy ↦ by
          have hdist : ‖x‖ / 2 ≤ ‖x - y‖ := by
            linarith [norm_sub_norm_le x y, mem_ball_zero_iff.mp hy]
          rw [div_eq_mul_inv]
          calc _ ≤ 1 * ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))⁻¹ := by
                gcongr; exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (hbd x y)) hp.le
            _ = ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))⁻¹ := one_mul _
            _ ≤ _ := (ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
                (ENNReal.ofReal_le_ofReal hdist) (by positivity))).trans_eq
                (inv_ofReal_div_two_rpow (norm_nonneg x) (by positivity))
      calc _ ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
              (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * (ENNReal.ofReal ‖x‖) ^ (-((n : ℝ) + s * p)) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hpt)
        _ = _ := by rw [setLIntegral_const]; ring
    refine lt_of_le_of_lt
      (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball.compl).mono hout)) ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top) measure_ball_lt_top.ne)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top) measure_ball_lt_top)
      (lintegral_compl_ball_norm_rpow_lt_top hn (by linarith [mul_pos hs0 hp]) two_pos)

private lemma gagliardoEnergy_hyperplane_le_add_endpoints {n : ℕ} (hn : 0 < n) {s p q : ℝ}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : Continuous u) :
    gagliardoEnergy n {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} s p u ≤
      gagliardoEnergy n {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} s 1 u +
        gagliardoEnergy n {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} s q u := by
  have := nontrivial_euclideanSpace_fin hn
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u (embedHyperplane n x)
  have hg : Continuous g := hu.comp (embedHyperplane n).continuous
  let μ2 : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := volume.prod volume
  have hker_meas (r : ℝ) : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal |g z.1 - g z.2|) ^ r / (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * r) :=
    ((((hg.comp continuous_fst).sub
      (hg.comp continuous_snd)).abs.measurable.ennreal_ofReal).pow_const r).div
      (((continuous_fst.sub continuous_snd).norm.measurable.ennreal_ofReal).pow_const _)
  have h_ae_ne : ∀ᵐ z ∂μ2, z.1 ≠ z.2 := by
    rw [ae_iff, show {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ¬ z.1 ≠ z.2} =
      {z | z.1 = z.2} by ext z; simp,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
    rw [show Prod.mk x ⁻¹' {z | z.1 = z.2} = {x} by ext y; simp [eq_comm]]
    exact measure_singleton x
  rw [gagliardoEnergy_hyperplane_eq_volume, gagliardoEnergy_hyperplane_eq_volume,
    gagliardoEnergy_hyperplane_eq_volume, ← lintegral_prod _ (hker_meas p).aemeasurable,
    ← lintegral_prod _ (hker_meas 1).aemeasurable, ← lintegral_prod _ (hker_meas q).aemeasurable,
    ← lintegral_add_left (hker_meas 1)]
  refine lintegral_mono_ae (h_ae_ne.mono fun z hz ↦ ?_)
  have hb0 : ENNReal.ofReal ‖z.1 - z.2‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).ne'
  have hfactor (r : ℝ) (hr : 0 ≤ r) :
      (ENNReal.ofReal |g z.1 - g z.2|) ^ r / (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * r) =
        (ENNReal.ofReal |g z.1 - g z.2| / (ENNReal.ofReal ‖z.1 - z.2‖) ^ s) ^ r *
          (ENNReal.ofReal ‖z.1 - z.2‖) ^ (-(n : ℝ)) := by
    rw [div_eq_mul_inv, ENNReal.rpow_add _ _ hb0 ENNReal.ofReal_ne_top,
      ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb0)
        ENNReal.ofReal_ne_top).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_ne_zero hb0 ENNReal.ofReal_ne_top)),
      ← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg _ _ hr,
      ← ENNReal.rpow_mul, div_eq_mul_inv, ← ENNReal.rpow_neg]; ring
  rw [hfactor p (zero_le_one.trans hp1), hfactor 1 zero_le_one,
    hfactor q (zero_le_one.trans (hp1.trans hpq)), ← add_mul]
  gcongr
  set t : ℝ≥0∞ := ENNReal.ofReal |g z.1 - g z.2| / (ENNReal.ofReal ‖z.1 - z.2‖) ^ s
  rcases le_total t 1 with ht1 | ht1
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge ht1 hp1).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le ht1 hpq).trans le_add_self

private noncomputable def pairBound (n : ℕ) (s p : ℝ) (a b : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(b : ℤ)))).indicator
    (fun _ ↦ ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p)) x) *
  (((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(a : ℤ)) / 2))ᶜ).indicator
    (fun y ↦ ((ENNReal.ofReal (‖y‖ / 2)) ^ ((n : ℝ) + s * p))⁻¹) y)

private lemma measurable_pairBound (n : ℕ) (s p : ℝ) (a b : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      pairBound n s p a b z.1 z.2 :=
  ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
    ((((((continuous_norm.div_const 2).measurable.ennreal_ofReal).pow_const _).inv).indicator
      isClosed_closedBall.measurableSet.compl).comp measurable_snd)

private lemma measurable_pairBound_swap (n : ℕ) (s p : ℝ) (a b : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      pairBound n s p a b z.2 z.1 :=
  ((measurable_const.indicator measurableSet_ball).comp measurable_snd).mul
    ((((((continuous_norm.div_const 2).measurable.ennreal_ofReal).pow_const _).inv).indicator
      isClosed_closedBall.measurableSet.compl).comp measurable_fst)

private lemma lintegral_pairBound_le {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hp1 : 1 ≤ p) (hsp : s * p ≤ (n : ℝ)) {a b : ℕ} (hab : a + 2 ≤ b) :
    (∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        pairBound n s p a b z.1 z.2 ∂(volume.prod volume)) ≤
      (4 : ℝ≥0∞) ^ (n : ℝ) * (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + s))) *
        ENNReal.ofReal (((b - a : ℕ) : ℝ) ^ (Nat.ceil ((n : ℝ) / s)) *
          ((4 : ℝ) ^ (-s)) ^ (b - a)) * (2 : ℝ≥0∞) ^ ((n : ℝ) / s) := by
  have := nontrivial_euclideanSpace_fin hn
  set q : ℝ := (n : ℝ) / s
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hpq : p ≤ q := (le_div_iff₀ hs0).mpr (by linarith)
  set vol1 : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set I_far : ℝ≥0∞ := ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
    (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + s))
  rw [lintegral_prod _ (measurable_pairBound n s p a b).aemeasurable]
  have hmul := lintegral_lintegral_mul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(b : ℤ)))).indicator
      (fun _ ↦ ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p)))
    (g := ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(a : ℤ)) / 2))ᶜ).indicator
      (fun y ↦ ((ENNReal.ofReal (‖y‖ / 2)) ^ ((n : ℝ) + s * p))⁻¹))
    (measurable_const.indicator measurableSet_ball).aemeasurable
    (((((continuous_norm.div_const 2).measurable.ennreal_ofReal).pow_const _).inv).indicator
      isClosed_closedBall.measurableSet.compl).aemeasurable
  dsimp only [pairBound]; rw [hmul]
  have h1 : ∫⁻ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(b : ℤ)))).indicator
      (fun _ ↦ ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p)) x =
      ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p) *
        ((4 : ℝ≥0∞) ^ (-(b : ℤ) * (n : ℤ) : ℝ) * vol1) := by
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
      Measure.addHaar_ball_of_pos volume 0 (zpow_pos (by norm_num) _), finrank_euclideanSpace_fin]
    congr 2
    rw [ENNReal.ofReal_pow (zpow_nonneg (by norm_num) _), ← ENNReal.rpow_natCast,
      ← Real.rpow_intCast (4 : ℝ), ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul]
    congr 1; push_cast; ring
  have h2 : ∫⁻ y, ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        ((4 : ℝ) ^ (-(a : ℤ)) / 2))ᶜ).indicator
        (fun y ↦ ((ENNReal.ofReal (‖y‖ / 2)) ^ ((n : ℝ) + s * p))⁻¹) y ≤
      (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) * (4 : ℝ≥0∞) ^ (((a : ℝ) + 1) * (s * p)) * I_far := by
    rw [lintegral_indicator isClosed_closedBall.measurableSet.compl]
    have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(a : ℤ)) / 2))ᶜ ⊆
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) ^ (-(a : ℤ) - 1)))ᶜ := fun y hy ↦ by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le, not_lt] at hy ⊢
      have h41 : (4 : ℝ) ^ (-(a : ℤ) - 1) ≤ (4 : ℝ) ^ (-(a : ℤ)) / 2 := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 4) (-(a : ℤ))]
      exact h41.trans hy.le
    refine (lintegral_mono_set hsub).trans ?_
    simp_rw [fun y : EuclideanSpace ℝ (Fin n) ↦
      inv_ofReal_div_two_rpow (norm_nonneg y) (show 0 ≤ (n : ℝ) + s * p by positivity)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        ENNReal.ofNat_ne_top),
      lintegral_compl_ball_scale hn (mul_pos hs0 hp_pos) (zpow_pos (by norm_num) _), ← mul_assoc]
    have hr_pow : (ENNReal.ofReal ((4 : ℝ) ^ (-(a : ℤ) - 1))) ^ (-(s * p)) =
        (4 : ℝ≥0∞) ^ (((a : ℝ) + 1) * (s * p)) := by
      rw [← Real.rpow_intCast (4 : ℝ),
        ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat,
        ← ENNReal.rpow_mul]
      congr 1; push_cast; ring
    have h2le : (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) ≤ (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) :=
      ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hI_le : (∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
        (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + s * p))) ≤ I_far :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_ball.compl).mono fun z hz ↦ by
        have hz1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖z‖ :=
          ENNReal.one_le_ofReal.mpr (by simpa [mem_ball] using hz)
        exact ENNReal.rpow_le_rpow_of_exponent_le hz1 (by nlinarith))
    rw [hr_pow]; gcongr
  have hba_pow : ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p) ≤
      ENNReal.ofReal (((b - a : ℕ) : ℝ) ^ (Nat.ceil q)) * (2 : ℝ≥0∞) ^ q := by
    have hle1 : ((b - a + 1 : ℕ) : ℝ) ≤ 2 * ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hge1 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a)
    have hle2 : ((b - a + 1 : ℕ) : ℝ) ^ p ≤ ((b - a : ℕ) : ℝ) ^ (Nat.ceil q) * (2 : ℝ) ^ q := by
      calc ((b - a + 1 : ℕ) : ℝ) ^ p
          ≤ ((b - a + 1 : ℕ) : ℝ) ^ q :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos _) hpq
        _ ≤ (2 * ((b - a : ℕ) : ℝ)) ^ q :=
            Real.rpow_le_rpow (by positivity) hle1 (hp_pos.le.trans hpq)
        _ = ((b - a : ℕ) : ℝ) ^ q * (2 : ℝ) ^ q := by
            rw [Real.mul_rpow zero_le_two (by positivity), mul_comm]
        _ ≤ ((b - a : ℕ) : ℝ) ^ (Nat.ceil q) * (2 : ℝ) ^ q := by
            gcongr; rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil q)
    refine (ENNReal.ofReal_le_ofReal hle2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have h4le : (4 : ℝ≥0∞) ^ (-(b : ℤ) * (n : ℤ) : ℝ) * (4 : ℝ≥0∞) ^ (((a : ℝ) + 1) * (s * p)) ≤
      (4 : ℝ≥0∞) ^ (n : ℝ) * ENNReal.ofReal (((4 : ℝ) ^ (-s)) ^ (b - a)) := by
    rw [← ENNReal.rpow_add _ _ (by norm_num) ENNReal.ofNat_ne_top,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat,
      ← ENNReal.rpow_add _ _ (by norm_num) ENNReal.ofNat_ne_top]
    refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub (by omega)]; push_cast
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hba0 : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a ≤ b)
      linarith
    have hsn : s ≤ (n : ℝ) := by nlinarith
    nlinarith
  rw [h1]
  calc ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p) *
          ((4 : ℝ≥0∞) ^ (-(b : ℤ) * (n : ℤ) : ℝ) * vol1) * _
      ≤ ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p) *
          ((4 : ℝ≥0∞) ^ (-(b : ℤ) * (n : ℤ) : ℝ) * vol1) *
          ((2 : ℝ≥0∞) ^ (2 * (n : ℝ)) * (4 : ℝ≥0∞) ^ (((a : ℝ) + 1) * (s * p)) * I_far) := by
        gcongr
    _ = ((4 : ℝ≥0∞) ^ (-(b : ℤ) * (n : ℤ) : ℝ) * (4 : ℝ≥0∞) ^ (((a : ℝ) + 1) * (s * p))) *
          (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) * vol1 * I_far *
          ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p) := by ring
    _ ≤ ((4 : ℝ≥0∞) ^ (n : ℝ) * ENNReal.ofReal (((4 : ℝ) ^ (-s)) ^ (b - a))) *
          (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) * vol1 * I_far *
          (ENNReal.ofReal (((b - a : ℕ) : ℝ) ^ (Nat.ceil q)) * (2 : ℝ≥0∞) ^ q) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

private lemma bumpTower_pointwise_kernel_bound (n N : ℕ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (ENNReal.ofReal |bumpTower n N (embedHyperplane n x) -
        bumpTower n N (embedHyperplane n y)|) ^ p /
      (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ≤
    (2 : ℝ≥0∞) ^ p * (∑ k ∈ Finset.range N,
        (ENNReal.ofReal |(stdBump n) (((4 : ℝ) ^ k) • embedHyperplane n x) -
          (stdBump n) (((4 : ℝ) ^ k) • embedHyperplane n y)|) ^ p /
          (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) +
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      if a + 2 ≤ b then pairBound n s p a b x y + pairBound n s p a b y x else 0 := by
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k z ↦
    (stdBump n) (((4 : ℝ) ^ k) • embedHyperplane n z)
  let S : Finset ℕ := (Finset.range N).filter fun k ↦ φ k x ≠ φ k y
  by_cases hS : S.Nonempty
  · set a := S.min' hS
    set b := S.max' hS
    have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hdiff_le : |bumpTower n N (embedHyperplane n x) -
        bumpTower n N (embedHyperplane n y)| ≤ ∑ k ∈ S, |φ k x - φ k y| := by
      dsimp only [bumpTower]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ ?_).symm
      have hEq : φ k x = φ k y := by by_contra hne; exact hkS (Finset.mem_filter.mpr ⟨hk, hne⟩)
      simp [φ, hEq]
    by_cases hclose : b ≤ a + 1
    · have hS_sub : S ⊆ {a, b} := fun k hk ↦ by
        have := Finset.min'_le S k hk; have := Finset.le_max' S k hk
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      refine le_trans ?_ le_self_add
      by_cases heq : a = b
      · have h1 : |bumpTower n N (embedHyperplane n x) -
            bumpTower n N (embedHyperplane n y)| ≤ |φ a x - φ a y| :=
          hdiff_le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (by simpa [heq] using hS_sub)
            (fun _ _ _ ↦ abs_nonneg _)).trans_eq (Finset.sum_singleton _ _))
        have h2p : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ p := ENNReal.one_le_rpow one_le_two hp
        calc _ ≤ 1 * ((ENNReal.ofReal |φ a x - φ a y|) ^ p /
              (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) := by rw [one_mul]; gcongr
          _ ≤ _ := by
            gcongr
            exact Finset.single_le_sum (f := fun k ↦ (ENNReal.ofReal |φ k x - φ k y|) ^ p /
              (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) (fun _ _ ↦ zero_le) ha_mem.1
      · have hsum2 : |bumpTower n N (embedHyperplane n x) -
            bumpTower n N (embedHyperplane n y)| ≤ |φ a x - φ a y| + |φ b x - φ b y| :=
          hdiff_le.trans ((Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            (fun _ _ _ ↦ abs_nonneg _)).trans_eq (Finset.sum_pair heq))
        have hpow2 : (ENNReal.ofReal |bumpTower n N (embedHyperplane n x) -
            bumpTower n N (embedHyperplane n y)|) ^ p ≤
            (2 : ℝ≥0∞) ^ p * ((ENNReal.ofReal |φ a x - φ a y|) ^ p +
              (ENNReal.ofReal |φ b x - φ b y|) ^ p) := by
          set t₁ := |φ a x - φ a y|; set t₂ := |φ b x - φ b y|
          calc _ ≤ (ENNReal.ofReal (2 * max t₁ t₂)) ^ p := ENNReal.rpow_le_rpow
                (ENNReal.ofReal_le_ofReal (hsum2.trans (by
                  linarith [le_max_left t₁ t₂, le_max_right t₁ t₂]))) hp.le
            _ = (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (max t₁ t₂)) ^ p := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
                  ENNReal.ofReal_ofNat]
            _ ≤ _ := by
                gcongr; rcases le_total t₁ t₂ with hle | hle
                · rw [max_eq_right hle]; exact le_add_self
                · rw [max_eq_left hle]; exact le_self_add
        have hsub : ({a, b} : Finset ℕ) ⊆ Finset.range N := fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact ha_mem.1
          · rw [Finset.mem_singleton.mp hk']; exact hb_mem.1
        calc _ ≤ ((2 : ℝ≥0∞) ^ p * ((ENNReal.ofReal |φ a x - φ a y|) ^ p +
              (ENNReal.ofReal |φ b x - φ b y|) ^ p)) /
                (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) := by gcongr
          _ = (2 : ℝ≥0∞) ^ p * (∑ k ∈ ({a, b} : Finset ℕ),
                (ENNReal.ofReal |φ k x - φ k y|) ^ p /
                  (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) := by
              rw [mul_div_assoc, ENNReal.add_div, Finset.sum_pair heq]
          _ ≤ _ := by gcongr
    · have hsep : a + 2 ≤ b := by omega
      have hcard_le : |bumpTower n N (embedHyperplane n x) -
          bumpTower n N (embedHyperplane n y)| ≤ ((b - a + 1 : ℕ) : ℝ) := by
        refine hdiff_le.trans ?_
        have h1 : ∀ k ∈ S, |φ k x - φ k y| ≤ 1 := fun k _ ↦ abs_sub_le_iff.mpr
          ⟨by linarith [(stdBump n).le_one (x := ((4 : ℝ) ^ k) • embedHyperplane n x),
              (stdBump n).nonneg (x := ((4 : ℝ) ^ k) • embedHyperplane n y)],
           by linarith [(stdBump n).le_one (x := ((4 : ℝ) ^ k) • embedHyperplane n y),
              (stdBump n).nonneg (x := ((4 : ℝ) ^ k) • embedHyperplane n x)]⟩
        calc ∑ k ∈ S, |φ k x - φ k y| ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum h1
          _ ≤ ∑ _k ∈ Finset.Icc a b, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩)
              (fun _ _ _ ↦ zero_le_one)
          _ = ((b - a + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; congr 1; omega
      have hsmall_zero (z : EuclideanSpace ℝ (Fin n)) (hz : (4 : ℝ) ^ (-(b : ℤ)) ≤ ‖z‖) :
          φ b z = 0 := by
        dsimp only [φ]
        refine Function.notMem_support.mp fun h ↦ ?_
        rw [(stdBump n).support_eq, mem_ball_zero_iff, norm_smul, (embedHyperplane n).norm_map,
          Real.norm_of_nonneg (pow_nonneg (by norm_num) b)] at h
        have hle : (1 : ℝ) ≤ (4 : ℝ) ^ b * ‖z‖ := by
          calc (1 : ℝ) = (4 : ℝ) ^ (b : ℤ) * (4 : ℝ) ^ (-(b : ℤ)) := by
                rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
            _ ≤ (4 : ℝ) ^ b * ‖z‖ := by
                rw [zpow_natCast]; exact mul_le_mul_of_nonneg_left hz (by positivity)
        exact not_lt_of_ge hle h
      have hlarge_one (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ (4 : ℝ) ^ (-(a : ℤ)) / 2) :
          φ a z = 1 := (stdBump n).one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_smul, (embedHyperplane n).norm_map,
          Real.norm_of_nonneg (pow_nonneg (by norm_num) a)]
        change (4 : ℝ) ^ a * ‖z‖ ≤ 1 / 2
        calc (4 : ℝ) ^ a * ‖z‖ ≤ (4 : ℝ) ^ (a : ℤ) * ((4 : ℝ) ^ (-(a : ℤ)) / 2) := by
              rw [zpow_natCast]; exact mul_le_mul_of_nonneg_left hz (by positivity)
          _ = 1 / 2 := by
              rw [← mul_div_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero])
      have hb_small : ‖x‖ < (4 : ℝ) ^ (-(b : ℤ)) ∨ ‖y‖ < (4 : ℝ) ^ (-(b : ℤ)) := by
        by_contra hboth; push Not at hboth
        exact hb_mem.2 ((hsmall_zero x hboth.1).trans (hsmall_zero y hboth.2).symm)
      have ha_large : (4 : ℝ) ^ (-(a : ℤ)) / 2 < ‖x‖ ∨ (4 : ℝ) ^ (-(a : ℤ)) / 2 < ‖y‖ := by
        by_contra hboth; push Not at hboth
        exact ha_mem.2 ((hlarge_one x hboth.1).trans (hlarge_one y hboth.2).symm)
      have ha_pos : (0 : ℝ) < (4 : ℝ) ^ (-(a : ℤ)) := zpow_pos (by norm_num) _
      have hgap : (4 : ℝ) ^ (-(b : ℤ)) ≤ (4 : ℝ) ^ (-(a : ℤ)) / 4 := by
        refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
          (by omega : -(b : ℤ) ≤ -(a : ℤ) - 1)).trans_eq ?_
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]
      have hterm_le : (ENNReal.ofReal |bumpTower n N (embedHyperplane n x) -
          bumpTower n N (embedHyperplane n y)|) ^ p /
            (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ≤
          pairBound n s p a b x y + pairBound n s p a b y x := by
        have hnum : (ENNReal.ofReal |bumpTower n N (embedHyperplane n x) -
            bumpTower n N (embedHyperplane n y)|) ^ p ≤
            ENNReal.ofReal (((b - a + 1 : ℕ) : ℝ) ^ p) :=
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hcard_le) hp.le).trans_eq
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le)
        rcases hb_small with hbx | hby
        · have hay : (4 : ℝ) ^ (-(a : ℤ)) / 2 < ‖y‖ := ha_large.resolve_left (by linarith)
          have hdist : ‖y‖ / 2 ≤ ‖x - y‖ := by
            have htri := norm_sub_norm_le y x; rw [norm_sub_rev] at htri; linarith
          refine le_trans ?_ le_self_add
          dsimp only [pairBound]
          rw [indicator_of_mem (mem_ball_zero_iff.mpr hbx),
            indicator_of_mem (show y ∈ (Metric.closedBall 0 ((4 : ℝ) ^ (-(a : ℤ)) / 2))ᶜ from
              by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith), ← div_eq_mul_inv]
          gcongr
        · have hax : (4 : ℝ) ^ (-(a : ℤ)) / 2 < ‖x‖ := ha_large.resolve_right (by linarith)
          have hdist : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
          refine le_trans ?_ le_add_self
          dsimp only [pairBound]
          rw [indicator_of_mem (mem_ball_zero_iff.mpr hby),
            indicator_of_mem (show x ∈ (Metric.closedBall 0 ((4 : ℝ) ^ (-(a : ℤ)) / 2))ᶜ from
              by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith), ← div_eq_mul_inv]
          gcongr
      have hle_b : pairBound n s p a b x y + pairBound n s p a b y x ≤
          ∑ b' ∈ Finset.range N,
            if a + 2 ≤ b' then pairBound n s p a b' x y + pairBound n s p a b' y x else 0 := by
        have h := Finset.single_le_sum (f := fun b' ↦
          if a + 2 ≤ b' then pairBound n s p a b' x y + pairBound n s p a b' y x else 0)
          (fun _ _ ↦ zero_le) (show b ∈ Finset.range N from hb_mem.1)
        simpa [hsep] using h
      have hle_ab : pairBound n s p a b x y + pairBound n s p a b y x ≤
          ∑ a' ∈ Finset.range N, ∑ b' ∈ Finset.range N,
            if a' + 2 ≤ b' then pairBound n s p a' b' x y + pairBound n s p a' b' y x else 0 :=
        hle_b.trans (Finset.single_le_sum (f := fun a' ↦ ∑ b' ∈ Finset.range N,
          if a' + 2 ≤ b' then pairBound n s p a' b' x y + pairBound n s p a' b' y x else 0)
          (fun _ _ ↦ zero_le) ha_mem.1)
      exact (hterm_le.trans hle_ab).trans le_add_self
  · have h0 : bumpTower n N (embedHyperplane n x) - bumpTower n N (embedHyperplane n y) = 0 := by
      dsimp only [bumpTower]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hEq : φ k x = φ k y := by
        by_contra hne; exact hS ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
      simpa [φ, sub_eq_zero] using hEq
    simp [h0, ENNReal.zero_rpow_of_pos hp]

private lemma exists_bumpTower_energy_uniform_linear_bound {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : ℝ, 1 ≤ p → p < (n : ℝ) / s → ∀ N : ℕ, 1 ≤ N →
      gagliardoEnergy n {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} s p
        (bumpTower n N) ≤ ENNReal.ofReal (C₁ * (N : ℝ)) := by
  have := nontrivial_euclideanSpace_fin hn
  set H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x (Fin.last n) = 0}
  set q : ℝ := (n : ℝ) / s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := div_pos hn_pos hs0
  set E_bd : ℝ≥0∞ := gagliardoEnergy n H₀ s 1 (stdBump n) + gagliardoEnergy n H₀ s q (stdBump n)
  have hE_bd_lt : E_bd < ⊤ := ENNReal.add_lt_top.mpr
    ⟨gagliardoEnergy_stdBump_lt_top hn hs0 hs1 one_pos,
     gagliardoEnergy_stdBump_lt_top hn hs0 hs1 hq_pos⟩
  set vol1 : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set I_far : ℝ≥0∞ := ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
    (ENNReal.ofReal ‖z‖) ^ (-((n : ℝ) + s))
  have hI_far_lt : I_far < ⊤ := lintegral_compl_ball_norm_rpow_lt_top hn (by linarith) one_pos
  have h4lt : ‖(4 : ℝ) ^ (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hs0)).trans_eq
      (Real.rpow_zero 4)
  have hgeom_sum : Summable fun d : ℕ ↦ ((d : ℝ) ^ (Nat.ceil q)) * ((4 : ℝ) ^ (-s)) ^ d :=
    summable_pow_mul_geometric_of_norm_lt_one (Nat.ceil q) h4lt
  set G : ℝ≥0∞ := ENNReal.ofReal (∑' d : ℕ, ((d : ℝ) ^ (Nat.ceil q)) * ((4 : ℝ) ^ (-s)) ^ d)
  set K_pair : ℝ≥0∞ :=
    (4 : ℝ≥0∞) ^ (n : ℝ) * (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) * vol1 * I_far * (2 : ℝ≥0∞) ^ q
  set C_tot : ℝ≥0∞ := (2 : ℝ≥0∞) ^ q * E_bd + 2 * K_pair * G + 1
  have hC_top : C_tot ≠ ⊤ := by
    have hEne : E_bd ≠ ⊤ := hE_bd_lt.ne
    have hvne : vol1 ≠ ⊤ := measure_ball_lt_top.ne
    have hIfne : I_far ≠ ⊤ := hI_far_lt.ne
    dsimp only [C_tot, K_pair, G]; finiteness
  refine ⟨C_tot.toReal, ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one le_add_self).ne' hC_top,
    fun p hp1 hpq N _ ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hsp : s * p ≤ (n : ℝ) := by linarith [(lt_div_iff₀ hs0).mp hpq]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC_top,
    ENNReal.ofReal_natCast, gagliardoEnergy_hyperplane_eq_volume]
  have hE_scale (k : ℕ) :
      gagliardoEnergy n H₀ s p (fun x ↦ (stdBump n) (((4 : ℝ) ^ k) • x)) ≤ E_bd := by
    have h4 : (0 : ℝ) < ((4 : ℝ) ^ k)⁻¹ := by positivity
    have hsmul_H₀ : (((4 : ℝ) ^ k)⁻¹ : ℝ) • H₀ = H₀ := by
      ext y; simp only [Set.mem_smul_set, H₀, Set.mem_ofPred_eq]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; change _ * x (Fin.last n) = 0; rw [hx, mul_zero],
        fun hy ↦ ⟨((4 : ℝ) ^ k) • y, by change _ * y (Fin.last n) = 0; rw [hy, mul_zero],
          inv_smul_smul₀ (by positivity) y⟩⟩
    have h := gagliardoEnergy_smul (s := s) H₀ h4 zero_le_one hp_pos.le (stdBump n)
    simp only [hsmul_H₀, inv_inv, one_mul, ENNReal.ofReal_one, ENNReal.one_rpow] at h
    rw [h]
    have hle1 : (ENNReal.ofReal (((4 : ℝ) ^ k)⁻¹)) ^ ((n : ℝ) - s * p) ≤ 1 := by
      have hinv : ((4 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr hinv) (by linarith)
    calc _ ≤ 1 * gagliardoEnergy n H₀ s p (stdBump n) := by gcongr
      _ = gagliardoEnergy n H₀ s p (stdBump n) := one_mul _
      _ ≤ E_bd := gagliardoEnergy_hyperplane_le_add_endpoints hn hp1 hpq.le (stdBump n).continuous
  let μ2 : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := volume.prod volume
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    (stdBump n) (((4 : ℝ) ^ k) • embedHyperplane n x)
  have hφ_meas (k : ℕ) : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal |φ k z.1 - φ k z.2|) ^ p /
        (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p) := by
    have hcont : Continuous (φ k) :=
      (stdBump n).continuous.comp ((embedHyperplane n).continuous.const_smul ((4 : ℝ) ^ k))
    exact ((((hcont.comp continuous_fst).sub
      (hcont.comp continuous_snd)).abs.measurable.ennreal_ofReal).pow_const _).div
      (((continuous_fst.sub continuous_snd).norm.measurable.ennreal_ofReal).pow_const _)
  have hu_meas : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal |bumpTower n N (embedHyperplane n z.1) -
        bumpTower n N (embedHyperplane n z.2)|) ^ p /
        (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        bumpTower n N (embedHyperplane n x) :=
      (contDiff_bumpTower n N).continuous.comp (embedHyperplane n).continuous
    exact ((((hcont.comp continuous_fst).sub
      (hcont.comp continuous_snd)).abs.measurable.ennreal_ofReal).pow_const _).div
      (((continuous_fst.sub continuous_snd).norm.measurable.ennreal_ofReal).pow_const _)
  have hmeas_ab (a b : ℕ) :
      Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        if a + 2 ≤ b then pairBound n s p a b z.1 z.2 + pairBound n s p a b z.2 z.1 else 0) := by
    by_cases hab : a + 2 ≤ b
    · simp only [hab, ↓reduceIte]
      exact (measurable_pairBound n s p a b).add (measurable_pairBound_swap n s p a b)
    · simp only [hab, ↓reduceIte]; exact measurable_const
  have hmeas1 : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ≥0∞) ^ p * ∑ k ∈ Finset.range N,
        (ENNReal.ofReal |φ k z.1 - φ k z.2|) ^ p /
          (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hφ_meas k)
  rw [← lintegral_prod _ hu_meas.aemeasurable]
  have hterm1 : (∫⁻ z, (2 : ℝ≥0∞) ^ p * ∑ k ∈ Finset.range N,
        (ENNReal.ofReal |φ k z.1 - φ k z.2|) ^ p /
          (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p) ∂μ2) ≤
      (2 : ℝ≥0∞) ^ q * E_bd * (N : ℝ≥0∞) := by
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top),
      lintegral_finsetSum _ fun k _ ↦ hφ_meas k]
    have heach (k : ℕ) : (∫⁻ z, (ENNReal.ofReal |φ k z.1 - φ k z.2|) ^ p /
        (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p) ∂μ2) ≤ E_bd := by
      rw [lintegral_prod _ (hφ_meas k).aemeasurable,
        ← gagliardoEnergy_hyperplane_eq_volume n s p (fun x ↦ (stdBump n) (((4 : ℝ) ^ k) • x))]
      exact hE_scale k
    have h2le : (2 : ℝ≥0∞) ^ p ≤ (2 : ℝ≥0∞) ^ q :=
      ENNReal.rpow_le_rpow_of_exponent_le one_le_two hpq.le
    calc _ ≤ (2 : ℝ≥0∞) ^ q * ∑ _k ∈ Finset.range N, E_bd :=
            mul_le_mul' h2le (Finset.sum_le_sum fun k _ ↦ heach k)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hterm2 : (∫⁻ z, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (if a + 2 ≤ b then pairBound n s p a b z.1 z.2 + pairBound n s p a b z.2 z.1 else 0)
        ∂μ2) ≤ 2 * K_pair * G * (N : ℝ≥0∞) := by
    rw [lintegral_finsetSum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ hmeas_ab a b]
    have hinner (a : ℕ) : (∫⁻ z, ∑ b ∈ Finset.range N,
        (if a + 2 ≤ b then pairBound n s p a b z.1 z.2 + pairBound n s p a b z.2 z.1 else 0)
        ∂μ2) ≤ 2 * K_pair * G := by
      rw [lintegral_finsetSum _ fun b _ ↦ hmeas_ab a b]
      let f_d : ℕ → ℝ := fun d ↦ ((d : ℝ) ^ (Nat.ceil q)) * ((4 : ℝ) ^ (-s)) ^ d
      have hfd_nn (d : ℕ) : 0 ≤ f_d d := by dsimp only [f_d]; positivity
      have hterm_b (b : ℕ) : (∫⁻ z, (if a + 2 ≤ b then
            pairBound n s p a b z.1 z.2 + pairBound n s p a b z.2 z.1 else 0) ∂μ2) ≤
          if a + 2 ≤ b then (2 * K_pair) * ENNReal.ofReal (f_d (b - a)) else 0 := by
        split_ifs with hab
        · rw [lintegral_add_left (measurable_pairBound n s p a b)]
          have hswap : (∫⁻ z, pairBound n s p a b z.2 z.1 ∂μ2) =
              ∫⁻ z, pairBound n s p a b z.1 z.2 ∂μ2 :=
            lintegral_prod_swap (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              pairBound n s p a b z.1 z.2)
          rw [hswap, ← two_mul]
          calc 2 * ∫⁻ z, pairBound n s p a b z.1 z.2 ∂μ2
              ≤ 2 * ((4 : ℝ≥0∞) ^ (n : ℝ) * (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) * vol1 * I_far *
                  ENNReal.ofReal (f_d (b - a)) * (2 : ℝ≥0∞) ^ q) := by
                gcongr; exact lintegral_pairBound_le hn hs0 hp1 hsp hab
            _ = (2 * K_pair) * ENNReal.ofReal (f_d (b - a)) := by dsimp only [K_pair]; ring
        · simp
      refine (Finset.sum_le_sum fun b _ ↦ hterm_b b).trans ?_
      rw [show (∑ b ∈ Finset.range N, if a + 2 ≤ b then
            (2 * K_pair) * ENNReal.ofReal (f_d (b - a)) else 0) =
          (2 * K_pair) * ∑ b ∈ (Finset.range N).filter (fun b ↦ a + 2 ≤ b),
            ENNReal.ofReal (f_d (b - a)) by
        rw [← Finset.sum_filter, Finset.mul_sum]]
      gcongr
      have himg : ∑ b ∈ (Finset.range N).filter (fun b ↦ a + 2 ≤ b), ENNReal.ofReal (f_d (b - a)) =
          ∑ d ∈ ((Finset.range N).filter (fun b ↦ a + 2 ≤ b)).image (fun b ↦ b - a),
            ENNReal.ofReal (f_d d) :=
        (Finset.sum_image (f := fun d ↦ ENNReal.ofReal (f_d d)) (g := fun b ↦ b - a)
          fun b₁ hb₁ b₂ hb₂ hEq ↦ by
            dsimp only at hEq
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)).2
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)).2
            omega).symm
      rw [himg, ← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ hfd_nn d)]
      exact ENNReal.ofReal_le_ofReal (hgeom_sum.sum_le_tsum _ fun d _ ↦ hfd_nn d)
    calc _ ≤ ∑ _a ∈ Finset.range N, (2 * K_pair * G) := Finset.sum_le_sum fun a _ ↦ hinner a
      _ = 2 * K_pair * G * (N : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc _ ≤ ∫⁻ z, ((2 : ℝ≥0∞) ^ p * ∑ k ∈ Finset.range N,
            (ENNReal.ofReal |φ k z.1 - φ k z.2|) ^ p /
              (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p)) +
            ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
              (if a + 2 ≤ b then pairBound n s p a b z.1 z.2 + pairBound n s p a b z.2 z.1 else 0)
            ∂μ2 := lintegral_mono fun z ↦ bumpTower_pointwise_kernel_bound n N hs0 hp_pos z.1 z.2
    _ = (∫⁻ z, (2 : ℝ≥0∞) ^ p * ∑ k ∈ Finset.range N,
            (ENNReal.ofReal |φ k z.1 - φ k z.2|) ^ p /
              (ENNReal.ofReal ‖z.1 - z.2‖) ^ ((n : ℝ) + s * p) ∂μ2) +
        (∫⁻ z, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            (if a + 2 ≤ b then pairBound n s p a b z.1 z.2 + pairBound n s p a b z.2 z.1 else 0)
            ∂μ2) := lintegral_add_left hmeas1 _
    _ ≤ (2 : ℝ≥0∞) ^ q * E_bd * (N : ℝ≥0∞) + 2 * K_pair * G * (N : ℝ≥0∞) :=
          add_le_add hterm1 hterm2
    _ = ((2 : ℝ≥0∞) ^ q * E_bd + 2 * K_pair * G) * (N : ℝ≥0∞) := by ring
    _ ≤ C_tot * (N : ℝ≥0∞) := by gcongr; exact le_self_add

end BumpTower

/-! ### 4. Main counterexample theorem -/

section Counterexample

/-- **No `p`-independent fractional Sobolev constant exists on the half-space.**
For every `n ≥ 1` and `s ∈ (0, 1)`, on the reduced boundary of the upper half-space
`H := {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}`, there does not exist a constant
`C > 0` depending only on `n` and `s` such that
`eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p)) (μHE[n].restrict (∂* H))
  ≤ ENNReal.ofReal C * gagliardoSeminorm n (∂* H) s p u`
holds simultaneously for all `p ∈ [1, n / s)` and all `u ∈ C_0^∞`. -/
theorem not_exists_fractionalSobolev_const_independent_of_p {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ), 1 ≤ p → p < (n : ℝ) / s →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          ContDiff ℝ ∞ u → HasCompactSupport u →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p))
              (μHE[n].restrict (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
                {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)})) ≤
            ENNReal.ofReal C * gagliardoSeminorm n
              (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
                {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)})
              s p u := by
  rintro ⟨C, hC_pos, hC⟩
  simp_rw [reducedBoundary_upperHalfSpace n] at hC
  set q : ℝ := (n : ℝ) / s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_gt1 : 1 < q := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_lt_div hs0]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bumpTower_energy_uniform_linear_bound hn hs0 hs1
  let pSeq : ℕ → ℝ := fun m ↦ q - (q - 1) / ((m : ℝ) + 2)
  have hp_ge (m : ℕ) : 1 ≤ pSeq m := by
    dsimp only [pSeq]
    linarith [div_le_self (by linarith : 0 ≤ q - 1) (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)]
  have hp_lt (m : ℕ) : pSeq m < q := by
    dsimp only [pSeq]
    linarith [div_pos (by linarith : 0 < q - 1) (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  have hp_lim : Tendsto pSeq atTop (𝓝 q) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun m ↦ by dsimp only [Function.comp_def]; push_cast; ring
    have hzero : Tendsto (fun m : ℕ ↦ (q - 1) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h1.const_mul (q - 1)
    simpa using tendsto_const_nhds.sub hzero
  have hbound_N (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ≤ C * (C₁ * (N : ℝ)) ^ (s / (n : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set rN : ℝ := (4 : ℝ) ^ (-(N : ℤ))
    set V_N : ℝ≥0∞ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rN)
    have hVN_pos : 0 < V_N.toReal := ENNReal.toReal_pos
      (lt_of_lt_of_le (measure_ball_pos volume 0 (zpow_pos (by norm_num) _))
        (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
    have hlow (m : ℕ) :
        (N : ℝ) * V_N.toReal ^ (1 / Real.fractionalSobolevExp n s (pSeq m)) ≤
          C * (C₁ * (N : ℝ)) ^ (1 / pSeq m) := by
      have hp_pos : 0 < pSeq m := zero_lt_one.trans_le (hp_ge m)
      have hsp : s * pSeq m < (n : ℝ) := by linarith [(lt_div_iff₀ hs0).mp (hp_lt m)]
      set pStar := Real.fractionalSobolevExp n s (pSeq m)
      have hpStar_pos : 0 < pStar := Real.fractionalSobolevExp_pos hn hp_pos hsp
      have h1 : ENNReal.ofReal (N : ℝ) * V_N ^ (1 / pStar) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (C₁ * (N : ℝ))) ^ (1 / pSeq m) := by
        refine le_trans ?_ ((hC (pSeq m) (hp_ge m) (hp_lt m) (bumpTower n N)
          (contDiff_bumpTower n N) (hasCompactSupport_bumpTower n N)).trans ?_)
        · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
              ENNReal.ofReal_ne_top (contDiff_bumpTower n N).continuous.aestronglyMeasurable,
            ENNReal.toReal_ofReal hpStar_pos.le, restrict_hyperplane_eq_map_volume,
            (embedHyperplane n).isometry.isClosedEmbedding.measurableEmbedding.lintegral_map]
          have hset : (ENNReal.ofReal (N : ℝ)) ^ pStar * V_N ≤
              ∫⁻ x : EuclideanSpace ℝ (Fin n),
                ‖bumpTower n N (embedHyperplane n x)‖ₑ ^ pStar := by
            calc _ = ∫⁻ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rN,
                    (ENNReal.ofReal (N : ℝ)) ^ pStar := (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rN,
                    ‖bumpTower n N (embedHyperplane n x)‖ₑ ^ pStar :=
                  lintegral_mono_ae ((ae_restrict_mem isClosed_closedBall.measurableSet).mono
                    fun x hx ↦ by
                      have hx' : ‖embedHyperplane n x‖ ≤ rN := by
                        rw [(embedHyperplane n).norm_map]; exact mem_closedBall_zero_iff.mp hx
                      rw [bumpTower_eq_nat_on_ball n N hx',
                        Real.eNorm_eq_ofReal (Nat.cast_nonneg N)])
              _ ≤ _ := setLIntegral_le_lintegral _ _
          calc ENNReal.ofReal (N : ℝ) * V_N ^ (1 / pStar)
              = ((ENNReal.ofReal (N : ℝ)) ^ pStar * V_N) ^ (1 / pStar) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel hpStar_pos.ne', ENNReal.rpow_one]
            _ ≤ _ := ENNReal.rpow_le_rpow hset (by positivity)
        · rw [gagliardoSeminorm_def]
          gcongr; exact hC₁ (pSeq m) (hp_ge m) (hp_lt m) N hN
      have hVN_eq : ENNReal.ofReal V_N.toReal = V_N :=
        ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
      rw [← hVN_eq, ENNReal.ofReal_rpow_of_pos hVN_pos, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        ENNReal.ofReal_rpow_of_pos (mul_pos hC₁_pos hN_pos), ← ENNReal.ofReal_mul hC_pos.le] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hinv_pStar : Tendsto (fun m ↦ 1 / Real.fractionalSobolevExp n s (pSeq m)) atTop (𝓝 0) := by
      have heq : (fun m ↦ 1 / Real.fractionalSobolevExp n s (pSeq m)) =
          fun m ↦ 1 / pSeq m - s / (n : ℝ) := funext fun m ↦
        Real.one_div_fractionalSobolevExp hn.ne' (zero_lt_one.trans_le (hp_ge m)).ne'
      rw [heq]
      have hlim : Tendsto (fun m ↦ 1 / pSeq m - s / (n : ℝ)) atTop (𝓝 (1 / q - s / (n : ℝ))) :=
        (tendsto_const_nhds.div hp_lim hq_pos.ne').sub tendsto_const_nhds
      rwa [show 1 / q - s / (n : ℝ) = 0 by dsimp only [q]; field_simp [hs0.ne', hn_pos.ne']; ring]
        at hlim
    have hlhs : Tendsto (fun m ↦ (N : ℝ) *
        V_N.toReal ^ (1 / Real.fractionalSobolevExp n s (pSeq m))) atTop (𝓝 (N : ℝ)) := by
      have hV := Tendsto.rpow tendsto_const_nhds hinv_pStar (Or.inl hVN_pos.ne')
      rw [Real.rpow_zero] at hV; simpa [mul_one] using hV.const_mul (N : ℝ)
    have hrhs : Tendsto (fun m ↦ C * (C₁ * (N : ℝ)) ^ (1 / pSeq m)) atTop
        (𝓝 (C * (C₁ * (N : ℝ)) ^ (s / (n : ℝ)))) := by
      have h1q : 1 / q = s / (n : ℝ) := by dsimp only [q]; rw [one_div_div]
      have hdiv : Tendsto (fun m ↦ 1 / pSeq m) atTop (𝓝 (1 / q)) :=
        tendsto_const_nhds.div hp_lim hq_pos.ne'
      have hpow : Tendsto (fun m ↦ (C₁ * (N : ℝ)) ^ (1 / pSeq m)) atTop
          (𝓝 ((C₁ * (N : ℝ)) ^ (1 / q))) :=
        Tendsto.rpow tendsto_const_nhds hdiv (Or.inl (mul_pos hC₁_pos hN_pos).ne')
      rw [h1q] at hpow; exact hpow.const_mul C
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hlow)
  have h1α_pos : 0 < 1 - s / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact sub_pos.mpr ((div_lt_one hn_pos).mpr (by linarith))
  set M₀ : ℝ := C * C₁ ^ (s / (n : ℝ))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M₀ + 1) ^ ((1 - s / (n : ℝ))⁻¹))
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_gt : M₀ + 1 < (N : ℝ) ^ (1 - s / (n : ℝ)) := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1))) h1α_pos
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one] at h1
  have hN_le := hbound_N N (le_max_right _ _)
  rw [Real.mul_rpow hC₁_pos.le hN_pos.le, ← mul_assoc] at hN_le
  have hcontra : (N : ℝ) ^ (1 - s / (n : ℝ)) ≤ M₀ := by
    have hsplit : (N : ℝ) ^ (1 - s / (n : ℝ)) * (N : ℝ) ^ (s / (n : ℝ)) ≤
        M₀ * (N : ℝ) ^ (s / (n : ℝ)) := by
      rwa [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    exact le_of_mul_le_mul_right hsplit (Real.rpow_pos_of_pos hN_pos _)
  linarith

end Counterexample

end Papers.arxiv_2406_04618

end
