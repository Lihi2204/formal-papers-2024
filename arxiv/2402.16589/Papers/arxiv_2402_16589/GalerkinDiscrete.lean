module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2402_16589.WeakGalerkin

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Analytical Weak Eigenmodes and Conforming Galerkin Matrix Discretization

Section 2.5 (lines 605–647) of T. Apel and P. Zilk (`arXiv:2402.16589`): `H¹(Ω)` lifting
`sectorWeakEigenmode` (`1 ≤ m`) into `sectorV0 ω`, weak eigenpair verification
`\label{eq: weak formulation}`, sorted pairwise-orthogonal infinite weak eigenpair sequence
`sectorSortedWeakEigenmode`, discrete eigenpairs `\label{eq: discrete weak formulation}`,
stiffness/mass matrices `\label{eq: matrix eigenvalue problem}`, Cholesky spectral basis, and
unconditional non-degenerate `l`-dimensional (`l ≥ 2`) discrete Galerkin witnesses.

## Main declarations

* `Papers.«arxiv-2402.16589».sectorWeakEigenmode`,
  `Papers.«arxiv-2402.16589».isWeakSectorEigenpair_sectorWeakEigenmode`,
  `Papers.«arxiv-2402.16589».orthogonal_sectorWeakEigenmode`: `H¹(Ω)` analytical weak eigenmodes
  and pairwise `m`- and `a`-orthogonality across all `(k₁, m₁) ≠ (k₂, m₂)`.
* `Papers.«arxiv-2402.16589».sectorSortedWeakEigenmode`,
  `Papers.«arxiv-2402.16589».weakSectorEigenpair_sortedSequence`,
  `Papers.«arxiv-2402.16589».linearIndependent_sectorSortedWeakEigenmode`: sorted infinite sequence
  of pairwise-orthogonal weak eigenpairs (`0 < λ₁ ≤ λ₂ ≤ ⋯ ↗ ∞`).
* `Papers.«arxiv-2402.16589».discreteStiffnessMatrix`,
  `Papers.«arxiv-2402.16589».discreteMassMatrix`,
  `Papers.«arxiv-2402.16589».discreteGalerkinEigenvalue`,
  `Papers.«arxiv-2402.16589».discreteGalerkinEigenmode`,
  `Papers.«arxiv-2402.16589».exists_discreteSectorGalerkin_witness`,
  `Papers.«arxiv-2402.16589».exists_discreteSectorGalerkin_two_witness`: conforming Galerkin
  matrix eigenvalue problem and unconditional non-degenerate finite-dimensional witnesses.

## Source correspondence
`2024_ApelZilk_CAMWA_preprint.tex`: Section 2.5 (lines 605–647).

## Formalization notes
None.
-/

public section
noncomputable section
open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Gradient Laplacian Matrix NNReal Topology

namespace Papers.arxiv_2402_16589

open TauCeti (W1p)
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev smT := Real.smoothTransition
private lemma smT_nn (x : ℝ) : 0 ≤ smT x := Real.smoothTransition.nonneg x
private lemma smT_le (x : ℝ) : smT x ≤ 1 := Real.smoothTransition.le_one x
private lemma smT_hd (t : ℝ) : HasDerivAt smT (deriv smT t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt

/-! ### Sobolev `H¹` lifting and membership in `V₀` for analytical eigenmodes -/
private lemma half_le_sectorOrder {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) {k : ℕ} (hk : k ≠ 0) :
    1 / 2 ≤ sectorOrder ω k := by
  rw [sectorOrder_apply, le_div_iff₀ hω.1]
  nlinarith [hω.2, (Nat.one_le_cast (α := ℝ)).mpr (Nat.pos_of_ne_zero hk), Real.pi_pos]
private lemma exists_abs_grad_le {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : ∃ C > 0, ∀ x ∈ sectorDomain ω, |sectorEigenfunction ω k m x| ≤ C ∧
      ‖∇ (sectorEigenfunction ω k m) x‖ ≤ C * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hu⟩ := exists_abs_sectorEigenfunction_le hω.1 k hm; by_cases hk : k = 0
  · subst hk; obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R2) 1).exists_bound_of_continuousOn
      ((Real.contDiff_unitDiskBesselCosMode 0 (sectorEigenfreq ω 0 m)).continuous_gradient
        (by simp)).norm.continuousOn
    refine ⟨max C₀ B, lt_max_of_lt_left hC₀, fun x hx ↦ ?_⟩
    have hx' := mem_sectorDomain_iff.mp hx; have hr := norm_pos_of_mem_sectorSlitPlane hx'.1
    have hBx : ‖∇ (sectorEigenfunction ω 0 m) x‖ ≤ B := by
      rw [funext (sectorEigenfunction_eq_unitDiskBesselCosMode (n := 0) (by simp) m)]
      simpa using hB x (mem_closedBall_zero_iff.mpr hx'.2.1.le)
    exact ⟨(hu x hx).trans_eq (by simp) |>.trans (le_max_left _ _), hBx.trans ((le_max_right
      C₀ B).trans (le_mul_of_one_le_right (lt_max_of_lt_left hC₀).le ((Real.rpow_zero ‖x‖
      ).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr hx'.2.1.le (by norm_num)))))⟩
  · obtain ⟨C₁, _, hg⟩ := exists_norm_gradient_sectorEigenfunction_le hω.1.le k m
    refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, fun x hx ↦ ?_⟩
    have hx' := mem_sectorDomain_iff.mp hx; have hr := norm_pos_of_mem_sectorSlitPlane hx'.1
    exact ⟨(hu x hx).trans ((mul_le_of_le_one_right hC₀.le (Real.rpow_le_one (norm_nonneg x)
      hx'.2.1.le (sectorOrder_nonneg hω.1.le k))).trans (le_max_left C₀ C₁)), (hg x hx).trans
      (mul_le_mul (le_max_right C₀ C₁) (Real.rpow_le_rpow_of_exponent_ge hr hx'.2.1.le
        (by linarith [half_le_sectorOrder hω hk])) (by positivity) (le_max_of_le_left hC₀.le))⟩
private lemma int_norm_rpow {s : ℝ} (hs : -2 < s) (ω : ℝ) :
    IntegrableOn (fun x : R2 ↦ ‖x‖ ^ s) (sectorDomain ω) := (TauCeti.integrableOn_norm_rpow_ball
  (E := R2) (mu := volume) (s := s) (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  (R := 1)).mono_set (sectorDomain_def ω ▸ sectorDomainRadius_subset_ball 1 ω)
private lemma memLp_eig {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MemLp (sectorEigenfunction ω k m) 2 (volume.restrict (sectorDomain ω : Set _)) ∧
      MemLp (∇ (sectorEigenfunction ω k m)) 2 (volume.restrict (sectorDomain ω : Set _)) := by
  let μ := volume.restrict (sectorDomain ω : Set R2); obtain ⟨C, _, hbd⟩ := exists_abs_grad_le hω k
    hm; have hmΩ := (sectorDomain ω).isOpen.measurableSet
  have hcd := contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m
  have hgm : AEStronglyMeasurable (∇ (sectorEigenfunction ω k m)) μ :=
    ContinuousOn.aestronglyMeasurable (fun x hx ↦ ((hcd.contDiffAt ((sectorDomain
      ω).isOpen.mem_nhds hx)).gradient_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
      hmΩ
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using volume_sectorDomain_lt_top ω⟩
  refine ⟨MemLp.of_bound (hcd.continuousOn.aestronglyMeasurable hmΩ) C ((ae_restrict_iff' hmΩ).mpr
    <| Eventually.of_forall fun x hx ↦ Real.norm_eq_abs _ ▸ (hbd x hx).1),
    (memLp_two_iff_integrable_sq_norm hgm).mpr <| Integrable.mono'
    ((int_norm_rpow (s := -1) (by norm_num) ω).const_mul (C ^ 2)) (hgm.norm.pow 2)
    ((ae_restrict_iff' hmΩ).mpr <| Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), show C ^ 2 * ‖x‖ ^ (-1 : ℝ) = (C * ‖x‖ ^
        (-(1 / 2 : ℝ))) ^ 2 by rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul (norm_nonneg x)]; norm_num]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx).2 2)⟩
/-- Existence of a `SectorH1 ω` representative for `sectorEigenfunction ω k m`. -/
theorem exists_sectorWeakEigenmode {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : ∃ U : SectorH1 ω,
      (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (sectorDomain ω)]
        sectorEigenfunction ω k m ∧
      (TauCeti.W1p.gradient U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (sectorDomain ω)] ∇ (sectorEigenfunction ω k m) :=
  let ⟨hv, hg⟩ := memLp_eig hω k hm; W1p.exists_value_gradient_ae_eq_of_contDiffOn
    ((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m).of_le
      (WithTop.coe_le_coe.mpr le_top)) hv hg
/-- Sobolev `H¹(Ω)` lifting of the analytical eigenfunction `sectorEigenfunction ω k m`. -/
def sectorWeakEigenmode (ω : ℝ) (k m : ℕ) : SectorH1 ω := if h : ω ∈ Ioc 0 (2 * Real.pi) ∧ 1 ≤ m
  then Classical.choose (exists_sectorWeakEigenmode h.1 k h.2) else 0
/-- Explicit unfolding of `sectorWeakEigenmode`. -/
theorem sectorWeakEigenmode_def (ω : ℝ) (k m : ℕ) : sectorWeakEigenmode ω k m =
    if h : ω ∈ Ioc 0 (2 * Real.pi) ∧ 1 ≤ m then
      Classical.choose (exists_sectorWeakEigenmode h.1 k h.2) else 0 := by rfl
/-- A.e. agreement of `W1p.value (sectorWeakEigenmode ω k m)` with `sectorEigenfunction ω k m`. -/
theorem value_sectorWeakEigenmode_ae {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : (TauCeti.W1p.value (sectorWeakEigenmode ω k m) : _ → ℝ)
      =ᵐ[volume.restrict (sectorDomain ω)] sectorEigenfunction ω k m := by
  rw [sectorWeakEigenmode_def, dite_eq_left ⟨hω, hm⟩]
  exact (Classical.choose_spec (exists_sectorWeakEigenmode hω k hm)).1
/-- A.e. agreement of `W1p.gradient (sectorWeakEigenmode ω k m)` with `∇ u_{ν_k, m}`. -/
theorem gradient_sectorWeakEigenmode_ae {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : (TauCeti.W1p.gradient (sectorWeakEigenmode ω k m) : _ → _)
      =ᵐ[volume.restrict (sectorDomain ω)] ∇ (sectorEigenfunction ω k m) := by
  rw [sectorWeakEigenmode_def, dite_eq_left ⟨hω, hm⟩]
  exact (Classical.choose_spec (exists_sectorWeakEigenmode hω k hm)).2
/-- Non-vanishing of `sectorWeakEigenmode ω k m` in `SectorH1 ω` for `ω ∈ (0, 2π]` and `1 ≤ m`. -/
theorem sectorWeakEigenmode_ne_zero {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : sectorWeakEigenmode ω k m ≠ 0 := by
  intro h0; let u := sectorEigenfunction ω k m
  have hae0 : u =ᵐ[volume.restrict (sectorDomain ω : Set _)] 0 := (value_sectorWeakEigenmode_ae
    hω k hm).symm.trans <| by rw [h0, ← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  let φ := ω / (4 * ((k : ℝ) + 1)); have hφ_pos : 0 < φ := div_pos hω.1 (by positivity)
  have hφ_lt : φ < ω :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hω.1, k.cast_nonneg (α := ℝ)])
  have hφ_ioo : φ ∈ Ioo 0 (2 * Real.pi) := ⟨hφ_pos, hφ_lt.trans_le hω.2⟩
  have hcos : 0 < Real.cos (sectorOrder ω k * φ) := Real.cos_pos_of_mem_Ioo ⟨by
    nlinarith [mul_nonneg (sectorOrder_nonneg hω.1.le k) hφ_pos.le, Real.pi_pos], by
    rw [sectorOrder_apply, show ((k : ℝ) * Real.pi / ω) * (ω / (4 * ((k : ℝ) + 1))) =
      ((k : ℝ) / ((k : ℝ) + 1)) * (Real.pi / 4) by field_simp [hω.1.ne']]
    nlinarith [(div_lt_one (by positivity)).mpr (lt_add_one (k : ℝ)), Real.pi_pos]⟩
  have hL := mul_pos (div_pos (Real.rpow_pos_of_pos (half_pos (sectorEigenfreq_pos hω.1.le k hm))
    (sectorOrder ω k)) (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos
    (sectorOrder_nonneg hω.1.le k) one_pos))) hcos
  obtain ⟨r, hq, hr0, hr1⟩ := (((tendsto_sectorEigenfunctionPolar_div_rpow hω.1.le k m
    φ).eventually (lt_mem_nhds hL)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k
    m).continuousOn.isOpen_inter_preimage (sectorDomain ω).isOpen isOpen_ne).measure_pos volume
    ⟨polarPoint r φ, mem_sectorDomain_iff.mpr ⟨polarPoint_mem_sectorSlitPlane hr0 hφ_ioo,
      by rwa [norm_polarPoint_of_nonneg hr0.le], by rwa [sectorAngle_polarPoint hr0 hφ_ioo]⟩, by
      change sectorEigenfunction ω k m (polarPoint r φ) ≠ 0
      rw [sectorEigenfunction_polarPoint hr0 hφ_ioo]; exact (div_ne_zero_iff.mp hq.ne').1⟩
    |>.ne' <| measure_mono_null (t := {y | ¬(y ∈ (sectorDomain ω : Set _) → u y = 0)})
    (fun _ hy h0 ↦ hy.2 (h0 hy.1))
    (ae_iff.mp ((ae_restrict_iff' (sectorDomain ω).isOpen.measurableSet).mp hae0))
private lemma lip_radialExt {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun r ↦ if r < 1 then radialEigenmode ω k m r else 0) (Icc a b) := by
  let R := radialEigenmode ω k m; have hsub : Icc (min a 1) (max b 1) ⊆ Ioi (0 : ℝ) :=
    fun _ r ↦ (lt_min ha zero_lt_one).trans_le r.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (((((((Real.contDiffOn_besselJ
    _).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp (s := Ioi 0)
    (contDiffOn_const.mul contDiffOn_id) fun _ hr ↦ mul_pos (sectorEigenfreq_pos hω.1.le k hm)
    hr).congr fun _ _ ↦ radialEigenmode_apply ω k m _ : ContDiffOn ℝ 2 R (Ioi 0)
    ).continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn (by norm_num)).congr (fun _ (hr : 0 < _) ↦
    (derivWithin_of_isOpen isOpen_Ioi hr).symm)).mono hsub)
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK 1 ⟨min_le_right _ _, le_max_right _ _⟩)
  refine ⟨⟨K, hK_nn⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_⟩
  have hmem {u : ℝ} (hu : u ∈ Icc a b) : min u 1 ∈ Icc (min a 1) (max b 1) :=
    ⟨min_le_min_right 1 hu.1, (min_le_left u 1).trans (hu.2.trans (le_max_left b 1))⟩
  have heq (u : ℝ) : (if u < 1 then R u else 0) = R (min u 1) := by
    split_ifs with hu; exacts [by rw [min_eq_left hu.le],
      by dsimp only [R]; rw [min_eq_right (not_lt.mp hu), radialEigenmode_one hω.1.le k hm]]
  rw [Real.dist_eq, heq s, heq t, ← Real.norm_eq_abs]
  exact ((convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (fun r hr ↦
    (hasDerivAt_radialEigenmode hω.1.le k hm (hsub hr)).differentiableAt) hK (hmem ht)
    (hmem hs)).trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (LipschitzWith.id.min_const 1).dist_le_mul s t) hK_nn)
/-- Every analytical eigenfunction `sectorWeakEigenmode ω k m` (`ω ∈ (0, 2π]`, `1 ≤ m`) belongs
to the mixed Dirichlet–Neumann subspace `sectorV0 ω`. -/
theorem sectorWeakEigenmode_mem_sectorV0 {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) : sectorWeakEigenmode ω k m ∈ sectorV0 ω := by
  let Ω : Set R2 := sectorDomain ω; let Ωext : Set R2 := extendedSectorDomain ω
  let u := sectorEigenfunction ω k m; let Re r := if r < 1 then radialEigenmode ω k m r else 0
  let f₁ (x : R2) := Re ‖x‖; let f₂ (x : R2) := angularEigenmode ω k (sectorAngle x)
  let ue x := f₁ x * f₂ x
  have hind (x : R2) (hxD : x ∈ Ωext) : ue x = Ω.indicator u x := by
    have hxD' := mem_extendedSectorDomain_iff.mp hxD; by_cases h1 : ‖x‖ < 1
    · rw [Set.indicator_of_mem (mem_sectorDomain_iff.mpr ⟨hxD'.1, h1, hxD'.2.2⟩)]
      simp [u, ue, f₁, f₂, Re, h1, sectorEigenfunction_apply]
    · rw [Set.indicator_of_notMem fun h ↦ h1 (mem_sectorDomain_iff.mp h).2.1]
      simp [ue, f₁, Re, h1]
  have hlip : LocallyLipschitzOn Ωext ue := fun x hx ↦ by
    have hx_pos := norm_pos_of_mem_sectorSlitPlane (mem_extendedSectorDomain_iff.mp hx).1
    obtain ⟨K₁, hK₁⟩ := lip_radialExt hω k hm (half_pos hx_pos) (b := ‖x‖ + 1)
    let r₀ := min (‖x‖ / 2) 1; have hr₀ : 0 < r₀ := lt_min (half_pos hx_pos) zero_lt_one
    obtain ⟨K₂, t₂, ht₂, hK₂⟩ := (((contDiff_angularEigenmode ω k).contDiffAt).comp x
      (contDiffAt_sectorAngle (mem_extendedSectorDomain_iff.mp hx).1)).exists_lipschitzOnWith
    let M₁ : ℝ≥0 := ⟨|f₁ x|, abs_nonneg _⟩ + K₁
    refine ⟨K₁ + M₁ * K₂, ball x r₀ ∩ t₂, nhdsWithin_le_nhds (inter_mem (ball_mem_nhds x hr₀) ht₂),
      lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
    have hbd {w} (hw : w ∈ ball x r₀) : ‖w‖ ∈ Icc (‖x‖ / 2) (‖x‖ + 1) :=
      have := mem_ball_iff_norm.mp hw
      ⟨by linarith [norm_sub_norm_le x w, norm_sub_rev x w, min_le_left (‖x‖ / 2) 1],
        by linarith [norm_sub_norm_le w x, min_le_right (‖x‖ / 2) 1]⟩
    have hd1 {a b} (ha : a ∈ ball x r₀) (hb : b ∈ ball x r₀) : |f₁ a - f₁ b| ≤ K₁ * dist a b :=
      (Real.dist_eq _ _ ▸ lipschitzOnWith_iff_dist_le_mul.mp hK₁ _ (hbd ha) _ (hbd hb)).trans <|
        mul_le_mul_of_nonneg_left
          (Real.dist_eq _ _ ▸ dist_eq_norm a b ▸ abs_norm_sub_norm_le a b) K₁.2
    have hf1z : |f₁ z| ≤ M₁ := by
      have h1 := (hd1 hz.1 (mem_ball_self hr₀)).trans <|
        mul_le_mul_of_nonneg_left ((mem_ball.mp hz.1).le.trans (min_le_right _ _)) K₁.2
      have h2 := abs_add_le (f₁ x) (f₁ z - f₁ x); rw [add_sub_cancel] at h2
      have hM1 : (M₁ : ℝ) = |f₁ x| + K₁ := rfl; linarith only [h1, h2, hM1]
    calc dist (ue y) (ue z) = |(f₁ y - f₁ z) * f₂ y + f₁ z * (f₂ y - f₂ z)| := by
          rw [Real.dist_eq]; dsimp only [ue]; ring_nf
      _ ≤ |f₁ y - f₁ z| * |f₂ y| + |f₁ z| * |f₂ y - f₂ z| := by
          simpa only [abs_mul] using abs_add_le ((f₁ y - f₁ z) * f₂ y) (f₁ z * (f₂ y - f₂ z))
      _ ≤ (K₁ * dist y z) * 1 + M₁ * (K₂ * dist y z) := add_le_add (mul_le_mul (hd1 hy.1 hz.1)
          (by simp [f₂, angularEigenmode_apply, Real.abs_cos_le_one]) (abs_nonneg _)
          (by positivity)) (mul_le_mul hf1z (Real.dist_eq _ _ ▸ lipschitzOnWith_iff_dist_le_mul.mp
          hK₂ _ hy.2 _ hz.2) (abs_nonneg _) (by positivity))
      _ = ↑(K₁ + M₁ * K₂) * dist y z := by push_cast; ring
  let De : R2 → R2 →L[ℝ] ℝ := Ω.indicator (fun x ↦ innerSL ℝ (∇ u x))
  have hsub := sectorDomain_le_extendedSectorDomain ω
  have hfd : ∀ᵐ x ∂volume, x ∈ Ωext → HasFDerivAt ue (De x) x := by
    filter_upwards [compl_mem_ae_iff.mpr (volume.addHaar_sphere (0 : R2) 1)] with x hxS hxD
    rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hxS; rcases lt_or_gt_of_ne hxS with hlt | hgt
    · have hxΩ : x ∈ Ω := mem_sectorDomain_iff.mpr ⟨(mem_extendedSectorDomain_iff.mp hxD).1,
        hlt, (mem_extendedSectorDomain_iff.mp hxD).2.2⟩
      refine ((((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m).contDiffAt
        ((sectorDomain ω).isOpen.mem_nhds hxΩ)).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (by ext w; simp [De, hxΩ, inner_gradient_left, u])).congr_of_eventuallyEq <|
        eventually_nhds_iff.mpr ⟨Ω, fun y hy ↦ by rw [hind y (hsub hy), Set.indicator_of_mem hy],
          (sectorDomain ω).isOpen, hxΩ⟩
    · rw [show De x = 0 by simp [De, show x ∉ Ω from fun h ↦ hgt.not_gt
        (mem_sectorDomain_iff.mp h).2.1]]; exact (hasFDerivAt_const 0 x).congr_of_eventuallyEq <|
        by filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
           simp [ue, f₁, Re, hy.not_gt]
  have hmΩ := (sectorDomain ω).isOpen.measurableSet; have hme := memLp_eig hω k hm
  have hres_m : (volume.restrict Ωext).restrict Ω = volume.restrict Ω := by
    rw [Measure.restrict_restrict hmΩ, inter_eq_self_of_subset_left hsub]
  obtain ⟨W, hWv, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (MemLp.ae_eq
    ((ae_restrict_iff' (extendedSectorDomain ω).isOpen.measurableSet).mpr <| Eventually.of_forall
      fun x hx ↦ (hind x hx).symm) ((memLp_indicator_iff_restrict hmΩ.nullMeasurableSet).mpr
      (hres_m ▸ hme.1))) ((memLp_indicator_iff_restrict hmΩ.nullMeasurableSet).mpr
      (hres_m ▸ (innerSL ℝ).comp_memLp' hme.2)) (hlip.hasWeakFDerivOn hfd)
  rw [mem_sectorV0_iff]; refine ⟨W, W1p.ext_value (Lp.ext ?_), ?_⟩
  · filter_upwards [W1p.value_restrictL_ae hsub W, ae_restrict_of_ae_restrict_of_subset hsub hWv,
      value_sectorWeakEigenmode_ae hω k hm, (ae_restrict_iff' hmΩ).mpr (Eventually.of_forall
      fun x hx ↦ (hind x (hsub hx)).trans (Set.indicator_of_mem hx u))] with x h1 h2 h3 h4
      using by dsimp only [u] at h4; rw [h1, h2, h4, ← h3]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hWv, (ae_restrict_iff'
      ((extendedSectorDomain ω).isOpen.measurableSet.diff hmΩ)).mpr (Eventually.of_forall fun x
        ⟨hxD, hxΩ⟩ ↦ (hind x hxD).trans (Set.indicator_of_notMem hxΩ u))] with x h1 h2 using
      h1.trans h2

/-! ### Weak formulation verification `\label{eq: weak formulation}` -/
private lemma norm_fd_ang_le {x : R2} (hx : x ∈ sectorSlitPlane) :
    ‖fderiv ℝ sectorAngle x‖ ≤ ‖x‖⁻¹ := by
  let z := -(toComplexEquiv x); have hz := mem_sectorSlitPlane_iff_neg_mem_slitPlane.mp hx
  let L : R2 →L[ℝ] ℂ := -toComplexEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt sectorAngle _ x := ((((hasDerivAt_id z).hasFDerivAt_arg hz).comp x
    L.hasFDerivAt).add_const Real.pi).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    rw [sectorAngle_apply]; simp [L])
  rw [hcomp.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Real.norm_eq_abs, one_div]
  exact (Complex.abs_im_le_norm (L v * z⁻¹)).trans_eq (by
    dsimp only [z]; rw [norm_mul, norm_inv, show ‖L v‖ = ‖v‖ from (norm_neg _).trans
      (norm_toComplexEquiv v), norm_neg, norm_toComplexEquiv, mul_comm])
private lemma abs_fd_ang_grad_le {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {x : R2} (hx : x ∈ sectorDomain ω) :
    |fderiv ℝ sectorAngle x (∇ (sectorEigenfunction ω k m) x)| ≤ |radialEigenmode ω k m ‖x‖| *
      (sectorOrder ω k * |Real.sin (sectorOrder ω k * sectorAngle x)|) * ‖x‖ ^ (-2 : ℝ) := by
  have hx' := mem_sectorDomain_iff.mp hx; have hx0 := ne_zero_of_mem_sectorSlitPlane hx'.1
  have hrad := (hasDerivAt_radialEigenmode hω.1.le k hm
    (norm_pos_of_mem_sectorSlitPlane hx'.1)).comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx0)
  have hang := (hasDerivAt_angularEigenmode ω k (sectorAngle x)).comp_hasFDerivAt x
    ((contDiffAt_sectorAngle hx'.1 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hnorm_zero : (‖x‖⁻¹ • innerSL ℝ x) (∇ sectorAngle x) = 0 := by
    rw [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm, inner_gradient_left,
      fderiv_sectorAngle_self hx'.1, mul_zero]
  have hang_sq : fderiv ℝ sectorAngle x (∇ sectorAngle x) ≤ ‖x‖ ^ (-2 : ℝ) := by
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq, TauCeti.norm_gradient_eq_norm_fderiv,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x),
      Real.rpow_natCast, ← inv_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fd_ang_le hx'.1) 2
  rw [← inner_gradient_left, real_inner_comm, inner_gradient_left, show sectorEigenfunction ω k m =
    (radialEigenmode ω k m ∘ norm) * (angularEigenmode ω k ∘ sectorAngle) from funext
      (sectorEigenfunction_apply ω k m), (hrad.mul hang).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hnorm_zero, mul_zero, add_zero,
    Function.comp_apply, abs_mul, abs_neg, abs_of_nonneg (sectorOrder_nonneg hω.1.le k),
    abs_of_nonneg (real_inner_self_nonneg.trans_eq (inner_gradient_left (f := sectorAngle)))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hang_sq (mul_nonneg
    (sectorOrder_nonneg hω.1.le k) (abs_nonneg _))) (abs_nonneg _)).trans_eq (by ring)
private lemma smT_d1 {a b : ℝ} (hab : 2 * b < a) (hb : 0 < b) : deriv smT (a / b - 1) = 0 :=
  Real.smoothTransition.deriv_of_one_lt (by linarith [(lt_div_iff₀ hb).mpr hab])
private lemma deriv_inCut {δ r : ℝ} : deriv (sectorInnerCutoff δ) r = deriv smT (r / δ - 1) * δ⁻¹ :=
  ((smT_hd _).comp r (by simpa [div_eq_mul_inv] using
    ((hasDerivAt_id r).mul_const δ⁻¹).sub_const 1)).deriv
private lemma deriv_angCut {ω ε φ : ℝ} : deriv (sectorAngularCutoff ω ε) φ =
    deriv smT (φ / ε - 1) * ε⁻¹ * smT ((ω - φ) / ε - 1) +
    smT (φ / ε - 1) * (deriv smT ((ω - φ) / ε - 1) * (-ε⁻¹)) :=
  (((smT_hd _).comp φ (by simpa [div_eq_mul_inv] using
    ((hasDerivAt_id φ).mul_const ε⁻¹).sub_const 1)).mul ((smT_hd _).comp φ (by simpa
    [div_eq_mul_inv] using (((hasDerivAt_id φ).const_sub ω).mul_const ε⁻¹).sub_const 1))).deriv
private lemma abs_deriv_angCut_sin {ω ε φ M : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    (hM : ∀ τ, ‖deriv smT τ‖ ≤ M) (k : ℕ) (hφ : φ ∈ Ioo 0 ω) :
    |deriv (sectorAngularCutoff ω ε) φ * Real.sin (sectorOrder ω k * φ)| ≤
      4 * M * sectorOrder ω k := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0); have hν := sectorOrder_nonneg hω.le k
  have hs1 : |Real.sin (sectorOrder ω k * φ)| ≤ sectorOrder ω k * φ :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg hν hφ.1.le))
  have hs2 : |Real.sin (sectorOrder ω k * φ)| ≤ sectorOrder ω k * (ω - φ) := by
    rw [show sectorOrder ω k * φ = (k : ℝ) * Real.pi - sectorOrder ω k * (ω - φ) by
      rw [sectorOrder_apply]; field_simp [hω.ne']; ring]
    simp only [Real.sin_nat_mul_pi_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg hν (sub_nonneg.mpr hφ.2.le)))
  have hhalf {a b : ℝ} (hab : |Real.sin (sectorOrder ω k * φ)| ≤ sectorOrder ω k * a) :
      |deriv smT (a / ε - 1) * ε⁻¹ * smT b * Real.sin (sectorOrder ω k * φ)| ≤
        2 * M * sectorOrder ω k := by
    by_cases hgt : 1 < a / ε - 1
    · rw [Real.smoothTransition.deriv_of_one_lt hgt]; norm_num; positivity
    · have ha_le : a ≤ 2 * ε := by linarith [(div_le_iff₀ hε).mp (by linarith : a / ε ≤ 2)]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le), abs_of_nonneg (smT_nn _)]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ hM _)
        (by positivity)) (smT_le _) (smT_nn _) (by positivity)) (hab.trans
        (mul_le_mul_of_nonneg_left ha_le hν)) (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hε.ne'])
  have ht2 : |smT (φ / ε - 1) * (deriv smT ((ω - φ) / ε - 1) * (-ε⁻¹)) *
      Real.sin (sectorOrder ω k * φ)| ≤ 2 * M * sectorOrder ω k := by
    simpa [mul_assoc, mul_comm, mul_left_comm, abs_neg] using hhalf (b := φ / ε - 1) hs2
  rw [deriv_angCut, add_mul]; exact (abs_add_le _ _).trans <|
    (add_le_add (hhalf (b := (ω - φ) / ε - 1) hs1) ht2).trans_eq (by ring)
private lemma abs_radTerm_le {ω δ Cg M : ℝ} (hδ : 0 < δ) (hM : ∀ τ, ‖deriv smT τ‖ ≤ M)
    {F : R2 → R2} (hg_bd : ∀ x ∈ sectorDomain ω, ‖F x‖ ≤ Cg * ‖x‖ ^ (-(1 / 2 : ℝ))) {x : R2}
    (hx : x ∈ sectorDomain ω) : |deriv (sectorInnerCutoff δ) ‖x‖ * fderiv ℝ norm x (F x)| ≤
      (2 * M * Cg) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  have hx' := mem_sectorDomain_iff.mp hx; have hr := norm_pos_of_mem_sectorSlitPlane hx'.1
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdin : |deriv (sectorInnerCutoff δ) ‖x‖| ≤ 2 * M * ‖x‖⁻¹ := by
    rw [deriv_inCut, abs_mul, abs_of_pos (inv_pos.mpr hδ)]; by_cases hlt : ‖x‖ < δ
    · rw [Real.smoothTransition.deriv_of_neg (sub_neg.mpr ((div_lt_one hδ).mpr hlt)),
        abs_zero, zero_mul]; positivity
    · by_cases hgt : 2 * δ < ‖x‖
      · rw [smT_d1 hgt hδ, abs_zero, zero_mul]; positivity
      · have h1δ : δ⁻¹ ≤ 2 * ‖x‖⁻¹ := by
          rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hδ hr]; linarith [not_lt.mp hgt]
        exact (mul_le_mul (Real.norm_eq_abs _ ▸ hM _) h1δ (by positivity) hM_nn).trans_eq (by ring)
  have hfn : |fderiv ℝ norm x (F x)| ≤ Cg * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    rw [(TauCeti.hasFDerivAt_norm_of_ne (ne_zero_of_mem_sectorSlitPlane hx'.1)).fderiv,
      smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (F x)) (inv_nonneg.mpr hr.le)
      ).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul])).trans (hg_bd x hx)
  rw [abs_mul]; exact (mul_le_mul hdin hfn (abs_nonneg _) (by positivity)).trans_eq
    (by rw [show 2 * M * ‖x‖⁻¹ * (Cg * ‖x‖ ^ (-(1 / 2 : ℝ))) = 2 * M * Cg * (‖x‖⁻¹ * ‖x‖ ^
      (-(1 / 2 : ℝ))) by ring, ← Real.rpow_neg_one, ← Real.rpow_add hr]; norm_num)
private lemma exists_abs_angTerm_le {ω M : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    (hM : ∀ τ, ‖deriv smT τ‖ ≤ M) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) : ∃ C ≥ 0, ∀ ε > 0,
    ∀ x ∈ sectorDomain ω, |deriv (sectorAngularCutoff ω ε) (sectorAngle x) *
      fderiv ℝ sectorAngle x (∇ (sectorEigenfunction ω k m) x)| ≤ C * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0); by_cases hk : k = 0
  · subst hk; refine ⟨0, le_rfl, fun ε _ x hx ↦ ?_⟩; have h0 := abs_fd_ang_grad_le hω 0 hm hx
    simp only [sectorOrder_zero, zero_mul, Real.sin_zero, abs_zero, mul_zero, abs_nonpos_iff] at h0
    rw [abs_mul, h0, abs_zero, mul_zero]; positivity
  · let Crad := (sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) / Real.Gamma (sectorOrder ω k + 1)
    have hν_nn := sectorOrder_nonneg hω.1.le k; have hν_ge := half_le_sectorOrder hω hk
    have hμ_pos := sectorEigenfreq_pos hω.1.le k hm; have hCrad_pos : 0 < Crad :=
      div_pos (Real.rpow_pos_of_pos (half_pos hμ_pos) _) (Real.Gamma_pos_of_pos (by linarith))
    refine ⟨4 * M * (sectorOrder ω k) ^ 2 * Crad, by positivity, fun ε hε x hx ↦ ?_⟩
    have hx' := mem_sectorDomain_iff.mp hx; have hr := norm_pos_of_mem_sectorSlitPlane hx'.1
    have hrad_bd : |radialEigenmode ω k m ‖x‖| ≤ Crad * ‖x‖ ^ (1 / 2 : ℝ) := by
      rw [radialEigenmode_apply]
      refine (Real.abs_besselJ_le_div_Gamma (by linarith) (mul_pos hμ_pos hr)).trans ?_
      rw [show sectorEigenfreq ω k m * ‖x‖ / 2 = (sectorEigenfreq ω k m / 2) * ‖x‖ by ring,
        Real.mul_rpow (half_pos hμ_pos).le hr.le, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hx'.2.1.le hν_ge) hCrad_pos.le
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (abs_fd_ang_grad_le hω k hm hx)
      (abs_nonneg _)).trans ?_
    calc _ = |deriv (sectorAngularCutoff ω ε) (sectorAngle x) * Real.sin (sectorOrder ω k *
          sectorAngle x)| * (sectorOrder ω k * |radialEigenmode ω k m ‖x‖| * ‖x‖ ^ (-2 : ℝ)) :=
          by rw [abs_mul]; ring
      _ ≤ (4 * M * sectorOrder ω k) * (sectorOrder ω k * (Crad * ‖x‖ ^ (1 / 2 : ℝ)) *
          ‖x‖ ^ (-2 : ℝ)) := mul_le_mul (abs_deriv_angCut_sin hω.1 hε hM k
          ⟨(sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx'.1).1, hx'.2.2⟩) (mul_le_mul
          (mul_le_mul_of_nonneg_left hrad_bd hν_nn) le_rfl (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [show -(3 / 2 : ℝ) = 1 / 2 + -2 by norm_num, Real.rpow_add hr]; ring
private abbrev wδ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 8)
private abbrev wε (ω : ℝ) (n : ℕ) : ℝ := min (ω / 8) (wδ n)
private abbrev wCut (ω : ℝ) (n : ℕ) := sectorCutoff ω (wδ n) (wε ω n)
private lemma weak_eig_ev_one {ω : ℝ} (hω : 0 < ω) {x : R2} (hx : x ∈ sectorDomain ω) :
    ∀ᶠ n : ℕ in atTop, wCut ω n x = 1 ∧ deriv (sectorInnerCutoff (wδ n)) ‖x‖ = 0 ∧
      deriv (sectorAngularCutoff ω (wε ω n)) (sectorAngle x) = 0 := by
  have hx' := mem_sectorDomain_iff.mp hx; have hr := norm_pos_of_mem_sectorSlitPlane hx'.1
  have hφ := sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx'.1
  filter_upwards [(tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
    tendsto_const_nhds) : Tendsto wδ atTop (𝓝 0)).eventually (gt_mem_nhds (lt_min (half_pos hr)
    (lt_min (half_pos hφ.1) (half_pos (sub_pos.mpr hx'.2.2)))))] with n hn
  have hδp : 0 < wδ n := by positivity
  have hεp : 0 < wε ω n := lt_min (by linarith) hδp; have hε_le := min_le_right (ω / 8) (wδ n)
  simp only [lt_min_iff] at hn; rcases hn with ⟨h1, h2, h3⟩
  exact ⟨sectorCutoff_eq_one_of_bounds hδp hεp hx (by linarith) (by linarith) (by linarith),
    by rw [deriv_inCut, smT_d1 (by linarith) hδp, zero_mul],
    by rw [deriv_angCut, smT_d1 (by linarith) hεp, smT_d1 (by linarith) hεp]; ring⟩
private lemma weak_eig_tendsto_mul {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) {g : R2 → ℝ}
    (hgi : Integrable g (volume.restrict (sectorDomain ω))) : Tendsto (fun n ↦ ∫ x in
    sectorDomain ω, wCut ω n x * g x) atTop (𝓝 (∫ x in sectorDomain ω, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖) (fun n ↦ ((contDiff_sectorCutoff
    hω.2 (by positivity : 0 < wδ n) (lt_min (by linarith [hω.1])
      (by positivity))).continuous.aestronglyMeasurable.restrict).mul hgi.aestronglyMeasurable)
    hgi.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) ((ae_restrict_iff'
      (sectorDomain ω).isOpen.measurableSet).mpr <| Eventually.of_forall fun x hx ↦ by
      simpa only [one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).congr'
        ((weak_eig_ev_one hω.1 hx).mono fun _ hn ↦ hn.1.symm)).mul tendsto_const_nhds)
  have hψ := sectorCutoff_nonneg_le_one ω (wδ n) (wε ω n) x; rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hψ.1, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) hψ.2
private def weakRem (ω : ℝ) (k m n : ℕ) (v : SectorH1 ω) (x : R2) : ℝ :=
  (sectorAngularCutoff ω (wε ω n) (sectorAngle x) * (deriv (sectorInnerCutoff (wδ n)) ‖x‖ *
      fderiv ℝ norm x (∇ (sectorEigenfunction ω k m) x)) + sectorInnerCutoff (wδ n) ‖x‖ *
    (deriv (sectorAngularCutoff ω (wε ω n)) (sectorAngle x) * fderiv ℝ sectorAngle x
      (∇ (sectorEigenfunction ω k m) x))) * W1p.value v x
private lemma weak_eig_rem_lim {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {v : SectorH1 ω} (hv : v ∈ sectorV0 ω)
    (h23_int : ∀ n : ℕ, IntegrableOn (weakRem ω k m n v) (sectorDomain ω)) :
    Tendsto (fun n : ℕ ↦ ∫ x in sectorDomain ω, weakRem ω k m n v x) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨Cg, hCg, hg_bd⟩ := exists_abs_grad_le hω k hm
  obtain ⟨C₂, hC₂, hang_bd⟩ := exists_abs_angTerm_le hω hM k hm
  let Ω : Set R2 := sectorDomain ω; let vv : R2 → ℝ := W1p.value v
  let F := ∇ (sectorEigenfunction ω k m); have hmΩ := (sectorDomain ω).isOpen.measurableSet
  let Cdom := max (2 * M * Cg) C₂; have hCdom_nn : 0 ≤ Cdom := le_max_of_le_right hC₂
  have hint_hardy : IntegrableOn (fun x ↦ 2 * (Cdom *
      (‖x‖ ^ (-(3 / 2 : ℝ)) + ‖x‖ ^ (-(3 / 2 : ℝ)) * (vv x) ^ 2))) Ω := by
    have h2 := (setIntegral_rpow_value_sq_le_of_mem_sectorV0 hω (γ := 3 / 4) (by norm_num) hv).1
    rw [show (-2 : ℝ) * (3 / 4 : ℝ) = -(3 / 2 : ℝ) by norm_num] at h2
    exact (((int_norm_rpow (s := -(3 / 2 : ℝ)) (by norm_num) ω).add h2).const_mul Cdom).const_mul 2
  rw [← show (∫ _ in Ω, (0 : ℝ)) = 0 from integral_zero R2 ℝ]
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (h23_int n).aestronglyMeasurable)
    hint_hardy (fun n ↦ (ae_restrict_iff' hmΩ).mpr <| Eventually.of_forall fun x hx ↦ ?_)
    ((ae_restrict_iff' hmΩ).mpr <| Eventually.of_forall fun x hx ↦ tendsto_const_nhds.congr'
      ((weak_eig_ev_one hω.1 hx).mono fun n hn ↦ by dsimp [weakRem]; rw [hn.2.1, hn.2.2]; ring))
  rw [Real.norm_eq_abs, weakRem]; have hδp : 0 < wδ n := by positivity
  have hεp : 0 < wε ω n := lt_min (by linarith [hω.1]) hδp
  let T₁ := sectorAngularCutoff ω (wε ω n) (sectorAngle x) * (deriv (sectorInnerCutoff (wδ n)) ‖x‖
    * fderiv ℝ norm x (F x)); let T₂ := sectorInnerCutoff (wδ n) ‖x‖ *
    (deriv (sectorAngularCutoff ω (wε ω n)) (sectorAngle x) * fderiv ℝ sectorAngle x (F x))
  have h1 : |T₁| ≤ Cdom * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
    dsimp only [T₁]; rw [abs_mul, abs_of_nonneg (mul_nonneg (smT_nn _) (smT_nn _))]
    exact ((mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right (smT_nn _)
      (smT_le _)).trans (smT_le _))).trans <| abs_radTerm_le hδp hM (fun y hy ↦ (hg_bd y hy).2)
      hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : |T₂| ≤ Cdom * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
    dsimp only [T₂]; rw [abs_mul]; exact ((mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg
      (smT_nn _)).trans_le (smT_le _))).trans <| hang_bd _ hεp x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have h12 : |T₁ + T₂| ≤ 2 * Cdom * ‖x‖ ^ (-(3 / 2 : ℝ)) :=
    (abs_add_le T₁ T₂).trans (by linarith only [h1, h2])
  have hv1 : |vv x| ≤ 1 + (vv x) ^ 2 := by nlinarith [sq_nonneg (|vv x| - 1), sq_abs (vv x)]
  exact ((abs_mul _ _).trans_le (mul_le_mul h12 hv1 (abs_nonneg _) (by positivity))).trans_eq (by
    ring)
/-- Every lifted analytical eigenmode `(λ_{ν_k, m}, sectorWeakEigenmode ω k m)` (`ω ∈ (0, 2π]`,
`1 ≤ m`) is a genuine weak eigenpair satisfying `\label{eq: weak formulation}`. -/
theorem isWeakSectorEigenpair_sectorWeakEigenmode {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    IsWeakSectorEigenpair ω (sectorEigenvalue ω k m) (sectorWeakEigenmode ω k m) := by
  rw [isWeakSectorEigenpair_iff]
  refine ⟨sectorWeakEigenmode_mem_sectorV0 hω k hm, sectorWeakEigenmode_ne_zero hω k hm, fun v hv ↦
    ?_⟩; let Ω : Set R2 := sectorDomain ω; let u := sectorEigenfunction ω k m
  let uw := sectorWeakEigenmode ω k m; let lam := sectorEigenvalue ω k m; let F := ∇ u
  let vv : R2 → ℝ := W1p.value v; let gv : R2 → R2 := W1p.gradient v
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F sectorSlitPlane := fun x hx ↦
    (((contDiffOn_sectorEigenfunction_sectorSlitPlane hω.1.le k m).contDiffAt
      (isOpen_sectorSlitPlane.mem_nhds hx)).gradient_right (by simp)).contDiffWithinAt
  have hmΩ := (sectorDomain ω).isOpen.measurableSet; have hme := memLp_eig hω k hm
  have huv_int : Integrable (fun x ↦ u x * vv x) _ := hme.1.integrable_mul (Lp.memLp _)
  have hgg_int : Integrable (fun x ↦ ⟪F x, gv x⟫_ℝ) (volume.restrict Ω) := Integrable.mono'
    (hme.2.norm.integrable_mul (Lp.memLp _).norm) (hme.2.aestronglyMeasurable.inner (𝕜 := ℝ)
      (Lp.memLp _).aestronglyMeasurable) (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _)
  have hsplit (n : ℕ) : IntegrableOn (weakRem ω k m n v) Ω ∧ (-lam * ∫ x in Ω, wCut ω n x *
      (u x * vv x)) + ∫ x in Ω, weakRem ω k m n v x = -∫ x in Ω, wCut ω n x * ⟪F x, gv x⟫_ℝ := by
    let ψ := wCut ω n; have hδp : 0 < wδ n := by positivity
    have hεp : 0 < wε ω n := lt_min (by linarith only [hω.1]) hδp
    have h1_int : IntegrableOn (fun x ↦ (-lam) * (ψ x * (u x * vv x))) Ω :=
      (Integrable.mono' huv_int.norm (((contDiff_sectorCutoff hω.2 hδp
        hεp).continuous.aestronglyMeasurable.restrict).mul huv_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          have hψ := sectorCutoff_nonneg_le_one ω (wδ n) (wε ω n) x; rw [Real.norm_eq_abs,
            Pi.mul_apply, abs_mul, Real.norm_eq_abs, abs_of_nonneg hψ.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hψ.2)).const_mul _
    have hdiv_ae {x : R2} (hx : x ∈ Ω) : (ψ x * LinearMap.trace ℝ R2 (fderiv ℝ F x : _ →ₗ[ℝ] _)
        + fderiv ℝ ψ x (F x)) * vv x = (-lam) * (ψ x * (u x * vv x)) + weakRem ω k m n v x := by
      have htr : LinearMap.trace ℝ R2 (fderiv ℝ F x : _ →ₗ[ℝ] _) = -lam * u x := by
        rw [show F = TauCeti.iteratedGradientChain u 0 from (TauCeti.iteratedGradientChain_zero
          u).symm, ← congrFun (TauCeti.iteratedGradientChain_succ u 0) x,
          ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
          laplacian_sectorEigenfunction hω.1.le k m (mem_sectorDomain_iff.mp hx).1]
      rw [htr, fderiv_sectorCutoff_of_mem_sectorDomain hx]; dsimp only [ψ, weakRem, F, vv]; ring
    have hibp := setIntegral_divergence_sectorCutoff_smul_of_mem_sectorV0 hω.2 hδp hεp hF_cd hv
    have h23_int : IntegrableOn (weakRem ω k m n v) Ω := (hibp.1.sub h1_int).congr_fun_ae <|
      (ae_restrict_iff' hmΩ).mpr <| Eventually.of_forall fun _ hx ↦ by
        rw [Pi.sub_apply, hdiv_ae hx]; ring
    refine ⟨h23_int, ?_⟩; have h0 := hibp.2.2; rwa [integral_congr_ae
      ((ae_restrict_iff' hmΩ).mpr (Eventually.of_forall fun _ hx ↦ hdiv_ae hx)),
      integral_add h1_int h23_int, integral_const_mul] at h0
  have heq_int := tendsto_nhds_unique (((tendsto_const_nhds (x := -lam) |>.mul
    (weak_eig_tendsto_mul hω huv_int)).add (weak_eig_rem_lim hω k hm hv fun n ↦
    (hsplit n).1)).congr (fun n ↦ (hsplit n).2)) (weak_eig_tendsto_mul hω hgg_int).neg
  have hstiff : sectorStiffnessForm ω uw v = ∫ x in Ω, ⟪F x, gv x⟫_ℝ :=
    (sectorStiffnessForm_eq_setIntegral ω uw v).trans <| integral_congr_ae <|
      (gradient_sectorWeakEigenmode_ae hω k hm).mono fun _ hx ↦ by dsimp only [uw, F, gv]; rw [hx]
  have hmass : sectorMassForm ω uw v = ∫ x in Ω, u x * vv x := (sectorMassForm_eq_setIntegral ω uw
    v).trans <| integral_congr_ae <| (value_sectorWeakEigenmode_ae hω k hm).mono fun _ hx ↦
    by dsimp only [uw, u, vv]; rw [hx]
  rw [add_zero] at heq_int; rw [hstiff, hmass]; linarith only [heq_int]

private lemma integral_cos_sectorOrder_mul_cos_eq_zero {ω : ℝ} (hω : 0 < ω) {k₁ k₂ : ℕ}
    (hk : k₁ ≠ k₂) :
    ∫ φ in (0 : ℝ)..ω, Real.cos (sectorOrder ω k₁ * φ) * Real.cos (sectorOrder ω k₂ * φ) = 0 := by
  let ν₁ := sectorOrder ω k₁; let ν₂ := sectorOrder ω k₂
  have hsum_ne : ν₁ + ν₂ ≠ 0 := by
    have hk_pos : (0 : ℝ) < ((k₁ + k₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [ν₁, ν₂]; rw [sectorOrder_apply, sectorOrder_apply, ← add_div, ← add_mul]
    exact (div_pos (mul_pos (by exact_mod_cast hk_pos) Real.pi_pos) hω).ne'
  have hdiff_ne : ν₁ - ν₂ ≠ 0 := by
    have hk_ne : (k₁ : ℝ) - (k₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk)
    dsimp [ν₁, ν₂]; rw [sectorOrder_apply, sectorOrder_apply, ← sub_div, ← sub_mul]
    exact div_ne_zero (mul_ne_zero hk_ne Real.pi_ne_zero) hω.ne'
  have hid (φ : ℝ) : Real.cos (ν₁ * φ) * Real.cos (ν₂ * φ) =
      (Real.cos ((ν₁ - ν₂) * φ) + Real.cos ((ν₁ + ν₂) * φ)) * (1 / 2) := by
    rw [show (ν₁ - ν₂) * φ = ν₁ * φ - ν₂ * φ by ring,
      show (ν₁ + ν₂) * φ = ν₁ * φ + ν₂ * φ by ring, Real.cos_sub, Real.cos_add]
    ring
  have hint (c : ℝ) (hc : c ≠ 0) (z : ℤ) (hz : c * ω = (z : ℝ) * Real.pi) :
      ∫ φ in (0 : ℝ)..ω, Real.cos (c * φ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hc, mul_zero, integral_cos, hz,
      Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero]
  have hz_diff : (ν₁ - ν₂) * ω = (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * Real.pi := by
    dsimp [ν₁, ν₂]; rw [sectorOrder_apply, sectorOrder_apply]; push_cast
    field_simp [hω.ne']
  have hz_sum : (ν₁ + ν₂) * ω = (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * Real.pi := by
    dsimp [ν₁, ν₂]; rw [sectorOrder_apply, sectorOrder_apply]; push_cast
    field_simp [hω.ne']
  have hid_fun : (fun φ : ℝ ↦ Real.cos (sectorOrder ω k₁ * φ) * Real.cos (sectorOrder ω k₂ * φ)) =
      fun φ : ℝ ↦ (Real.cos ((ν₁ - ν₂) * φ) + Real.cos ((ν₁ + ν₂) * φ)) * (1 / 2) :=
    funext hid
  rw [hid_fun, intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    hint _ hdiff_ne _ hz_diff, hint _ hsum_ne _ hz_sum, add_zero, zero_mul]

/-- Mass-form orthogonality of analytical weak eigenmodes with distinct angular orders `k₁ ≠ k₂`. -/
theorem sectorMassForm_sectorWeakEigenmode_eq_zero {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    sectorMassForm ω (sectorWeakEigenmode ω k₁ m₁) (sectorWeakEigenmode ω k₂ m₂) = 0 := by
  let Ω : Set R2 := (sectorDomain ω : Set R2)
  let u₁ := sectorEigenfunction ω k₁ m₁; let u₂ := sectorEigenfunction ω k₂ m₂
  have hmass : sectorMassForm ω (sectorWeakEigenmode ω k₁ m₁) (sectorWeakEigenmode ω k₂ m₂) =
      ∫ x in Ω, u₁ x * u₂ x := by
    rw [sectorMassForm_eq_setIntegral]; refine integral_congr_ae ?_
    filter_upwards [value_sectorWeakEigenmode_ae hω k₁ hm₁,
      value_sectorWeakEigenmode_ae hω k₂ hm₂] with x hx1 hx2
    rw [hx1, hx2]
  let negToComplex : R2 ≃ₗᵢ[ℝ] ℂ := toComplexEquiv.trans (LinearIsometryEquiv.neg ℝ)
  have hneg_apply (z : ℂ) : (LinearIsometryEquiv.neg ℝ) z = -z := by rfl
  have hpolar_eq (r θ : ℝ) :
      negToComplex.symm (Complex.polarCoord.symm (r, θ)) = polarPoint r (θ + Real.pi) := by
    apply negToComplex.injective
    rw [negToComplex.apply_symm_apply, LinearIsometryEquiv.trans_apply,
      hneg_apply, toComplexEquiv_polarPoint, Complex.polarCoord_symm_apply, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi]
    push_cast; ring
  have hmΩ : MeasurableSet Ω := (sectorDomain ω).isOpen.measurableSet
  let B : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-Real.pi) (ω - Real.pi)
  have hBmeas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hBsub : B ⊆ polarCoord.target := fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦ ⟨hr.1, hθ.1, by linarith [hθ.2, hω.2]⟩
  have hEqOn : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • Ω.indicator (fun x ↦ u₁ x * u₂ x)
        (negToComplex.symm (Complex.polarCoord.symm p)))
      (B.indicator fun q : ℝ × ℝ ↦ q.1 *
        (u₁ (polarPoint q.1 (q.2 + Real.pi)) * u₂ (polarPoint q.1 (q.2 + Real.pi))))
      polarCoord.target := by
    intro ⟨r, θ⟩ hp
    have hθ_ioo : θ + Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hmem : negToComplex.symm (Complex.polarCoord.symm (r, θ)) ∈ Ω ↔ (r, θ) ∈ B := by
      rw [hpolar_eq, mem_ofPred_eq]
      change polarPoint r (θ + Real.pi) ∈ sectorDomain ω ↔ _
      rw [mem_sectorDomain_iff, norm_polarPoint_of_nonneg hp.1.le,
        sectorAngle_polarPoint hp.1 hθ_ioo]
      refine ⟨fun ⟨_, hr1, hθω⟩ ↦ ⟨⟨hp.1, hr1⟩, ⟨hp.2.1, by linarith⟩⟩, fun ⟨hr, hθ⟩ ↦
        ⟨polarPoint_mem_sectorSlitPlane hp.1 hθ_ioo, hr.2, by linarith [hθ.2]⟩⟩
    dsimp only
    by_cases hB : (r, θ) ∈ B
    · rw [smul_eq_mul, Set.indicator_of_mem (hmem.mpr hB), hpolar_eq, Set.indicator_of_mem hB]
    · rw [smul_eq_mul, Set.indicator_of_notMem (mt hmem.mp hB), mul_zero,
        Set.indicator_of_notMem hB]
  have hProdEq : EqOn
      (fun q : ℝ × ℝ ↦ q.1 *
        (u₁ (polarPoint q.1 (q.2 + Real.pi)) * u₂ (polarPoint q.1 (q.2 + Real.pi))))
      (fun q : ℝ × ℝ ↦ (q.1 * (radialEigenmode ω k₁ m₁ q.1 * radialEigenmode ω k₂ m₂ q.1)) *
        (angularEigenmode ω k₁ (q.2 + Real.pi) * angularEigenmode ω k₂ (q.2 + Real.pi))) B := by
    intro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hθ_ioo : θ + Real.pi ∈ Ioo 0 (2 * Real.pi) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2, hω.2]⟩
    dsimp only [u₁, u₂]
    rw [sectorEigenfunction_polarPoint hr.1 hθ_ioo, sectorEigenfunction_polarPoint hr.1 hθ_ioo,
      sectorEigenfunctionPolar_apply, sectorEigenfunctionPolar_apply]
    ring
  rw [hmass, ← integral_indicator hmΩ,
    ← negToComplex.symm.measurePreserving.integral_comp
      negToComplex.symm.toHomeomorph.measurableEmbedding (Ω.indicator fun x ↦ u₁ x * u₂ x),
    ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hEqOn,
    setIntegral_indicator hBmeas, inter_eq_self_of_subset_right hBsub,
    setIntegral_congr_fun hBmeas hProdEq, Measure.volume_eq_prod]
  dsimp only [B]
  rw [MeasureTheory.setIntegral_prod_mul
    (f := fun r ↦ r * (radialEigenmode ω k₁ m₁ r * radialEigenmode ω k₂ m₂ r))
    (g := fun θ ↦ angularEigenmode ω k₁ (θ + Real.pi) * angularEigenmode ω k₂ (θ + Real.pi))]
  have hInt_ang : ∫ θ in Ioo (-Real.pi) (ω - Real.pi),
      angularEigenmode ω k₁ (θ + Real.pi) * angularEigenmode ω k₂ (θ + Real.pi) = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hω.1]),
      intervalIntegral.integral_comp_add_right
        (fun φ ↦ angularEigenmode ω k₁ φ * angularEigenmode ω k₂ φ) Real.pi]
    simp only [neg_add_cancel, sub_add_cancel, angularEigenmode_apply]
    exact integral_cos_sectorOrder_mul_cos_eq_zero hω.1 hk
  rw [hInt_ang, mul_zero]

/-- Pairwise `m`- and `a`-orthogonality of `sectorWeakEigenmode` for all `(k₁, m₁) ≠ (k₂, m₂)`
(`ω ∈ (0, 2π]`, `1 ≤ m₁`, `1 ≤ m₂`), including repeated eigenvalues. -/
theorem orthogonal_sectorWeakEigenmode {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {k₁ m₁ k₂ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hne : (k₁, m₁) ≠ (k₂, m₂)) :
    sectorMassForm ω (sectorWeakEigenmode ω k₁ m₁) (sectorWeakEigenmode ω k₂ m₂) = 0 ∧
      sectorStiffnessForm ω (sectorWeakEigenmode ω k₁ m₁) (sectorWeakEigenmode ω k₂ m₂) = 0 := by
  by_cases hk : k₁ = k₂
  · subst hk
    have hm_ne : m₁ ≠ m₂ := fun hm ↦ hne (by subst hm; rfl)
    exact orthogonal_of_isWeakSectorEigenpair (isWeakSectorEigenpair_sectorWeakEigenmode hω k₁ hm₁)
      (isWeakSectorEigenpair_sectorWeakEigenmode hω k₁ hm₂)
      ((strictMono_sectorEigenvalue hω.1.le k₁).injective.ne hm_ne)
  · have hm0 := sectorMassForm_sectorWeakEigenmode_eq_zero hω hk hm₁ hm₂
    have ha0 := (isWeakSectorEigenpair_iff.mp
        (isWeakSectorEigenpair_sectorWeakEigenmode hω k₁ hm₁)).2.2
      (sectorWeakEigenmode ω k₂ m₂) (sectorWeakEigenmode_mem_sectorV0 hω k₂ hm₂)
    rw [hm0, mul_zero] at ha0
    exact ⟨hm0, ha0⟩

/-- Infinite sequence of weak eigenfunctions ordered by `sectorSortedMode ω`. -/
def sectorSortedWeakEigenmode (ω : ℝ) (n : ℕ) : SectorH1 ω :=
  sectorWeakEigenmode ω (sectorSortedMode ω n).1 (sectorSortedMode ω n).2
/-- Explicit unfolding of `sectorSortedWeakEigenmode`. -/
theorem sectorSortedWeakEigenmode_def : sectorSortedWeakEigenmode =
    fun (ω : ℝ) (n : ℕ) ↦ sectorWeakEigenmode ω (sectorSortedMode ω n).1
      (sectorSortedMode ω n).2 := by rfl
@[simp, grind =] theorem sectorSortedWeakEigenmode_apply (ω : ℝ) (n : ℕ) :
    sectorSortedWeakEigenmode ω n =
      sectorWeakEigenmode ω (sectorSortedMode ω n).1 (sectorSortedMode ω n).2 := by rfl

private lemma sectorMassForm_self_pos_of_isWeakSectorEigenpair {ω lam : ℝ}
    (hω : ω ∈ Ioc 0 (2 * Real.pi)) {u : SectorH1 ω} (hlam : 0 < lam)
    (hu : IsWeakSectorEigenpair ω lam u) : 0 < sectorMassForm ω u u := by
  rcases isWeakSectorEigenpair_iff.mp hu with ⟨huV, hune, heq⟩
  have ha : 0 < sectorStiffnessForm ω u u := by
    linarith [norm_sq_le_two_mul_sectorStiffnessForm hω huV, sq_pos_of_pos (norm_pos_iff.mpr hune)]
  rw [heq u huV] at ha
  nlinarith

/-- Linear independence of the sorted weak eigenmode sequence `sectorSortedWeakEigenmode ω`
over `ℝ` for every `ω ∈ (0, 2π]`. -/
theorem linearIndependent_sectorSortedWeakEigenmode {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) :
    LinearIndependent ℝ (sectorSortedWeakEigenmode ω) := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have hpair : IsWeakSectorEigenpair ω (sectorSortedEigenvalue ω i)
      (sectorSortedWeakEigenmode ω i) := by
    rw [sectorSortedEigenvalue_eq_sectorEigenvalue, sectorSortedWeakEigenmode_apply]
    exact isWeakSectorEigenpair_sectorWeakEigenmode hω _ (one_le_snd_sectorSortedMode ω i)
  have hmi_pos : 0 < sectorMassForm ω (sectorSortedWeakEigenmode ω i)
      (sectorSortedWeakEigenmode ω i) :=
    sectorMassForm_self_pos_of_isWeakSectorEigenpair hω (sectorSortedEigenvalue_pos hω.1.le i) hpair
  have horth : ∀ n : ℕ, n ≠ i →
      sectorMassForm ω (sectorSortedWeakEigenmode ω n) (sectorSortedWeakEigenmode ω i) = 0 :=
    fun n hni ↦ (orthogonal_sectorWeakEigenmode hω (one_le_snd_sectorSortedMode ω n)
      (one_le_snd_sectorSortedMode ω i) ((injective_sectorSortedMode hω.1).ne hni)).1
  let L : SectorH1 ω →ₗ[ℝ] ℝ := (sectorMassForm ω).flip (sectorSortedWeakEigenmode ω i)
  have hL0 : L (∑ n ∈ s, g n • sectorSortedWeakEigenmode ω n) = 0 := by rw [hg, map_zero]
  rw [map_sum] at hL0
  simp only [L, LinearMap.flip_apply, map_smul, smul_eq_mul] at hL0
  rw [← Finset.add_sum_erase _ _ hi,
    Finset.sum_eq_zero (fun n hn ↦ by rw [horth n (Finset.ne_of_mem_erase hn), mul_zero]),
    add_zero] at hL0
  exact (mul_eq_zero.mp hL0).resolve_right hmi_pos.ne'

/-- **Section 2.5 sorted infinite sequence of weak eigenpairs** (lines 619–623): for every
`ω ∈ (0, 2π]`, `(sectorSortedEigenvalue ω n, sectorSortedWeakEigenmode ω n)` forms a
nondecreasing divergent sequence of strictly positive weak eigenpairs in `sectorV0 ω` that are
pairwise `m`- and `a`-orthogonal and linearly independent. -/
theorem weakSectorEigenpair_sortedSequence {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) :
    (∀ n, 0 < sectorSortedEigenvalue ω n) ∧
      Monotone (sectorSortedEigenvalue ω) ∧
      Tendsto (sectorSortedEigenvalue ω) atTop atTop ∧
      (∀ n, IsWeakSectorEigenpair ω (sectorSortedEigenvalue ω n)
        (sectorSortedWeakEigenmode ω n)) ∧
      (Pairwise fun n₁ n₂ ↦
        sectorMassForm ω (sectorSortedWeakEigenmode ω n₁) (sectorSortedWeakEigenmode ω n₂) = 0 ∧
        sectorStiffnessForm ω (sectorSortedWeakEigenmode ω n₁)
          (sectorSortedWeakEigenmode ω n₂) = 0) ∧
      LinearIndependent ℝ (sectorSortedWeakEigenmode ω) :=
  ⟨sectorSortedEigenvalue_pos hω.1.le, monotone_sectorSortedEigenvalue hω.1,
    tendsto_sectorSortedEigenvalue_atTop hω.1, fun n ↦ by
      rw [sectorSortedEigenvalue_eq_sectorEigenvalue, sectorSortedWeakEigenmode_apply]
      exact isWeakSectorEigenpair_sectorWeakEigenmode hω _ (one_le_snd_sectorSortedMode ω n),
    fun _ _ hne ↦ orthogonal_sectorWeakEigenmode hω (one_le_snd_sectorSortedMode ω _)
      (one_le_snd_sectorSortedMode ω _) ((injective_sectorSortedMode hω.1).ne hne),
    linearIndependent_sectorSortedWeakEigenmode hω⟩

/-! ### Conforming Galerkin discretization and generalized matrix eigenvalue problem -/
/-- Conforming discrete Galerkin weak eigenpair `(λ_h, u_h)` on `V_{0h} ≤ sectorV0 ω`
(`\label{eq: discrete weak formulation}`, lines 625–629). -/
def IsDiscreteSectorEigenpair (ω : ℝ) (V0h : Submodule ℝ (SectorH1 ω)) (lam : ℝ)
    (uh : SectorH1 ω) : Prop :=
  uh ∈ V0h ∧ uh ≠ 0 ∧ ∀ vh ∈ V0h, sectorStiffnessForm ω uh vh = lam * sectorMassForm ω uh vh
/-- Explicit unfolding of `IsDiscreteSectorEigenpair`. -/
theorem isDiscreteSectorEigenpair_def (ω : ℝ) (V0h : Submodule ℝ (SectorH1 ω)) (lam : ℝ)
    (uh : SectorH1 ω) : IsDiscreteSectorEigenpair ω V0h lam uh = (uh ∈ V0h ∧ uh ≠ 0 ∧
      ∀ vh ∈ V0h, sectorStiffnessForm ω uh vh = lam * sectorMassForm ω uh vh) := by rfl
@[simp, grind =] theorem isDiscreteSectorEigenpair_iff {ω : ℝ} {V0h : Submodule ℝ (SectorH1 ω)}
    {lam : ℝ} {uh : SectorH1 ω} : IsDiscreteSectorEigenpair ω V0h lam uh ↔ uh ∈ V0h ∧ uh ≠ 0 ∧
      ∀ vh ∈ V0h, sectorStiffnessForm ω uh vh = lam * sectorMassForm ω uh vh := by rfl
/-- Every discrete Galerkin eigenvalue on a conforming `V_{0h} ≤ sectorV0 ω` is positive. -/
theorem pos_of_isDiscreteSectorEigenpair {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {V0h : Submodule ℝ (SectorH1 ω)} (hV : V0h ≤ sectorV0 ω) {lam : ℝ} {uh : SectorH1 ω}
    (h : IsDiscreteSectorEigenpair ω V0h lam uh) : 0 < lam := by
  have ha : 0 < sectorStiffnessForm ω uh uh := by
    linarith [norm_sq_le_two_mul_sectorStiffnessForm hω (hV h.1),
      sq_pos_of_pos (norm_pos_iff.mpr h.2.1)]
  rw [h.2.2 uh h.1, sectorMassForm_self_eq_norm_value_sq] at ha
  by_contra! hle; nlinarith [sq_nonneg ‖W1p.value uh‖]
/-- Discrete Galerkin eigenfunctions for distinct eigenvalues are `m`- and `a`-orthogonal. -/
theorem orthogonal_of_isDiscreteSectorEigenpair {ω : ℝ} {V0h : Submodule ℝ (SectorH1 ω)}
    {lam₁ lam₂ : ℝ} {u₁ u₂ : SectorH1 ω} (h₁ : IsDiscreteSectorEigenpair ω V0h lam₁ u₁)
    (h₂ : IsDiscreteSectorEigenpair ω V0h lam₂ u₂) (hne : lam₁ ≠ lam₂) :
    sectorMassForm ω u₁ u₂ = 0 ∧ sectorStiffnessForm ω u₁ u₂ = 0 := by
  have e2 := h₂.2.2 u₁ h₁.1; rw [sectorStiffnessForm_comm ω u₂, sectorMassForm_comm ω u₂] at e2
  have hm := (mul_eq_zero.mp (by linarith [h₁.2.2 u₂ h₂.1] :
    (lam₁ - lam₂) * sectorMassForm ω u₁ u₂ = 0)).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hm, by rw [h₁.2.2 u₂ h₂.1, hm, mul_zero]⟩
/-- Galerkin stiffness matrix `A = (a(φ_j, φ_i))` (`\label{eq: matrix eigenvalue problem}`). -/
def discreteStiffnessMatrix {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.galerkinStiffness (sectorStiffnessForm ω) Φ
/-- Explicit formula for `discreteStiffnessMatrix`. -/
theorem discreteStiffnessMatrix_def {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) :
    discreteStiffnessMatrix ω Φ = Matrix.galerkinStiffness (sectorStiffnessForm ω) Φ := by rfl
@[simp, grind =] theorem discreteStiffnessMatrix_apply {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (i j : Fin l) : discreteStiffnessMatrix ω Φ i j = sectorStiffnessForm ω (Φ j) (Φ i) := by rfl
/-- Symmetry of `discreteStiffnessMatrix ω Φ`. -/
theorem isSymm_discreteStiffnessMatrix {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) :
    (discreteStiffnessMatrix ω Φ).IsSymm :=
  Matrix.isSymm_galerkinStiffness Φ (sectorStiffnessForm_comm ω)
/-- Positive definiteness of `discreteStiffnessMatrix ω Φ` for conforming `Φ_i ∈ sectorV0 ω`. -/
theorem posDef_discreteStiffnessMatrix {l : ℕ} {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {Φ : Fin l → SectorH1 ω} (hli : LinearIndependent ℝ Φ) (hΦ : ∀ i, Φ i ∈ sectorV0 ω) :
    (discreteStiffnessMatrix ω Φ).PosDef := Matrix.posDef_galerkinStiffness hli
  (fun u _ v _ ↦ sectorStiffnessForm_comm ω u v) (by norm_num : (0 : ℝ) < 1 / 2) fun _ hw ↦
  norm_sq_le_two_mul_sectorStiffnessForm hω (Submodule.span_le.mpr (Set.range_subset_iff.mpr hΦ) hw)
/-- Galerkin mass matrix `M = (m(φ_j, φ_i))` (`\label{eq: matrix eigenvalue problem}`). -/
def discreteMassMatrix {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.gramMass (W1p.valueL (mu := volume) (Omega := sectorDomain ω) (p := 2)).toLinearMap Φ
/-- Explicit formula for `discreteMassMatrix`. -/
theorem discreteMassMatrix_def {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) :
    discreteMassMatrix ω Φ = Matrix.gramMass
      (W1p.valueL (mu := volume) (Omega := sectorDomain ω) (p := 2)).toLinearMap Φ := by rfl
@[simp, grind =] theorem discreteMassMatrix_apply {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (i j : Fin l) : discreteMassMatrix ω Φ i j = sectorMassForm ω (Φ j) (Φ i) := by
  rw [discreteMassMatrix, Matrix.gramMass_apply]; change ⟪W1p.valueL (Φ j), W1p.valueL (Φ i)⟫_ℝ = _
  rw [W1p.valueL_apply, W1p.valueL_apply, sectorMassForm_apply]
/-- Symmetry of `discreteMassMatrix ω Φ`. -/
theorem isSymm_discreteMassMatrix {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) :
    (discreteMassMatrix ω Φ).IsSymm := Matrix.isSymm_gramMass _ Φ
/-- Positive definiteness of `discreteMassMatrix ω Φ` for any linearly independent `Φ`. -/
theorem posDef_discreteMassMatrix {l : ℕ} (ω : ℝ) {Φ : Fin l → SectorH1 ω}
    (hli : LinearIndependent ℝ Φ) : (discreteMassMatrix ω Φ).PosDef := Matrix.posDef_gramMass hli
  fun _ _ hxy ↦ Subtype.ext (W1p.ext_value (by simpa [W1p.valueL_apply] using hxy))
private lemma mass_sum_eq {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) (c d : Fin l → ℝ) :
    sectorMassForm ω (∑ j, c j • Φ j) (∑ i, d i • Φ i) =
      dotProduct d (discreteMassMatrix ω Φ *ᵥ c) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, discreteMassMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Variational discrete formulation `(2.12)` holds iff `A *ᵥ c = λ_h • (M *ᵥ c)` `(2.13)`. -/
theorem forall_sectorStiffnessForm_eq_iff_mulVec_eq {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (lam : ℝ) (c : Fin l → ℝ) : (∀ vh ∈ Submodule.span ℝ (Set.range Φ),
      sectorStiffnessForm ω (∑ j, c j • Φ j) vh = lam * sectorMassForm ω (∑ j, c j • Φ j) vh) ↔
      discreteStiffnessMatrix ω Φ *ᵥ c = lam • (discreteMassMatrix ω Φ *ᵥ c) := by
  refine ⟨fun h ↦ ?_, fun heq vh hvh ↦ ?_⟩
  · ext i; rw [discreteStiffnessMatrix, Matrix.mulVec_galerkinStiffness_apply,
      h (Φ i) (Submodule.subset_span ⟨i, rfl⟩)]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, discreteMassMatrix_apply,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_comm (c _)]
  · rw [Submodule.mem_span_range_iff_exists_fun] at hvh; obtain ⟨d, rfl⟩ := hvh
    have hdot := congrArg (dotProduct d) heq; rwa [discreteStiffnessMatrix,
    Matrix.dotProduct_mulVec_galerkinStiffness, dotProduct_smul, smul_eq_mul, ← mass_sum_eq] at hdot
/-- Equivalence between `IsDiscreteSectorEigenpair` `(2.12)` and the generalized matrix eigenvalue
problem `A *ᵥ c = λ_h • (M *ᵥ c)` `(2.13)` with `c ≠ 0`. -/
theorem isDiscreteSectorEigenpair_iff_mulVec_eq {l : ℕ} (ω : ℝ) {Φ : Fin l → SectorH1 ω}
    (hli : LinearIndependent ℝ Φ) (lam : ℝ) (c : Fin l → ℝ) :
    IsDiscreteSectorEigenpair ω (Submodule.span ℝ (Set.range Φ)) lam (∑ j, c j • Φ j) ↔
      c ≠ 0 ∧ discreteStiffnessMatrix ω Φ *ᵥ c = lam • (discreteMassMatrix ω Φ *ᵥ c) := by
  have hne : ∑ j, c j • Φ j ≠ 0 ↔ c ≠ 0 := ⟨fun h hc ↦ h (by simp [hc]),
    fun hc h ↦ hc (funext fun j ↦ Fintype.linearIndependent_iff.mp hli c h j)⟩
  rw [isDiscreteSectorEigenpair_iff, hne, forall_sectorStiffnessForm_eq_iff_mulVec_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), h⟩⟩
/-- Every generalized eigenvalue of `A *ᵥ c = λ_h • (M *ᵥ c)` (`c ≠ 0`, `Φ_i ∈ V₀`) is positive. -/
theorem pos_of_discreteStiffnessMatrix_mulVec_eq {l : ℕ} {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {Φ : Fin l → SectorH1 ω} (hli : LinearIndependent ℝ Φ) (hΦ : ∀ i, Φ i ∈ sectorV0 ω)
    {lam : ℝ} {c : Fin l → ℝ} (hc : c ≠ 0)
    (heig : discreteStiffnessMatrix ω Φ *ᵥ c = lam • (discreteMassMatrix ω Φ *ᵥ c)) : 0 < lam :=
  pos_of_isDiscreteSectorEigenpair hω (Submodule.span_le.mpr (Set.range_subset_iff.mpr hΦ))
    ((isDiscreteSectorEigenpair_iff_mulVec_eq ω hli lam c).mpr ⟨hc, heig⟩)
private abbrev eigIdx {l : ℕ} (p : Fin l) := (Fintype.equivOfCardEq
  (Fintype.card_fin (Fintype.card (Fin l)))) (Fin.cast (Fintype.card_fin l).symm (Fin.rev p))
section
variable {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω) (hli : LinearIndependent ℝ Φ)
private def dChol : TauCeti.PosDiagLowerTriangular l := TauCeti.cholesky
  ⟨⟨_, (posDef_discreteMassMatrix ω hli).isHermitian⟩, posDef_discreteMassMatrix ω hli⟩
private def dRed := (dChol ω Φ hli).1⁻¹ * discreteStiffnessMatrix ω Φ * ((dChol ω Φ hli).1⁻¹)ᵀ
private lemma dChol_det : IsUnit (dChol ω Φ hli).1.det := by
  rw [Matrix.det_of_isLowerTriangular _ (dChol ω Φ hli).2.1, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ((dChol ω Φ hli).2.2 i).ne'
private lemma dChol_T_inv : (dChol ω Φ hli).1ᵀ * ((dChol ω Φ hli).1⁻¹)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (dChol_det ω Φ hli), Matrix.transpose_one]
private lemma dChol_mul_T : (dChol ω Φ hli).1 * (dChol ω Φ hli).1ᵀ = discreteMassMatrix ω Φ :=
  TauCeti.cholesky_mul_transpose _
private abbrev redHerm := Matrix.isHermitian_iff_isSymm.mpr (show (dRed ω Φ hli).IsSymm by
  dsimp only [dRed, Matrix.IsSymm]; rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_discreteStiffnessMatrix ω Φ).eq, Matrix.mul_assoc])
end
/-- Ascending discrete Galerkin eigenvalues `λ_{0,h} ≤ ⋯ ≤ λ_{l-1,h}` (line 632). -/
def discreteGalerkinEigenvalue {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p : Fin l) : ℝ :=
  (redHerm ω Φ hli).eigenvalues₀ (Fin.cast (Fintype.card_fin l).symm (Fin.rev p))
/-- Coefficient vector `c_p ∈ ℝ^l` of the `p`-th discrete Galerkin eigenfunction. -/
def discreteGalerkinCoeff {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p : Fin l) : Fin l → ℝ :=
  ((dChol ω Φ hli).1⁻¹)ᵀ *ᵥ ⇑((redHerm ω Φ hli).eigenvectorBasis (eigIdx p))
/-- `p`-th discrete Galerkin eigenfunction `u_{p,h} = ∑ j, c_{p,j} Φ_j ∈ V_{0h}` (line 634). -/
def discreteGalerkinEigenmode {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p : Fin l) : SectorH1 ω := ∑ j,
  discreteGalerkinCoeff ω Φ hli p j • Φ j
/-- Explicit unfolding of `discreteGalerkinEigenmode`. -/
theorem discreteGalerkinEigenmode_def {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p : Fin l) : discreteGalerkinEigenmode ω Φ hli p = ∑ j,
    discreteGalerkinCoeff ω Φ hli p j • Φ j := by rfl
/-- Nondecreasing ordering `λ_{0,h} ≤ ⋯ ≤ λ_{l-1,h}` of the discrete Galerkin spectrum. -/
theorem monotone_discreteGalerkinEigenvalue {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) : Monotone (discreteGalerkinEigenvalue ω Φ hli) := fun _ _ hpq ↦
  (redHerm ω Φ hli).eigenvalues₀_antitone (by simpa [Fin.le_def] using Fin.rev_le_rev.mpr hpq)
private lemma dMass_mulVec_coeff {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p : Fin l) : discreteMassMatrix ω Φ *ᵥ
    discreteGalerkinCoeff ω Φ hli p = (dChol ω Φ hli).1 *ᵥ ⇑((redHerm ω Φ hli).eigenvectorBasis
    (eigIdx p)) := by rw [discreteGalerkinCoeff, ← dChol_mul_T ω Φ hli, Matrix.mulVec_mulVec,
  Matrix.mul_assoc, dChol_T_inv ω Φ hli, Matrix.mul_one]
/-- Generalized matrix eigenvector equation `A *ᵥ c_p = λ_{p,h} • (M *ᵥ c_p)` and `c_p ≠ 0`. -/
theorem discreteStiffnessMatrix_mulVec_discreteGalerkinCoeff {l : ℕ} (ω : ℝ)
    (Φ : Fin l → SectorH1 ω) (hli : LinearIndependent ℝ Φ) (p : Fin l) :
    discreteGalerkinCoeff ω Φ hli p ≠ 0 ∧ discreteStiffnessMatrix ω Φ *ᵥ
    discreteGalerkinCoeff ω Φ hli p = discreteGalerkinEigenvalue ω Φ hli p • (discreteMassMatrix ω
    Φ *ᵥ discreteGalerkinCoeff ω Φ hli p) := by
  let L := (dChol ω Φ hli).1; let y := (redHerm ω Φ hli).eigenvectorBasis (eigIdx p)
  have hy_eig : dRed ω Φ hli *ᵥ ⇑y = discreteGalerkinEigenvalue ω Φ hli p • ⇑y := by
    have h0 := (redHerm ω Φ hli).mulVec_eigenvectorBasis (eigIdx p)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h0
  refine ⟨fun hc0 ↦ ?_, ?_⟩
  · have hy0 : (⇑y : Fin l → ℝ) = 0 := by
      calc (⇑y : Fin l → ℝ) = (Lᵀ * (L⁻¹)ᵀ) *ᵥ ⇑y := by rw [dChol_T_inv ω Φ hli, Matrix.one_mulVec]
        _ = Lᵀ *ᵥ discreteGalerkinCoeff ω Φ hli p := by rw [← Matrix.mulVec_mulVec]; rfl
        _ = 0 := by rw [hc0, Matrix.mulVec_zero]
    linarith [(redHerm ω Φ hli).eigenvectorBasis.orthonormal.1 (eigIdx p),
      show ‖y‖ = 0 by rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]; simp [hy0]]
  · have hA_eq : discreteStiffnessMatrix ω Φ *ᵥ discreteGalerkinCoeff ω Φ hli p =
        L *ᵥ (dRed ω Φ hli *ᵥ ⇑y) := by
      change discreteStiffnessMatrix ω Φ *ᵥ ((L⁻¹)ᵀ *ᵥ ⇑y) =
        L *ᵥ ((L⁻¹ * discreteStiffnessMatrix ω Φ * (L⁻¹)ᵀ) *ᵥ ⇑y)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc L L⁻¹,
        Matrix.mul_nonsing_inv _ (dChol_det ω Φ hli), one_mul]
    rw [hA_eq, hy_eig, Matrix.mulVec_smul, ← dMass_mulVec_coeff]
/-- Strict positivity `0 < λ_{p,h}` of every discrete Galerkin eigenvalue (`ω ∈ (0, 2π]`). -/
theorem pos_discreteGalerkinEigenvalue {l : ℕ} {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {Φ : Fin l → SectorH1 ω} (hli : LinearIndependent ℝ Φ) (hΦ : ∀ i, Φ i ∈ sectorV0 ω)
    (p : Fin l) : 0 < discreteGalerkinEigenvalue ω Φ hli p :=
  let ⟨hc, heig⟩ := discreteStiffnessMatrix_mulVec_discreteGalerkinCoeff ω Φ hli p
  pos_of_discreteStiffnessMatrix_mulVec_eq hω hli hΦ hc heig
/-- Every `(λ_{p,h}, discreteGalerkinEigenmode ω Φ hli p)` is a discrete weak eigenpair `(2.12)`. -/
theorem isDiscreteSectorEigenpair_discreteGalerkinEigenmode {l : ℕ} (ω : ℝ)
    (Φ : Fin l → SectorH1 ω) (hli : LinearIndependent ℝ Φ) (p : Fin l) :
    IsDiscreteSectorEigenpair ω (Submodule.span ℝ (Set.range Φ)) (discreteGalerkinEigenvalue ω Φ
    hli p) (discreteGalerkinEigenmode ω Φ hli p) := (isDiscreteSectorEigenpair_iff_mulVec_eq ω hli
  _ _).mpr (discreteStiffnessMatrix_mulVec_discreteGalerkinCoeff ω Φ hli p)
/-- `M`-orthonormality of the discrete Galerkin eigenfunctions (`m(u_{p,h}, u_{q,h}) = δ_{pq}`). -/
theorem sectorMassForm_discreteGalerkinEigenmode_eq {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p q : Fin l) : sectorMassForm ω (discreteGalerkinEigenmode ω Φ
    hli p) (discreteGalerkinEigenmode ω Φ hli q) = if p = q then 1 else 0 := by
  let hB := redHerm ω Φ hli; have hc_dot : dotProduct (discreteGalerkinCoeff ω Φ hli q)
      (discreteMassMatrix ω Φ *ᵥ discreteGalerkinCoeff ω Φ hli p) =
      ⟪hB.eigenvectorBasis (eigIdx q), hB.eigenvectorBasis (eigIdx p)⟫_ℝ := by
    rw [dMass_mulVec_coeff, discreteGalerkinCoeff, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dChol_T_inv ω Φ hli, Matrix.one_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [discreteGalerkinEigenmode_def, discreteGalerkinEigenmode_def, mass_sum_eq, hc_dot,
    orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal]
  simp only [show eigIdx q = eigIdx p ↔ q = p from ⟨fun h ↦ Fin.rev_injective (Fin.cast_injective
    (Fintype.card_fin l).symm ((Fintype.equivOfCardEq _).injective h)), fun h ↦ h ▸ rfl⟩, eq_comm]
/-- `a`-orthogonality `a(u_{p,h}, u_{q,h}) = λ_{p,h} δ_{pq}` of the discrete eigenfunctions. -/
theorem sectorStiffnessForm_discreteGalerkinEigenmode_eq {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) (p q : Fin l) : sectorStiffnessForm ω (discreteGalerkinEigenmode
    ω Φ hli p) (discreteGalerkinEigenmode ω Φ hli q) = if p = q then discreteGalerkinEigenvalue ω
    Φ hli p else 0 := by rw [(isDiscreteSectorEigenpair_discreteGalerkinEigenmode ω Φ hli p).2.2 _
  (show discreteGalerkinEigenmode ω Φ hli q ∈ _ from Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
  sectorMassForm_discreteGalerkinEigenmode_eq]; split_ifs <;> simp
/-- Linear independence of the `l` discrete Galerkin eigenfunctions `(u_{p,h})_{p : Fin l}`. -/
theorem linearIndependent_discreteGalerkinEigenmode {l : ℕ} (ω : ℝ) (Φ : Fin l → SectorH1 ω)
    (hli : LinearIndependent ℝ Φ) : LinearIndependent ℝ (discreteGalerkinEigenmode ω Φ hli) := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sectorMassForm_discreteGalerkinEigenmode_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, map_zero, LinearMap.zero_apply] using
    congrArg (fun u ↦ sectorMassForm ω u (discreteGalerkinEigenmode ω Φ hli i)) ha

/-- **Unconditional non-degenerate `l`-dimensional discrete Galerkin witness**: for every
`ω ∈ (0, 2π]` and `l : ℕ`, the first `l` sorted weak eigenmodes form a linearly independent
conforming basis `Φ : Fin l → SectorH1 ω` in `sectorV0 ω` with positive definite stiffness and
mass matrices and strictly positive discrete Galerkin eigenpairs `(2.12)`. -/
theorem exists_discreteSectorGalerkin_witness {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (l : ℕ) :
    ∃ (Φ : Fin l → SectorH1 ω) (hli : LinearIndependent ℝ Φ),
      (∀ i, Φ i ∈ sectorV0 ω) ∧
        (discreteStiffnessMatrix ω Φ).PosDef ∧
        (discreteMassMatrix ω Φ).PosDef ∧
        ∀ p : Fin l, 0 < discreteGalerkinEigenvalue ω Φ hli p ∧
          IsDiscreteSectorEigenpair ω (Submodule.span ℝ (Set.range Φ))
            (discreteGalerkinEigenvalue ω Φ hli p) (discreteGalerkinEigenmode ω Φ hli p) := by
  let Φ : Fin l → SectorH1 ω := fun i ↦ sectorSortedWeakEigenmode ω i.1
  have hli : LinearIndependent ℝ Φ :=
    (linearIndependent_sectorSortedWeakEigenmode hω).comp (fun i : Fin l ↦ i.1) Fin.val_injective
  have hΦ : ∀ i, Φ i ∈ sectorV0 ω := fun i ↦
    sectorWeakEigenmode_mem_sectorV0 hω _ (one_le_snd_sectorSortedMode ω i.1)
  refine ⟨Φ, hli, hΦ, posDef_discreteStiffnessMatrix hω hli hΦ, posDef_discreteMassMatrix ω hli,
    fun p ↦ ⟨pos_discreteGalerkinEigenvalue hω hli hΦ p,
      isDiscreteSectorEigenpair_discreteGalerkinEigenmode ω Φ hli p⟩⟩

/-- Concrete `l = 2` unconditional non-degenerate discrete Galerkin witness on `sectorDomain ω`. -/
theorem exists_discreteSectorGalerkin_two_witness {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) :
    ∃ (Φ : Fin 2 → SectorH1 ω) (hli : LinearIndependent ℝ Φ),
      (∀ i, Φ i ∈ sectorV0 ω) ∧
        (discreteStiffnessMatrix ω Φ).PosDef ∧
        (discreteMassMatrix ω Φ).PosDef ∧
        ∀ p : Fin 2, 0 < discreteGalerkinEigenvalue ω Φ hli p ∧
          IsDiscreteSectorEigenpair ω (Submodule.span ℝ (Set.range Φ))
            (discreteGalerkinEigenvalue ω Φ hli p) (discreteGalerkinEigenmode ω Φ hli p) :=
  exists_discreteSectorGalerkin_witness hω 2

end Papers.arxiv_2402_16589
