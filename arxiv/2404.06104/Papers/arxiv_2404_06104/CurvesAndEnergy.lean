module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.SingularMetric
public import PaperLib.Geometry.RiemannianMetric.SingularPseudoDist
public import TauCeti.Geometry.Manifold.PiecewisePath
public import TauCeti.Geometry.Manifold.Riemannian.Energy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Piecewise `C^1` Curves, Pseudolength, and Energy

This module formalizes curve operations, piecewise `C^1` curves in open subsets `U : Opens E`,
pseudolength, energy, and Euclidean displacement bounds for Section 2.1 of `arXiv:2404.06104`,
reusing `TauCeti.Manifold.IsPiecewiseContMDiffOn`, `Manifold.SingularRiemannianMetric.pseudoLength`,
`Manifold.SingularRiemannianMetric.curveEnergy`, `Manifold.SingularRiemannianMetric.concatPath`,
and `Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace`.

## Main declarations

- `reverseCurve`, `isPiecewiseContMDiffOn_reverse`, `isPiecewiseContMDiffOn_const`,
  `lineCurve`, `lineCurveOpens`, `isPiecewiseContMDiffOn_lineCurveOpens`,
  `exists_isPiecewiseContMDiffOn_of_joinedIn`.
- `curveEnergy_reverse`, `curveEnergy_eq_two_mul_tauCeti_energy`,
  `norm_sub_le_pseudoLength_ofEuclidean`, `norm_sub_le_pseudoLength_ofEuclideanOpens`.

## Formalization notes

None in this module; see `Papers/arxiv_2404_06104/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold NNReal

noncomputable section

section BasicCurves

/-- Reverse parameterization `t ↦ γ (1 - t)` of a curve on `[0, 1]`. -/
def reverseCurve {α : Type*} (γ : ℝ → α) (t : ℝ) : α := γ (1 - t)

lemma reverseCurve_def {α : Type*} (γ : ℝ → α) :
    reverseCurve γ = fun t ↦ γ (1 - t) := by
  rfl

lemma reverseCurve_apply {α : Type*} (γ : ℝ → α) (t : ℝ) :
    reverseCurve γ t = γ (1 - t) := by
  rfl

@[simp] lemma reverseCurve_zero {α : Type*} (γ : ℝ → α) : reverseCurve γ 0 = γ 1 := by
  simp [reverseCurve]

@[simp] lemma reverseCurve_one {α : Type*} (γ : ℝ → α) : reverseCurve γ 1 = γ 0 := by
  simp [reverseCurve]

/-- Time reversal preserves piecewise `C^m` regularity on `[0, 1]`. -/
theorem isPiecewiseContMDiffOn_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞ω} {γ : ℝ → M} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ 0 1) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I m (reverseCurve γ) 0 1 := by
  have hfun : (fun t : ℝ ↦ γ (0 + 1 - t)) = reverseCurve γ :=
    funext fun t ↦ by rw [zero_add]; rfl
  exact hfun ▸ Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_rev hγ

/-- Constant curves in any charted space are piecewise `C^1` whenever `a < b`. -/
theorem isPiecewiseContMDiffOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (x : M) {a b : ℝ} (hab : a < b) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (fun _ : ℝ ↦ x) a b :=
  .of_contMDiffOn hab contMDiffOn_const

end BasicCurves

section LineCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear segment curve `t ↦ x + t • (y - x)` from `x` to `y` in `E`. -/
def lineCurve (x y : E) (t : ℝ) : E := x + t • (y - x)

@[simp] lemma lineCurve_zero (x y : E) : lineCurve x y 0 = x := by simp [lineCurve]
@[simp] lemma lineCurve_one (x y : E) : lineCurve x y 1 = y := by simp [lineCurve]

lemma lineCurve_def (x y : E) (t : ℝ) : lineCurve x y t = x + t • (y - x) := by rfl

lemma hasDerivAt_lineCurve (x y : E) (t : ℝ) : HasDerivAt (lineCurve x y) (y - x) t := by
  have hfun : lineCurve x y = fun s ↦ x + s • (y - x) := funext (lineCurve_def x y)
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x

lemma contDiff_lineCurve (x y : E) {k : ℕ∞ω} : ContDiff ℝ k (lineCurve x y) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Segment curve valued in `U : TopologicalSpace.Opens E` when the segment `[x, y]` lies in `U`. -/
def lineCurveOpens (U : TopologicalSpace.Opens E) {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve x y t ∈ U) (t : ℝ) : U :=
  let _ := Classical.propDecidable
  if h : lineCurve x y t ∈ U then ⟨lineCurve x y t, h⟩
  else ⟨x, by simpa [lineCurve] using hseg 0 ⟨le_rfl, zero_le_one⟩⟩

@[simp]
lemma lineCurveOpens_coe_of_mem (U : TopologicalSpace.Opens E) {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve x y t ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (lineCurveOpens U hseg t : E) = lineCurve x y t := by
  let _ := Classical.propDecidable
  simp [lineCurveOpens, hseg t ht]

@[simp]
lemma lineCurveOpens_zero (U : TopologicalSpace.Opens E) {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve x y t ∈ U) :
    lineCurveOpens U hseg 0 = ⟨x, by simpa [lineCurve] using hseg 0 ⟨le_rfl, zero_le_one⟩⟩ := by
  ext
  rw [lineCurveOpens_coe_of_mem U hseg ⟨le_rfl, zero_le_one⟩, lineCurve_zero]

@[simp]
lemma lineCurveOpens_one (U : TopologicalSpace.Opens E) {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve x y t ∈ U) :
    lineCurveOpens U hseg 1 = ⟨y, by simpa [lineCurve] using hseg 1 ⟨zero_le_one, le_rfl⟩⟩ := by
  ext
  rw [lineCurveOpens_coe_of_mem U hseg ⟨zero_le_one, le_rfl⟩, lineCurve_one]

theorem isPiecewiseContMDiffOn_lineCurveOpens (U : TopologicalSpace.Opens E) {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve x y t ∈ U) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (lineCurveOpens U hseg) 0 1 := by
  refine .of_contMDiffOn zero_lt_one fun t ht ↦ ?_
  have htU : lineCurve x y t ∈ U := hseg t ht
  have hev : (Subtype.val ∘ lineCurveOpens U hseg) =ᶠ[𝓝 t] lineCurve x y := by
    filter_upwards [(U.isOpen.preimage (contDiff_lineCurve (k := 0) x y).continuous).mem_nhds
      htU] with s hs
    let _ := Classical.propDecidable
    simp [lineCurveOpens, show lineCurve x y s ∈ U from hs]
  have hamb : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      (Subtype.val ∘ lineCurveOpens U hseg) (Icc 0 1) t :=
    (((contDiff_lineCurve x y).contMDiff (n := 1) t).contMDiffWithinAt).congr_of_eventuallyEq
      (nhdsWithin_le_nhds hev) (lineCurveOpens_coe_of_mem U hseg ht)
  exact (TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff U (lineCurveOpens U hseg) (Icc 0 1) t).1 hamb

/-- In any open subset `U : Opens E`, two points joined in `U` can be joined by a piecewise `C^1`
curve in `U` on `[0, 1]`. -/
theorem exists_isPiecewiseContMDiffOn_of_joinedIn (U : TopologicalSpace.Opens E) {x y : U}
    (hjoin : JoinedIn (U : Set E) x.1 y.1) :
    ∃ γ : ℝ → U, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 ∧
      γ 0 = x ∧ γ 1 = y := by
  let V : TopologicalSpace.Opens E :=
    ⟨pathComponentIn (U : Set E) x.1, U.isOpen.pathComponentIn x.1⟩
  have _ : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn x.2)
  obtain ⟨γ₀, hγ₀, h0, h1⟩ := Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace
    (I := 𝓘(ℝ, E)) (⟨x.1, mem_pathComponentIn_self x.2⟩ : V) (⟨y.1, hjoin⟩ : V)
  let γ : ℝ → U := fun t ↦ ⟨(γ₀ t).1, pathComponentIn_subset (γ₀ t).2⟩
  have hpc : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 := by
    refine hγ₀.induction_on
      (P := fun u v ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ u v)
      (fun u v huv hpiece ↦ .of_contMDiffOn huv fun t ht ↦ ?_)
      (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2)
    have hval : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
        (Subtype.val ∘ γ₀) (Icc u v) t :=
      (TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff V γ₀ (Icc u v) t).2 (hpiece t ht)
    have heq : (Subtype.val ∘ γ) = (Subtype.val ∘ γ₀) := rfl
    exact (TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff U γ (Icc u v) t).1 (heq ▸ hval)
  exact ⟨γ, hpc, Subtype.ext (congrArg (fun z : V ↦ (z : E)) h0),
    Subtype.ext (congrArg (fun z : V ↦ (z : E)) h1)⟩

end LineCurves

section EnergyAndLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [IsManifold I 1 M] in
private lemma mfderiv_comp_sub_left_one (γ : ℝ → M) (d t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (d - s)) t 1 = -(mfderiv 𝓘(ℝ, ℝ) I γ (d - t) 1) := by
  let φ : ℝ → ℝ := fun s ↦ d - s
  have hφ : HasDerivAt φ (-1) t := by simpa [φ] using (hasDerivAt_id t).const_sub d
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (d - t)
  · have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) t hγ
      hφ.differentiableAt.mdifferentiableAt
    have hφ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t 1 = -1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ φ t 1 = -1
      rw [hφ.hasFDerivAt.fderiv]
      simp
    change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t 1 = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hφ_mf]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) I γ (d - t)) 1
  · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ φ) t := fun hcomp ↦ by
      have heq : (γ ∘ φ) ∘ φ = γ := funext fun u ↦ by simp [φ]
      have hφ_at : φ (d - t) = t := by simp [φ]
      have hback : MDifferentiableAt 𝓘(ℝ, ℝ) I ((γ ∘ φ) ∘ φ) (d - t) :=
        (hφ_at ▸ hcomp).comp (d - t)
          ((differentiableAt_const d).sub differentiableAt_id).mdifferentiableAt
      rw [heq] at hback
      exact hγ hback
    change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t 1 = _
    rw [mfderiv_zero_of_not_mdifferentiableAt hnot, mfderiv_zero_of_not_mdifferentiableAt hγ]
    simp

/-- Time reversal preserves `curveEnergy` on `[0, 1]`. -/
theorem curveEnergy_reverse {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M)
    (γ : ℝ → M) :
    g.curveEnergy (reverseCurve γ) 0 1 = g.curveEnergy γ 0 1 := by
  rw [Manifold.SingularRiemannianMetric.curveEnergy_def,
    Manifold.SingularRiemannianMetric.curveEnergy_def,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hpt : ∀ t, g.form (reverseCurve γ t) (mfderiv 𝓘(ℝ, ℝ) I (reverseCurve γ) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I (reverseCurve γ) t 1) =
      g.form (γ (1 - t)) (mfderiv 𝓘(ℝ, ℝ) I γ (1 - t) 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ (1 - t) 1) := fun t ↦ by
    change g.form (γ (1 - t)) (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (1 - s)) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (1 - s)) t 1) = _
    simp only [mfderiv_comp_sub_left_one, map_neg, neg_apply, neg_neg]
  simp_rw [hpt]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun u ↦ g.form (γ u) (mfderiv 𝓘(ℝ, ℝ) I γ u 1) (mfderiv 𝓘(ℝ, ℝ) I γ u 1)) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)

/-- Comparison with `TauCeti.Manifold.energy`: for an inner product space with `ofEuclidean`,
`curveEnergy` equals `2 * TauCeti.Manifold.energy` on `[a, b]` (`a ≤ b`). -/
theorem curveEnergy_eq_two_mul_tauCeti_energy {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (k : ℕ∞ω) (γ : ℝ → F) {a b : ℝ} (hab : a ≤ b) :
    (ofEuclidean F k).curveEnergy γ a b = 2 * TauCeti.Manifold.energy 𝓘(ℝ, F) γ a b := by
  rw [Manifold.SingularRiemannianMetric.curveEnergy_def, TauCeti.Manifold.energy_def,
    mul_div_cancel₀ _ two_ne_zero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ofEuclidean_form, real_inner_self_eq_norm_sq, norm_tangentSpace_vectorSpace (x := γ s),
    TauCeti.Manifold.curveVelocity_apply]
  rfl

/-- Total Euclidean displacement `‖γ b - γ a‖` is bounded above by the Euclidean pseudolength
of any piecewise `C^1` curve `γ` in `F`. -/
theorem norm_sub_le_pseudoLength_ofEuclidean {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {k : ℕ∞ω} {γ : ℝ → F} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, F) 1 γ a b) :
    ‖γ b - γ a‖ ≤ (ofEuclidean F k).pseudoLength γ a b := by
  have hmain : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, F) 1 γ a b ∧
      ‖γ b - γ a‖ ≤ (ofEuclidean F k).pseudoLength γ a b := by
    refine hγ.induction_on
      (P := fun u v ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, F) 1 γ u v ∧
        ‖γ v - γ u‖ ≤ (ofEuclidean F k).pseudoLength γ u v)
      (fun u v huv hpiece ↦ ⟨.of_contMDiffOn huv hpiece, ?_⟩)
      (fun u m v hum hmv ih1 ih2 ↦ ⟨ih1.1.trans ih2.1, ?_⟩)
    · by_cases hzero : γ v - γ u = 0
      · rw [hzero, norm_zero]
        exact Manifold.SingularRiemannianMetric.pseudoLength_nonneg _ _ _ _
      · have hnorm_pos : 0 < ‖γ v - γ u‖ := norm_pos_iff.mpr hzero
        let w : F := (‖γ v - γ u‖⁻¹ : ℝ) • (γ v - γ u)
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hinner_eq : inner ℝ w (γ v - γ u) = ‖γ v - γ u‖ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        let φ : ℝ → ℝ := fun t ↦ inner ℝ w (γ t)
        have hγ_cd : ContDiffOn ℝ 1 γ (Icc u v) := contMDiffOn_iff_contDiffOn.1 hpiece
        have hφ_cd : ContDiffOn ℝ 1 φ (Icc u v) :=
          (innerSL ℝ w).contDiff.comp_contDiffOn hγ_cd
        have hftc : ∫ s in u..v, derivWithin φ (Icc u v) s = φ v - φ u :=
          intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hφ_cd huv.le
        have hderiv_eq : EqOn (derivWithin φ (Icc u v))
            (fun s ↦ inner ℝ w (deriv γ s)) (Ioo u v) := fun s hs ↦ by
          have hγ_diff : DifferentiableAt ℝ γ s :=
            (hγ_cd.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
          have hφ_has : HasDerivAt φ (inner ℝ w (deriv γ s)) s := by
            simpa only [inner_zero_left, add_zero] using
              (HasDerivAt.inner ℝ (hasDerivAt_const s w) hγ_diff.hasDerivAt)
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), hφ_has.deriv]
        have hint_inner : IntervalIntegrable (fun s ↦ inner ℝ w (deriv γ s)) volume u v := by
          have hcont_d : ContinuousOn (derivWithin γ (Icc u v)) (Icc u v) := by
            have hfd : ContinuousOn (fderivWithin ℝ γ (Icc u v)) (Icc u v) :=
              (hγ_cd.fderivWithin (uniqueDiffOn_Icc huv) (m := 0) le_rfl).continuousOn
            have hfun : derivWithin γ (Icc u v) = fun s ↦ fderivWithin ℝ γ (Icc u v) s 1 := by
              ext s; rw [fderivWithin_derivWithin]
            rw [hfun]
            exact hfd.clm_apply continuousOn_const
          have hcont_in : ContinuousOn
              (fun s ↦ inner ℝ w (derivWithin γ (Icc u v) s)) (Icc u v) :=
            continuous_inner.comp_continuousOn (continuousOn_const.prodMk hcont_d)
          refine (ContinuousOn.intervalIntegrable (μ := volume)
            (uIcc_of_le huv.le ▸ hcont_in)).congr_uIoo fun s hs ↦ ?_
          rw [uIoo_of_le huv.le] at hs
          rw [uIcc_of_le huv.le, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
        have hint_seminorm : IntervalIntegrable (fun s ↦
            (ofEuclidean F k).seminorm (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1)) volume u v := by
          have hi := (ofEuclidean F k).integrableOn_seminorm_of_isPiecewiseContMDiffOn
            (.of_contMDiffOn huv hpiece)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le]
          exact hi.mono_set Ioc_subset_Icc_self
        calc ‖γ v - γ u‖
          _ = φ v - φ u := by simpa [φ, inner_sub_right] using hinner_eq.symm
          _ = ∫ s in u..v, derivWithin φ (Icc u v) s := hftc.symm
          _ = ∫ s in u..v, inner ℝ w (deriv γ s) :=
              intervalIntegral.integral_congr_uIoo (uIoo_of_le huv.le ▸ hderiv_eq)
          _ ≤ ∫ s in u..v,
                (ofEuclidean F k).seminorm (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1) := by
              refine intervalIntegral.integral_mono_on huv.le hint_inner hint_seminorm fun s _ ↦ ?_
              rw [ofEuclidean_seminorm]
              calc inner ℝ w (deriv γ s)
                _ ≤ ‖w‖ * ‖deriv γ s‖ := real_inner_le_norm _ _
                _ = ‖deriv γ s‖ := by rw [hw_norm, one_mul]
                _ = ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ s)
                      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1)‖ := by
                    rw [mfderiv_eq_fderiv]; rfl
          _ = (ofEuclidean F k).pseudoLength γ u v := by
              rw [Manifold.SingularRiemannianMetric.pseudoLength_def,
                integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le huv.le]
    · calc ‖γ v - γ u‖
        _ = ‖(γ v - γ m) + (γ m - γ u)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖γ v - γ m‖ + ‖γ m - γ u‖ := norm_add_le _ _
        _ ≤ (ofEuclidean F k).pseudoLength γ m v + (ofEuclidean F k).pseudoLength γ u m :=
            add_le_add ih2.2 ih1.2
        _ = (ofEuclidean F k).pseudoLength γ u m + (ofEuclidean F k).pseudoLength γ m v :=
            add_comm _ _
        _ = (ofEuclidean F k).pseudoLength γ u v :=
            (ofEuclidean F k).pseudoLength_add ih1.1 ih2.1
  exact hmain.2

/-- Total Euclidean displacement `‖(γ b : F) - (γ a : F)‖` is bounded above by the Euclidean
pseudolength of any piecewise `C^1` curve `γ` valued in `U : TopologicalSpace.Opens F`. -/
theorem norm_sub_le_pseudoLength_ofEuclideanOpens {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : TopologicalSpace.Opens F) {k : ℕ∞ω} {γ : ℝ → U} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, F) 1 γ a b) :
    ‖(γ b : F) - (γ a : F)‖ ≤ (ofEuclideanOpens U k).pseudoLength γ a b := by
  have hlen : (ofEuclideanOpens U k).pseudoLength γ a b =
      (ofEuclidean F k).pseudoLength (Subtype.val ∘ γ) a b := by
    rw [Manifold.SingularRiemannianMetric.pseudoLength_def,
      Manifold.SingularRiemannianMetric.pseudoLength_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [ofEuclideanOpens_seminorm, ofEuclidean_seminorm]
    change ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t 1)‖ =
      ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t : F)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ((Subtype.val : U → F) ∘ γ) t 1)‖
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
    rfl
  rw [hlen]
  exact norm_sub_le_pseudoLength_ofEuclidean
    (Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ
      (contMDiff_subtype_val.of_le le_top))

end EnergyAndLength

end

end Papers.arxiv_2404_06104
