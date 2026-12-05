module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.Defs
public import TauCeti.Analysis.Sobolev.W1p.Convex
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical $W^{1,\infty}(\Omega)$ Multipliers and Scalar-Times-Measure Operations

This module develops the pointwise continuous representative, Banach-algebra multiplication, and
interior smooth mollification on $W^{1,\infty}(\Omega)$ together with scalar multiplication of
vector and signed Radon measures, providing the multiplier infrastructure for Section 2.2
(lines 747–890) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended
Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under
standard Lean axioms.

## Main declarations

- **Canonical $W^{1,\infty}(\Omega)$ representative and algebra**: `w1pTopRep`, `w1pTopConst`,
  `w1pTopOne`, `w1pTopMul`, `w1pTopOfBoundedLipschitz`, and
  `isBoundedLipschitzOn_of_contDiff_hasCompactSupport`.
- **Scalar-times-measure operations**: `smulVectorMeasure`, `signedSmul`, `integrable_w1pTopRep`,
  `variation_smulVectorMeasure`, `integral_innerSL_smulVectorMeasure`,
  `smulVectorMeasure_smulVectorMeasure`, `integral_signedSmul`, and `signedSmul_signedSmul`.
- **Interior mollification of $W^{1,\infty}(\Omega)$ multipliers**: `IsStandardMollifier`,
  `exists_isStandardMollifier`, `scaledMollifier`, `mollifyOn`, `contDiff_mollifyOn`,
  `tendstoUniformlyOn_mollifyOn`, and `norm_gradient_mollifyOn_w1pTopRep_le`.

## Source correspondence

- Lines 517–523 and 747–889 (Section 2.1 and Section 2.2, Theorem 2.7 `\label{productrule}` and
  Corollary 2.9 `\label{cor:normaltrace_lipschitz_extension}`): continuous representative,
  pointwise product, and interior mollification of $W^{1,\infty}(\Omega)$ test functions
  (`w1pTopRep`, `w1pTopConst`, `w1pTopOne`, `w1pTopMul`, `w1pTopOfBoundedLipschitz`,
  `IsStandardMollifier`, `scaledMollifier`, `mollifyOn`) and Radon-measure multiplication
  $\phi\mathbf{F}$ and $\phi\,\mathrm{div}\,\mathbf{F}$ (`smulVectorMeasure`, `signedSmul`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ContDiff ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Continuous representative and algebra of $W^{1,\infty}(\Omega)$ -/

section W1pTopRepresentative
variable {n : ℕ}

/-- Extending a function that is continuous on an open set `Ω ⊆ ℝ^n` by `0` outside `Ω` yields a
Borel-measurable function on `ℝ^n`. -/
theorem measurable_indicator_of_continuousOn_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {φ : Euc (Fin n) → E} (hφ : ContinuousOn φ Ω) :
    Measurable (Ω.indicator φ) := by
  have hrest : Measurable (Ω.domRestrict φ) := hφ.domRestrict.measurable
  have hemb : MeasurableEmbedding (Subtype.val : Ω → Euc (Fin n)) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  intro t ht
  have hsplit : Ω.indicator φ ⁻¹' t =
      (Ω.indicator φ ⁻¹' t ∩ Ω) ∪ (Ω.indicator φ ⁻¹' t ∩ Ωᶜ) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  have h1 : Ω.indicator φ ⁻¹' t ∩ Ω =
      (Subtype.val : Ω → Euc (Fin n)) '' (Ω.domRestrict φ ⁻¹' t) := by
    ext x; constructor
    · rintro ⟨hxt, hxΩ⟩
      exact ⟨⟨x, hxΩ⟩, by simpa [Set.domRestrict, indicator_of_mem hxΩ] using hxt, rfl⟩
    · rintro ⟨⟨y, hyΩ⟩, hyt, rfl⟩
      exact ⟨by simpa [Set.domRestrict, indicator_of_mem hyΩ] using hyt, hyΩ⟩
  rw [hsplit, h1]
  refine (hemb.measurableSet_image.mpr (hrest ht)).union ?_
  by_cases h0 : (0 : E) ∈ t
  · convert hΩ.measurableSet.compl using 1
    ext x; by_cases hx : x ∈ Ω <;> simp [hx, h0, indicator_of_notMem]
  · convert MeasurableSet.empty using 1
    ext x; by_cases hx : x ∈ Ω <;> simp [hx, h0, indicator_of_notMem]

/-- The canonical pointwise representative of $u \in W^{1,\infty}(\Omega)$, equal on $\Omega$ to
its precise representative and extended by `0` outside $\Omega$. -/
noncomputable def w1pTopRep (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    Euc (Fin n) → ℝ :=
  (Ω : Set (Euc (Fin n))).indicator
    (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u))

/-- Definitional equality for `w1pTopRep`. -/
theorem w1pTopRep_def (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω u = (Ω : Set (Euc (Fin n))).indicator
      (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u)) := (rfl)

theorem w1pTopRep_of_mem (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤)
    {x : Euc (Fin n)} (hx : x ∈ Ω) :
    w1pTopRep Ω u x =
      TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u) x :=
  indicator_of_mem hx _

theorem w1pTopRep_of_notMem (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤)
    {x : Euc (Fin n)} (hx : x ∉ (Ω : Set (Euc (Fin n)))) :
    w1pTopRep Ω u x = 0 :=
  indicator_of_notMem hx _

/-- `w1pTopRep Ω u` is continuous on `Ω`. -/
theorem continuousOn_w1pTopRep (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    ContinuousOn (w1pTopRep Ω u) (Ω : Set (Euc (Fin n))) :=
  (TauCeti.W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) u).congr
    fun _ hx ↦ indicator_of_mem hx _

/-- `w1pTopRep Ω u` is Borel measurable on all of $\mathbb{R}^n$. -/
theorem measurable_w1pTopRep (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    Measurable (w1pTopRep Ω u) := by
  have hind : (Ω : Set (Euc (Fin n))).indicator (w1pTopRep Ω u) = w1pTopRep Ω u := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx, w1pTopRep_of_notMem]
  rw [← hind]
  exact measurable_indicator_of_continuousOn_open Ω.isOpen (continuousOn_w1pTopRep Ω u)

/-- Pointwise uniform bound on `w1pTopRep Ω u` across $\mathbb{R}^n$. -/
theorem abs_w1pTopRep_le (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤)
    (x : Euc (Fin n)) : |w1pTopRep Ω u x| ≤ ‖TauCeti.W1p.value u‖ := by
  by_cases hx : x ∈ Ω
  · rw [w1pTopRep_of_mem Ω u hx, ← Real.norm_eq_abs]
    exact TauCeti.W1p.norm_preciseRepresentative_le u hx
  · rw [w1pTopRep_of_notMem Ω u hx, abs_zero]
    exact norm_nonneg _

/-- `w1pTopRep Ω u` agrees almost everywhere on `Ω` with `TauCeti.W1p.value u`. -/
theorem ae_eq_w1pTopRep (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] w1pTopRep Ω u := by
  filter_upwards [TauCeti.W1p.ae_eq_preciseRepresentative u,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans (w1pTopRep_of_mem Ω u hxΩ).symm

/-- Two elements of $W^{1,\infty}(\Omega)$ with equal canonical representatives on $\Omega$ are
equal. -/
theorem w1pTop_ext_w1pTopRep {Ω : Opens (Euc (Fin n))} {u v : TauCeti.W1p volume Ω ⊤}
    (h : EqOn (w1pTopRep Ω u) (w1pTopRep Ω v) (Ω : Set (Euc (Fin n)))) : u = v := by
  refine TauCeti.W1p.ext_value (Lp.ext_iff.mpr ?_)
  filter_upwards [ae_eq_w1pTopRep Ω u, ae_eq_w1pTopRep Ω v,
    ae_restrict_mem Ω.isOpen.measurableSet] with _ hu hv hxΩ
  exact hu.trans ((h hxΩ).trans hv.symm)

/-- Any continuous representative on `Ω` of `u : W1p volume Ω ⊤` coincides everywhere on `Ω`
with `w1pTopRep Ω u`. -/
theorem eqOn_w1pTopRep_of_continuousOn_ae_eq (Ω : Opens (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) {φ : Euc (Fin n) → ℝ}
    (hφ : ContinuousOn φ (Ω : Set (Euc (Fin n))))
    (hae : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] φ) :
    EqOn (w1pTopRep Ω u) φ (Ω : Set (Euc (Fin n))) := fun _ hx ↦
  (w1pTopRep_of_mem Ω u hx).trans <|
    TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
      (TauCeti.W1p.hasWeakFDerivOn u).locallyIntegrableOn hae hφ hx

/-- `w1pTopRep Ω u` is Lipschitz with constant `‖TauCeti.W1p.gradient u‖₊` on every convex subset
of `Ω`. -/
theorem lipschitzOnWith_w1pTopRep_of_convex (Ω : Opens (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) {s : Set (Euc (Fin n))} (hs : Convex ℝ s)
    (hsΩ : s ⊆ (Ω : Set (Euc (Fin n)))) :
    LipschitzOnWith ‖TauCeti.W1p.gradient u‖₊ (w1pTopRep Ω u) s := fun _ hx _ hy ↦ by
  rw [w1pTopRep_of_mem Ω u (hsΩ hx), w1pTopRep_of_mem Ω u (hsΩ hy)]
  exact TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex u hs hsΩ hx hy

@[simp] theorem w1pTopRep_zero (Ω : Opens (Euc (Fin n))) :
    w1pTopRep Ω (0 : TauCeti.W1p volume Ω ⊤) = 0 := by
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω ⊤) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have heq : EqOn (w1pTopRep Ω 0) 0 (Ω : Set (Euc (Fin n))) :=
    eqOn_w1pTopRep_of_continuousOn_ae_eq Ω 0 continuousOn_const
      (hv0 ▸ Lp.coeFn_zero _ _ _)
  ext x; by_cases hx : x ∈ Ω
  · exact heq hx
  · simp [w1pTopRep_of_notMem Ω 0 hx]

@[simp] theorem w1pTopRep_add (Ω : Opens (Euc (Fin n))) (u v : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω (u + v) = w1pTopRep Ω u + w1pTopRep Ω v := by
  have hae : TauCeti.W1p.value (u + v) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      w1pTopRep Ω u + w1pTopRep Ω v :=
    (TauCeti.W1p.value_add_ae u v).trans ((ae_eq_w1pTopRep Ω u).add (ae_eq_w1pTopRep Ω v))
  have heq := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω (u + v)
    ((continuousOn_w1pTopRep Ω u).add (continuousOn_w1pTopRep Ω v)) hae
  ext x; by_cases hx : x ∈ Ω
  · exact heq hx
  · simp [w1pTopRep_of_notMem _ _ hx]

@[simp] theorem w1pTopRep_smul (Ω : Opens (Euc (Fin n))) (c : ℝ) (u : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω (c • u) = c • w1pTopRep Ω u := by
  have hae : TauCeti.W1p.value (c • u) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      c • w1pTopRep Ω u :=
    (TauCeti.W1p.value_smul_ae c u).trans ((ae_eq_w1pTopRep Ω u).const_smul c)
  have heq := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω (c • u)
    ((continuousOn_w1pTopRep Ω u).const_smul c) hae
  ext x; by_cases hx : x ∈ Ω
  · exact heq hx
  · simp [w1pTopRep_of_notMem _ _ hx]

@[simp] theorem w1pTopRep_neg (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω (-u) = -w1pTopRep Ω u := by
  simpa using w1pTopRep_smul Ω (-1 : ℝ) u

@[simp] theorem w1pTopRep_sub (Ω : Opens (Euc (Fin n))) (u v : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω (u - v) = w1pTopRep Ω u - w1pTopRep Ω v := by
  rw [sub_eq_add_neg, w1pTopRep_add, w1pTopRep_neg, ← sub_eq_add_neg]

/-- The constant function `c` on an arbitrary open set `Ω` (possibly of infinite Lebesgue measure)
as an element of $W^{1,\infty}(\Omega)$ with zero weak gradient. -/
noncomputable def w1pTopConst (Ω : Opens (Euc (Fin n))) (c : ℝ) : TauCeti.W1p volume Ω ⊤ :=
  TauCeti.W1p.mk ((memLp_top_const (μ := volume.restrict (Ω : Set (Euc (Fin n)))) c).toLp _) 0 <| by
    have h0 : TauCeti.HasWeakFDerivOn volume Ω (fun _ : Euc (Fin n) ↦ c) 0 :=
      TauCeti.hasWeakFDerivOn_iff.mpr fun _ ↦ TauCeti.hasWeakLineDerivOn_const c
    refine (h0.congr_ae (MemLp.coeFn_toLp _).symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (Euc (Fin n)) ⊤
      (volume.restrict (Ω : Set (Euc (Fin n))))] with x hx
    rw [hx]; simp

/-- The unit constant function $\mathbf{1}_\Omega \in W^{1,\infty}(\Omega)$ on any open set
$\Omega \subseteq \mathbb{R}^n$. -/
noncomputable def w1pTopOne (Ω : Opens (Euc (Fin n))) : TauCeti.W1p volume Ω ⊤ :=
  w1pTopConst Ω 1

@[simp] theorem gradient_w1pTopConst (Ω : Opens (Euc (Fin n))) (c : ℝ) :
    TauCeti.W1p.gradient (w1pTopConst Ω c) = 0 :=
  TauCeti.W1p.gradient_mk _ _ _

@[simp] theorem gradient_w1pTopOne (Ω : Opens (Euc (Fin n))) :
    TauCeti.W1p.gradient (w1pTopOne Ω) = 0 :=
  gradient_w1pTopConst Ω 1

@[simp] theorem w1pTopRep_w1pTopConst (Ω : Opens (Euc (Fin n))) (c : ℝ) :
    w1pTopRep Ω (w1pTopConst Ω c) = (Ω : Set (Euc (Fin n))).indicator (fun _ ↦ c) := by
  have hae : TauCeti.W1p.value (w1pTopConst Ω c) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      fun _ ↦ c := by
    rw [w1pTopConst, TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _
  have heq := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω (w1pTopConst Ω c) continuousOn_const hae
  ext x; by_cases hx : x ∈ Ω
  · exact (heq hx).trans (indicator_of_mem hx (fun _ ↦ c)).symm
  · simp [w1pTopRep_of_notMem _ _ hx, hx]

@[simp] theorem w1pTopRep_w1pTopOne (Ω : Opens (Euc (Fin n))) :
    w1pTopRep Ω (w1pTopOne Ω) = (Ω : Set (Euc (Fin n))).indicator 1 :=
  w1pTopRep_w1pTopConst Ω 1

private lemma hasWeakFDerivOn_w1pTopRep_mul (Ω : Opens (Euc (Fin n)))
    (u v : TauCeti.W1p volume Ω ⊤) :
    TauCeti.HasWeakFDerivOn volume Ω (w1pTopRep Ω u * w1pTopRep Ω v)
      (fun x ↦ innerSL ℝ (w1pTopRep Ω u x • TauCeti.W1p.gradient v x +
        w1pTopRep Ω v x • TauCeti.W1p.gradient u x)) := by
  refine TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure.mpr fun V hVc hVΩ ↦ ?_
  have hsub : (V : Set (Euc (Fin n))) ⊆ Ω := subset_closure.trans hVΩ
  obtain ⟨K, hK⟩ :=
    TauCeti.W1p.exists_lipschitzOnWith_preciseRepresentative_of_isCompact u hVc hVΩ
  have hLip : LipschitzOnWith K (w1pTopRep Ω u) V := fun _ hx _ hy ↦ by
    rw [w1pTopRep_of_mem Ω u (hsub hx), w1pTopRep_of_mem Ω u (hsub hy)]
    exact hK (subset_closure hx) (subset_closure hy)
  have hwu : TauCeti.HasWeakFDerivOn volume V (w1pTopRep Ω u)
      (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient u x)) :=
    ((TauCeti.W1p.hasWeakFDerivOn u).mono hsub).congr_ae
      (ae_restrict_of_ae_restrict_of_subset hsub (ae_eq_w1pTopRep Ω u))
  have hwfd : TauCeti.HasWeakFDerivOn volume V (w1pTopRep Ω u) (fderiv ℝ (w1pTopRep Ω u)) :=
    IsBoundedLipschitzOn.hasWeakFDerivOn_fderiv
      (isBoundedLipschitzOn_iff.mpr
        ⟨⟨‖TauCeti.W1p.value u‖, fun x _ ↦ abs_w1pTopRep_le Ω u x⟩, ⟨K, hLip⟩⟩)
  have hfderiv_ae : fderiv ℝ (w1pTopRep Ω u) =ᵐ[volume.restrict (V : Set (Euc (Fin n)))]
      fun x ↦ innerSL ℝ (TauCeti.W1p.gradient u x) := hwfd.ae_eq hwu
  have hwv : TauCeti.HasWeakFDerivOn volume V (w1pTopRep Ω v)
      (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient v x)) :=
    ((TauCeti.W1p.hasWeakFDerivOn v).mono hsub).congr_ae
      (ae_restrict_of_ae_restrict_of_subset hsub (ae_eq_w1pTopRep Ω v))
  obtain ⟨g, hg, hgu⟩ := hLip.extend_real
  have hline_ae (w : Euc (Fin n)) :
      (fun x ↦ lineDeriv ℝ (w1pTopRep Ω u) x w) =ᵐ[volume.restrict (V : Set (Euc (Fin n)))]
        fun x ↦ ⟪TauCeti.W1p.gradient u x, w⟫ := by
    have hdiff : ∀ᵐ x ∂volume.restrict (V : Set (Euc (Fin n))),
        DifferentiableAt ℝ g x := ae_restrict_of_ae hg.ae_differentiableAt
    filter_upwards [hdiff, hfderiv_ae, ae_restrict_mem V.isOpen.measurableSet] with x hdx hfx hxV
    have hev : g =ᶠ[𝓝 x] w1pTopRep Ω u :=
      Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy ↦ (hgu hy).symm
    have hdx' : DifferentiableAt ℝ (w1pTopRep Ω u) x := hdx.congr_of_eventuallyEq hev.symm
    rw [hdx'.lineDeriv_eq_fderiv, hfx, innerSL_apply_apply]
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun w ↦ ?_
  have hsmul := ((hwv.hasWeakLineDerivOn w).lipschitzOnWith_smul hLip)
  refine (hsmul.congr_ae (ae_of_all _ fun _ ↦ rfl)).congr_ae_deriv ?_
  filter_upwards [hline_ae w] with x hx
  simp only [innerSL_apply_apply, inner_add_left, real_inner_smul_left, hx, smul_eq_mul]
  ring

/-- Pointwise multiplication on $W^{1,\infty}(\Omega)$, making $W^{1,\infty}(\Omega)$ an algebra
satisfying the weak Leibniz rule. -/
noncomputable def w1pTopMul (Ω : Opens (Euc (Fin n))) (u v : TauCeti.W1p volume Ω ⊤) :
    TauCeti.W1p volume Ω ⊤ := by
  let μ := volume.restrict (Ω : Set (Euc (Fin n)))
  have hval : MemLp (w1pTopRep Ω u * w1pTopRep Ω v) ⊤ μ :=
    memLp_top_of_bound
      ((measurable_w1pTopRep Ω u).mul (measurable_w1pTopRep Ω v)).aestronglyMeasurable
      (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖) <| ae_of_all _ fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_w1pTopRep_le Ω u x) (abs_w1pTopRep_le Ω v x)
          (abs_nonneg _) (norm_nonneg _)
  have hgrad : MemLp (fun x ↦ w1pTopRep Ω u x • TauCeti.W1p.gradient v x +
      w1pTopRep Ω v x • TauCeti.W1p.gradient u x) ⊤ μ := by
    refine MemLp.add ?_ ?_
    · exact MemLp.smul (r := ⊤) (p := ⊤) (q := ⊤)
        (memLp_top_of_bound (measurable_w1pTopRep Ω u).aestronglyMeasurable
          ‖TauCeti.W1p.value u‖ (ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs] using abs_w1pTopRep_le Ω u x))
        (Lp.memLp (TauCeti.W1p.gradient v))
    · exact MemLp.smul (r := ⊤) (p := ⊤) (q := ⊤)
        (memLp_top_of_bound (measurable_w1pTopRep Ω v).aestronglyMeasurable
          ‖TauCeti.W1p.value v‖ (ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs] using abs_w1pTopRep_le Ω v x))
        (Lp.memLp (TauCeti.W1p.gradient u))
  refine TauCeti.W1p.mk (hval.toLp _) (hgrad.toLp _) ?_
  refine ((hasWeakFDerivOn_w1pTopRep_mul Ω u v).congr_ae hval.coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [hgrad.coeFn_toLp] with x hx
  rw [hx]

@[simp] theorem w1pTopRep_w1pTopMul (Ω : Opens (Euc (Fin n)))
    (u v : TauCeti.W1p volume Ω ⊤) :
    w1pTopRep Ω (w1pTopMul Ω u v) = w1pTopRep Ω u * w1pTopRep Ω v := by
  have hae : TauCeti.W1p.value (w1pTopMul Ω u v) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      w1pTopRep Ω u * w1pTopRep Ω v := by
    rw [w1pTopMul, TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _
  have heq := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω (w1pTopMul Ω u v)
    ((continuousOn_w1pTopRep Ω u).mul (continuousOn_w1pTopRep Ω v)) hae
  ext x; by_cases hx : x ∈ Ω
  · exact heq hx
  · simp [w1pTopRep_of_notMem _ _ hx]

/-- Weak Leibniz rule for `w1pTopMul`. -/
theorem gradient_w1pTopMul_ae (Ω : Opens (Euc (Fin n))) (u v : TauCeti.W1p volume Ω ⊤) :
    TauCeti.W1p.gradient (w1pTopMul Ω u v) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      fun x ↦ w1pTopRep Ω u x • TauCeti.W1p.gradient v x +
        w1pTopRep Ω v x • TauCeti.W1p.gradient u x := by
  rw [w1pTopMul, TauCeti.W1p.gradient_mk]; exact MemLp.coeFn_toLp _

/-- Essential supremum gradient bound for `w1pTopMul`. -/
theorem norm_gradient_w1pTopMul_le (Ω : Opens (Euc (Fin n))) (u v : TauCeti.W1p volume Ω ⊤) :
    ‖TauCeti.W1p.gradient (w1pTopMul Ω u v)‖ ≤
      ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient v‖ +
        ‖TauCeti.W1p.value v‖ * ‖TauCeti.W1p.gradient u‖ := by
  refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
  filter_upwards [gradient_w1pTopMul_ae Ω u v,
    Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient u),
    Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient v)] with x hx hgu hgv
  rw [hx]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_w1pTopRep_le Ω u x) hgv (norm_nonneg _) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_w1pTopRep_le Ω v x) hgu (norm_nonneg _) (norm_nonneg _)

/-- Canonical lift of a bounded Lipschitz function on $\Omega$ (`IsBoundedLipschitzOn`) to an
element of $W^{1,\infty}(\Omega)$. -/
noncomputable def w1pTopOfBoundedLipschitz (Ω : Opens (Euc (Fin n))) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) : TauCeti.W1p volume Ω ⊤ :=
  hφ.exists_w1p_top.choose

theorem value_w1pTopOfBoundedLipschitz_ae (Ω : Opens (Euc (Fin n))) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    TauCeti.W1p.value (w1pTopOfBoundedLipschitz Ω hφ) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      φ :=
  hφ.exists_w1p_top.choose_spec.1

theorem gradient_w1pTopOfBoundedLipschitz_ae (Ω : Opens (Euc (Fin n))) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    TauCeti.W1p.gradient (w1pTopOfBoundedLipschitz Ω hφ) =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))]
      gradient φ :=
  hφ.exists_w1p_top.choose_spec.2

@[simp] theorem w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator (Ω : Opens (Euc (Fin n)))
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    w1pTopRep Ω (w1pTopOfBoundedLipschitz Ω hφ) = (Ω : Set (Euc (Fin n))).indicator φ := by
  have heq := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω (w1pTopOfBoundedLipschitz Ω hφ)
    hφ.continuousOn (value_w1pTopOfBoundedLipschitz_ae Ω hφ)
  ext x; by_cases hx : x ∈ Ω
  · exact (heq hx).trans (indicator_of_mem hx φ).symm
  · simp [w1pTopRep_of_notMem _ _ hx, hx]

theorem w1pTopRep_w1pTopOfBoundedLipschitz_of_mem (Ω : Opens (Euc (Fin n)))
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    {x : Euc (Fin n)} (hx : x ∈ Ω) :
    w1pTopRep Ω (w1pTopOfBoundedLipschitz Ω hφ) x = φ x := by
  simp [hx]

theorem norm_value_w1pTopOfBoundedLipschitz_le (Ω : Opens (Euc (Fin n))) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Ω, |φ x| ≤ M) :
    ‖TauCeti.W1p.value (w1pTopOfBoundedLipschitz Ω hφ)‖ ≤ M := by
  refine Lp.norm_top_le_of_ae_bound hM0 ?_
  filter_upwards [value_w1pTopOfBoundedLipschitz_ae Ω hφ,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  simpa [hx, Real.norm_eq_abs] using hM x hxΩ

theorem norm_gradient_w1pTopOfBoundedLipschitz_le (Ω : Opens (Euc (Fin n))) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) {K : ℝ≥0}
    (hK : LipschitzOnWith K φ (Ω : Set (Euc (Fin n)))) :
    ‖TauCeti.W1p.gradient (w1pTopOfBoundedLipschitz Ω hφ)‖ ≤ K := by
  refine Lp.norm_top_le_of_ae_bound K.coe_nonneg ?_
  filter_upwards [gradient_w1pTopOfBoundedLipschitz_ae Ω hφ,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hxΩ) hK

theorem w1pTopOfBoundedLipschitz_add (Ω : Opens (Euc (Fin n))) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    (hψ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) ψ) :
    w1pTopOfBoundedLipschitz Ω (hφ.add hψ) =
      w1pTopOfBoundedLipschitz Ω hφ + w1pTopOfBoundedLipschitz Ω hψ :=
  w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]

theorem w1pTopOfBoundedLipschitz_smul (Ω : Opens (Euc (Fin n))) (c : ℝ) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    w1pTopOfBoundedLipschitz Ω (hφ.const_smul c) = c • w1pTopOfBoundedLipschitz Ω hφ :=
  w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]

theorem w1pTopOfBoundedLipschitz_mul (Ω : Opens (Euc (Fin n))) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    (hψ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) ψ) :
    w1pTopOfBoundedLipschitz Ω (hφ.mul hψ) =
      w1pTopMul Ω (w1pTopOfBoundedLipschitz Ω hφ) (w1pTopOfBoundedLipschitz Ω hψ) :=
  w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]

/-- Every compactly supported $C^1$ function on $\mathbb{R}^n$ is bounded and Lipschitz on every
subset of $\mathbb{R}^n$. -/
theorem isBoundedLipschitzOn_of_contDiff_hasCompactSupport (S : Set (Euc (Fin n)))
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    IsBoundedLipschitzOn S φ := by
  obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hts : tsupport (fderiv ℝ φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
    exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq]; simp)
  have hcf : HasCompactSupport (fderiv ℝ φ) :=
    hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _) hts
  obtain ⟨K, hK⟩ := (hφ.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    hcf.norm
  have hlip : LipschitzWith (Real.toNNReal K) φ := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable one_ne_zero) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hK ⟨x, rfl⟩).trans (le_max_left K 0)
  exact isBoundedLipschitzOn_iff.mpr ⟨⟨M, fun x _ ↦
      (Real.norm_eq_abs _).symm.trans_le (hM ⟨x, rfl⟩)⟩,
    ⟨Real.toNNReal K, hlip.lipschitzOnWith⟩⟩

end W1pTopRepresentative

/-! ### 2. Scalar multiplication of vector and signed measures -/

section SmulVectorMeasure
variable {n : ℕ}

/-- Multiplication $\phi \mathbf{F}$ of a vector measure `F` by a real-valued scalar function `φ`,
defined as `F.withDensity φ (ContinuousLinearMap.lsmul ℝ ℝ)`. -/
noncomputable def smulVectorMeasure (φ : Euc (Fin n) → ℝ) (F : VecM n) : VecM n :=
  F.withDensity φ (lsmul ℝ ℝ)

/-- Definitional equality for `smulVectorMeasure`. -/
theorem smulVectorMeasure_def (φ : Euc (Fin n) → ℝ) (F : VecM n) :
    smulVectorMeasure φ F = F.withDensity φ (lsmul ℝ ℝ) := (rfl)

/-- Multiplication $\phi \sigma$ of a signed measure `σ` by a real-valued scalar function `φ`. -/
noncomputable def signedSmul (φ : Euc (Fin n) → ℝ) (σ : SignM n) : SignM n :=
  σ.withDensity φ mulRR

/-- Definitional equality for `signedSmul`. -/
theorem signedSmul_def (φ : Euc (Fin n) → ℝ) (σ : SignM n) :
    signedSmul φ σ = σ.withDensity φ mulRR := (rfl)

/-- For any vector measure `μ` of finite variation, `w1pTopRep Ω u` is `μ`-integrable. -/
theorem integrable_w1pTopRep {V : Type*} [NormedAddCommGroup V]
    (μ : VectorMeasure (Euc (Fin n)) V) [IsFiniteMeasure μ.variation]
    (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    μ.Integrable (w1pTopRep Ω u) :=
  Integrable.of_bound (measurable_w1pTopRep Ω u).aestronglyMeasurable ‖TauCeti.W1p.value u‖
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (abs_w1pTopRep_le Ω u x))

theorem variation_smulVectorMeasure (F : VecM n) {φ : Euc (Fin n) → ℝ} (hφ : F.Integrable φ) :
    (smulVectorMeasure φ F).variation = F.variation.withDensity (fun x ↦ ‖φ x‖ₑ) := by
  rw [smulVectorMeasure_def,
    VectorMeasure.variation_withDensity hφ (fun c v ↦ by simp [nnNorm_smul]),
    VectorMeasure.variation_transpose_lsmul]

theorem variation_smulVectorMeasure_le (φ : Euc (Fin n) → ℝ) (F : VecM n) :
    (smulVectorMeasure φ F).variation ≤ F.variation.withDensity (fun x ↦ ‖φ x‖ₑ) := by
  by_cases hφ : F.Integrable φ
  · exact (variation_smulVectorMeasure F hφ).le
  · rw [smulVectorMeasure_def, VectorMeasure.withDensity_of_not_integrable hφ,
      VectorMeasure.variation_zero]
    exact Measure.zero_le _

theorem variation_smulVectorMeasure_le_smul (F : VecM n) {φ : Euc (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂F.variation, |φ x| ≤ M) :
    (smulVectorMeasure φ F).variation ≤ ENNReal.ofReal M • F.variation := by
  refine (variation_smulVectorMeasure_le φ F).trans ?_
  rw [← withDensity_const]
  refine withDensity_mono (hM.mono fun x hx ↦ ?_)
  dsimp only
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal hx

theorem isConcentratedOn_smulVectorMeasure {E : Set (Euc (Fin n))} (φ : Euc (Fin n) → ℝ)
    {F : VecM n} (hF : IsConcentratedOn F E) :
    IsConcentratedOn (smulVectorMeasure φ F) E := by
  rw [isConcentratedOn_iff] at hF ⊢
  refine nonpos_iff_eq_zero.mp <| ((variation_smulVectorMeasure_le φ F) Eᶜ).trans ?_
  by_cases hm : MeasurableSet Eᶜ
  · rw [withDensity_apply _ hm, Measure.restrict_eq_zero.mpr hF, lintegral_zero_measure]
  · obtain ⟨U, hEU, hUm, hU0⟩ := exists_measurable_superset_of_null hF
    exact ((measure_mono hEU).trans (by
      rw [withDensity_apply _ hUm, Measure.restrict_eq_zero.mpr hU0, lintegral_zero_measure]))

theorem support_variation_smulVectorMeasure_subset_tsupport (φ : Euc (Fin n) → ℝ) (F : VecM n) :
    Measure.support (smulVectorMeasure φ F).variation ⊆ tsupport φ := by
  refine Measure.support_subset_of_isClosed (isClosed_tsupport φ) (ae_iff.mpr ?_)
  refine nonpos_iff_eq_zero.mp <| ((variation_smulVectorMeasure_le φ F) (tsupport φ)ᶜ).trans_eq ?_
  rw [withDensity_apply _ (isClosed_tsupport φ).isOpen_compl.measurableSet,
    setLIntegral_congr_fun (g := 0) (isClosed_tsupport φ).isOpen_compl.measurableSet fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]]
  simp

theorem support_variation_smulVectorMeasure_subset_right (φ : Euc (Fin n) → ℝ) (F : VecM n) :
    Measure.support (smulVectorMeasure φ F).variation ⊆ Measure.support F.variation :=
  (VectorMeasure.variation_withDensity_absolutelyContinuous F φ (lsmul ℝ ℝ)).support_mono

theorem integrable_smulVectorMeasure_iff (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : F.Integrable φ) {g : Euc (Fin n) → Euc (Fin n)} :
    (smulVectorMeasure φ F).Integrable g ↔ F.Integrable (fun x ↦ φ x • g x) := by
  have hφm : AEStronglyMeasurable φ F.variation := hφ.1
  rw [VectorMeasure.Integrable, variation_smulVectorMeasure F hφ,
    integrable_withDensity_iff_integrable_smul₀' hφm.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  have hu : AEStronglyMeasurable (fun x ↦ ‖φ x‖⁻¹ * φ x) F.variation :=
    hφm.norm.inv₀.mul hφm
  have hub : ∀ᵐ x ∂F.variation, ‖‖φ x‖⁻¹ * φ x‖ ≤ 1 :=
    ae_of_all _ fun x ↦ by simp [inv_mul_le_one]
  constructor
  · intro hg
    refine (hg.bdd_smul 1 hu hub).congr (ae_of_all _ fun x ↦ ?_)
    change (‖φ x‖⁻¹ * φ x) • (‖φ x‖ₑ.toReal • g x) = φ x • g x
    rcases eq_or_ne (φ x) 0 with hx | hx
    · simp [hx]
    · rw [toReal_eNorm, smul_smul]
      congr 1; have hn : ‖φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; field_simp
  · intro hg
    refine (hg.bdd_smul 1 hu hub).congr (ae_of_all _ fun x ↦ ?_)
    change (‖φ x‖⁻¹ * φ x) • (φ x • g x) = ‖φ x‖ₑ.toReal • g x
    rcases eq_or_ne (φ x) 0 with hx | hx
    · simp [hx]
    · rw [toReal_eNorm, smul_smul, Real.norm_eq_abs]
      congr 1
      have hn : |φ x| ≠ 0 := abs_ne_zero.mpr hx
      have hsq : φ x * φ x = |φ x| * |φ x| := (abs_mul_abs_self (φ x)).symm
      calc |φ x|⁻¹ * φ x * φ x = |φ x|⁻¹ * (|φ x| * |φ x|) := by rw [mul_assoc, hsq]
        _ = |φ x| := inv_mul_cancel_left₀ hn |φ x|

/-- Integration against $\phi \mathbf{F}$ pulls the scalar density $\phi$ into the integrand. -/
theorem integral_innerSL_smulVectorMeasure (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : F.Integrable φ) (g : Euc (Fin n) → Euc (Fin n)) :
    ∫ᵛ x, g x ∂[innerSL ℝ; smulVectorMeasure φ F] = ∫ᵛ x, (φ x • g x) ∂[innerSL ℝ; F] := by
  let η := smulVectorMeasure φ F
  have hρ : η.variation = F.variation.withDensity (fun x ↦ ‖φ x‖ₑ) :=
    variation_smulVectorMeasure F hφ
  have hsmul {f : Euc (Fin n) → Euc (Fin n)} (hf : η.Integrable f) :
      F.Integrable (fun x ↦ φ x • f x) :=
    (integrable_smulVectorMeasure_iff F hφ).mp hf
  by_cases hg : η.Integrable g; swap
  · rw [VectorMeasure.integral_undef hg,
      VectorMeasure.integral_undef (mt (integrable_smulVectorMeasure_iff F hφ).mpr hg)]
  have hlint (u : Euc (Fin n) → Euc (Fin n)) :
      ∫⁻ x, ‖u x‖ₑ ∂η.variation = ∫⁻ x, ‖φ x • u x‖ₑ ∂F.variation := by
    rw [hρ, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hφ.1.eNorm
      (ae_of_all _ fun _ ↦ eNorm_lt_top)]
    simp_rw [Pi.mul_apply, eNorm_smul]
  refine Integrable.induction (μ := η.variation)
    (fun f ↦ ∫ᵛ x, f x ∂[innerSL ℝ; η] = ∫ᵛ x, (φ x • f x) ∂[innerSL ℝ; F]) ?_ ?_ ?_ ?_ hg
  · intro v s hs _
    have hcbm : (compL ℝ (Euc (Fin n)) (Euc (Fin n)) ℝ (innerSL ℝ v)) ∘L lsmul ℝ ℝ =
        (innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ) ∘L
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, compL_apply, lsmul_apply, one_smul,
        coe_innerSL_apply, smulRight_apply, one_apply_eq_self]
      exact (innerSL_apply_apply ℝ v w).symm
    rw [VectorMeasure.integral_indicator_const _ hs, show η = smulVectorMeasure φ F from rfl,
      smulVectorMeasure_def, VectorMeasure.withDensity_apply hφ,
      ← VectorMeasure.integral_indicator hs,
      VectorMeasure.continuousLinearMap_apply_integral (hφ.integrableOn.integrable_indicator hs),
      hcbm, ← VectorMeasure.integral_continuousLinearMap_comp
        (hφ.integrableOn.integrable_indicator hs)]
    refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    simp only [Pi.add_apply, smul_add]
    rw [VectorMeasure.integral_fun_add hf₁ hf₂, h₁, h₂,
      VectorMeasure.integral_fun_add (hsmul hf₁) (hsmul hf₂)]
  · refine isClosed_eq VectorMeasure.continuous_integral
      (LipschitzWith.of_edist_le fun f₁ f₂ ↦ ?_).continuous
    rw [eDist_eq_eNorm_sub, ← VectorMeasure.integral_fun_sub (hsmul (L1.integrable_coeFn f₁))
      (hsmul (L1.integrable_coeFn f₂)), L1.edist_def]
    simp_rw [← smul_sub, eDist_eq_eNorm_sub, hlint]
    refine VectorMeasure.eNorm_integral_le_lintegral_eNorm.trans ?_
    have hnorm : ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      refine opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
      exact opNorm_le_bound _ (norm_nonneg u) fun w ↦ by simpa using abs_real_inner_le_norm u w
    exact (mul_le_mul_left hnorm _).trans_eq (one_mul _)
  · intro f₁ f₂ hae _ h₁
    rw [← VectorMeasure.integral_congr_ae hae, h₁]
    refine VectorMeasure.integral_congr_ae ?_
    rw [hρ, EventuallyEq, ae_withDensity_iff' hφ.1.eNorm] at hae
    filter_upwards [hae] with x hx
    rcases eq_or_ne (φ x) 0 with hφx | hφx
    · simp [hφx]
    · rw [hx (by simpa using hφx)]

/-- Associativity of scalar multiplication on vector measures: $\psi(\phi\mathbf{F}) =
(\psi\phi)\mathbf{F}$. -/
theorem smulVectorMeasure_smulVectorMeasure (F : VecM n) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : F.Integrable φ) (hψ : (smulVectorMeasure φ F).Integrable ψ) :
    smulVectorMeasure ψ (smulVectorMeasure φ F) = smulVectorMeasure (ψ * φ) F := by
  have hmul : F.Integrable (ψ * φ) := by
    rw [VectorMeasure.Integrable, variation_smulVectorMeasure F hφ,
      integrable_withDensity_iff_integrable_smul₀' hφ.1.eNorm
        (ae_of_all _ fun _ ↦ eNorm_lt_top)] at hψ
    have hu : AEStronglyMeasurable (fun x ↦ ‖φ x‖⁻¹ * φ x) F.variation := hφ.1.norm.inv₀.mul hφ.1
    have hub : ∀ᵐ x ∂F.variation, ‖‖φ x‖⁻¹ * φ x‖ ≤ 1 :=
      ae_of_all _ fun x ↦ by simp [inv_mul_le_one]
    refine (hψ.bdd_smul 1 hu hub).congr (ae_of_all _ fun x ↦ ?_)
    change (‖φ x‖⁻¹ * φ x) • (‖φ x‖ₑ.toReal • ψ x) = (ψ * φ) x
    rcases eq_or_ne (φ x) 0 with hx | hx
    · simp [hx]
    · simp only [toReal_eNorm, smul_eq_mul, Pi.mul_apply, Real.norm_eq_abs]
      have hn : |φ x| ≠ 0 := abs_ne_zero.mpr hx
      calc |φ x|⁻¹ * φ x * (|φ x| * ψ x) = (|φ x|⁻¹ * |φ x|) * (φ x * ψ x) := by ring
        _ = ψ x * φ x := by rw [inv_mul_cancel₀ hn, one_mul, mul_comm]
  refine VectorMeasure.ext fun s hs ↦ ?_
  refine ext_inner_left ℝ fun v ↦ ?_
  have h_eval (G : VecM n) {f : Euc (Fin n) → ℝ} :
      ⟪v, smulVectorMeasure f G s⟫ =
        ∫ᵛ x in s, v ∂[(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ);
          smulVectorMeasure f G] := by
    rw [VectorMeasure.setIntegral_const, innerSL_apply_apply]
  rw [h_eval, h_eval,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
    integral_innerSL_smulVectorMeasure _ hψ, integral_innerSL_smulVectorMeasure F hφ,
    integral_innerSL_smulVectorMeasure F hmul]
  refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx, mul_smul, mul_comm]

theorem smulVectorMeasure_congr {φ₁ φ₂ : Euc (Fin n) → ℝ} {F : VecM n}
    (h : φ₁ =ᵐ[F.variation] φ₂) :
    smulVectorMeasure φ₁ F = smulVectorMeasure φ₂ F :=
  VectorMeasure.withDensity_congr h

@[simp] theorem smulVectorMeasure_zero_left (F : VecM n) :
    smulVectorMeasure (0 : Euc (Fin n) → ℝ) F = 0 := by
  simp [smulVectorMeasure]

@[simp] theorem smulVectorMeasure_zero_right (φ : Euc (Fin n) → ℝ) :
    smulVectorMeasure φ (0 : VecM n) = 0 := by
  simp [smulVectorMeasure]

theorem smulVectorMeasure_one_left (F : VecM n) :
    smulVectorMeasure (fun _ ↦ (1 : ℝ)) F = F := by
  refine VectorMeasure.ext fun s _ ↦ ?_
  rw [smulVectorMeasure_def, VectorMeasure.withDensity_apply (integrable_const (1 : ℝ)),
    VectorMeasure.setIntegral_const, lsmul_apply, one_smul]

theorem smulVectorMeasure_indicator_one_of_isConcentratedOn {Ω : Set (Euc (Fin n))}
    {F : VecM n} (hF : IsConcentratedOn F Ω) :
    smulVectorMeasure (Ω.indicator 1) F = F := by
  have hae : Ω.indicator (1 : Euc (Fin n) → ℝ) =ᵐ[F.variation] fun _ ↦ (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hF)] with x hx
    exact indicator_of_mem (not_not.mp hx) _
  exact (smulVectorMeasure_congr hae).trans (smulVectorMeasure_one_left F)

theorem smulVectorMeasure_add_left (F : VecM n) {φ₁ φ₂ : Euc (Fin n) → ℝ}
    (h₁ : F.Integrable φ₁) (h₂ : F.Integrable φ₂) :
    smulVectorMeasure (φ₁ + φ₂) F = smulVectorMeasure φ₁ F + smulVectorMeasure φ₂ F := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  have hi (x : Euc (Fin n)) : s.indicator (φ₁ + φ₂) x = s.indicator φ₁ x + s.indicator φ₂ x := by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [add_apply, smulVectorMeasure_def, smulVectorMeasure_def, smulVectorMeasure_def,
    VectorMeasure.withDensity_apply (h₁.add h₂), VectorMeasure.withDensity_apply h₁,
    VectorMeasure.withDensity_apply h₂, ← VectorMeasure.integral_indicator hs,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs]
  simp_rw [hi]
  exact VectorMeasure.integral_fun_add (h₁.integrableOn.integrable_indicator hs)
    (h₂.integrableOn.integrable_indicator hs)

theorem smulVectorMeasure_smul_left (F : VecM n) (c : ℝ) {φ : Euc (Fin n) → ℝ}
    (hφ : F.Integrable φ) :
    smulVectorMeasure (c • φ) F = c • smulVectorMeasure φ F := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  have hi (x : Euc (Fin n)) : s.indicator (c • φ) x = c • s.indicator φ x := by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [smul_apply, smulVectorMeasure_def, smulVectorMeasure_def,
    VectorMeasure.withDensity_apply (hφ.smul c), VectorMeasure.withDensity_apply hφ,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs]
  simp_rw [hi]
  rw [VectorMeasure.integral_fun_smul]

theorem smulVectorMeasure_neg_left (F : VecM n) {φ : Euc (Fin n) → ℝ} (hφ : F.Integrable φ) :
    smulVectorMeasure (-φ) F = -smulVectorMeasure φ F := by
  simpa using smulVectorMeasure_smul_left F (-1 : ℝ) hφ

theorem smulVectorMeasure_sub_left (F : VecM n) {φ₁ φ₂ : Euc (Fin n) → ℝ}
    (h₁ : F.Integrable φ₁) (h₂ : F.Integrable φ₂) :
    smulVectorMeasure (φ₁ - φ₂) F = smulVectorMeasure φ₁ F - smulVectorMeasure φ₂ F := by
  rw [sub_eq_add_neg, smulVectorMeasure_add_left F h₁ h₂.neg, smulVectorMeasure_neg_left F h₂,
    ← sub_eq_add_neg]

theorem smulVectorMeasure_restrict (F : VecM n) {φ : Euc (Fin n) → ℝ} (hφ : F.Integrable φ)
    (E : Set (Euc (Fin n))) :
    (smulVectorMeasure φ F).restrict E = smulVectorMeasure φ (F.restrict E) :=
  VectorMeasure.restrict_withDensity hφ

theorem smulVectorMeasure_add_right {φ : Euc (Fin n) → ℝ} {F₁ F₂ : VecM n}
    (h₁ : F₁.Integrable φ) (h₂ : F₂.Integrable φ) (h₁₂ : (F₁ + F₂).Integrable φ) :
    smulVectorMeasure φ (F₁ + F₂) = smulVectorMeasure φ F₁ + smulVectorMeasure φ F₂ := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [add_apply, smulVectorMeasure_def, smulVectorMeasure_def, smulVectorMeasure_def,
    VectorMeasure.withDensity_apply h₁₂, VectorMeasure.withDensity_apply h₁,
    VectorMeasure.withDensity_apply h₂, ← VectorMeasure.integral_indicator hs,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
    VectorMeasure.integral_add_vectorMeasure (h₁.integrableOn.integrable_indicator hs)
      (h₂.integrableOn.integrable_indicator hs)]

theorem smulVectorMeasure_smul_right (c : ℝ) {φ : Euc (Fin n) → ℝ} {F : VecM n}
    (hφ : F.Integrable φ) :
    smulVectorMeasure φ (c • F) = c • smulVectorMeasure φ F := by
  have hcφ : (c • F).Integrable φ := hφ.smul_vectorMeasure c
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [smul_apply, smulVectorMeasure_def, smulVectorMeasure_def,
    VectorMeasure.withDensity_apply hcφ, VectorMeasure.withDensity_apply hφ,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
    VectorMeasure.integral_smul_vectorMeasure]

theorem signedSmul_apply {σ : SignM n} {φ : Euc (Fin n) → ℝ} (hφ : σ.Integrable φ)
    (E : Set (Euc (Fin n))) :
    signedSmul φ σ E = ∫ᵛ x in E, φ x ∂[mulRR; σ] :=
  VectorMeasure.withDensity_apply hφ

theorem integral_signedSmul {σ : SignM n} {φ : Euc (Fin n) → ℝ} (hφ : σ.Integrable φ)
    (ψ : Euc (Fin n) → ℝ) :
    ∫ᵛ x, ψ x ∂[mulRR; signedSmul φ σ] = ∫ᵛ x, (ψ x * φ x) ∂[mulRR; σ] :=
  VectorMeasure.integral_withDensity_mul hφ ψ

theorem variation_signedSmul_le_smul (σ : SignM n) {φ : Euc (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂σ.variation, |φ x| ≤ M) :
    (signedSmul φ σ).variation ≤ ENNReal.ofReal M • σ.variation :=
  VectorMeasure.variation_withDensity_mul_le_smul (hM.mono fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hx)

theorem isConcentratedOn_signedSmul {E : Set (Euc (Fin n))} (φ : Euc (Fin n) → ℝ)
    {σ : SignM n} (hσ : IsConcentratedOn σ E) :
    IsConcentratedOn (signedSmul φ σ) E := by
  rw [isConcentratedOn_iff] at hσ ⊢
  refine nonpos_iff_eq_zero.mp <|
    ((VectorMeasure.variation_withDensity_le_smul σ φ mulRR) Eᶜ).trans ?_
  rw [opNNNorm_mul, one_smul]
  obtain ⟨U, hEU, hUm, hU0⟩ := exists_measurable_superset_of_null hσ
  exact (measure_mono hEU).trans
    (by rw [withDensity_apply _ hUm, Measure.restrict_eq_zero.mpr hU0, lintegral_zero_measure])

theorem signedSmul_signedSmul {σ : SignM n} {φ ψ : Euc (Fin n) → ℝ} (hφ : σ.Integrable φ) :
    signedSmul ψ (signedSmul φ σ) = signedSmul (ψ * φ) σ :=
  VectorMeasure.withDensity_withDensity_mul hφ ψ

@[simp] theorem signedSmul_zero_left (σ : SignM n) :
    signedSmul (0 : Euc (Fin n) → ℝ) σ = 0 := by simp [signedSmul]

@[simp] theorem signedSmul_zero_right (φ : Euc (Fin n) → ℝ) :
    signedSmul φ (0 : SignM n) = 0 := by simp [signedSmul]

theorem signedSmul_congr {φ₁ φ₂ : Euc (Fin n) → ℝ} {σ : SignM n}
    (h : φ₁ =ᵐ[σ.variation] φ₂) : signedSmul φ₁ σ = signedSmul φ₂ σ :=
  VectorMeasure.withDensity_congr h

theorem signedSmul_add_left (σ : SignM n) {φ₁ φ₂ : Euc (Fin n) → ℝ}
    (h₁ : σ.Integrable φ₁) (h₂ : σ.Integrable φ₂) :
    signedSmul (φ₁ + φ₂) σ = signedSmul φ₁ σ + signedSmul φ₂ σ := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  have hi (x : Euc (Fin n)) : s.indicator (φ₁ + φ₂) x = s.indicator φ₁ x + s.indicator φ₂ x := by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [add_apply, signedSmul_apply (h₁.add h₂), signedSmul_apply h₁,
    signedSmul_apply h₂, ← VectorMeasure.integral_indicator hs,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs]
  simp_rw [hi]
  exact VectorMeasure.integral_fun_add (h₁.integrableOn.integrable_indicator hs)
    (h₂.integrableOn.integrable_indicator hs)

theorem signedSmul_smul_left (σ : SignM n) (c : ℝ) {φ : Euc (Fin n) → ℝ}
    (hφ : σ.Integrable φ) : signedSmul (c • φ) σ = c • signedSmul φ σ := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  have hi (x : Euc (Fin n)) : s.indicator (c • φ) x = c • s.indicator φ x := by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [smul_apply, signedSmul_apply (hφ.smul c), signedSmul_apply hφ,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs]
  simp_rw [hi]
  rw [VectorMeasure.integral_fun_smul]

theorem signedSmul_neg_left (σ : SignM n) {φ : Euc (Fin n) → ℝ}
    (hφ : σ.Integrable φ) : signedSmul (-φ) σ = -signedSmul φ σ := by
  simpa using signedSmul_smul_left σ (-1 : ℝ) hφ

theorem signedSmul_sub_left (σ : SignM n) {φ₁ φ₂ : Euc (Fin n) → ℝ}
    (h₁ : σ.Integrable φ₁) (h₂ : σ.Integrable φ₂) :
    signedSmul (φ₁ - φ₂) σ = signedSmul φ₁ σ - signedSmul φ₂ σ := by
  rw [sub_eq_add_neg, signedSmul_add_left σ h₁ h₂.neg, signedSmul_neg_left σ h₂,
    ← sub_eq_add_neg]

theorem signedSmul_add_right {φ : Euc (Fin n) → ℝ} {σ₁ σ₂ : SignM n}
    (h₁ : σ₁.Integrable φ) (h₂ : σ₂.Integrable φ) (h₁₂ : (σ₁ + σ₂).Integrable φ) :
    signedSmul φ (σ₁ + σ₂) = signedSmul φ σ₁ + signedSmul φ σ₂ := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [add_apply, signedSmul_apply h₁₂, signedSmul_apply h₁, signedSmul_apply h₂,
    ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
    ← VectorMeasure.integral_indicator hs,
    VectorMeasure.integral_add_vectorMeasure (h₁.integrableOn.integrable_indicator hs)
      (h₂.integrableOn.integrable_indicator hs)]

theorem signedSmul_restrict (σ : SignM n) {φ : Euc (Fin n) → ℝ} (hφ : σ.Integrable φ)
    (E : Set (Euc (Fin n))) :
    (signedSmul φ σ).restrict E = signedSmul φ (σ.restrict E) :=
  VectorMeasure.restrict_withDensity hφ

end SmulVectorMeasure

/-! ### 3. Interior mollification of $W^{1,\infty}(\Omega)$ multipliers -/

section InteriorMollification
variable {n : ℕ}

theorem indicator_w1pTopRep (Ω : Opens (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    (Ω : Set (Euc (Fin n))).indicator (w1pTopRep Ω u) = w1pTopRep Ω u := by
  rw [w1pTopRep_def, indicator_indicator, inter_self]

theorem w1pTopOne_eq_w1pTopConst (Ω : Opens (Euc (Fin n))) :
    w1pTopOne Ω = w1pTopConst Ω 1 := (rfl)

/-- A smooth, nonnegative, unit-mass mollifier supported in the closed unit ball of
$\mathbb{R}^n$. -/
def IsStandardMollifier (ρ : Euc (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ tsupport ρ ⊆ closedBall 0 1 ∧ ∫ x, ρ x = 1

theorem isStandardMollifier_def (ρ : Euc (Fin n) → ℝ) :
    IsStandardMollifier ρ =
      (ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ tsupport ρ ⊆ closedBall 0 1 ∧ ∫ x, ρ x = 1) := (rfl)

/-- Existence of a standard smooth mollifier on $\mathbb{R}^n$. -/
theorem exists_isStandardMollifier : ∃ ρ : Euc (Fin n) → ℝ, IsStandardMollifier ρ := by
  let b : ContDiffBump (0 : Euc (Fin n)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed,
    b.tsupport_normed_eq.subset, b.integral_normed⟩

/-- Rescaled mollifier $\rho_\delta(x) = \delta^{-n}\,\rho(\delta^{-1} x)$. -/
noncomputable def scaledMollifier (ρ : Euc (Fin n) → ℝ) (δ : ℝ) (x : Euc (Fin n)) : ℝ :=
  δ ^ (-(n : ℤ)) * ρ (δ⁻¹ • x)

theorem scaledMollifier_def (ρ : Euc (Fin n) → ℝ) (δ : ℝ) (x : Euc (Fin n)) :
    scaledMollifier ρ δ x = δ ^ (-(n : ℤ)) * ρ (δ⁻¹ • x) := (rfl)

/-- Interior mollification $(\mathbf{1}_\Omega\phi) \ast \rho_\delta$ of a function `φ` on `Ω`. -/
noncomputable def mollifyOn (Ω : Set (Euc (Fin n))) (φ ρ : Euc (Fin n) → ℝ) (δ : ℝ)
    (x : Euc (Fin n)) : ℝ :=
  ∫ y in Ω, scaledMollifier ρ δ (x - y) * φ y

theorem mollifyOn_def (Ω : Set (Euc (Fin n))) (φ ρ : Euc (Fin n) → ℝ) (δ : ℝ)
    (x : Euc (Fin n)) :
    mollifyOn Ω φ ρ δ x = ∫ y in Ω, scaledMollifier ρ δ (x - y) * φ y := (rfl)

private lemma scaledMollifier_props {ρ : Euc (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (scaledMollifier ρ δ) ∧ (∀ x, 0 ≤ scaledMollifier ρ δ x) ∧
      tsupport (scaledMollifier ρ δ) ⊆ closedBall 0 δ ∧
      HasCompactSupport (scaledMollifier ρ δ) ∧ ∫ x, scaledMollifier ρ δ x = 1 := by
  have hcd : ContDiff ℝ ∞ (scaledMollifier ρ δ) :=
    contDiff_const.mul (hρ.1.comp (contDiff_id.const_smul δ⁻¹))
  have hnn (x : Euc (Fin n)) : 0 ≤ scaledMollifier ρ δ x :=
    mul_nonneg (zpow_nonneg hδ.le _) (hρ.2.1 _)
  have hts : tsupport (scaledMollifier ρ δ) ⊆ closedBall 0 δ := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt
    have h1 : 1 < ‖δ⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (lt_inv_mul_iff₀ hδ).mpr (by linarith)
    exact hx (by
      simp [scaledMollifier, image_eq_zero_of_notMem_tsupport fun hm ↦
        h1.not_ge (mem_closedBall_zero_iff.mp (hρ.2.2.1 hm))])
  have hcpt : HasCompactSupport (scaledMollifier ρ δ) :=
    (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport _) hts
  have hint : ∫ x, scaledMollifier ρ δ x = 1 := by
    simp only [scaledMollifier, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume ρ δ⁻¹ (hR := inv_nonneg.mpr hδ.le),
      finrank_euclideanSpace_fin, hρ.2.2.2, smul_eq_mul, mul_one, inv_pow, inv_inv, zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hδ.ne')]
  exact ⟨hcd, hnn, hts, hcpt, hint⟩

private lemma mollifyOn_eq_convolution {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω)
    (φ ρ : Euc (Fin n) → ℝ) (δ : ℝ) :
    mollifyOn Ω φ ρ δ = Ω.indicator φ ⋆[(lsmul ℝ ℝ).flip, volume] scaledMollifier ρ δ := by
  ext x; rw [mollifyOn_def, convolution_def, ← integral_indicator hΩ]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Ω <;> simp [hy, mul_comm])

/-- Smoothness of `mollifyOn Ω φ ρ δ` when `Ω.indicator φ` is locally integrable and `δ > 0`. -/
theorem contDiff_mollifyOn {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω)
    {φ ρ : Euc (Fin n) → ℝ} (hloc : LocallyIntegrable (Ω.indicator φ) volume)
    (hρ : IsStandardMollifier ρ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (mollifyOn Ω φ ρ δ) := by
  obtain ⟨hcd, -, -, hcpt, -⟩ := scaledMollifier_props hρ hδ
  rw [mollifyOn_eq_convolution hΩ]
  exact hcpt.contDiff_convolution_right (lsmul ℝ ℝ).flip hloc hcd

/-- `w1pTopRep Ω u` extended by `0` outside `Ω` is locally integrable on $\mathbb{R}^n$. -/
theorem locallyIntegrable_w1pTopRep (Ω : Opens (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) :
    LocallyIntegrable ((Ω : Set (Euc (Fin n))).indicator (w1pTopRep Ω u)) volume := by
  rw [indicator_w1pTopRep]
  exact (memLp_top_of_bound (measurable_w1pTopRep Ω u).aestronglyMeasurable
    ‖TauCeti.W1p.value u‖ (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_w1pTopRep_le Ω u x)).locallyIntegrable le_top

/-- Uniform convergence of `mollifyOn Ω φ ρ δ` to `φ` on any compact subset `K ⊆ Ω` as `δ → 0⁺`. -/
theorem tendstoUniformlyOn_mollifyOn {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {φ : Euc (Fin n) → ℝ} (hφ : ContinuousOn φ Ω)
    (hloc : LocallyIntegrable (Ω.indicator φ) volume)
    {ρ : Euc (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    {K : Set (Euc (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun δ ↦ mollifyOn Ω φ ρ δ) φ (𝓝[>] 0) K := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have huc := hK.cthickening.uniformContinuousOn_of_continuous (hφ.mono hrΩ)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hη)] with δ hδ x hxK
  obtain ⟨hcd, hnn, hts, hcpt, hint⟩ := scaledMollifier_props hρ hδ.1
  have hδr : δ < r := hδ.2.trans_le (min_le_left _ _)
  have hδη : δ < η := hδ.2.trans_le (min_le_right _ _)
  have hconv : mollifyOn Ω φ ρ δ x = ∫ z, scaledMollifier ρ δ z * Ω.indicator φ (x - z) := by
    rw [mollifyOn_eq_convolution hΩ.measurableSet, ← convolution_flip]; rfl
  have hint_ρ := hcd.continuous.integrable_of_hasCompactSupport hcpt (μ := volume)
  have hint_prod : Integrable (fun z ↦ scaledMollifier ρ δ z * Ω.indicator φ (x - z)) volume :=
    (hcpt.convolutionExists_left (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hcd.continuous hloc x).integrable
  have hdiff : φ x - mollifyOn Ω φ ρ δ x =
      ∫ z, scaledMollifier ρ δ z * (φ x - Ω.indicator φ (x - z)) := by
    have h1 : φ x = ∫ z, scaledMollifier ρ δ z * φ x := by rw [integral_mul_const, hint, one_mul]
    rw [hconv]; nth_rw 1 [h1]
    rw [← integral_sub (hint_ρ.mul_const (φ x)) hint_prod]; simp_rw [← mul_sub]
  rw [dist_eq_norm, hdiff]
  refine (norm_integral_le_of_norm_le (hint_ρ.mul_const (ε / 2)) (ae_of_all _ fun z ↦ ?_)).trans_lt
    (by rw [integral_mul_const, hint, one_mul]; exact half_lt_self hε)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn z)]
  by_cases hz : z ∈ tsupport (scaledMollifier ρ δ)
  · have hzb : ‖z‖ ≤ δ := mem_closedBall_zero_iff.mp (hts hz)
    have hxz_mem : x - z ∈ cthickening r K := mem_cthickening_of_dist_le _ x r _ hxK
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hzb.trans hδr.le)
    rw [indicator_of_mem (hrΩ hxz_mem)]
    refine mul_le_mul_of_nonneg_left ?_ (hnn z)
    rw [← Real.dist_eq]
    exact (hη_dist x (self_subset_cthickening _ hxK) (x - z) hxz_mem
      (by rw [dist_eq_norm, sub_sub_cancel]; exact hzb.trans_lt hδη)).le
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Pointwise gradient bound `‖∇(u_δ)(x)‖ ≤ ‖∇u‖_{L^∞(Ω)}` whenever `closedBall x δ ⊆ Ω`. -/
theorem norm_gradient_mollifyOn_w1pTopRep_le (Ω : Opens (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) {ρ : Euc (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    {δ : ℝ} (hδ : 0 < δ) {x : Euc (Fin n)} (hx : closedBall x δ ⊆ (Ω : Set (Euc (Fin n)))) :
    ‖gradient (mollifyOn (Ω : Set (Euc (Fin n))) (w1pTopRep Ω u) ρ δ) x‖ ≤
      ‖TauCeti.W1p.gradient u‖ := by
  obtain ⟨hcd, hnn, hts, hcpt, hint⟩ := scaledMollifier_props hρ hδ
  let U : Euc (Fin n) → Euc (Fin n) →L[ℝ] ℝ := fun y ↦ innerSL ℝ (TauCeti.W1p.gradient u y)
  have hu_lp : MemLp (w1pTopRep Ω u) ⊤ (volume.restrict (Ω : Set (Euc (Fin n)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).ae_eq (ae_eq_w1pTopRep Ω u)
  have hU_lp : MemLp U ⊤ (volume.restrict (Ω : Set (Euc (Fin n)))) :=
    (innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ).comp_memLp'
      (Lp.memLp (TauCeti.W1p.gradient u))
  have hw := (TauCeti.W1p.hasWeakFDerivOn u).congr_ae (ae_eq_w1pTopRep Ω u)
  have hsupp_sub : ∀ y ∈ tsupport (scaledMollifier ρ δ), x - y ∈ Ω := fun y hy ↦
    hx <| mem_closedBall.mpr <| by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact mem_closedBall_zero_iff.mp (hts hy)
  have hfd := hw.fderiv_indicator_convolution_right hu_lp hU_lp le_top le_top
    (scaledMollifier ρ δ) hcd hcpt x hsupp_sub
  rw [gradient, LinearIsometryEquiv.norm_map, mollifyOn_eq_convolution Ω.isOpen.measurableSet,
    hfd, ← convolution_flip, convolution_def]
  have hG_bdd : ∀ᵐ z ∂volume,
      ‖(Ω : Set (Euc (Fin n))).indicator U z‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient u))] with z hz
    by_cases hzΩ : z ∈ Ω
    · rw [indicator_of_mem hzΩ]; simpa [U] using hz hzΩ
    · simp [indicator_of_notMem hzΩ]
  calc ‖∫ y, lsmul ℝ ℝ (scaledMollifier ρ δ y) ((Ω : Set (Euc (Fin n))).indicator U (x - y))‖
      ≤ ∫ y, scaledMollifier ρ δ y * ‖TauCeti.W1p.gradient u‖ := by
        refine norm_integral_le_of_norm_le
          ((hcd.continuous.integrable_of_hasCompactSupport hcpt).mul_const _) ?_
        filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hG_bdd]
          with y hy
        rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (hnn y)]
        exact mul_le_mul_of_nonneg_left hy (hnn y)
    _ = ‖TauCeti.W1p.gradient u‖ := by rw [integral_mul_const, hint, one_mul]

end InteriorMollification

end Papers.arxiv_2410_09214
