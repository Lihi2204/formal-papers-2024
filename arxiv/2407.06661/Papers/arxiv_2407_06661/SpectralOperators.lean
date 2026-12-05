module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2407_06661.Defs
public import Papers.arxiv_2407_06661.IntervalModes
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Rellich Compactness, One-Dimensional Elliptic Regularity, and Spectral Operator Bridges

This module establishes the analytical and operator-theoretic infrastructure connecting the
variational metric-graph spaces of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`) to spectral
decompositions under standard Lean axioms:

1. **Rellich--Kondrachov compactness** on single edges `(0, L)` and broken metric-graph Sobolev
   spaces (`StarH1Hat`, `TadpoleH1Hat`).
2. **One-dimensional `EdgeH2` elliptic regularity and weak eigenfunction ODE uniqueness** on
   `(0, L)`: Sobolev primitives, the Du Bois-Reymond lemma, weak-to-`H²` regularity, and explicit
   trigonometric, hyperbolic, and affine representations of solutions to `U'' = c₀ • U`.
3. **Unbounded self-adjointness, compact resolvents, eigenbasis completeness, $T$-coercive
   resolvent realization, and Riesz bases** with biorthogonal dual expansions on real Hilbert
   spaces.

## Main declarations

* Compact embeddings: `Papers.arxiv_2407_06661.isCompactOperator_edgeValueL2`,
  `Papers.arxiv_2407_06661.isCompactOperator_starH1HatToL2`, and
  `Papers.arxiv_2407_06661.isCompactOperator_tadpoleH1HatToL2`.
* One-dimensional regularity and ODE uniqueness: `Papers.arxiv_2407_06661.edgePrimitiveH1`,
  `Papers.arxiv_2407_06661.exists_const_of_forall_w1p0_inner_edgeDerivL2_eq_zero`,
  `Papers.arxiv_2407_06661.existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq`,
  `Papers.arxiv_2407_06661.edgeSecondDerivL2_eq_neg_of_forall_w1p0_inner_edgeDerivL2_eq`,
  `Papers.arxiv_2407_06661.eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero`,
  `Papers.arxiv_2407_06661.eq_smul_w22Sin_add_smul_w22CosSub`,
  `Papers.arxiv_2407_06661.eq_smul_w22Sinh_add_smul_w22CoshSub`, and
  `Papers.arxiv_2407_06661.eq_w22Affine`.
* Spectral and Riesz-basis bridges:
  `Papers.arxiv_2407_06661.dense_domain_of_isFormalAdjoint_of_isResolventAt`,
  `Papers.arxiv_2407_06661.isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt`,
  `Papers.arxiv_2407_06661.hasCompactResolvent_of_isResolventAt`,
  `Papers.arxiv_2407_06661.orthogonal_span_eigenvectors_eq_bot`,
  `Papers.arxiv_2407_06661.exists_hilbertBasis_nat_eigenvectors_of_isResolventAt`,
  `Papers.arxiv_2407_06661.isResolventAt_tCoerciveResolventCLM`,
  `Papers.arxiv_2407_06661.isRieszBasis_of_continuousLinearEquiv`,
  `Papers.arxiv_2407_06661.rieszDualFamily`, and
  `Papers.arxiv_2407_06661.hasSum_rieszBasis_expansion`.

## Source correspondence

* Section 5 (`\ref{spec_star}`, Propositions `\ref{self_adjoint_A}`, `\ref{base}`,
  `\ref{base_bis}`, `\ref{prop-Riesz}`, `\ref{prop-Riesz_1}`, Remark `\ref{evolsyst2}`),
  Section 6 (`\ref{spec_star_neumann}`), and Section 7 (`\ref{spec_tad}`, Propositions
  `\ref{self_adjoint_A_tadpole}`, `\ref{base_tad}`, `\ref{prop-Riesz_1bis}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace LinearPMap Topology

/-! ### 1. Rellich--Kondrachov compactness on edges and metric graphs -/

/-- Rellich--Kondrachov compactness on `(0, L)` (`0 < L`): `edgeValueL2 L` is compact. -/
theorem isCompactOperator_edgeValueL2 {L : ℝ} (hL : 0 < L) :
    IsCompactOperator (edgeValueL2 L) := by
  let liftTrace : EdgeH1 L →L[ℝ] EdgeH1 L :=
    (TauCeti.W1p.intervalLiftL 0 L).comp (TauCeti.W1p.intervalTraceL hL)
  let proj0 : EdgeH1 L →L[ℝ] TauCeti.W1p0 volume (edgeOpen L) 2 :=
    (ContinuousLinearMap.id ℝ (EdgeH1 L) - liftTrace).codRestrict
      (TauCeti.w1p0Submodule volume (edgeOpen L) 2).toSubmodule fun u ↦
        (TauCeti.W1p.intervalTraceL_eq_iff_sub_intervalLiftL_mem ENNReal.ofNat_ne_top hL u
          (TauCeti.W1p.intervalTraceL hL u)).mp rfl
  let T₁ : EdgeH1 L →L[ℝ] EdgeL2 L :=
    (TauCeti.W1p0.valueL (mu := volume) (Omega := edgeOpen L) (p := 2)).comp proj0
  let T₂ : EdgeH1 L →L[ℝ] EdgeL2 L :=
    ((edgeValueL2 L).comp (TauCeti.W1p.intervalLiftL 0 L)).comp (TauCeti.W1p.intervalTraceL hL)
  have hbdd : Bornology.IsBounded (edgeOpen L : Set ℝ) := Metric.isBounded_Ioo 0 L
  have hT₁ : IsCompactOperator T₁ :=
    (TauCeti.W1p0.isCompactOperator_valueL (p := 2) ENNReal.ofNat_ne_top hbdd).comp_clm proj0
  have hT₂ : IsCompactOperator T₂ :=
    (isCompactOperator_of_locallyCompactSpace_dom (TauCeti.W1p.intervalTraceL hL)).clm_comp
      ((edgeValueL2 L).comp (TauCeti.W1p.intervalLiftL 0 L))
  have heq : (edgeValueL2 L : EdgeH1 L → EdgeL2 L) = ⇑T₁ + ⇑T₂ := by
    ext1 u
    simp only [Pi.add_apply, T₁, T₂, proj0, liftTrace, ContinuousLinearMap.comp_apply,
      TauCeti.W1p0.valueL_apply, ← edgeValueL2_eq_value]
    change edgeValueL2 L u = edgeValueL2 L (u - liftTrace u) + edgeValueL2 L (liftTrace u)
    rw [map_sub, sub_add_cancel]
  rw [heq]; exact hT₁.add hT₂

private lemma isCompactOperator_finset_sum {α E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset α)
    (T : α → E →L[ℝ] F) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator (∑ i ∈ s, T i : E →L[ℝ] F) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-- Rellich--Kondrachov compactness on `StarH1Hat L` when every edge has positive length. -/
theorem isCompactOperator_starH1HatToL2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    IsCompactOperator (starH1HatToL2 L) := by
  classical
  let e :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin N ↦ EdgeL2 (L i))).symm.toContinuousLinearMap
  let term (j : Fin N) : StarH1Hat L →L[ℝ] (∀ i : Fin N, EdgeL2 (L i)) :=
    (ContinuousLinearMap.single ℝ (fun i : Fin N ↦ EdgeL2 (L i)) j).comp
      ((edgeValueL2 (L j)).comp (starH1HatProj L j))
  have hsum : starH1HatToL2 L = e.comp (∑ j : Fin N, term j) := by
    ext1 ψ
    refine PiLp.ext fun i ↦ ?_
    simp only [starH1HatToL2_apply, ContinuousLinearMap.comp_apply, sum_apply, e,
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [term]
    · intro j _ hji
      simp only [term, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
        starH1HatProj_apply]
      exact Pi.single_eq_of_ne (M := fun k : Fin N ↦ EdgeL2 (L k)) hji.symm
        (edgeValueL2 (L j) (ψ j))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  refine (isCompactOperator_finset_sum Finset.univ term fun j _ ↦ ?_).clm_comp e
  exact ((isCompactOperator_edgeValueL2 (hL j)).comp_clm (starH1HatProj L j)).clm_comp
    (ContinuousLinearMap.single ℝ (fun i : Fin N ↦ EdgeL2 (L i)) j)

/-- Rellich--Kondrachov compactness on `TadpoleH1Hat L₁ L₂` (`0 < L₁`, `0 < L₂`). -/
theorem isCompactOperator_tadpoleH1HatToL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    IsCompactOperator (tadpoleH1HatToL2 L₁ L₂) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeL2 L₁) (EdgeL2 L₂)).symm.toContinuousLinearMap
  let inlE := e.comp (ContinuousLinearMap.inl ℝ (EdgeL2 L₁) (EdgeL2 L₂))
  let inrE := e.comp (ContinuousLinearMap.inr ℝ (EdgeL2 L₁) (EdgeL2 L₂))
  let T₁ := (inlE.comp (edgeValueL2 L₁)).comp (WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂))
  let T₂ := (inrE.comp (edgeValueL2 L₂)).comp (WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂))
  have hT₁ : IsCompactOperator T₁ := ((isCompactOperator_edgeValueL2 hL₁).clm_comp inlE).comp_clm _
  have hT₂ : IsCompactOperator T₂ := ((isCompactOperator_edgeValueL2 hL₂).clm_comp inrE).comp_clm _
  have heq : tadpoleH1HatToL2 L₁ L₂ = T₁ + T₂ := by
    ext1 ψ
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeL2 L₁) (EdgeL2 L₂)).injective
    ext <;> simp [T₁, T₂, inlE, inrE, e]
  rw [heq]; exact hT₁.add hT₂

/-! ### 2. One-dimensional `EdgeH2` elliptic regularity and weak ODE uniqueness -/

private lemma integrableOn_edgeL2 {L : ℝ} (g : EdgeL2 L) : IntegrableOn g (Ioo 0 L) volume :=
  (Lp.memLp g).integrable one_le_two

private lemma continuousOn_edgePrimitiveFun {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Icc 0 L) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (integrableOn_edgeL2 g) (left_mem_Icc.mpr hL.le)

private lemma memLp_edgePrimitiveFun {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    MemLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) 2 (volume.restrict (Ioo 0 L)) := by
  let F : C(Icc 0 L, ℝ) := ⟨fun t ↦ ∫ s in (0 : ℝ)..t.val, g s,
    (continuousOn_edgePrimitiveFun hL g).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  refine MemLp.of_bound
    (((continuousOn_edgePrimitiveFun hL g).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) ‖F‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [F, ContinuousMap.coe_mk, projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)] using
    F.norm_coe_le_norm (projIcc 0 L hL.le x)

private lemma hasWeakFDerivOn_edgePrimitiveFun {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    TauCeti.HasWeakFDerivOn volume (edgeOpen L)
      ((memLp_edgePrimitiveFun hL g).toLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s))
      (fun x ↦ innerSL ℝ (g x)) := by
  have hline := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_edgeL2 g)
  refine (TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_).congr_ae
    (memLp_edgePrimitiveFun hL g).coeFn_toLp.symm
  have hv := hline.smul_direction v
  rw [smul_eq_mul, mul_one] at hv
  exact hv.congr_ae_deriv
    (Eventually.of_forall fun x ↦ by simp [Pi.smul_apply, innerSL_apply_apply])

/-- The Sobolev primitive `x ↦ ∫₀ˣ g(s) ds` of `g ∈ EdgeL2 L` (`0 < L`) in `EdgeH1 L`. -/
def edgePrimitiveH1 {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) : EdgeH1 L :=
  TauCeti.W1p.mk ((memLp_edgePrimitiveFun hL g).toLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s)) g
    (hasWeakFDerivOn_edgePrimitiveFun hL g)

/-- Almost everywhere on `(0, L)`, `edgePrimitiveH1 hL g` agrees with `x ↦ ∫ s in 0..x, g s`. -/
theorem edgeValueL2_edgePrimitiveH1_ae {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    edgeValueL2 L (edgePrimitiveH1 hL g) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s := by
  rw [edgeValueL2_eq_value, edgePrimitiveH1, TauCeti.W1p.value_mk]
  exact (memLp_edgePrimitiveFun hL g).coeFn_toLp

/-- The weak derivative of `edgePrimitiveH1 hL g` is `g`. -/
@[simp]
theorem edgeDerivL2_edgePrimitiveH1 {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    edgeDerivL2 L (edgePrimitiveH1 hL g) = g := by
  rw [edgeDerivL2_eq_gradient, edgePrimitiveH1, TauCeti.W1p.gradient_mk]

/-- Continuous representative of `edgePrimitiveH1 hL g` on `[0, L]`. -/
@[simp]
theorem edgeRepC0_edgePrimitiveH1 {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) (t : Icc 0 L) :
    edgeRepC0 hL (edgePrimitiveH1 hL g) t = ∫ s in (0 : ℝ)..t.val, g s := by
  let w : C(Icc 0 L, ℝ) := ⟨fun s ↦ ∫ r in (0 : ℝ)..s.val, g r,
    (continuousOn_edgePrimitiveFun hL g).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  have heq : edgeRepC0 hL (edgePrimitiveH1 hL g) = w := by
    apply (edgeRepC0_eq_iff hL _ w).mpr
    filter_upwards [edgeValueL2_edgePrimitiveH1_ae hL g, ae_restrict_mem measurableSet_Ioo]
      with x hx hxI
    simpa only [w, ContinuousMap.coe_mk, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI)] using hx
  exact congrArg (fun f : C(Icc 0 L, ℝ) ↦ f t) heq

/-- Left-endpoint trace of `edgePrimitiveH1 hL g` at `0`. -/
@[simp]
theorem edgeTrace0_edgePrimitiveH1 {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    edgeTrace0 hL (edgePrimitiveH1 hL g) = 0 := by
  rw [edgeTrace0_eq_edgeRepC0, edgeRepC0_edgePrimitiveH1]; simp

/-- Right-endpoint trace of `edgePrimitiveH1 hL g` at `L`. -/
@[simp]
theorem edgeTraceL_edgePrimitiveH1 {L : ℝ} (hL : 0 < L) (g : EdgeL2 L) :
    edgeTraceL hL (edgePrimitiveH1 hL g) = ∫ x in Ioo 0 L, g x := by
  rw [edgeTraceL_eq_edgeRepC0, edgeRepC0_edgePrimitiveH1, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo]

/-- **Du Bois-Reymond lemma on `(0, L)`**: if `h ∈ EdgeL2 L` (`0 < L`) is `L²`-orthogonal to the
weak derivative of every `φ ∈ W^{1,2}_0(0, L)`, then `h` is constant in `EdgeL2 L`. -/
theorem exists_const_of_forall_w1p0_inner_edgeDerivL2_eq_zero {L : ℝ} (hL : 0 < L) {h : EdgeL2 L}
    (horth : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2, ⟪h, edgeDerivL2 L φ⟫_ℝ = 0) :
    ∃ c : ℝ, h = Lp.const 2 (volume.restrict (Ioo 0 L)) c := by
  set c : ℝ := (∫ x in Ioo 0 L, h x) / L
  set cLp : EdgeL2 L := Lp.const 2 (volume.restrict (Ioo 0 L)) c
  set w : EdgeL2 L := h - cLp
  have hint_w : ∫ x in Ioo 0 L, w x = 0 := by
    have hcongr : ∫ x in Ioo 0 L, w x = ∫ x in Ioo 0 L, (h x - c) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub h cLp, Lp.coeFn_const 2 (volume.restrict (Ioo 0 L)) c]
        with x hx hc
      rw [hx, Pi.sub_apply, hc, Function.const_apply]
    rw [hcongr, integral_sub (integrableOn_edgeL2 h) (integrableOn_const (by simp)),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
      smul_eq_mul]
    simp only [c]; field_simp [hL.ne']; ring
  let φ : EdgeH1 L := edgePrimitiveH1 hL w
  have hφ_mem : φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2 :=
    (mem_w1p0Submodule_edgeOpen_iff hL φ).mpr
      ⟨edgeTrace0_edgePrimitiveH1 hL w, (edgeTraceL_edgePrimitiveH1 hL w).trans hint_w⟩
  have hhw : ⟪h, w⟫_ℝ = 0 := by simpa [φ, edgeDerivL2_edgePrimitiveH1] using horth φ hφ_mem
  have hcw : ⟪cLp, w⟫_ℝ = 0 := by
    rw [inner_edgeL2_eq_setIntegral]
    have hcongr : ∫ x in Ioo 0 L, cLp x * w x = ∫ x in Ioo 0 L, c * w x := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo 0 L)) c] with x hc
      rw [hc, Function.const_apply]
    rw [hcongr, MeasureTheory.integral_const_mul, hint_w, mul_zero]
  have hww : ⟪w, w⟫_ℝ = 0 := by rw [inner_sub_left, hhw, hcw, sub_zero]
  exact ⟨c, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hww)⟩

/-- The canonical projection `edgeH2ToH1 L : EdgeH2 L →L[ℝ] EdgeH1 L` is injective. -/
theorem edgeH2ToH1_injective (L : ℝ) : Function.Injective (edgeH2ToH1 L) := fun U₁ U₂ h ↦
  TauCeti.Wkp.ext 2 ((edgeValueL2_edgeH2ToH1 L U₁).symm.trans
    ((congrArg (edgeValueL2 L) h).trans (edgeValueL2_edgeH2ToH1 L U₂)))

private def smulIdLpL (L : ℝ) :
    EdgeL2 L →L[ℝ] Lp (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (edgeOpen L : Set ℝ)) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compLpL 2
    (volume.restrict (edgeOpen L : Set ℝ))

private lemma exists_edgeH2_and_secondDeriv_eq_neg {L : ℝ} (hL : 0 < L) (u : EdgeH1 L)
    (g : EdgeL2 L)
    (hweak : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2,
      ⟪edgeDerivL2 L u, edgeDerivL2 L φ⟫_ℝ = ⟪g, edgeValueL2 L φ⟫_ℝ) :
    ∃ U : EdgeH2 L, edgeH2ToH1 L U = u ∧ edgeSecondDerivL2 L U = -g := by
  let P : EdgeH1 L := edgePrimitiveH1 hL (-g)
  have horth : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2,
      ⟪edgeDerivL2 L u - edgeValueL2 L P, edgeDerivL2 L φ⟫_ℝ = 0 := by
    intro φ hφ
    obtain ⟨h0, hL'⟩ := (mem_w1p0Submodule_edgeOpen_iff hL φ).mp hφ
    have hibp := inner_edgeDerivL2_edgeValueL2_eq hL P φ
    simp only [P, edgeDerivL2_edgePrimitiveH1, h0, hL', mul_zero, sub_zero, zero_sub,
      inner_neg_left] at hibp
    rw [inner_sub_left, hweak φ hφ]; linarith
  obtain ⟨c, hc⟩ := exists_const_of_forall_w1p0_inner_edgeDerivL2_eq_zero hL horth
  let v : EdgeH1 L := P + TauCeti.W1p.const c
  let u1 : TauCeti.Wkp volume (edgeOpen L) 2 1 := u
  have hv_val : TauCeti.W1p.value v = TauCeti.Wkp.iteratedGradient 0 u1 := by
    rw [TauCeti.Wkp.iteratedGradient_zero u1, ← edgeDerivL2_eq_gradient, ← edgeValueL2_eq_value,
      map_add, edgeValueL2_const, ← sub_eq_iff_eq_add'.mp hc]
  have hv_grad : TauCeti.W1p.gradient v = -g := by
    rw [← edgeDerivL2_eq_gradient, map_add, edgeDerivL2_const, add_zero]
    exact edgeDerivL2_edgePrimitiveH1 hL (-g)
  let D := smulIdLpL L (-g)
  have hD_ae : D =ᵐ[volume.restrict (edgeOpen L : Set ℝ)]
      fun x ↦ (-g : EdgeL2 L) x • ContinuousLinearMap.id ℝ ℝ :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_compLpL (-g)
  have hweakD : TauCeti.HasWeakFDerivOn volume (edgeOpen L)
      (TauCeti.Wkp.iteratedGradient 0 u1) D := by
    have hw := TauCeti.W1p.hasWeakFDerivOn v
    rw [hv_val, hv_grad] at hw
    refine hw.congr_ae_deriv ?_
    filter_upwards [hD_ae] with x hx
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [hx, innerSL_apply_apply]; simp [mul_comm]
  let U : EdgeH2 L := TauCeti.Wkp.mk 0 u1 D hweakD
  have hU1 : edgeH2ToH1 L U = u := by
    rw [edgeH2ToH1_def, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
    exact TauCeti.Wkp.lowerOrder_mk 0 u1 D hweakD
  have hUD : TauCeti.Wkp.iteratedGradient 1 U = D := TauCeti.Wkp.iteratedGradient_mk 0 u1 D hweakD
  have hU2 : edgeSecondDerivL2 L U = -g := by
    apply Lp.ext
    filter_upwards [edgeSecondDerivL2_ae_eq L U, hD_ae] with x hx1 hx2
    rw [hx1, hUD, hx2, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  exact ⟨U, hU1, hU2⟩

/-- **One-dimensional elliptic regularity on `(0, L)`**: if `u ∈ EdgeH1 L` (`0 < L`) and
`g ∈ EdgeL2 L` satisfy `⟪u', φ'⟫_{L²} = ⟪g, φ⟫_{L²}` for all `φ ∈ W^{1,2}_0(0, L)`, then `u` lifts
uniquely to `U ∈ EdgeH2 L` via `edgeH2ToH1 L U = u`. -/
theorem existsUnique_edgeH2_of_forall_w1p0_inner_edgeDerivL2_eq {L : ℝ} (hL : 0 < L)
    (u : EdgeH1 L) (g : EdgeL2 L)
    (hweak : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2,
      ⟪edgeDerivL2 L u, edgeDerivL2 L φ⟫_ℝ = ⟪g, edgeValueL2 L φ⟫_ℝ) :
    ∃! U : EdgeH2 L, edgeH2ToH1 L U = u := by
  obtain ⟨U, hU, -⟩ := exists_edgeH2_and_secondDeriv_eq_neg hL u g hweak
  exact ⟨U, hU, fun U' hU' ↦ edgeH2ToH1_injective L (hU'.trans hU.symm)⟩

/-- Identification of the weak second derivative `edgeSecondDerivL2 L U = -g` on `(0, L)`. -/
theorem edgeSecondDerivL2_eq_neg_of_forall_w1p0_inner_edgeDerivL2_eq {L : ℝ} (hL : 0 < L)
    {U : EdgeH2 L} {g : EdgeL2 L}
    (hweak : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2,
      ⟪edgeDerivL2 L (edgeH2ToH1 L U), edgeDerivL2 L φ⟫_ℝ = ⟪g, edgeValueL2 L φ⟫_ℝ) :
    edgeSecondDerivL2 L U = -g := by
  obtain ⟨U₀, hU₀, hsec⟩ := exists_edgeH2_and_secondDeriv_eq_neg hL (edgeH2ToH1 L U) g hweak
  exact (edgeH2ToH1_injective L hU₀.symm) ▸ hsec

/-- Negated form `-edgeSecondDerivL2 L U = g` of weak second-derivative identification on `(0, L)`.
-/
theorem neg_edgeSecondDerivL2_eq_of_forall_w1p0_inner_edgeDerivL2_eq {L : ℝ} (hL : 0 < L)
    {U : EdgeH2 L} {g : EdgeL2 L}
    (hweak : ∀ φ ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2,
      ⟪edgeDerivL2 L (edgeH2ToH1 L U), edgeDerivL2 L φ⟫_ℝ = ⟪g, edgeValueL2 L φ⟫_ℝ) :
    -edgeSecondDerivL2 L U = g := by
  rw [edgeSecondDerivL2_eq_neg_of_forall_w1p0_inner_edgeDerivL2_eq hL hweak, neg_neg]

/-- **One-dimensional weak ODE Cauchy uniqueness on `(0, L)`**: if `U ∈ EdgeH2 L` (`0 < L`)
satisfies `U'' = c₀ • U` in `EdgeL2 L` with `U(0) = 0` and `U'(0) = 0`, then `U = 0`. -/
theorem eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero {L : ℝ} (hL : 0 < L) {c₀ : ℝ}
    {U : EdgeH2 L} (hode : edgeSecondDerivL2 L U = c₀ • edgeValueL2 L (edgeH2ToH1 L U))
    (h0 : edgeTrace0 hL (edgeH2ToH1 L U) = 0) (hd0 : edgeH2DerivTrace0 hL U = 0) : U = 0 := by
  let f : C(Icc 0 L, ℝ) := edgeRepC0 hL (edgeH2ToH1 L U)
  let f' : C(Icc 0 L, ℝ) := edgeRepC0 hL (edgeH2DerivH1 L U)
  have hf_int : ∀ t : Icc 0 L, f t = ∫ s in (0 : ℝ)..t.val, f' (projIcc 0 L hL.le s) := fun t ↦ by
    have hftc := integral_edgeDerivL2_eq_edgeRepC0_sub hL (edgeH2ToH1 L U)
      ⟨0, left_mem_Icc.mpr hL.le⟩ t
    rw [← edgeTrace0_eq_edgeRepC0, h0, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
      (edgeValueL2_ae_eq_edgeRepC0 hL (edgeH2DerivH1 L U))] with s hs
    rwa [edgeValueL2_edgeH2DerivH1] at hs
  have hf'_int : ∀ t : Icc 0 L,
      f' t = ∫ s in (0 : ℝ)..t.val, c₀ * f (projIcc 0 L hL.le s) := fun t ↦ by
    have hftc := integral_edgeDerivL2_eq_edgeRepC0_sub hL (edgeH2DerivH1 L U)
      ⟨0, left_mem_Icc.mpr hL.le⟩ t
    rw [← edgeTrace0_eq_edgeRepC0, ← edgeH2DerivTrace0_apply, hd0, sub_zero,
      edgeDerivL2_edgeH2DerivH1, hode] at hftc
    rw [← hftc, intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
      (Lp.coeFn_smul c₀ (edgeValueL2 L (edgeH2ToH1 L U))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        (edgeValueL2_ae_eq_edgeRepC0 hL (edgeH2ToH1 L U))] with s hs1 hs2
    rw [hs1, Pi.smul_apply, hs2, smul_eq_mul]
  have hbound : ∀ (n : ℕ) (t : Icc 0 L),
      ‖f t‖ ≤ ‖f‖ * (|c₀| * L) ^ n * t.val ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero => intro t; simpa using f.norm_coe_le_norm t
    | succ n ih =>
      intro t
      set C : ℝ := ‖f‖ * (|c₀| * L) ^ n / (n.factorial : ℝ)
      have hC_nn : 0 ≤ C := by positivity
      have hf'_le : ∀ s : Icc 0 L, ‖f' s‖ ≤ (|c₀| * L * C) * s.val ^ n := fun s ↦ by
        rw [hf'_int s]
        have hstep : ‖∫ r in (0 : ℝ)..s.val, c₀ * f (projIcc 0 L hL.le r)‖ ≤
            (|c₀| * (C * s.val ^ n)) * |s.val - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
          rw [uIoc_of_le s.2.1] at hr
          have hrIcc : r ∈ Icc 0 L := ⟨hr.1.le, hr.2.trans s.2.2⟩
          rw [norm_mul, Real.norm_eq_abs, projIcc_of_mem hL.le hrIcc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c₀)
          exact ( by simpa only [C, div_mul_eq_mul_div] using ih ⟨r, hrIcc⟩ :
            ‖f ⟨r, hrIcc⟩‖ ≤ C * r ^ n).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 n) hC_nn)
        have habs : |s.val - 0| ≤ L := by rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
        have hs_nn : 0 ≤ s.val := s.2.1
        exact hstep.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by ring))
      rw [hf_int t]
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ ‖f' (projIcc 0 L hL.le s)‖) volume 0 t.val :=
        (f'.continuous.comp (continuous_projIcc (a := 0) (b := L) (h := hL.le))).norm
          |>.intervalIntegrable 0 t.val
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ (|c₀| * L * C) * s ^ n) volume 0 t.val :=
        (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t.val
      have hle1 : ‖∫ s in (0 : ℝ)..t.val, f' (projIcc 0 L hL.le s)‖ ≤
          ∫ s in (0 : ℝ)..t.val, (|c₀| * L * C) * s ^ n :=
        (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
          (intervalIntegral.integral_mono_on t.2.1 hint1 hint2 fun s hs ↦ by
            have hsIcc : s ∈ Icc 0 L := ⟨hs.1, hs.2.trans t.2.2⟩
            simpa [projIcc_of_mem hL.le hsIcc] using hf'_le ⟨s, hsIcc⟩)
      have hpow_int : ∫ s in (0 : ℝ)..t.val, s ^ n = t.val ^ (n + 1) / ((n : ℝ) + 1) := by
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1))
          (fun x _ ↦ ((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).congr_deriv (by
            push_cast; field_simp [hn1]))
          ((continuous_pow n).intervalIntegrable 0 t.val), zero_pow (Nat.succ_ne_zero n),
          zero_div, sub_zero]
      rw [intervalIntegral.integral_const_mul, hpow_int] at hle1
      refine hle1.trans_eq ?_
      simp only [C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
  have hf_zero : f = 0 := by
    ext t
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    have htend : Tendsto
        (fun n : ℕ ↦ ‖f‖ * ((|c₀| * L ^ 2) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (|c₀| * L ^ 2)).const_mul ‖f‖
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have htn : t.val ^ n ≤ L ^ n := pow_le_pow_left₀ t.2.1 t.2.2 n
    calc
      ‖f t‖ ≤ ‖f‖ * (|c₀| * L) ^ n * t.val ^ n / (n.factorial : ℝ) := hbound n t
      _ ≤ ‖f‖ * (|c₀| * L) ^ n * L ^ n / (n.factorial : ℝ) := by gcongr
      _ = ‖f‖ * ((|c₀| * L ^ 2) ^ n / (n.factorial : ℝ)) := by
          rw [mul_assoc ‖f‖, ← mul_pow, mul_assoc |c₀|, ← sq, mul_div_assoc]
  exact edgeH2ToH1_injective L (edgeRepC0_injective hL (by simpa [f] using hf_zero))

/-- Explicit trigonometric representation of solutions to `U'' = -(ω ^ 2) • U` (`ω ≠ 0`) in
`EdgeH2 L` (`0 < L`) in terms of `w22Sin` and `w22CosSub`. -/
theorem eq_smul_w22Sin_add_smul_w22CosSub {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0)
    {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = -(ω ^ 2) • edgeValueL2 L (edgeH2ToH1 L U)) :
    U = (edgeH2DerivTrace0 hL U / ω) • w22Sin hL ω +
      edgeTrace0 hL (edgeH2ToH1 L U) • w22CosSub hL ω 0 := by
  let a := edgeH2DerivTrace0 hL U
  let b := edgeTrace0 hL (edgeH2ToH1 L U)
  suffices hdiff : U - ((a / ω) • w22Sin hL ω + b • w22CosSub hL ω 0) = 0 from sub_eq_zero.mp hdiff
  refine eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := -(ω ^ 2)) hL ?_ ?_ ?_
  · rw [map_sub, map_add, map_smul, map_smul, hode, edgeSecondDerivL2_w22Sin,
      edgeSecondDerivL2_w22CosSub, map_sub, map_add, map_smul, map_smul, edgeH2ToH1_w22Sin,
      edgeH2ToH1_w22CosSub, map_sub, map_add, map_smul, map_smul]
    simp only [neg_smul, smul_neg, smul_add, smul_sub, smul_comm _ (ω ^ 2)]
  · rw [map_sub, map_add, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeH2ToH1_w22CosSub, map_sub,
      map_add, map_smul, map_smul, edgeTrace0_w1pSin, edgeTrace0_w1pCosSub]
    simp [b]
  · rw [map_sub, map_add, map_smul, map_smul, edgeH2DerivTrace0_w22Sin, edgeH2DerivTrace0_w22CosSub]
    simp [a, div_mul_cancel₀ _ hω]

/-- Dirichlet-at-`0` corollary of `eq_smul_w22Sin_add_smul_w22CosSub`. -/
theorem eq_smul_w22Sin_of_edgeTrace0_eq_zero {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0)
    {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = -(ω ^ 2) • edgeValueL2 L (edgeH2ToH1 L U))
    (h0 : edgeTrace0 hL (edgeH2ToH1 L U) = 0) :
    U = (edgeH2DerivTrace0 hL U / ω) • w22Sin hL ω := by
  have h := eq_smul_w22Sin_add_smul_w22CosSub hL hω hode
  rwa [h0, zero_smul, add_zero] at h

/-- Neumann-at-`0` corollary of `eq_smul_w22Sin_add_smul_w22CosSub`. -/
theorem eq_smul_w22CosSub_zero_of_edgeH2DerivTrace0_eq_zero {L : ℝ} (hL : 0 < L) {ω : ℝ}
    (hω : ω ≠ 0) {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = -(ω ^ 2) • edgeValueL2 L (edgeH2ToH1 L U))
    (hd0 : edgeH2DerivTrace0 hL U = 0) :
    U = edgeTrace0 hL (edgeH2ToH1 L U) • w22CosSub hL ω 0 := by
  have h := eq_smul_w22Sin_add_smul_w22CosSub hL hω hode
  rwa [hd0, zero_div, zero_smul, zero_add] at h

/-- Explicit hyperbolic representation of solutions to `U'' = (κ ^ 2) • U` (`κ ≠ 0`) in
`EdgeH2 L` (`0 < L`) in terms of `w22Sinh` and `w22CoshSub`. -/
theorem eq_smul_w22Sinh_add_smul_w22CoshSub {L : ℝ} (hL : 0 < L) {κ : ℝ} (hκ : κ ≠ 0)
    {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = (κ ^ 2) • edgeValueL2 L (edgeH2ToH1 L U)) :
    U = (edgeH2DerivTrace0 hL U / κ) • w22Sinh hL κ +
      edgeTrace0 hL (edgeH2ToH1 L U) • w22CoshSub hL κ 0 := by
  let a := edgeH2DerivTrace0 hL U
  let b := edgeTrace0 hL (edgeH2ToH1 L U)
  suffices hdiff : U - ((a / κ) • w22Sinh hL κ + b • w22CoshSub hL κ 0) = 0 from
    sub_eq_zero.mp hdiff
  refine eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := κ ^ 2) hL ?_ ?_ ?_
  · rw [map_sub, map_add, map_smul, map_smul, hode, edgeSecondDerivL2_w22Sinh,
      edgeSecondDerivL2_w22CoshSub, map_sub, map_add, map_smul, map_smul, edgeH2ToH1_w22Sinh,
      edgeH2ToH1_w22CoshSub, map_sub, map_add, map_smul, map_smul]
    simp only [smul_add, smul_sub, smul_comm _ (κ ^ 2)]
  · rw [map_sub, map_add, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeH2ToH1_w22CoshSub, map_sub,
      map_add, map_smul, map_smul, edgeTrace0_w1pSinh, edgeTrace0_w1pCoshSub]
    simp [b]
  · rw [map_sub, map_add, map_smul, map_smul, edgeH2DerivTrace0_w22Sinh,
      edgeH2DerivTrace0_w22CoshSub]
    simp [a, div_mul_cancel₀ _ hκ]

/-- Explicit affine representation of harmonic `EdgeH2 L` profiles (`U'' = 0`, `0 < L`). -/
theorem eq_w22Affine {L : ℝ} (hL : 0 < L) {U : EdgeH2 L}
    (hode : edgeSecondDerivL2 L U = 0) :
    U = w22Affine hL (edgeH2DerivTrace0 hL U) (edgeTrace0 hL (edgeH2ToH1 L U)) := by
  let a := edgeH2DerivTrace0 hL U
  let b := edgeTrace0 hL (edgeH2ToH1 L U)
  suffices hdiff : U - w22Affine hL a b = 0 from sub_eq_zero.mp hdiff
  refine eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := 0) hL ?_ ?_ ?_
  · rw [map_sub, hode, edgeSecondDerivL2_w22Affine]; simp
  · rw [map_sub, edgeH2ToH1_w22Affine, map_sub, edgeTrace0_w1pAffine]; simp [b]
  · rw [map_sub, edgeH2DerivTrace0_w22Affine]; simp [a]

/-! ### 3. Self-adjointness, compact resolvents, eigenbases, and Riesz bases -/

section SelfAdjointResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `A` is formally self-adjoint and `R` is its resolvent at `μ : ℝ`, then `R` is symmetric. -/
theorem isSymmetric_resolvent_of_isFormalAdjoint {A : H →ₗ.[ℝ] H} {μ : ℝ} {R : H →L[ℝ] H}
    (hsym : A.IsFormalAdjoint A) (hR : A.IsResolventAt μ R) :
    (R : H →ₗ[ℝ] H).IsSymmetric := by
  intro y z
  let wy : A.domain := ⟨R y, hR.mem_domain y⟩
  let wz : A.domain := ⟨R z, hR.mem_domain z⟩
  calc
    ⟪R y, z⟫_ℝ = ⟪(wy : H), μ • (wz : H) - A wz⟫_ℝ := by rw [hR.smul_sub_apply z]
    _ = μ * ⟪(wy : H), (wz : H)⟫_ℝ - ⟪(wy : H), A wz⟫_ℝ := by rw [inner_sub_right, inner_smul_right]
    _ = μ * ⟪(wy : H), (wz : H)⟫_ℝ - ⟪A wy, (wz : H)⟫_ℝ := by rw [hsym wy wz]
    _ = ⟪μ • (wy : H) - A wy, (wz : H)⟫_ℝ := by simp [inner_sub_left, inner_smul_left]
    _ = ⟪y, R z⟫_ℝ := by rw [hR.smul_sub_apply y]

/-- If `A` admits a compact resolvent operator `R` at `μ : ℝ`, then `A.HasCompactResolvent`. -/
theorem hasCompactResolvent_of_isResolventAt {A : H →ₗ.[ℝ] H} {μ : ℝ} {R : H →L[ℝ] H}
    (hR : A.IsResolventAt μ R) (hcomp : IsCompactOperator R) :
    A.HasCompactResolvent := by
  rw [LinearPMap.hasCompactResolvent_iff_isCompactOperator_resolvent hR.mem_resolventSet,
    A.resolvent_eq_of_isResolventAt hR]
  exact hcomp

private lemma ker_resolvent_eq_bot {A : H →ₗ.[ℝ] H} {μ : ℝ} {R : H →L[ℝ] H}
    (hR : A.IsResolventAt μ R) : LinearMap.ker (R : H →ₗ[ℝ] H) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro y hy
  have hy0 : R y = 0 := hy
  have h := hR.smul_sub_apply y
  have hdom0 : (⟨R y, hR.mem_domain y⟩ : A.domain) = 0 := Subtype.ext hy0
  rw [hdom0, hy0, smul_zero, A.map_zero, sub_zero] at h
  exact h.symm

private lemma eigenvector_of_resolvent_eigenvector {A : H →ₗ.[ℝ] H} {μ : ℝ} {R : H →L[ℝ] H}
    (hR : A.IsResolventAt μ R) {v : H} {ν : ℝ} (hν : ν ≠ 0) (hv : R v = ν • v) :
    ∃ hv_dom : v ∈ A.domain, A ⟨v, hv_dom⟩ = (μ - ν⁻¹) • v := by
  have hv_eq : v = ν⁻¹ • R v := by rw [hv, inv_smul_smul₀ hν]
  have hv_dom : v ∈ A.domain := hv_eq ▸ A.domain.smul_mem ν⁻¹ (hR.mem_domain v)
  refine ⟨hv_dom, ?_⟩
  have hsub : (⟨v, hv_dom⟩ : A.domain) = ν⁻¹ • ⟨R v, hR.mem_domain v⟩ := Subtype.ext hv_eq
  have hAv : A ⟨R v, hR.mem_domain v⟩ = μ • R v - v :=
    eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (hR.smul_sub_apply v)).symm
  rw [hsub, A.map_smul, hAv, hv, smul_sub, smul_comm ν⁻¹ μ, inv_smul_smul₀ hν, sub_smul]

private lemma countable_of_orthonormal_separable {ι : Type*} [SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i : ι ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hsq : ‖v i - v j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; ring
      have hlt : ‖v i - v j‖ < 1 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_left (v i) (v j) x, Metric.mem_ball.mp hxi, Metric.mem_ball.mp hxj]
      nlinarith [norm_nonneg (v i - v j)])
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))

private lemma infinite_of_hilbertBasis_not_finiteDimensional {ι : Type*}
    (hinf : ¬ FiniteDimensional ℝ H) (b : HilbertBasis ι ℝ H) : Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ : Fintype ι := Fintype.ofFinite ι
  let φ : H →ₗ[ℝ] (ι → ℝ) :=
    (lpSubmodule ℝ (fun _ : ι ↦ ℝ) 2).subtype.comp b.repr.toLinearEquiv.toLinearMap
  exact hinf (Module.Finite.of_injective φ fun _ _ hxy ↦ b.repr.injective (lp.ext hxy))

/-- Any inner product space admitting an `ℕ`-indexed orthonormal family is infinite-dimensional. -/
theorem not_finiteDimensional_of_orthonormal_nat {v : ℕ → H} (hv : Orthonormal ℝ v) :
    ¬ FiniteDimensional ℝ H := fun _ ↦ by
  have _ : Finite ℕ := hv.linearIndependent.finite
  exact not_finite ℕ

/-- A formally self-adjoint `LinearPMap` on a real Hilbert space admitting a bounded resolvent at
`μ : ℝ` is densely defined. -/
theorem dense_domain_of_isFormalAdjoint_of_isResolventAt [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    {μ : ℝ} {R : H →L[ℝ] H} (hsym : A.IsFormalAdjoint A) (hR : A.IsResolventAt μ R) :
    Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have hRz_zero : R z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    let x : A.domain := ⟨R (R z), hR.mem_domain (R z)⟩
    let w : A.domain := ⟨R z, hR.mem_domain z⟩
    calc
      ⟪R z, R z⟫_ℝ = ⟪μ • (x : H) - A x, (w : H)⟫_ℝ := by rw [hR.smul_sub_apply (R z)]
      _ = μ * ⟪(x : H), (w : H)⟫_ℝ - ⟪A x, (w : H)⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left]; rfl
      _ = μ * ⟪(x : H), (w : H)⟫_ℝ - ⟪(x : H), A w⟫_ℝ := by rw [hsym x w]
      _ = ⟪(x : H), μ • (w : H) - A w⟫_ℝ := by rw [inner_sub_right, inner_smul_right]
      _ = ⟪(x : H), z⟫_ℝ := by rw [hR.smul_sub_apply z]
      _ = 0 := (Submodule.mem_orthogonal A.domain z).mp hz x.1 x.2
  have hz_eq := hR.smul_sub_apply z
  have hdom0 : (⟨R z, hR.mem_domain z⟩ : A.domain) = 0 := Subtype.ext hRz_zero
  rw [hdom0, hRz_zero, smul_zero, A.map_zero, sub_zero] at hz_eq
  exact hz_eq.symm

/-- A formally self-adjoint `LinearPMap` on a real Hilbert space admitting a bounded resolvent at
`μ : ℝ` is self-adjoint (`A† = A`). -/
theorem isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    {μ : ℝ} {R : H →L[ℝ] H} (hsym : A.IsFormalAdjoint A) (hR : A.IsResolventAt μ R) :
    IsSelfAdjoint A := by
  have hdense := dense_domain_of_isFormalAdjoint_of_isResolventAt hsym hR
  have hle : A ≤ A† := hsym.le_adjoint hdense
  have hdom : A†.domain ≤ A.domain := by
    intro u hu
    let u' : A†.domain := ⟨u, hu⟩
    let y : H := μ • u - A† u'
    let w : A.domain := ⟨R y, hR.mem_domain y⟩
    have huw : u - (w : H) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      set z : H := u - (w : H)
      let x : A.domain := ⟨R z, hR.mem_domain z⟩
      have hx : μ • (x : H) - A x = z := hR.smul_sub_apply z
      have h1 : ⟪u, z⟫_ℝ = ⟪y, (x : H)⟫_ℝ := by
        calc
          ⟪u, z⟫_ℝ = ⟪u, μ • (x : H) - A x⟫_ℝ := by rw [hx]
          _ = μ * ⟪u, (x : H)⟫_ℝ - ⟪u, A x⟫_ℝ := by rw [inner_sub_right, inner_smul_right]
          _ = μ * ⟪u, (x : H)⟫_ℝ - ⟪A† u', (x : H)⟫_ℝ := by
              rw [((A.adjoint_isFormalAdjoint hdense) u' x).symm]
          _ = ⟪y, (x : H)⟫_ℝ := by simp [y, inner_sub_left, inner_smul_left]
      have h2 : ⟪(w : H), z⟫_ℝ = ⟪y, (x : H)⟫_ℝ := by
        calc
          ⟪(w : H), z⟫_ℝ = ⟪(w : H), μ • (x : H) - A x⟫_ℝ := by rw [hx]
          _ = μ * ⟪(w : H), (x : H)⟫_ℝ - ⟪(w : H), A x⟫_ℝ := by
              rw [inner_sub_right, inner_smul_right]
          _ = μ * ⟪(w : H), (x : H)⟫_ℝ - ⟪A w, (x : H)⟫_ℝ := by rw [hsym w x]
          _ = ⟪μ • (w : H) - A w, (x : H)⟫_ℝ := by simp [inner_sub_left, inner_smul_left]
          _ = ⟪y, (x : H)⟫_ℝ := by rw [hR.smul_sub_apply y]
      change ⟪u - (w : H), z⟫_ℝ = 0
      rw [inner_sub_left, h1, h2, sub_self]
    exact (sub_eq_zero.mp huw) ▸ w.2
  have hle' : A† ≤ A := ⟨hdom, fun _ _ hxy ↦ (hle.2 hxy.symm).symm⟩
  exact LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hle' hle)

/-- **Completeness of eigenvectors via compact resolvent**: if `A` is formally self-adjoint with a
compact resolvent `R` at `μ : ℝ`, and every nonzero eigenvector of `A` belongs to
`Submodule.span ℝ S`, then `(Submodule.span ℝ S)ᗮ = ⊥`. -/
theorem orthogonal_span_eigenvectors_eq_bot [CompleteSpace H] {A : H →ₗ.[ℝ] H} {μ : ℝ}
    {R : H →L[ℝ] H} (hsym : A.IsFormalAdjoint A) (hR : A.IsResolventAt μ R)
    (hcomp : IsCompactOperator R) (S : Set H)
    (heig_mem : ∀ (x : A.domain), (x : H) ≠ 0 → (∃ lam : ℝ, A x = lam • (x : H)) →
      (x : H) ∈ Submodule.span ℝ S) :
    (Submodule.span ℝ S)ᗮ = ⊥ := by
  obtain ⟨s, b, ν, hb, hν_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hcomp
      (isSymmetric_resolvent_of_isFormalAdjoint hsym hR) (ker_resolvent_eq_bot hR)
  have hsub : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ S := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [hb]
    obtain ⟨hdom, hAi⟩ := eigenvector_of_resolvent_eigenvector hR (hν_ne i) (hev i).apply_eq_smul
    exact heig_mem ⟨(i : H), hdom⟩ (hev i).right ⟨μ - (ν i)⁻¹, hAi⟩
  have hb_orth : (Submodule.span ℝ (Set.range b))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp b.dense_span
  exact le_bot_iff.mp ((Submodule.orthogonal_le hsub).trans hb_orth.le)

/-- **Countable orthonormal eigenbasis extraction**: on a separable infinite-dimensional real
Hilbert space, a formally self-adjoint operator `A` with compact resolvent `R` at `μ : ℝ` admits a
`HilbertBasis ℕ ℝ H` consisting of eigenvectors of `A`. -/
theorem exists_hilbertBasis_nat_eigenvectors_of_isResolventAt [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) {A : H →ₗ.[ℝ] H} {μ : ℝ} {R : H →L[ℝ] H}
    (hsym : A.IsFormalAdjoint A) (hR : A.IsResolventAt μ R) (hcomp : IsCompactOperator R) :
    ∃ (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ),
      ∀ n : ℕ, ∃ h : b n ∈ A.domain, A ⟨b n, h⟩ = eig n • b n := by
  obtain ⟨s, bs, ν, hbs, hν_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hcomp
      (isSymmetric_resolvent_of_isFormalAdjoint hsym hR) (ker_resolvent_eq_bot hR)
  have _ : Countable s := countable_of_orthonormal_separable bs.orthonormal
  have _ : Infinite s := infinite_of_hilbertBasis_not_finiteDimensional hinf bs
  let _ : Encodable s := Encodable.ofCountable s
  let _ : Denumerable s := Denumerable.ofEncodableOfInfinite s
  let e : s ≃ ℕ := Denumerable.eqv s
  let b : HilbertBasis ℕ ℝ H :=
    HilbertBasis.mk (bs.orthonormal.comp _ e.symm.injective) (by
      rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]; exact bs.dense_span.ge)
  refine ⟨b, fun n ↦ μ - (ν (e.symm n))⁻¹, fun n ↦ ?_⟩
  have hbn : b n = (e.symm n : H) := by rw [HilbertBasis.coe_mk, Function.comp_apply, hbs]
  rw [hbn]
  exact eigenvector_of_resolvent_eigenvector hR (hν_ne (e.symm n)) (hev (e.symm n)).apply_eq_smul

end SelfAdjointResolvent

/-! ### 4. $T$-coercive shifted variational form to compact resolvent -/

section TCoerciveResolvent

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def dualFromAmbientL (ι : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  (innerSL ℝ (E := V)).comp ι.adjoint

private lemma dualFromAmbientL_apply (ι : V →L[ℝ] H) (g : H) :
    dualFromAmbientL ι g = (innerSL ℝ g).comp ι := by
  ext φ; simp [dualFromAmbientL, ContinuousLinearMap.adjoint_inner_left]

/-- The shifted continuous bilinear form `(u, φ) ↦ a u φ - μ * ⟪ι u, ι φ⟫_ℝ` on `V`. -/
def shiftedBilinearForm (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (μ : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  a - μ • ((dualFromAmbientL ι).comp ι)

@[simp]
theorem shiftedBilinearForm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (μ : ℝ) (u φ : V) :
    shiftedBilinearForm a ι μ u φ = a u φ - μ * ⟪ι u, ι φ⟫_ℝ := by
  simp [shiftedBilinearForm, dualFromAmbientL_apply]

/-- Bounded resolvent operator `g ↦ - ι (hT.toDualEquiv.symm ((innerSL ℝ g).comp ι))` constructed
from a $T$-coercive shifted bilinear form `shiftedBilinearForm a ι μ`. -/
def tCoerciveResolventCLM {a : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {μ : ℝ}
    (hT : IsTCoercive (shiftedBilinearForm a ι μ)) : H →L[ℝ] H :=
  -(ι.comp (hT.toDualEquiv.symm.toContinuousLinearMap.comp (dualFromAmbientL ι)))

@[simp]
theorem tCoerciveResolventCLM_apply {a : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {μ : ℝ}
    (hT : IsTCoercive (shiftedBilinearForm a ι μ)) (g : H) :
    tCoerciveResolventCLM hT g = -ι (hT.toDualEquiv.symm ((innerSL ℝ g).comp ι)) := by
  simp [tCoerciveResolventCLM, dualFromAmbientL_apply]

/-- If `ι : V →L[ℝ] H` is a compact operator, then `tCoerciveResolventCLM hT` is compact. -/
theorem isCompactOperator_tCoerciveResolventCLM {a : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H}
    {μ : ℝ} (hT : IsTCoercive (shiftedBilinearForm a ι μ)) (hι : IsCompactOperator ι) :
    IsCompactOperator (tCoerciveResolventCLM hT) := by
  change IsCompactOperator ⇑(-(ι.comp
    (hT.toDualEquiv.symm.toContinuousLinearMap.comp (dualFromAmbientL ι))))
  exact (hι.comp_clm (hT.toDualEquiv.symm.toContinuousLinearMap.comp (dualFromAmbientL ι))).neg

/-- **Shifted $T$-coercive variational realization of the resolvent**: if `A` is formally
self-adjoint, `shiftedBilinearForm a ι μ` is $T$-coercive, and weak solutions in `V` belong to
`A.domain` with `A ⟨ι u, _⟩ - μ • ι u = g`, then `tCoerciveResolventCLM hT` is the resolvent of
`A` at `μ`. -/
theorem isResolventAt_tCoerciveResolventCLM {A : H →ₗ.[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ}
    {ι : V →L[ℝ] H} {μ : ℝ} (hsym : A.IsFormalAdjoint A)
    (hvar : ∀ (u : V) (g : H), (∀ φ : V, a u φ - μ * ⟪ι u, ι φ⟫_ℝ = ⟪g, ι φ⟫_ℝ) →
      ∃ hu : ι u ∈ A.domain, A ⟨ι u, hu⟩ - μ • ι u = g)
    (hT : IsTCoercive (shiftedBilinearForm a ι μ)) :
    A.IsResolventAt μ (tCoerciveResolventCLM hT) := by
  have hright : ∀ g : H, ∃ hm : tCoerciveResolventCLM hT g ∈ A.domain,
      μ • tCoerciveResolventCLM hT g - A ⟨tCoerciveResolventCLM hT g, hm⟩ = g := fun g ↦ by
    let u : V := -hT.toDualEquiv.symm ((innerSL ℝ g).comp ι)
    have hsol : ∀ φ : V, a u φ - μ * ⟪ι u, ι φ⟫_ℝ = ⟪-g, ι φ⟫_ℝ := fun φ ↦ by
      have h1 := hT.apply_toDualEquiv_symm ((innerSL ℝ g).comp ι) φ
      simp only [shiftedBilinearForm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        at h1
      simp only [u, map_neg, neg_apply, inner_neg_left]; linarith
    obtain ⟨hu, hAu⟩ := hvar u (-g) hsol
    have hR_eq : tCoerciveResolventCLM hT g = ι u := by simp [u]
    refine ⟨hR_eq.symm ▸ hu, ?_⟩
    have hdom_eq : (⟨tCoerciveResolventCLM hT g, hR_eq.symm ▸ hu⟩ : A.domain) = ⟨ι u, hu⟩ :=
      Subtype.ext hR_eq
    rw [hdom_eq, hR_eq]; simpa [neg_sub] using congrArg Neg.neg hAu
  refine
    { mem_domain := fun g ↦ (hright g).choose
      smul_sub_apply := fun g ↦ (hright g).choose_spec
      apply_smul_sub := fun x ↦ ?_ }
  set g : H := μ • (x : H) - A x
  let w : A.domain := ⟨tCoerciveResolventCLM hT g, (hright g).choose⟩
  have hw : μ • (w : H) - A w = g := (hright g).choose_spec
  let z : A.domain := x - w
  have hz_ker : μ • (z : H) - A z = 0 := by
    rw [Submodule.coe_sub, A.map_sub, smul_sub, sub_sub_sub_comm, hw, sub_self]
  have hz_zero : (z : H) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    let v : A.domain := ⟨tCoerciveResolventCLM hT (z : H), (hright (z : H)).choose⟩
    have hv : μ • (v : H) - A v = (z : H) := (hright (z : H)).choose_spec
    calc
      ⟪(z : H), (z : H)⟫_ℝ = ⟪(z : H), μ • (v : H) - A v⟫_ℝ := by nth_rw 2 [← hv]
      _ = μ * ⟪(z : H), (v : H)⟫_ℝ - ⟪(z : H), A v⟫_ℝ := by rw [inner_sub_right, inner_smul_right]
      _ = μ * ⟪(z : H), (v : H)⟫_ℝ - ⟪A z, (v : H)⟫_ℝ := by rw [hsym z v]
      _ = ⟪μ • (z : H) - A z, (v : H)⟫_ℝ := by simp [inner_sub_left, inner_smul_left]
      _ = 0 := by rw [hz_ker, inner_zero_left]
  exact (sub_eq_zero.mp hz_zero).symm

/-- Combined self-adjointness and compact-resolvent package for an operator `A` realized by a
compactly embedded $T$-coercive shifted variational form. -/
theorem isSelfAdjoint_and_hasCompactResolvent_of_isTCoercive_shiftedBilinearForm
    {A : H →ₗ.[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {μ : ℝ}
    (hsym : A.IsFormalAdjoint A) (hι : IsCompactOperator ι)
    (hvar : ∀ (u : V) (g : H), (∀ φ : V, a u φ - μ * ⟪ι u, ι φ⟫_ℝ = ⟪g, ι φ⟫_ℝ) →
      ∃ hu : ι u ∈ A.domain, A ⟨ι u, hu⟩ - μ • ι u = g)
    (hT : IsTCoercive (shiftedBilinearForm a ι μ)) :
    IsSelfAdjoint A ∧ A.HasCompactResolvent := by
  have hR := isResolventAt_tCoerciveResolventCLM hsym hvar hT
  exact ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt hsym hR,
    hasCompactResolvent_of_isResolventAt hR (isCompactOperator_tCoerciveResolventCLM hT hι)⟩

end TCoerciveResolvent

/-! ### 5. Riesz bases via `ContinuousLinearEquiv` and biorthogonal dual families -/

section RieszBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma dense_span_range_comp_cle (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) :
    Dense (Submodule.span ℝ (Set.range fun i ↦ e (b i)) : Set H) := by
  have hrange : Set.range (fun i ↦ e (b i)) = (e : H →ₗ[ℝ] H) '' Set.range b := by ext x; simp
  rw [hrange, ← LinearMap.map_span]
  exact e.surjective.denseRange.dense_image e.continuous
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)

/-- Image of a `HilbertBasis` under a bounded linear isomorphism `e : H ≃L[ℝ] H` on a nontrivial
real Hilbert space is a Riesz basis with frame bounds `‖e.symm‖⁻¹ ^ 2` and `‖e‖ ^ 2`. -/
theorem isRieszBasis_of_continuousLinearEquiv [Nontrivial H]
    (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) :
    InnerProductSpace.IsRieszBasis ℝ (fun i ↦ e (b i))
      (‖(e.symm : H →L[ℝ] H)‖⁻¹ ^ 2) (‖(e : H →L[ℝ] H)‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hsymm_pos : 0 < ‖(e.symm : H →L[ℝ] H)‖ := by
    by_contra hle
    have hzero : (e.symm : H →L[ℝ] H) = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    exact hx₀ (by calc
      x₀ = e ((e.symm : H →L[ℝ] H) x₀) := (e.apply_symm_apply x₀).symm
      _ = 0 := by rw [hzero]; simp)
  have hinv_le : ‖(e.symm : H →L[ℝ] H)‖⁻¹ ≤ ‖(e : H →L[ℝ] H)‖ := by
    rw [inv_le_iff_one_le_mul₀' hsymm_pos, mul_comm]
    refine (le_mul_iff_one_le_left hx₀_pos).mp ?_
    calc
      ‖x₀‖ = ‖(e : H →L[ℝ] H) ((e.symm : H →L[ℝ] H) x₀)‖ := by simp
      _ ≤ ‖(e : H →L[ℝ] H)‖ * ‖(e.symm : H →L[ℝ] H) x₀‖ := (e : H →L[ℝ] H).le_opNorm _
      _ ≤ ‖(e : H →L[ℝ] H)‖ * (‖(e.symm : H →L[ℝ] H)‖ * ‖x₀‖) :=
          mul_le_mul_of_nonneg_left ((e.symm : H →L[ℝ] H).le_opNorm x₀) (norm_nonneg _)
      _ = (‖(e : H →L[ℝ] H)‖ * ‖(e.symm : H →L[ℝ] H)‖) * ‖x₀‖ := by ring
  rw [InnerProductSpace.isRieszBasis_iff]
  refine ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr
    ⟨pow_pos (inv_pos.mpr hsymm_pos) 2, pow_le_pow_left₀ (by positivity) hinv_le 2,
      fun s c ↦ ?_⟩, dense_span_range_comp_cle b e⟩
  set w : H := ∑ i ∈ s, c i • b i
  have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    simpa [w, LinearIsometry.toSpanSingleton_apply] using
      b.orthonormal.orthogonalFamily.norm_sum c s
  have hew : ∑ i ∈ s, c i • e (b i) = (e : H →L[ℝ] H) w := by simp [w, map_sum, map_smul]
  rw [hew, ← hw_sq]
  refine ⟨?_, ?_⟩
  · have hlow : ‖(e.symm : H →L[ℝ] H)‖⁻¹ * ‖w‖ ≤ ‖(e : H →L[ℝ] H) w‖ := by
      rw [inv_mul_le_iff₀ hsymm_pos]
      simpa using (e.symm : H →L[ℝ] H).le_opNorm ((e : H →L[ℝ] H) w)
    exact (pow_le_pow_left₀ (by positivity) hlow 2).trans_eq' (by ring)
  · exact (pow_le_pow_left₀ (norm_nonneg _) ((e : H →L[ℝ] H).le_opNorm w) 2).trans_eq (by ring)

variable [CompleteSpace H]

/-- The biorthogonal dual family `i ↦ (e.symm)† (b i)` associated with a Riesz basis `i ↦ e (b i)`.
-/
def rieszDualFamily (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) (i : ι) : H :=
  (e.symm : H →L[ℝ] H).adjoint (b i)

theorem rieszDualFamily_def (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) :
    rieszDualFamily b e = fun i ↦ (e.symm : H →L[ℝ] H).adjoint (b i) := (rfl)

@[simp]
theorem rieszDualFamily_apply (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) (i : ι) :
    rieszDualFamily b e i = (e.symm : H →L[ℝ] H).adjoint (b i) := (rfl)

/-- Biorthogonality relation `⟪e (b i), rieszDualFamily b e j⟫_ℝ = δ_{i, j}`. -/
theorem inner_rieszBasis_rieszDualFamily [DecidableEq ι] (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H)
    (i j : ι) :
    ⟪e (b i), rieszDualFamily b e j⟫_ℝ = if i = j then 1 else 0 := by
  rw [rieszDualFamily_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, orthonormal_iff_ite.mp b.orthonormal i j]

/-- Uniqueness of the biorthogonal dual family of `i ↦ e (b i)`. -/
theorem rieszDualFamily_unique [DecidableEq ι] (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) {σ : ι → H}
    (hσ : ∀ i j : ι, ⟪e (b i), σ j⟫_ℝ = if i = j then 1 else 0) :
    σ = rieszDualFamily b e := by
  funext j
  suffices hdiff : σ j - rieszDualFamily b e j = 0 from sub_eq_zero.mp hdiff
  have horth_bot : (Submodule.span ℝ (Set.range fun i ↦ e (b i)))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp
      (Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_range_comp_cle b e))
  have hmem : σ j - rieszDualFamily b e j ∈
      (Submodule.span ℝ (Set.range fun i ↦ e (b i)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    have hle : Submodule.span ℝ (Set.range fun i ↦ e (b i)) ≤
        LinearMap.ker (innerSL ℝ (σ j - rieszDualFamily b e j)).toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      change ⟪σ j - rieszDualFamily b e j, e (b i)⟫_ℝ = 0
      rw [real_inner_comm, inner_sub_right, hσ i j, inner_rieszBasis_rieszDualFamily b e i j,
        sub_self]
    intro u hu
    have hu0 : ⟪σ j - rieszDualFamily b e j, u⟫_ℝ = 0 := hle hu
    rwa [real_inner_comm]
  rwa [horth_bot, Submodule.mem_bot] at hmem

/-- Unconditional norm-convergent Riesz-basis expansion
`f = ∑' i, ⟪rieszDualFamily b e i, f⟫_ℝ • e (b i)` for every `f : H`. -/
theorem hasSum_rieszBasis_expansion (b : HilbertBasis ι ℝ H) (e : H ≃L[ℝ] H) (f : H) :
    HasSum (fun i ↦ ⟪rieszDualFamily b e i, f⟫_ℝ • e (b i)) f := by
  have hrepr : ∀ i : ι, ⟪rieszDualFamily b e i, f⟫_ℝ = b.repr (e.symm f) i := fun i ↦ by
    rw [rieszDualFamily_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearEquiv.coe_coe, b.repr_apply_apply]
  have hmap := (e : H →L[ℝ] H).hasSum (b.hasSum_repr (e.symm f))
  simpa only [hrepr, map_smul, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hmap

end RieszBasis

end Papers.arxiv_2407_06661
