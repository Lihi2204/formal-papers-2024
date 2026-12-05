module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.AdaptedFrame
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Parametric Linear Transport ODEs and Transverse Flowbox Coordinates

Formalization (in Lean under standard Lean axioms) of the smooth parametric one-dimensional linear
initial-value problem solver on Euclidean product boxes, adapted frame restrictions and smooth
manifold cutoffs, and local transverse flowbox coordinates around points of an isometric immersion
`f : M² → M₀³` supporting the local PDE extension constructions in Section 4 of Jukka Tuomela,
*"On the restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.linearODESol`, `contDiffOn_linearODESol`, `linearODESol_zero`,
  `hasDerivAt_linearODESol`: smooth integrating-factor solution of `∂_t w(x, t) = C(x, t) w + G`
  with `w(x, 0) = 0` on `V ×ˢ Ioo (-ε) ε`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.restrict`: restriction of an adapted
  orthonormal frame to smaller open neighborhoods.
- `Papers.arxiv_2405_11562.FlowboxAt`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.exists_transverse_flowbox`: local smooth
  flowbox chart straightening an arbitrary transverse smooth ambient vector field `Z` near `f x₀`.

## Source correspondence

- `laplace.tex`, Section 4, lines 387–422 and 518–528 (local
  existence for first-order transport equations with initial data prescribed on the submanifold).
-/

public section

open Bundle FiberBundle Filter Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### 1. Smooth Parametric 1D Linear ODE Solver on `E × ℝ` -/

section ParametricLinearODE

private def paramInt {E : Type*} (K : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, p.2 * K (p.1, s * p.2)

private lemma mem_box_scale {E : Type*} {V : Set E} {ε : ℝ}
    {p : E × ℝ} (hp : p ∈ V ×ˢ Ioo (-ε) ε) {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    (p.1, s * p.2) ∈ V ×ˢ Ioo (-ε) ε := by
  have hs' : 0 ≤ s ∧ s ≤ 1 := by rwa [uIcc_of_le zero_le_one] at hs
  refine ⟨hp.1, ?_⟩
  have hp2 : |p.2| < ε := abs_lt.mpr hp.2
  rw [mem_Ioo, ← abs_lt]
  calc |s * p.2| = |s| * |p.2| := abs_mul s p.2
    _ ≤ 1 * |p.2| :=
      mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hs'.1]; exact hs'.2) (abs_nonneg p.2)
    _ < ε := by linarith

private lemma contDiffOn_paramInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {ε : ℝ} {K : E × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ K (V ×ˢ Ioo (-ε) ε)) :
    ContDiffOn ℝ ∞ (paramInt K) (V ×ˢ Ioo (-ε) ε) := by
  have hopen : IsOpen (V ×ˢ Ioo (-ε) ε) := hV.prod isOpen_Ioo
  let g : (E × ℝ) → ℝ → ℝ := fun p s ↦ p.2 * K (p.1, s * p.2)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g.uncurry ((V ×ˢ Ioo (-ε) ε) ×ˢ uIcc (0 : ℝ) 1) := by
    have hmap : ContDiff ℝ ∞ (fun q : (E × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
    have hcomp : ContDiffOn ℝ ∞ (fun q : (E × ℝ) × ℝ ↦ K (q.1.1, q.2 * q.1.2))
        ((V ×ˢ Ioo (-ε) ε) ×ˢ uIcc (0 : ℝ) 1) :=
      hK.comp hmap.contDiffOn fun q hq ↦ mem_box_scale hq.1 hq.2
    exact (contDiff_snd.comp contDiff_fst).contDiffOn.mul hcomp
  exact ContDiffOn.parametric_intervalIntegral hopen hg

private lemma paramInt_eq_integral {E : Type*} (K : E × ℝ → ℝ) (x : E) (τ : ℝ) :
    paramInt K (x, τ) = ∫ u in (0 : ℝ)..τ, K (x, u) := by
  rw [paramInt, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_right (fun u ↦ K (x, u)) τ, zero_mul, one_mul]

private lemma paramInt_zero {E : Type*} (K : E × ℝ → ℝ) (x : E) :
    paramInt K (x, 0) = 0 := by
  rw [paramInt_eq_integral, intervalIntegral.integral_same]

private lemma hasDerivAt_paramInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ε : ℝ} (hε : 0 < ε) {K : E × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ K (V ×ˢ Ioo (-ε) ε)) {x : E} (hx : x ∈ V)
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (fun τ ↦ paramInt K (x, τ)) (K (x, t)) t := by
  simp_rw [paramInt_eq_integral]
  have hcont : ContinuousOn (fun u ↦ K (x, u)) (Ioo (-ε) ε) :=
    hK.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hx, hu⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-ε) ε := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) hu1, lt_of_le_of_lt hu2 ht.2⟩
    · exact ⟨lt_of_lt_of_le ht.1 hu1, lt_of_le_of_lt hu2 hε⟩
  have hint : IntervalIntegrable (fun u ↦ K (x, u)) MeasureTheory.volume 0 t :=
    (hcont.mono hsub).intervalIntegrable
  have hcat : ContinuousAt (fun u ↦ K (x, u)) t :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont t ht) hcat

/-- Explicit integrating-factor solution of the parametric one-dimensional linear initial-value
problem `∂_t w(x, t) = C(x, t) w(x, t) + G(x, t)` with initial condition `w(x, 0) = 0`. -/
def linearODESol {E : Type*} (C G : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  Real.exp (paramInt C p) * paramInt (fun q ↦ Real.exp (-paramInt C q) * G q) p

/-- Smoothness of `linearODESol C G` on a product box `V ×ˢ Ioo (-ε) ε` when `C` and `G` are
smooth on `V ×ˢ Ioo (-ε) ε`. -/
theorem contDiffOn_linearODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {ε : ℝ} {C G : E × ℝ → ℝ}
    (hC : ContDiffOn ℝ ∞ C (V ×ˢ Ioo (-ε) ε))
    (hG : ContDiffOn ℝ ∞ G (V ×ˢ Ioo (-ε) ε)) :
    ContDiffOn ℝ ∞ (linearODESol C G) (V ×ˢ Ioo (-ε) ε) := by
  have hA : ContDiffOn ℝ ∞ (paramInt C) (V ×ˢ Ioo (-ε) ε) := contDiffOn_paramInt hV hC
  have hG' : ContDiffOn ℝ ∞ (fun q ↦ Real.exp (-paramInt C q) * G q) (V ×ˢ Ioo (-ε) ε) :=
    (Real.contDiff_exp.comp_contDiffOn hA.neg).mul hG
  exact (Real.contDiff_exp.comp_contDiffOn hA).mul (contDiffOn_paramInt hV hG')

/-- Initial condition `linearODESol C G (x, 0) = 0` along the slice `t = 0`. -/
@[simp]
theorem linearODESol_zero {E : Type*} (C G : E × ℝ → ℝ) (x : E) :
    linearODESol C G (x, 0) = 0 := by
  simp [linearODESol, paramInt_zero]

/-- Pointwise time-derivative identity `∂_t (linearODESol C G)(x, t) = C(x, t) w(x, t) + G(x, t)`
on `V ×ˢ Ioo (-ε) ε`. -/
theorem hasDerivAt_linearODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {ε : ℝ} (hε : 0 < ε) {C G : E × ℝ → ℝ}
    (hC : ContDiffOn ℝ ∞ C (V ×ˢ Ioo (-ε) ε))
    (hG : ContDiffOn ℝ ∞ G (V ×ˢ Ioo (-ε) ε))
    {x : E} (hx : x ∈ V) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (fun τ ↦ linearODESol C G (x, τ))
      (C (x, t) * linearODESol C G (x, t) + G (x, t)) t := by
  have hA_smooth : ContDiffOn ℝ ∞ (paramInt C) (V ×ˢ Ioo (-ε) ε) := contDiffOn_paramInt hV hC
  have hG'_smooth : ContDiffOn ℝ ∞ (fun q ↦ Real.exp (-paramInt C q) * G q) (V ×ˢ Ioo (-ε) ε) :=
    (Real.contDiff_exp.comp_contDiffOn hA_smooth.neg).mul hG
  have hd_prod := (hasDerivAt_paramInt hε hC hx ht).exp.mul
    (hasDerivAt_paramInt hε hG'_smooth hx ht)
  refine hd_prod.congr_deriv ?_
  dsimp only [linearODESol]
  have hexp : Real.exp (paramInt C (x, t)) * Real.exp (-paramInt C (x, t)) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]
  calc
    Real.exp (paramInt C (x, t)) * C (x, t) *
        paramInt (fun q ↦ Real.exp (-paramInt C q) * G q) (x, t) +
      Real.exp (paramInt C (x, t)) * (Real.exp (-paramInt C (x, t)) * G (x, t))
      = C (x, t) * (Real.exp (paramInt C (x, t)) *
          paramInt (fun q ↦ Real.exp (-paramInt C q) * G q) (x, t)) +
        (Real.exp (paramInt C (x, t)) * Real.exp (-paramInt C (x, t))) * G (x, t) := by ring
    _ = C (x, t) * (Real.exp (paramInt C (x, t)) *
          paramInt (fun q ↦ Real.exp (-paramInt C q) * G q) (x, t)) + G (x, t) := by
        rw [hexp, one_mul]

end ParametricLinearODE

/-! ### 2. Adapted Frame Restriction and Smooth Cutoff Helpers -/

section CutoffHelpers

/-- Multiplying a scalar function smooth on an open set `W₀` by a globally smooth cutoff supported
inside `W₀` yields a globally smooth scalar function on `M₀`. -/
theorem contMDiff_cutoff_mul
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {W₀ : Set M₀} (hW₀ : IsOpen W₀) {χ : M₀ → ℝ} (hχ : CMDiff ∞ χ)
    (hsupp : tsupport χ ⊆ W₀) {g : M₀ → ℝ} (hg : ContMDiffOn I₀ 𝓘(ℝ) ∞ g W₀) :
    CMDiff ∞ (fun y ↦ χ y * g y) := by
  intro y
  by_cases hy : y ∈ W₀
  · exact (hχ y).mul (hg.contMDiffAt (hW₀.mem_nhds hy))
  · have hnot : y ∉ tsupport χ := fun h ↦ hy (hsupp h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- Around any point `y₀ ∈ W₀` of an open set in a finite-dimensional Hausdorff smooth manifold,
there exists a globally smooth cutoff `χ : M₀ → ℝ` supported inside `W₀` that equals `1` on an
open neighborhood `W₀' ⊆ W₀` of `y₀`. -/
theorem exists_smooth_cutoff_eq_one_nhds
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀]
    {y₀ : M₀} {W₀ : Set M₀} (hW₀ : IsOpen W₀) (hy₀ : y₀ ∈ W₀) :
    ∃ (χ : M₀ → ℝ) (W₀' : Set M₀),
      CMDiff ∞ χ ∧ tsupport χ ⊆ W₀ ∧ IsOpen W₀' ∧ y₀ ∈ W₀' ∧ W₀' ⊆ W₀ ∧
        ∀ y ∈ W₀', χ y = 1 := by
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I₀) y₀).mem_iff.mp (hW₀.mem_nhds hy₀)
  let W₀' : Set M₀ :=
    W₀ ∩ ((chartAt H₀ y₀).source ∩ extChartAt I₀ y₀ ⁻¹' ball (extChartAt I₀ y₀ y₀) ρ.rIn)
  have hW₀'_open : IsOpen W₀' :=
    hW₀.inter (isOpen_extChartAt_preimage y₀ isOpen_ball)
  have hy₀' : y₀ ∈ W₀' :=
    ⟨hy₀, mem_chart_source H₀ y₀, by rw [mem_preimage, mem_ball, dist_self]; exact ρ.rIn_pos⟩
  refine ⟨ρ, W₀', ρ.contMDiff, hρ, hW₀'_open, hy₀', inter_subset_left, fun y hy ↦ ?_⟩
  exact ρ.one_of_dist_le hy.2.1 (le_of_lt hy.2.2)

end CutoffHelpers

namespace AdaptedOrthonormalFrameOn

section Restrict

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- Restrict an adapted orthonormal moving frame to smaller open neighborhoods `W ⊆ U` and
`W₀ ⊆ U₀` satisfying `Set.MapsTo f W W₀`. -/
def restrict {W : Set M} {W₀ : Set M₀} (hW_open : IsOpen W) (hW₀_open : IsOpen W₀)
    (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀) (hmaps : Set.MapsTo f W W₀) :
    AdaptedOrthonormalFrameOn I I₀ f W W₀ where
  dim_eq := F.dim_eq
  dim₀_eq := F.dim₀_eq
  isOpen_dom := hW_open
  isOpen_cod := hW₀_open
  mapsTo := hmaps
  b := F.b
  isLocalFrameOn_b :=
    { linearIndependent := fun hy ↦ F.isLocalFrameOn_b.linearIndependent (hW₀_sub hy)
      generating := fun hy ↦ F.isLocalFrameOn_b.generating (hW₀_sub hy)
      contMDiffOn := fun i ↦ (F.isLocalFrameOn_b.contMDiffOn i).mono hW₀_sub }
  orthonormal_b := fun y hy ↦ F.orthonormal_b y (hW₀_sub hy)
  bz := F.bz
  isLocalFrameOn_bz :=
    { linearIndependent := fun hx ↦ F.isLocalFrameOn_bz.linearIndependent (hW_sub hx)
      generating := fun hx ↦ F.isLocalFrameOn_bz.generating (hW_sub hx)
      contMDiffOn := fun i ↦ (F.isLocalFrameOn_bz.contMDiffOn i).mono hW_sub }
  orthonormal_bz := fun x hx ↦ F.orthonormal_bz x (hW_sub hx)
  tangent_adapted := fun x hx i ↦ F.tangent_adapted x (hW_sub hx) i

@[simp]
theorem restrict_b {W : Set M} {W₀ : Set M₀} (hW_open : IsOpen W) (hW₀_open : IsOpen W₀)
    (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀) (hmaps : Set.MapsTo f W W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).b = F.b := (rfl)

@[simp]
theorem restrict_bz {W : Set M} {W₀ : Set M₀} (hW_open : IsOpen W) (hW₀_open : IsOpen W₀)
    (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀) (hmaps : Set.MapsTo f W W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).bz = F.bz := (rfl)

end Restrict

end AdaptedOrthonormalFrameOn

/-! ### 3. Local Transverse Flowbox Diffeomorphism -/

/-- Local smooth flowbox coordinate data around `x₀ ∈ U` and `f x₀ ∈ U₀` straightening a smooth
ambient vector field `Z` transverse to `df(T_{x₀} M)` into the coordinate field `∂_t` on a product
box `V_E ×ˢ Ioo (-ε) ε` while sending `V_M ⊆ U` into the zero slice `t = 0`. -/
structure FlowboxAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    (f : M → M₀) (U : Set M) (U₀ : Set M₀)
    (Z : Π y : M₀, TangentSpace I₀ y) (x₀ : M) where
  /-- Tangential chart domain in the model space `E`. -/
  V_E : Set E
  /-- Openness of `V_E`. -/
  isOpen_VE : IsOpen V_E
  /-- Inclusion of `V_E` in the target of `extChartAt I x₀`. -/
  VE_sub_target : V_E ⊆ (extChartAt I x₀).target
  /-- Transverse flow-time radius `ε > 0`. -/
  ε : ℝ
  /-- Positivity of `ε`. -/
  ε_pos : 0 < ε
  /-- Open submanifold neighborhood `V_M ⊆ U` of `x₀`. -/
  V_M : Set M
  /-- Openness of `V_M`. -/
  isOpen_VM : IsOpen V_M
  /-- Basepoint membership `x₀ ∈ V_M`. -/
  mem_VM : x₀ ∈ V_M
  /-- Inclusion `V_M ⊆ U`. -/
  VM_sub : V_M ⊆ U
  /-- Open ambient flowbox neighborhood `W₀ ⊆ U₀` of `f x₀`. -/
  W₀ : Set M₀
  /-- Openness of `W₀`. -/
  isOpen_W₀ : IsOpen W₀
  /-- Basepoint membership `f x₀ ∈ W₀`. -/
  mem_W₀ : f x₀ ∈ W₀
  /-- Inclusion `W₀ ⊆ U₀`. -/
  W₀_sub : W₀ ⊆ U₀
  /-- `f` maps `V_M` into `W₀`. -/
  mapsTo_f : Set.MapsTo f V_M W₀
  /-- Forward flowbox chart `W₀ → E × ℝ`. -/
  toCoord : M₀ → E × ℝ
  /-- Inverse flowbox parameterization `V_E ×ˢ Ioo (-ε) ε → W₀`. -/
  fromCoord : E × ℝ → M₀
  /-- Smoothness of `toCoord` on `W₀`. -/
  contMDiffOn_toCoord : ContMDiffOn I₀ 𝓘(ℝ, E × ℝ) ∞ toCoord W₀
  /-- Smoothness of `fromCoord` on `V_E ×ˢ Ioo (-ε) ε`. -/
  contMDiffOn_fromCoord : ContMDiffOn 𝓘(ℝ, E × ℝ) I₀ ∞ fromCoord (V_E ×ˢ Ioo (-ε) ε)
  /-- `toCoord` maps `W₀` into `V_E ×ˢ Ioo (-ε) ε`. -/
  mapsTo_toCoord : Set.MapsTo toCoord W₀ (V_E ×ˢ Ioo (-ε) ε)
  /-- `fromCoord` maps `V_E ×ˢ Ioo (-ε) ε` into `W₀`. -/
  mapsTo_fromCoord : Set.MapsTo fromCoord (V_E ×ˢ Ioo (-ε) ε) W₀
  /-- Left inverse identity on `V_E ×ˢ Ioo (-ε) ε`. -/
  left_inv_box : ∀ p ∈ V_E ×ˢ Ioo (-ε) ε, toCoord (fromCoord p) = p
  /-- Right inverse identity on `W₀`. -/
  right_inv_box : ∀ y ∈ W₀, fromCoord (toCoord y) = y
  /-- Points of `f '' V_M` map to `(extChartAt I x₀ x, 0)` on the `t = 0` slice. -/
  toCoord_f : ∀ x ∈ V_M, toCoord (f x) = (extChartAt I x₀ x, 0)
  /-- Left inverse of `extChartAt I x₀` on `V_M`. -/
  left_inv_VM : ∀ x ∈ V_M, (extChartAt I x₀).symm (extChartAt I x₀ x) = x
  /-- `(extChartAt I x₀).symm` maps `V_E` into `V_M`. -/
  symm_VE_mem_VM : ∀ ξ ∈ V_E, (extChartAt I x₀).symm ξ ∈ V_M
  /-- Flow lines `t ↦ fromCoord (ξ, t)` are integral curves of `Z` on `Ioo (-ε) ε`. -/
  integralCurve : ∀ ξ ∈ V_E,
    IsMIntegralCurveOn (fun t ↦ fromCoord (ξ, t)) Z (Ioo (-ε) ε)

namespace FlowboxAt

section API

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  {Z : Π y : M₀, TangentSpace I₀ y} {x₀ : M}

/-- Pulling back a smooth function on `U` along `(extChartAt I x₀).symm` gives a smooth function on
the tangential Euclidean domain `B.V_E`. -/
theorem contDiffOn_symm_comp [IsManifold I ∞ M] (B : FlowboxAt I I₀ f U U₀ Z x₀)
    {a : M → ℝ} (ha : ContMDiffOn I 𝓘(ℝ) ∞ a U) :
    ContDiffOn ℝ ∞ (fun ξ ↦ a ((extChartAt I x₀).symm ξ)) B.V_E :=
  (ha.comp ((contMDiffOn_extChartAt_symm x₀).mono B.VE_sub_target)
    fun ξ hξ ↦ B.VM_sub (B.symm_VE_mem_VM ξ hξ)).contDiffOn

/-- Pulling back a smooth function on the Euclidean box `B.V_E ×ˢ Ioo (-B.ε) B.ε` along `B.toCoord`
yields a smooth scalar function on `B.W₀`. -/
theorem contMDiffOn_pullback (B : FlowboxAt I I₀ f U U₀ Z x₀)
    {H_box : E × ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H_box (B.V_E ×ˢ Ioo (-B.ε) B.ε)) :
    ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ H_box (B.toCoord y)) B.W₀ :=
  hH.contMDiffOn.comp B.contMDiffOn_toCoord B.mapsTo_toCoord

/-- Directional derivative along `Z` of a function pulled back from the flowbox coordinates equals
its partial derivative with respect to the transverse coordinate `t`. -/
theorem mvfderiv_pullback_eq (B : FlowboxAt I I₀ f U U₀ Z x₀)
    {H_box : E × ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H_box (B.V_E ×ˢ Ioo (-B.ε) B.ε))
    {y : M₀} (hy : y ∈ B.W₀) {val : ℝ}
    (hder : HasDerivAt (fun s ↦ H_box ((B.toCoord y).1, s)) val (B.toCoord y).2) :
    mvfderiv I₀ (fun z ↦ H_box (B.toCoord z)) y (Z y) = val := by
  set ξ := (B.toCoord y).1
  set t := (B.toCoord y).2
  have hp : B.toCoord y ∈ B.V_E ×ˢ Ioo (-B.ε) B.ε := B.mapsTo_toCoord hy
  have hξ : ξ ∈ B.V_E := hp.1
  have ht : t ∈ Ioo (-B.ε) B.ε := hp.2
  let γ : ℝ → M₀ := fun s ↦ B.fromCoord (ξ, s)
  have hγt : γ t = y := by
    change B.fromCoord (ξ, t) = y
    rw [Prod.mk.eta]
    exact B.right_inv_box y hy
  have hIoo_nhds : Ioo (-B.ε) B.ε ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hγ_int : HasMFDerivAt 𝓘(ℝ, ℝ) I₀ γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (γ t))) :=
    ((B.integralCurve ξ hξ) t ht).hasMFDerivAt hIoo_nhds
  let h : M₀ → ℝ := fun z ↦ H_box (B.toCoord z)
  have hh_md : MDiffAt h (γ t) := by
    rw [hγt]
    exact ((B.contMDiffOn_pullback hH).contMDiffAt (B.isOpen_W₀.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hd_curve : HasDerivAt (h ∘ γ) (mvfderiv I₀ h (γ t) (Z (γ t))) t :=
    TauCeti.Manifold.hasDerivAt_comp_curve hh_md hγ_int
  have hev : (h ∘ γ) =ᶠ[𝓝 t] fun s ↦ H_box (ξ, s) := by
    filter_upwards [hIoo_nhds] with s hs
    change H_box (B.toCoord (B.fromCoord (ξ, s))) = H_box (ξ, s)
    rw [B.left_inv_box (ξ, s) ⟨hξ, hs⟩]
  have hd_eq := (hd_curve.congr_of_eventuallyEq hev.symm).unique hder
  rwa [hγt] at hd_eq

end API

end FlowboxAt

namespace AdaptedOrthonormalFrameOn

/-- Existence of local smooth flowbox coordinates around `x₀ ∈ U` and `f x₀ ∈ U₀` straightening
any smooth ambient vector field `Z` on `U₀` that is transverse to `df(T_{x₀} M)` at `f x₀`. -/
theorem exists_transverse_flowbox
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) {x₀ : M} (hx₀ : x₀ ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {Z : Π y : M₀, TangentSpace I₀ y} (hZ : CMDiff[U₀] ∞ (T% Z))
    (hZ_trans : Z (f x₀) ∉ LinearMap.range (mfderiv I I₀ f x₀).toLinearMap) :
    Nonempty (FlowboxAt I I₀ f U U₀ Z x₀) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E₀ := FiniteDimensional.completeSpace ℝ E₀
  let y₀ := f x₀
  have hy₀ : y₀ ∈ U₀ := F.mapsTo hx₀
  let φ_M := extChartAt I x₀
  let χ := extChartAt I₀ y₀
  let ξ₀ := φ_M x₀
  let z₀ := χ y₀
  let w : E₀ → E₀ := fun z ↦
    (trivializationAt E₀ (TangentSpace I₀) y₀ (⟨χ.symm z, Z (χ.symm z)⟩ : TangentBundle I₀ M₀)).2
  let W₀_E : Set E₀ := interior χ.target ∩ χ.symm ⁻¹' U₀
  have hW₀_E_open : IsOpen W₀_E :=
    ((continuousOn_extChartAt_symm y₀).mono interior_subset).isOpen_inter_preimage
      isOpen_interior F.isOpen_cod
  have hws : ContDiffOn ℝ ∞ w W₀_E := by
    let _ : IsManifold I₀ (∞ + 1) M₀ := inferInstanceAs (IsManifold I₀ ∞ M₀)
    exact (contDiffOn_trivializationAt_extChartAt_symm (n := ∞) Z y₀ hZ).mono
      (Set.inter_subset_inter_left _ interior_subset)
  have hz₀_int : z₀ ∈ interior χ.target :=
    I₀.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I₀))
  have hz₀_W : z₀ ∈ W₀_E := by
    refine ⟨hz₀_int, ?_⟩
    rw [mem_preimage, χ.left_inv (mem_extChartAt_source y₀)]
    exact hy₀
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hW₀_E_open.mem_nhds hz₀_W)
  let b_bump : ContDiffBump z₀ := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  have hb_supp : tsupport (b_bump : E₀ → ℝ) ⊆ W₀_E := by
    rw [b_bump.tsupport_eq]; exact hR_sub
  let g_vec : E₀ → E₀ := fun z ↦ (b_bump z : ℝ) • w z
  have hg_smooth : ContDiff ℝ ∞ g_vec :=
    hws.contDiff_smul_of_tsupport_subset hW₀_E_open b_bump.contDiff.contDiffOn hb_supp
  have hg_supp : HasCompactSupport g_vec := b_bump.hasCompactSupport.smul_right
  obtain ⟨K_lip, hK_lip⟩ := hg_smooth.lipschitzWith_of_hasCompactSupport hg_supp (by simp)
  let φ_flow : E₀ → ℝ → E₀ := ODE.globalSolution g_vec hK_lip
  let Ψ_amb : E₀ × ℝ → E₀ := fun q ↦ φ_flow q.1 q.2
  have hΨ_smooth : ContDiff ℝ ∞ Ψ_amb := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    have hgs : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) g_vec := by rwa [htop]
    have hsol := ODE.contDiff_globalSolution (n := ⊤) g_vec hK_lip hgs
    rwa [htop] at hsol
  have hφ_zero (z : E₀) : φ_flow z 0 = z := ODE.globalSolution_zero g_vec hK_lip z
  have hφ_deriv (z : E₀) (t : ℝ) : HasDerivAt (φ_flow z) (g_vec (φ_flow z t)) t :=
    ODE.hasDerivAt_globalSolution g_vec hK_lip z t
  let γ_f : E → E₀ := writtenInExtChartAt I I₀ x₀ f
  let W_E' : Set E := φ_M.target ∩ φ_M.symm ⁻¹' (f ⁻¹' χ.source)
  have hW_E'_open : IsOpen W_E' :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      ((isOpen_extChartAt_source y₀).preimage hf.contMDiff.continuous)
  have hγ_cmd' : ContDiffOn ℝ ∞ γ_f W_E' := by
    have h1 : ContMDiffOn I I₀ ∞ f (φ_M.source ∩ f ⁻¹' χ.source) := hf.contMDiff.contMDiffOn
    have h2 := (contMDiffOn_iff_of_subset_source' (x := x₀) (y := y₀)
      (s := φ_M.source ∩ f ⁻¹' χ.source) inter_subset_left (fun _ hz ↦ hz.2)).1 h1
    rw [PartialEquiv.image_source_inter_eq'] at h2
    simpa only [γ_f, writtenInExtChartAt, I.range_eq_univ, inter_univ] using h2
  let W_E : Set E := W_E' ∩ φ_M.symm ⁻¹' U
  have hW_E_open : IsOpen W_E :=
    ((continuousOn_extChartAt_symm x₀).mono inter_subset_left).isOpen_inter_preimage
      hW_E'_open F.isOpen_dom
  have hξ₀ : ξ₀ ∈ W_E := by
    refine ⟨⟨mem_extChartAt_target x₀, ?_⟩, ?_⟩
    · rw [mem_preimage, mem_preimage, φ_M.left_inv (mem_extChartAt_source x₀)]
      exact mem_extChartAt_source y₀
    · rw [mem_preimage, φ_M.left_inv (mem_extChartAt_source x₀)]
      exact hx₀
  have hγ_ξ₀ : γ_f ξ₀ = z₀ := by
    dsimp only [γ_f, writtenInExtChartAt, ξ₀, z₀, y₀, φ_M, χ]
    simp only [Function.comp_apply, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  have hγ_cmd : ContDiffOn ℝ ∞ γ_f W_E := hγ_cmd'.mono inter_subset_left
  have hDγ_inj : Function.Injective (fderiv ℝ γ_f ξ₀) := by
    have hmd : MDiffAt f x₀ := (hf.contMDiff x₀).mdifferentiableAt (by simp)
    have hconj : mfderiv I I₀ f x₀ = fderiv ℝ γ_f ξ₀ :=
      hmd.mfderiv_eq_fderiv_extChartAt_conj rfl
    intro u₁ u₂ hu
    rw [← hconj] at hu
    exact hf.mfderiv_injective x₀ hu
  let Φ_coord : E × ℝ → E₀ := fun p ↦ Ψ_amb (γ_f p.1, p.2)
  have hΦ_cmd : ContDiffOn ℝ ∞ Φ_coord (W_E ×ˢ Set.univ) :=
    hΨ_smooth.comp_contDiffOn
      ((hγ_cmd.comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1).prodMk contDiffOn_snd)
  have hΨ_diff : DifferentiableAt ℝ Ψ_amb (z₀, 0) :=
    hΨ_smooth.contDiffAt.differentiableAt (by simp)
  have hDΨ_fst (v : E₀) : fderiv ℝ Ψ_amb (z₀, 0) (v, 0) = v := by
    have hcomp := hΨ_diff.hasFDerivAt.comp z₀ (ContinuousLinearMap.inl ℝ E₀ ℝ).hasFDerivAt
    have hid : Ψ_amb ∘ ContinuousLinearMap.inl ℝ E₀ ℝ = id := funext hφ_zero
    rw [hid] at hcomp
    exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id z₀)) v
  have hDΨ_snd (τ : ℝ) : fderiv ℝ Ψ_amb (z₀, 0) (0, τ) = τ • w z₀ := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ (z₀, t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) z₀).prodMk (hasDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (φ_flow z₀) (fderiv ℝ Ψ_amb (z₀, 0) (0, 1)) 0 :=
      hΨ_diff.hasFDerivAt.comp_hasDerivAt 0 hcurve
    have h0 := hφ_deriv z₀ 0
    have hb_one : b_bump z₀ = 1 :=
      b_bump.one_of_mem_closedBall (Metric.mem_closedBall_self b_bump.rIn_pos.le)
    have hg_z₀ : g_vec (φ_flow z₀ 0) = w z₀ := by simp only [g_vec, hφ_zero, hb_one, one_smul]
    rw [hg_z₀] at h0
    have h1 : fderiv ℝ Ψ_amb (z₀, 0) (0, 1) = w z₀ := hcomp.unique h0
    have hsmul : ((0 : E₀), τ) = τ • ((0 : E₀), (1 : ℝ)) := by simp
    rw [hsmul, map_smul, h1]
  have hDΨ_eq : HasFDerivAt Ψ_amb
      (ContinuousLinearMap.fst ℝ E₀ ℝ +
        (ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (w z₀)) (z₀, 0) := by
    refine hΨ_diff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨v, τ⟩
    have hsplit : (v, τ) = (v, (0 : ℝ)) + ((0 : E₀), τ) := by simp
    rw [hsplit, map_add, hDΨ_fst v, hDΨ_snd τ]; simp
  let L : E × ℝ →L[ℝ] E₀ :=
    (fderiv ℝ γ_f ξ₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (w z₀)
  have hγ_at : HasFDerivAt γ_f (fderiv ℝ γ_f ξ₀) ξ₀ :=
    ((hγ_cmd.contDiffAt (hW_E_open.mem_nhds hξ₀)).differentiableAt (by simp)).hasFDerivAt
  have hΦ_deriv : HasFDerivAt Φ_coord L (ξ₀, 0) := by
    have h1 := hγ_at.comp (ξ₀, (0 : ℝ)) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
    have hinner := h1.prodMk (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
    have hΨ_at : HasFDerivAt Ψ_amb
        (ContinuousLinearMap.fst ℝ E₀ ℝ + (ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (w z₀))
        ((γ_f ∘ ContinuousLinearMap.fst ℝ E ℝ) (ξ₀, 0),
          ContinuousLinearMap.snd ℝ E ℝ (ξ₀, 0)) := by
      simpa only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hγ_ξ₀] using hDΨ_eq
    refine (hΨ_at.comp (ξ₀, 0) hinner).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨_, _⟩; rfl
  have hw_not_mem : w z₀ ∉ LinearMap.range (fderiv ℝ γ_f ξ₀).toLinearMap := by
    rintro ⟨u, hu⟩
    have hu' : fderiv ℝ γ_f ξ₀ u = w z₀ := hu
    let e₀ := trivializationAt E₀ (TangentSpace I₀) y₀
    have hy₀_base : y₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt E₀ (TangentSpace I₀) y₀
    have hw_eq : w z₀ = mvfderiv I₀ χ y₀ (Z y₀) := by
      have h1 : w z₀ = e₀.continuousLinearMapAt ℝ y₀ (Z y₀) := by
        dsimp only [w, z₀, χ]
        rw [(extChartAt I₀ y₀).left_inv (mem_extChartAt_source y₀)]
        exact (e₀.continuousLinearMapAt_apply_of_mem ℝ hy₀_base (Z y₀)).symm
      have h2 : e₀.continuousLinearMapAt ℝ y₀ = mfderiv I₀ 𝓘(ℝ, E₀) χ y₀ :=
        TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H₀ y₀)
      rw [h1]; exact DFunLike.congr_fun h2 (Z y₀)
    obtain ⟨e_φ, he_φ⟩ :=
      isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (mem_extChartAt_source x₀)
    let v : TangentSpace I x₀ := e_φ.symm u
    have hv_eq : mfderiv I 𝓘(ℝ, E) φ_M x₀ v = u := by
      change mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ v = u
      rw [← he_φ]; exact e_φ.apply_symm_apply u
    have hconj : mvfderiv I (χ ∘ f) x₀ v = fderiv ℝ γ_f ξ₀ u := by
      have h1 : mfderiv I 𝓘(ℝ, E₀) (χ ∘ f) x₀ =
          (fderiv ℝ ((χ ∘ f) ∘ φ_M.symm) (φ_M x₀)).comp (mfderiv I 𝓘(ℝ, E) φ_M x₀) :=
        TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source x₀)
          hγ_at.differentiableAt
      exact (DFunLike.congr_fun h1 v).trans (congrArg (fderiv ℝ γ_f ξ₀) hv_eq)
    have hmd_χ := mdifferentiableAt_extChartAt (I := I₀) (x := y₀) (mem_chart_source H₀ y₀)
    have hmd_f : MDiffAt f x₀ := (hf.contMDiff x₀).mdifferentiableAt (by simp)
    have hcomp_mf : mvfderiv I (χ ∘ f) x₀ v = mvfderiv I₀ χ y₀ (mfderiv I I₀ f x₀ v) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact mfderiv_comp_apply x₀ hmd_χ hmd_f v
    have hinv_χ := isInvertible_mfderiv_extChartAt (I := I₀) (x := y₀) (mem_extChartAt_source y₀)
    have hZ_eq : mfderiv I I₀ f x₀ v = Z (f x₀) := by
      apply hinv_χ.injective
      change mvfderiv I₀ χ y₀ (mfderiv I I₀ f x₀ v) = mvfderiv I₀ χ y₀ (Z y₀)
      rw [← hcomp_mf, hconj, hu', hw_eq]
    exact hZ_trans ⟨v, hZ_eq⟩
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hut
    have heq : fderiv ℝ γ_f ξ₀ u + t • w z₀ = 0 := hut
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero] at heq
      have hu : u = 0 := hDγ_inj (heq.trans (map_zero _).symm)
      rw [hu, ht]; rfl
    · exfalso; apply hw_not_mem
      refine ⟨(-t⁻¹) • u, ?_⟩
      change fderiv ℝ γ_f ξ₀ ((-t⁻¹) • u) = w z₀
      rw [map_smul, show fderiv ℝ γ_f ξ₀ u = -(t • w z₀) from eq_neg_of_add_eq_zero_left heq,
        smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ ht, neg_one_smul, neg_neg]
  have hL_bij : Function.Bijective L := by
    have hfin : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E₀ := by
      rw [Module.finrank_prod, F.dim_eq, Module.finrank_self, F.dim₀_eq]
    exact ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
  let eL : (E × ℝ) ≃L[ℝ] E₀ :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have heL : (eL : E × ℝ →L[ℝ] E₀) = fderiv ℝ Φ_coord (ξ₀, 0) := by
    apply ContinuousLinearMap.ext; intro _; rw [hΦ_deriv.fderiv]; rfl
  obtain ⟨Θ, hΘ_eq, hξ₀_src, hΘ_src, hΘ_inv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cmd (hW_E_open.prod isOpen_univ)
      ⟨hξ₀, trivial⟩ (by simp) heL
  let S_good : Set (E × ℝ) := Θ.source ∩ Θ ⁻¹' ball z₀ b_bump.rIn
  have hS_good_open : IsOpen S_good :=
    Θ.continuousOn.isOpen_inter_preimage Θ.open_source isOpen_ball
  have hΘ_ξ₀ : Θ (ξ₀, 0) = z₀ := by rw [hΘ_eq]; simp only [Φ_coord, Ψ_amb, hγ_ξ₀, hφ_zero]
  have hξ₀_good : (ξ₀, (0 : ℝ)) ∈ S_good := by
    refine ⟨hξ₀_src, ?_⟩; rw [mem_preimage, hΘ_ξ₀]; exact Metric.mem_ball_self b_bump.rIn_pos
  have hprod_nhds : S_good ∈ 𝓝 ξ₀ ×ˢ 𝓝 (0 : ℝ) := by
    rw [← nhds_prod_eq]; exact hS_good_open.mem_nhds hξ₀_good
  obtain ⟨A_E, hA_E, J_R, hJ_R, hAJ_sub⟩ := Filter.mem_prod_iff.mp hprod_nhds
  obtain ⟨V_E, hVE_sub_A, hVE_open, hξ₀_VE⟩ := _root_.mem_nhds_iff.mp hA_E
  obtain ⟨ε, hε_pos, hε_sub_J⟩ := Metric.mem_nhds_iff.mp hJ_R
  have hBox_sub : V_E ×ˢ Ioo (-ε) ε ⊆ S_good := by
    rintro ⟨ξ, t⟩ ⟨hξ, ht⟩
    refine hAJ_sub ⟨hVE_sub_A hξ, hε_sub_J ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
  have hVE_sub_WE : V_E ⊆ W_E := fun ξ hξ ↦ by
    have hp : (ξ, (0 : ℝ)) ∈ V_E ×ˢ Ioo (-ε) ε := ⟨hξ, neg_lt_zero.mpr hε_pos, hε_pos⟩
    exact (hΘ_src (hBox_sub hp).1).1
  let Ω_E : Set E₀ := Θ.target ∩ Θ.symm ⁻¹' (V_E ×ˢ Ioo (-ε) ε)
  have hΩ_E_open : IsOpen Ω_E :=
    Θ.continuousOn_symm.isOpen_inter_preimage Θ.open_target (hVE_open.prod isOpen_Ioo)
  have hΩ_sub_ball : Ω_E ⊆ ball z₀ b_bump.rIn := fun z hz ↦ by
    simpa only [mem_preimage, Θ.right_inv hz.1] using (hBox_sub hz.2).2
  have hΩ_sub_W₀E : Ω_E ⊆ W₀_E := fun z hz ↦
    hR_sub ((ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall b_bump.rIn_lt_rOut.le)) (hΩ_sub_ball hz))
  let W₀ : Set M₀ := χ.source ∩ χ ⁻¹' Ω_E
  have hW₀_open : IsOpen W₀ :=
    (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) hΩ_E_open
  have hz₀_Ω : z₀ ∈ Ω_E := by
    refine ⟨hΘ_ξ₀ ▸ Θ.map_source hξ₀_src, ?_⟩
    rw [mem_preimage, ← hΘ_ξ₀, Θ.left_inv hξ₀_src]
    exact ⟨hξ₀_VE, neg_lt_zero.mpr hε_pos, hε_pos⟩
  have hW₀_sub_U₀ : W₀ ⊆ U₀ := fun y hy ↦ by
    have hsymm := (hΩ_sub_W₀E hy.2).2
    rwa [mem_preimage, χ.left_inv hy.1] at hsymm
  let V_M : Set M := φ_M.source ∩ φ_M ⁻¹' V_E
  have hVM_open : IsOpen V_M :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hVE_open
  have hVM_sub_U : V_M ⊆ U := fun x hx ↦ by
    have hsymm := (hVE_sub_WE hx.2).2
    rwa [mem_preimage, φ_M.left_inv hx.1] at hsymm
  have hΘ_zero (x : M) (hx : x ∈ V_M) : Θ (φ_M x, 0) = χ (f x) := by
    rw [hΘ_eq]
    simp only [Φ_coord, Ψ_amb, hφ_zero, γ_f, writtenInExtChartAt, Function.comp_apply,
      φ_M, χ, y₀, (extChartAt I x₀).left_inv hx.1]
  have hmaps_f : Set.MapsTo f V_M W₀ := fun x hx ↦ by
    have hfx_src : f x ∈ χ.source := by
      have h := (hVE_sub_WE hx.2).1.2
      rwa [mem_preimage, mem_preimage, φ_M.left_inv hx.1] at h
    have hp_box : (φ_M x, (0 : ℝ)) ∈ V_E ×ˢ Ioo (-ε) ε :=
      ⟨hx.2, neg_lt_zero.mpr hε_pos, hε_pos⟩
    have hp_src : (φ_M x, (0 : ℝ)) ∈ Θ.source := (hBox_sub hp_box).1
    refine ⟨hfx_src, ?_⟩
    rw [mem_preimage, ← hΘ_zero x hx]
    exact ⟨Θ.map_source hp_src, by rw [mem_preimage, Θ.left_inv hp_src]; exact hp_box⟩
  let toCoord : M₀ → E × ℝ := fun y ↦ Θ.symm (χ y)
  let fromCoord : E × ℝ → M₀ := fun p ↦ χ.symm (Θ p)
  have htoCoord_cmd : ContMDiffOn I₀ 𝓘(ℝ, E × ℝ) ∞ toCoord W₀ :=
    hΘ_inv.contMDiffOn.comp
      (contMDiffOn_extChartAt.mono (by rw [← extChartAt_source I₀ y₀]; exact inter_subset_left))
      (fun _ hy ↦ hy.2.1)
  have hΘ_cmd_box : ContDiffOn ℝ ∞ Θ (V_E ×ˢ Ioo (-ε) ε) := by
    rw [hΘ_eq]; exact hΦ_cmd.mono fun p hp ↦ (hΘ_src (hBox_sub hp).1)
  have hBox_maps_Ω : Set.MapsTo Θ (V_E ×ˢ Ioo (-ε) ε) Ω_E := fun p hp ↦ by
    have hp_src : p ∈ Θ.source := (hBox_sub hp).1
    exact ⟨Θ.map_source hp_src, by rw [mem_preimage, Θ.left_inv hp_src]; exact hp⟩
  have hfromCoord_cmd : ContMDiffOn 𝓘(ℝ, E × ℝ) I₀ ∞ fromCoord (V_E ×ˢ Ioo (-ε) ε) :=
    (contMDiffOn_extChartAt_symm y₀).comp hΘ_cmd_box.contMDiffOn
      fun p hp ↦ show Θ p ∈ (extChartAt I₀ y₀).target from
        interior_subset (hΩ_sub_W₀E (hBox_maps_Ω hp)).1
  refine ⟨{
    V_E := V_E
    isOpen_VE := hVE_open
    VE_sub_target := fun ξ hξ ↦ (hVE_sub_WE hξ).1.1
    ε := ε
    ε_pos := hε_pos
    V_M := V_M
    isOpen_VM := hVM_open
    mem_VM := ⟨mem_extChartAt_source x₀, hξ₀_VE⟩
    VM_sub := hVM_sub_U
    W₀ := W₀
    isOpen_W₀ := hW₀_open
    mem_W₀ := ⟨mem_extChartAt_source y₀, hz₀_Ω⟩
    W₀_sub := hW₀_sub_U₀
    mapsTo_f := hmaps_f
    toCoord := toCoord
    fromCoord := fromCoord
    contMDiffOn_toCoord := htoCoord_cmd
    contMDiffOn_fromCoord := hfromCoord_cmd
    mapsTo_toCoord := fun _ hy ↦ hy.2.2
    mapsTo_fromCoord := fun p hp ↦ by
      have hz_tgt : Θ p ∈ χ.target := interior_subset (hΩ_sub_W₀E (hBox_maps_Ω hp)).1
      exact ⟨χ.map_target hz_tgt, by rw [mem_preimage, χ.right_inv hz_tgt]; exact hBox_maps_Ω hp⟩
    left_inv_box := fun p hp ↦ by
      have hz_tgt : Θ p ∈ χ.target := interior_subset (hΩ_sub_W₀E (hBox_maps_Ω hp)).1
      dsimp only [toCoord, fromCoord]
      rw [χ.right_inv hz_tgt, Θ.left_inv (hBox_sub hp).1]
    right_inv_box := fun y hy ↦ by
      dsimp only [toCoord, fromCoord]; rw [Θ.right_inv hy.2.1, χ.left_inv hy.1]
    toCoord_f := fun x hx ↦ by
      have hp_box : (φ_M x, (0 : ℝ)) ∈ V_E ×ˢ Ioo (-ε) ε :=
        ⟨hx.2, neg_lt_zero.mpr hε_pos, hε_pos⟩
      dsimp only [toCoord]; rw [← hΘ_zero x hx, Θ.left_inv (hBox_sub hp_box).1]
    left_inv_VM := fun _ hx ↦ φ_M.left_inv hx.1
    symm_VE_mem_VM := fun ξ hξ ↦ by
      have hξ_tgt : ξ ∈ φ_M.target := (hVE_sub_WE hξ).1.1
      exact ⟨φ_M.map_target hξ_tgt, by rw [mem_preimage, φ_M.right_inv hξ_tgt]; exact hξ⟩
    integralCurve := fun ξ hξ ↦ by
      have hball (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : φ_flow (γ_f ξ) t ∈ ball z₀ b_bump.rIn := by
        have hp_good : (ξ, t) ∈ S_good := hBox_sub ⟨hξ, ht⟩
        have h := hp_good.2
        rwa [mem_preimage, hΘ_eq] at h
      have heq_curve : Set.EqOn (fun t ↦ fromCoord (ξ, t))
          (χ.symm ∘ φ_flow (γ_f ξ)) (Ioo (-ε) ε) := fun _ _ ↦ by
        dsimp only [fromCoord, Function.comp_apply]; rw [hΘ_eq]
      refine (TauCeti.isMIntegralCurveOn_extChartAt_symm_comp Z y₀ isOpen_Ioo ?_ ?_).congr
        heq_curve
      · intro t ht
        exact (hR_sub ((ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall b_bump.rIn_lt_rOut.le)) (hball t ht))).1
      · intro t ht
        have hb_one : b_bump (φ_flow (γ_f ξ) t) = 1 :=
          b_bump.one_of_mem_closedBall (ball_subset_closedBall (hball t ht))
        have hg_eq : g_vec (φ_flow (γ_f ξ) t) = w (φ_flow (γ_f ξ) t) := by
          simp only [g_vec, hb_one, one_smul]
        simpa only [hg_eq] using hφ_deriv (γ_f ξ) t }⟩

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
