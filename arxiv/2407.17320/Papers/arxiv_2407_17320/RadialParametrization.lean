module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.FundamentalForms
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local $C^2$ Radial Parametrizations and Copolar Derivative Formulas

Formalizes the local $C^2$ radial-function parametrization $X = \varrho_K(U) U$, outer unit normal
$N$, copolar parametrization $X^* = \nabla h_{K^*}(U)$, correspondence relations,
and derivative formulas (`\label{4.6}` and repaired `\label{4.7}`) from Section 4 (`\label{sec4}`,
lines 287–320) of Rolf Schneider, *"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`).

## Main declarations

- `radialParam`, `radialOuterNormal`, `copolarParam`.
- `localRadialSetup_properties`, `radial_correspondence_four_five`,
  `fderiv_dualOuterNormal_eq`, `inner_radialParam_outerNormal_neg`, `fderiv_copolarParam_eq`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- Assumption and local radial setup (lines 287–310): `radialParam`, `radialOuterNormal`,
  `copolarParam`, `localRadialSetup_properties`.
- `\label{4.5}` (lines 311–313): `radial_correspondence_four_five`.
- `\label{4.6}` (lines 315–317): `fderiv_dualOuterNormal_eq`.
- `\label{4.7}` (lines 318–320): `fderiv_copolarParam_eq`.

## Formalization Notes

Differentiating $X^* = (-\langle X, N \rangle)^{-1} N$ with $\langle X_\alpha, N \rangle = 0$ yields
a **plus** sign before $(\langle X, N_\alpha \rangle / (-\langle X, N \rangle)) N$ in
`fderiv_copolarParam_eq` rather than the minus sign printed at line 319; see
`CurvatureWitnesses.lean` for the explicit planar counterexample at $t = 2$.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Local $C^2$ radial-function setup -/

section LocalRadialParametrization

/-- **Radial boundary parametrization** $X(q) = \varrho_K(U(q)) U(q)$. -/
@[expose] noncomputable def radialParam {V E : Type*} [SMul ℝ E] (K : Set E) (U : V → E)
    (q : V) : E :=
  pseudoRadialFun K (U q) • U q

/-- Definitional unfolding of `radialParam`. -/
theorem radialParam_def {V E : Type*} [SMul ℝ E] (K : Set E) (U : V → E) :
    radialParam K U = fun q ↦ pseudoRadialFun K (U q) • U q := rfl

/-- Pointwise evaluation of `radialParam`. -/
@[simp, grind =] theorem radialParam_apply {V E : Type*} [SMul ℝ E] (K : Set E) (U : V → E)
    (q : V) : radialParam K U q = pseudoRadialFun K (U q) • U q := rfl

/-- **Outer unit normal parametrization**
$N(q) = -\|\nabla F(X(q))\|^{-1} \nabla F(X(q))$. -/
@[expose] noncomputable def radialOuterNormal {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Set E) (U : V → E) (q : V) : E :=
  -(‖gradient (pseudoGauge K) (radialParam K U q)‖⁻¹ •
    gradient (pseudoGauge K) (radialParam K U q))

/-- Definitional unfolding of `radialOuterNormal`. -/
theorem radialOuterNormal_def {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Set E) (U : V → E) : radialOuterNormal K U = fun q ↦
      -(‖gradient (pseudoGauge K) (radialParam K U q)‖⁻¹ •
        gradient (pseudoGauge K) (radialParam K U q)) := rfl

/-- Pointwise evaluation of `radialOuterNormal`. -/
@[simp, grind =] theorem radialOuterNormal_apply {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Set E) (U : V → E) (q : V) :
    radialOuterNormal K U q = -(‖gradient (pseudoGauge K) (radialParam K U q)‖⁻¹ •
      gradient (pseudoGauge K) (radialParam K U q)) := rfl

/-- **Copolar boundary parametrization** $X^*(q) = \nabla h_{K^*}(U(q))$. -/
@[expose] noncomputable def copolarParam {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Set E) (U : V → E) (q : V) : E :=
  gradient (pseudoSupportFun (copolar K)) (U q)

/-- Definitional unfolding of `copolarParam`. -/
theorem copolarParam_def {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Set E) (U : V → E) :
    copolarParam K U = fun q ↦ gradient (pseudoSupportFun (copolar K)) (U q) := rfl

/-- Pointwise evaluation of `copolarParam`. -/
@[simp, grind =] theorem copolarParam_apply {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Set E) (U : V → E) (q : V) :
    copolarParam K U q = gradient (pseudoSupportFun (copolar K)) (U q) := rfl

private lemma pseudoRadialFun_pos_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {u : E} (hu : u ∈ interior (C : Set E)) : 0 < pseudoRadialFun K u :=
  (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (interior_cone_subset_radialConeDomain hK hu)).1

private lemma gradient_pseudoSupportFun_copolar_eq_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {u : E} (hu : u ∈ interior (C : Set E)) :
    gradient (pseudoSupportFun (copolar K)) u = -gradient (pseudoGauge K) u := by
  have hsup_eq : pseudoSupportFun (copolar K) =ᶠ[𝓝 u] -pseudoGauge K := by
    filter_upwards [isOpen_interior.mem_nhds hu] with y hy
    rw [Pi.neg_apply, pseudoGauge_eq_neg_pseudoSupportFun_copolar hsal hK hy, neg_neg]
  rw [gradient, hsup_eq.fderiv_eq, ← gradient, TauCeti.gradient_neg]

private lemma contDiffAt_pseudoGauge_of_contDiffAt_pseudoRadialFun {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) {n : WithTop ℕ∞}
    {u : E} (hu : u ∈ interior (C : Set E)) (hu_norm : ‖u‖ = 1)
    (hρCn : ContDiffAt ℝ n (pseudoRadialFun K) u) :
    ContDiffAt ℝ n (pseudoGauge K) (pseudoRadialFun K u • u) := by
  have hr_pos := pseudoRadialFun_pos_of_mem_interior hK hu
  set r₀ : ℝ := pseudoRadialFun K u; set x₀ : E := r₀ • u
  have hx₀_ne : x₀ ≠ 0 := smul_ne_zero hr_pos.ne' (by intro h0; simp [h0] at hu_norm)
  have hx₀_norm : ‖x₀‖ = r₀ := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
  have hunit_eq : ‖x₀‖⁻¹ • x₀ = u := hx₀_norm ▸ inv_smul_smul₀ hr_pos.ne' u
  let unitFn : E → E := fun y ↦ ‖y‖⁻¹ • y
  have hunit_Cn : ContDiffAt ℝ n unitFn x₀ :=
    ((contDiffAt_id.norm ℝ hx₀_ne).inv (norm_ne_zero_iff.mpr hx₀_ne)).smul contDiffAt_id
  have hρ_at : ContDiffAt ℝ n (pseudoRadialFun K) (unitFn x₀) := by
    dsimp only [unitFn]; rwa [hunit_eq]
  have hcomp_Cn : ContDiffAt ℝ n (fun y ↦ pseudoRadialFun K (unitFn y)) x₀ :=
    ContDiffAt.comp (g := pseudoRadialFun K) (f := unitFn) x₀ hρ_at hunit_Cn
  have hformula : ContDiffAt ℝ n (fun y : E ↦ ‖y‖ * (pseudoRadialFun K (unitFn y))⁻¹) x₀ :=
    (contDiffAt_id.norm ℝ hx₀_ne).mul
      (hcomp_Cn.inv (by dsimp only [unitFn]; rw [hunit_eq]; exact hr_pos.ne'))
  refine hformula.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds (smul_mem_interior_properCone hr_pos hu),
    continuous_id.continuousAt.eventually_ne hx₀_ne] with y hy hy_ne
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  rw [pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone
    (interior_cone_subset_radialConeDomain hK hy)]
  conv_lhs => rw [← smul_inv_smul₀ hy_pos.ne' y]
  dsimp only [unitFn]
  rw [pseudoRadialFun_smul_pos hy_pos, mul_inv, inv_inv, mul_comm]

private lemma inner_nonpos_of_inner_gradient_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {y u w : E} (hy : y ∈ innerFrontier C K)
    (hF_diff : DifferentiableAt ℝ (pseudoGauge K) y) (hu : IsPseudoOuterNormal K y u)
    (hw : 0 < ⟪gradient (pseudoGauge K) y, w⟫) : ⟪w, u⟫ ≤ 0 := by
  have hFy : pseudoGauge K y = 1 := (mem_innerFrontier_iff_pseudoGauge_eq_one hK hy.2).mp hy
  have hmap : HasFDerivAt (fun t : ℝ ↦ y + t • w) ((1 : ℝ →L[ℝ] ℝ).smulRight w) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add y
  obtain ⟨δ, hδ, hball⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp
    (hmap.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hy.2)))
  have hslope := ((by simpa using hF_diff.hasFDerivAt :
    HasFDerivAt (pseudoGauge K) (fderiv ℝ (pseudoGauge K) y) (y + (0 : ℝ) • w)).comp 0
      hmap).hasDerivAt.tendsto_slope_zero_right
  have hpos_val : 0 < ((fderiv ℝ (pseudoGauge K) y).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 1 := by
    simpa [inner_gradient_left] using hw
  obtain ⟨t, ht_pos, ht_lt, ht_slope⟩ := Filter.Eventually.exists
    (Filter.Eventually.and eventually_mem_nhdsWithin
      (Filter.Eventually.and (Ioo_mem_nhdsGT hδ) (hslope.eventually (lt_mem_nhds hpos_val))))
  have hF_gt : 1 < pseudoGauge K (y + t • w) := by
    have hm := mul_pos ht_pos ht_slope; dsimp only [Function.comp_apply] at hm
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hm
    simp only [add_zero, zero_add, zero_smul, hFy] at hm; linarith
  have hle := hu.inner_sub_le ((mem_inter_interior_iff_one_le_pseudoGauge hK
    (hball ⟨by linarith [ht_lt.1, hδ], by linarith [ht_lt.2]⟩)).mpr hF_gt.le)
  rw [add_sub_cancel_left, real_inner_smul_left] at hle
  exact nonpos_of_mul_nonpos_right hle ht_pos

private lemma outerNormal_of_differentiableAt_pseudoGauge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K) {y : E} (hy : y ∈ innerFrontier C K)
    (hF_diff : DifferentiableAt ℝ (pseudoGauge K) y) :
    let g := gradient (pseudoGauge K) y
    ⟪g, y⟫ = 1 ∧ g ≠ 0 ∧ IsPseudoOuterNormal K y (-(‖g‖⁻¹ • g)) ∧
      ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.1 := by
  intro g
  have hFy : pseudoGauge K y = 1 := (mem_innerFrontier_iff_pseudoGauge_eq_one hK hy.2).mp hy
  have hline : HasDerivAt (fun t : ℝ ↦ pseudoGauge K (t • y)) ⟪g, y⟫ 1 := by
    have hc := hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq 1
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y) (one_smul ℝ y).symm
    rwa [← inner_gradient_left] at hc
  have hev : (fun t : ℝ ↦ pseudoGauge K (t • y)) =ᶠ[𝓝 (1 : ℝ)] id := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    rw [pseudoGauge_smul_pos hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hy.2) ht, hFy, mul_one]; rfl
  have hgy : ⟪g, y⟫ = 1 := hline.unique ((hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq hev)
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hgy
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  set n : E := -(‖g‖⁻¹ • g)
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le), inv_mul_cancel₀ hgn.ne']
  have hnor_n : IsPseudoOuterNormal K y n := by
    refine ⟨hy.1, hn_norm, fun z hz ↦ ?_⟩
    have hcl : closure (interior K) = K :=
      (hK.convex.closure_interior_eq_closure_of_nonempty_interior
        (hK.interior_nonempty hint)).trans hK.isClosed.closure_eq
    refine le_on_closure (fun w hw ↦ ?_)
      ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
      continuousOn_const (hcl.symm ▸ hz)
    have hslope := ((by simpa using hF_diff.hasFDerivAt :
      HasFDerivAt (pseudoGauge K) (fderiv ℝ (pseudoGauge K) y)
        (y + (0 : ℝ) • (w - y))).comp 0
        (((hasFDerivAt_id (0 : ℝ)).smul_const
          (w - y)).const_add y)).hasDerivAt.tendsto_slope_zero_right
    have hnonneg : 0 ≤ ((fderiv ℝ (pseudoGauge K) y).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (w - y))) 1 := by
      refine ge_of_tendsto hslope
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
      have hcombo : y + t • (w - y) = (1 - t) • y + t • w := by module
      have hcomb_int : y + t • (w - y) ∈ interior K := by
        rw [hcombo]; exact hK.convex.combo_self_interior_mem_interior
          (hK.isClosed.closure_eq ▸ frontier_subset_closure hy.1) hw
          (sub_pos.mpr ht.2).le ht.1 (sub_add_cancel 1 t)
      have hFt : 1 ≤ pseudoGauge K (y + t • (w - y)) :=
        (mem_inter_interior_iff_one_le_pseudoGauge hK (interior_mono hK.subset hcomb_int)).mp
          (interior_subset hcomb_int)
      simp only [Function.comp_apply, id_eq, zero_add, add_zero, zero_smul, hFy, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hFt)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul] at hnonneg
    rw [← inner_gradient_left] at hnonneg
    change ⟪w - y, n⟫ ≤ 0; dsimp only [n]
    rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    nlinarith [inv_nonneg.mpr hgn.le]
  let u₀ : Metric.sphere (0 : E) 1 := ⟨n, mem_sphere_zero_iff_norm.mpr hn_norm⟩
  refine ⟨hgy, hg_ne, hnor_n, u₀, hnor_n, fun u hu ↦ ?_⟩
  have hyu : ⟪y, u.1⟫ < 0 := by
    have h0 : ⟪y, u.1⟫ ≤ 0 := by
      have h2y := hu.inner_sub_le (hK.isPseudoCone.smul_mem_of_one_le
        (hK.isClosed.closure_eq ▸ frontier_subset_closure hy.1) one_le_two)
      have hsub : (2 : ℝ) • y - y = y := by module
      rwa [hsub] at h2y
    refine lt_of_le_of_ne h0 fun heq ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy.2)
    have hpert : y + (r / 2) • u.1 ∈ interior (C : Set E) := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]
      exact half_lt_self hr
    obtain ⟨hs_pos, hs_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hpert)
    have hle := hu.inner_sub_le hs_mem
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left] at hle
    simp only [heq, zero_add, sub_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      one_pow, mul_one] at hle
    nlinarith [hs_pos, half_pos hr]
  have hker : ∀ z : E, ⟪g, z⟫ = 0 → ⟪z, u.1⟫ = 0 := fun z hz ↦ by
    have hside : ∀ s : E, ⟪g, s⟫ = 0 → ⟪s, u.1⟫ ≤ 0 := fun s hs ↦ by
      have htend : Tendsto (fun ε : ℝ ↦ ⟪s + ε • y, u.1⟫) (𝓝[>] 0) (𝓝 ⟪s, u.1⟫) :=
        (by simp : ⟪s + (0 : ℝ) • y, u.1⟫ = ⟪s, u.1⟫) ▸
          (((continuous_const.add (continuous_id.smul continuous_const)).inner
            continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      refine inner_nonpos_of_inner_gradient_pos hK hy hF_diff hu ?_
      rw [inner_add_right, real_inner_smul_right, hs, hgy, zero_add, mul_one]; exact hε
    have h1 := hside z hz; have h2 := hside (-z) (by rw [inner_neg_right, hz, neg_zero])
    rw [inner_neg_left] at h2; linarith
  have hyn_neg : ⟪y, n⟫ < 0 := by
    dsimp only [n]; rw [inner_neg_right, real_inner_smul_right, real_inner_comm, hgy, mul_one]
    exact neg_lt_zero.mpr (inv_pos.mpr hgn)
  have hdiff_eq : (-⟪y, u.1⟫)⁻¹ • u.1 = (-⟪y, n⟫)⁻¹ • n := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
    rw [← real_inner_self_eq_norm_sq]
    have hval : ∀ v : Metric.sphere (0 : E) 1, ⟪y, v.1⟫ < 0 →
        (∀ z : E, ⟪g, z⟫ = 0 → ⟪z, v.1⟫ = 0) →
        ∀ w : E, ⟪w, (-⟪y, v.1⟫)⁻¹ • v.1⟫ = -⟪g, w⟫ := fun v hyv hkv w ↦ by
      have hw0 := hkv (w - ⟪g, w⟫ • y) (by rw [inner_sub_right, real_inner_smul_right, hgy]; ring)
      rw [inner_sub_left, real_inner_smul_left, sub_eq_zero] at hw0
      rw [real_inner_smul_right, hw0, inv_neg]; field_simp [hyv.ne]
    have hkn : ∀ z : E, ⟪g, z⟫ = 0 → ⟪z, n⟫ = 0 := fun z hz ↦ by
      dsimp only [n]; rw [inner_neg_right, real_inner_smul_right, real_inner_comm, hz]; simp
    rw [inner_sub_right, hval u hyu hker _, hval u₀ hyn_neg hkn _, sub_self]
  have hnorms : (-⟪y, u.1⟫)⁻¹ = (-⟪y, n⟫)⁻¹ := by
    simpa only [norm_smul, norm_eq_of_mem_sphere u, hn_norm, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (neg_pos.mpr hyu).le),
      Real.norm_of_nonneg (inv_nonneg.mpr (neg_pos.mpr hyn_neg).le)] using congrArg norm hdiff_eq
  rw [hnorms] at hdiff_eq
  exact Subtype.ext (smul_right_injective E (inv_ne_zero (neg_pos.mpr hyn_neg).ne') hdiff_eq)

/-- **Local $C^2$ radial-function setup**: establishes regularity, boundary membership, unique
outer normals, dual parametrization identities, crucial-pair duality, and orthogonality in a
neighborhood of `p`. -/
theorem localRadialSetup_properties {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p)) :
    let X := radialParam K U; let N := radialOuterNormal K U; let XStar := copolarParam K U
    ContDiffAt ℝ 2 X p ∧ Injective (fderiv ℝ X p) ∧ (∀ᶠ q in 𝓝 p, X q ∈ innerFrontier C K) ∧
      (∀ᶠ q in 𝓝 p, IsPseudoOuterNormal K (X q) (N q) ∧
        ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K (X q) u.1) ∧
      ContDiffAt ℝ 1 N p ∧ (∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) ∧
      (∀ᶠ q in 𝓝 p, XStar q = -gradient (pseudoGauge K) (X q)) ∧ ContDiffAt ℝ 1 XStar p ∧
      (∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q) ∧
        IsCrucialPair (copolar K) (XStar q) (X q)) ∧
      (∀ᶠ q in 𝓝 p, IsPseudoOuterNormal (copolar K) (XStar q) (U q)) ∧
      (∀ᶠ q in 𝓝 p, ∀ v : V, ⟪U q, fderiv ℝ XStar q v⟫ = 0) := by
  intro X N XStar
  have hU_int_ev : ∀ᶠ q in 𝓝 p, U q ∈ interior (C : Set E) :=
    hUC2.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hUp)
  have hρ_U_C2_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (pseudoRadialFun K) (U q) :=
    hUC2.continuousAt.eventually (hρC2.eventually (by simp))
  have hUC2_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 U q := hUC2.eventually (by simp)
  have hXC2_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 X q := by
    filter_upwards [hρ_U_C2_ev, hUC2_ev] with q hρq hUq; exact (hρq.comp q hUq).smul hUq
  have hXC2 : ContDiffAt ℝ 2 X p := hXC2_ev.self_of_nhds
  have hX_in_ev : ∀ᶠ q in 𝓝 p, X q ∈ innerFrontier C K := by
    filter_upwards [hU_int_ev] with q hUq
    obtain ⟨hr_pos, _, hfr⟩ :=
      exists_smul_eq_pseudoRadialFun hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hUq)
    exact ⟨hfr, smul_mem_interior_properCone hr_pos hUq⟩
  have hX_inj : Injective (fderiv ℝ X p) := by
    have hρ_diff : DifferentiableAt ℝ (fun q ↦ pseudoRadialFun K (U q)) p :=
      (hρC2.comp p hUC2).differentiableAt (by norm_num)
    have hU_diff : DifferentiableAt ℝ U p := hUC2.differentiableAt (by norm_num)
    have hr_pos := pseudoRadialFun_pos_of_mem_interior hK hUp
    have hfd : fderiv ℝ X p =
        (fderiv ℝ (fun q ↦ pseudoRadialFun K (U q)) p).smulRight (U p) +
          pseudoRadialFun K (U p) • fderiv ℝ U p :=
      (hρ_diff.hasFDerivAt.smul hU_diff.hasFDerivAt).fderiv.trans (add_comm _ _)
    intro v w hvw
    rw [← sub_eq_zero] at hvw ⊢; rw [← map_sub] at hvw
    have hd_eq : fderiv ℝ (fun q ↦ pseudoRadialFun K (U q)) p (v - w) • U p +
        pseudoRadialFun K (U p) • fderiv ℝ U p (v - w) = 0 := by simpa [hfd] using hvw
    have hinner := congrArg (fun z ↦ ⟪U p, z⟫) hd_eq
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, hU_sph.self_of_nhds, one_pow, mul_one,
      inner_normal_fderiv_eq_zero_of_eventually_norm_eq_one hU_sph hU_diff (v - w), mul_zero,
      add_zero] at hinner
    rw [hinner, zero_smul, zero_add] at hd_eq
    exact hU_inj ((smul_eq_zero.mp hd_eq).resolve_left hr_pos.ne' ▸ (map_zero (fderiv ℝ U p)).symm)
  have hFC2_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (pseudoGauge K) (X q) := by
    filter_upwards [hU_int_ev, hU_sph, hρ_U_C2_ev] with q hUq hUs hρq
    exact contDiffAt_pseudoGauge_of_contDiffAt_pseudoRadialFun hK hUq hUs hρq
  have hF_diff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (pseudoGauge K) (X q) :=
    hFC2_ev.mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hN_nor_ev : ∀ᶠ q in 𝓝 p,
      ⟪gradient (pseudoGauge K) (X q), X q⟫ = 1 ∧ gradient (pseudoGauge K) (X q) ≠ 0 ∧
      IsPseudoOuterNormal K (X q) (N q) ∧
      ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K (X q) u.1 := by
    filter_upwards [hX_in_ev, hF_diff_ev] with q hXq hFq
    simpa only [N, radialOuterNormal_apply] using
      outerNormal_of_differentiableAt_pseudoGauge hint hK hXq hFq
  have hg_ne_p : gradient (pseudoGauge K) (X p) ≠ 0 := (hN_nor_ev.self_of_nhds).2.1
  have hgrad_comp : ContDiffAt ℝ 1 (fun q ↦ gradient (pseudoGauge K) (X q)) p :=
    (hFC2_ev.self_of_nhds.gradient_right (m := 1) le_rfl).comp p (hXC2.of_le (by norm_num))
  have hNC1 : ContDiffAt ℝ 1 N p :=
    (((hgrad_comp.norm ℝ hg_ne_p).inv (norm_ne_zero_iff.mpr hg_ne_p)).smul hgrad_comp).neg
  have hN_orth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hX_in_ev, hF_diff_ev, hXC2_ev] with
      q hXq_ev hFq hXC2q v
    have hcomp : (fun y ↦ pseudoGauge K (X y)) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) :=
      Filter.Eventually.mono hXq_ev fun y hy ↦
        (mem_innerFrontier_iff_pseudoGauge_eq_one hK hy.2).mp hy
    have h0 : fderiv ℝ (fun y ↦ pseudoGauge K (X y)) q v = 0 := by
      rw [hcomp.fderiv_eq, fderiv_const_apply, zero_apply]
    change fderiv ℝ (pseudoGauge K ∘ X) q v = 0 at h0
    rw [fderiv_comp q hFq (hXC2q.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, ← inner_gradient_left] at h0
    dsimp only [N]; rw [radialOuterNormal_apply, inner_neg_left, real_inner_smul_left, h0]; simp
  have hXStar_eq_ev : ∀ᶠ q in 𝓝 p, XStar q = -gradient (pseudoGauge K) (X q) := by
    filter_upwards [hU_int_ev, hρ_U_C2_ev] with q hUq hρq
    have hr_pos := pseudoRadialFun_pos_of_mem_interior hK hUq
    have hFU_diff : DifferentiableAt ℝ (pseudoGauge K) (U q) :=
      ((hρq.inv hr_pos.ne').congr_of_eventuallyEq <| by
        filter_upwards [isOpen_interior.mem_nhds hUq] with y hy
        exact pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone
          (interior_cone_subset_radialConeDomain hK hy)).differentiableAt (by norm_num)
    have hFX_diff : DifferentiableAt ℝ (pseudoGauge K) (X q) := by
      have hsm_diff : DifferentiableAt ℝ (fun y ↦ pseudoGauge K (pseudoRadialFun K (U q) • y))
          (U q) := by
        refine (hFU_diff.const_mul (pseudoRadialFun K (U q))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_interior.mem_nhds hUq] with y hy
        exact pseudoGauge_smul_pos hK.isPseudoCone
          (interior_cone_subset_radialConeDomain hK hy) hr_pos
      have heq_fn : pseudoGauge K = fun z : E ↦
          pseudoGauge K (pseudoRadialFun K (U q) • ((pseudoRadialFun K (U q))⁻¹ • z)) := by
        ext z; rw [smul_inv_smul₀ hr_pos.ne']
      rw [heq_fn]
      have hat : (pseudoRadialFun K (U q))⁻¹ • X q = U q := by
        dsimp only [X]; rw [radialParam_apply]; exact inv_smul_smul₀ hr_pos.ne' (U q)
      exact DifferentiableAt.comp (g := fun y ↦ pseudoGauge K (pseudoRadialFun K (U q) • y))
        (f := fun z : E ↦ (pseudoRadialFun K (U q))⁻¹ • z) (X q)
        (by rwa [hat]) (differentiableAt_id.const_smul _)
    have hhom : gradient (pseudoGauge K) (X q) = gradient (pseudoGauge K) (U q) := by
      have h1 := (hFX_diff.hasFDerivAt.comp (U q)
        ((hasFDerivAt_id (U q)).const_smul (pseudoRadialFun K (U q)))).fderiv
      have hev : (fun y ↦ pseudoGauge K (pseudoRadialFun K (U q) • y)) =ᶠ[𝓝 (U q)]
          fun y ↦ pseudoRadialFun K (U q) * pseudoGauge K y := by
        filter_upwards [isOpen_interior.mem_nhds hUq] with y hy
        exact pseudoGauge_smul_pos hK.isPseudoCone
          (interior_cone_subset_radialConeDomain hK hy) hr_pos
      have h2 := (hFU_diff.hasFDerivAt.const_mul (pseudoRadialFun K (U q))).fderiv
      have heq := h1.symm.trans (hev.fderiv_eq.trans h2)
      apply (InnerProductSpace.toDual ℝ E).injective; ext w
      have hw := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) heq
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul] at hw
      rw [toDual_gradient, toDual_gradient]
      exact mul_left_cancel₀ hr_pos.ne' hw
    dsimp only [XStar]
    rw [copolarParam_apply, gradient_pseudoSupportFun_copolar_eq_neg hsal hK hUq, hhom]
  have hXStarC1 : ContDiffAt ℝ 1 XStar p :=
    hgrad_comp.neg.congr_of_eventuallyEq (hXStar_eq_ev.mono fun _ hq ↦ hq)
  have hcp_ev : ∀ᶠ q in 𝓝 p,
      IsCrucialPair K (X q) (XStar q) ∧ IsCrucialPair (copolar K) (XStar q) (X q) := by
    filter_upwards [hX_in_ev, hN_nor_ev, hXStar_eq_ev] with q hXq ⟨hgy, hg_ne, hnor_N, _⟩ hXSq
    set g := gradient (pseudoGauge K) (X q)
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    have hXSq_eq : XStar q = ‖g‖ • N q := by
      dsimp only [N] at hXSq ⊢; rw [hXSq, radialOuterNormal_apply, smul_neg, smul_smul,
        mul_inv_cancel₀ hgn.ne', one_smul]
    have hcp1 : IsCrucialPair K (X q) (XStar q) := ⟨hXq.1,
      by rw [hXSq, inner_neg_right, real_inner_comm, hgy],
      fun z hz ↦ by
        rw [hXSq_eq, real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos hgn.le (hnor_N.inner_sub_le hz)⟩
    exact ⟨hcp1, isCrucialPair_copolar_of_isCrucialPair hsal hK hcp1⟩
  have hNStar_nor_ev : ∀ᶠ q in 𝓝 p, IsPseudoOuterNormal (copolar K) (XStar q) (U q) := by
    filter_upwards [hU_int_ev, hU_sph, hcp_ev] with q hUq hUs ⟨_, hcp2⟩
    have hr_pos := pseudoRadialFun_pos_of_mem_interior hK hUq
    have hx_norm : ‖X q‖ = pseudoRadialFun K (U q) := by
      dsimp only [X]; rw [radialParam_apply, norm_smul, Real.norm_of_nonneg hr_pos.le, hUs, mul_one]
    have hunit : ‖X q‖⁻¹ • X q = U q := by
      rw [hx_norm]; dsimp only [X]; rw [radialParam_apply]; exact inv_smul_smul₀ hr_pos.ne' (U q)
    simpa [hunit] using hcp2.isPseudoOuterNormal
  have hNStar_orth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪U q, fderiv ℝ XStar q v⟫ = 0 := by
    have hgauge_p : ∀ᶠ y in 𝓝 p, ⟪XStar y, U y⟫ = -pseudoGauge K (U y) := by
      filter_upwards [hU_int_ev, hN_nor_ev, hXStar_eq_ev] with y hUy ⟨hgy', _, _, _⟩ hXSy
      have hr_y := pseudoRadialFun_pos_of_mem_interior hK hUy
      rw [hXSy, inner_neg_left, pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone
        (interior_cone_subset_radialConeDomain hK hUy)]
      have h1 : ⟪gradient (pseudoGauge K) (X y), X y⟫ =
          pseudoRadialFun K (U y) * ⟪gradient (pseudoGauge K) (X y), U y⟫ := by
        dsimp only [X]; rw [radialParam_apply, real_inner_smul_right]
      field_simp [hr_y.ne']; linarith
    filter_upwards [hU_int_ev, hρ_U_C2_ev, hXStarC1.eventually (by simp), hUC2_ev,
      eventually_eventually_nhds.mpr hgauge_p] with q hUq hρq hXSC1q hUC2q hgauge_q v
    have hr_pos := pseudoRadialFun_pos_of_mem_interior hK hUq
    have hXS_diff : DifferentiableAt ℝ XStar q := hXSC1q.differentiableAt one_ne_zero
    have hU_diff : DifferentiableAt ℝ U q := hUC2q.differentiableAt (by norm_num)
    have hFU_diff : DifferentiableAt ℝ (pseudoGauge K) (U q) :=
      ((hρq.inv hr_pos.ne').congr_of_eventuallyEq <| by
        filter_upwards [isOpen_interior.mem_nhds hUq] with y hy
        exact pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone
          (interior_cone_subset_radialConeDomain hK hy)).differentiableAt (by norm_num)
    have hd1 := fderiv_inner_apply ℝ hXS_diff hU_diff v
    have hd2 : fderiv ℝ (fun y ↦ -pseudoGauge K (U y)) q v =
        -⟪gradient (pseudoGauge K) (U q), fderiv ℝ U q v⟫ := by
      have hneg_fd : fderiv ℝ (fun y ↦ -pseudoGauge K (U y)) q =
          -fderiv ℝ (pseudoGauge K) (U q) ∘SL fderiv ℝ U q :=
        ((hFU_diff.hasFDerivAt.comp q hU_diff.hasFDerivAt).neg).fderiv
      rw [hneg_fd, neg_apply, ContinuousLinearMap.comp_apply, inner_gradient_left]
    have hXSq_val : XStar q = -gradient (pseudoGauge K) (U q) := by
      dsimp only [XStar]; exact gradient_pseudoSupportFun_copolar_eq_neg hsal hK hUq
    rw [Filter.EventuallyEq.fderiv_eq hgauge_q, hd2, hXSq_val, inner_neg_left,
      real_inner_comm (U q) (fderiv ℝ XStar q v)] at hd1
    linarith
  exact ⟨hXC2, hX_inj, hX_in_ev, hN_nor_ev.mono fun _ h ↦ ⟨h.2.2.1, h.2.2.2⟩,
    hNC1, hN_orth_ev, hXStar_eq_ev, hXStarC1, hcp_ev, hNStar_nor_ev, hNStar_orth_ev⟩

/-- **Primal–copolar parametrization correspondence**: near `p`,
$N^* = X/\|X\|$, $X^* = N/(-\langle X, N\rangle)$, $X = N^*/(-\langle X^*, N^*\rangle)$, and
$\|X\| = 1/(-\langle X^*, N^*\rangle)$. -/
theorem radial_correspondence_four_five {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p)) :
    let X := radialParam K U; let N := radialOuterNormal K U
    let XStar := copolarParam K U; let NStar := U
    ∀ᶠ q in 𝓝 p, NStar q = ‖X q‖⁻¹ • X q ∧ XStar q = (-⟪X q, N q⟫)⁻¹ • N q ∧
      X q = (-⟪XStar q, NStar q⟫)⁻¹ • NStar q ∧ ‖X q‖ = (-⟪XStar q, NStar q⟫)⁻¹ := by
  intro X N XStar NStar
  have hU_int_ev : ∀ᶠ q in 𝓝 p, U q ∈ interior (C : Set E) :=
    hUC2.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hUp)
  obtain ⟨_, _, hX_in_ev, _, _, _, hXStar_eq_ev, _, hcp_ev, _, _⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  filter_upwards [hU_int_ev, hU_sph, hX_in_ev, hXStar_eq_ev, hcp_ev] with q hUq hUs _ hXSq hcp
  have hr_pos := pseudoRadialFun_pos_of_mem_interior hK hUq
  have hx_norm : ‖X q‖ = pseudoRadialFun K (U q) := by
    dsimp only [X]; rw [radialParam_apply, norm_smul, Real.norm_of_nonneg hr_pos.le, hUs, mul_one]
  have hNStar_eq : NStar q = ‖X q‖⁻¹ • X q := by
    rw [hx_norm]; dsimp only [X, NStar]; rw [radialParam_apply]
    exact (inv_smul_smul₀ hr_pos.ne' (U q)).symm
  set g := gradient (pseudoGauge K) (X q)
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have h1 := hcp.1.2.1; rw [hXSq, h0, neg_zero, inner_zero_right] at h1; norm_num at h1
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hgy : ⟪g, X q⟫ = 1 := by
    have h1 := hcp.1.2.1; rw [hXSq, inner_neg_right, real_inner_comm] at h1; linarith
  have hXN : -⟪X q, N q⟫ = ‖g‖⁻¹ := by
    dsimp only [X, N] at hgy ⊢
    rw [radialOuterNormal_apply, inner_neg_right, real_inner_smul_right, real_inner_comm, hgy,
      mul_one, neg_neg]
  have hXStar_eq : XStar q = (-⟪X q, N q⟫)⁻¹ • N q := by
    rw [hXN, inv_inv]; dsimp only [XStar, N]; rw [hXSq, radialOuterNormal_apply, smul_neg,
      smul_smul, mul_inv_cancel₀ hgn.ne', one_smul]
  have hXSNStar : -⟪XStar q, NStar q⟫ = ‖X q‖⁻¹ := by
    rw [hNStar_eq]; dsimp only [XStar]; rw [hXSq, inner_neg_left, real_inner_smul_right, hgy,
      mul_one, neg_neg]
  have hnorm_eq : ‖X q‖ = (-⟪XStar q, NStar q⟫)⁻¹ := by rw [hXSNStar, inv_inv]
  exact ⟨hNStar_eq, hXStar_eq,
    by rw [← hnorm_eq, hNStar_eq, smul_inv_smul₀ (norm_ne_zero_iff.mpr hcp.1.ne_zero.1)], hnorm_eq⟩

/-- **Directional derivative of the dual outer unit normal**:
$N^*_v = \|X\|^{-1}(X_v - (\langle X, X_v \rangle / \|X\|^2) X)$. -/
theorem fderiv_dualOuterNormal_eq {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p)) (v : V) :
    let X := radialParam K U; let NStar := U
    fderiv ℝ NStar p v =
      ‖X p‖⁻¹ • (fderiv ℝ X p v - (⟪X p, fderiv ℝ X p v⟫ / ‖X p‖ ^ 2) • X p) := by
  intro X NStar
  obtain ⟨hXC2, _, _, _, _, _, _, _, hcp_ev, _, _⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have hxn_pos : 0 < ‖X p‖ := norm_pos_iff.mpr hcp_ev.self_of_nhds.1.ne_zero.1
  have hxx_pos : 0 < ⟪X p, X p⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hev : NStar =ᶠ[𝓝 p] fun q ↦ (Real.sqrt ⟪X q, X q⟫)⁻¹ • X q :=
    h45.mono fun q hq ↦ by
      dsimp only [X, NStar] at hq ⊢
      rw [hq.1, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hX_diff : DifferentiableAt ℝ X p := hXC2.differentiableAt (by norm_num)
  have hsqrt_at : HasFDerivAt (fun q ↦ Real.sqrt ⟪X q, X q⟫) _ p :=
    (hX_diff.inner ℝ hX_diff).hasFDerivAt.sqrt hxx_pos.ne'
  have hsmul' : HasFDerivAt (fun q ↦ (Real.sqrt ⟪X q, X q⟫)⁻¹ • X q) _ p :=
    ((hasDerivAt_inv (Real.sqrt_pos.mpr hxx_pos).ne').hasFDerivAt.comp p hsqrt_at).smul
      hX_diff.hasFDerivAt
  rw [hev.fderiv_eq, hsmul'.fderiv]
  have hinner_val : fderiv ℝ (fun q ↦ ⟪X q, X q⟫) p v = 2 * ⟪X p, fderiv ℝ X p v⟫ := by
    rw [fderiv_inner_apply ℝ hX_diff hX_diff v, real_inner_comm (X p) (fderiv ℝ X p v)]; ring
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_apply, smul_apply, smul_eq_mul]
  rw [hinner_val, real_inner_self_eq_norm_sq, Real.sqrt_sq hxn_pos.le,
    smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1; congr 1
  field_simp [hxn_pos.ne']

/-- For any inner-frontier point `x` of `K` with outer unit normal `n` and crucial-pair partner
`xs = (-⟪x, n⟫)⁻¹ • n`, the pairing `⟪x, n⟫` is strictly negative. -/
lemma inner_radialParam_outerNormal_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {x n xs : E} (hx : x ∈ innerFrontier C K) (hn : IsPseudoOuterNormal K x n)
    (hcp : IsCrucialPair K x xs) (hxs : xs = (-⟪x, n⟫)⁻¹ • n) :
    ⟪x, n⟫ < 0 := by
  have hle : ⟪x, n⟫ ≤ 0 := by
    have h2 := hn.inner_sub_le (hK.isPseudoCone.smul_mem_of_one_le
      (hK.isClosed.closure_eq ▸ frontier_subset_closure hx.1) one_le_two)
    have hsub : (2 : ℝ) • x - x = x := by module
    rwa [hsub] at h2
  refine lt_of_le_of_ne hle fun h0 ↦ ?_
  have h1 := hcp.2.1; rw [hxs, h0, neg_zero, inv_zero, zero_smul, inner_zero_right] at h1
  norm_num at h1

/-- **Directional derivative of the copolar parametrization** (plus sign before $N$):
$X^*_v = (-\langle X, N\rangle)^{-1}(N_v + (\langle X, N_v\rangle / (-\langle X, N\rangle)) N)$. -/
theorem fderiv_copolarParam_eq {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p)) (v : V) :
    let X := radialParam K U; let N := radialOuterNormal K U; let XStar := copolarParam K U
    fderiv ℝ XStar p v = (-⟪X p, N p⟫)⁻¹ •
      (fderiv ℝ N p v + (⟪X p, fderiv ℝ N p v⟫ / (-⟪X p, N p⟫)) • N p) := by
  intro X N XStar
  obtain ⟨hXC2, _, hX_in_ev, hN_nor_ev, hNC1, hN_orth_ev, _, _, hcp_ev, _, _⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have hev : XStar =ᶠ[𝓝 p] fun q ↦ (-⟪X q, N q⟫)⁻¹ • N q := h45.mono fun _ hq ↦ hq.2.1
  have hX_diff : DifferentiableAt ℝ X p := hXC2.differentiableAt (by norm_num)
  have hN_diff : DifferentiableAt ℝ N p := hNC1.differentiableAt one_ne_zero
  have hden_pos : 0 < -⟪X p, N p⟫ := neg_pos.mpr
    (inner_radialParam_outerNormal_neg hK hX_in_ev.self_of_nhds hN_nor_ev.self_of_nhds.1
      hcp_ev.self_of_nhds.1 h45.self_of_nhds.2.1)
  have hinner_at := hX_diff.hasFDerivAt.inner ℝ hN_diff.hasFDerivAt
  have hneg_at := hinner_at.neg
  have hsmul' : HasFDerivAt (fun q ↦ (-⟪X q, N q⟫)⁻¹ • N q) _ p :=
    ((hasDerivAt_inv hden_pos.ne').hasFDerivAt.comp p hneg_at).smul hN_diff.hasFDerivAt
  rw [hev.fderiv_eq, hsmul'.fderiv]
  have hinner_val :
      (fderivInnerCLM ℝ (X p, N p) ∘SL (fderiv ℝ X p).prod (fderiv ℝ N p)) v =
        ⟪X p, fderiv ℝ N p v⟫ := by
    rw [← hinner_at.fderiv, fderiv_inner_apply ℝ hX_diff hN_diff v,
      real_inner_comm (N p) (fderiv ℝ X p v), hN_orth_ev.self_of_nhds v, add_zero]
  have hneg_val :
      ((-fderivInnerCLM ℝ (X p, N p) ∘SL (fderiv ℝ X p).prod (fderiv ℝ N p)) v) =
        -⟪X p, fderiv ℝ N p v⟫ := by
    rw [neg_apply, hinner_val]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_apply, smul_apply, smul_eq_mul]
  change (-⟪X p, N p⟫)⁻¹ • fderiv ℝ N p v +
      (((-fderivInnerCLM ℝ (X p, N p) ∘SL (fderiv ℝ X p).prod (fderiv ℝ N p)) v) *
        -((-⟪X p, N p⟫) ^ 2)⁻¹) • N p = _
  rw [hneg_val, smul_add, smul_smul]
  congr 1; congr 1; field_simp [hden_pos.ne']

end LocalRadialParametrization

end Papers.arxiv_2407_17320
