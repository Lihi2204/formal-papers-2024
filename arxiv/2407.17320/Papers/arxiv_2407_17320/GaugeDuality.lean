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

public import Papers.arxiv_2407_17320.CrucialPairs
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gauge Functions, Gradient Duality, Euler Homogeneity, and Hessian Formula

Formalizes the remainder of Section 3 (`\label{sec3}`, lines 221–267) of Rolf Schneider,
*"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`): the gauge functions
`pseudoGauge K` ($F$) and `pseudoGauge (copolar K)` ($H$), the identity $F = \varrho_K^{-1} =
-h_{K^*}|_{\mathrm{int}\, C}$, direct differentiability and $C^1$ continuity of $\nabla F$ from
`IsSmoothInside C K`, tangency to $\partial_i K$, Euler homogeneity, the
crucial-map formula $f_K = -\nabla(\frac{1}{2} F^2)$, gauge duality, pointwise
Legendre identity, non-convexity of $-\frac{1}{2} F^2$, and the $C^2$ Hessian
matrix formula $f_K(x) = -G(x) x$.

## Main declarations

- `pseudoGauge`, `pseudoGauge_def`, `isGreatest_pseudoGauge`, `pseudoGauge_eq_inv_pseudoRadialFun`,
  `pseudoGauge_pos`, `pseudoGauge_smul_pos`, `mem_iff_one_le_pseudoGauge`,
  `mem_inter_interior_iff_one_le_pseudoGauge`, `mem_innerFrontier_iff_pseudoGauge_eq_one`,
  `not_convexOn_neg_half_sq_pseudoGauge`.
- `pseudoGauge_eq_neg_pseudoSupportFun_copolar`, `hasGradientAt_pseudoSupportFun_copolar`,
  `differentiableAt_pseudoSupportFun_copolar`, `hasGradientAt_pseudoGauge`,
  `differentiableAt_pseudoGauge`, `gradient_pseudoGauge_eq`, `continuousOn_gradient_pseudoGauge`.
- `inner_gradient_pseudoGauge_fderiv_eq_zero`, `hasGradientAt_half_sq_pseudoGauge`,
  `inner_gradient_half_sq_pseudoGauge_self`, `neg_gradient_half_sq_pseudoGauge_smul_pos`,
  `crucialDualMap_eq_neg_gradient_half_sq_pseudoGauge`,
  `isCrucialPair_neg_gradient_half_sq_pseudoGauge`,
  `neg_gradient_half_sq_pseudoGauge_mem_interior_polarCone`,
  `pseudoGauge_copolar_eq_of_isCrucialPair`, `pseudoGauge_copolar_neg_gradient_half_sq`,
  `half_sq_pseudoGauge_legendre_pointwise`, `fderiv_gradient_half_sq_pseudoGauge_apply_self`,
  `gaugeHessianMatrix`, `sum_hessian_half_sq_pseudoGauge_eq_fderiv`,
  `crucialDualMap_eq_neg_hessian_half_sq_pseudoGauge`,
  `crucialDualMap_eq_neg_gaugeHessianMatrix_mulVec`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{sec3}` (lines 221–230): `pseudoGauge`, `mem_inter_interior_iff_one_le_pseudoGauge`,
  `pseudoGauge_eq_neg_pseudoSupportFun_copolar`, `differentiableAt_pseudoSupportFun_copolar`,
  `differentiableAt_pseudoGauge`.
- `\label{3.0}` (lines 232–245): `inner_gradient_pseudoGauge_fderiv_eq_zero`,
  `inner_gradient_half_sq_pseudoGauge_self`,
  `crucialDualMap_eq_neg_gradient_half_sq_pseudoGauge`,
  `neg_gradient_half_sq_pseudoGauge_mem_interior_polarCone`.
- `\label{3.2}`, `\label{3.1}` (lines 247–266): `pseudoGauge_copolar_eq_of_isCrucialPair`,
  `pseudoGauge_copolar_neg_gradient_half_sq`, `half_sq_pseudoGauge_legendre_pointwise`,
  `not_convexOn_neg_half_sq_pseudoGauge`, `gaugeHessianMatrix`,
  `sum_hessian_half_sq_pseudoGauge_eq_fderiv`,
  `crucialDualMap_eq_neg_hessian_half_sq_pseudoGauge`,
  `crucialDualMap_eq_neg_gaugeHessianMatrix_mulVec`.

## Formalization Notes

- At line 230, differentiability of `pseudoSupportFun (copolar K)` and `pseudoGauge K` on
  `interior C` follows directly from `IsSmoothInside C K` (without assuming strict convexity of
  `copolar K`, which can fail; see `GaugeWitnesses.lean`).
- At line 244, `-∇((1 / 2) * pseudoGauge K ^ 2)` maps `interior C` into `interior (polarCone C)`
  (`neg_gradient_half_sq_pseudoGauge_mem_interior_polarCone`), though not necessarily onto
  (`GaugeWitnesses.lean`).
- At line 251, `-(1 / 2) * pseudoGauge K ^ 2` is concave along rays
  (`not_convexOn_neg_half_sq_pseudoGauge`); `\label{3.1}` and `\label{3.2}` are proved directly by
  homogeneity and crucial-pair symmetry.
- At line 262, the homogeneity sum uses `x^j` rather than `x^i`
  (`sum_hessian_half_sq_pseudoGauge_eq_fderiv`, with counterexample in `GaugeWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Basic gauge function properties -/

section PseudoGaugeBasic

/-- The **gauge function** $F(x) = \max\{\lambda > 0 : x \in \lambda K\}$ of a set `K ⊆ E`. -/
@[expose] noncomputable def pseudoGauge {E : Type*} [SMul ℝ E] (K : Set E) (x : E) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ x ∈ r • K}

/-- Definitional unfolding of `pseudoGauge`. -/
theorem pseudoGauge_def {E : Type*} [SMul ℝ E] (K : Set E) (x : E) :
    pseudoGauge K x = sSup {r : ℝ | 0 < r ∧ x ∈ r • K} := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `radialConeDomain C K`, `pseudoGauge K x` is the greatest element of
`{r > 0 | x ∈ r • K}` and equals `(pseudoRadialFun K x)⁻¹`. -/
theorem isGreatest_pseudoGauge {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {x : E} (hx : x ∈ radialConeDomain C K) :
    IsGreatest {r : ℝ | 0 < r ∧ x ∈ r • K} (pseudoRadialFun K x)⁻¹ := by
  obtain ⟨hr_pos, hy_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK hx
  refine ⟨⟨inv_pos.mpr hr_pos, (Set.mem_smul_set_iff_inv_smul_mem₀ (inv_pos.mpr hr_pos).ne'
    K x).mpr (by simpa [inv_inv] using hy_mem)⟩, fun r ⟨hr, hr_mem⟩ ↦ ?_⟩
  have hinv_mem : r⁻¹ • x ∈ K := (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' K x).mp hr_mem
  have hle : pseudoRadialFun K x ≤ r⁻¹ :=
    (smul_mem_iff_pseudoRadialFun_le hK hx (inv_pos.mpr hr)).mp hinv_mem
  exact (le_inv_comm₀ hr_pos hr).mp hle

/-- On `radialConeDomain C K`, `pseudoGauge K x = (pseudoRadialFun K x)⁻¹`. -/
theorem pseudoGauge_eq_inv_pseudoRadialFun {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {x : E} (hx : x ∈ radialConeDomain C K) :
    pseudoGauge K x = (pseudoRadialFun K x)⁻¹ := by
  rw [pseudoGauge_def]; exact (isGreatest_pseudoGauge hK hx).csSup_eq

/-- On `radialConeDomain C K`, `0 < pseudoGauge K x`. -/
theorem pseudoGauge_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {x : E} (hx : x ∈ radialConeDomain C K) : 0 < pseudoGauge K x := by
  rw [pseudoGauge_eq_inv_pseudoRadialFun hK hx]
  exact inv_pos.mpr (exists_smul_eq_pseudoRadialFun hK hx).1

/-- Positive $1$-homogeneity of `pseudoGauge K` on `radialConeDomain C K`. -/
theorem pseudoGauge_smul_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {x : E} (hx : x ∈ radialConeDomain C K) {c : ℝ} (hc : 0 < c) :
    pseudoGauge K (c • x) = c * pseudoGauge K x := by
  rw [pseudoGauge_eq_inv_pseudoRadialFun hK (smul_mem_radialConeDomain_of_pos hx hc),
    pseudoGauge_eq_inv_pseudoRadialFun hK hx, pseudoRadialFun_smul_pos hc K x, mul_inv, inv_inv]

/-- Ray membership characterization on `radialConeDomain C K`: `x ∈ K ↔ 1 ≤ pseudoGauge K x`. -/
theorem mem_iff_one_le_pseudoGauge {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {x : E} (hx : x ∈ radialConeDomain C K) : x ∈ K ↔ 1 ≤ pseudoGauge K x := by
  have hr_pos := (exists_smul_eq_pseudoRadialFun hK hx).1
  rw [pseudoGauge_eq_inv_pseudoRadialFun hK hx]
  refine ⟨fun hxK ↦ (one_le_inv₀ hr_pos).mpr
      ((smul_mem_iff_pseudoRadialFun_le hK hx zero_lt_one).mp (by simpa using hxK)),
    fun hle ↦ ?_⟩
  have h1 : pseudoRadialFun K x ≤ 1 := (one_le_inv₀ hr_pos).mp hle
  simpa using (smul_mem_iff_pseudoRadialFun_le hK hx zero_lt_one).mpr h1

/-- Characterization `x ∈ K ∩ interior C ↔ x ∈ interior C ∧ 1 ≤ pseudoGauge K x`. -/
theorem mem_inter_interior_iff_one_le_pseudoGauge {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    x ∈ K ↔ 1 ≤ pseudoGauge K x :=
  mem_iff_one_le_pseudoGauge hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hx)

/-- Boundary characterization on `interior C`: `x ∈ innerFrontier C K ↔ pseudoGauge K x = 1`. -/
theorem mem_innerFrontier_iff_pseudoGauge_eq_one {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    x ∈ innerFrontier C K ↔ pseudoGauge K x = 1 := by
  have hx_rad := interior_cone_subset_radialConeDomain hK hx
  obtain ⟨hr_pos, hy_mem, hy_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone hx_rad
  rw [mem_innerFrontier, pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone hx_rad]
  refine ⟨fun ⟨hx_fr, _⟩ ↦ ?_, fun hinv ↦ ⟨?_, hx⟩⟩
  · have hr1 : pseudoRadialFun K x = 1 := by
      refine le_antisymm ?_ ?_
      · exact (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hx_rad zero_lt_one).mp
          (by simpa using hK.isClosed.closure_eq ▸ frontier_subset_closure hx_fr)
      · by_contra hlt; push Not at hlt
        set r : ℝ := pseudoRadialFun K x
        have hc_pos : 0 < 1 - r := sub_pos.mpr hlt
        have hc_int : (1 - r) • x ∈ interior (C : Set E) :=
          smul_mem_interior_properCone hc_pos hx
        have hopen : IsOpen ((r • x + ·) '' interior (C : Set E)) :=
          isOpen_interior.vadd (r • x)
        have hx_in : x ∈ (r • x + ·) '' interior (C : Set E) :=
          ⟨(1 - r) • x, hc_int, by module⟩
        have hsub : ((r • x + ·) '' interior (C : Set E)) ⊆ K := by
          rintro _ ⟨w, hw, rfl⟩
          exact hK.add_mem_of_mem_cone hy_mem (interior_subset hw)
        exact hx_fr.2 (interior_maximal hsub hopen hx_in)
    rw [hr1, inv_one]
  · have hr1 : pseudoRadialFun K x = 1 := inv_eq_one.mp hinv
    rwa [← one_smul ℝ x, ← hr1]

/-- On `interior C`, `f(x) = -(1 / 2) * pseudoGauge K x ^ 2` is **not** convex. -/
theorem not_convexOn_neg_half_sq_pseudoGauge {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K) :
    ¬ ConvexOn ℝ (interior (C : Set E)) (fun x ↦ -(1 / 2 : ℝ) * pseudoGauge K x ^ 2) := by
  intro hconv
  obtain ⟨x₀, hx₀⟩ := hint
  have hx₃ : (3 : ℝ) • x₀ ∈ interior (C : Set E) :=
    smul_mem_interior_properCone (by norm_num) hx₀
  have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • ((3 : ℝ) • x₀) = (2 : ℝ) • x₀ := by module
  have hineq := hconv.2 hx₀ hx₃ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid] at hineq; dsimp only at hineq
  have hx₀_rad := interior_cone_subset_radialConeDomain hK hx₀
  have hF_pos : 0 < pseudoGauge K x₀ := pseudoGauge_pos hK.isPseudoCone hx₀_rad
  rw [pseudoGauge_smul_pos hK.isPseudoCone hx₀_rad two_pos,
    pseudoGauge_smul_pos hK.isPseudoCone hx₀_rad (by norm_num : (0 : ℝ) < 3)] at hineq
  simp only [smul_eq_mul] at hineq
  nlinarith [sq_pos_of_pos hF_pos]

end PseudoGaugeBasic

/-! ### Gauge–support duality, differentiability, Euler relations, and Hessian formula -/

section PseudoGaugeDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On `interior C`, `pseudoGauge K x = -pseudoSupportFun (copolar K) x`. -/
theorem pseudoGauge_eq_neg_pseudoSupportFun_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    pseudoGauge K x = -pseudoSupportFun (copolar K) x := by
  rw [pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hx),
    pseudoRadialFun_eq_neg_one_div_pseudoSupportFun_copolar hsal hK hx,
    div_eq_mul_inv, neg_one_mul, inv_neg, inv_inv]

/-- For a smooth $C$-pseudo-cone `K`, the gradient of `pseudoSupportFun (copolar K)` at
`x ∈ interior C` equals `crucialDualMap K (pseudoRadialFun K x • x)`. -/
theorem hasGradientAt_pseudoSupportFun_copolar [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    HasGradientAt (pseudoSupportFun (copolar K))
      (crucialDualMap K (pseudoRadialFun K x • x)) x := by
  have hKstar := isCPseudoCone_copolar hsal hK
  let y : E → E := fun z ↦ pseudoRadialFun K z • z
  let T : E → E := fun z ↦ crucialDualMap K (y z)
  have hy_in : ∀ z ∈ interior (C : Set E), y z ∈ innerFrontier C K := fun z hz ↦ by
    obtain ⟨hr_pos, _, hy_fr⟩ :=
      exists_smul_eq_pseudoRadialFun hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hz)
    exact ⟨hy_fr, smul_mem_interior_properCone hr_pos hz⟩
  have hT_cont : ContinuousAt T x := by
    have hy_cont : ContinuousOn y (interior (C : Set E)) :=
      (continuousOn_pseudoRadialFun_interior hK).smul continuousOn_id
    have hu_cont : ContinuousOn (fun z ↦ (sphericalImageMap K (y z)).1) (interior (C : Set E)) :=
      continuous_subtype_val.comp_continuousOn <|
        (continuousOn_sphericalImageMap hK.convex hK.isClosed (hK.interior_nonempty hint)).comp
          hy_cont fun z hz ↦ hSm.innerFrontier_subset_smooth_frontier (hy_in z hz)
    have hden_cont : ContinuousOn (fun z ↦ -⟪y z, (sphericalImageMap K (y z)).1⟫)
        (interior (C : Set E)) :=
      (hy_cont.inner hu_cont).neg
    have hT_on : ContinuousOn T (interior (C : Set E)) :=
      (hden_cont.inv₀ fun z hz ↦ by
        have hu_nor := isPseudoOuterNormal_sphericalImageMap (by
          obtain ⟨u₀, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
            (hK.interior_nonempty hint) (hy_in z hz).1
          exact ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩, hu₀⟩)
        have hu_ne : (sphericalImageMap K (y z)).1 ≠ 0 := fun h0 ↦ by
          have h1 := hu_nor.norm_eq_one; simp [h0] at h1
        have hy_int : y z ∈ interior (polarCone (polarCone C) : Set E) := by
          rw [polarCone_polarCone]; exact (hy_in z hz).2
        exact (neg_pos.mpr ((interior_polarCone_iff (polarCone C) (y z)).mp hy_int _
          (hu_nor.mem_polarCone hK) hu_ne)).ne').smul hu_cont
    exact (hT_on x hx).continuousAt (isOpen_interior.mem_nhds hx)
  have hsub_ev : ∀ᶠ z in 𝓝 x, T z ∈ TauCeti.subdifferential (innerₗ E)
      (erealPseudoSupportFun (copolar K)) z := by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    have hc : IsCrucialPair K (y z) (T z) := isCrucialPair_crucialDualMap hint hK (hy_in z hz)
    have hTz_cop : T z ∈ copolar K := (isCrucialPair_iff_mem_copolar hc.1).mp hc |>.1
    have hzP : z ∈ polarCone (polarCone C) := by
      rw [polarCone_polarCone]; exact interior_subset hz
    have hr_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hz)).1
    have hinner_eq : ⟪z, T z⟫ = pseudoSupportFun (copolar K) z := by
      have h1 := hc.2.1
      dsimp [y] at h1
      rw [real_inner_smul_left] at h1
      have h2 : ⟪z, T z⟫ = -1 / pseudoRadialFun K z := by
        field_simp [hr_pos.ne']; linarith
      exact h2.trans (pseudoSupportFun_copolar_eq_neg_one_div_pseudoRadialFun hsal hK hz).symm
    have hfz : erealPseudoSupportFun (copolar K) z = (pseudoSupportFun (copolar K) z : EReal) :=
      erealPseudoSupportFun_eq_coe_of_mem_polarCone hKstar hzP
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by rw [hfz]; exact EReal.coe_ne_bot _, by rw [hfz]; exact EReal.coe_ne_top _,
      fun z' ↦ ?_⟩
    rw [hfz, innerₗ_apply_apply]
    by_cases hz'C : z' ∈ C
    · have hz'P : z' ∈ polarCone (polarCone C) := by rwa [polarCone_polarCone]
      rw [erealPseudoSupportFun_eq_coe_of_mem_polarCone hKstar hz'P, ← EReal.coe_add,
        EReal.coe_le_coe_iff, ← hinner_eq, inner_sub_left]
      have hle := inner_le_pseudoSupportFun hKstar.subset hz'P hTz_cop
      linarith
    · have hz'P : z' ∉ polarCone (polarCone C) := by rwa [polarCone_polarCone]
      rw [erealPseudoSupportFun_eq_top_of_notMem_polarCone hKstar hz'P]
      exact le_top
  have hgrad := TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient hT_cont hsub_ev
  refine HasGradientAt.congr_of_eventuallyEq hgrad ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with z hz
  have hzP : z ∈ polarCone (polarCone C) := by rw [polarCone_polarCone]; exact interior_subset hz
  rw [erealPseudoSupportFun_eq_coe_of_mem_polarCone hKstar hzP, EReal.toReal_coe]

/-- When `K` is smooth inside `interior C`, `pseudoSupportFun (copolar K)` is differentiable at
every `x ∈ interior C` (proved directly from `IsSmoothInside C K`). -/
theorem differentiableAt_pseudoSupportFun_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    DifferentiableAt ℝ (pseudoSupportFun (copolar K)) x := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  exact (hasGradientAt_pseudoSupportFun_copolar hsal hint hK hSm hx).differentiableAt

/-- When `K` is smooth inside `interior C`, the gradient of `pseudoGauge K` at `x ∈ interior C`
equals `-(crucialDualMap K (pseudoRadialFun K x • x))`. -/
theorem hasGradientAt_pseudoGauge [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    HasGradientAt (pseudoGauge K) (-(crucialDualMap K (pseudoRadialFun K x • x))) x := by
  have hpos := (hasGradientAt_pseudoSupportFun_copolar hsal hint hK hSm hx).hasFDerivAt.neg
  have hneg : HasGradientAt (-pseudoSupportFun (copolar K))
      (-(crucialDualMap K (pseudoRadialFun K x • x))) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (hpos.congr_fderiv (by ext v; simp))
  refine HasGradientAt.congr_of_eventuallyEq hneg ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with z hz
  exact pseudoGauge_eq_neg_pseudoSupportFun_copolar hsal hK hz

/-- When `K` is smooth inside `interior C`, `pseudoGauge K` is differentiable at every
`x ∈ interior C`. -/
theorem differentiableAt_pseudoGauge {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    DifferentiableAt ℝ (pseudoGauge K) x := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  exact (hasGradientAt_pseudoGauge hsal hint hK hSm hx).differentiableAt

/-- On `interior C`, the gradient of `pseudoGauge K` equals
`-(crucialDualMap K (pseudoRadialFun K x • x))`. -/
theorem gradient_pseudoGauge_eq [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    gradient (pseudoGauge K) x = -(crucialDualMap K (pseudoRadialFun K x • x)) :=
  (hasGradientAt_pseudoGauge hsal hint hK hSm hx).gradient

/-- When `K` is smooth inside `interior C`, the gradient of `pseudoGauge K` is continuous on
`interior C`. -/
theorem continuousOn_gradient_pseudoGauge {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) :
    ContinuousOn (gradient (pseudoGauge K)) (interior (C : Set E)) := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  let y : E → E := fun z ↦ pseudoRadialFun K z • z
  have hy_in : ∀ z ∈ interior (C : Set E), y z ∈ innerFrontier C K := fun z hz ↦ by
    obtain ⟨hr_pos, _, hy_fr⟩ :=
      exists_smul_eq_pseudoRadialFun hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hz)
    exact ⟨hy_fr, smul_mem_interior_properCone hr_pos hz⟩
  have hy_cont : ContinuousOn y (interior (C : Set E)) :=
    (continuousOn_pseudoRadialFun_interior hK).smul continuousOn_id
  have hu_cont : ContinuousOn (fun z ↦ (sphericalImageMap K (y z)).1) (interior (C : Set E)) :=
    continuous_subtype_val.comp_continuousOn <|
      (continuousOn_sphericalImageMap hK.convex hK.isClosed (hK.interior_nonempty hint)).comp
        hy_cont fun z hz ↦ hSm.innerFrontier_subset_smooth_frontier (hy_in z hz)
  have hT_on : ContinuousOn (fun z ↦ -(crucialDualMap K (y z))) (interior (C : Set E)) := by
    refine ContinuousOn.neg (((hy_cont.inner hu_cont).neg.inv₀ fun z hz ↦ ?_).smul hu_cont)
    have hu_nor := isPseudoOuterNormal_sphericalImageMap (by
      obtain ⟨u₀, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
        (hK.interior_nonempty hint) (hy_in z hz).1
      exact ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩, hu₀⟩)
    have hu_ne : (sphericalImageMap K (y z)).1 ≠ 0 := fun h0 ↦ by
      have h1 := hu_nor.norm_eq_one; simp [h0] at h1
    have hy_int : y z ∈ interior (polarCone (polarCone C) : Set E) := by
      rw [polarCone_polarCone]; exact (hy_in z hz).2
    exact (neg_pos.mpr ((interior_polarCone_iff (polarCone C) (y z)).mp hy_int _
      (hu_nor.mem_polarCone hK) hu_ne)).ne'
  exact hT_on.congr fun z hz ↦ (gradient_pseudoGauge_eq hsal hint hK hSm hz)

/-- Along any differentiable parametrization `X : V → E` mapping a neighborhood of `p` into
`innerFrontier C K`, `gradient (pseudoGauge K) (X p)` is orthogonal to every tangent vector
`fderiv ℝ X p v`. -/
theorem inner_gradient_pseudoGauge_fderiv_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {X : V → E} {p : V}
    (hX_mem : ∀ᶠ q in 𝓝 p, X q ∈ innerFrontier C K) (hX_diff : DifferentiableAt ℝ X p) (v : V) :
    ⟪gradient (pseudoGauge K) (X p), fderiv ℝ X p v⟫ = 0 := by
  have hx_int : X p ∈ interior (C : Set E) := hX_mem.self_of_nhds.2
  have hF_diff : DifferentiableAt ℝ (pseudoGauge K) (X p) :=
    differentiableAt_pseudoGauge hsal hint hK hSm hx_int
  have hcomp_one : (pseudoGauge K ∘ X) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
    hX_mem.mono fun q hq ↦ (mem_innerFrontier_iff_pseudoGauge_eq_one hK hq.2).mp hq
  have h0 : fderiv ℝ (pseudoGauge K ∘ X) p v = 0 := by
    rw [hcomp_one.fderiv_eq, fderiv_const_apply, zero_apply]
  rw [fderiv_comp p hF_diff hX_diff, ContinuousLinearMap.comp_apply,
    ← inner_gradient_left] at h0
  exact h0

/-- Gradient of `(1 / 2) * pseudoGauge K ^ 2` at `x ∈ interior C`. -/
theorem hasGradientAt_half_sq_pseudoGauge {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2)
      (pseudoGauge K x • gradient (pseudoGauge K) x) x := by
  have hF := (differentiableAt_pseudoGauge hsal hint hK hSm hx).hasGradientAt
  have hpow : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (pseudoGauge K x) (pseudoGauge K x) := by
    convert (hasDerivAt_pow 2 (pseudoGauge K x)).const_mul (1 / 2 : ℝ) using 1
    norm_num; ring
  exact hpow.comp_hasGradientAt hF

/-- **Euler homogeneity relation**: for `x ∈ interior C`,
`⟪gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2) x, x⟫ = pseudoGauge K x ^ 2`. -/
theorem inner_gradient_half_sq_pseudoGauge_self {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    ⟪gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2) x, x⟫ = pseudoGauge K x ^ 2 := by
  have hgrad := hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hx
  have hline : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * pseudoGauge K (t • x) ^ 2)
      ⟪gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2) x, x⟫ 1 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hc := hgrad.hasFDerivAt.comp_hasDerivAt_of_eq 1 hsm (one_smul ℝ x).symm
    rwa [← hgrad.gradient, InnerProductSpace.toDual_apply_apply] at hc
  have hx_rad := interior_cone_subset_radialConeDomain hK hx
  have hev : (fun t : ℝ ↦ (1 / 2 : ℝ) * pseudoGauge K (t • x) ^ 2) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ ((1 / 2 : ℝ) * pseudoGauge K x ^ 2) * t ^ 2 := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    rw [pseudoGauge_smul_pos hK.isPseudoCone hx_rad ht]; ring
  have hline2 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * pseudoGauge K x ^ 2) * t ^ 2)
      (pseudoGauge K x ^ 2) 1 := by
    convert (hasDerivAt_pow 2 (1 : ℝ)).const_mul ((1 / 2 : ℝ) * pseudoGauge K x ^ 2) using 1
    norm_num; ring
  exact hline.unique (hline2.congr_of_eventuallyEq hev)

/-- Positive $1$-homogeneity of `-gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2)` on
`interior C`. -/
theorem neg_gradient_half_sq_pseudoGauge_smul_pos {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) {c : ℝ} (hc : 0 < c) :
    -gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) (c • x) =
      c • (-gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x) := by
  have hx_cx : c • x ∈ interior (C : Set E) := smul_mem_interior_properCone hc hx
  have h1 := (hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hx_cx).hasFDerivAt
  have hgr : gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) (c • x) =
      pseudoGauge K (c • x) • gradient (pseudoGauge K) (c • x) :=
    (hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hx_cx).gradient
  have hsm : HasFDerivAt (fun y : E ↦ c • y) (c • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul c
  have hcomp : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * pseudoGauge K (c • y) ^ 2)
      (c • InnerProductSpace.toDual ℝ E
        (gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) (c • x))) x :=
    (h1.comp x hsm).congr_fderiv (by ext v; rw [hgr]; simp [smul_apply])
  have hev : (fun y : E ↦ c ^ 2 * ((1 / 2 : ℝ) * pseudoGauge K y ^ 2)) =ᶠ[𝓝 x]
      fun y : E ↦ (1 / 2 : ℝ) * pseudoGauge K (c • y) ^ 2 := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [pseudoGauge_smul_pos hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hy) hc]
    ring
  have h2 := (hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hx).hasFDerivAt.const_mul (c ^ 2)
  have hgr0 : gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x =
      pseudoGauge K x • gradient (pseudoGauge K) x :=
    (hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hx).gradient
  have hEq := (hcomp.congr_of_eventuallyEq hev).unique h2
  have hgrad : c • gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) (c • x) =
      c ^ 2 • gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_smul, map_smul, hgr0]; simpa only [map_smul] using hEq
  have hdiv := congrArg (fun v : E ↦ c⁻¹ • v) hgrad
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, smul_smul,
    show c⁻¹ * c ^ 2 = c by field_simp [hc.ne']] at hdiv
  rw [hdiv, smul_neg]

/-- For `x ∈ innerFrontier C K`, `crucialDualMap K x = -gradient ((1 / 2) * pseudoGauge K ^ 2) x`.
-/
theorem crucialDualMap_eq_neg_gradient_half_sq_pseudoGauge [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ innerFrontier C K) :
    crucialDualMap K x = -gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x := by
  have hF1 : pseudoGauge K x = 1 := (mem_innerFrontier_iff_pseudoGauge_eq_one hK hx.2).mp hx
  have hr1 : pseudoRadialFun K x = 1 := by
    have h2 := pseudoGauge_eq_inv_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hx.2)
    rw [hF1] at h2; exact inv_eq_one.mp h2.symm
  rw [(hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hx.2).gradient, hF1, one_smul,
    gradient_pseudoGauge_eq hsal hint hK hSm hx.2, neg_neg, hr1, one_smul]

/-- For `x ∈ innerFrontier C K`, `(x, -gradient ((1 / 2) * pseudoGauge K ^ 2) x)` is a crucial
pair of `K`. -/
theorem isCrucialPair_neg_gradient_half_sq_pseudoGauge {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ innerFrontier C K) :
    IsCrucialPair K x (-gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x) := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  rw [← crucialDualMap_eq_neg_gradient_half_sq_pseudoGauge hsal hint hK hSm hx]
  exact isCrucialPair_crucialDualMap hint hK hx

/-- When `K` is smooth and strictly convex inside `interior C`, `-∇((1 / 2) * pseudoGauge K ^ 2)`
maps `interior C` **into** `interior (polarCone C)`. -/
theorem neg_gradient_half_sq_pseudoGauge_mem_interior_polarCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K) {x : E}
    (hx : x ∈ interior (C : Set E)) :
    -gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x ∈
      interior (polarCone C : Set E) := by
  have hx_rad := interior_cone_subset_radialConeDomain hK hx
  obtain ⟨hr_pos, _, hy_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone hx_rad
  set y : E := pseudoRadialFun K x • x
  have hy_in : y ∈ innerFrontier C K := ⟨hy_fr, smul_mem_interior_properCone hr_pos hx⟩
  have hcy := neg_gradient_half_sq_pseudoGauge_smul_pos hsal hint hK hSm hx hr_pos
  have hy_star := (isCrucialPair_neg_gradient_half_sq_pseudoGauge hsal hint hK hSm
    hy_in).xStar_mem_interior_polarCone hK hSm hSc hy_in
  have hmem := smul_mem_interior_properCone (inv_pos.mpr hr_pos) hy_star
  rwa [show y = pseudoRadialFun K x • x from rfl, hcy, inv_smul_smul₀ hr_pos.ne'] at hmem

/-- **Gauge duality on crucial pairs**: if `(x, xStar)` is a crucial pair of `K`
with `x ∈ interior C` and `xStar ∈ interior (polarCone C)`, then
`pseudoGauge K x = pseudoGauge (copolar K) xStar`. -/
theorem pseudoGauge_copolar_eq_of_isCrucialPair {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K)
    {x xStar : E} (h : IsCrucialPair K x xStar) (hx : x ∈ interior (C : Set E))
    (hxStar : xStar ∈ interior (polarCone C : Set E)) :
    pseudoGauge K x = pseudoGauge (copolar K) xStar := by
  have hKstar := isCPseudoCone_copolar hsal hK
  have hcStar := isCrucialPair_copolar_of_isCrucialPair hsal hK h
  have hx_eq : pseudoGauge K x = 1 :=
    (mem_innerFrontier_iff_pseudoGauge_eq_one hK hx).mp ⟨h.1, hx⟩
  have hxStar_eq : pseudoGauge (copolar K) xStar = 1 :=
    (mem_innerFrontier_iff_pseudoGauge_eq_one hKstar hxStar).mp ⟨hcStar.1, hxStar⟩
  exact hx_eq.trans hxStar_eq.symm

/-- **Ray-extended gauge duality**: when `K` is smooth and strictly convex inside
`interior C`, for every `x ∈ interior C`,
`pseudoGauge (copolar K) (-gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2) x) = pseudoGauge K x`.
-/
theorem pseudoGauge_copolar_neg_gradient_half_sq {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K) {x : E}
    (hx : x ∈ interior (C : Set E)) :
    pseudoGauge (copolar K) (-gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x) =
      pseudoGauge K x := by
  have hKstar := isCPseudoCone_copolar hsal hK
  have hx_rad := interior_cone_subset_radialConeDomain hK hx
  obtain ⟨hr_pos, _, hy_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone hx_rad
  set y : E := pseudoRadialFun K x • x
  have hy_in : y ∈ innerFrontier C K := ⟨hy_fr, smul_mem_interior_properCone hr_pos hx⟩
  have hc := isCrucialPair_neg_gradient_half_sq_pseudoGauge hsal hint hK hSm hy_in
  have hyStar_int := hc.xStar_mem_interior_polarCone hK hSm hSc hy_in
  have hdual := pseudoGauge_copolar_eq_of_isCrucialPair hsal hK hc hy_in.2 hyStar_int
  have hcy := neg_gradient_half_sq_pseudoGauge_smul_pos hsal hint hK hSm hx hr_pos
  have hhom_K := pseudoGauge_smul_pos hK.isPseudoCone hx_rad hr_pos
  have hhom_Kstar := pseudoGauge_smul_pos hKstar.isPseudoCone
    (interior_cone_subset_radialConeDomain hKstar hyStar_int) (inv_pos.mpr hr_pos)
  have heq_neg : -gradient (fun z ↦ (1 / 2 : ℝ) * pseudoGauge K z ^ 2) x =
      (pseudoRadialFun K x)⁻¹ • (-gradient (fun z ↦ (1 / 2 : ℝ) * pseudoGauge K z ^ 2) y) := by
    have hinv_cy := congrArg ((pseudoRadialFun K x)⁻¹ • ·) hcy
    rw [inv_smul_smul₀ hr_pos.ne'] at hinv_cy
    exact hinv_cy.symm
  rw [heq_neg, hhom_Kstar, ← hdual, show y = pseudoRadialFun K x • x from rfl, hhom_K]
  field_simp [hr_pos.ne']

/-- **Pointwise Legendre relation**: for `f(y) = -(1 / 2) * pseudoGauge K y ^ 2`
and `x ∈ interior C`, `⟪x, gradient f x⟫ - f x = f x`. -/
theorem half_sq_pseudoGauge_legendre_pointwise {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    let f : E → ℝ := fun y ↦ -(1 / 2 : ℝ) * pseudoGauge K y ^ 2
    ⟪x, gradient f x⟫ - f x = f x := by
  dsimp only
  have heq : (fun y : E ↦ -(1 / 2 : ℝ) * pseudoGauge K y ^ 2) =
      -(fun y : E ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) := by
    ext y; simp only [Pi.neg_apply]; ring
  have hneg : gradient (fun y ↦ -(1 / 2 : ℝ) * pseudoGauge K y ^ 2) x =
      -gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x := by
    rw [heq, TauCeti.gradient_neg]
  rw [hneg, inner_neg_right, real_inner_comm]
  have heuler := inner_gradient_half_sq_pseudoGauge_self hsal hint hK hSm hx
  linarith

/-- **$C^2$ Hessian radial identity**: whenever `pseudoGauge K` is $C^2$ at `x ∈ interior C`,
`fderiv ℝ (gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2)) x x` equals
`gradient (fun y ↦ (1 / 2) * pseudoGauge K y ^ 2) x`. -/
theorem fderiv_gradient_half_sq_pseudoGauge_apply_self {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E))
    (hC2 : ContDiffAt ℝ 2 (pseudoGauge K) x) :
    fderiv ℝ (gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2)) x x =
      gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2) x := by
  let g : E → ℝ := fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2
  have hgC2 : ContDiffAt ℝ 2 g x := ContDiffAt.mul contDiffAt_const (hC2.pow 2)
  have hDg_diff : DifferentiableAt ℝ (gradient g) x :=
    (hgC2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ ↦ gradient g (t • x)) (fderiv ℝ (gradient g) x x) 1 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact hDg_diff.hasFDerivAt.comp_hasDerivAt_of_eq 1 hsm (one_smul ℝ x).symm
  have hev : (fun t : ℝ ↦ gradient g (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t • gradient g x := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    have hneg := neg_gradient_half_sq_pseudoGauge_smul_pos hsal hint hK hSm hx ht
    have hpos : gradient g (t • x) = t • gradient g x := by
      have h1 := congrArg Neg.neg hneg; simpa [g, smul_neg] using h1
    exact hpos
  have hline2 : HasDerivAt (fun t : ℝ ↦ t • gradient g x) (gradient g x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (gradient g x)
  exact hline.unique (hline2.congr_of_eventuallyEq hev)

omit [FiniteDimensional ℝ E] in
/-- **Coordinate Hessian matrix** $G_{ij}(x) = \frac{1}{2}\frac{\partial^2 F^2}{\partial x^i
\partial x^j}(x)$ of $\frac{1}{2} F^2$ in an orthonormal basis `b`. -/
@[expose] noncomputable def gaugeHessianMatrix {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (K : Set E) (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x (b i) (b j)

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `gaugeHessianMatrix`. -/
theorem gaugeHessianMatrix_def {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (K : Set E) (x : E) :
    gaugeHessianMatrix b K x = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x (b i) (b j) := rfl

omit [FiniteDimensional ℝ E] in
/-- Entrywise evaluation of `gaugeHessianMatrix`. -/
@[simp, grind =] theorem gaugeHessianMatrix_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (K : Set E) (x : E) (i j : ι) :
    gaugeHessianMatrix b K x i j =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x (b i) (b j) := rfl

/-- **Orthonormal-coordinate Hessian formula**: for any orthonormal basis
`b : OrthonormalBasis ι ℝ E` and $C^2$ point `x ∈ interior C`,
`∑ j, (1 / 2) * fderiv (fderiv (pseudoGauge K ^ 2)) x (b i) (b j) * ⟪x, b j⟫` equals
`(1 / 2) * fderiv (pseudoGauge K ^ 2) x (b i)`. -/
theorem sum_hessian_half_sq_pseudoGauge_eq_fderiv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ interior (C : Set E))
    (hC2 : ContDiffAt ℝ 2 (pseudoGauge K) x) (i : ι) :
    ∑ j : ι, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x (b i) (b j) *
        ⟪x, b j⟫ =
      (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2) x (b i) := by
  let g : E → ℝ := fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2
  have hgC2 : ContDiffAt ℝ 2 g x := ContDiffAt.mul contDiffAt_const (hC2.pow 2)
  have hDg_diff : DifferentiableAt ℝ (gradient g) x :=
    (hgC2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (hasGradientAt_half_sq_pseudoGauge hsal hint hK hSm hy).differentiableAt
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hg_ev hDg_diff.hasFDerivAt
  have hF_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (pseudoGauge K) y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact differentiableAt_pseudoGauge hsal hint hK hSm hy
  have hD1_ev : fderiv ℝ g =ᶠ[𝓝 x]
      fun y ↦ (1 / 2 : ℝ) • fderiv ℝ (fun z ↦ pseudoGauge K z ^ 2) y :=
    hF_ev.mono fun y hy ↦ fderiv_const_mul (DifferentiableAt.pow hy 2) (1 / 2 : ℝ)
  have hD2 : ∀ v w : E, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x v w =
      ⟪fderiv ℝ (gradient g) x v, w⟫ := fun v w ↦ by
    let L : E →L[ℝ] StrongDual ℝ E :=
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have hD1_grad : fderiv ℝ g = L ∘ gradient g := funext fun _ ↦ toDual_gradient.symm
    have hcomp : HasFDerivAt (fderiv ℝ g) (L.comp (fderiv ℝ (gradient g) x)) x := by
      rw [hD1_grad]; exact L.hasFDerivAt.comp x hDg_diff.hasFDerivAt
    have hD2_g : fderiv ℝ (fderiv ℝ g) x v w = ⟪fderiv ℝ (gradient g) x v, w⟫ := by
      rw [hcomp.fderiv]; simp [L, InnerProductSpace.toDual_apply_apply]
    have hsq_D2_diff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ pseudoGauge K z ^ 2)) x :=
      ((hC2.pow 2).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hmul_D2 : fderiv ℝ (fderiv ℝ g) x =
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x :=
      hD1_ev.fderiv_eq.trans (fderiv_const_smul hsq_D2_diff (1 / 2 : ℝ))
    have hval := congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B v w) hmul_D2
    simp only [smul_apply, smul_eq_mul] at hval
    rw [← hval, hD2_g]
  have hsum : ∑ j : ι, ⟪fderiv ℝ (gradient g) x (b i), b j⟫ * ⟪x, b j⟫ =
      ⟪b i, fderiv ℝ (gradient g) x x⟫ := by
    calc ∑ j : ι, ⟪fderiv ℝ (gradient g) x (b i), b j⟫ * ⟪x, b j⟫
        = ∑ j : ι, ⟪b i, ⟪b j, x⟫ • fderiv ℝ (gradient g) x (b j)⟫ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hs_ij : ⟪fderiv ℝ (gradient g) x (b i), b j⟫ =
              ⟪b i, fderiv ℝ (gradient g) x (b j)⟫ := hsym (b i) (b j)
          rw [hs_ij, real_inner_smul_right, real_inner_comm (b j) x]; ring
      _ = ⟪b i, ∑ j : ι, ⟪b j, x⟫ • fderiv ℝ (gradient g) x (b j)⟫ := (inner_sum _ _ _).symm
      _ = ⟪b i, fderiv ℝ (gradient g) x (∑ j : ι, ⟪b j, x⟫ • b j)⟫ := by
          simp_rw [map_sum, map_smul]
      _ = ⟪b i, fderiv ℝ (gradient g) x x⟫ := by rw [b.sum_repr']
  calc ∑ j : ι, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2)) x (b i) (b j) *
        ⟪x, b j⟫
      = ∑ j : ι, ⟪fderiv ℝ (gradient g) x (b i), b j⟫ * ⟪x, b j⟫ := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hD2 (b i) (b j)]
    _ = ⟪b i, fderiv ℝ (gradient g) x x⟫ := hsum
    _ = ⟪b i, gradient g x⟫ := by
        rw [fderiv_gradient_half_sq_pseudoGauge_apply_self hsal hint hK hSm hx hC2]
    _ = fderiv ℝ g x (b i) := by rw [real_inner_comm, inner_gradient_left]
    _ = (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2) x (b i) := by
        have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i)) hD1_ev.self_of_nhds
        simpa [smul_apply, smul_eq_mul] using hval

/-- **$C^2$ Hessian formula for the crucial dual map**: when `pseudoGauge K` is $C^2$ at
`x ∈ innerFrontier C K`, `crucialDualMap K x` equals
`-fderiv ℝ (gradient ((1 / 2) * pseudoGauge K ^ 2)) x x`. -/
theorem crucialDualMap_eq_neg_hessian_half_sq_pseudoGauge [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ innerFrontier C K)
    (hC2 : ContDiffAt ℝ 2 (pseudoGauge K) x) :
    crucialDualMap K x =
      -(fderiv ℝ (gradient (fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2)) x x) := by
  rw [crucialDualMap_eq_neg_gradient_half_sq_pseudoGauge hsal hint hK hSm hx,
    fderiv_gradient_half_sq_pseudoGauge_apply_self hsal hint hK hSm hx.2 hC2]

/-- **Matrix-vector Hessian formula** $f_K(x) = -G(x) x$: in any orthonormal basis `b`, when
`pseudoGauge K` is $C^2$ at `x ∈ innerFrontier C K`, `crucialDualMap K x` has coordinates
`-(gaugeHessianMatrix b K x).mulVec (fun j ↦ ⟪x, b j⟫)`. -/
theorem crucialDualMap_eq_neg_gaugeHessianMatrix_mulVec [Nontrivial E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ innerFrontier C K)
    (hC2 : ContDiffAt ℝ 2 (pseudoGauge K) x) :
    crucialDualMap K x =
      -∑ i : ι, (gaugeHessianMatrix b K x).mulVec (fun j ↦ ⟪x, b j⟫) i • b i := by
  let g : E → ℝ := fun y ↦ (1 / 2 : ℝ) * pseudoGauge K y ^ 2
  have hF_diff : DifferentiableAt ℝ (pseudoGauge K) x :=
    differentiableAt_pseudoGauge hsal hint hK hSm hx.2
  have hcoord : ∀ i : ι,
      (gaugeHessianMatrix b K x).mulVec (fun j ↦ ⟪x, b j⟫) i = ⟪b i, gradient g x⟫ := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    simp only [gaugeHessianMatrix_apply]
    rw [sum_hessian_half_sq_pseudoGauge_eq_fderiv b hsal hint hK hSm hx.2 hC2 i]
    have hD1 : fderiv ℝ g x = (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ pseudoGauge K y ^ 2) x :=
      fderiv_const_mul (DifferentiableAt.pow hF_diff 2) (1 / 2 : ℝ)
    rw [real_inner_comm, inner_gradient_left, hD1, smul_apply, smul_eq_mul]
  rw [crucialDualMap_eq_neg_gradient_half_sq_pseudoGauge hsal hint hK hSm hx]
  congr 1
  simpa only [hcoord] using (b.sum_repr' (gradient g x)).symm

end PseudoGaugeDuality

end Papers.arxiv_2407_17320
