module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danlin Li, Johannes Milz, "Criticality
   measure-based error estimates for infinite dimensional optimization", arXiv:2402.15948,
   https://arxiv.org/abs/2402.15948, DOI: https://doi.org/10.1137/24M1647023. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Danlin Li and Johannes Milz,
"Criticality measure-based error estimates for infinite dimensional optimization",
arXiv:2402.15948 (v1, February 23, 2024), https://arxiv.org/abs/2402.15948
(published in SIAM Journal on Numerical Analysis, https://doi.org/10.1137/24m1647023).
Original paper copyright (c) 2024 Danlin Li and Johannes Milz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv-2402.15948/README.md for full attribution details.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.Calculus.ApproximatesLinearOn
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Implicit Operator Equations and Galerkin Discretizations for PDE-Constrained Optimization

This module formalizes the continuous and discretized implicit state-equation frameworks for
PDE-constrained optimization, their `C¹` implicit-function regularity and sensitivity equations,
the canonical Petrov–Galerkin dual restriction operator on subspaces, and coercive Lax–Milgram
linear variational instantiations.

Given a control normed space `U`, a state Banach space `Y`, and a residual normed space `Z`, a
`C¹` operator `E : Y × U → Z` defines an implicit state solution operator `S : U → Y` on an open
control neighborhood `V_U ⊆ U` whenever `y = S u` is the unique root of `E (y, u) = 0` and the
partial Fréchet derivative `y ↦ E (y, u)` at `S u` has a bounded inverse. By quantitative local
contraction and continuous operator inversion on `Y`, `S` is `C¹` on `V_U` without requiring
completeness of `U` or `Z`, and satisfies the implicit sensitivity equation
`D_y E(S u, u) (DS(u) du) + D_u E(S u, u) du = 0`. Analogous `C¹` regularity holds for families of
subspace discretizations `E_h : Y_h h × U → Z_h h` with `h > 0`, as well as for the Galerkin dual
restriction `E_h(y_h, u) = ι_{Y_h, Y}^* E(ι_{Y_h, Y} y_h, u)` instantiated on coercive Hilbert
variational problems via Lax–Milgram.

## Main declarations

* `IsImplicitStateOperator`: predicate expressing that `E : Y × U → Z` is `C¹`,
  `S u` is the unique root of `y ↦ E (y, u)` for each `u ∈ V_U`, and
  `fderiv ℝ (fun y ↦ E (y, u)) (S u)` is invertible on `V_U`.
* `hasFDerivAt_of_isImplicitStateOperator`,
  `fderiv_of_isImplicitStateOperator`,
  `fderiv_comp_of_isImplicitStateOperator`: explicit Fréchet derivative and implicit
  sensitivity equation for `S` on `V_U`.
* `contDiffOn_of_isImplicitStateOperator`,
  `contDiffOn_reduced_of_isImplicitStateOperator`: `C¹` regularity of the state
  solution map `S` and reduced objective `u ↦ J (S u, u)` on `V_U`.
* `IsDiscreteImplicitStateFamily`: family of closed-subspace discretizations
  `E_h : Y_h h × U → Z_h h` and discrete state maps `S_h : (h : ℝ) → U → Y_h h` for `h > 0`.
* `isDiscreteImplicitStateFamily_of_finiteDimensional`,
  `isDiscreteImplicitStateFamily_of_isClosed_codomain`: automatic closedness of
  `Y_h h` for finite-dimensional trial spaces and for nonempty `V_U` with closed `Z_h h` in a
  Banach space `Z`.
* `contDiffOn_of_isDiscreteImplicitStateFamily`,
  `contDiffOn_subtype_comp_of_isDiscreteImplicitStateFamily`,
  `contDiffOn_reduced_of_isDiscreteImplicitStateFamily`: `C¹` regularity of `S_h h`,
  its ambient inclusion `u ↦ (Y_h h).subtypeL (S_h h u)`, and the discretized reduced objective.
* `galerkinDualOperator`, `contDiff_galerkinDualOperator`: the Galerkin
  dual restriction `(y_h, u) ↦ (E (y_h, u)).comp Y_h.subtypeL` and preservation of `C^n`
  smoothness.
* `linearVariationalOperator`,
  `isImplicitStateOperator_linearVariationalOperator`: affine-linear operator
  `(y, u) ↦ A y - B u` and its global `IsImplicitStateOperator` certificate for `u ↦ A.symm (B u)`.
* `coerciveDualEquiv`, `galerkinStateSolution`,
  `isImplicitStateOperator_coerciveDualEquiv`,
  `isImplicitStateOperator_galerkinDualOperator`,
  `exists_isImplicitStateOperator_galerkinDualOperator_of_isClosed`: Lax–Milgram
  operator equivalence `Y ≃L[ℝ] StrongDual ℝ Y` of a coercive bilinear form and continuous/Galerkin
  `IsImplicitStateOperator` instantiations.

## Source correspondence

* `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`,
  Section 5.1 `\label{subsec:pde-constrained-optimization}`, lines 1308–1375):
  * Continuous implicit operator equation framework (lines 1323–1335, verifying
    `\label{assumption:trueproblem}` and `\label{eq:trueobjective}`):
    `IsImplicitStateOperator`,
    `hasFDerivAt_of_isImplicitStateOperator`,
    `fderiv_of_isImplicitStateOperator`,
    `contDiffOn_of_isImplicitStateOperator`,
    `fderiv_comp_of_isImplicitStateOperator`,
    `contDiffOn_reduced_of_isImplicitStateOperator`.
  * Discretized implicit operator equation framework (lines 1340–1354, verifying
    `\label{assumption:discretizedproblem}` and `\label{eq:discretizedobjective}`):
    `IsDiscreteImplicitStateFamily`,
    `isDiscreteImplicitStateFamily_of_finiteDimensional`,
    `isDiscreteImplicitStateFamily_of_isClosed_codomain`,
    `contDiffOn_of_isDiscreteImplicitStateFamily`,
    `contDiffOn_subtype_comp_of_isDiscreteImplicitStateFamily`,
    `fderiv_comp_of_isDiscreteImplicitStateFamily`,
    `contDiffOn_reduced_of_isDiscreteImplicitStateFamily`.
  * Dual-space Galerkin discretization (`\label{example:Eh}`, `\label{eq:Ehexample}`,
    lines 1359–1366) and coercive linear variational PDEs (`\label{subsec:linearproblem}`):
    `galerkinDualOperator`,
    `contDiff_galerkinDualOperator`,
    `linearVariationalOperator`,
    `isImplicitStateOperator_linearVariationalOperator`,
    `coerciveDualEquiv`,
    `galerkinStateSolution`,
    `isImplicitStateOperator_coerciveDualEquiv`,
    `isImplicitStateOperator_galerkinDualOperator`,
    `exists_isImplicitStateOperator_galerkinDualOperator_of_isClosed`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology InnerProductSpace

namespace Papers.arxiv_2402_15948

/-! ### Continuous implicit state operator framework -/

section ImplicitStateOperator

variable {U Y Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Predicate asserting that `S : U → Y` is the state solution operator on `V_U : Set U` governed by
an implicit operator equation `E (y, u) = 0`: `E` is `C¹` on `Y × U`, for every `u ∈ V_U` the state
`S u` is the unique root of `y ↦ E (y, u)`, and the partial Fréchet derivative
`fderiv ℝ (fun y ↦ E (y, u)) (S u)` has a bounded two-sided inverse. -/
def IsImplicitStateOperator (V_U : Set U) (E : Y × U → Z) (S : U → Y) : Prop :=
  ContDiff ℝ 1 E ∧
    (∀ u ∈ V_U, ∀ y : Y, E (y, u) = 0 ↔ y = S u) ∧
    ∀ u ∈ V_U, (fderiv ℝ (fun y ↦ E (y, u)) (S u)).IsInvertible

/-- Definitional unfolding of `IsImplicitStateOperator`. -/
theorem isImplicitStateOperator_def (V_U : Set U) (E : Y × U → Z) (S : U → Y) :
    IsImplicitStateOperator V_U E S =
      (ContDiff ℝ 1 E ∧
        (∀ u ∈ V_U, ∀ y : Y, E (y, u) = 0 ↔ y = S u) ∧
        ∀ u ∈ V_U, (fderiv ℝ (fun y ↦ E (y, u)) (S u)).IsInvertible) := by
  rfl

@[simp, grind =]
theorem isImplicitStateOperator_iff {V_U : Set U} {E : Y × U → Z} {S : U → Y} :
    IsImplicitStateOperator V_U E S ↔
      ContDiff ℝ 1 E ∧
        (∀ u ∈ V_U, ∀ y : Y, E (y, u) = 0 ↔ y = S u) ∧
        ∀ u ∈ V_U, (fderiv ℝ (fun y ↦ E (y, u)) (S u)).IsInvertible := by
  rfl

/-- `C¹` smoothness of the state equation operator `E` extracted from `IsImplicitStateOperator`. -/
theorem IsImplicitStateOperator.contDiff {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (h : IsImplicitStateOperator V_U E S) : ContDiff ℝ 1 E := by
  exact h.1

/-- Unique root characterization `E (y, u) = 0 ↔ y = S u` for `u ∈ V_U`. -/
theorem IsImplicitStateOperator.eq_zero_iff {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (h : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) (y : Y) :
    E (y, u) = 0 ↔ y = S u := by
  exact h.2.1 u hu y

/-- For every `u ∈ V_U`, the state `S u` solves `E (S u, u) = 0`. -/
theorem IsImplicitStateOperator.apply_eq_zero {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (h : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) :
    E (S u, u) = 0 := by
  exact (h.eq_zero_iff hu (S u)).2 rfl

/-- Any root `y` of `E (y, u) = 0` at `u ∈ V_U` coincides with `S u`. -/
theorem IsImplicitStateOperator.eq_of_apply_eq_zero {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (h : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) {y : Y} (hy : E (y, u) = 0) :
    y = S u := by
  exact (h.eq_zero_iff hu y).1 hy

/-- Invertibility of the partial state Fréchet derivative `fderiv ℝ (fun y ↦ E (y, u)) (S u)` at
`u ∈ V_U`. -/
theorem IsImplicitStateOperator.isInvertible_fderiv {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (h : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) :
    (fderiv ℝ (fun y ↦ E (y, u)) (S u)).IsInvertible := by
  exact h.2.2 u hu

/-- Monotonicity of `IsImplicitStateOperator` under shrinking the control set `V' ⊆ V_U`. -/
theorem IsImplicitStateOperator.mono {V' V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (hsub : V' ⊆ V_U) (h : IsImplicitStateOperator V_U E S) :
    IsImplicitStateOperator V' E S := by
  exact ⟨h.contDiff, fun _ hu ↦ h.eq_zero_iff (hsub hu),
    fun _ hu ↦ h.isInvertible_fderiv (hsub hu)⟩

private lemma hasFDerivAt_fst_slice {E : Y × U → Z} (hE : ContDiff ℝ 1 E) (y : Y) (u : U) :
    HasFDerivAt (fun y' ↦ E (y', u)) ((fderiv ℝ E (y, u)).comp (.inl ℝ Y U)) y := by
  have hd : HasFDerivAt E (fderiv ℝ E (y, u)) (y, u) :=
    (hE.differentiable one_ne_zero (y, u)).hasFDerivAt
  exact hd.comp y (hasFDerivAt_prodMk_left y u)

private lemma hasFDerivAt_snd_slice {E : Y × U → Z} (hE : ContDiff ℝ 1 E) (y : Y) (u : U) :
    HasFDerivAt (fun u' ↦ E (y, u')) ((fderiv ℝ E (y, u)).comp (.inr ℝ Y U)) u := by
  have hd : HasFDerivAt E (fderiv ℝ E (y, u)) (y, u) :=
    (hE.differentiable one_ne_zero (y, u)).hasFDerivAt
  exact hd.comp u (hasFDerivAt_prodMk_right y u)

end ImplicitStateOperator

section ImplicitFunctionRegularity

variable {U Y Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Local Lipschitz stability `(S · - S u₀) =O[𝓝 u₀] (· - u₀)` of an implicit state operator at any
point `u₀ ∈ V_U` of an open control set `V_U`, proved via Banach contraction on `Y` and global root
uniqueness without requiring completeness of `U` or `Z`. -/
private lemma isBigO_sub_of_isImplicitStateOperator {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (hV : IsOpen V_U) (hE : IsImplicitStateOperator V_U E S) {u₀ : U} (hu₀ : u₀ ∈ V_U) :
    (fun u ↦ S u - S u₀) =O[𝓝 u₀] (fun u ↦ u - u₀) := by
  set y₀ := S u₀
  have hfderiv_y₀ : fderiv ℝ (fun y ↦ E (y, u₀)) y₀ = (fderiv ℝ E (y₀, u₀)).comp (.inl ℝ Y U) :=
    (hasFDerivAt_fst_slice hE.contDiff y₀ u₀).fderiv
  obtain ⟨e₀, he₀⟩ := hE.isInvertible_fderiv hu₀
  have he₀' : (e₀ : Y →L[ℝ] Z) = (fderiv ℝ E (y₀, u₀)).comp (.inl ℝ Y U) := he₀.trans hfderiv_y₀
  let A : Y × U → Y →L[ℝ] Z := fun p ↦ (fderiv ℝ E p).comp (.inl ℝ Y U)
  have hA_cont : Continuous A := by
    have hfd : Continuous (fderiv ℝ E) := hE.contDiff.continuous_fderiv one_ne_zero
    exact ((ContinuousLinearMap.compL ℝ Y (Y × U) Z).flip (.inl ℝ Y U)).continuous.comp hfd
  set C : ℝ := ‖(e₀.symm : Z →L[ℝ] Y)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hC_le : ‖(e₀.symm : Z →L[ℝ] Y)‖ ≤ C := by linarith
  let c : ℝ≥0 := ⟨(2 * C)⁻¹, by positivity⟩
  have hc_pos : 0 < (c : ℝ) := inv_pos.mpr (by positivity)
  have hc_mul : 2 * C * (c : ℝ) ≤ 1 := by
    change 2 * C * (2 * C)⁻¹ ≤ 1
    rw [mul_inv_cancel₀ (by positivity)]
  have hdiff_cont : Continuous (fun p : Y × U ↦ ‖A p - (e₀ : Y →L[ℝ] Z)‖) :=
    (hA_cont.sub continuous_const).norm
  have hdiff_zero : ‖A (y₀, u₀) - (e₀ : Y →L[ℝ] Z)‖ = 0 := by
    simp only [A, he₀', sub_self, norm_zero]
  have hev_prod : {p : Y × U | ‖A p - (e₀ : Y →L[ℝ] Z)‖ < (c : ℝ)} ∈ 𝓝 (y₀, u₀) := by
    have hlt : ‖A (y₀, u₀) - (e₀ : Y →L[ℝ] Z)‖ < (c : ℝ) := hdiff_zero.symm ▸ hc_pos
    exact hdiff_cont.continuousAt.eventually (gt_mem_nhds hlt)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hev_prod
  obtain ⟨U_y, hU_y, U_u, hU_u, hAU⟩ := hev_prod
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_y
  have hr_half_pos : 0 < r / 2 := half_pos hr_pos
  have hcball_sub : Metric.closedBall y₀ (r / 2) ⊆ U_y :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hdu : HasFDerivAt (fun u ↦ E (y₀, u)) ((fderiv ℝ E (y₀, u₀)).comp (.inr ℝ Y U)) u₀ :=
    hasFDerivAt_snd_slice hE.contDiff y₀ u₀
  have hEy₀ : E (y₀, u₀) = 0 := hE.apply_eq_zero hu₀
  have hO_Eu : (fun u ↦ E (y₀, u)) =O[𝓝 u₀] (fun u ↦ u - u₀) := by
    have h := hdu.isBigO_sub
    simpa only [hEy₀, sub_zero] using h
  have hev_small : ∀ᶠ u in 𝓝 u₀, 2 * C * ‖E (y₀, u)‖ ≤ r / 2 := by
    have htend : Tendsto (fun u ↦ 2 * C * ‖E (y₀, u)‖) (𝓝 u₀) (𝓝 0) := by
      have h := (hdu.continuousAt.norm.const_mul (2 * C)).tendsto
      rwa [hEy₀, norm_zero, mul_zero] at h
    exact htend.eventually (ge_mem_nhds hr_half_pos)
  have hev_bound : ∀ᶠ u in 𝓝 u₀, ‖S u - y₀‖ ≤ 2 * C * ‖E (y₀, u)‖ := by
    filter_upwards [hV.mem_nhds hu₀, hU_u, hev_small] with u huV huU husmall
    have happr : ApproximatesLinearOn (fun y ↦ E (y, u)) (e₀ : Y →L[ℝ] Z)
        (Metric.closedBall y₀ (r / 2)) c := by
      rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
      refine (convex_closedBall y₀ (r / 2)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := fun y ↦ A (y, u) - (e₀ : Y →L[ℝ] Z)) (fun y _ ↦ ?_) (fun y hy ↦ ?_)
      · exact ((hasFDerivAt_fst_slice hE.contDiff y u).sub
          (e₀ : Y →L[ℝ] Z).hasFDerivAt).hasFDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hAU ( Set.mk_mem_prod (hcball_sub hy) huU )).le
    obtain ⟨a, ha_mem, ha_zero, -⟩ :=
      happr.exists_eq_zero_of_two_mul_norm_le hC_le hc_mul husmall
    have ha_eq : a = S u := hE.eq_of_apply_eq_zero huV ha_zero
    rw [← ha_eq, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp ha_mem
  exact (Asymptotics.isBigO_iff.mpr ⟨2 * C, Filter.Eventually.mono hev_bound fun u hu ↦ by
    simpa only [Real.norm_eq_abs, abs_norm] using hu⟩).trans hO_Eu

/-- Explicit Fréchet derivative of an implicit state operator `S` at any point `u ∈ V_U` of an open
control set `V_U`:
`DS(u) = -(D_y E(S u, u))⁻¹ ∘ D_u E(S u, u)`. -/
theorem hasFDerivAt_of_isImplicitStateOperator {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (hV : IsOpen V_U) (hE : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) :
    HasFDerivAt S
      (-((fderiv ℝ (fun y ↦ E (y, u)) (S u)).inverse.comp
        (fderiv ℝ (fun w ↦ E (S u, w)) u))) u := by
  set y₀ := S u
  have hO_S : (fun u' ↦ S u' - y₀) =O[𝓝 u] (fun u' ↦ u' - u) :=
    isBigO_sub_of_isImplicitStateOperator hV hE hu
  have htend_S : Tendsto S (𝓝 u) (𝓝 y₀) := by
    have hsub : Tendsto (fun u' : U ↦ u' - u) (𝓝 u) (𝓝 0) := by
      simpa only [id_eq, sub_self] using (tendsto_id (x := 𝓝 u)).sub_const u
    have h0 : Tendsto (fun u' ↦ S u' - y₀) (𝓝 u) (𝓝 0) := hO_S.trans_tendsto hsub
    simpa only [sub_add_cancel, zero_add] using h0.add_const y₀
  have htend_pair : Tendsto (fun u' ↦ (S u', u')) (𝓝 u) (𝓝 (y₀, u)) :=
    htend_S.prodMk_nhds tendsto_id
  have hO_pair : (fun u' ↦ (S u', u') - (y₀, u)) =O[𝓝 u] (fun u' ↦ u' - u) :=
    hO_S.prod_left (Asymptotics.isBigO_refl (fun u' ↦ u' - u) (𝓝 u))
  have hdE : HasFDerivAt E (fderiv ℝ E (y₀, u)) (y₀, u) :=
    (hE.contDiff.differentiable one_ne_zero (y₀, u)).hasFDerivAt
  have ho_E :
      (fun u' ↦ E (S u', u') - E (y₀, u) - fderiv ℝ E (y₀, u) ((S u', u') - (y₀, u))) =o[𝓝 u]
        (fun u' ↦ u' - u) :=
    (hdE.isLittleO.comp_tendsto htend_pair).trans_isBigO hO_pair
  have hfderiv_y : fderiv ℝ (fun y ↦ E (y, u)) y₀ = (fderiv ℝ E (y₀, u)).comp (.inl ℝ Y U) :=
    (hasFDerivAt_fst_slice hE.contDiff y₀ u).fderiv
  have hfderiv_u : fderiv ℝ (fun w ↦ E (y₀, w)) u = (fderiv ℝ E (y₀, u)).comp (.inr ℝ Y U) :=
    (hasFDerivAt_snd_slice hE.contDiff y₀ u).fderiv
  obtain ⟨e₀, he₀⟩ := hE.isInvertible_fderiv hu
  have hinv_eq : (fderiv ℝ (fun y ↦ E (y, u)) y₀).inverse = (e₀.symm : Z →L[ℝ] Y) := by
    change (fderiv ℝ (fun y ↦ E (y, u)) (S u)).inverse = (e₀.symm : Z →L[ℝ] Y)
    rw [← he₀, ContinuousLinearMap.inverse_equiv]
  let L : U →L[ℝ] Y :=
    -((fderiv ℝ (fun y ↦ E (y, u)) y₀).inverse.comp (fderiv ℝ (fun w ↦ E (y₀, w)) u))
  rw [hasFDerivAt_iff_isLittleO]
  have hev_eq :
      (fun u' ↦ S u' - y₀ - L (u' - u)) =ᶠ[𝓝 u]
        fun u' ↦ (-(e₀.symm : Z →L[ℝ] Y))
          (E (S u', u') - E (y₀, u) - fderiv ℝ E (y₀, u) ((S u', u') - (y₀, u))) := by
    filter_upwards [hV.mem_nhds hu] with u' hu'
    have hsplit :
        fderiv ℝ E (y₀, u) ((S u', u') - (y₀, u)) =
          e₀ (S u' - y₀) + fderiv ℝ (fun w ↦ E (y₀, w)) u (u' - u) := by
      have hp :
          (S u', u') - (y₀, u) =
            ContinuousLinearMap.inl ℝ Y U (S u' - y₀) +
              ContinuousLinearMap.inr ℝ Y U (u' - u) := by
        ext <;> simp
      rw [hp, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ← hfderiv_y, ← hfderiv_u, show y₀ = S u from rfl, ← he₀]
      rfl
    have hL_apply : L (u' - u) = -e₀.symm (fderiv ℝ (fun w ↦ E (y₀, w)) u (u' - u)) := by
      simp only [L, neg_apply, ContinuousLinearMap.comp_apply, hinv_eq]
      rfl
    have hEy₀ : E (y₀, u) = 0 := hE.apply_eq_zero hu
    rw [hE.apply_eq_zero hu', hEy₀, sub_self, zero_sub, hsplit, hL_apply, neg_apply, map_neg,
      neg_neg, map_add, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      sub_neg_eq_add]
  exact Asymptotics.IsLittleO.congr'
    (((-(e₀.symm : Z →L[ℝ] Y)).isBigO_comp _ _).trans_isLittleO ho_E) hev_eq.symm EventuallyEq.rfl

/-- Explicit formula for `fderiv ℝ S u` at `u ∈ V_U` when `IsOpen V_U` and
`IsImplicitStateOperator V_U E S`. -/
theorem fderiv_of_isImplicitStateOperator {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (hV : IsOpen V_U) (hE : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) :
    fderiv ℝ S u =
      -((fderiv ℝ (fun y ↦ E (y, u)) (S u)).inverse.comp
        (fderiv ℝ (fun w ↦ E (S u, w)) u)) :=
  (hasFDerivAt_of_isImplicitStateOperator hV hE hu).fderiv

/-- **Implicit function `C¹` regularity of the state solution operator**: if `V_U` is open and
`IsImplicitStateOperator V_U E S` holds, then `S` is continuously differentiable (`ContDiffOn ℝ 1`)
on `V_U`. -/
theorem contDiffOn_of_isImplicitStateOperator {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (hV : IsOpen V_U) (hE : IsImplicitStateOperator V_U E S) :
    ContDiffOn ℝ 1 S V_U := by
  have hdiff : DifferentiableOn ℝ S V_U := fun u hu ↦
    (hasFDerivAt_of_isImplicitStateOperator hV hE hu).differentiableAt.differentiableWithinAt
  have hS_cd0 : ContDiffOn ℝ 0 S V_U := contDiffOn_zero.mpr hdiff.continuousOn
  have hpair_cd0 : ContDiffOn ℝ 0 (fun u ↦ (S u, u)) V_U := hS_cd0.prodMk contDiffOn_id
  have hfdE_cd0 : ContDiff ℝ 0 (fderiv ℝ E) :=
    contDiff_zero.mpr (hE.contDiff.continuous_fderiv one_ne_zero)
  let A : U → Y →L[ℝ] Z := fun u ↦ (fderiv ℝ E (S u, u)).comp (.inl ℝ Y U)
  let B : U → U →L[ℝ] Z := fun u ↦ (fderiv ℝ E (S u, u)).comp (.inr ℝ Y U)
  have hA_cd0 : ContDiffOn ℝ 0 A V_U :=
    (((ContinuousLinearMap.compL ℝ Y (Y × U) Z).flip (.inl ℝ Y U)).contDiff.comp
      hfdE_cd0).comp_contDiffOn hpair_cd0
  have hB_cd0 : ContDiffOn ℝ 0 B V_U :=
    (((ContinuousLinearMap.compL ℝ U (Y × U) Z).flip (.inr ℝ Y U)).contDiff.comp
      hfdE_cd0).comp_contDiffOn hpair_cd0
  have hA_inv : ∀ u ∈ V_U, (A u).IsInvertible := by
    intro u hu
    have hfy : fderiv ℝ (fun y ↦ E (y, u)) (S u) = A u :=
      (hasFDerivAt_fst_slice hE.contDiff (S u) u).fderiv
    exact hfy ▸ hE.isInvertible_fderiv hu
  have hAinv_cd0 : ContDiffOn ℝ 0 (fun u ↦ (A u).inverse) V_U :=
    hA_cd0.clm_inverse hA_inv
  have hcomp_cd0 : ContDiffOn ℝ 0 (fun u ↦ -((A u).inverse.comp (B u))) V_U :=
    (hAinv_cd0.clm_comp hB_cd0).neg
  have hfdS_cd0 : ContDiffOn ℝ 0 (fderiv ℝ S) V_U := by
    refine hcomp_cd0.congr fun u hu ↦ ?_
    rw [fderiv_of_isImplicitStateOperator hV hE hu,
      (hasFDerivAt_fst_slice hE.contDiff (S u) u).fderiv,
      (hasFDerivAt_snd_slice hE.contDiff (S u) u).fderiv]
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hV]
  exact ⟨hdiff, fun h ↦ by simp at h, hfdS_cd0⟩

/-- **Implicit sensitivity equation** for an implicit state operator `S`: for every `u ∈ V_U` and
direction `du : U`,
`D_y E(S u, u) (DS(u) du) + D_u E(S u, u) du = 0`. -/
theorem fderiv_comp_of_isImplicitStateOperator {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    (hV : IsOpen V_U) (hE : IsImplicitStateOperator V_U E S) {u : U} (hu : u ∈ V_U) (du : U) :
    (fderiv ℝ (fun y ↦ E (y, u)) (S u)) (fderiv ℝ S u du) +
      fderiv ℝ (fun w ↦ E (S u, w)) u du = 0 := by
  obtain ⟨e, he⟩ := hE.isInvertible_fderiv hu
  rw [fderiv_of_isImplicitStateOperator hV hE hu, neg_apply, ContinuousLinearMap.comp_apply,
    ← he, ContinuousLinearMap.inverse_equiv, map_neg, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, neg_add_cancel]

/-- `C¹` regularity of the reduced objective functional `u ↦ J (S u, u)` on `V_U` when `J` is `C¹`
and `S` is an implicit state operator on the open set `V_U`. -/
theorem contDiffOn_reduced_of_isImplicitStateOperator {V_U : Set U} {E : Y × U → Z} {S : U → Y}
    {J : Y × U → ℝ} (hJ : ContDiff ℝ 1 J) (hV : IsOpen V_U)
    (hE : IsImplicitStateOperator V_U E S) :
    ContDiffOn ℝ 1 (fun u ↦ J (S u, u)) V_U :=
  hJ.comp_contDiffOn ((contDiffOn_of_isImplicitStateOperator hV hE).prodMk contDiffOn_id)

end ImplicitFunctionRegularity

/-! ### Discretized implicit state operator family -/

section DiscreteImplicitStateFamily

variable {U Y Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Predicate for a family of discretized implicit state equations `E_h h (y_h, u) = 0` indexed by
mesh parameter `h > 0` on subspaces `Y_h h ≤ Y` and `Z_h h ≤ Z`: for every `h > 0`, both `Y_h h`
and `Z_h h` are closed subspaces and `IsImplicitStateOperator V_U (E_h h) (S_h h)` holds. -/
def IsDiscreteImplicitStateFamily (V_U : Set U) (Y_h : ℝ → Submodule ℝ Y)
    (Z_h : ℝ → Submodule ℝ Z) (E_h : (h : ℝ) → Y_h h × U → Z_h h)
    (S_h : (h : ℝ) → U → Y_h h) : Prop :=
  ∀ h > 0, IsClosed (Y_h h : Set Y) ∧ IsClosed (Z_h h : Set Z) ∧
    IsImplicitStateOperator V_U (E_h h) (S_h h)

/-- Definitional unfolding of `IsDiscreteImplicitStateFamily`. -/
theorem isDiscreteImplicitStateFamily_def (V_U : Set U) (Y_h : ℝ → Submodule ℝ Y)
    (Z_h : ℝ → Submodule ℝ Z) (E_h : (h : ℝ) → Y_h h × U → Z_h h)
    (S_h : (h : ℝ) → U → Y_h h) :
    IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h =
      (∀ h > 0, IsClosed (Y_h h : Set Y) ∧ IsClosed (Z_h h : Set Z) ∧
        IsImplicitStateOperator V_U (E_h h) (S_h h)) := by
  rfl

@[simp, grind =]
theorem isDiscreteImplicitStateFamily_iff {V_U : Set U} {Y_h : ℝ → Submodule ℝ Y}
    {Z_h : ℝ → Submodule ℝ Z} {E_h : (h : ℝ) → Y_h h × U → Z_h h}
    {S_h : (h : ℝ) → U → Y_h h} :
    IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h ↔
      ∀ h > 0, IsClosed (Y_h h : Set Y) ∧ IsClosed (Z_h h : Set Z) ∧
        IsImplicitStateOperator V_U (E_h h) (S_h h) := by
  rfl

/-- Closedness of the discrete state subspace `Y_h h` for `h > 0`. -/
theorem IsDiscreteImplicitStateFamily.isClosed_state {V_U : Set U} {Y_h : ℝ → Submodule ℝ Y}
    {Z_h : ℝ → Submodule ℝ Z} {E_h : (h : ℝ) → Y_h h × U → Z_h h}
    {S_h : (h : ℝ) → U → Y_h h}
    (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h) {h : ℝ} (hh : 0 < h) :
    IsClosed (Y_h h : Set Y) := by
  exact (hFam h hh).1

/-- Closedness of the discrete residual subspace `Z_h h` for `h > 0`. -/
theorem IsDiscreteImplicitStateFamily.isClosed_codomain {V_U : Set U} {Y_h : ℝ → Submodule ℝ Y}
    {Z_h : ℝ → Submodule ℝ Z} {E_h : (h : ℝ) → Y_h h × U → Z_h h}
    {S_h : (h : ℝ) → U → Y_h h}
    (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h) {h : ℝ} (hh : 0 < h) :
    IsClosed (Z_h h : Set Z) := by
  exact (hFam h hh).2.1

/-- Extraction of `IsImplicitStateOperator V_U (E_h h) (S_h h)` for `h > 0`. -/
theorem IsDiscreteImplicitStateFamily.isImplicitStateOperator {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h) {h : ℝ} (hh : 0 < h) :
    IsImplicitStateOperator V_U (E_h h) (S_h h) := by
  exact (hFam h hh).2.2

/-- When every discrete state space `Y_h h` (`h > 0`) is finite-dimensional, `Y_h h` is
automatically closed in `Y`, so `IsDiscreteImplicitStateFamily` reduces to closedness of `Z_h h`
and `IsImplicitStateOperator V_U (E_h h) (S_h h)`. -/
theorem isDiscreteImplicitStateFamily_of_finiteDimensional {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    (hfin : ∀ h > 0, FiniteDimensional ℝ (Y_h h))
    (hZ : ∀ h > 0, IsClosed (Z_h h : Set Z))
    (hOp : ∀ h > 0, IsImplicitStateOperator V_U (E_h h) (S_h h)) :
    IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h := by
  intro h hh
  have : FiniteDimensional ℝ (Y_h h) := hfin h hh
  exact ⟨(Y_h h).isClosed_of_finiteDimensional, hZ h hh, hOp h hh⟩

/-- When `Z` is a Banach space and `V_U` is nonempty, closedness of `Z_h h` together with
`IsImplicitStateOperator V_U (E_h h) (S_h h)` automatically implies closedness of `Y_h h` via the
boundedly invertible linearized state operator `Y_h h ≃L[ℝ] Z_h h`. -/
theorem isDiscreteImplicitStateFamily_of_isClosed_codomain [CompleteSpace Z] {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    (hne : V_U.Nonempty)
    (hZ : ∀ h > 0, IsClosed (Z_h h : Set Z))
    (hOp : ∀ h > 0, IsImplicitStateOperator V_U (E_h h) (S_h h)) :
    IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h := by
  obtain ⟨u₀, hu₀⟩ := hne
  intro h hh
  have hZh : IsClosed (Z_h h : Set Z) := hZ h hh
  have : CompleteSpace (Z_h h) := hZh.completeSpace_coe
  obtain ⟨e, -⟩ := (hOp h hh).isInvertible_fderiv hu₀
  have hUE : IsUniformEmbedding e.toEquiv := e.isUniformEmbedding
  have hcompY : CompleteSpace (Y_h h) :=
    (completeSpace_congr hUE).2 ‹CompleteSpace (Z_h h)›
  exact ⟨(completeSpace_coe_iff_isComplete.1 hcompY).isClosed, hZh, hOp h hh⟩

end DiscreteImplicitStateFamily

section DiscreteImplicitRegularity

variable {U Y Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Discrete implicit function `C¹` regularity**: if `V_U` is open and
`IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h` holds, then for every `h > 0` the discrete
state solution map `S_h h : U → Y_h h` is `C¹` on `V_U`. -/
theorem contDiffOn_of_isDiscreteImplicitStateFamily {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    (hV : IsOpen V_U) (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h)
    {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 1 (S_h h) V_U := by
  have : CompleteSpace (Y_h h) := (hFam.isClosed_state hh).completeSpace_coe
  exact contDiffOn_of_isImplicitStateOperator hV (hFam.isImplicitStateOperator hh)

/-- **Ambient `C¹` regularity of the discretized state map**: if `V_U` is open and
`IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h` holds, then for every `h > 0` the ambient-space
composition `u ↦ (Y_h h).subtypeL (S_h h u)` is `C¹` on `V_U`. -/
theorem contDiffOn_subtype_comp_of_isDiscreteImplicitStateFamily {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    (hV : IsOpen V_U) (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h)
    {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 1 (fun u ↦ (Y_h h).subtypeL (S_h h u)) V_U :=
  (Y_h h).subtypeL.contDiff.comp_contDiffOn
    (contDiffOn_of_isDiscreteImplicitStateFamily hV hFam hh)

/-- Discrete implicit sensitivity equation for `S_h h` at `u ∈ V_U` and `h > 0`. -/
theorem fderiv_comp_of_isDiscreteImplicitStateFamily {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    (hV : IsOpen V_U) (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h)
    {h : ℝ} (hh : 0 < h) {u : U} (hu : u ∈ V_U) (du : U) :
    (fderiv ℝ (fun y_h ↦ E_h h (y_h, u)) (S_h h u)) (fderiv ℝ (S_h h) u du) +
      fderiv ℝ (fun w ↦ E_h h (S_h h u, w)) u du = 0 := by
  have : CompleteSpace (Y_h h) := (hFam.isClosed_state hh).completeSpace_coe
  exact fderiv_comp_of_isImplicitStateOperator hV (hFam.isImplicitStateOperator hh) hu du

/-- `C¹` regularity of the discretized reduced objective `u ↦ J ((Y_h h).subtypeL (S_h h u), u)` on
`V_U` for `h > 0`. -/
theorem contDiffOn_reduced_of_isDiscreteImplicitStateFamily {V_U : Set U}
    {Y_h : ℝ → Submodule ℝ Y} {Z_h : ℝ → Submodule ℝ Z}
    {E_h : (h : ℝ) → Y_h h × U → Z_h h} {S_h : (h : ℝ) → U → Y_h h}
    {J : Y × U → ℝ} (hJ : ContDiff ℝ 1 J) (hV : IsOpen V_U)
    (hFam : IsDiscreteImplicitStateFamily V_U Y_h Z_h E_h S_h) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 1 (fun u ↦ J ((Y_h h).subtypeL (S_h h u), u)) V_U :=
  hJ.comp_contDiffOn
    ((contDiffOn_subtype_comp_of_isDiscreteImplicitStateFamily hV hFam hh).prodMk contDiffOn_id)

end DiscreteImplicitRegularity

/-! ### Galerkin dual restriction and coercive linear variational instantiations -/

section GalerkinDualOperator

variable {U Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The canonical Galerkin dual restriction `E_h(y_h, u) = ι_{Y_h, Y}^* E(ι_{Y_h, Y} y_h, u)` of a
dual-valued state operator `E : Y × U → StrongDual ℝ Y` onto a subspace `Y_h : Submodule ℝ Y`. -/
def galerkinDualOperator (Y_h : Submodule ℝ Y) (E : Y × U → StrongDual ℝ Y)
    (p : Y_h × U) : StrongDual ℝ Y_h :=
  (E (Y_h.subtypeL p.1, p.2)).comp Y_h.subtypeL

/-- Definitional unfolding of `galerkinDualOperator`. -/
theorem galerkinDualOperator_def (Y_h : Submodule ℝ Y) (E : Y × U → StrongDual ℝ Y)
    (p : Y_h × U) :
    galerkinDualOperator Y_h E p = (E (Y_h.subtypeL p.1, p.2)).comp Y_h.subtypeL := by
  rfl

@[simp, grind =]
theorem galerkinDualOperator_apply (Y_h : Submodule ℝ Y) (E : Y × U → StrongDual ℝ Y)
    (p : Y_h × U) (v_h : Y_h) :
    galerkinDualOperator Y_h E p v_h = E (p.1, p.2) v_h := by
  rfl

/-- Variational root characterization: `galerkinDualOperator Y_h E p = 0` if and only if
`E (p.1, p.2) v_h = 0` for all test vectors `v_h : Y_h`. -/
theorem galerkinDualOperator_eq_zero_iff (Y_h : Submodule ℝ Y) (E : Y × U → StrongDual ℝ Y)
    (p : Y_h × U) :
    galerkinDualOperator Y_h E p = 0 ↔ ∀ v_h : Y_h, E (p.1, p.2) v_h = 0 := by
  simp [ContinuousLinearMap.ext_iff]

end GalerkinDualOperator

section GalerkinDualContDiff

variable {U Y : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `E : Y × U → StrongDual ℝ Y` is `C^n`, then its Galerkin dual restriction
`galerkinDualOperator Y_h E : Y_h × U → StrongDual ℝ Y_h` is also `C^n`. -/
theorem contDiff_galerkinDualOperator {n : ℕ∞ω} (Y_h : Submodule ℝ Y)
    {E : Y × U → StrongDual ℝ Y} (hE : ContDiff ℝ n E) :
    ContDiff ℝ n (galerkinDualOperator Y_h E) := by
  let embedPair : Y_h × U →L[ℝ] Y × U := Y_h.subtypeL.prodMap (.id ℝ U)
  exact (hE.comp embedPair.contDiff).clm_comp contDiff_const

end GalerkinDualContDiff

section LinearVariationalOperator

variable {U Y Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Linear state-equation operator `E (y, u) = A y - B u` associated with a continuous linear
equivalence `A : Y ≃L[ℝ] Z` and a continuous linear control-to-residual operator `B : U →L[ℝ] Z`.
-/
def linearVariationalOperator (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (p : Y × U) : Z :=
  A p.1 - B p.2

/-- Definitional unfolding of `linearVariationalOperator`. -/
theorem linearVariationalOperator_def (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) :
    linearVariationalOperator A B = fun p ↦ A p.1 - B p.2 := by
  rfl

@[simp, grind =]
theorem linearVariationalOperator_apply (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (p : Y × U) :
    linearVariationalOperator A B p = A p.1 - B p.2 := by
  rfl

/-- `linearVariationalOperator A B` is `C^n` for every smoothness order `n : ℕ∞ω`. -/
theorem contDiff_linearVariationalOperator {n : ℕ∞ω} (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) :
    ContDiff ℝ n (linearVariationalOperator A B) :=
  ((A : Y →L[ℝ] Z).comp (.fst ℝ Y U) - B.comp (.snd ℝ Y U)).contDiff

/-- Every linear variational operator `(y, u) ↦ A y - B u` with `A : Y ≃L[ℝ] Z` and `B : U →L[ℝ] Z`
satisfies `IsImplicitStateOperator` on any control set `V_U : Set U` with explicit linear solution
operator `u ↦ A.symm (B u)`. -/
theorem isImplicitStateOperator_linearVariationalOperator (V_U : Set U)
    (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) :
    IsImplicitStateOperator V_U (linearVariationalOperator A B) (fun u ↦ A.symm (B u)) := by
  refine ⟨contDiff_linearVariationalOperator A B, ?_, ?_⟩
  · intro u _ y
    rw [linearVariationalOperator_apply, sub_eq_zero, ContinuousLinearEquiv.eq_symm_apply]
  · intro u _
    have hfd : fderiv ℝ (fun y ↦ linearVariationalOperator A B (y, u)) (A.symm (B u)) =
        (A : Y →L[ℝ] Z) :=
      ((A : Y →L[ℝ] Z).hasFDerivAt.sub_const (B u)).fderiv
    rw [hfd]
    exact ContinuousLinearMap.isInvertible_equiv

end LinearVariationalOperator

section CoerciveSubspace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restricting a coercive continuous bilinear form `a : Y →L[ℝ] Y →L[ℝ] ℝ` to a subspace `Y_h`
preserves coercivity. -/
theorem isCoercive_bilinearComp_subtypeL {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a)
    (Y_h : Submodule ℝ Y) :
    IsCoercive (a.bilinearComp Y_h.subtypeL Y_h.subtypeL) := by
  obtain ⟨α, hα, hcoer⟩ := ha
  refine ⟨α, hα, fun w ↦ ?_⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    Submodule.norm_coe] using hcoer w.1

end CoerciveSubspace

section CoerciveHilbertInstantiation

variable {U Y : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Lax–Milgram operator equivalence `Y ≃L[ℝ] StrongDual ℝ Y` induced by a coercive continuous
bilinear form `a : Y →L[ℝ] Y →L[ℝ] ℝ`, sending `y` to the functional `v ↦ a y v` with inverse
`ha.solutionOfFunctional`. -/
def coerciveDualEquiv {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) :
    Y ≃L[ℝ] StrongDual ℝ Y :=
  ha.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv

/-- Definitional unfolding of `coerciveDualEquiv`. -/
theorem coerciveDualEquiv_def {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) :
    coerciveDualEquiv ha =
      ha.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
theorem coerciveDualEquiv_apply {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (y v : Y) :
    coerciveDualEquiv ha y v = a y v := by
  rw [coerciveDualEquiv_def, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply,
    ha.continuousLinearEquivOfBilin_apply]

@[simp, grind =]
theorem coerciveDualEquiv_symm_apply {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a)
    (ℓ : StrongDual ℝ Y) :
    (coerciveDualEquiv ha).symm ℓ = ha.solutionOfFunctional ℓ := by
  refine ha.eq_solutionOfFunctional fun v ↦ ?_
  rw [← coerciveDualEquiv_apply ha, ContinuousLinearEquiv.apply_symm_apply]

/-- **Lax–Milgram continuous PDE state operator**: for a coercive bilinear form `a` on a real
Hilbert space `Y` and a bounded linear control-to-dual map `B : U →L[ℝ] StrongDual ℝ Y`, the
variational operator `linearVariationalOperator (coerciveDualEquiv ha) B` satisfies
`IsImplicitStateOperator` on `V_U` with solution map `u ↦ ha.solutionOfFunctional (B u)`. -/
theorem isImplicitStateOperator_coerciveDualEquiv (V_U : Set U)
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ Y) :
    IsImplicitStateOperator V_U (linearVariationalOperator (coerciveDualEquiv ha) B)
      (fun u ↦ ha.solutionOfFunctional (B u)) := by
  convert isImplicitStateOperator_linearVariationalOperator V_U (coerciveDualEquiv ha) B
    using 2 with u
  exact (coerciveDualEquiv_symm_apply ha (B u)).symm

omit [CompleteSpace Y] in
/-- Discrete Lax–Milgram state solution operator `U →L[ℝ] Y_h` on a complete subspace `Y_h ≤ Y`
for a coercive bilinear form `a : Y →L[ℝ] Y →L[ℝ] ℝ` and a bounded linear control-to-dual operator
`B : U →L[ℝ] StrongDual ℝ Y`, sending each control `u : U` to the unique `y_h : Y_h` solving
`a y_h w = B u w` for all `w ∈ Y_h`. -/
def galerkinStateSolution (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ Y) :
    U →L[ℝ] Y_h :=
  (isCoercive_bilinearComp_subtypeL ha Y_h).solutionOfFunctional.comp
    (B.bilinearComp (.id ℝ U) Y_h.subtypeL)

omit [CompleteSpace Y] in
/-- Definitional unfolding of `galerkinStateSolution`. -/
theorem galerkinStateSolution_def (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ Y) (u : U) :
    galerkinStateSolution Y_h ha B u =
      (isCoercive_bilinearComp_subtypeL ha Y_h).solutionOfFunctional
        ((B.bilinearComp (.id ℝ U) Y_h.subtypeL) u) := by
  rfl

omit [CompleteSpace Y] in
@[simp, grind =]
theorem apply_galerkinStateSolution_eq (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ Y)
    (u : U) {w : Y} (hw : w ∈ Y_h) :
    a (galerkinStateSolution Y_h ha B u) w = B u w := by
  have h := (isCoercive_bilinearComp_subtypeL ha Y_h).apply_solutionOfFunctional_eq
    ((B.bilinearComp (.id ℝ U) Y_h.subtypeL) u) ⟨w, hw⟩
  simpa only [galerkinStateSolution_def, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply, Submodule.subtypeL_apply] using h

/-- **Galerkin Lax–Milgram discrete PDE state operator**: on any complete subspace `Y_h` of a real
Hilbert space `Y`, the Galerkin dual restriction
`galerkinDualOperator Y_h (linearVariationalOperator (coerciveDualEquiv ha) B)` satisfies
`IsImplicitStateOperator` on `V_U` with solution map `galerkinStateSolution Y_h ha B`. -/
theorem isImplicitStateOperator_galerkinDualOperator (V_U : Set U)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ Y) :
    IsImplicitStateOperator V_U
      (galerkinDualOperator Y_h (linearVariationalOperator (coerciveDualEquiv ha) B))
      (galerkinStateSolution Y_h ha B) := by
  have hEq :
      galerkinDualOperator Y_h (linearVariationalOperator (coerciveDualEquiv ha) B) =
        linearVariationalOperator (coerciveDualEquiv (isCoercive_bilinearComp_subtypeL ha Y_h))
          (B.bilinearComp (.id ℝ U) Y_h.subtypeL) := by
    ext p v_h
    simp
  rw [hEq]
  convert isImplicitStateOperator_linearVariationalOperator V_U
    (coerciveDualEquiv (isCoercive_bilinearComp_subtypeL ha Y_h))
    (B.bilinearComp (.id ℝ U) Y_h.subtypeL) using 2 with u
  rw [coerciveDualEquiv_symm_apply, galerkinStateSolution_def]

/-- Closed-subspace form of `isImplicitStateOperator_galerkinDualOperator`: for any closed subspace
`Y_h : Submodule ℝ Y`, there exists a discrete state map `S_h : U → Y_h` solving the Galerkin
variational equation `a (S_h u) w = B u w` (`w ∈ Y_h`) such that
`galerkinDualOperator Y_h (linearVariationalOperator (coerciveDualEquiv ha) B)` satisfies
`IsImplicitStateOperator` with `S_h` and `u ↦ Y_h.subtypeL (S_h u)` is smooth (`ContDiff ℝ ∞`). -/
theorem exists_isImplicitStateOperator_galerkinDualOperator_of_isClosed (V_U : Set U)
    {Y_h : Submodule ℝ Y} (hClosed : IsClosed (Y_h : Set Y))
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ Y) :
    ∃ S_h : U → Y_h,
      IsImplicitStateOperator V_U
        (galerkinDualOperator Y_h (linearVariationalOperator (coerciveDualEquiv ha) B)) S_h ∧
      ContDiff ℝ ∞ (fun u ↦ Y_h.subtypeL (S_h u)) ∧
      ∀ (u : U) {w : Y}, w ∈ Y_h → a (S_h u) w = B u w := by
  have : CompleteSpace Y_h := hClosed.completeSpace_coe
  refine ⟨galerkinStateSolution Y_h ha B,
    isImplicitStateOperator_galerkinDualOperator V_U Y_h ha B,
    (Y_h.subtypeL.comp (galerkinStateSolution Y_h ha B)).contDiff,
    fun u _ hw ↦ apply_galerkinStateSolution_eq Y_h ha B u hw⟩

end CoerciveHilbertInstantiation

end Papers.arxiv_2402_15948

end
