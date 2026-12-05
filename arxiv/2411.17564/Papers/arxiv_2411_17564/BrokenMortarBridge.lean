module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MaximumAngle
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexW2Inf
public import Papers.arxiv_2411_17564.MortarLimit
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Broken Sobolev Bridge, Nodal Interpolant `Π_h u`, and Interface Seminorms on Mortar Meshes

This module formalizes the global Lipschitz lift, broken nodal `P^1` interpolant `Π_h u ∈ V_h^Γ`,
interface gradient trace `mortarInterfaceGrad`, and broken `H^1`, broken `H^2`, and interface
`W^{1,∞}`/`W^{2,∞}` seminorms needed for Appendix B of `arXiv:2411.17564v2` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2411.17564».mortarW1InfExt`, `mortarLipschitzRep`, `brokenNodalInterp`,
  `mortarErrorJumpParam`, `mortarErrorJumpAtNode`, `cellW2Inf`, `mortarInterfaceGrad`.
* `Papers.«arxiv-2411.17564».brokenH1ErrorSq`, `brokenH1Error`, `h2BrokenBulkSq`, `h2BrokenBulk`,
  `w1InfGamma`, `tangSecondDerivInfGamma`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`):
  Appendix B (`apx:zero_tfem`, Lemma 11, Theorem 12).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

section BrokenInterpolantAndSeminorms

variable (M : MortarInterfaceMesh)
  (u : TauCeti.Wkp volume M.openDomain ∞ 2)
  (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
  (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)

/-- Zero-extended `W^{1,∞}(ℝ^2)` lift of `u ∈ W^{2,∞}(Ω)` agreeing a.e. on `M.Ω` with `u₀`. -/
def mortarW1InfExt : TauCeti.W1p (volume : Measure Euc[2]) (⊤ : Opens Euc[2]) ∞ :=
  let u₁ := TauCeti.Wkp.firstOrder 1 u
  let topSet : Set Euc[2] := ((⊤ : Opens Euc[2]) : Set Euc[2])
  let valTop := TauCeti.extendByZeroLpₗᵢ ℝ volume M.isOpen.measurableSet.nullMeasurableSet
    (Set.subset_univ M.Ω) (TauCeti.W1p.value u₁)
  let gradTop := TauCeti.extendByZeroLpₗᵢ ℝ volume M.isOpen.measurableSet.nullMeasurableSet
    (Set.subset_univ M.Ω) (TauCeti.W1p.gradient u₁)
  TauCeti.W1p.mk valTop gradTop <| by
    have hval_ae : (TauCeti.W1p.value u₁ : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω]
        TauCeti.W1p.value u₀.1 := by simpa [u₁, TauCeti.Wkp.value_firstOrder] using hu
    have hgrad_ae : (TauCeti.W1p.gradient u₁ : Euc[2] → Euc[2]) =ᵐ[volume.restrict M.Ω]
        TauCeti.W1p.gradient u₀.1 :=
      (((TauCeti.W1p.hasWeakFDerivOn u₁).congr_ae hval_ae).ae_eq
        (TauCeti.W1p.hasWeakFDerivOn u₀.1)).mono fun _ hx ↦
          (InnerProductSpace.toDual ℝ Euc[2]).injective hx
    have hind := TauCeti.W1p0.hasWeakFDerivOn_indicator (le_top : M.openDomain ≤ ⊤) u₀
    have hval_top : (M.Ω.indicator (TauCeti.W1p.value u₀.1 : Euc[2] → ℝ))
        =ᵐ[(volume : Measure Euc[2]).restrict topSet] valTop := by
      filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq
          M.isOpen.measurableSet).mp hval_ae.symm),
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ M.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ M.Ω) (TauCeti.W1p.value u₁)] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hgrad_top : (fun x ↦ innerSL ℝ
        (M.Ω.indicator (TauCeti.W1p.gradient u₀.1 : Euc[2] → Euc[2]) x))
        =ᵐ[(volume : Measure Euc[2]).restrict topSet] fun x ↦ innerSL ℝ (gradTop x) := by
      filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq
          M.isOpen.measurableSet).mp hgrad_ae.symm),
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ M.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ M.Ω) (TauCeti.W1p.gradient u₁)] with x hx1 hx2
      congr 1; exact hx1.trans hx2.symm
    exact (hind.congr_ae hval_top).congr_ae_deriv hgrad_top

theorem norm_gradient_mortarW1InfExt :
    ‖TauCeti.W1p.gradient (mortarW1InfExt M u u₀ hu)‖ =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ := by
  rw [mortarW1InfExt, TauCeti.W1p.gradient_mk]; exact LinearIsometry.norm_map _ _

/-- Global Lipschitz representative on `ℝ^2` of `u ∈ W^{2,∞}(Ω) ∩ H^1_0(Ω)`, vanishing outside
`M.Ω`. -/
def mortarLipschitzRep : Euc[2] → ℝ :=
  TauCeti.MeasureTheory.preciseRepresentative volume
    (TauCeti.W1p.value (mortarW1InfExt M u u₀ hu))

theorem mortarLipschitzRep_def :
    mortarLipschitzRep M u u₀ hu =
      TauCeti.MeasureTheory.preciseRepresentative volume
        (TauCeti.W1p.value (mortarW1InfExt M u u₀ hu)) := rfl

theorem lipschitzWith_mortarLipschitzRep :
    LipschitzWith ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖₊
      (mortarLipschitzRep M u u₀ hu) := by
  have hnn : ‖TauCeti.W1p.gradient (mortarW1InfExt M u u₀ hu)‖₊ =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖₊ :=
    Subtype.ext (norm_gradient_mortarW1InfExt M u u₀ hu)
  rw [mortarLipschitzRep_def, ← hnn]
  exact TauCeti.W1p.lipschitzWith_preciseRepresentative (mortarW1InfExt M u u₀ hu)

theorem continuous_mortarLipschitzRep : Continuous (mortarLipschitzRep M u u₀ hu) :=
  (lipschitzWith_mortarLipschitzRep M u u₀ hu).continuous

theorem mortarLipschitzRep_ae_eq :
    (mortarLipschitzRep M u u₀ hu =ᵐ[volume.restrict M.Ω] TauCeti.Wkp.value 2 u) ∧
      (mortarLipschitzRep M u u₀ hu =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1) := by
  have hprec := TauCeti.W1p.ae_eq_preciseRepresentative (mortarW1InfExt M u u₀ hu)
  simp only [Opens.coe_top, Measure.restrict_univ] at hprec
  have hmk : TauCeti.W1p.value (mortarW1InfExt M u u₀ hu) =
      TauCeti.extendByZeroLpₗᵢ ℝ volume M.isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ M.Ω) (TauCeti.Wkp.value 2 u) := by
    simp [mortarW1InfExt, TauCeti.W1p.value_mk]
  have h1 : mortarLipschitzRep M u u₀ hu =ᵐ[volume.restrict M.Ω] TauCeti.Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae hprec.symm,
      TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ M.isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ M.Ω) (TauCeti.Wkp.value 2 u)] with y hy1 hy2
    exact hy1.trans (by rw [hmk]; exact hy2)
  exact ⟨h1, h1.trans hu⟩

theorem mortarLipschitzRep_eq_zero_of_notMem {x : Euc[2]} (hx : x ∉ M.Ω) :
    mortarLipschitzRep M u u₀ hu x = 0 := by
  let g := mortarLipschitzRep M u u₀ hu
  have hprec := TauCeti.W1p.ae_eq_preciseRepresentative (mortarW1InfExt M u u₀ hu)
  simp only [Opens.coe_top, Measure.restrict_univ] at hprec
  have hoff := (ae_restrict_iff' MeasurableSet.univ).mp <|
    TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ M.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ M.Ω) (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u))
  have hae_compl : ∀ᵐ y ∂volume, y ∉ M.Ω → g y = 0 := by
    filter_upwards [hprec, hoff] with y hy1 hy2 hyΩ
    dsimp only [g, mortarLipschitzRep]
    rw [← hy1, mortarW1InfExt, TauCeti.W1p.value_mk]; exact hy2 (mem_univ y) hyΩ
  let U : Set Euc[2] := interior (M.Ωᶜ)
  have hae_U : EqOn g 0 U := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (hae_compl.mono fun _ hy hyU ↦ hy (interior_subset hyU))) isOpen_interior
    (continuous_mortarLipschitzRep M u u₀ hu).continuousOn continuousOn_const
  have hcl_eq : closure U = M.Ωᶜ := by
    dsimp only [U]; rw [interior_compl, closure_compl, M.interior_closure]
  exact closure_minimal hae_U
    (isClosed_singleton.preimage (continuous_mortarLipschitzRep M u u₀ hu)) (hcl_eq.symm ▸ hx)

theorem mortarLipschitzRep_eq_zero_on_frontier (x : Euc[2]) (hx : x ∈ frontier M.Ω) :
    mortarLipschitzRep M u u₀ hu x = 0 :=
  mortarLipschitzRep_eq_zero_of_notMem M u u₀ hu ((M.isOpen.frontier_eq ▸ hx).2)

/-- Every continuous function on `ℝ^2` has zero jump across `n_Γ` at every point `x`. -/
theorem interfaceJumpFun_eq_zero_of_continuous {g : Euc[2] → ℝ} (hg : Continuous g)
    (n_Γ x : Euc[2]) : interfaceJumpFun n_Γ g x = 0 := by
  have hc : Continuous (fun t : ℝ ↦ g (x + t • n_Γ)) :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : Tendsto (fun t : ℝ ↦ g (x + t • n_Γ)) (𝓝 (0 : ℝ)) (𝓝 (g (x + (0 : ℝ) • n_Γ))) :=
    (hc.continuousAt (x := (0 : ℝ))).tendsto
  rw [zero_smul, add_zero] at h0
  have hp : HasOneSidedLimitPlus n_Γ g x (g x) := h0.mono_left nhdsWithin_le_nhds
  have hm : HasOneSidedLimitMinus n_Γ g x (g x) := h0.mono_left nhdsWithin_le_nhds
  rw [interfaceJumpFun_def, hm.oneSidedLimitMinus_eq, hp.oneSidedLimitPlus_eq, sub_self]

/-- Broken nodal `P^1` Lagrange interpolant `Π_h u ∈ BrokenMortarP1Space M`. -/
def brokenNodalInterp : BrokenMortarP1Space M where
  minus := ⟨globalLagrangeP1FE M.hmesh_minus (mortarLipschitzRep M u u₀ hu),
    globalLagrangeP1FE_mem_zeroOnExtFacets M.hmesh_minus M.extFacets_minus_subset_frontier
      (mortarLipschitzRep_eq_zero_on_frontier M u u₀ hu)⟩
  plus := ⟨globalLagrangeP1FE M.hmesh_plus (mortarLipschitzRep M u u₀ hu),
    globalLagrangeP1FE_mem_zeroOnExtFacets M.hmesh_plus M.extFacets_plus_subset_frontier
      (mortarLipschitzRep_eq_zero_on_frontier M u u₀ hu)⟩

@[simp] theorem brokenNodalInterp_minus_coe :
    ((brokenNodalInterp M u u₀ hu).minus :
      FiniteElement.ConformingScalarFE M.hmesh_minus.toConformingMesh 1) =
      globalLagrangeP1FE M.hmesh_minus (mortarLipschitzRep M u u₀ hu) := rfl

@[simp] theorem brokenNodalInterp_plus_coe :
    ((brokenNodalInterp M u u₀ hu).plus :
      FiniteElement.ConformingScalarFE M.hmesh_plus.toConformingMesh 1) =
      globalLagrangeP1FE M.hmesh_plus (mortarLipschitzRep M u u₀ hu) := rfl

/-- Parameterized jump `[u - v_h](s)` of the error `u - v_h` across `Γ`. -/
def mortarErrorJumpParam (v_h : BrokenMortarP1Space M) (s : ℝ) : ℝ :=
  (mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - v_h.traceMinus s) -
    (mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - v_h.tracePlus s)

theorem mortarErrorJumpParam_def (v_h : BrokenMortarP1Space M) (s : ℝ) :
    mortarErrorJumpParam M u u₀ hu v_h s =
      (mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - v_h.traceMinus s) -
        (mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - v_h.tracePlus s) := rfl

@[simp] theorem mortarErrorJumpParam_eq_neg_jumpParam (v_h : BrokenMortarP1Space M) (s : ℝ) :
    mortarErrorJumpParam M u u₀ hu v_h s = -v_h.jumpParam s := by
  rw [mortarErrorJumpParam_def, BrokenMortarP1Space.jumpParam_def]; ring

/-- Nodal jump `[u - v_h]_{x_i}` of the error `u - v_h` at interface node `x_i`. -/
def mortarErrorJumpAtNode (v_h : BrokenMortarP1Space M) (i : Fin (M.N + 2)) : ℝ :=
  (mortarLipschitzRep M u u₀ hu (M.node i) - v_h.minus.1 (M.node i)) -
    (mortarLipschitzRep M u u₀ hu (M.node i) - v_h.plus.1 (M.node i))

theorem mortarErrorJumpAtNode_def (v_h : BrokenMortarP1Space M) (i : Fin (M.N + 2)) :
    mortarErrorJumpAtNode M u u₀ hu v_h i =
      (mortarLipschitzRep M u u₀ hu (M.node i) - v_h.minus.1 (M.node i)) -
        (mortarLipschitzRep M u u₀ hu (M.node i) - v_h.plus.1 (M.node i)) := rfl

@[simp] theorem mortarErrorJumpAtNode_eq_neg_jumpAtNode (v_h : BrokenMortarP1Space M)
    (i : Fin (M.N + 2)) : mortarErrorJumpAtNode M u u₀ hu v_h i = -v_h.jumpAtNode i := by
  rw [mortarErrorJumpAtNode_def, BrokenMortarP1Space.jumpAtNode_def]; ring

/-- Restriction of `u ∈ W^{2,∞}(M.openDomain)` to `simplexOpenInterior T`. -/
def cellW2Inf {M : MortarInterfaceMesh} {T : MeshSimplex[2]} (hT : interior T.closedInterior ⊆ M.Ω)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2) :
    TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) ∞ 2 :=
  TauCeti.Wkp.restrictL (hU := hT) 2 u

theorem cellW2Inf_def {M : MortarInterfaceMesh} {T : MeshSimplex[2]}
    (hT : interior T.closedInterior ⊆ M.Ω) (u : TauCeti.Wkp volume M.openDomain ∞ 2) :
    cellW2Inf hT u = TauCeti.Wkp.restrictL (hU := hT) 2 u := rfl

theorem w2InfRep_cellW2Inf_eq_on_closedInterior {T : MeshSimplex[2]}
    (hT : interior T.closedInterior ⊆ M.Ω) :
    Set.EqOn (FiniteElement.w2InfRep T (cellW2Inf hT u)) (mortarLipschitzRep M u u₀ hu)
      T.closedInterior := by
  refine FiniteElement.w2InfRep_eq_on_closedInterior_of_continuousOn T (cellW2Inf hT u)
    (continuous_mortarLipschitzRep M u u₀ hu).continuousOn ?_
  filter_upwards [TauCeti.Wkp.value_restrictL_ae (hU := hT) 2 u,
    ae_restrict_of_ae_restrict_of_subset hT (mortarLipschitzRep_ae_eq M u u₀ hu).1] with _ hx1 hx2
  exact hx1.trans hx2.symm

theorem cellW2Inf_gradient_ae_eq {M : MortarInterfaceMesh} {T : MeshSimplex[2]}
    (hT : interior T.closedInterior ⊆ M.Ω) (w : TauCeti.Wkp volume M.openDomain ∞ 2) :
    (FiniteElement.w2InfGradRep T (cellW2Inf hT w) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict (interior T.closedInterior)]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) := by
  have h2 : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (cellW2Inf hT w)) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict (interior T.closedInterior)]
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) := by
    rw [TauCeti.Wkp.gradient_firstOrder_one, TauCeti.Wkp.gradient_firstOrder_one]
    rw [cellW2Inf_def, TauCeti.Wkp.lowerOrder_restrictL (hU := hT) 1 w]
    exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hU := hT) 0 (TauCeti.Wkp.lowerOrder 1 w)
  exact (FiniteElement.w2InfGradRep_ae_eq T (cellW2Inf hT w)).symm.trans h2

private lemma exists_simplex_mem_interior_subset_Ω {M : MortarInterfaceMesh} {p : Euc[2]}
    (hpΩ : p ∈ M.Ω) :
    ∃ S : MeshSimplex[2], S.closedInterior ⊆ M.Ω ∧ p ∈ interior S.closedInterior := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp M.isOpen p hpΩ
  let e0 : Euc[2] := EuclideanSpace.single 0 1
  let e1 : Euc[2] := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he10 : ⟪e1, e0⟫ = 0 := by simp [e0, e1, PiLp.inner_apply]
  let S := bandCapTriangle he1 he0 he10 (p - (r / 4) • e0 - (r / 4) • e1)
    (by positivity : 0 < r / 2) (1 / 2) 1 one_ne_zero (by positivity : 0 < 3 * r / 4)
  refine ⟨S, Subset.trans ?_ hr_sub, ?_⟩
  · rw [← S.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_ball p r)
    rintro _ ⟨i, rfl⟩; rw [Metric.mem_ball, dist_eq_norm]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · dsimp only [S]; rw [bandCapTriangle_points_zero,
        show p - (r / 4) • e0 - (r / 4) • e1 - p = (-1 * (r / 4)) • e0 - (r / 4) • e1 by module]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, he0, he1, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg (by linarith), abs_of_pos (by positivity)]; linarith
    · dsimp only [S]; rw [bandCapTriangle_points_one,
        show p - (r / 4) • e0 - (r / 4) • e1 + (r / 2) • e0 - p =
          (r / 4) • e0 - (r / 4) • e1 by module]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, he0, he1, Real.norm_of_nonneg (by positivity)]; linarith
    · dsimp only [S]; rw [bandCapTriangle_points_two,
        show p - (r / 4) • e0 - (r / 4) • e1 + (1 / 2 * (r / 2)) • e0 +
          (1 * (3 * r / 4)) • e1 - p = (r / 2) • e1 by module,
        norm_smul, he1, Real.norm_of_nonneg (by positivity)]; linarith
  · let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w]
    have hp_comb : Finset.univ.affineCombination ℝ S.points w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      dsimp only [w, S]
      rw [bandCapTriangle_points_zero, bandCapTriangle_points_one, bandCapTriangle_points_two]
      module
    let U_pos : Set Euc[2] := ⋂ i : Fin 3, {y | 0 < FiniteElement.barycentricCoord S i y}
    refine mem_interior.mpr ⟨U_pos, fun y hy ↦
      (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg S y).mpr fun i ↦
        (mem_iInter.mp hy i).le,
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
        (FiniteElement.barycentricCoord S i).continuous_of_finiteDimensional,
      mem_iInter.mpr fun i ↦ by
        change 0 < FiniteElement.barycentricCoord S i p
        rw [← hp_comb, Finset.univ.map_affineCombination _ _ hw_sum,
          Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
        simp [w, FiniteElement.barycentricCoord_apply_vertex]⟩

/-- Cell-independence of `w2InfGradRep` at `p ∈ T₁.closedInterior ∩ T₂.closedInterior ∩ M.Ω`. -/
theorem w2InfGradRep_cellW2Inf_eq_of_mem_Ω {T₁ T₂ : MeshSimplex[2]}
    (h₁ : interior T₁.closedInterior ⊆ M.Ω) (h₂ : interior T₂.closedInterior ⊆ M.Ω)
    {p : Euc[2]} (hp₁ : p ∈ T₁.closedInterior) (hp₂ : p ∈ T₂.closedInterior) (hpΩ : p ∈ M.Ω) :
    FiniteElement.w2InfGradRep T₁ (cellW2Inf h₁ u) p =
      FiniteElement.w2InfGradRep T₂ (cellW2Inf h₂ u) p := by
  obtain ⟨S, hS_sub, hp_intS⟩ := exists_simplex_mem_interior_subset_Ω hpΩ
  have hS_int : interior S.closedInterior ⊆ M.Ω := interior_subset.trans hS_sub
  have heq_S : ∀ {T : MeshSimplex[2]} (hT : interior T.closedInterior ⊆ M.Ω),
      p ∈ T.closedInterior →
      FiniteElement.w2InfGradRep T (cellW2Inf hT u) p =
        FiniteElement.w2InfGradRep S (cellW2Inf hS_int u) p := fun {T} hT hpT ↦ by
    let V : Set Euc[2] := interior T.closedInterior ∩ interior S.closedInterior
    have heq_V : Set.EqOn (FiniteElement.w2InfGradRep T (cellW2Inf hT u))
        (FiniteElement.w2InfGradRep S (cellW2Inf hS_int u)) V := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_interior.inter isOpen_interior)
        ((FiniteElement.continuousOn_w2InfGradRep T _).mono
          (inter_subset_left.trans interior_subset))
        ((FiniteElement.continuousOn_w2InfGradRep S _).mono
          (inter_subset_right.trans interior_subset))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
          (cellW2Inf_gradient_ae_eq hT u),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (cellW2Inf_gradient_ae_eq hS_int u)] with _ hy1 hy2
      exact hy1.trans hy2.symm
    have hp_clV : p ∈ closure V := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ_S⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_intS
      have hclT : p ∈ closure (interior T.closedInterior) :=
        (FiniteElement.closure_interior_closedInterior T).symm ▸ hpT
      obtain ⟨y, hyT, hy_dist⟩ := Metric.mem_closure_iff.mp hclT (min ε δ) (lt_min hε hδ_pos)
      exact ⟨y, ⟨hyT, hδ_S (by
          rw [Metric.mem_ball, dist_comm]; exact hy_dist.trans_le (min_le_right ε δ))⟩,
        hy_dist.trans_le (min_le_left ε δ)⟩
    obtain ⟨seq, hseq_V, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hp_clV
    exact tendsto_nhds_unique
      (((FiniteElement.continuousOn_w2InfGradRep T _ p hpT).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall fun n ↦
          interior_subset (hseq_V n).1⟩))
      ((((FiniteElement.continuousOn_w2InfGradRep S _ p (interior_subset hp_intS)).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall fun n ↦
          interior_subset (hseq_V n).2⟩)).congr'
        (Filter.Eventually.of_forall fun n ↦ (heq_V (hseq_V n)).symm))
  exact (heq_S h₁ hp₁).trans (heq_S h₂ hp₂).symm

private lemma point_mem_Ω_of_Ioo {M : MortarInterfaceMesh} {s : ℝ}
    (hs0 : 0 < s) (hsL : s < M.L) : M.x₀ + s • M.t_Γ ∈ M.Ω := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  apply M.openSegment_subset; rw [openSegment_eq_image']
  refine ⟨s * M.L⁻¹, ⟨mul_pos hs0 (inv_pos.mpr hL), (mul_inv_lt_iff₀ hL).mpr (by simpa using hsL)⟩,
    ?_⟩
  rw [M.t_Γ_def, smul_smul, mul_comm]

/-- Canonical continuous Euclidean gradient trace `(∇u)(x₀ + s t_Γ)` along `Γ` (`s ∈ [0, L]`). -/
def mortarInterfaceGrad (s : ℝ) : Euc[2] :=
  let _ : Decidable (∃ k : Fin (M.N + 1),
    s ∈ Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ)) := Classical.dec _
  if hs : ∃ k : Fin (M.N + 1), s ∈ Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) then
    let hcell := (M.subsegment_subset_closedInterior_cells hs.choose).1
    FiniteElement.w2InfGradRep hcell.choose
      (cellW2Inf ((M.hmesh_minus.interior_subset hcell.choose_spec.1).trans M.Ω_minus_subset) u)
      (M.x₀ + s • M.t_Γ)
  else 0

theorem mortarInterfaceGrad_eq_on_subsegment (k : Fin (M.N + 1)) {s : ℝ}
    (hs : s ∈ Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ)) :
    let hcell := (M.subsegment_subset_closedInterior_cells k).1
    mortarInterfaceGrad M u s =
      FiniteElement.w2InfGradRep hcell.choose
        (cellW2Inf ((M.hmesh_minus.interior_subset hcell.choose_spec.1).trans M.Ω_minus_subset) u)
        (M.x₀ + s • M.t_Γ) := by
  intro hcell
  have hex : ∃ j : Fin (M.N + 1), s ∈ Set.Icc (M.nodeParam j.castSucc) (M.nodeParam j.succ) :=
    ⟨k, hs⟩
  dsimp only [mortarInterfaceGrad]; simp only [hex, ↓reduceDIte]
  let j := hex.choose
  have hj := hex.choose_spec
  obtain ⟨_, ha0_k, hbL_k, hsub_k⟩ := mortar_node_subsegment_mem_closedInterior M k
  obtain ⟨_, _, _, hsub_j⟩ := mortar_node_subsegment_mem_closedInterior M j
  have hs0 : 0 ≤ s := ha0_k.trans hs.1
  have hsL : s ≤ M.L := hs.2.trans hbL_k
  have hh2 : 0 < M.h / 2 := half_pos M.h_pos
  let evalCell (idx : Fin (M.N + 1)) (r : ℝ) : Euc[2] :=
    let hc := (M.subsegment_subset_closedInterior_cells idx).1
    FiniteElement.w2InfGradRep hc.choose
      (cellW2Inf ((M.hmesh_minus.interior_subset hc.choose_spec.1).trans M.Ω_minus_subset) u)
      (M.x₀ + r • M.t_Γ)
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hzero : ∀ idx : Fin (M.N + 1),
        0 ∈ Set.Icc (M.nodeParam idx.castSucc) (M.nodeParam idx.succ) → idx = 0 := by
      intro idx hidx; ext; by_contra hne
      have hpos : 0 < M.nodeParam idx.castSucc :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hne) hh2
      linarith [hidx.1]
    exact congrArg (fun idx ↦ evalCell idx 0) ((hzero j hj).trans (hzero k hs).symm)
  · rcases eq_or_lt_of_le hsL with rfl | hs_ltL
    · have hlast : ∀ idx : Fin (M.N + 1),
          M.L ∈ Set.Icc (M.nodeParam idx.castSucc) (M.nodeParam idx.succ) →
          idx = Fin.last M.N := by
        intro idx hidx; ext; by_contra hne
        have hlt_r : M.nodeParam idx.succ < M.L := by
          rw [M.nodeParam_def, Fin.val_succ, M.L_def, M.L_eq]
          exact mul_lt_mul_of_pos_right
            (by exact_mod_cast Nat.succ_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ idx.2) hne)) hh2
        linarith [hidx.2]
      exact congrArg (fun idx ↦ evalCell idx M.L) ((hlast j hj).trans (hlast k hs).symm)
    · exact w2InfGradRep_cellW2Inf_eq_of_mem_Ω M u _ _ (hsub_j s hj) (hsub_k s hs)
        (point_mem_Ω_of_Ioo hs_pos hs_ltL)

/-- Continuity of `mortarInterfaceGrad M u` on `[0, L]`. -/
theorem continuousOn_mortarInterfaceGrad :
    ContinuousOn (mortarInterfaceGrad M u) (Set.Icc 0 M.L) := by
  have hcov : Set.Icc 0 M.L =
      ⋃ k ∈ (Finset.univ : Finset (Fin (M.N + 1))),
        Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) := by
    rw [mortar_iUnion_node_subsegments M]; simp
  rw [hcov]
  have hbi : ∀ (S : Finset (Fin (M.N + 1))),
      ContinuousOn (mortarInterfaceGrad M u)
        (⋃ k ∈ S, Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ)) := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S _ ih =>
      rw [Finset.set_biUnion_insert]
      refine ContinuousOn.union_of_isClosed ?_ ih isClosed_Icc
        (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc)
      obtain ⟨_, _, _, hsub⟩ := mortar_node_subsegment_mem_closedInterior M k
      let hcell := (M.subsegment_subset_closedInterior_cells k).1
      exact ((FiniteElement.continuousOn_w2InfGradRep hcell.choose _).comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hsub).congr
        fun s hs ↦ mortarInterfaceGrad_eq_on_subsegment M u k hs
  exact hbi Finset.univ

/-- Agreement of `mortarInterfaceGrad M u` with `w2InfGradRep T` along any nondegenerate
subinterval `[a, b] ⊆ [0, L]` (`a < b`) mapped into `T.closedInterior`. -/
theorem mortarInterfaceGrad_eq_w2InfGradRep_on_Icc {T : MeshSimplex[2]}
    (hT : interior T.closedInterior ⊆ M.Ω) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ M.L)
    (hsub : ∀ s ∈ Set.Icc a b, M.x₀ + s • M.t_Γ ∈ T.closedInterior) :
    ∀ s ∈ Set.Icc a b,
      mortarInterfaceGrad M u s =
        FiniteElement.w2InfGradRep T (cellW2Inf hT u) (M.x₀ + s • M.t_Γ) := by
  have heq_Ioo : Set.EqOn (mortarInterfaceGrad M u)
      (fun s ↦ FiniteElement.w2InfGradRep T (cellW2Inf hT u) (M.x₀ + s • M.t_Γ))
      (Set.Ioo a b) := fun s hs ↦ by
    have hs_in : s ∈ ⋃ k : Fin (M.N + 1),
        Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) :=
      (mortar_iUnion_node_subsegments M).subset
        (show s ∈ Set.Icc 0 M.L from ⟨ha0.trans hs.1.le, hs.2.le.trans hbL⟩)
    rcases mem_iUnion.mp hs_in with ⟨k, hk⟩
    rw [mortarInterfaceGrad_eq_on_subsegment M u k hk]
    exact w2InfGradRep_cellW2Inf_eq_of_mem_Ω M u _ hT
      ((mortar_node_subsegment_mem_closedInterior M k).2.2.2 s hk) (hsub s ⟨hs.1.le, hs.2.le⟩)
      (point_mem_Ω_of_Ioo (lt_of_le_of_lt ha0 hs.1) (lt_of_lt_of_le hs.2 hbL))
  exact heq_Ioo.of_subset_closure
    ((continuousOn_mortarInterfaceGrad M u).mono (Icc_subset_Icc ha0 hbL))
    ((FiniteElement.continuousOn_w2InfGradRep T _).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hsub)
    Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset

/-- Squared broken `H^1(Ω \ Γ)` error seminorm `|u - v_h|_{H^1(Ω \ Γ)}^2`. -/
def brokenH1ErrorSq (v_h : BrokenMortarP1Space M) : ℝ :=
  (∫ x in M.Ω_minus,
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.minus.1.grad x‖ ^ 2) +
  ∫ x in M.Ω_plus,
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.plus.1.grad x‖ ^ 2

theorem brokenH1ErrorSq_def (v_h : BrokenMortarP1Space M) :
    brokenH1ErrorSq M u v_h =
      (∫ x in M.Ω_minus,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.minus.1.grad x‖ ^ 2) +
      ∫ x in M.Ω_plus,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - v_h.plus.1.grad x‖ ^ 2 := rfl

theorem brokenH1ErrorSq_nonneg (v_h : BrokenMortarP1Space M) : 0 ≤ brokenH1ErrorSq M u v_h :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Broken `H^1(Ω \ Γ)` error seminorm `|u - v_h|_{H^1(Ω \ Γ)}`. -/
def brokenH1Error (v_h : BrokenMortarP1Space M) : ℝ := Real.sqrt (brokenH1ErrorSq M u v_h)

theorem brokenH1Error_def (v_h : BrokenMortarP1Space M) :
    brokenH1Error M u v_h = Real.sqrt (brokenH1ErrorSq M u v_h) := rfl

theorem brokenH1Error_nonneg (v_h : BrokenMortarP1Space M) : 0 ≤ brokenH1Error M u v_h :=
  Real.sqrt_nonneg _

@[simp] theorem brokenH1Error_sq (v_h : BrokenMortarP1Space M) :
    brokenH1Error M u v_h ^ 2 = brokenH1ErrorSq M u v_h :=
  Real.sq_sqrt (brokenH1ErrorSq_nonneg M u v_h)

/-- Squared broken `H^2(Ω \ Γ)` seminorm `|u|_{H^2(Ω \ Γ)}^2`. -/
def h2BrokenBulkSq : ℝ :=
  (∫ x in M.Ω_minus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2) +
    ∫ x in M.Ω_plus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2

theorem h2BrokenBulkSq_def :
    h2BrokenBulkSq M u =
      (∫ x in M.Ω_minus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2) +
        ∫ x in M.Ω_plus, ‖TauCeti.Wkp.iteratedGradient 1 u x‖ ^ 2 := rfl

theorem h2BrokenBulkSq_nonneg : 0 ≤ h2BrokenBulkSq M u :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Broken `H^2(Ω \ Γ)` seminorm `|u|_{H^2(Ω \ Γ)}`. -/
def h2BrokenBulk : ℝ := Real.sqrt (h2BrokenBulkSq M u)

theorem h2BrokenBulk_def : h2BrokenBulk M u = Real.sqrt (h2BrokenBulkSq M u) := rfl

theorem h2BrokenBulk_nonneg : 0 ≤ h2BrokenBulk M u := Real.sqrt_nonneg _

@[simp] theorem h2BrokenBulk_sq : h2BrokenBulk M u ^ 2 = h2BrokenBulkSq M u :=
  Real.sq_sqrt (h2BrokenBulkSq_nonneg M u)

/-- Interface `W^{1,∞}(Γ)` / `‖∇u‖_{L^∞(Γ)}` gradient supremum seminorm. -/
def w1InfGamma : ℝ := sSup ((fun s ↦ ‖mortarInterfaceGrad M u s‖) '' Set.Icc 0 M.L)

theorem w1InfGamma_def :
    w1InfGamma M u = sSup ((fun s ↦ ‖mortarInterfaceGrad M u s‖) '' Set.Icc 0 M.L) := rfl

theorem norm_mortarInterfaceGrad_le_w1InfGamma {s : ℝ} (hs : s ∈ Set.Icc 0 M.L) :
    ‖mortarInterfaceGrad M u s‖ ≤ w1InfGamma M u :=
  le_csSup (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn (continuousOn_mortarInterfaceGrad M u))).bddAbove
    ⟨s, hs, rfl⟩

theorem w1InfGamma_nonneg : 0 ≤ w1InfGamma M u :=
  (norm_nonneg _).trans
    (norm_mortarInterfaceGrad_le_w1InfGamma M u ⟨le_rfl, (M.L_def ▸ M.L_pos).le⟩)

/-- Tangential second-derivative `L^∞(Γ)` seminorm `‖∇_t^2 u‖_{L^∞(Γ)}`. -/
def tangSecondDerivInfGamma : ℝ :=
  sSup {q : ℝ | ∃ s₁ ∈ Set.Icc 0 M.L, ∃ s₂ ∈ Set.Icc 0 M.L, s₁ < s₂ ∧
    q = |⟪mortarInterfaceGrad M u s₂, M.t_Γ⟫ -
          ⟪mortarInterfaceGrad M u s₁, M.t_Γ⟫| / (s₂ - s₁)}

theorem tangSecondDerivInfGamma_def :
    tangSecondDerivInfGamma M u =
      sSup {q : ℝ | ∃ s₁ ∈ Set.Icc 0 M.L, ∃ s₂ ∈ Set.Icc 0 M.L, s₁ < s₂ ∧
        q = |⟪mortarInterfaceGrad M u s₂, M.t_Γ⟫ -
              ⟪mortarInterfaceGrad M u s₁, M.t_Γ⟫| / (s₂ - s₁)} := rfl

private lemma abs_tangGrad_sub_le_norm_iteratedGradient {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 M.L) (hs₂ : s₂ ∈ Set.Icc 0 M.L) (hle : s₁ ≤ s₂) :
    |⟪mortarInterfaceGrad M u s₂, M.t_Γ⟫ - ⟪mortarInterfaceGrad M u s₁, M.t_Γ⟫| ≤
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ * (s₂ - s₁) := by
  let g : ℝ → ℝ := fun s ↦ ⟪mortarInterfaceGrad M u s, M.t_Γ⟫
  let K_norm : ℝ := ‖TauCeti.Wkp.iteratedGradient 1 u‖
  have hcell_lip : ∀ (k : Fin (M.N + 1)) {a b : ℝ},
      M.nodeParam k.castSucc ≤ a → a ≤ b → b ≤ M.nodeParam k.succ →
      |g b - g a| ≤ K_norm * (b - a) := fun k {a b} ha hab hb ↦ by
    obtain ⟨_, _, _, hsub⟩ := mortar_node_subsegment_mem_closedInterior M k
    let hcell := (M.subsegment_subset_closedInterior_cells k).1
    have hT_int : interior hcell.choose.closedInterior ⊆ M.Ω :=
      (M.hmesh_minus.interior_subset hcell.choose_spec.1).trans M.Ω_minus_subset
    have ha_in : a ∈ Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) := ⟨ha, hab.trans hb⟩
    have hb_in : b ∈ Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) := ⟨ha.trans hab, hb⟩
    dsimp only [g]
    rw [mortarInterfaceGrad_eq_on_subsegment M u k ha_in,
      mortarInterfaceGrad_eq_on_subsegment M u k hb_in]
    have hlip := (FiniteElement.lipschitzOnWith_inner_w2InfGradRep hcell.choose
      (cellW2Inf hT_int u) M.t_Γ).dist_le_mul
      (M.x₀ + b • M.t_Γ) (hsub b hb_in) (M.x₀ + a • M.t_Γ) (hsub a ha_in)
    rw [Real.dist_eq, dist_eq_norm,
      show (M.x₀ + b • M.t_Γ) - (M.x₀ + a • M.t_Γ) = (b - a) • M.t_Γ by module,
      norm_smul, M.norm_t_Γ, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hlip
    have hnorm_le : ‖TauCeti.Wkp.iteratedGradient 1 (cellW2Inf hT_int u)‖ ≤ K_norm := by
      refine MeasureTheory.Lp.norm_top_le_of_ae_bound (norm_nonneg _) ?_
      have hres : (TauCeti.Wkp.iteratedGradient 1 (cellW2Inf hT_int u) :
          Euc[2] → TauCeti.IteratedGradient Euc[2] 1) =ᵐ[
          volume.restrict (FiniteElement.simplexOpenInterior hcell.choose : Set Euc[2])]
          TauCeti.Wkp.iteratedGradient 1 u := by
        rw [cellW2Inf_def]; exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hU := hT_int) 1 u
      filter_upwards [hres, ae_restrict_of_ae_restrict_of_subset hT_int
          (MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.Wkp.iteratedGradient 1 u))]
        with x hx1 hx2
      rwa [hx1]
    refine hlip.trans ?_
    rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, M.norm_t_Γ, mul_one]
    exact mul_le_mul_of_nonneg_right hnorm_le (sub_nonneg.mpr hab)
  let c (j : Fin (M.N + 2)) : ℝ := max s₁ (min s₂ (M.nodeParam j))
  have hc0 : c 0 = s₁ := by
    dsimp only [c]; rw [M.nodeParam_zero, min_eq_right hs₂.1, max_eq_left hs₁.1]
  have hclast : c (Fin.last (M.N + 1)) = s₂ := by
    dsimp only [c]; rw [M.nodeParam_last, min_eq_left hs₂.2, max_eq_right hle]
  have hc_mono (k : Fin (M.N + 1)) : c k.castSucc ≤ c k.succ :=
    max_le_max_left s₁
      (min_le_min_left s₂ (mortar_node_subsegment_mem_closedInterior M k).1.le)
  have hstep (k : Fin (M.N + 1)) :
      |g (c k.succ) - g (c k.castSucc)| ≤ K_norm * (c k.succ - c k.castSucc) := by
    by_cases heq_c : c k.castSucc = c k.succ
    · simp [heq_c]
    · have hlt_c : c k.castSucc < c k.succ := lt_of_le_of_ne (hc_mono k) heq_c
      have h1 : M.nodeParam k.castSucc ≤ c k.castSucc := by
        by_contra hlt1; push Not at hlt1
        have hcs : c k.castSucc = s₂ := by
          dsimp only [c] at hlt1 ⊢
          have hm : min s₂ (M.nodeParam k.castSucc) = s₂ := by
            by_contra hne
            have hmin := min_eq_right_iff.mp
              (min_choice s₂ (M.nodeParam k.castSucc) |>.resolve_left hne)
            rw [min_eq_right hmin] at hlt1; linarith [le_max_right s₁ (M.nodeParam k.castSucc)]
          rw [hm, max_eq_right hle]
        linarith [show c k.succ ≤ s₂ from max_le hle (min_le_left _ _)]
      have h2 : c k.succ ≤ M.nodeParam k.succ := by
        by_contra hgt2; push Not at hgt2
        have hsu : c k.succ = s₁ :=
          max_choice s₁ (min s₂ (M.nodeParam k.succ)) |>.resolve_right fun hmr ↦ by
            change max s₁ (min s₂ (M.nodeParam k.succ)) > M.nodeParam k.succ at hgt2
            rw [hmr] at hgt2; linarith [min_le_right s₂ (M.nodeParam k.succ)]
        linarith [show s₁ ≤ c k.castSucc from le_max_left s₁ (min s₂ (M.nodeParam k.castSucc))]
      exact hcell_lip k h1 (hc_mono k) h2
  have htel (f : Fin (M.N + 2) → ℝ) :
      ∑ k : Fin (M.N + 1), (f k.succ - f k.castSucc) = f (Fin.last (M.N + 1)) - f 0 := by
    let f' : ℕ → ℝ := fun k ↦ f ⟨min k (M.N + 1), by omega⟩
    have hr := Finset.sum_range_sub f' (M.N + 1)
    have hsum_eq : (∑ k : Fin (M.N + 1), (f k.succ - f k.castSucc)) =
        ∑ k ∈ Finset.range (M.N + 1), (f' (k + 1) - f' k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f' (k + 1) - f' k) (M.N + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : min ((k : ℕ) + 1) (M.N + 1) = (k : ℕ) + 1 :=
        Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)
      have hk0 : min (k : ℕ) (M.N + 1) = (k : ℕ) := Nat.min_eq_left k.isLt.le
      dsimp only [f']
      simp_rw [hk1, hk0]
      rfl
    rw [hsum_eq, hr]
    simp [f', Fin.last]
  calc |g s₂ - g s₁|
      = |g (c (Fin.last (M.N + 1))) - g (c 0)| := by rw [hclast, hc0]
    _ = |∑ k : Fin (M.N + 1), (g (c k.succ) - g (c k.castSucc))| := by rw [← htel (fun j ↦ g (c j))]
    _ ≤ ∑ k : Fin (M.N + 1), |g (c k.succ) - g (c k.castSucc)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (M.N + 1), K_norm * (c k.succ - c k.castSucc) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = K_norm * ∑ k : Fin (M.N + 1), (c k.succ - c k.castSucc) := (Finset.mul_sum _ _ _).symm
    _ = K_norm * (s₂ - s₁) := by rw [htel c, hclast, hc0]

theorem tangSecondDerivInfGamma_le_norm_iteratedGradient :
    tangSecondDerivInfGamma M u ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  rw [tangSecondDerivInfGamma_def]
  refine csSup_le ⟨|⟪mortarInterfaceGrad M u M.L, M.t_Γ⟫ -
      ⟪mortarInterfaceGrad M u 0, M.t_Γ⟫| / (M.L - 0),
    0, ⟨le_rfl, hL.le⟩, M.L, ⟨hL.le, le_rfl⟩, hL, rfl⟩ ?_
  rintro q ⟨s₁, hs₁, s₂, hs₂, hlt, rfl⟩
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    (abs_tangGrad_sub_le_norm_iteratedGradient M u hs₁ hs₂ hlt.le)

theorem abs_tangGrad_sub_le_tangSecondDerivInfGamma {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 M.L) (hs₂ : s₂ ∈ Set.Icc 0 M.L) :
    |⟪mortarInterfaceGrad M u s₂, M.t_Γ⟫ - ⟪mortarInterfaceGrad M u s₁, M.t_Γ⟫| ≤
      tangSecondDerivInfGamma M u * |s₂ - s₁| := by
  have hbdd : BddAbove {q : ℝ | ∃ a ∈ Set.Icc 0 M.L, ∃ b ∈ Set.Icc 0 M.L, a < b ∧
      q = |⟪mortarInterfaceGrad M u b, M.t_Γ⟫ -
            ⟪mortarInterfaceGrad M u a, M.t_Γ⟫| / (b - a)} :=
    ⟨‖TauCeti.Wkp.iteratedGradient 1 u‖, fun q ⟨a, ha, b, hb, hlt, hq⟩ ↦ hq ▸
      (div_le_iff₀ (sub_pos.mpr hlt)).mpr
        (abs_tangGrad_sub_le_norm_iteratedGradient M u ha hb hlt.le)⟩
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt), ← div_le_iff₀ (sub_pos.mpr hlt), tangSecondDerivInfGamma_def]
    exact le_csSup hbdd ⟨s₁, hs₁, s₂, hs₂, hlt, rfl⟩
  · simp
  · rw [abs_sub_comm ⟪mortarInterfaceGrad M u s₂, M.t_Γ⟫, abs_sub_comm s₂ s₁,
      abs_of_pos (sub_pos.mpr hgt), ← div_le_iff₀ (sub_pos.mpr hgt), tangSecondDerivInfGamma_def]
    exact le_csSup hbdd ⟨s₂, hs₂, s₁, hs₁, hgt, rfl⟩

theorem tangSecondDerivInfGamma_nonneg : 0 ≤ tangSecondDerivInfGamma M u := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  have h := abs_tangGrad_sub_le_tangSecondDerivInfGamma M u ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩
  rw [sub_zero, abs_of_pos hL] at h
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hL

end BrokenInterpolantAndSeminorms

end Papers.arxiv_2411_17564

end
