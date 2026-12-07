module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v4), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.UnitIntervalConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# End-to-End 1D P₁ Boundary Cut-Off, ReLU Hat Realization, and Discrete Minimizers

Concrete 1D instantiation on `unitIntervalOpen = (0, 1)` of the analytical ingredients for
joint non-vacuity of Theorem 2.1 in Section 2.2 of
`DeepRitz_FE.tex` (`arXiv:2409.08362v4`):

- Full non-homogeneous `P_1` space `unitIntervalFullLagrangeFE N` (`\tilde{\S}_h`), exact
  pointwise and `W^{1,2}` boundary decomposition relative to `unitIntervalLagrangeFE N` (`\S_h`),
  exact boundary-hat `L^2` gradient norm `h^{-1/2}`, and explicit boundary cut-off inverse bounds.
- Exact realization of 1D piecewise linear hat functions and finite element spaces inside
  2-layer ReLU `annFunctionFamily`, together with hidden-width monotonicity.
- Quantitative `W^{1,\infty}([0, 1])`, `L^\infty([0, 1])`, homogeneous boundary, and `H^1(0, 1)`
  approximation of smooth test functions `φ : 𝓓(unitIntervalOpen, ℝ)` by ReLU networks.
- Unconditional existence of global discrete minimizers `IsFEDeepRitzMinimizer` over unclipped
  ReLU neural network spaces, together with the exact weak solution `u(x) = \sin(\pi x_0)` for
  `f(x) = \pi^2 \sin(\pi x_0)`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

/-! ### 1. Full 1D P₁ Space and Boundary Cut-Off Inverse Estimate -/

section FullLagrangeBoundaryCutoff

private noncomputable def euclid1MeasEquiv' : Vec1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private def coord0CLM : Vec1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma lipschitzWith_coord0 : LipschitzWith (1 : ℝ≥0) (fun x : Vec1 ↦ x 0) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa using PiLp.norm_apply_le (x - y) (0 : Fin 1)

private lemma norm_toLp_fin1 (c : ℝ) : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : Vec1)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]

private lemma norm_gradient_w1pOfLipschitzOn_eq_setIntegral_Ioo {K K' : ℝ≥0} {φ φ' : ℝ → ℝ}
    {u : Vec1 → ℝ} (huEq : ∀ x, u x = φ (x 0)) (hφLip : LipschitzWith K φ)
    (hφ'Meas : Measurable φ') {M : ℝ} (hφ'Bdd : ∀ t, |φ' t| ≤ M) (S : Finset ℝ)
    (hDeriv : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S → HasDerivAt φ (φ' t) t)
    (huLipOn : LipschitzOnWith K' u (closure (unitIntervalOpen : Set Vec1))) :
    ‖TauCeti.W1p.gradient (w1pOfLipschitzOn isBounded_unitIntervalOpen huLipOn)‖ ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1, (φ' t) ^ 2 := by
  have huFn : u = fun x : Vec1 ↦ φ (x 0) := funext huEq
  subst huFn
  let gVec : Vec1 → Vec1 := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ φ' (x 0))
  have huLip : LipschitzWith (K * 1) (fun x : Vec1 ↦ φ (x 0)) := hφLip.comp lipschitzWith_coord0
  have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
  have hmemU : MemLp (fun x : Vec1 ↦ φ (x 0)) 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (huLip.continuous.continuousOn (s := closure (unitIntervalOpen : Set Vec1)))
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 2
  have hgMeas : Measurable gVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun _ ↦ hφ'Meas.comp coord0CLM.measurable)
  have hmemG : MemLp gVec 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    MemLp.of_bound hgMeas.aestronglyMeasurable M <|
      Filter.Eventually.of_forall fun x ↦ (norm_toLp_fin1 (φ' (x 0))).trans_le (hφ'Bdd (x 0))
  have hmp : MeasurePreserving euclid1MeasEquiv' volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hnull : (volume : Measure Vec1) {x : Vec1 | x 0 ∈ (S : Set ℝ)} = 0 := by
    change volume (euclid1MeasEquiv' ⁻¹' (S : Set ℝ)) = 0
    rw [hmp.measure_preimage S.finite_toSet.measurableSet.nullMeasurableSet]
    exact S.finite_toSet.countable.measure_zero volume
  have hae : ∀ᵐ x : Vec1 ∂volume, x ∈ unitIntervalOpen →
      HasFDerivAt (fun y : Vec1 ↦ φ (y 0)) (innerSL ℝ (gVec x)) x := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hxNotS hxOpen
    refine ((hDeriv (x 0) hxOpen hxNotS).comp_hasFDerivAt x coord0CLM.hasFDerivAt).congr_fderiv ?_
    ext w; change φ' (x 0) * w 0 = ⟪gVec x, w⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [gVec, mul_comm]
  have hweak := _root_.LocallyLipschitzOn.hasWeakFDerivOn
    (huLip.locallyLipschitz.locallyLipschitzOn (s := (unitIntervalOpen : Set Vec1))) hae
  let wModel : TauCeti.W1p volume unitIntervalOpen 2 :=
    TauCeti.W1p.mk (hmemU.toLp _) (hmemG.toLp gVec) <|
      ((hweak.congr_ae hmemU.coeFn_toLp.symm).congr_ae_deriv
        (hmemG.coeFn_toLp.mono fun x hx ↦ by ext w; simp [hx]))
  have hwEq : w1pOfLipschitzOn isBounded_unitIntervalOpen huLipOn = wModel := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen huLipOn,
      show (TauCeti.W1p.value wModel : Vec1 → ℝ)
          =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] (fun x ↦ φ (x 0)) by
        dsimp only [wModel]; rw [TauCeti.W1p.value_mk]; exact hmemU.coeFn_toLp] with x hx1 hx2
    exact hx1.trans hx2.symm
  rw [hwEq]; dsimp only [wModel]
  rw [TauCeti.W1p.gradient_mk, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hmemG.toLp gVec)]
  have hIntEq : (∫ x in (unitIntervalOpen : Set Vec1), ‖(hmemG.toLp gVec) x‖ ^ 2) =
      ∫ x in (unitIntervalOpen : Set Vec1), (φ' (x 0)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hmemG.coeFn_toLp] with x hx; rw [hx, norm_toLp_fin1, sq_abs]
  rw [hIntEq, setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (φ' t) ^ 2),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Full non-homogeneous uniform-mesh 1D `P_1` Lagrange finite element space `\tilde{\S}_h(0, 1)`
with `N + 2` nodes (`0 = x_0 < x_1 < \dots < x_{N+1} = 1`, step `h = 1 / (N + 1)`). -/
noncomputable def unitIntervalFullLagrangeFE (N : ℕ) : LagrangeFESpace 1 (N + 2) where
  dofNode j := WithLp.toLp 2 (fun _ ↦ Real.uniformMeshNode 0 1 (N + 1) j.1)
  basis j x := Real.hatBasisFun 0 1 (N + 1) j.1 (x 0)

/-- Nodal coordinates of `unitIntervalFullLagrangeFE N`. -/
@[simp] theorem unitIntervalFullLagrangeFE_dofNode (N : ℕ) (j : Fin (N + 2)) :
    (unitIntervalFullLagrangeFE N).dofNode j =
      WithLp.toLp 2 (fun _ ↦ Real.uniformMeshNode 0 1 (N + 1) j.1) := by rfl

/-- Basis evaluation of `unitIntervalFullLagrangeFE N`. -/
@[simp] theorem unitIntervalFullLagrangeFE_basis (N : ℕ) (j : Fin (N + 2))
    (x : EuclideanSpace ℝ (Fin 1)) :
    (unitIntervalFullLagrangeFE N).basis j x = Real.hatBasisFun 0 1 (N + 1) j.1 (x 0) := by rfl

/-- `unitIntervalFullLagrangeFE N` satisfies the Kronecker-delta nodal property. -/
theorem isKronecker_unitIntervalFullLagrangeFE (N : ℕ) :
    (unitIntervalFullLagrangeFE N).IsKronecker := by
  rw [LagrangeFESpace.isKronecker_iff]; intro i j; dsimp only [unitIntervalFullLagrangeFE]
  rw [Real.hatBasisFun_node zero_lt_one (Nat.succ_pos N)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h), hij]

/-- Every basis function of `unitIntervalFullLagrangeFE N` is Lipschitz on `closure (0, 1)`. -/
theorem hasLipschitzBasisOn_unitIntervalFullLagrangeFE (N : ℕ) :
    (unitIntervalFullLagrangeFE N).HasLipschitzBasisOn
      (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) := fun j ↦
  ⟨_, ((lipschitzWith_hatBasisFun zero_lt_one (Nat.succ_pos N) j.1).comp
    lipschitzWith_coord0).lipschitzOnWith⟩

/-- Exact pointwise decomposition of `I_{\tilde{\S}_h} g - I_{\S_h} g` into the two boundary hat
contributions at `x = 0` and `x = 1`. -/
theorem interp_unitIntervalFullLagrangeFE_sub (N : ℕ)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (unitIntervalFullLagrangeFE N).interp g x - (unitIntervalLagrangeFE N).interp g x =
      g 0 * Real.hatBasisFun 0 1 (N + 1) 0 (x 0) +
        g (WithLp.toLp 2 fun _ ↦ 1) * Real.hatBasisFun 0 1 (N + 1) (N + 1) (x 0) := by
  have h0 : (unitIntervalFullLagrangeFE N).dofNode 0 = 0 := by
    ext k; simp [Real.uniformMeshNode_zero]
  have hL : (unitIntervalFullLagrangeFE N).dofNode (Fin.last (N + 1)) =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    rw [unitIntervalFullLagrangeFE_dofNode, Fin.val_last,
      Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)]
  rw [LagrangeFESpace.interp_def, LagrangeFESpace.interp_def, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, Fin.succ_last, h0, hL]
  have hint : (∑ i : Fin N, g ((unitIntervalFullLagrangeFE N).dofNode i.castSucc.succ) *
        (unitIntervalFullLagrangeFE N).basis i.castSucc.succ x) =
      ∑ i : Fin N, g ((unitIntervalLagrangeFE N).dofNode i) *
        (unitIntervalLagrangeFE N).basis i x :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [unitIntervalFullLagrangeFE_dofNode, unitIntervalLagrangeFE_dofNode,
        unitIntervalFullLagrangeFE_basis, unitIntervalLagrangeFE_basis]; rfl
  rw [hint, unitIntervalFullLagrangeFE_basis, unitIntervalFullLagrangeFE_basis, Fin.val_zero,
    Fin.val_last]; ring

/-- Exact `W^{1,2}(0, 1)` decomposition of `I_{\tilde{\S}_h} g - I_{\S_h} g` into the two boundary
hat basis elements. -/
theorem interpW1p_unitIntervalFullLagrangeFE_sub (N : ℕ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g -
      (unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE N) g =
      g 0 • (unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) 0 +
        g (WithLp.toLp 2 fun _ ↦ 1) • (unitIntervalFullLagrangeFE N).basisW1p
          isBounded_unitIntervalOpen (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N)
          (Fin.last (N + 1)) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  let hLF := hasLipschitzBasisOn_unitIntervalFullLagrangeFE N
  let hLH := hasLipschitzBasisOn_unitIntervalLagrangeFE N
  let b0 := (unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen hLF 0
  let bL := (unitIntervalFullLagrangeFE N).basisW1p
    isBounded_unitIntervalOpen hLF (Fin.last (N + 1))
  let vF := TauCeti.W1p.value
    ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen hLF g)
  let vH := TauCeti.W1p.value
    ((unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen hLH g)
  have hLHS : TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
        hLF g - (unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen hLH g) =
      vF - vH := by
    dsimp only [vF, vH]
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have hRHS : TauCeti.W1p.value (g 0 • b0 + g (WithLp.toLp 2 fun _ ↦ 1) • bL) =
      g 0 • TauCeti.W1p.value b0 + g (WithLp.toLp 2 fun _ ↦ 1) • TauCeti.W1p.value bL := by
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply]
  rw [hLHS, hRHS]
  filter_upwards [Lp.coeFn_sub vF vH,
    Lp.coeFn_add (g 0 • TauCeti.W1p.value b0) (g (WithLp.toLp 2 fun _ ↦ 1) • TauCeti.W1p.value bL),
    Lp.coeFn_smul (g 0) (TauCeti.W1p.value b0),
    Lp.coeFn_smul (g (WithLp.toLp 2 fun _ ↦ 1)) (TauCeti.W1p.value bL),
    (unitIntervalFullLagrangeFE N).value_interpW1p_ae isBounded_unitIntervalOpen hLF g,
    (unitIntervalLagrangeFE N).value_interpW1p_ae isBounded_unitIntervalOpen hLH g,
    LagrangeFESpace.basisW1p_def isBounded_unitIntervalOpen (unitIntervalFullLagrangeFE N) hLF 0 ▸
      value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen (hLF 0).choose_spec,
    LagrangeFESpace.basisW1p_def isBounded_unitIntervalOpen (unitIntervalFullLagrangeFE N) hLF
      (Fin.last (N + 1)) ▸ value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen
      (hLF (Fin.last (N + 1))).choose_spec] with x hsub hadd hsm0 hsmL hiF hiH hb0 hbL
  rw [hsub, Pi.sub_apply, hiF, hiH, interp_unitIntervalFullLagrangeFE_sub, hadd, Pi.add_apply,
    hsm0, hsmL, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hb0, hbL,
    unitIntervalFullLagrangeFE_basis, unitIntervalFullLagrangeFE_basis, Fin.val_zero, Fin.val_last]

private lemma norm_value_boundaryHat_le (N : ℕ) (b : Fin (N + 2)) {a c : ℝ}
    (hlen : c - a = 1 / ((N : ℝ) + 1))
    (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Icc a c → Real.hatBasisFun 0 1 (N + 1) b.1 t = 0) :
    ‖TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)‖ ≤
      (1 / ((N : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  have hval_sq : ‖TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p
      isBounded_unitIntervalOpen (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)‖ ^ 2 ≤
      1 / ((N : ℝ) + 1) := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    have hEq : (∫ x in (unitIntervalOpen : Set Vec1),
          (TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b) x) ^ 2) =
        ∫ t in Ioo (0 : ℝ) 1, (Real.hatBasisFun 0 1 (N + 1) b.1 t) ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_unitIntervalOpen_eq_intervalIntegral
          (fun t ↦ (Real.hatBasisFun 0 1 (N + 1) b.1 t) ^ 2)]
      refine integral_congr_ae ?_; rw [LagrangeFESpace.basisW1p_def]
      filter_upwards [value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N b).choose_spec] with x hx
      rw [hx, unitIntervalFullLagrangeFE_basis]
    rw [hEq]
    have hInt1 : IntegrableOn (fun t ↦ (Real.hatBasisFun 0 1 (N + 1) b.1 t) ^ 2)
        (Ioo (0 : ℝ) 1) volume :=
      (ContinuousOn.integrableOn_compact (μ := volume) isCompact_Icc
        (((Real.continuous_hatBasisFun 0 1 (N + 1) b.1).pow 2).continuousOn)).mono_set
        Ioo_subset_Icc_self
    have hIntInd : IntegrableOn ((Icc a c).indicator (fun _ ↦ (1 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) 1)
        (hs := Real.volume_Ioo.symm ▸ ENNReal.ofReal_ne_top) (C := (1 : ℝ))).indicator
        measurableSet_Icc
    calc ∫ t in Ioo (0 : ℝ) 1, (Real.hatBasisFun 0 1 (N + 1) b.1 t) ^ 2
        ≤ ∫ t in Ioo (0 : ℝ) 1, (Icc a c).indicator (fun _ ↦ (1 : ℝ)) t := by
          refine setIntegral_mono_on hInt1 hIntInd measurableSet_Ioo fun t ht ↦ ?_
          by_cases hm : t ∈ Icc a c
          · rw [Set.indicator_of_mem hm]
            nlinarith [Real.hatBasisFun_nonneg 0 1 (N + 1) b.1 t,
              Real.hatBasisFun_le_one zero_le_one (N + 1) b.1 t]
          · rw [Set.indicator_of_notMem hm, hsupp t ht hm]; norm_num
      _ = (volume (Icc a c ∩ Ioo (0 : ℝ) 1)).toReal := by
          rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, inter_comm]
      _ ≤ (volume (Icc a c)).toReal :=
          ENNReal.toReal_mono (isCompact_Icc.measure_lt_top (μ := volume)).ne
            (measure_mono inter_subset_left)
      _ = 1 / ((N : ℝ) + 1) := by
          have hca : 0 ≤ c - a := by linarith [hlen, (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))]
          rw [Real.volume_Icc, ENNReal.toReal_ofReal hca, hlen]
  have hrt := Real.sqrt_le_sqrt hval_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow] at hrt

/-- `L^2(0, 1)` value norm bound for the left boundary hat function `j = 0`. -/
theorem norm_value_basisW1p_unitIntervalFullLagrangeFE_zero_le (N : ℕ) :
    ‖TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) 0)‖ ≤
      (1 / ((N : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hx1 : Real.uniformMeshNode 0 1 (N + 1) 1 = h := by
    rw [Real.uniformMeshNode_def, Real.uniformMeshStep_def]; simp [h]
  refine norm_value_boundaryHat_le N 0 (a := 0) (c := h) (sub_zero h) fun t ht hnot ↦
    Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) 0
      (hx1.trans_le (le_of_not_ge fun hle ↦ hnot ⟨ht.1.le, hle⟩))

/-- `L^2(0, 1)` value norm bound for the right boundary hat function `j = N + 1`. -/
theorem norm_value_basisW1p_unitIntervalFullLagrangeFE_last_le (N : ℕ) :
    ‖TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (Fin.last (N + 1)))‖ ≤
      (1 / ((N : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hxN : Real.uniformMeshNode 0 1 (N + 1) N = 1 - h := by
    have hsub := Real.uniformMeshNode_succ_sub 0 1 (N + 1) N
    rw [Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N), Real.uniformMeshStep_def] at hsub
    simp only [sub_zero, Nat.cast_add, Nat.cast_one] at hsub; linarith
  refine norm_value_boundaryHat_le N (Fin.last (N + 1)) (a := 1 - h) (c := 1) (by ring)
    fun t ht hnot ↦
      Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (Nat.succ_pos N)
        (by simpa [Fin.val_last, hxN] using le_of_not_ge fun hge ↦ hnot ⟨hge, ht.2.le⟩)

private lemma norm_gradient_boundaryHat_eq (N : ℕ) (b : Fin (N + 2)) {a c slope : ℝ}
    (hac : Ioo a c ⊆ Ioo (0 : ℝ) 1) (hlen : c - a = 1 / ((N : ℝ) + 1))
    (hslope : slope ^ 2 = (1 / ((N : ℝ) + 1)) ^ (-2 : ℤ)) (S : Finset ℝ)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S →
      HasDerivAt (Real.hatBasisFun 0 1 (N + 1) b.1) ((Ioo a c).indicator (fun _ ↦ slope) t) t) :
    ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)‖ =
      (1 / ((N : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hlen' : c - a = h := hlen
  have hslope' : slope ^ 2 = h ^ (-2 : ℤ) := hslope
  let φ' : ℝ → ℝ := (Ioo a c).indicator (fun _ ↦ slope)
  have hsq : ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p
      isBounded_unitIntervalOpen (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)‖ ^ 2 =
      h⁻¹ := by
    rw [LagrangeFESpace.basisW1p_def, norm_gradient_w1pOfLipschitzOn_eq_setIntegral_Ioo
      (fun x ↦ unitIntervalFullLagrangeFE_basis N b x)
      (lipschitzWith_hatBasisFun zero_lt_one (Nat.succ_pos N) b.1)
      (measurable_const.indicator measurableSet_Ioo) (M := |slope|)
      (fun t ↦ by by_cases ht : t ∈ Ioo a c <;> simp [ht]) S hderiv]
    have hfun : (fun t ↦ (φ' t) ^ 2) = (Ioo a c).indicator (fun _ ↦ slope ^ 2) := by
      ext t; dsimp only [φ']; by_cases ht : t ∈ Ioo a c <;> simp [ht]
    rw [hfun, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hac, setIntegral_const,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hh_pos, hlen']),
      smul_eq_mul, hlen', hslope', zpow_neg, zpow_two]
    field_simp [hh_pos.ne']
  have hrhs : (h ^ (-(1 / 2 : ℝ))) ^ 2 = h⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
    norm_num
    exact Real.rpow_neg_one h
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hh_pos.le _)).mp (hsq.trans hrhs.symm)

/-- Exact `L^2(0, 1)` gradient norm of the left boundary hat function `j = 0`:
`\|\nabla \Phi_0\|_{L^2(0, 1)} = h^{-1/2}`. -/
theorem norm_gradient_basisW1p_unitIntervalFullLagrangeFE_zero (N : ℕ) :
    ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) 0)‖ =
      (1 / ((N : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_step : Real.uniformMeshStep 0 1 (N + 1) = h := by
    rw [Real.uniformMeshStep_def]; simp [h]
  have hx1 : Real.uniformMeshNode 0 1 (N + 1) 1 = h := by
    rw [Real.uniformMeshNode_def, hh_step]; simp
  have hh_le : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hslope0 : (-(1 / h)) ^ 2 = (1 / ((N : ℝ) + 1)) ^ (-2 : ℤ) := by
    change (-(1 / h)) ^ 2 = h ^ (-2 : ℤ)
    rw [zpow_neg, zpow_two]; field_simp [hh_pos.ne']
  refine norm_gradient_boundaryHat_eq N 0 (a := 0) (c := h) (slope := -(1 / h))
    (fun t ht ↦ ⟨ht.1, ht.2.trans_le hh_le⟩) (sub_zero h) hslope0 {h} fun t ht hne ↦ ?_
  rcases lt_or_gt_of_ne (by simpa using hne : t ≠ h) with hlt | hgt
  · have htI : t ∈ Ioo 0 h := ⟨ht.1, hlt⟩
    rw [Set.indicator_of_mem htI]
    refine HasDerivAt.congr_of_eventuallyEq
      (by convert (hasDerivAt_const t (1 : ℝ)).sub
            ((hasDerivAt_id' t).div_const h) using 1; ring) ?_
    filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
    rw [Fin.val_zero, Real.hatBasisFun_def, Real.uniformMeshNode_zero, sub_zero, hh_step,
      abs_of_pos hs.1, Pi.sub_apply, max_eq_right]
    linarith [(div_le_one hh_pos).mpr hs.2.le]
  · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioo 0 h ↦ (not_lt.mpr hm.2.le) hgt)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
    exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) 0
      (hx1.trans_le (le_of_lt hs))

/-- Exact `L^2(0, 1)` gradient norm of the right boundary hat function `j = N + 1`:
`\|\nabla \Phi_{N+1}\|_{L^2(0, 1)} = h^{-1/2}`. -/
theorem norm_gradient_basisW1p_unitIntervalFullLagrangeFE_last (N : ℕ) :
    ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (Fin.last (N + 1)))‖ =
      (1 / ((N : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_step : Real.uniformMeshStep 0 1 (N + 1) = h := by
    rw [Real.uniformMeshStep_def]; simp [h]
  have hxN : Real.uniformMeshNode 0 1 (N + 1) N = 1 - h := by
    have hsub := Real.uniformMeshNode_succ_sub 0 1 (N + 1) N
    rw [Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N), hh_step] at hsub; linarith
  have hxN1 : Real.uniformMeshNode 0 1 (N + 1) (N + 1) = 1 :=
    Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)
  have hh_le : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hslopeL : (1 / h) ^ 2 = (1 / ((N : ℝ) + 1)) ^ (-2 : ℤ) := by
    change (1 / h) ^ 2 = h ^ (-2 : ℤ)
    rw [zpow_neg, zpow_two]; field_simp [hh_pos.ne']
  refine norm_gradient_boundaryHat_eq N (Fin.last (N + 1)) (a := 1 - h) (c := 1) (slope := 1 / h)
    (fun t ht ↦ ⟨lt_of_le_of_lt (by linarith) ht.1, ht.2⟩) (by ring) hslopeL {1 - h}
    fun t ht hne ↦ ?_
  rcases lt_or_gt_of_ne (by simpa using hne : t ≠ 1 - h) with hlt | hgt
  · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioo (1 - h) 1 ↦ (not_lt.mpr hm.1.le) hlt)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (Nat.succ_pos N)
      (by simpa [Fin.val_last, hxN] using le_of_lt hs)
  · have htI : t ∈ Ioo (1 - h) 1 := ⟨hgt, ht.2⟩
    rw [Set.indicator_of_mem htI]
    refine HasDerivAt.congr_of_eventuallyEq
      (by convert (hasDerivAt_const t (1 : ℝ)).sub
            (((hasDerivAt_id' t).const_sub 1).div_const h) using 1; ring) ?_
    filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
    rw [Fin.val_last, Real.hatBasisFun_def, hxN1, hh_step, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hs.2), Pi.sub_apply, max_eq_right]
    linarith [(div_le_one hh_pos).mpr (show 1 - s ≤ h by linarith [hs.1])]

/-- Explicit `L^2` gradient boundary cut-off inverse estimate (`L1203–L1205` in 1D):
`\|\nabla(I_{\tilde{\S}_h} g - I_{\S_h} g)\|_{L^2(0, 1)} \le 2 h^{-1/2} B`. -/
theorem norm_gradient_interpW1p_unitIntervalFullLagrangeFE_sub_le (N : ℕ)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), |g x| ≤ B) :
    ‖TauCeti.W1p.gradient
        ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g -
          (unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalLagrangeFE N) g)‖ ≤
      2 * (1 / ((N : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * B := by
  have hg0 : |g 0| ≤ B := hB 0 (by simp)
  have hg1 : |g (WithLp.toLp 2 fun _ ↦ 1)| ≤ B := hB _ (by simp)
  rw [interpW1p_unitIntervalFullLagrangeFE_sub, ← TauCeti.W1p.gradientL_apply, map_add,
    map_smul, map_smul, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_gradient_basisW1p_unitIntervalFullLagrangeFE_zero,
    norm_gradient_basisW1p_unitIntervalFullLagrangeFE_last]
  nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity) (-(1 / 2 : ℝ))]

/-- Explicit full `W^{1,2}(0, 1)` boundary cut-off inverse estimate (`L1203–L1205`):
`\|I_{\tilde{\S}_h} g - I_{\S_h} g\|_{W^{1,2}(0, 1)} \le 4 h^{-1/2} B`. -/
theorem norm_interpW1p_unitIntervalFullLagrangeFE_sub_le (N : ℕ)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), |g x| ≤ B) :
    ‖(unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g -
        (unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalLagrangeFE N) g‖ ≤
      4 * (1 / ((N : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * B := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hrp_mono : h ^ (1 / 2 : ℝ) ≤ h ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hh_pos
      (div_le_one_of_le₀ (by linarith) (by positivity)) (by norm_num)
  have hnorm_le : ∀ b : Fin (N + 2),
      ‖TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)‖ ≤ h ^ (1 / 2 : ℝ) →
      ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)‖ = h ^ (-(1 / 2 : ℝ)) →
      ‖(unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b‖ ≤ 2 * h ^ (-(1 / 2 : ℝ)) :=
    fun b hv hg ↦ by
      have hv' := hv.trans hrp_mono
      have hsq : ‖(unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b‖ ^ 2 ≤
          (2 * h ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hg]
        nlinarith [norm_nonneg (TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p
          isBounded_unitIntervalOpen (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) b)),
          Real.rpow_nonneg hh_pos.le (-(1 / 2 : ℝ))]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  have hb0 := hnorm_le 0 (norm_value_basisW1p_unitIntervalFullLagrangeFE_zero_le N)
    (norm_gradient_basisW1p_unitIntervalFullLagrangeFE_zero N)
  have hbL := hnorm_le (Fin.last (N + 1))
    (norm_value_basisW1p_unitIntervalFullLagrangeFE_last_le N)
    (norm_gradient_basisW1p_unitIntervalFullLagrangeFE_last N)
  rw [interpW1p_unitIntervalFullLagrangeFE_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [hB 0 (by simp), hB (WithLp.toLp 2 fun _ ↦ 1) (by simp), abs_nonneg (g 0),
    abs_nonneg (g (WithLp.toLp 2 fun _ ↦ 1)), Real.rpow_nonneg hh_pos.le (-(1 / 2 : ℝ))]

end FullLagrangeBoundaryCutoff

/-! ### 2. Exact Realization of 1D Hat Spaces in 2-Layer ReLU Networks -/

section ReluHatRealization

open NeuralNetwork

/-- Width profile `[d, m, 1]` for a 2-layer (1-hidden-layer) scalar feedforward network. -/
def twoLayerDims (d m : ℕ) : ℕ → ℕ
  | 0 => d | 1 => m | 2 => 1 | _ + 3 => 0

/-- Input dimension of `twoLayerDims`. -/
@[simp] theorem twoLayerDims_zero (d m : ℕ) : twoLayerDims d m 0 = d := by rfl

/-- Hidden width of `twoLayerDims`. -/
@[simp] theorem twoLayerDims_one (d m : ℕ) : twoLayerDims d m 1 = m := by rfl

/-- Output dimension of `twoLayerDims`. -/
@[simp] theorem twoLayerDims_two (d m : ℕ) : twoLayerDims d m 2 = 1 := by rfl

private def twoLayerScalarANN (m : ℕ) (w₁ b₁ w₂ : Fin m → ℝ) (b₂ : ℝ) : ANN :=
  ANN.mk 1 1 (ANNChain.cons ⟨Matrix.of (fun i _ ↦ w₁ i), b₁⟩
    (ANNChain.single ⟨Matrix.of (fun _ i ↦ w₂ i), fun _ ↦ b₂⟩))

private lemma twoLayerScalarANN_inDim (m : ℕ) (w₁ b₁ w₂ : Fin m → ℝ) (b₂ : ℝ) :
    (twoLayerScalarANN m w₁ b₁ w₂ b₂).inDim = 1 := rfl

private lemma twoLayerScalarANN_outDim (m : ℕ) (w₁ b₁ w₂ : Fin m → ℝ) (b₂ : ℝ) :
    (twoLayerScalarANN m w₁ b₁ w₂ b₂).outDim = 1 := rfl

private lemma hasANNDims_twoLayerScalarANN (m : ℕ) (w₁ b₁ w₂ : Fin m → ℝ) (b₂ : ℝ) :
    HasANNDims 2 (twoLayerDims 1 m) (twoLayerScalarANN m w₁ b₁ w₂ b₂) := by
  rw [hasANNDims_iff]; refine ⟨rfl, fun k hk ↦ ?_⟩
  match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega

private lemma eval_twoLayerScalarANN (m : ℕ) (w₁ b₁ w₂ : Fin m → ℝ) (b₂ : ℝ) (σ : ℝ → ℝ)
    (x : Vec1) :
    (twoLayerScalarANN m w₁ b₁ w₂ b₂).realizeEuclidScalar σ
        (twoLayerScalarANN_inDim m w₁ b₁ w₂ b₂)
        (twoLayerScalarANN_outDim m w₁ b₁ w₂ b₂) x =
      (∑ i : Fin m, w₂ i * σ (w₁ i * x 0 + b₁ i)) + b₂ := by
  rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]; unfold twoLayerScalarANN
  simp only [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, multidimAct_apply, Matrix.of_apply]
  rfl

/-- Hidden-width monotonicity of 1D 2-layer scalar `annFunctionFamily`: padding extra hidden
neurons with zero output weights embeds width `m₁` into any width `m₂ \ge m₁`. -/
theorem annFunctionFamily_twoLayer_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : ℝ → ℝ) :
    annFunctionFamily 2 (twoLayerDims 1 m₁) σ 1 ⊆
      annFunctionFamily 2 (twoLayerDims 1 m₂) σ 1 := by
  intro u hu; rw [mem_annFunctionFamily_iff] at hu ⊢
  rcases hu with ⟨Φ, hin, hout, harch, rfl⟩; rw [hasANNDims_iff] at harch
  have h1 : Φ.dimAt 1 = m₁ := harch.2 1 (by decide)
  have hForm : ∃ w₁ b₁ w₂ : Fin m₁ → ℝ, ∃ b₂ : ℝ, ∀ x : Vec1,
      Φ.realizeEuclidScalar σ hin hout x =
        (∑ i : Fin m₁, w₂ i * σ (w₁ i * x 0 + b₁ i)) + b₂ := by
    rcases Φ with ⟨d_in, d_out, c⟩
    cases c with
    | single _ => have hL := harch.1; rw [ANN.length_mk, ANNChain.length_single] at hL; omega
    | cons head tail =>
      cases tail with
      | single tailL =>
        rename_i k_mid
        have hin' : d_in = 1 := hin; have hout' : d_out = 1 := hout
        have hk : k_mid = m₁ := by
          rw [ANN.dimAt_mk, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero] at h1; exact h1
        subst hin'; subst hout'; subst hk
        refine ⟨fun i ↦ head.weight i 0, head.bias, fun i ↦ tailL.weight 0 i, tailL.bias 0,
          fun x ↦ ?_⟩
        rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl, ANN.realize_mk,
          ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, multidimAct_apply,
          AffineLayer.eval_apply]
      | cons _ tail' =>
        have hlen1 := tail'.one_le_length; have hL := harch.1
        rw [ANN.length_mk, ANNChain.length_cons, ANNChain.length_cons] at hL; omega
  obtain ⟨w₁, b₁, w₂, b₂, hEval⟩ := hForm
  let w₁' : Fin m₂ → ℝ := fun j ↦ if h : j.1 < m₁ then w₁ ⟨j.1, h⟩ else 0
  let b₁' : Fin m₂ → ℝ := fun j ↦ if h : j.1 < m₁ then b₁ ⟨j.1, h⟩ else 0
  let w₂' : Fin m₂ → ℝ := fun j ↦ if h : j.1 < m₁ then w₂ ⟨j.1, h⟩ else 0
  refine ⟨twoLayerScalarANN m₂ w₁' b₁' w₂' b₂, twoLayerScalarANN_inDim m₂ w₁' b₁' w₂' b₂,
    twoLayerScalarANN_outDim m₂ w₁' b₁' w₂' b₂,
    hasANNDims_twoLayerScalarANN m₂ w₁' b₁' w₂' b₂, funext fun x ↦ ?_⟩
  rw [hEval x, eval_twoLayerScalarANN]; congr 1; symm
  refine Finset.sum_bij_ne_zero (fun (j : Fin m₂) _ hj ↦ ⟨j.1, by
      by_contra hge; exact hj (by dsimp only [w₂']; simp [hge])⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) h))
    (fun i _ hi ↦ ⟨⟨i.1, i.isLt.trans_le hm⟩, Finset.mem_univ _, by
      dsimp only [w₁', b₁', w₂']; simpa [i.isLt] using hi, rfl⟩)
    (fun j _ hj ↦ ?_)
  have hjlt : j.1 < m₁ := by by_contra hge; exact hj (by dsimp only [w₂']; simp [hge])
  dsimp only [w₁', b₁', w₂']; simp [hjlt]

private lemma hat_relu_identity {h : ℝ} (hh : 0 < h) (c t : ℝ) :
    max 0 (1 - |t - c| / h) =
      (1 / h) * relu (t - (c - h)) - (2 / h) * relu (t - c) + (1 / h) * relu (t - (c + h)) := by
  have hh_ne : h ≠ 0 := hh.ne'
  rcases le_total t (c - h) with h1 | h1
  · have hl : 1 - (c - t) / h ≤ 0 := by linarith [(one_le_div hh).mpr (by linarith : h ≤ c - t)]
    rw [abs_sub_comm, abs_of_nonneg (by linarith), max_eq_left hl,
      relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith),
      relu_eq_zero_of_nonpos (by linarith)]; ring
  · rcases le_total t c with h2 | h2
    · have hl : 0 ≤ 1 - (c - t) / h := by linarith [(div_le_one hh).mpr (by linarith : c - t ≤ h)]
      rw [abs_sub_comm, abs_of_nonneg (by linarith), max_eq_right hl,
        relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith),
        relu_eq_zero_of_nonpos (by linarith)]
      field_simp [hh_ne]; ring
    · rcases le_total t (c + h) with h3 | h3
      · have hl : 0 ≤ 1 - (t - c) / h := by linarith [(div_le_one hh).mpr (by linarith : t - c ≤ h)]
        rw [abs_of_nonneg (by linarith), max_eq_right hl, relu_eq_self_of_nonneg (by linarith),
          relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith)]
        field_simp [hh_ne]; ring
      · have hl : 1 - (t - c) / h ≤ 0 := by
          linarith [(one_le_div hh).mpr (by linarith : h ≤ t - c)]
        rw [abs_of_nonneg (by linarith), max_eq_left hl, relu_eq_self_of_nonneg (by linarith),
          relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith)]
        field_simp [hh_ne]; ring

/-- Exact 3-neuron ReLU decomposition of every uniform-mesh 1D hat basis function (`L510`). -/
theorem hatBasisFun_eq_relu_comb (N j : ℕ) (t : ℝ) :
    Real.hatBasisFun 0 1 (N + 1) j t =
      (1 / Real.uniformMeshStep 0 1 (N + 1)) *
          relu (t - (Real.uniformMeshNode 0 1 (N + 1) j - Real.uniformMeshStep 0 1 (N + 1))) -
        (2 / Real.uniformMeshStep 0 1 (N + 1)) *
          relu (t - Real.uniformMeshNode 0 1 (N + 1) j) +
        (1 / Real.uniformMeshStep 0 1 (N + 1)) *
          relu (t - (Real.uniformMeshNode 0 1 (N + 1) j + Real.uniformMeshStep 0 1 (N + 1))) := by
  rw [Real.hatBasisFun_def]
  exact hat_relu_identity (Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)) _ t

private lemma sum_hatBasisFun_mem_annFunctionFamily (M K : ℕ) (coeff : Fin K → ℝ)
    (idx : Fin K → ℕ) :
    (fun x : Vec1 ↦ ∑ k : Fin K, coeff k * Real.hatBasisFun 0 1 (M + 1) (idx k) (x 0)) ∈
      annFunctionFamily 2 (twoLayerDims 1 (3 * K)) relu 1 := by
  rw [mem_annFunctionFamily_iff]
  let h := Real.uniformMeshStep 0 1 (M + 1)
  let node (k : Fin K) := Real.uniformMeshNode 0 1 (M + 1) (idx k)
  let e : Fin 3 × Fin K ≃ Fin (3 * K) := finProdFinEquiv
  let bShift : Fin 3 → Fin K → ℝ
    | ⟨0, _⟩, k => -(node k - h) | ⟨1, _⟩, k => -(node k) | ⟨2, _⟩, k => -(node k + h)
  let wOut : Fin 3 → Fin K → ℝ
    | ⟨0, _⟩, k => coeff k * (1 / h) | ⟨1, _⟩, k => coeff k * (-(2 / h))
    | ⟨2, _⟩, k => coeff k * (1 / h)
  let w₁ : Fin (3 * K) → ℝ := fun _ ↦ 1
  let b₁ : Fin (3 * K) → ℝ := fun p ↦ bShift (e.symm p).1 (e.symm p).2
  let w₂ : Fin (3 * K) → ℝ := fun p ↦ wOut (e.symm p).1 (e.symm p).2
  refine ⟨twoLayerScalarANN (3 * K) w₁ b₁ w₂ 0, twoLayerScalarANN_inDim (3 * K) w₁ b₁ w₂ 0,
    twoLayerScalarANN_outDim (3 * K) w₁ b₁ w₂ 0,
    hasANNDims_twoLayerScalarANN (3 * K) w₁ b₁ w₂ 0, funext fun x ↦ ?_⟩
  rw [eval_twoLayerScalarANN, add_zero, ← Equiv.sum_comp e]; dsimp only [w₁, b₁, w₂]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_three, one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hatBasisFun_eq_relu_comb M (idx k) (x 0)]; dsimp only [bShift, wOut, h, node]
  rw [← sub_eq_add_neg (x 0), ← sub_eq_add_neg (x 0), ← sub_eq_add_neg (x 0)]; ring

/-- Every function in the full 1D `P_1` space `(unitIntervalFullLagrangeFE N).space` is realized
exactly by a 2-layer ReLU network of hidden width `m \ge 3 * (N + 2)`. -/
theorem space_unitIntervalFullLagrangeFE_subset_annFunctionFamily (N : ℕ) {m : ℕ}
    (hm : 3 * (N + 2) ≤ m) :
    ((unitIntervalFullLagrangeFE N).space : Set (EuclideanSpace ℝ (Fin 1) → ℝ)) ⊆
      annFunctionFamily 2 (twoLayerDims 1 m) relu 1 := by
  intro v hv
  have hvEq : v = fun x ↦ ∑ j : Fin (N + 2),
      v ((unitIntervalFullLagrangeFE N).dofNode j) * Real.hatBasisFun 0 1 (N + 1) j.1 (x 0) :=
    funext fun x ↦ (congrFun ((unitIntervalFullLagrangeFE N).interp_eq_self_of_mem_space
      (isKronecker_unitIntervalFullLagrangeFE N) hv).symm x).trans
      (LagrangeFESpace.interp_def _ _ _)
  rw [hvEq]
  exact annFunctionFamily_twoLayer_mono hm relu
    (sum_hatBasisFun_mem_annFunctionFamily N (N + 2)
      (fun j ↦ v ((unitIntervalFullLagrangeFE N).dofNode j)) Fin.val)

/-- Every function in the homogeneous 1D `P_1` space `(unitIntervalLagrangeFE N).space` is realized
exactly by a 2-layer ReLU network of hidden width `m \ge 3 * N`. -/
theorem space_unitIntervalLagrangeFE_subset_annFunctionFamily (N : ℕ) {m : ℕ}
    (hm : 3 * N ≤ m) :
    ((unitIntervalLagrangeFE N).space : Set (EuclideanSpace ℝ (Fin 1) → ℝ)) ⊆
      annFunctionFamily 2 (twoLayerDims 1 m) relu 1 := by
  intro v hv
  have hvEq : v = fun x ↦ ∑ i : Fin N,
      v ((unitIntervalLagrangeFE N).dofNode i) * Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) (x 0) :=
    funext fun x ↦ ((congrFun ((unitIntervalLagrangeFE N).interp_eq_self_of_mem_space
      (isKronecker_unitIntervalLagrangeFE N) hv).symm x).trans
      (LagrangeFESpace.interp_def _ _ _)).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [unitIntervalLagrangeFE_basis])
  rw [hvEq]
  exact annFunctionFamily_twoLayer_mono hm relu
    (sum_hatBasisFun_mem_annFunctionFamily N N
      (fun i ↦ v ((unitIntervalLagrangeFE N).dofNode i)) (fun i ↦ i.1 + 1))

end ReluHatRealization

/-! ### 3. W^{1,∞}, L^∞, and H¹ Approximation of Test Functions by ReLU Networks -/

section ReluTestFunctionApproximation

private noncomputable def iota1CLM : ℝ →L[ℝ] Vec1 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))

private lemma iota1CLM_apply (t : ℝ) : iota1CLM t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
  ext i; rw [Subsingleton.elim i 0]; simp [iota1CLM]

private lemma iota1CLM_coord0 (x : Vec1) : iota1CLM (x 0) = x := by
  ext i; rw [Subsingleton.elim i 0, iota1CLM_apply]

private lemma norm_le_norm_top_of_mem_closure_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {h : Vec1 → F} (hc : ContinuousOn h (closure (unitIntervalOpen : Set Vec1)))
    {u : Lp F ⊤ (volume.restrict (unitIntervalOpen : Set Vec1))}
    (hu : (u : Vec1 → F) =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] h)
    {x : Vec1} (hx : x ∈ closure (unitIntervalOpen : Set Vec1)) : ‖h x‖ ≤ ‖u‖ := by
  have hopen : ∀ y ∈ (unitIntervalOpen : Set Vec1), ‖h y‖ ≤ ‖u‖ := fun y hyO ↦ by
    by_contra! hgt
    have hcontY := continuous_norm.continuousAt.comp
      (hc.continuousAt (Filter.mem_of_superset (unitIntervalOpen.isOpen.mem_nhds hyO)
        subset_closure))
    obtain ⟨W, hWsub, hWopen, hyW⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hcontY.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
        (unitIntervalOpen.isOpen.mem_nhds hyO))
    have hae : ∀ᵐ z ∂volume.restrict (unitIntervalOpen : Set Vec1), ‖h z‖ ≤ ‖u‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top u, hu] with z hzu hzh; rwa [← hzh]
    have hnull : (volume.restrict (unitIntervalOpen : Set Vec1)) {z | ‖u‖ < ‖h z‖} = 0 := by
      simpa only [not_not] using ae_iff.mp (hae.mono fun _ hz ↦ not_lt.mpr hz)
    have hWres := measure_mono_null (fun _ hz ↦ (hWsub hz).1) hnull
    rw [Measure.restrict_apply' unitIntervalOpen.isOpen.measurableSet,
      inter_eq_left.mpr fun _ hz ↦ (hWsub hz).2] at hWres
    exact (hWopen.measure_pos volume ⟨y, hyW⟩).ne' hWres
  obtain ⟨y, hyO, hyLim⟩ := mem_closure_iff_seq_limit.mp hx
  have hWithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hyLim
    (Filter.Eventually.of_forall fun k ↦ subset_closure (hyO k))
  exact le_of_tendsto ((continuous_norm.continuousWithinAt.comp (hc x hx)
    (mapsTo_univ _ _)).tendsto.comp hWithin)
    (Filter.Eventually.of_forall fun k ↦ hopen (y k) (hyO k))

/-- Pointwise bound on `[0, 1]` for the second-order iterated gradient of
`φ : 𝓓(unitIntervalOpen, ℝ)` in terms of `|φ|_{W^{2,\infty}(0, 1)}`. -/
theorem norm_iteratedGradientTestFunction_one_le (φ : 𝓓(unitIntervalOpen, ℝ))
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :
    ‖TauCeti.iteratedGradientTestFunction φ 1 x‖ ≤
      wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) := by
  rw [wkpSeminorm_def, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ 1 φ]
  exact norm_le_norm_top_of_mem_closure_of_continuousOn
    (TauCeti.contDiff_iteratedGradientTestFunction φ 1).continuous.continuousOn
    (TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume) ⊤ 1 φ) hx

private lemma deriv_deriv_comp_iota1CLM_spec (φ : 𝓓(unitIntervalOpen, ℝ)) :
    let ψ : ℝ → ℝ := fun s ↦ (φ : Vec1 → ℝ) (iota1CLM s)
    Differentiable ℝ ψ ∧ Differentiable ℝ (deriv ψ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |deriv (deriv ψ) t| ≤
        wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) := by
  let ψ : ℝ → ℝ := fun s ↦ (φ : Vec1 → ℝ) (iota1CLM s)
  have hι1 : ‖iota1CLM 1‖ = 1 := by rw [iota1CLM_apply, norm_toLp_fin1, abs_one]
  have hd1 : ∀ s : ℝ, HasDerivAt ψ ((TauCeti.iteratedGradientTestFunction φ 0 (iota1CLM s)) 0) s :=
    fun s ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt.mp
        (φ.contDiff.differentiable (by simp) (iota1CLM s)).hasGradientAt
      refine (hg.comp_hasDerivAt s iota1CLM.hasDerivAt).congr_deriv ?_
      rw [TauCeti.iteratedGradientTestFunction_zero]
      change ⟪∇ (φ : Vec1 → ℝ) (iota1CLM s), iota1CLM 1⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, iota1CLM_apply]
      simp
  have hderiv1 : deriv ψ =
      fun s ↦ coord0CLM (TauCeti.iteratedGradientTestFunction φ 0 (iota1CLM s)) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv ψ)
      (coord0CLM ((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)) (iota1CLM 1))) t :=
    fun t ↦ by
      rw [hderiv1]
      have hg0 : HasFDerivAt (TauCeti.iteratedGradientTestFunction φ 0)
          (TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)) (iota1CLM t) := by
        rw [TauCeti.iteratedGradientTestFunction_succ]
        exact ((TauCeti.contDiff_iteratedGradientTestFunction φ 0).differentiable
          (by simp) (iota1CLM t)).hasFDerivAt
      exact (coord0CLM.hasFDerivAt.comp (iota1CLM t) hg0).comp_hasDerivAt t iota1CLM.hasDerivAt
  refine ⟨fun s ↦ (hd1 s).differentiableAt, fun t ↦ (hd2 t).differentiableAt, fun t ht ↦ ?_⟩
  rw [(hd2 t).deriv]
  have hxMem : iota1CLM t ∈ closure (unitIntervalOpen : Set Vec1) := by
    rw [closure_unitIntervalOpen]; change (iota1CLM t) 0 ∈ Icc (0 : ℝ) 1; rwa [iota1CLM_apply]
  calc |coord0CLM ((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)) (iota1CLM 1))|
      ≤ ‖(TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)) (iota1CLM 1)‖ := by
        change |((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)) (iota1CLM 1)) 0| ≤ _
        simpa using PiLp.norm_apply_le
          ((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)) (iota1CLM 1)) (0 : Fin 1)
    _ ≤ ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM t)‖ * ‖iota1CLM 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) := by
        rw [hι1, mul_one]; exact norm_iteratedGradientTestFunction_one_le φ hxMem

private lemma exists_mem_uniformMeshCell (M : ℕ) :
    ∀ r ≤ M + 1, 1 ≤ r → ∀ s ∈ Icc (0 : ℝ) (Real.uniformMeshNode 0 1 (M + 1) r),
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
        s ∈ Icc (Real.uniformMeshNode 0 1 (M + 1) (j - 1)) (Real.uniformMeshNode 0 1 (M + 1) j)
  | 0, _, hr1, _, _ => absurd hr1 (by omega)
  | 1, _, _, s, hs => ⟨1, le_rfl, le_rfl, by rwa [Nat.sub_self, Real.uniformMeshNode_zero]⟩
  | r + 2, _, _, s, hs => by
      by_cases hle : s ≤ Real.uniformMeshNode 0 1 (M + 1) (r + 1)
      · obtain ⟨j, hj1, hjr, hmem⟩ := exists_mem_uniformMeshCell M (r + 1) (by omega)
          (by omega) s ⟨hs.1, hle⟩
        exact ⟨j, hj1, hjr.trans (Nat.le_succ _), hmem⟩
      · exact ⟨r + 2, by omega, le_rfl, ⟨le_of_not_ge hle, hs.2⟩⟩

private lemma endpointLinearInterp_cell_bounds {a b C₂ : ℝ} (hab : a < b) (hC₂ : 0 ≤ C₂)
    {ψ : ℝ → ℝ} (hψ1 : Differentiable ℝ ψ) (hψ'1 : Differentiable ℝ (deriv ψ))
    (hBdd : ∀ s ∈ Icc a b, |deriv (deriv ψ) s| ≤ C₂) :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |(Real.endpointLinearInterp a b ψ s - ψ s) -
          (Real.endpointLinearInterp a b ψ t - ψ t)| ≤ (C₂ * (b - a)) * |s - t|) ∧
    (∀ s ∈ Icc a b, |Real.endpointLinearInterp a b ψ s - ψ s| ≤ (b - a) ^ 2 * C₂) := by
  let err : ℝ → ℝ := fun s ↦ Real.endpointLinearInterp a b ψ s - ψ s
  have herr_deriv : ∀ s, HasDerivAt err ((ψ b - ψ a) / (b - a) - deriv ψ s) s := fun s ↦
    (Real.hasDerivAt_endpointLinearInterp a b ψ s).sub (hψ1 s).hasDerivAt
  have herr_diff : Differentiable ℝ err := fun s ↦ (herr_deriv s).differentiableAt
  have herr_a : err a = 0 := by simp [err, Real.endpointLinearInterp_left]
  have herr_b : err b = 0 := by simp [err, Real.endpointLinearInterp_right hab.ne]
  obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hab herr_diff.continuous.continuousOn
    (herr_a.trans herr_b.symm)
  rw [(herr_deriv ξ).deriv] at hξ0
  have hderiv_le : ∀ s ∈ Icc a b, ‖deriv err s‖ ≤ C₂ * (b - a) := fun s hs ↦ by
    rw [(herr_deriv s).deriv, sub_eq_zero.mp hξ0, Real.norm_eq_abs, abs_sub_comm]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hψ'1 u)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hBdd u hu)
      (convex_Icc a b) (Ioo_subset_Icc_self hξ) hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mpr ⟨by linarith [hs.2, hξ.1], by linarith [hs.1, hξ.2]⟩) hC₂)
  have hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |err s - err t| ≤ (C₂ * (b - a)) * |s - t| :=
    fun s hs t ht ↦ by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ herr_diff u) hderiv_le (convex_Icc a b) ht hs
  refine ⟨hLip, fun s hs ↦ ?_⟩
  have h0 := hLip s hs a ⟨le_rfl, hab.le⟩
  rw [herr_a, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.1)] at h0
  calc |err s| ≤ (C₂ * (b - a)) * (s - a) := h0
    _ ≤ (C₂ * (b - a)) * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (mul_nonneg hC₂ (sub_nonneg.mpr hab.le))
    _ = (b - a) ^ 2 * C₂ := by ring

private lemma piecewise_mesh_lipschitz (M : ℕ) {F : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hCell : ∀ j : ℕ, 1 ≤ j → j ≤ M + 1 →
      ∀ s ∈ Icc (Real.uniformMeshNode 0 1 (M + 1) (j - 1)) (Real.uniformMeshNode 0 1 (M + 1) j),
      ∀ t ∈ Icc (Real.uniformMeshNode 0 1 (M + 1) (j - 1)) (Real.uniformMeshNode 0 1 (M + 1) j),
      |F s - F t| ≤ L * |s - t|) :
    ∀ k ≤ M + 1, ∀ s t, 0 ≤ s → s ≤ t → t ≤ Real.uniformMeshNode 0 1 (M + 1) k →
      |F t - F s| ≤ L * (t - s)
  | 0, _, s, t, hs0, hst, ht0 => by
      rw [Real.uniformMeshNode_zero] at ht0; simp [le_antisymm (ht0.trans hs0) hst]
  | k + 1, hkM, s, t, hs0, hst, htk1 => by
      let xk := Real.uniformMeshNode 0 1 (M + 1) k
      by_cases htk : t ≤ xk
      · exact piecewise_mesh_lipschitz M hL hCell k (by omega) s t hs0 hst htk
      · by_cases hsk : xk ≤ s
        · have hc := hCell (k + 1) (Nat.succ_pos k) hkM t ⟨le_of_not_ge htk, htk1⟩ s
            ⟨hsk, hst.trans htk1⟩
          rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hc
        · have h1 := piecewise_mesh_lipschitz M hL hCell k (by omega) s xk hs0
            (le_of_not_ge hsk) le_rfl
          have h2 := hCell (k + 1) (Nat.succ_pos k) hkM t ⟨le_of_not_ge htk, htk1⟩ xk
            ⟨le_rfl, Real.uniformMeshNode_mono zero_le_one (M + 1) (Nat.le_succ k)⟩
          rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge htk))] at h2
          calc |F t - F s| = |(F t - F xk) + (F xk - F s)| := by ring_nf
            _ ≤ L * (t - xk) + L * (xk - s) := (abs_add_le _ _).trans (add_le_add h2 h1)
            _ = L * (t - s) := by ring

private lemma interp_full_eq_homog_of_testFunction (M : ℕ) (φ : 𝓓(unitIntervalOpen, ℝ))
    (x : Vec1) :
    (unitIntervalFullLagrangeFE M).interp φ x = (unitIntervalLagrangeFE M).interp φ x := by
  have hsub := interp_unitIntervalFullLagrangeFE_sub M φ x
  rw [frontier_eq_zero_of_testFunction φ (by simp), frontier_eq_zero_of_testFunction φ (by simp),
    zero_mul, zero_mul, add_zero, sub_eq_zero] at hsub
  exact hsub

private lemma testFunction_interp_1d_bounds (M : ℕ) (φ : 𝓓(unitIntervalOpen, ℝ)) :
    (∀ x ∈ closure (unitIntervalOpen : Set Vec1),
      |(unitIntervalFullLagrangeFE M).interp φ x - φ x| ≤
        (1 / ((M : ℝ) + 1)) ^ 2 *
          wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)) ∧
    (∀ x ∈ closure (unitIntervalOpen : Set Vec1), ∀ y ∈ closure (unitIntervalOpen : Set Vec1),
      |((unitIntervalFullLagrangeFE M).interp φ x - φ x) -
          ((unitIntervalFullLagrangeFE M).interp φ y - φ y)| ≤
        (wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) *
          (1 / ((M : ℝ) + 1))) * dist x y) := by
  let h : ℝ := 1 / ((M : ℝ) + 1)
  let C₂ : ℝ := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)
  let ψ : ℝ → ℝ := fun s ↦ (φ : Vec1 → ℝ) (iota1CLM s)
  let F : ℝ → ℝ := fun s ↦ Real.globalP1Interp 0 1 (M + 1) ψ s - ψ s
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; rw [wkpSeminorm_def]; exact norm_nonneg _
  have hh : 0 ≤ h := by positivity
  obtain ⟨hψ1, hψ'1, hψBdd⟩ := deriv_deriv_comp_iota1CLM_spec φ
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]; rw [map_zero]; exact frontier_eq_zero_of_testFunction φ (by simp)
  have hψ1_0 : ψ 1 = 0 := by
    dsimp only [ψ]; rw [iota1CLM_apply]; exact frontier_eq_zero_of_testFunction φ (by simp)
  have herrEq : ∀ x : Vec1, (unitIntervalFullLagrangeFE M).interp φ x - φ x = F (x 0) := fun x ↦ by
    rw [interp_full_eq_homog_of_testFunction, interp_unitIntervalLagrangeFE]
    have hfun : (fun t ↦ (φ : Vec1 → ℝ) (WithLp.toLp 2 fun _ ↦ t)) = ψ :=
      funext fun t ↦ by dsimp only [ψ]; rw [iota1CLM_apply]
    rw [hfun, show (φ : Vec1 → ℝ) x = ψ (x 0) by dsimp only [ψ]; rw [iota1CLM_coord0]]
  have hCellAll : ∀ j : ℕ, 1 ≤ j → j ≤ M + 1 →
      (∀ s ∈ Icc (Real.uniformMeshNode 0 1 (M + 1) (j - 1)) (Real.uniformMeshNode 0 1 (M + 1) j),
        ∀ t ∈ Icc (Real.uniformMeshNode 0 1 (M + 1) (j - 1)) (Real.uniformMeshNode 0 1 (M + 1) j),
        |F s - F t| ≤ (C₂ * h) * |s - t|) ∧
      (∀ s ∈ Icc (Real.uniformMeshNode 0 1 (M + 1) (j - 1)) (Real.uniformMeshNode 0 1 (M + 1) j),
        |F s| ≤ h ^ 2 * C₂) := fun j hj1 hjM ↦ by
    let a := Real.uniformMeshNode 0 1 (M + 1) (j - 1)
    let b := Real.uniformMeshNode 0 1 (M + 1) j
    have hab : a < b := Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos M) (by omega)
    have hstep : b - a = h := by
      rw [Real.uniformMeshNode_sub_pred 0 1 (M + 1) hj1, Real.uniformMeshStep_def]; simp [h]
    have hSubIcc : Icc a b ⊆ Icc (0 : ℝ) 1 := fun u hu ↦
      ⟨(Real.uniformMeshNode_zero 0 1 (M + 1)).symm.trans_le
          ((Real.uniformMeshNode_mono zero_le_one (M + 1) (Nat.zero_le _)).trans hu.1),
        hu.2.trans ((Real.uniformMeshNode_mono zero_le_one (M + 1) hjM).trans_eq
          (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero M)))⟩
    obtain ⟨hL, hI⟩ := endpointLinearInterp_cell_bounds hab hC₂ hψ1 hψ'1
      fun u hu ↦ hψBdd u (hSubIcc hu)
    rw [hstep] at hL hI
    refine ⟨fun s hs t ht ↦ ?_, fun s hs ↦ ?_⟩
    · dsimp only [F]
      rw [Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos M) hψ0 hψ1_0
        hj1 hjM hs, Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos M) hψ0
        hψ1_0 hj1 hjM ht]
      exact hL s hs t ht
    · dsimp only [F]
      rw [Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos M) hψ0 hψ1_0
        hj1 hjM hs]
      exact hI s hs
  have hxM1 : Real.uniformMeshNode 0 1 (M + 1) (M + 1) = 1 :=
    Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero M)
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [closure_unitIntervalOpen] at hx; rw [herrEq x]
    obtain ⟨j, hj1, hjM, hxj⟩ := exists_mem_uniformMeshCell M (M + 1) le_rfl (Nat.succ_pos M)
      (x 0) (hxM1.symm ▸ hx)
    exact (hCellAll j hj1 hjM).2 (x 0) hxj
  · rw [closure_unitIntervalOpen] at hx hy; rw [herrEq x, herrEq y]
    have h1d : |F (x 0) - F (y 0)| ≤ (C₂ * h) * |x 0 - y 0| := by
      rcases le_total (x 0) (y 0) with hxy | hyx
      · have hm := piecewise_mesh_lipschitz M (mul_nonneg hC₂ hh)
          (fun j hj1 hjM ↦ (hCellAll j hj1 hjM).1) (M + 1) le_rfl (x 0) (y 0)
          hx.1 hxy (hy.2.trans_eq hxM1.symm)
        rwa [abs_sub_comm, abs_sub_comm (x 0) (y 0), abs_of_nonneg (sub_nonneg.mpr hxy)]
      · have hm := piecewise_mesh_lipschitz M (mul_nonneg hC₂ hh)
          (fun j hj1 hjM ↦ (hCellAll j hj1 hjM).1) (M + 1) le_rfl (y 0) (x 0)
          hy.1 hyx (hx.2.trans_eq hxM1.symm)
        rwa [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hdist : |x 0 - y 0| ≤ dist x y := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) (0 : Fin 1)
    exact h1d.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hC₂ hh))

/-- For any compactly supported test function `φ : 𝓓(unitIntervalOpen, ℝ)`, the full `P_1`
interpolant `(unitIntervalFullLagrangeFE M).interp φ` vanishes identically on `∂(0, 1)`. -/
theorem interp_unitIntervalFullLagrangeFE_testFunction_frontier_eq_zero (M : ℕ)
    (φ : 𝓓(unitIntervalOpen, ℝ)) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :
    (unitIntervalFullLagrangeFE M).interp φ x = 0 := by
  rw [interp_full_eq_homog_of_testFunction]
  exact (unitIntervalLagrangeFE M).interp_frontier_eq_zero
    (vanishesOnFrontier_unitIntervalLagrangeFE M) φ hx

/-- Quantitative `L^\infty([0, 1])` interpolation bound for `φ : 𝓓(unitIntervalOpen, ℝ)`. -/
theorem abs_interp_unitIntervalFullLagrangeFE_sub_testFunction_le (M : ℕ)
    (φ : 𝓓(unitIntervalOpen, ℝ)) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :
    |(unitIntervalFullLagrangeFE M).interp φ x - φ x| ≤
      (1 / ((M : ℝ) + 1)) ^ 2 *
        wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) :=
  (testFunction_interp_1d_bounds M φ).1 x hx

/-- Quantitative `W^{1,\infty}([0, 1])` Lipschitz error bound for `φ : 𝓓(unitIntervalOpen, ℝ)`. -/
theorem lipschitzOnWith_interp_unitIntervalFullLagrangeFE_sub_testFunction (M : ℕ)
    (φ : 𝓓(unitIntervalOpen, ℝ)) :
    LipschitzOnWith
      (Real.toNNReal ((2 / ((M : ℝ) + 1)) *
        wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (unitIntervalFullLagrangeFE M).interp φ x - φ x)
      (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) := by
  let C₂ := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; rw [wkpSeminorm_def]; exact norm_nonneg _
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  refine ((testFunction_interp_1d_bounds M φ).2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have hdiv : 0 ≤ C₂ / ((M : ℝ) + 1) := div_nonneg hC₂ (by positivity)
  linarith [show C₂ * (1 / ((M : ℝ) + 1)) = C₂ / ((M : ℝ) + 1) by ring,
    show (2 / ((M : ℝ) + 1)) * C₂ = 2 * (C₂ / ((M : ℝ) + 1)) by ring]

/-- Sequence of unclipped 1D 2-layer ReLU neural network spaces of hidden width
`3 * ((ℓ + 2)^2 + 1)`. -/
def unitIntervalReluFamily (ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  annFunctionFamily 2 (twoLayerDims 1 (3 * ((ℓ + 2) ^ 2 + 1))) NeuralNetwork.relu 1

/-- Definitional expansion of `unitIntervalReluFamily`. -/
lemma unitIntervalReluFamily_def (ℓ : ℕ) :
    unitIntervalReluFamily ℓ =
      annFunctionFamily 2 (twoLayerDims 1 (3 * ((ℓ + 2) ^ 2 + 1))) NeuralNetwork.relu 1 := by rfl

/-- Simultaneous `W^{1,\infty}([0, 1])`, `L^\infty([0, 1])`, homogeneous boundary, and `H^1(0, 1)`
approximation of any test function `φ : 𝓓(unitIntervalOpen, ℝ)` in `unitIntervalReluFamily ℓ`. -/
theorem exists_relu_w1inf_approx_testFunction (φ : 𝓓(unitIntervalOpen, ℝ)) :
    let C₂ := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (u : ℕ → TauCeti.W1p volume unitIntervalOpen 2),
      ∀ ℓ, g ℓ ∈ unitIntervalReluFamily ℓ ∧
        HasSobolevRep unitIntervalOpen 1 2 (g ℓ) (u ℓ) ∧
        (∀ x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), g ℓ x = 0) ∧
        (∀ x ∈ closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          |g ℓ x - φ x| ≤ (1 / ((ℓ : ℝ) + 2) ^ 4) * C₂) ∧
        LipschitzOnWith (Real.toNNReal ((2 / ((ℓ : ℝ) + 2) ^ 2) * C₂))
          (fun x ↦ g ℓ x - φ x) (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) ∧
        ‖u ℓ - TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ‖ ≤
          (3 / ((ℓ : ℝ) + 2) ^ 2) * C₂ := by
  intro C₂
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; rw [wkpSeminorm_def]; exact norm_nonneg _
  let M (ℓ : ℕ) : ℕ := (ℓ + 1) * (ℓ + 3)
  have hM1 : ∀ ℓ, ((M ℓ : ℝ) + 1) = ((ℓ : ℝ) + 2) ^ 2 := fun ℓ ↦ by dsimp only [M]; push_cast; ring
  have hMW : ∀ ℓ, 3 * (M ℓ + 2) ≤ 3 * ((ℓ + 2) ^ 2 + 1) := fun ℓ ↦ by dsimp only [M]; nlinarith
  let g (ℓ : ℕ) : Vec1 → ℝ := (unitIntervalFullLagrangeFE (M ℓ)).interp φ
  let hLipG (ℓ : ℕ) := ((unitIntervalFullLagrangeFE (M ℓ)).lipschitzOnWith_interp
    (hasLipschitzBasisOn_unitIntervalFullLagrangeFE (M ℓ)) φ).choose_spec
  let u (ℓ : ℕ) : TauCeti.W1p volume unitIntervalOpen 2 :=
    w1pOfLipschitzOn isBounded_unitIntervalOpen (hLipG ℓ)
  refine ⟨g, u, fun ℓ ↦ ?_⟩
  have hgMem : g ℓ ∈ unitIntervalReluFamily ℓ := by
    rw [unitIntervalReluFamily_def]
    exact space_unitIntervalFullLagrangeFE_subset_annFunctionFamily (M ℓ) (hMW ℓ)
      ((unitIntervalFullLagrangeFE (M ℓ)).interp_mem_space φ)
  have hInf : ∀ x ∈ closure (unitIntervalOpen : Set Vec1),
      |g ℓ x - φ x| ≤ (1 / ((ℓ : ℝ) + 2) ^ 4) * C₂ := fun x hx ↦ by
    have hb := abs_interp_unitIntervalFullLagrangeFE_sub_testFunction_le (M ℓ) φ hx
    rwa [show (1 / ((M ℓ : ℝ) + 1)) ^ 2 = 1 / ((ℓ : ℝ) + 2) ^ 4 by rw [hM1 ℓ]; field_simp] at hb
  have hLipDiff : LipschitzOnWith (Real.toNNReal ((2 / ((ℓ : ℝ) + 2) ^ 2) * C₂))
      (fun x ↦ g ℓ x - φ x) (closure (unitIntervalOpen : Set Vec1)) := by
    simpa only [hM1 ℓ] using
      lipschitzOnWith_interp_unitIntervalFullLagrangeFE_sub_testFunction (M ℓ) φ
  have hH1 : ‖u ℓ - TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ‖ ≤
      (3 / ((ℓ : ℝ) + 2) ^ 2) * C₂ := by
    let wDiff := w1pOfLipschitzOn isBounded_unitIntervalOpen hLipDiff
    have hwEq : u ℓ - TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ = wDiff := by
      apply TauCeti.W1p.ext_value; apply Lp.ext
      have hvalSub : TauCeti.W1p.value
          (u ℓ - TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) =
          TauCeti.W1p.value (u ℓ) -
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) := by
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hvalSub, TauCeti.W1p.value_ofTestFunctionₗ]
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (u ℓ))
          (TauCeti.testFunctionLp (mu := volume) 2 φ),
        value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen (hLipG ℓ),
        TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ,
        value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen hLipDiff] with x hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2, h3]
    rw [hwEq]
    have hValLe : ‖TauCeti.W1p.value wDiff‖ ≤ (1 / ((ℓ : ℝ) + 2) ^ 4) * C₂ := by
      have hb := norm_lp_two_restrict_le_of_ae_bound isBounded_unitIntervalOpen
        (TauCeti.W1p.value wDiff) (by positivity : 0 ≤ (1 / ((ℓ : ℝ) + 2) ^ 4) * C₂) <| by
        filter_upwards [value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen hLipDiff,
          ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx hxO
        rw [Real.norm_eq_abs, hx]; exact hInf x (subset_closure hxO)
      rwa [volume_unitIntervalOpen, ENNReal.toReal_one, Real.one_rpow, mul_one] at hb
    have hGradLe : ‖TauCeti.W1p.gradient wDiff‖ ≤ (2 / ((ℓ : ℝ) + 2) ^ 2) * C₂ := by
      have hb := norm_gradient_w1pOfLipschitzOn_le isBounded_unitIntervalOpen hLipDiff
      rwa [volume_unitIntervalOpen, ENNReal.toReal_one, Real.one_rpow, mul_one,
        Real.coe_toNNReal _ (by positivity)] at hb
    have h14_le : (1 / ((ℓ : ℝ) + 2) ^ 4) * C₂ ≤ (1 / ((ℓ : ℝ) + 2) ^ 2) * C₂ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (ℓ : ℝ) + 2) (by decide))) hC₂
    have hsum : ‖wDiff‖ ≤ ‖TauCeti.W1p.value wDiff‖ + ‖TauCeti.W1p.gradient wDiff‖ := by
      have hsq : ‖wDiff‖ ^ 2 ≤ (‖TauCeti.W1p.value wDiff‖ + ‖TauCeti.W1p.gradient wDiff‖) ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        nlinarith [norm_nonneg (TauCeti.W1p.value wDiff), norm_nonneg (TauCeti.W1p.gradient wDiff)]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    exact hsum.trans ((add_le_add (hValLe.trans h14_le) hGradLe).trans_eq (by ring))
  exact ⟨hgMem, hasSobolevRep_w1pOfLipschitzOn isBounded_unitIntervalOpen (hLipG ℓ),
    fun _ hx ↦ interp_unitIntervalFullLagrangeFE_testFunction_frontier_eq_zero (M ℓ) φ hx,
    hInf, hLipDiff, hH1⟩

private lemma tendsto_one_div_add_two :
    Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / ((ℓ : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (hbase.comp (tendsto_add_atTop_nat 1)).congr fun ℓ ↦ by
    dsimp only [Function.comp_apply]; push_cast; ring

/-- The `W^{1,\infty}` / `H^1` rate `3 / (ℓ + 2)^2` tends to `0` as `ℓ \to \infty`. -/
theorem tendsto_unitIntervalReluRate :
    Filter.Tendsto (fun ℓ : ℕ ↦ (3 : ℝ) / ((ℓ : ℝ) + 2) ^ 2) Filter.atTop (nhds 0) := by
  have hsq : (fun ℓ : ℕ ↦ (3 : ℝ) / ((ℓ : ℝ) + 2) ^ 2) =
      fun ℓ : ℕ ↦ 3 * ((1 / ((ℓ : ℝ) + 2)) * (1 / ((ℓ : ℝ) + 2))) := by ext ℓ; field_simp
  rw [hsq, show (0 : ℝ) = 3 * (0 * 0) by ring]
  exact tendsto_const_nhds.mul (tendsto_one_div_add_two.mul tendsto_one_div_add_two)

/-- Coupled mesh-cutoff rate `(h_{\mathrm{FE}}(\ell))^{-1/2} (\beta_\infty(\ell))^{1 - 2\varepsilon}
\to 0` for `h_{\mathrm{FE}}(\ell) = 1 / (\ell + 2)`, `\beta_\infty(\ell) = 1 / (\ell + 2)^4`, and
`\varepsilon = 1 / 4`. -/
theorem tendsto_unitIntervalBoundaryCutoffRate :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ (1 / ((ℓ : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) *
        (1 / ((ℓ : ℝ) + 2) ^ 4) ^ (1 - 2 * (1 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun ℓ ↦ ?_) tendsto_one_div_add_two
  let x : ℝ := (ℓ : ℝ) + 2
  have hx1 : 1 ≤ x := by dsimp only [x]; linarith
  have hx0 : 0 < x := by positivity
  have h1 : (1 / x) ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) := by
    rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have h2 : (1 / x ^ 4) ^ (1 - 2 * (1 / 4 : ℝ)) = x ^ (-2 : ℝ) := by
    rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, one_div,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      ← Real.rpow_neg hx0.le]; norm_num
  change (1 / x) ^ (-(1 / 2 : ℝ)) * (1 / x ^ 4) ^ (1 - 2 * (1 / 4 : ℝ)) ≤ 1 / x
  rw [h1, h2, ← Real.rpow_add hx0, show (1 / 2 : ℝ) + (-2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
    one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

/-- `unitIntervalReluFamily` satisfies `HasNNH1Approximation` on `unitIntervalOpen = (0, 1)`. -/
theorem hasNNH1Approximation_unitIntervalReluFamily :
    HasNNH1Approximation unitIntervalOpen unitIntervalReluFamily := by
  classical
  rw [hasNNH1Approximation_iff]; intro w
  have hmem : (w : TauCeti.W1p volume unitIntervalOpen 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact w.2
  have hφ : ∀ k : ℕ, ∃ φ : 𝓓(unitIntervalOpen, ℝ),
      ‖TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ -
        (w : TauCeti.W1p volume unitIntervalOpen 2)‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (1 / ((k : ℝ) + 1)) (by positivity)
    rw [dist_comm, dist_eq_norm] at hdist; exact ⟨φ, hdist⟩
  choose φ hφBound using hφ
  choose gFam uFam huSpec using fun k ↦ exists_relu_w1inf_approx_testFunction (φ k)
  let C₂ (k : ℕ) := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 (φ k))
  let S (ℓ : ℕ) : Finset ℕ := (Finset.range (ℓ + 1)).filter
    (fun k ↦ (3 / ((ℓ : ℝ) + 2) ^ 2) * C₂ k ≤ 1 / ((k : ℝ) + 1))
  let kSel (ℓ : ℕ) : ℕ := if h : (S ℓ).Nonempty then (S ℓ).max' h else 0
  let uSel (ℓ : ℕ) := uFam (kSel ℓ) ℓ
  refine ⟨fun ℓ ↦ ‖uSel ℓ - (w : TauCeti.W1p volume unitIntervalOpen 2)‖,
    fun ℓ ↦ gFam (kSel ℓ) ℓ, uSel, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun ℓ ↦ ⟨(huSpec (kSel ℓ) ℓ).1, (huSpec (kSel ℓ) ℓ).2.1, le_rfl⟩⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
  let K := max K₀ 1
  have hlim := tendsto_unitIntervalReluRate.mul_const (C₂ K)
  rw [zero_mul, Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim (1 / ((K : ℝ) + 1)) (by positivity)
  refine ⟨max M K, fun ℓ hℓ ↦ ?_⟩
  have hK_mem : K ∈ S ℓ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right M K).trans hℓ)), by
      have hd := hM ℓ ((le_max_left M K).trans hℓ)
      have hnn : 0 ≤ ((3 : ℝ) / ((ℓ : ℝ) + 2) ^ 2) * C₂ K :=
        mul_nonneg (by positivity) (by dsimp only [C₂]; rw [wkpSeminorm_def]; exact norm_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd.le⟩
  have hk_eq : kSel ℓ = (S ℓ).max' ⟨K, hK_mem⟩ := dite_eq_left_of_eq_true (eq_true ⟨K, hK_mem⟩)
  have hk_ge_K : K ≤ kSel ℓ := hk_eq ▸ Finset.le_max' _ K hK_mem
  have hk_mem : kSel ℓ ∈ S ℓ := hk_eq ▸ Finset.max'_mem (S ℓ) ⟨K, hK_mem⟩
  have hk_le : (3 / ((ℓ : ℝ) + 2) ^ 2) * C₂ (kSel ℓ) ≤ 1 / ((kSel ℓ : ℝ) + 1) := by
    have hk_mem' : kSel ℓ ∈ Finset.filter
        (fun k ↦ (3 / ((ℓ : ℝ) + 2) ^ 2) * C₂ k ≤ 1 / ((k : ℝ) + 1)) (Finset.range (ℓ + 1)) :=
      hk_mem
    exact (Finset.mem_filter.mp hk_mem').2
  have hTri : ‖uSel ℓ - (w : TauCeti.W1p volume unitIntervalOpen 2)‖ ≤
      2 / ((kSel ℓ : ℝ) + 1) := by
    calc ‖uSel ℓ - (w : TauCeti.W1p volume unitIntervalOpen 2)‖
        = ‖(uSel ℓ - TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 (φ (kSel ℓ))) +
            (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 (φ (kSel ℓ)) -
              (w : TauCeti.W1p volume unitIntervalOpen 2))‖ := by congr 1; abel
      _ ≤ 2 / ((kSel ℓ : ℝ) + 1) := ((norm_add_le _ _).trans (add_le_add
          ((huSpec (kSel ℓ) ℓ).2.2.2.2.2.trans hk_le) (hφBound (kSel ℓ)).le)).trans_eq (by ring)
  have h2le : 2 / ((kSel ℓ : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hk_ge_K)
  have hlt : 2 / ((K : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    nlinarith [(div_lt_iff₀ hε).mp hK₀]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (hTri.trans h2le).trans_lt hlt

end ReluTestFunctionApproximation

/-! ### 4. Unconditional Discrete Minimizer Existence and Exact 1D Weak Solution -/

section DiscreteMinimizersAndExactSolution

/-- Nodal invariance of `feDeepRitzEnergy`: under the Kronecker property, replacing `v` by its
finite element nodal interpolant `S.interp v` leaves `feDeepRitzEnergy` unchanged. -/
theorem feDeepRitzEnergy_interp_eq {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof} (hK : S.IsKronecker)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (f v : EuclideanSpace ℝ (Fin d) → ℝ) :
    feDeepRitzEnergy hOmega S hLip f (S.interp v) = feDeepRitzEnergy hOmega S hLip f v := by
  have hW1p : S.interpW1p hOmega hLip (S.interp v) = S.interpW1p hOmega hLip v := by
    rw [LagrangeFESpace.interpW1p_def, LagrangeFESpace.interpW1p_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [S.interp_dofNode hK]
  have hProd : S.interp (fun y ↦ f y * S.interp v y) = S.interp (fun y ↦ f y * v y) := by
    ext x; rw [LagrangeFESpace.interp_def, LagrangeFESpace.interp_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [S.interp_dofNode hK]
  rw [feDeepRitzEnergy_def, feDeepRitzEnergy_def, hW1p, hProd]

/-- Unconditional existence of a global discrete minimizer `IsFEDeepRitzMinimizer` on any trial
family `V` containing `(unitIntervalLagrangeFE N).space` (with no parameter-box clipping). -/
theorem exists_isFEDeepRitzMinimizer_unitIntervalLagrangeFE (N : ℕ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    {V : Set (EuclideanSpace ℝ (Fin 1) → ℝ)}
    (hsub : ((unitIntervalLagrangeFE N).space : Set (EuclideanSpace ℝ (Fin 1) → ℝ)) ⊆ V) :
    ∃ uStar, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE N)
      (hasLipschitzBasisOn_unitIntervalLagrangeFE N) f V uStar := by
  let hLip := hasLipschitzBasisOn_unitIntervalLagrangeFE N
  have hK := isKronecker_unitIntervalLagrangeFE N
  have hK' := (LagrangeFESpace.isKronecker_iff (unitIntervalLagrangeFE N)).mp hK
  let lift (c : EuclideanSpace ℝ (Fin N)) : Vec1 → ℝ :=
    fun x ↦ ∑ i : Fin N, c i * (unitIntervalLagrangeFE N).basis i x
  have hlift_mem : ∀ c, lift c ∈ (unitIntervalLagrangeFE N).space := fun c ↦ by
    have heq : lift c = ∑ i : Fin N, c i • (unitIntervalLagrangeFE N).basis i := by
      ext x; simp [lift, Finset.sum_apply, Pi.smul_apply]
    rw [heq]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ ((unitIntervalLagrangeFE N).basis_mem_space i)
  have hlift_dof : ∀ (c : EuclideanSpace ℝ (Fin N)) (j : Fin N),
      lift c ((unitIntervalLagrangeFE N).dofNode j) = c j := fun c j ↦ by
    dsimp only [lift]; rw [Finset.sum_eq_single j]
    · rw [hK' j j]; simp
    · intro i _ hij; rw [hK' i j]; simp [hij]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  let T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] TauCeti.W1p volume unitIntervalOpen 2 :=
    { toFun := fun c ↦ ∑ i : Fin N, c i •
        (unitIntervalLagrangeFE N).basisW1p isBounded_unitIntervalOpen hLip i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hT_eq : ∀ c, (unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen hLip (lift c) =
      T c := fun c ↦ by
    rw [LagrangeFESpace.interpW1p_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hlift_dof]
  have hForc_eq : ∀ c : EuclideanSpace ℝ (Fin N),
      (∫ x in (unitIntervalOpen : Set Vec1),
        (unitIntervalLagrangeFE N).interp (fun y ↦ f y * lift c y) x) =
      ∑ i : Fin N, (f ((unitIntervalLagrangeFE N).dofNode i) * (1 / ((N : ℝ) + 1))) * c i :=
    fun c ↦ by
      simp_rw [LagrangeFESpace.interp_def, hlift_dof]
      rw [integral_finsetSum
        (f := fun i x ↦ f ((unitIntervalLagrangeFE N).dofNode i) * c i *
          (unitIntervalLagrangeFE N).basis i x) Finset.univ fun i _ ↦
        memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
          (continuousOn_const.mul (hLip i).choose_spec.continuousOn)
          isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
          subset_closure 1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_unitIntervalLagrangeFE_basis]; ring
  let E_vec (c : EuclideanSpace ℝ (Fin N)) : ℝ :=
    feDeepRitzEnergy isBounded_unitIntervalOpen (unitIntervalLagrangeFE N) hLip f (lift c)
  have hE_form : ∀ c, E_vec c = (1 / 2 : ℝ) * ‖TauCeti.W1p.gradientL (T c)‖ ^ 2 -
      ∑ i : Fin N, (f ((unitIntervalLagrangeFE N).dofNode i) * (1 / ((N : ℝ) + 1))) * c i :=
    fun c ↦ by
      dsimp only [E_vec]; rw [feDeepRitzEnergy_def, hT_eq, TauCeti.W1p.gradientL_apply, hForc_eq]
  have hE_cont : Continuous E_vec := by
    rw [funext hE_form]
    exact (continuous_const.mul ((TauCeti.W1p.gradientL.continuous.comp
      T.continuous_of_finiteDimensional).norm.pow 2)).sub
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
  have hE0 : E_vec 0 = 0 := by rw [hE_form, map_zero, map_zero, norm_zero]; simp
  have hball : (unitIntervalOpen : Set Vec1) ⊆ Metric.ball 0 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
    have hn : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    rw [hn, abs_of_pos hx'.1]; exact hx'.2
  let α : ℝ := 1 / (24 * ((N : ℝ) + 1))
  let B : ℝ := ∑ i : Fin N, |f ((unitIntervalLagrangeFE N).dofNode i)|
  have hα_pos : 0 < α := by positivity
  have hCoer : ∀ c : EuclideanSpace ℝ (Fin N), E_vec c ≤ 0 → ‖c‖ ≤ B / α := fun c hc0 ↦ by
    have hu0 := (unitIntervalLagrangeFE N).interpW1p_mem_w1p0Submodule isBounded_unitIntervalOpen
      hLip (vanishesOnFrontier_unitIntervalLagrangeFE N) (lift c)
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hu0
    have hvalSq : ‖TauCeti.W1p.value ((unitIntervalLagrangeFE N).interpW1p
          isBounded_unitIntervalOpen hLip (lift c))‖ ^ 2 ≤
        4 * ‖TauCeti.W1p.gradient ((unitIntervalLagrangeFE N).interpW1p
          isBounded_unitIntervalOpen hLip (lift c))‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hpoinc 2]
    have hmass := norm_value_interpW1p_unitIntervalLagrangeFE_sq N (lift c)
    simp_rw [hlift_dof] at hmass
    have hriesz := Matrix.mass_riesz_lower_poissonP1Mass N (fun i ↦ c i)
    rw [show dotProduct (fun i ↦ c i) (fun i ↦ c i) = ‖c‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq], ← hmass] at hriesz
    have hgradLow : α * ‖c‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient
        ((unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen hLip (lift c))‖ ^ 2 := by
      have hcomb := hriesz.trans hvalSq
      dsimp only [α]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hcomb; linarith
    have hForcLe : (∑ i : Fin N, (f ((unitIntervalLagrangeFE N).dofNode i) *
        (1 / ((N : ℝ) + 1))) * c i) ≤ B * ‖c‖ := by
      dsimp only [B]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hci : |c i| ≤ ‖c‖ := by simpa using PiLp.norm_apply_le c i
      have habs := le_abs_self
        ((f ((unitIntervalLagrangeFE N).dofNode i) * (1 / ((N : ℝ) + 1))) * c i)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] at habs
      exact habs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hci
        (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_one]))
    rw [hE_form] at hc0
    rw [hT_eq, ← TauCeti.W1p.gradientL_apply] at hgradLow
    rcases eq_or_lt_of_le (norm_nonneg c) with hc_zero | hc_pos
    · rw [← hc_zero]; positivity
    · rw [le_div_iff₀ hα_pos]; nlinarith
  obtain ⟨cStar, _, hcMin⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (B / α)
    |>.exists_isMinOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hE_cont.continuousOn
  have hcStar0 : E_vec cStar ≤ 0 :=
    (hcMin (Metric.mem_closedBall_self (by positivity))).trans_eq hE0
  have hcGlobal : ∀ c : EuclideanSpace ℝ (Fin N), E_vec cStar ≤ E_vec c := fun c ↦ by
    by_cases hle : ‖c‖ ≤ B / α
    · exact hcMin (by simpa using hle)
    · exact hcStar0.trans (le_of_not_gt fun hle0 ↦ hle (hCoer c hle0.le))
  refine ⟨lift cStar, (isFEDeepRitzMinimizer_iff _ _ _ _ _ _).mpr ⟨hsub (hlift_mem cStar), ?_⟩⟩
  intro v _
  change E_vec cStar ≤
    feDeepRitzEnergy isBounded_unitIntervalOpen (unitIntervalLagrangeFE N) hLip f v
  rw [← feDeepRitzEnergy_interp_eq isBounded_unitIntervalOpen hK hLip f v,
    show (unitIntervalLagrangeFE N).interp v =
      lift (WithLp.toLp 2 fun i ↦ v ((unitIntervalLagrangeFE N).dofNode i)) from
      funext fun x ↦ (unitIntervalLagrangeFE N).interp_def v x]
  exact hcGlobal _

/-- Unconditional existence of discrete Deep Ritz minimizers in `unitIntervalReluFamily ℓ` for every
`ℓ : ℕ` and every forcing `f`. -/
theorem exists_isFEDeepRitzMinimizer_unitIntervalReluFamily (ℓ : ℕ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∃ uStar, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE (ℓ + 1))
      (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) f (unitIntervalReluFamily ℓ) uStar :=
  exists_isFEDeepRitzMinimizer_unitIntervalLagrangeFE (ℓ + 1) f <| by
    rw [unitIntervalReluFamily_def]
    exact space_unitIntervalLagrangeFE_subset_annFunctionFamily (ℓ + 1) (by nlinarith)

/-- Exact 1D Dirichlet solution `u(x) = \sin(\pi x_0)` on `unitIntervalOpen = (0, 1)`. -/
noncomputable def unitIntervalExactFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin (Real.pi * x 0)

/-- Definitional expansion of `unitIntervalExactFun`. -/
lemma unitIntervalExactFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalExactFun x = Real.sin (Real.pi * x 0) := by rfl

/-- Exact 1D Poisson forcing `f(x) = \pi^2 \sin(\pi x_0)` corresponding to `unitIntervalExactFun`.
-/
noncomputable def unitIntervalForcingFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.pi ^ 2 * Real.sin (Real.pi * x 0)

/-- Definitional expansion of `unitIntervalForcingFun`. -/
lemma unitIntervalForcingFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalForcingFun x = Real.pi ^ 2 * Real.sin (Real.pi * x 0) := by rfl

/-- `unitIntervalExactFun` is `C^\infty` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_unitIntervalExactFun : ContDiff ℝ ∞ unitIntervalExactFun :=
  (contDiff_const.mul coord0CLM.contDiff).sin

/-- `unitIntervalForcingFun` is `C^\infty` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_unitIntervalForcingFun : ContDiff ℝ ∞ unitIntervalForcingFun :=
  contDiff_const.mul contDiff_unitIntervalExactFun

private lemma unitIntervalExactFun_frontier_eq_zero {x : Vec1}
    (hx : x ∈ frontier (unitIntervalOpen : Set Vec1)) : unitIntervalExactFun x = 0 := by
  rw [mem_frontier_unitIntervalOpen_iff] at hx
  rcases hx with hx0 | hx1
  · simp [unitIntervalExactFun_def, hx0]
  · simp [unitIntervalExactFun_def, hx1, Real.sin_pi]

/-- Embedding of `unitIntervalExactFun` into `H^1_0(0, 1)`. -/
noncomputable def unitIntervalExactW1p0 : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  ⟨w1pOfContDiff isBounded_unitIntervalOpen (contDiff_unitIntervalExactFun.of_le (by simp)),
    w1pOfContDiff_mem_w1p0Submodule isBounded_unitIntervalOpen
      (contDiff_unitIntervalExactFun.of_le (by simp))
      (fun _ hx ↦ unitIntervalExactFun_frontier_eq_zero hx)⟩

/-- Sobolev value of `unitIntervalExactW1p0` agrees a.e. on `(0, 1)` with `unitIntervalExactFun`. -/
@[simp] theorem value_unitIntervalExactW1p0_ae :
    (TauCeti.W1p.value (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2) :
      EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      unitIntervalExactFun :=
  value_w1pOfContDiff_ae isBounded_unitIntervalOpen _

private lemma gradient_unitIntervalExactW1p0_ae :
    (TauCeti.W1p.gradient (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2) :
      Vec1 → Vec1)
      =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] ∇ unitIntervalExactFun :=
  gradient_w1pOfContDiff_ae isBounded_unitIntervalOpen _

private lemma memLp_unitIntervalForcingFun :
    MemLp unitIntervalForcingFun 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact
    (contDiff_unitIntervalForcingFun.continuous.continuousOn
      (s := closure (unitIntervalOpen : Set Vec1)))
    isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
    subset_closure 2

/-- Forcing `unitIntervalForcingFun` embedded in `L^2(0, 1)`. -/
noncomputable def unitIntervalForcingLp :
    Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_unitIntervalForcingFun.toLp unitIntervalForcingFun

/-- `unitIntervalForcingLp` agrees a.e. on `(0, 1)` with `unitIntervalForcingFun`. -/
@[simp] theorem coeFn_unitIntervalForcingLp_ae :
    (unitIntervalForcingLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      unitIntervalForcingFun :=
  memLp_unitIntervalForcingFun.coeFn_toLp

/-- `unitIntervalExactW1p0` (`u(x) = \sin(\pi x_0)`) is the weak Dirichlet solution of
`-u'' = \pi^2 \sin(\pi x_0)` on `unitIntervalOpen = (0, 1)`. -/
theorem isWeakSolutionDirichlet_unitIntervalExactW1p0 :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 unitIntervalForcingLp
      unitIntervalExactW1p0 := by
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let g₀ : Vec1 → ℝ := fun x ↦ Real.pi * Real.cos (Real.pi * x 0)
  have hg₀_smooth : ContDiff ℝ ∞ g₀ :=
    contDiff_const.mul (contDiff_const.mul coord0CLM.contDiff).cos
  have hgrad_u : ∀ x : Vec1, ∇ unitIntervalExactFun x = WithLp.toLp 2 (fun _ ↦ g₀ x) := fun x ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    refine ((Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x
      (coord0CLM.hasFDerivAt.const_mul Real.pi)).congr_fderiv ?_
    ext w
    simp only [smul_apply, coord0CLM, PiLp.proj_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [g₀]; ring
  have hfderiv_g₀ : ∀ x : Vec1, fderiv ℝ g₀ x e₀ = -Real.pi ^ 2 * unitIntervalExactFun x :=
    fun x ↦ by
      have hc := (Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x
        (coord0CLM.hasFDerivAt.const_mul Real.pi)
      have hd : HasFDerivAt g₀ _ x := hc.const_mul Real.pi
      rw [hd.fderiv]
      simp [coord0CLM, e₀, unitIntervalExactFun_def, EuclideanSpace.single]; ring
  have h1 :=
    TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 1) (unitIntervalOpen : Set Vec1)
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  refine (TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff unitIntervalForcingLp
    unitIntervalExactW1p0).mpr fun φ ↦ ?_
  have hL : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2)
      (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) =
      ∫ x in (unitIntervalOpen : Set Vec1), lineDeriv ℝ (φ : Vec1 → ℝ) x e₀ • g₀ x := by
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
      gradient_unitIntervalExactW1p0_ae] with x hφ hx
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, hφ, hgrad_u x]
    have hl : (∇ (φ : Vec1 → ℝ) x) 0 = lineDeriv ℝ (φ : Vec1 → ℝ) x e₀ := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv (v := e₀),
        ← _root_.toDual_gradient, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_right]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [hl, smul_eq_mul, mul_comm]
  have hibp := ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := unitIntervalOpen) (hg₀_smooth.of_le (by simp)).contDiffOn).hasWeakLineDerivOn
    e₀).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hR : ∫ x in (unitIntervalOpen : Set Vec1), unitIntervalForcingLp x * (φ : Vec1 → ℝ) x =
      -∫ x, (φ : Vec1 → ℝ) x * (-Real.pi ^ 2 * unitIntervalExactFun x) := by
    have hcongr : ∫ x in (unitIntervalOpen : Set Vec1),
          unitIntervalForcingLp x * (φ : Vec1 → ℝ) x =
        ∫ x in (unitIntervalOpen : Set Vec1),
          (φ : Vec1 → ℝ) x • (Real.pi ^ 2 * unitIntervalExactFun x) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unitIntervalForcingLp_ae] with x hx
      rw [hx, unitIntervalForcingFun_def, unitIntervalExactFun_def, smul_eq_mul, mul_comm]
    rw [hcongr, TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ
      (w := fun x ↦ Real.pi ^ 2 * unitIntervalExactFun x), ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
  rw [hL, TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ e₀, hibp, hR]
  simp only [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply, _root_.toDual_gradient,
    hfderiv_g₀, smul_eq_mul]

/-- `unitIntervalExactW1p0` minimizes `dirichletEnergy unitIntervalForcingLp` over `H^1_0(0, 1)`. -/
theorem isMinOn_dirichletEnergy_unitIntervalExactW1p0 :
    IsMinOn (dirichletEnergy unitIntervalForcingLp)
      (TauCeti.w1p0Submodule volume unitIntervalOpen 2 :
        Set (TauCeti.W1p volume unitIntervalOpen 2))
      (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2) :=
  (isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet unitIntervalForcingLp
    unitIntervalExactW1p0).mpr isWeakSolutionDirichlet_unitIntervalExactW1p0

end DiscreteMinimizersAndExactSolution

end Papers.arxiv_2409_08362
