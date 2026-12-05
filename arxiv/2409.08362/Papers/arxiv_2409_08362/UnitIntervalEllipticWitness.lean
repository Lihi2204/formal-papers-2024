module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.JointNonVacuityWitnesses
public import Papers.arxiv_2409_08362.UnitIntervalQuadratureWitness

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete 1D Variable-Coefficient Elliptic Joint Non-Vacuity Witness

Concrete 1D variable-coefficient ReLU/midpoint-quadrature joint non-vacuity witness on
`unitIntervalOpen = (0, 1)` for Remark `\label{gen_ell_conv}` in Section 2.2 of
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- `unitVarForcingFun`, `unitVarForcingLp`, `isWeakSolutionDirichlet_unitIntervalExactW1p0_unitVar`:
  exact forcing `f(x) = -((1 + x_0^2) u')' + (1 + x_0) u` for `u(x) = \sin(\pi x_0)`.
- `feGeneralEllipticDeepRitzEnergy_interp_eq`,
  `exists_isFEGeneralEllipticDeepRitzMinimizer_unitIntervalReluFamily`: nodal invariance and
  unconditional existence of discrete ReLU minimizers for the midpoint-quadrature energy.
- `tendsto_feGeneralElliptic_minimizers_unitIntervalWitness`: parameter-free joint witness showing
  strong `L^2(0, 1)`, weak `H^1(0, 1)`, and energy convergence to `u(x) = \sin(\pi x_0)`.

## Main declarations

- `unitVarForcingFun`, `unitVarForcingFun_def`, `contDiff_unitVarForcingFun`
- `unitVarForcingLp`, `coeFn_unitVarForcingLp_ae`
- `isWeakSolutionDirichlet_unitIntervalExactW1p0_unitVar`
- `feGeneralEllipticDeepRitzEnergy_interp_eq`
- `exists_isFEGeneralEllipticDeepRitzMinimizer_unitIntervalReluFamily`
- `tendsto_feGeneralElliptic_minimizers_unitIntervalWitness`

## Source correspondence

- Remark `\label{gen_ell_conv}` in Section 2.2 of `DeepRitz_FE.tex`.

## Formalization notes

None (all bounds are proved directly under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private def coord0CLM''' : Vec1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

/-! ### Concrete 1D Variable-Coefficient Elliptic Joint Non-Vacuity Witness -/

section GeneralEllipticWitness

/-- Exact forcing `f(x) = -((1 + x_0^2) u')' + (1 + x_0) u` corresponding to
`u(x) = \sin(\pi x_0)` for `unitVarDiffusion` and `unitVarReaction`. -/
noncomputable def unitVarForcingFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ((1 + (x 0) ^ 2) * Real.pi ^ 2 + (1 + x 0)) * Real.sin (Real.pi * x 0) -
    2 * x 0 * Real.pi * Real.cos (Real.pi * x 0)

/-- Definitional expansion of `unitVarForcingFun`. -/
lemma unitVarForcingFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    unitVarForcingFun x =
      ((1 + (x 0) ^ 2) * Real.pi ^ 2 + (1 + x 0)) * Real.sin (Real.pi * x 0) -
        2 * x 0 * Real.pi * Real.cos (Real.pi * x 0) := by rfl

/-- `unitVarForcingFun` is `C^\infty` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_unitVarForcingFun : ContDiff ℝ ∞ unitVarForcingFun := by
  have h1 : ContDiff ℝ ∞ (fun x : Vec1 ↦ ((1 + (x 0) ^ 2) * Real.pi ^ 2 + (1 + x 0)) *
      Real.sin (Real.pi * x 0)) :=
    (((contDiff_const.add (coord0CLM'''.contDiff.pow 2)).mul contDiff_const).add
      (contDiff_const.add coord0CLM'''.contDiff)).mul (contDiff_const.mul coord0CLM'''.contDiff).sin
  have h2 : ContDiff ℝ ∞ (fun x : Vec1 ↦ 2 * x 0 * Real.pi * Real.cos (Real.pi * x 0)) :=
    (((contDiff_const.mul coord0CLM'''.contDiff).mul contDiff_const).mul
      (contDiff_const.mul coord0CLM'''.contDiff).cos)
  exact h1.sub h2

private lemma memLp_unitVarForcingFun :
    MemLp unitVarForcingFun 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact
    (contDiff_unitVarForcingFun.continuous.continuousOn
      (s := closure (unitIntervalOpen : Set Vec1)))
    isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
    subset_closure 2

/-- Forcing `unitVarForcingFun` embedded in `L^2(0, 1)`. -/
noncomputable def unitVarForcingLp :
    Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_unitVarForcingFun.toLp unitVarForcingFun

/-- `unitVarForcingLp` agrees a.e. on `(0, 1)` with `unitVarForcingFun`. -/
@[simp] theorem coeFn_unitVarForcingLp_ae :
    (unitVarForcingLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      unitVarForcingFun :=
  memLp_unitVarForcingFun.coeFn_toLp

private lemma uniformlyEllipticOn_unitVarDiffusion' :
    TauCeti.PDE.UniformlyEllipticOn
      (unitIntervalOpen : Set Vec1) unitVarDiffusion 1 2 := by
  rw [funext unitVarDiffusion_def]
  exact TauCeti.PDE.uniformlyEllipticOn_smul_one (unitIntervalOpen : Set Vec1)
    (fun x ↦ 1 + (x 0) ^ 2) one_pos (by norm_num) fun {x} hx ↦ by
      have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
      exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [hx'.1, hx'.2]⟩

private lemma aestronglyMeasurable_unitVarDiffusion' :
    AEStronglyMeasurable unitVarDiffusion
      (volume.restrict (unitIntervalOpen : Set Vec1)) := by
  rw [funext unitVarDiffusion_def]
  exact (((continuous_const.add (coord0CLM'''.continuous.pow 2)).measurable
    |>.stronglyMeasurable).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).aestronglyMeasurable

private lemma aestronglyMeasurable_unitVarReaction' :
    AEStronglyMeasurable unitVarReaction
      (volume.restrict (unitIntervalOpen : Set Vec1)) := by
  rw [funext unitVarReaction_def]
  exact (continuous_const.add coord0CLM'''.continuous).measurable.aestronglyMeasurable

private lemma memLp_unitVarCoeff' :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (unitVarDiffusion x)
      ((0 : Vec1 → Vec1) x) (unitVarReaction x)) ⊤
      (volume.restrict (unitIntervalOpen : Set Vec1)) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := unitIntervalOpen)
    (b := (0 : Vec1 → Vec1)) (Lam := 2) (beta := 0) (gamma := 2) (by norm_num)
    aestronglyMeasurable_unitVarDiffusion' aestronglyMeasurable_const
    aestronglyMeasurable_unitVarReaction'
    (fun _ hx eta xi ↦ uniformlyEllipticOn_unitVarDiffusion'.upper_bound hx eta xi)
    (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) fun x hx ↦ by
      have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
      rw [unitVarReaction_def, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx'.1])]
      linarith [hx'.2]

private lemma unitIntervalExactW1p0_eq_w1pOfContDiff :
    (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2) =
      w1pOfContDiff isBounded_unitIntervalOpen (contDiff_unitIntervalExactFun.of_le (by simp)) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  exact value_unitIntervalExactW1p0_ae.trans
    (value_w1pOfContDiff_ae isBounded_unitIntervalOpen _).symm

private noncomputable def unitVarFluxFun (x : Vec1) : ℝ :=
  (1 + (x 0) ^ 2) * (Real.pi * Real.cos (Real.pi * x 0))

private lemma contDiff_unitVarFluxFun : ContDiff ℝ ∞ unitVarFluxFun :=
  (contDiff_const.add (coord0CLM'''.contDiff.pow 2)).mul
    (contDiff_const.mul (contDiff_const.mul coord0CLM'''.contDiff).cos)

private lemma gradient_unitIntervalExactFun (x : Vec1) :
    ∇ unitIntervalExactFun x = WithLp.toLp 2 (fun _ ↦ Real.pi * Real.cos (Real.pi * x 0)) := by
  rw [funext unitIntervalExactFun_def]
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine ((Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x
    (coord0CLM'''.hasFDerivAt.const_mul Real.pi)).congr_fderiv ?_
  ext w
  simp only [smul_apply, coord0CLM''', PiLp.proj_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp; ring

private lemma fderiv_unitVarFluxFun_e0 (x : Vec1) :
    fderiv ℝ unitVarFluxFun x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      2 * x 0 * (Real.pi * Real.cos (Real.pi * x 0)) -
        (1 + (x 0) ^ 2) * (Real.pi ^ 2 * Real.sin (Real.pi * x 0)) := by
  have h1 : HasFDerivAt (fun y : Vec1 ↦ 1 + (y 0) ^ 2)
      ((2 * x 0) • (coord0CLM''' : Vec1 →L[ℝ] ℝ)) x := by
    have hp := ((coord0CLM'''.hasFDerivAt (x := x)).pow 2).const_add (1 : ℝ)
    exact hp.congr_fderiv (by ext w; simp [coord0CLM'''])
  have h2 : HasFDerivAt (fun y : Vec1 ↦ Real.pi * Real.cos (Real.pi * y 0))
      ((-Real.pi ^ 2 * Real.sin (Real.pi * x 0)) • (coord0CLM''' : Vec1 →L[ℝ] ℝ)) x := by
    have hc := ((Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x
      (coord0CLM'''.hasFDerivAt.const_mul Real.pi)).const_mul Real.pi
    refine hc.congr_fderiv ?_
    ext w; simp [coord0CLM''']; ring
  have hprod := h1.mul h2
  rw [show unitVarFluxFun = (fun y : Vec1 ↦ 1 + (y 0) ^ 2) *
      fun y : Vec1 ↦ Real.pi * Real.cos (Real.pi * y 0) from rfl, hprod.fderiv]
  simp [coord0CLM''', EuclideanSpace.single]; ring

private lemma energyFormH1_unitVar_exact_test (φ : 𝓓(unitIntervalOpen, ℝ)) :
    TauCeti.PDE.energyFormH1 unitVarDiffusion 0 unitVarReaction
      (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2)
      (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) =
      (∫ x in (unitIntervalOpen : Set Vec1),
        lineDeriv ℝ (φ : Vec1 → ℝ) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) •
          unitVarFluxFun x) +
        ∫ x in (unitIntervalOpen : Set Vec1),
          (φ : Vec1 → ℝ) x * (unitVarReaction x * unitIntervalExactFun x) := by
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hgrad_exact : (TauCeti.W1p.gradient (unitIntervalExactW1p0 : TauCeti.W1p volume
      unitIntervalOpen 2) : Vec1 → Vec1)
      =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] ∇ unitIntervalExactFun := by
    rw [unitIntervalExactW1p0_eq_w1pOfContDiff]
    exact gradient_w1pOfContDiff_ae isBounded_unitIntervalOpen _
  rw [TauCeti.PDE.energyFormH1_def]
  have hlineCont : Continuous (fun x : Vec1 ↦ lineDeriv ℝ (φ : Vec1 → ℝ) x e₀) := by
    have heq : (fun x : Vec1 ↦ lineDeriv ℝ (φ : Vec1 → ℝ) x e₀) =
        fun x ↦ fderiv ℝ (φ : Vec1 → ℝ) x e₀ := funext fun x ↦
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hInt1 : IntegrableOn (fun x : Vec1 ↦ lineDeriv ℝ (φ : Vec1 → ℝ) x e₀ • unitVarFluxFun x)
      (unitIntervalOpen : Set Vec1) volume :=
    memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
      (hlineCont.smul contDiff_unitVarFluxFun.continuous).continuousOn
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 1
  have hInt2_cont : Continuous (fun x : Vec1 ↦
      (φ : Vec1 → ℝ) x * (unitVarReaction x * unitIntervalExactFun x)) := by
    simp_rw [unitVarReaction_def]
    exact φ.contDiff.continuous.mul ((continuous_const.add coord0CLM'''.continuous).mul
      contDiff_unitIntervalExactFun.continuous)
  have hInt2 : IntegrableOn
      (fun x : Vec1 ↦ (φ : Vec1 → ℝ) x * (unitVarReaction x * unitIntervalExactFun x))
      (unitIntervalOpen : Set Vec1) volume :=
    memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
      hInt2_cont.continuousOn isBounded_unitIntervalOpen.isCompact_closure
      unitIntervalOpen.isOpen.measurableSet subset_closure 1
  rw [← integral_add hInt1 hInt2]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
    TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ,
    hgrad_exact, value_unitIntervalExactW1p0_ae] with x hφG hφV hxG hxV
  rw [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, TauCeti.PDE.jetField_apply]
  dsimp only
  rw [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ, hxG, hxV, hφG,
    hφV, gradient_unitIntervalExactFun x, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.massForm_apply, Pi.zero_apply,
    show TauCeti.PDE.driftForm (0 : Vec1) = 0 from by ext; simp,
    zero_apply, zero_apply, add_zero, unitVarDiffusion_def, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct, Fin.sum_univ_one]
  have hl : (∇ (φ : Vec1 → ℝ) x) 0 = lineDeriv ℝ (φ : Vec1 → ℝ) x e₀ := by
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv (v := e₀),
      ← _root_.toDual_gradient, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right]; simp
  simp only [smul_eq_mul, unitVarFluxFun, hl]
  ring

private lemma integral_unitVarForcing_test (φ : 𝓓(unitIntervalOpen, ℝ)) :
    ∫ x in (unitIntervalOpen : Set Vec1), unitVarForcingLp x * (φ : Vec1 → ℝ) x =
      (-∫ x, (φ : Vec1 → ℝ) x •
        fderiv ℝ unitVarFluxFun x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) +
        ∫ x, (φ : Vec1 → ℝ) x • (unitVarReaction x * unitIntervalExactFun x) := by
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hcongr : (∫ x in (unitIntervalOpen : Set Vec1), unitVarForcingLp x * (φ : Vec1 → ℝ) x) =
      ∫ x in (unitIntervalOpen : Set Vec1), (φ : Vec1 → ℝ) x • unitVarForcingFun x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitVarForcingLp_ae] with x hx
    rw [hx, smul_eq_mul, mul_comm]
  rw [hcongr, TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ (w := unitVarForcingFun),
    ← integral_neg]
  have hsupp : HasCompactSupport (φ : Vec1 → ℝ) := φ.hasCompactSupport
  have hIntA : Integrable (fun x : Vec1 ↦ -((φ : Vec1 → ℝ) x • fderiv ℝ unitVarFluxFun x e₀))
      volume := by
    have hc : Continuous (fun x : Vec1 ↦ -((φ : Vec1 → ℝ) x • fderiv ℝ unitVarFluxFun x e₀)) :=
      (φ.contDiff.continuous.smul
        ((contDiff_unitVarFluxFun.continuous_fderiv (by simp)).clm_apply continuous_const)).neg
    exact hc.integrable_of_hasCompactSupport ((hsupp.smul_right).neg)
  have hIntB_cont : Continuous
      (fun x : Vec1 ↦ (φ : Vec1 → ℝ) x • (unitVarReaction x * unitIntervalExactFun x)) := by
    simp_rw [smul_eq_mul, unitVarReaction_def]
    exact φ.contDiff.continuous.mul ((continuous_const.add coord0CLM'''.continuous).mul
      contDiff_unitIntervalExactFun.continuous)
  have hIntB : Integrable
      (fun x : Vec1 ↦ (φ : Vec1 → ℝ) x • (unitVarReaction x * unitIntervalExactFun x)) volume :=
    hIntB_cont.integrable_of_hasCompactSupport hsupp.smul_right
  rw [(integral_add hIntA hIntB).symm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [e₀]
  simp only [smul_eq_mul, fderiv_unitVarFluxFun_e0 x, unitVarForcingFun_def, unitVarReaction_def,
    unitIntervalExactFun_def]
  ring

/-- `unitIntervalExactW1p0` (`u(x) = \sin(\pi x_0)`) is the weak Dirichlet solution of the variable
elliptic problem `-((1 + x_0^2) u')' + (1 + x_0) u = unitVarForcingFun` on `(0, 1)`. -/
theorem isWeakSolutionDirichlet_unitIntervalExactW1p0_unitVar :
    TauCeti.PDE.IsWeakSolutionDirichlet unitVarDiffusion 0 unitVarReaction unitVarForcingLp
      unitIntervalExactW1p0 := by
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  refine (TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction memLp_unitVarCoeff'
    unitVarForcingLp unitIntervalExactW1p0).mpr fun φ ↦ ?_
  have hibp := ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := unitIntervalOpen) (contDiff_unitVarFluxFun.of_le (by simp)).contDiffOn).hasWeakLineDerivOn
    e₀).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hL2 : (∫ x in (unitIntervalOpen : Set Vec1),
        (φ : Vec1 → ℝ) x * (unitVarReaction x * unitIntervalExactFun x)) =
      ∫ x, (φ : Vec1 → ℝ) x • (unitVarReaction x * unitIntervalExactFun x) :=
    TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ
      (w := fun x ↦ unitVarReaction x * unitIntervalExactFun x)
  rw [energyFormH1_unitVar_exact_test φ,
    TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ e₀, hibp, hL2,
    integral_unitVarForcing_test φ]
  dsimp only [e₀]
  simp only [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply, _root_.toDual_gradient]

/-- Nodal invariance of `feGeneralEllipticDeepRitzEnergy` under the Kronecker property. -/
theorem feGeneralEllipticDeepRitzEnergy_interp_eq {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof} (hK : S.IsKronecker)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (Bh : TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    (f v : EuclideanSpace ℝ (Fin d) → ℝ) :
    feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f (S.interp v) =
      feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f v := by
  have hW1p : S.interpW1p hOmega hLip (S.interp v) = S.interpW1p hOmega hLip v := by
    rw [LagrangeFESpace.interpW1p_def, LagrangeFESpace.interpW1p_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [S.interp_dofNode hK]
  have hProd : S.interp (fun y ↦ f y * S.interp v y) = S.interp (fun y ↦ f y * v y) := by
    ext x; rw [LagrangeFESpace.interp_def, LagrangeFESpace.interp_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [S.interp_dofNode hK]
  rw [feGeneralEllipticDeepRitzEnergy_def, feGeneralEllipticDeepRitzEnergy_def, hW1p, hProd]

private lemma bilinear_sum_smul_self {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {N : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : Fin N → V) (c : Fin N → ℝ) :
    B (∑ i : Fin N, c i • u i) (∑ j : Fin N, c j • u j) =
      ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * B (u i) (u j) := by
  rw [map_sum]
  calc ∑ j : Fin N, B (∑ i : Fin N, c i • u i) (c j • u j)
      = ∑ j : Fin N, c j * B (∑ i : Fin N, c i • u i) (u j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]
    _ = ∑ j : Fin N, ∑ i : Fin N, (c i * c j) * B (u i) (u j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    _ = ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * B (u i) (u j) := Finset.sum_comm

/-- Unconditional existence of global discrete minimizers in `unitIntervalReluFamily ℓ` for the
1D variable-coefficient midpoint-quadrature elliptic training energy. -/
theorem exists_isFEGeneralEllipticDeepRitzMinimizer_unitIntervalReluFamily (ℓ : ℕ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∃ uStar, IsFEGeneralEllipticDeepRitzMinimizer isBounded_unitIntervalOpen
      (unitIntervalLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
      (unitMidpointBilinearForm (ℓ + 1)) f (unitIntervalReluFamily ℓ) uStar := by
  let N := ℓ + 1
  let S := unitIntervalLagrangeFE N
  let hLip := hasLipschitzBasisOn_unitIntervalLagrangeFE N
  have hK := isKronecker_unitIntervalLagrangeFE N
  have hK' := (LagrangeFESpace.isKronecker_iff S).mp hK
  let lift (c : EuclideanSpace ℝ (Fin N)) : Vec1 → ℝ := fun x ↦ ∑ i : Fin N, c i * S.basis i x
  have hlift_mem : ∀ c, lift c ∈ S.space := fun c ↦ by
    have heq : lift c = ∑ i : Fin N, c i • S.basis i := by
      ext x; simp [lift, Finset.sum_apply, Pi.smul_apply]
    rw [heq]; exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (S.basis_mem_space i)
  have hlift_dof : ∀ (c : EuclideanSpace ℝ (Fin N)) (j : Fin N), lift c (S.dofNode j) = c j :=
    fun c j ↦ by
      dsimp only [lift]; rw [Finset.sum_eq_single j]
      · rw [hK' j j]; simp
      · intro i _ hij; rw [hK' i j]; simp [hij]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
  let bW1p : Fin N → TauCeti.W1p volume unitIntervalOpen 2 := fun i ↦
    S.basisW1p isBounded_unitIntervalOpen hLip i
  let T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] TauCeti.W1p volume unitIntervalOpen 2 :=
    { toFun := fun c ↦ ∑ i : Fin N, c i • bW1p i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hT_eq : ∀ c, S.interpW1p isBounded_unitIntervalOpen hLip (lift c) = T c := fun c ↦ by
    rw [LagrangeFESpace.interpW1p_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hlift_dof]
  have hForc_eq : ∀ c : EuclideanSpace ℝ (Fin N),
      (∫ x in (unitIntervalOpen : Set Vec1), S.interp (fun y ↦ f y * lift c y) x) =
        ∑ i : Fin N, (f (S.dofNode i) * (1 / ((N : ℝ) + 1))) * c i := fun c ↦ by
    simp_rw [LagrangeFESpace.interp_def, hlift_dof]
    rw [integral_finsetSum
      (f := fun i x ↦ f (S.dofNode i) * c i * S.basis i x) Finset.univ fun i _ ↦
      memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
        (continuousOn_const.mul (hLip i).choose_spec.continuousOn)
        isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
        subset_closure 1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_unitIntervalLagrangeFE_basis]; ring
  let M_bil : Fin N → Fin N → ℝ := fun i j ↦ unitMidpointBilinearForm N (bW1p i) (bW1p j)
  have hBil_eq : ∀ c : EuclideanSpace ℝ (Fin N),
      unitMidpointBilinearForm N (T c) (T c) =
        ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * M_bil i j := fun c ↦
    bilinear_sum_smul_self (unitMidpointBilinearForm N) bW1p (fun i ↦ c i)
  let E_vec (c : EuclideanSpace ℝ (Fin N)) : ℝ :=
    feGeneralEllipticDeepRitzEnergy isBounded_unitIntervalOpen S hLip (unitMidpointBilinearForm N) f
      (lift c)
  have hE_form : ∀ c, E_vec c =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, (c i * c j) * M_bil i j) -
        ∑ i : Fin N, (f (S.dofNode i) * (1 / ((N : ℝ) + 1))) * c i := fun c ↦ by
    dsimp only [E_vec]
    rw [feGeneralEllipticDeepRitzEnergy_def, hT_eq, hBil_eq, hForc_eq]
  have hE_cont : Continuous E_vec := by
    rw [funext hE_form]
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).mul
          continuous_const)).sub
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
  have hE0 : E_vec 0 = 0 := by simp [hE_form, PiLp.zero_apply]
  let α : ℝ := 1 / (12 * ((N : ℝ) + 1))
  let B : ℝ := ∑ i : Fin N, |f (S.dofNode i)|
  have hα_pos : 0 < α := by positivity
  have hCoerc : ∀ c : EuclideanSpace ℝ (Fin N), E_vec c ≤ 0 → ‖c‖ ≤ B / α := fun c hc0 ↦ by
    have hcoercB := ((isDiscreteEllipticCoercive_iff isBounded_unitIntervalOpen S hLip
      (unitMidpointBilinearForm N) (1 / 2)).mp
        (isDiscreteEllipticCoercive_unitMidpointBilinearForm N)).2 (T c)
          (hT_eq c ▸ S.interpW1p_mem_spaceW1p isBounded_unitIntervalOpen hLip (lift c))
    have hmass := norm_value_interpW1p_unitIntervalLagrangeFE_sq N (lift c)
    have hlift_fn : (fun i : Fin N ↦ lift c ((unitIntervalLagrangeFE N).dofNode i)) =
        fun i ↦ c i := funext (hlift_dof c)
    rw [hlift_fn] at hmass
    have hriesz := Matrix.mass_riesz_lower_poissonP1Mass N (fun i ↦ c i)
    rw [show dotProduct (fun i ↦ c i) (fun i ↦ c i) = ‖c‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq],
      ← hmass, hT_eq] at hriesz
    have hvalLe : ‖TauCeti.W1p.value (T c)‖ ^ 2 ≤ ‖T c‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.gradient (T c)‖]
    have hB_low : α * ‖c‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * M_bil i j := by
      rw [← hBil_eq c]
      have hcomb := hriesz.trans hvalLe
      have hc1 :
          (1 / 4 : ℝ) * ‖T c‖ ^ 2 ≤ (1 / 2 : ℝ) * unitMidpointBilinearForm N (T c) (T c) := by
        linarith
      have hc2 : α * ‖c‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖T c‖ ^ 2 := by
        dsimp only [α]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hcomb; linarith
      exact hc2.trans hc1
    have hForcLe : (∑ i : Fin N, (f (S.dofNode i) * (1 / ((N : ℝ) + 1))) * c i) ≤ B * ‖c‖ := by
      dsimp only [B]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hci : |c i| ≤ ‖c‖ := by simpa using PiLp.norm_apply_le c i
      have habs := le_abs_self ((f (S.dofNode i) * (1 / ((N : ℝ) + 1))) * c i)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] at habs
      exact habs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hci
        (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_one]))
    rw [hE_form] at hc0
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
    · exact hcStar0.trans (le_of_not_gt fun hle0 ↦ hle (hCoerc c hle0.le))
  have hsub : ((unitIntervalLagrangeFE N).space : Set (Vec1 → ℝ)) ⊆ unitIntervalReluFamily ℓ := by
    rw [unitIntervalReluFamily_def]
    exact space_unitIntervalLagrangeFE_subset_annFunctionFamily N (by dsimp only [N]; nlinarith)
  refine ⟨lift cStar, (isFEGeneralEllipticDeepRitzMinimizer_iff _ _ _ _ _ _ _).mpr
    ⟨hsub (hlift_mem cStar), fun v _ ↦ ?_⟩⟩
  change E_vec cStar ≤ feGeneralEllipticDeepRitzEnergy isBounded_unitIntervalOpen S hLip
    (unitMidpointBilinearForm N) f v
  rw [← feGeneralEllipticDeepRitzEnergy_interp_eq isBounded_unitIntervalOpen hK hLip
      (unitMidpointBilinearForm N) f v,
    show S.interp v = lift (WithLp.toLp 2 fun i ↦ v (S.dofNode i)) from
      funext fun x ↦ S.interp_def v x]
  exact hcGlobal _

/-- Parameter-free 1D joint non-vacuity witness for Remark `\label{gen_ell_conv}`: ReLU discrete
minimizers with midpoint quadrature for `-((1 + x_0^2) u')' + (1 + x_0) u = f` converge
strongly in `L^2(0, 1)`, weakly in `H^1(0, 1)`, and in energy to `u(x) = \sin(\pi x_0)`. -/
theorem tendsto_feGeneralElliptic_minimizers_unitIntervalWitness :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ ℓ, IsFEGeneralEllipticDeepRitzMinimizer isBounded_unitIntervalOpen
        (unitIntervalLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
        (unitMidpointBilinearForm (ℓ + 1)) unitVarForcingFun (unitIntervalReluFamily ℓ)
        (uSeq ℓ)) ∧
      Filter.Tendsto (fun ℓ ↦ TauCeti.W1p.value ((unitIntervalLagrangeFE (ℓ + 1)).interpW1p
          isBounded_unitIntervalOpen (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
          (uSeq ℓ)))
        Filter.atTop
        (𝓝 (TauCeti.W1p.value (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2))) ∧
      Filter.Tendsto (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume unitIntervalOpen 2)
          ((unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) (uSeq ℓ)))
        Filter.atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume unitIntervalOpen 2)
          (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2))) ∧
      Filter.Tendsto (fun ℓ ↦ feGeneralEllipticDeepRitzEnergy isBounded_unitIntervalOpen
          (unitIntervalLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
          (unitMidpointBilinearForm (ℓ + 1)) unitVarForcingFun (uSeq ℓ))
        Filter.atTop
        (𝓝 (generalEllipticEnergy unitVarDiffusion unitVarReaction unitVarForcingLp
          (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2))) := by
  classical
  let uSeq : ℕ → Vec1 → ℝ := fun ℓ ↦
    (exists_isFEGeneralEllipticDeepRitzMinimizer_unitIntervalReluFamily ℓ
      unitVarForcingFun).choose
  have hMin : ∀ ℓ, IsFEGeneralEllipticDeepRitzMinimizer isBounded_unitIntervalOpen
      (unitIntervalLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
      (unitMidpointBilinearForm (ℓ + 1)) unitVarForcingFun (unitIntervalReluFamily ℓ)
      (uSeq ℓ) := fun ℓ ↦
    (exists_isFEGeneralEllipticDeepRitzMinimizer_unitIntervalReluFamily ℓ
      unitVarForcingFun).choose_spec
  let u1Exact : TauCeti.W1p volume unitIntervalOpen 2 :=
    (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2)
  let u1Wkp : TauCeti.Wkp volume unitIntervalOpen 2 1 := u1Exact
  let D_fun : Vec1 → TauCeti.IteratedGradient Vec1 1 := fderiv ℝ (∇ unitIntervalExactFun)
  have hGradSmooth : ContDiff ℝ ∞ (∇ unitIntervalExactFun) :=
    contDiff_unitIntervalExactFun.gradient_right (m := ∞) (by simp)
  have hD_cont : Continuous D_fun := hGradSmooth.continuous_fderiv (by simp)
  have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
  have hmemD : MemLp D_fun 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hD_cont.continuousOn
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 2
  have hgrad_exact : (TauCeti.W1p.gradient u1Exact : Vec1 → Vec1)
      =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] ∇ unitIntervalExactFun := by
    dsimp only [u1Exact]
    rw [unitIntervalExactW1p0_eq_w1pOfContDiff]
    exact gradient_w1pOfContDiff_ae isBounded_unitIntervalOpen _
  have hweak2 : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
      (TauCeti.Wkp.iteratedGradient 0 u1Wkp) (hmemD.toLp D_fun) := by
    have hw : TauCeti.HasWeakFDerivOn volume unitIntervalOpen (∇ unitIntervalExactFun) D_fun :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hD_cont.continuousOn).locallyIntegrableOn unitIntervalOpen.isOpen.measurableSet)
        fun x _ ↦ (hGradSmooth.differentiable (by simp) x)
    rw [TauCeti.Wkp.iteratedGradient_zero u1Wkp]
    exact (hw.congr_ae hgrad_exact.symm).congr_ae_deriv hmemD.coeFn_toLp.symm
  let u2Exact : TauCeti.Wkp volume unitIntervalOpen 2 2 :=
    TauCeti.Wkp.mk 0 u1Wkp (hmemD.toLp D_fun) hweak2
  have hRep2 : HasSobolevRep unitIntervalOpen 2 2 unitIntervalExactFun u2Exact := by
    rw [hasSobolevRep_iff]
    refine ⟨contDiff_unitIntervalExactFun.continuous.continuousOn, ?_⟩
    rw [show TauCeti.Wkp.value 2 u2Exact = TauCeti.Wkp.value 1 u1Wkp from
        TauCeti.Wkp.value_mk 0 _ _ _,
      TauCeti.Wkp.value_one]
    exact value_unitIntervalExactW1p0_ae
  let uRec : ℕ → Vec1 → ℝ := fun ℓ ↦ (unitIntervalLagrangeFE (ℓ + 1)).interp unitIntervalExactFun
  have huRec_mem : ∀ ℓ, uRec ℓ ∈ unitIntervalReluFamily ℓ := fun ℓ ↦ by
    rw [unitIntervalReluFamily_def]
    exact space_unitIntervalLagrangeFE_subset_annFunctionFamily (ℓ + 1) (by nlinarith)
      ((unitIntervalLagrangeFE (ℓ + 1)).interp_mem_space unitIntervalExactFun)
  have huRec_H1 : Filter.Tendsto
      (fun ℓ ↦ (unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) (uRec ℓ))
      Filter.atTop (𝓝 u1Exact) := by
    rw [Metric.tendsto_atTop]
    have hBound : Filter.Tendsto
        (fun ℓ : ℕ ↦ 2 * (1 / (((ℓ + 1 : ℕ) : ℝ) + 1)) * wkpSeminorm 1 u2Exact)
        Filter.atTop (𝓝 0) := by
      have hrate : Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / (((ℓ + 1 : ℕ) : ℝ) + 1))
          Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hrate).mul_const _
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hBound ε hε
    refine ⟨M, fun ℓ hℓ ↦ ?_⟩
    have hIntEq : (unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) (uRec ℓ) =
        (unitIntervalFullLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE (ℓ + 1)) unitIntervalExactFun := by
      have h1 : (unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) (uRec ℓ) =
          (unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) unitIntervalExactFun := by
        rw [LagrangeFESpace.interpW1p_def, LagrangeFESpace.interpW1p_def]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [uRec]
          rw [(unitIntervalLagrangeFE (ℓ + 1)).interp_dofNode
            (isKronecker_unitIntervalLagrangeFE (ℓ + 1))]
      have h2 := interpW1p_unitIntervalFullLagrangeFE_sub (ℓ + 1) unitIntervalExactFun
      have hx0 : unitIntervalExactFun 0 = 0 := by simp [unitIntervalExactFun_def]
      have hx1 : unitIntervalExactFun (WithLp.toLp 2 fun _ ↦ 1) = 0 := by
        simp [unitIntervalExactFun_def, Real.sin_pi]
      rw [hx0, hx1, zero_smul, zero_smul, add_zero, sub_eq_zero] at h2
      exact h1.trans h2.symm
    have hFO : TauCeti.Wkp.firstOrder 1 u2Exact = u1Exact :=
      (TauCeti.Wkp.firstOrder_one u2Exact).trans (TauCeti.Wkp.lowerOrder_mk 0 u1Wkp _ hweak2)
    have hFE := norm_firstOrder_sub_interpW1p_unitIntervalFull_le (ℓ + 1) hRep2
    rw [hFO, ← hIntEq] at hFE
    have hm := hM ℓ hℓ
    have hnn : 0 ≤ 2 * (1 / (((ℓ + 1 : ℕ) : ℝ) + 1)) * wkpSeminorm 1 u2Exact := by
      rw [wkpSeminorm_def]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm
    rw [dist_comm, dist_eq_norm]
    exact hFE.trans_lt hm
  have hB_coerc : ∀ w ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2,
      (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 unitVarDiffusion 0 unitVarReaction w w :=
    fun w _ ↦ by
      have hlow :=
        TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound
          (b := (0 : Vec1 → Vec1)) uniformlyEllipticOn_unitVarDiffusion'
          aestronglyMeasurable_unitVarDiffusion' aestronglyMeasurable_const
          aestronglyMeasurable_unitVarReaction' (beta := 0) (gamma := 2) (delta := 1)
          (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
          (fun x hx ↦ by
            have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
            rw [unitVarReaction_def, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx'.1])]
            linarith [hx'.2])
          (fun x hx ↦ by
            have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
            linarith [hx'.1, unitVarReaction_def x]) w
      rwa [show min ((1 : ℝ) / 2) (1 - 0 ^ 2 / (2 * 1)) = 1 / 2 by norm_num] at hlow
  have hConv := tendsto_feGeneralElliptic_minimizers
    isBounded_unitIntervalOpen
    (fun ℓ ↦ vanishesOnFrontier_unitIntervalLagrangeFE (ℓ + 1))
    memLp_unitVarCoeff'
    (Filter.Eventually.of_forall fun x ↦ by
      rw [unitVarDiffusion_def]; exact Matrix.IsSymm.smul Matrix.isSymm_one _)
    (by norm_num : (0 : ℝ) < 1 / 2)
    hB_coerc
    (fun ℓ ↦ isDiscreteEllipticCoercive_unitMidpointBilinearForm (ℓ + 1))
    hasEllipticQuadratureDiagConsistency_unitMidpoint
    (fun ℓ ↦ hasNodalL1ToL2Bound_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ unitIntervalNodalSupport (ℓ + 1))
    (fun ℓ i ↦ diam_unitIntervalNodalSupport_le (ℓ + 1) i)
    (tendsto_unitIntervalSupportBound.comp (Filter.tendsto_add_atTop_nat 1))
    contDiff_unitVarForcingFun.continuous.continuousOn
    coeFn_unitVarForcingLp_ae
    isWeakSolutionDirichlet_unitIntervalExactW1p0_unitVar
    huRec_mem
    huRec_H1
    hMin
  exact ⟨uSeq, hMin, hConv.1, hConv.2.1, hConv.2.2⟩

end GeneralEllipticWitness

end Papers.arxiv_2409_08362
