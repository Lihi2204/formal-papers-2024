module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Antoine P. Leeman, Franca
   Hoffmann, "Convex Constrained Controller Synthesis for Evolution Equations",
   arXiv:2410.02658, https://arxiv.org/abs/2410.02658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.DomainCompactness.Basic
public import PaperLib.Analysis.Sobolev.FourierPlancherel
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2410_02658.Dynamics
public import Papers.arxiv_2410_02658.FourierImplementation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# PDE and Integral Dynamics Examples, Constrained SLS Convexity, and Parallel Synthesis

Lean 4 formalization under standard Lean axioms of the infinite-dimensional PDE and integral
dynamics examples (Section 2.2 Example 2), constrained closed-loop convexity and Boltzmann locality
constraints (Section 3.3), and disturbance- / $xuy$-parallelizable synthesis (Sections 3.4 & 4) from
Lauren Conger, Antoine P. Leeman, and Franca Hoffmann, *Convex Constrained Controller Synthesis for
Evolution Equations* (`arXiv:2410.02658`), with measure-restriction bridges
`restrict_top_real_volume_eq` and `restrict_univ_real_volume_eq`. See
`README.md#formalization-notes` for the $L^1$ vs $L^2$ convolution kernel domain correction in
Example 2.
-/

@[expose] public section

namespace Papers.arxiv_2410_02658

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Example 2: Whole-line $H^1(\mathbb{R}) \subseteq L^2(\mathbb{R})$ advection-convolution -/

/-- Whole-line real Hilbert space $L^2(\mathbb{R})$ equipped with Lebesgue measure. -/
abbrev L2Real : Type := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- Restriction of Lebesgue measure on $\mathbb{R}$ to `(⊤ : Opens ℝ)` equals `volume`. -/
theorem restrict_top_real_volume_eq :
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = MeasureTheory.volume := by
  rw [TopologicalSpace.Opens.coe_top, MeasureTheory.Measure.restrict_univ]

/-- Restriction of Lebesgue measure on $\mathbb{R}$ to `Set.univ` equals `volume`. -/
theorem restrict_univ_real_volume_eq :
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.univ : Set ℝ) =
      MeasureTheory.volume := MeasureTheory.Measure.restrict_univ

/-- Linear embedding $H^1(\mathbb{R}) \to L^2(\mathbb{R})$ transporting `TauCeti.W1p.valueL`. -/
def w12ValueToL2 :
    TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 →ₗ[ℝ] L2Real :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    restrict_top_real_volume_eq).toLinearEquiv.toLinearMap.comp TauCeti.W1p.valueL.toLinearMap

/-- Definitional formula for `w12ValueToL2`. -/
theorem w12ValueToL2_def (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    w12ValueToL2 u = TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_volume_eq
      (TauCeti.W1p.value u) := by
  rw [w12ValueToL2, LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, TauCeti.W1p.valueL_apply]

/-- Pointwise representative identity for `w12ValueToL2`. -/
theorem coeFn_w12ValueToL2
    (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) (x : ℝ) :
    (w12ValueToL2 u : ℝ → ℝ) x = TauCeti.W1p.value u x := by
  rw [w12ValueToL2_def]; exact TauCeti.coeFn_castLpₗᵢ _ _ x

/-- `w12ValueToL2` preserves the $L^2(\mathbb{R})$ norm of `TauCeti.W1p.value`. -/
theorem norm_w12ValueToL2 (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    ‖w12ValueToL2 u‖ = ‖TauCeti.W1p.value u‖ := by
  rw [w12ValueToL2_def]; exact LinearIsometryEquiv.norm_map _ _

/-- `w12ValueToL2` is injective on $H^1(\mathbb{R})$ by uniqueness of weak derivatives. -/
theorem w12ValueToL2_injective : Function.Injective w12ValueToL2 := fun _ _ huv ↦ by
  rw [w12ValueToL2_def, w12ValueToL2_def] at huv
  exact TauCeti.W1p.ext_value ((TauCeti.castLpₗᵢ restrict_top_real_volume_eq).injective huv)

/-- Linear weak-derivative map $\partial_z : H^1(\mathbb{R}) \to L^2(\mathbb{R})$. -/
def w12GradToL2 : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 →ₗ[ℝ] L2Real :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    restrict_top_real_volume_eq).toLinearEquiv.toLinearMap.comp TauCeti.W1p.gradientL.toLinearMap

/-- Definitional formula for `w12GradToL2`. -/
theorem w12GradToL2_def (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    w12GradToL2 u = TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_volume_eq
      (TauCeti.W1p.gradient u) := by
  rw [w12GradToL2, LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, TauCeti.W1p.gradientL_apply]

/-- Pointwise representative identity for `w12GradToL2`. -/
theorem coeFn_w12GradToL2 (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2)
    (x : ℝ) : (w12GradToL2 u : ℝ → ℝ) x = TauCeti.W1p.gradient u x := by
  rw [w12GradToL2_def]; exact TauCeti.coeFn_castLpₗᵢ _ _ x

/-- `w12GradToL2` preserves the $L^2(\mathbb{R})$ norm of `TauCeti.W1p.gradient`. -/
theorem norm_w12GradToL2 (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    ‖w12GradToL2 u‖ = ‖TauCeti.W1p.gradient u‖ := by
  rw [w12GradToL2_def]; exact LinearIsometryEquiv.norm_map _ _

/-- Genuine first-order Sobolev domain $H^1(\mathbb{R}) \subseteq L^2(\mathbb{R})$. -/
def sobolevH1Domain : Submodule ℝ L2Real := LinearMap.range w12ValueToL2

/-- Definitional unfolding of `sobolevH1Domain`. -/
theorem sobolevH1Domain_def : sobolevH1Domain = LinearMap.range w12ValueToL2 := rfl

/-- Membership in `sobolevH1Domain` holds iff `f` is the `L2Real` value of some `W1p` element. -/
@[simp, grind =] theorem mem_sobolevH1Domain {f : L2Real} :
    f ∈ sobolevH1Domain ↔
      ∃ u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2,
        w12ValueToL2 u = f := LinearMap.mem_range

/-- Every `w12ValueToL2 u` belongs to `sobolevH1Domain`. -/
theorem w12ValueToL2_mem_sobolevH1Domain
    (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    w12ValueToL2 u ∈ sobolevH1Domain := ⟨u, rfl⟩

/-- Every real Schwartz function embeds into `sobolevH1Domain`. -/
theorem schwartz_toLp_mem_sobolevH1Domain (φ : SchwartzMap ℝ ℝ) :
    φ.toLp 2 MeasureTheory.volume ∈ sobolevH1Domain := by
  refine ⟨SchwartzMap.realToW1p φ, Lp.ext ?_⟩
  filter_upwards [SchwartzMap.coeFn_value_realToW1p_ae φ,
    φ.coeFn_toLp 2 MeasureTheory.volume] with x hx1 hx2
  rw [coeFn_w12ValueToL2, hx1, hx2]

/-- Jump-indicator element $1_{(0, 1)} \in L^2(\mathbb{R})$. -/
def indicatorIooLp : L2Real :=
  TauCeti.W1p.memLp_two_indicator_Ioo.toLp (Set.indicator (Set.Ioo (0 : ℝ) 1) fun _ ↦ (1 : ℝ))

/-- Almost everywhere on $\mathbb{R}$, `indicatorIooLp` equals $1_{(0, 1)}$. -/
theorem coeFn_indicatorIooLp_ae : (indicatorIooLp : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
    Set.indicator (Set.Ioo (0 : ℝ) 1) fun _ ↦ (1 : ℝ) :=
  TauCeti.W1p.memLp_two_indicator_Ioo.coeFn_toLp

/-- The jump indicator $1_{(0, 1)} \in L^2(\mathbb{R})$ does not belong to $H^1(\mathbb{R})$. -/
theorem indicatorIooLp_notMem_sobolevH1Domain : indicatorIooLp ∉ sobolevH1Domain := by
  rw [mem_sobolevH1Domain]; rintro ⟨u, hu⟩
  refine TauCeti.W1p.not_exists_w1p_value_ae_indicator_Ioo ⟨u, ?_⟩
  have hval : (w12ValueToL2 u : ℝ → ℝ) =ᵐ[MeasureTheory.volume] indicatorIooLp := by rw [hu]
  filter_upwards [hval, coeFn_indicatorIooLp_ae] with x hx1 hx2
  rw [← coeFn_w12ValueToL2, hx1, hx2]

/-- `sobolevH1Domain` is strictly smaller than $L^2(\mathbb{R})$ (`sobolevH1Domain < ⊤`). -/
theorem sobolevH1Domain_lt_top : sobolevH1Domain < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ indicatorIooLp_notMem_sobolevH1Domain (htop ▸ Submodule.mem_top)

/-- `sobolevH1Domain` is dense in $L^2(\mathbb{R})$. -/
theorem dense_sobolevH1Domain : Dense (sobolevH1Domain : Set L2Real) := by
  let iso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_volume_eq
  refine (iso.surjective.denseRange.comp
    (TauCeti.W1p0.denseRange_valueL_two (mu := MeasureTheory.volume)
      (Omega := (⊤ : TopologicalSpace.Opens ℝ))) iso.continuous).mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨(w : TauCeti.W1p MeasureTheory.volume ⊤ 2), by
    rw [Function.comp_apply, TauCeti.W1p0.valueL_apply, w12ValueToL2_def]⟩

/-- Unbounded weak differentiation operator $\partial_z$ on $H^1(\mathbb{R}) \subseteq
L^2(\mathbb{R})$. -/
def weakDerivOp : L2Real →ₗ.[ℝ] L2Real where
  domain := sobolevH1Domain
  toFun := w12GradToL2.comp
    (LinearEquiv.ofInjective w12ValueToL2 w12ValueToL2_injective).symm.toLinearMap

/-- The domain of `weakDerivOp` is `sobolevH1Domain`. -/
@[simp] theorem weakDerivOp_domain : weakDerivOp.domain = sobolevH1Domain := rfl

/-- Evaluating `weakDerivOp` on `w12ValueToL2 u` yields `w12GradToL2 u`. -/
@[grind =] theorem weakDerivOp_apply_w12ValueToL2
    (u : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    weakDerivOp ⟨w12ValueToL2 u, w12ValueToL2_mem_sobolevH1Domain u⟩ = w12GradToL2 u :=
  congrArg w12GradToL2 (w12ValueToL2_injective
    (LinearEquiv.ofInjective_symm_apply (f := w12ValueToL2) ⟨w12ValueToL2 u, ⟨u, rfl⟩⟩))

/-- Negated differentiation operator $A = -\partial_z$ on $\mathscr{D}(A) = H^1(\mathbb{R})$. -/
def negWeakDerivOp : L2Real →ₗ.[ℝ] L2Real := -weakDerivOp

/-- Definitional unfolding of `negWeakDerivOp`. -/
theorem negWeakDerivOp_def : negWeakDerivOp = -weakDerivOp := rfl

/-- The domain of `negWeakDerivOp` is `sobolevH1Domain`. -/
@[simp] theorem negWeakDerivOp_domain : negWeakDerivOp.domain = sobolevH1Domain := rfl

/-- Pointwise evaluation of `negWeakDerivOp`. -/
@[simp, grind =] theorem negWeakDerivOp_apply (f : sobolevH1Domain) :
    negWeakDerivOp f = -weakDerivOp f := rfl

/-- `negWeakDerivOp` is densely defined on $L^2(\mathbb{R})$. -/
theorem dense_negWeakDerivOp_domain : Dense (negWeakDerivOp.domain : Set L2Real) :=
  dense_sobolevH1Domain

private lemma inner_dirDerivComplexLp_one_toComplexLp
    (u f : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    ⟪TauCeti.W1p.dirDerivComplexLp u (1 : ℝ), TauCeti.W1p.toComplexLp f⟫_ℂ =
      (⟪w12GradToL2 u, w12ValueToL2 f⟫_ℝ : ℂ) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.coeFn_dirDerivComplexLp_ae u (1 : ℝ),
    TauCeti.W1p.coeFn_toComplexLp_ae f] with x hdu hf
  rw [hdu, hf, coeFn_w12GradToL2, coeFn_w12ValueToL2]
  simp [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]

private lemma inner_w12GradToL2_eq_neg
    (u₀ f₀ : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    ⟪w12GradToL2 u₀, w12ValueToL2 f₀⟫_ℝ = -⟪w12ValueToL2 u₀, w12GradToL2 f₀⟫_ℝ := by
  suffices hsum : ⟪w12GradToL2 u₀, w12ValueToL2 f₀⟫_ℝ +
      ⟪w12ValueToL2 u₀, w12GradToL2 f₀⟫_ℝ = 0 by linarith
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, Complex.ofReal_add, ← inner_dirDerivComplexLp_one_toComplexLp u₀ f₀]
  have hsym : (⟪w12ValueToL2 u₀, w12GradToL2 f₀⟫_ℝ : ℂ) =
      ⟪TauCeti.W1p.toComplexLp u₀, TauCeti.W1p.dirDerivComplexLp f₀ (1 : ℝ)⟫_ℂ := by
    rw [← Complex.conj_ofReal (⟪w12ValueToL2 u₀, w12GradToL2 f₀⟫_ℝ), real_inner_comm,
      ← inner_dirDerivComplexLp_one_toComplexLp f₀ u₀, inner_conj_symm]
  rw [hsym,
    ← Lp.inner_bochnerPlancherelEquiv (TauCeti.W1p.dirDerivComplexLp u₀ (1 : ℝ))
      (TauCeti.W1p.toComplexLp f₀),
    ← Lp.inner_bochnerPlancherelEquiv (TauCeti.W1p.toComplexLp u₀)
      (TauCeti.W1p.dirDerivComplexLp f₀ (1 : ℝ)),
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_add (MeasureTheory.L2.integrable_inner _ _) (MeasureTheory.L2.integrable_inner _ _)]
  have hae : (fun ξ : ℝ ↦
      ⟪Lp.bochnerPlancherelEquiv ℝ ℂ (TauCeti.W1p.dirDerivComplexLp u₀ (1 : ℝ)) ξ,
        Lp.bochnerPlancherelEquiv ℝ ℂ (TauCeti.W1p.toComplexLp f₀) ξ⟫_ℂ +
      ⟪Lp.bochnerPlancherelEquiv ℝ ℂ (TauCeti.W1p.toComplexLp u₀) ξ,
        Lp.bochnerPlancherelEquiv ℝ ℂ (TauCeti.W1p.dirDerivComplexLp f₀ (1 : ℝ)) ξ⟫_ℂ) =ᵐ[
      MeasureTheory.volume] 0 := by
    filter_upwards [TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u₀ (1 : ℝ),
      TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae f₀ (1 : ℝ)] with ξ hξu hξf
    dsimp only [Pi.add_apply, Pi.zero_apply]; rw [hξu, hξf]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [integral_congr_ae hae]; simp

/-- Whole-line integration by parts on $H^1(\mathbb{R})$:
$\langle \partial_z u, f \rangle_{L^2(\mathbb{R})} = -\langle u, \partial_z f
\rangle_{L^2(\mathbb{R})}$. -/
theorem inner_weakDerivOp_eq_neg (u f : sobolevH1Domain) :
    ⟪weakDerivOp u, (f : L2Real)⟫_ℝ = -⟪(u : L2Real), weakDerivOp f⟫_ℝ := by
  rcases mem_sobolevH1Domain.mp u.2 with ⟨u₀, hu₀⟩
  rcases mem_sobolevH1Domain.mp f.2 with ⟨f₀, hf₀⟩
  have hu_eq : weakDerivOp u = w12GradToL2 u₀ := by
    rw [show u = ⟨w12ValueToL2 u₀, w12ValueToL2_mem_sobolevH1Domain u₀⟩ from Subtype.ext hu₀.symm]
    exact weakDerivOp_apply_w12ValueToL2 u₀
  have hf_eq : weakDerivOp f = w12GradToL2 f₀ := by
    rw [show f = ⟨w12ValueToL2 f₀, w12ValueToL2_mem_sobolevH1Domain f₀⟩ from Subtype.ext hf₀.symm]
    exact weakDerivOp_apply_w12ValueToL2 f₀
  rw [hu_eq, hf_eq, ← hu₀, ← hf₀]; exact inner_w12GradToL2_eq_neg u₀ f₀

/-- Skew-symmetry of `weakDerivOp`: $\langle \partial_z u, u \rangle_{L^2(\mathbb{R})} = 0$. -/
@[simp]
theorem inner_weakDerivOp_self_eq_zero (u : sobolevH1Domain) :
    ⟪weakDerivOp u, (u : L2Real)⟫_ℝ = 0 := by
  have h := inner_weakDerivOp_eq_neg u u
  have hcomm : ⟪(u : L2Real), weakDerivOp u⟫_ℝ = ⟪weakDerivOp u, (u : L2Real)⟫_ℝ :=
    real_inner_comm _ _
  linarith

/-- Formal adjointness between $A = -\partial_z$ and $A^* = \partial_z$ on $H^1(\mathbb{R})$. -/
theorem negWeakDerivOp_isFormalAdjoint_weakDerivOp :
    negWeakDerivOp.IsFormalAdjoint weakDerivOp := fun x y ↦ by
  change ⟪-weakDerivOp x, (y : L2Real)⟫_ℝ = ⟪(x : L2Real), weakDerivOp y⟫_ℝ
  rw [inner_neg_left, inner_weakDerivOp_eq_neg x y, neg_neg]

/-- Exact unbounded Hilbert-space adjoint identity $(-\partial_z)^* = \partial_z$ on
$L^2(\mathbb{R})$, including $\mathscr{D}((-\partial_z)^*) = H^1(\mathbb{R})$. -/
theorem negWeakDerivOp_adjoint_eq : negWeakDerivOp.adjoint = weakDerivOp := by
  have hle := negWeakDerivOp_isFormalAdjoint_weakDerivOp.le_adjoint dense_negWeakDerivOp_domain
  refine le_antisymm ?_ hle
  refine ⟨fun y hy ↦ ?_, fun x y hxy ↦ (hle.2 hxy.symm).symm⟩
  let g : L2Real := negWeakDerivOp.adjoint ⟨y, hy⟩
  let iso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_volume_eq.symm
  have hpair : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
      ∫ x : ℝ, (deriv (φ : ℝ → ℝ) x * y x + φ x * g x) = 0 := by
    intro φ
    let uφ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume ⊤ 2 φ
    have hadj := LinearPMap.adjoint_isFormalAdjoint dense_negWeakDerivOp_domain ⟨y, hy⟩
      ⟨w12ValueToL2 uφ, w12ValueToL2_mem_sobolevH1Domain uφ⟩
    change ⟪negWeakDerivOp.adjoint ⟨y, hy⟩, w12ValueToL2 uφ⟫_ℝ =
      ⟪y, -weakDerivOp ⟨w12ValueToL2 uφ, w12ValueToL2_mem_sobolevH1Domain uφ⟩⟫_ℝ at hadj
    rw [weakDerivOp_apply_w12ValueToL2, inner_neg_right, MeasureTheory.L2.inner_def,
      MeasureTheory.L2.inner_def] at hadj
    simp only [RCLike.inner_apply, conj_trivial] at hadj
    have h1 : ∫ x : ℝ, w12ValueToL2 uφ x * g x = ∫ x : ℝ, φ x * g x := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae
        (mu := MeasureTheory.volume) (p := 2) φ] with x hx
      rw [coeFn_w12ValueToL2, hx]
    have h2 : ∫ x : ℝ, w12GradToL2 uφ x * y x = ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * y x := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae
        (mu := MeasureTheory.volume) (p := 2) φ] with x hx
      rw [coeFn_w12GradToL2, hx,
        (φ.contDiff.differentiable (by simp) x).hasDerivAt.hasGradientAt.gradient]
      simp only [conj_trivial]
    have hcpt_d : HasCompactSupport (deriv (φ : ℝ → ℝ)) := by
      rw [show deriv (φ : ℝ → ℝ) = fun x : ℝ ↦ (fderiv ℝ (φ : ℝ → ℝ) x) 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : ℝ →L[ℝ] ℝ ↦ L 1) rfl
    have hint_a : Integrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * y x) MeasureTheory.volume := by
      convert ((φ.contDiff.continuous_deriv (by simp)).memLp_of_hasCompactSupport
        (p := 2) hcpt_d).integrable_mul (Lp.memLp y)
    have hint_b : Integrable (fun x : ℝ ↦ φ x * g x) MeasureTheory.volume := by
      convert (φ.continuous.memLp_of_hasCompactSupport
        (p := 2) φ.hasCompactSupport).integrable_mul (Lp.memLp g)
    rw [integral_add hint_a hint_b]; linarith
  have hweak : TauCeti.HasWeakFDerivOn MeasureTheory.volume ⊤ (iso y)
      (fun x : ℝ ↦ innerSL ℝ (iso g x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hμ : (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≤
        MeasureTheory.volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) := by
      rw [restrict_top_real_volume_eq]
    have hy_loc : LocallyIntegrableOn (iso y) (⊤ : TopologicalSpace.Opens ℝ) MeasureTheory.volume :=
      (((Lp.memLp (iso y)).locallyIntegrable (by norm_num)).locallyIntegrableOn
        (⊤ : TopologicalSpace.Opens ℝ)).mono_measure hμ
    have hg_loc : LocallyIntegrableOn (iso g) (⊤ : TopologicalSpace.Opens ℝ) MeasureTheory.volume :=
      (((Lp.memLp (iso g)).locallyIntegrable (by norm_num)).locallyIntegrableOn
        (⊤ : TopologicalSpace.Opens ℝ)).mono_measure hμ
    have hg_clm : LocallyIntegrableOn (fun x : ℝ ↦ innerSL ℝ (iso g x) v)
        (⊤ : TopologicalSpace.Opens ℝ) MeasureTheory.volume := by
      have hmul : (fun x : ℝ ↦ innerSL ℝ (iso g x) v) = fun x : ℝ ↦ v • iso g x := by
        ext x; simp [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [hmul]; exact hg_loc.smul v
    refine ⟨inferInstance, hy_loc, hg_clm, fun φ ↦ ?_⟩
    have hv1 : v = v • (1 : ℝ) := ((smul_eq_mul v 1).trans (mul_one v)).symm
    have hsum0 : ∫ x : ℝ, (lineDeriv ℝ (φ : ℝ → ℝ) x v • iso y x +
        (φ : ℝ → ℝ) x • (innerSL ℝ (iso g x) v)) = 0 := by
      rw [show (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x v • iso y x +
          (φ : ℝ → ℝ) x • (innerSL ℝ (iso g x) v)) =
        fun x : ℝ ↦ v * (deriv (φ : ℝ → ℝ) x * y x + φ x * g x) by
          ext x
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
          conv_lhs => rw [hv1, map_smul, fderiv_apply_one_eq_deriv]
          simp only [iso, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
            TauCeti.coeFn_castLpₗᵢ, smul_eq_mul]; ring,
        integral_const_mul, hpair φ, mul_zero]
    have hint1 : Integrable (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x v • iso y x)
        MeasureTheory.volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hy_loc φ v
    have hint2 : Integrable (fun x : ℝ ↦
        (φ : ℝ → ℝ) x • (innerSL ℝ (iso g x) v)) MeasureTheory.volume := by
      have h0 : Integrable (fun x : ℝ ↦ φ x * iso g x) MeasureTheory.volume := by
        convert ((φ.continuous.memLp_of_hasCompactSupport
          (p := 2) φ.hasCompactSupport).integrable_mul (Lp.memLp (iso g))).mono_measure hμ
      have hfun : (fun x : ℝ ↦ (φ : ℝ → ℝ) x • (innerSL ℝ (iso g x) v)) =
          fun x : ℝ ↦ v * (φ x * iso g x) := by
        ext x; rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
      rw [hfun]; exact h0.const_mul v
    rw [integral_add hint1 hint2] at hsum0; linarith
  refine ⟨TauCeti.W1p.mk (iso y) (iso g) hweak, ?_⟩
  rw [w12ValueToL2_def, TauCeti.W1p.value_mk]; apply Lp.ext
  filter_upwards [Eventually.of_forall
      (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_volume_eq (iso y)),
    Eventually.of_forall
      (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_volume_eq.symm y)] with
    x hx1 hx2
  rw [hx1, hx2]

/-! #### Whole-line bounded self-adjoint convolution operator $B f = b * f$ -/

section ConvL2

variable (b : ℝ → ℝ) (hb_int : MeasureTheory.Integrable b MeasureTheory.volume)
  (hb_even : ∀ z : ℝ, b (-z) = b z)

/-- Bounded whole-line convolution operator `convL2CLM b hb_int hb_even : L2Real →L[ℝ] L2Real` for
an integrable even kernel $b \in L^1(\mathbb{R})$. -/
def convL2CLM : L2Real →L[ℝ] L2Real :=
  let iso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_univ_real_volume_eq
  iso.toLinearIsometry.toContinuousLinearMap.comp ((MeasureTheory.domainConvL2CLM
    (Ω := (Set.univ : Set ℝ)) hb_even (hb_int.hasBoundedKernelSlice Set.univ)).comp
    iso.symm.toLinearIsometry.toContinuousLinearMap)

/-- Definitional formula for `convL2CLM`. -/
theorem convL2CLM_def (u : L2Real) : convL2CLM b hb_int hb_even u =
    TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_univ_real_volume_eq
      (MeasureTheory.domainConvL2CLM (Ω := (Set.univ : Set ℝ)) hb_even
        (hb_int.hasBoundedKernelSlice Set.univ)
        ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
          restrict_univ_real_volume_eq).symm u)) := rfl

/-- Almost-everywhere integral formula for `convL2CLM`. -/
theorem coeFn_convL2CLM_ae (u : L2Real) :
    (convL2CLM b hb_int hb_even u : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
      fun z : ℝ ↦ ∫ z' : ℝ, b (z - z') * u z' := by
  let iso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_univ_real_volume_eq
  filter_upwards [(MeasureTheory.coeFn_domainConvL2CLM (Ω := (Set.univ : Set ℝ)) hb_even
    (hb_int.hasBoundedKernelSlice Set.univ) (iso.symm u)).filter_mono
    (ae_mono restrict_univ_real_volume_eq.ge)] with z hz
  rw [convL2CLM_def, TauCeti.coeFn_castLpₗᵢ, hz, MeasureTheory.domainConv_apply,
    MeasureTheory.setIntegral_univ]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ])

/-- Young $L^1 * L^2 \to L^2$ operator norm bound $\|b * \cdot\|_{L^2 \to L^2} \le \|b\|_{L^1}$. -/
theorem norm_convL2CLM_le : ‖convL2CLM b hb_int hb_even‖ ≤ ∫ z : ℝ, |b z| := by
  let iso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_univ_real_volume_eq
  let T := MeasureTheory.domainConvL2CLM (Ω := (Set.univ : Set ℝ)) hb_even
    (hb_int.hasBoundedKernelSlice Set.univ)
  have hT : ‖T‖ ≤ ∫ z : ℝ, |b z| := MeasureTheory.norm_domainConvL2CLM_le hb_even
    (hb_int.hasBoundedKernelSlice Set.univ) (integral_nonneg fun _ ↦ abs_nonneg _)
    (.of_forall fun x ↦ by
      rw [MeasureTheory.setIntegral_univ]
      exact (integral_sub_left_eq_self (fun z ↦ |b z|) MeasureTheory.volume x).le)
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _) fun u ↦ ?_
  rw [convL2CLM_def, iso.norm_map]
  exact (T.le_opNorm _).trans ((iso.symm.norm_map u).symm ▸
    mul_le_mul_of_nonneg_right hT (norm_nonneg u))

/-- Symmetry of `convL2CLM` on $L^2(\mathbb{R})$ for even $b \in L^1(\mathbb{R})$. -/
theorem inner_convL2CLM_eq (u f : L2Real) :
    ⟪convL2CLM b hb_int hb_even u, f⟫_ℝ = ⟪u, convL2CLM b hb_int hb_even f⟫_ℝ := by
  let iso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_univ_real_volume_eq
  rw [← iso.symm.inner_map_map, convL2CLM_def, iso.symm_apply_apply,
    MeasureTheory.inner_domainConvL2CLM_eq hb_even (hb_int.hasBoundedKernelSlice Set.univ),
    ← iso.inner_map_map, iso.apply_symm_apply]; rfl

/-- `convL2CLM b hb_int hb_even` is self-adjoint on $L^2(\mathbb{R})$ (`B^* = B`). -/
theorem isSelfAdjoint_convL2CLM : IsSelfAdjoint (convL2CLM b hb_int hb_even) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_convL2CLM_eq]

/-- Explicit Hilbert adjoint equation `(convL2CLM b hb_int hb_even).adjoint = convL2CLM ...`. -/
@[simp] theorem convL2CLM_adjoint_eq :
    (convL2CLM b hb_int hb_even).adjoint = convL2CLM b hb_int hb_even :=
  (isSelfAdjoint_convL2CLM b hb_int hb_even).adjoint_eq

/-- Characterization of the strong discrete-time advection-convolution equation on
$H^1(\mathbb{R})$. -/
theorem example_h1_strongStateDynamics_iff {T : ℕ} (x u : HorizonSpace T L2Real) :
    StrongStateDynamics negWeakDerivOp ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) 0 x u ↔
      ∀ t : Fin T, ∃ hx : x t.castSucc ∈ sobolevH1Domain,
        x t.succ = weakDerivOp ⟨x t.castSucc, hx⟩ + convL2CLM b hb_int hb_even (u t.castSucc) := by
  rw [strongStateDynamics_def, negWeakDerivOp_adjoint_eq, toPMap_top_adjoint_eq,
    convL2CLM_adjoint_eq]
  exact forall_congr' fun _ ↦ ⟨fun ⟨hx, _, hxt⟩ ↦ ⟨hx, by simpa using hxt⟩,
    fun ⟨hx, hxt⟩ ↦ ⟨hx, Submodule.mem_top, by simpa using hxt⟩⟩

/-- Characterization of the weak discrete-time advection-convolution dynamics on $H^1(\mathbb{R})$.
-/
theorem example_h1_weakStateDynamics_iff {T : ℕ} (x u : HorizonSpace T L2Real) :
    WeakStateDynamics negWeakDerivOp ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) 0 x u ↔
      ∀ (t : Fin T) (f : sobolevH1Domain),
        ⟪x t.succ, (f : L2Real)⟫_ℝ = -⟪x t.castSucc, weakDerivOp f⟫_ℝ +
          ⟪u t.castSucc, convL2CLM b hb_int hb_even (f : L2Real)⟫_ℝ := by
  rw [weakStateDynamics_def]
  exact ⟨fun h t f ↦ by simpa [negWeakDerivOp_apply] using h t f.1 f.2 Submodule.mem_top,
    fun h t f hfA _ ↦ by simpa [negWeakDerivOp_apply] using h t ⟨f, hfA⟩⟩

/-- Every strong trajectory of the $H^1(\mathbb{R})$ advection-convolution system solves its weak
formulation. -/
theorem example_h1_strong_implies_weak {T : ℕ} {x u : HorizonSpace T L2Real}
    (h : StrongStateDynamics negWeakDerivOp
      ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) 0 x u) :
    WeakStateDynamics negWeakDerivOp ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) 0 x u :=
  h.weakStateDynamics dense_negWeakDerivOp_domain (by simp)

/-- Irregular weak trajectory witness: $w_x^0 = 1_{(0, 1)} \in L^2(\mathbb{R}) \setminus
H^1(\mathbb{R})$ yields $x^1 = 1_{(0, 1)} \notin H^1(\mathbb{R})$ solving `WeakStateDynamics`. -/
theorem exists_step_weak_solution_not_in_h1 :
    ∃ (wx : Fin 1 → L2Real) (x u : HorizonSpace 1 L2Real),
      WeakStateDynamics negWeakDerivOp
        ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) wx x u ∧
      FullHorizonStateDynamics negWeakDerivOp
        ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) (packDisturbance 0 wx) x u ∧
      x 1 = indicatorIooLp ∧ x 1 ∉ sobolevH1Domain := by
  let wx : Fin 1 → L2Real := fun _ ↦ indicatorIooLp
  let x : HorizonSpace 1 L2Real := packDisturbance 0 wx
  have hw : WeakStateDynamics negWeakDerivOp
      ((convL2CLM b hb_int hb_even).toLinearMap.toPMap ⊤) wx x 0 := by
    rw [weakStateDynamics_def]; intro t f _ _; rcases Subsingleton.elim t 0 with rfl
    change ⟪packDisturbance 0 wx (0 : Fin 1).succ, f⟫_ℝ = _
    rw [packDisturbance_succ, show x (0 : Fin 1).castSucc = 0 from packDisturbance_zero 0 wx]
    simp [wx]
  exact ⟨wx, x, 0, hw, (weakStateDynamics_iff_fullHorizonStateDynamics negWeakDerivOp _ 0 wx x 0).mp
      ⟨hw, packDisturbance_zero 0 wx⟩, packDisturbance_succ 0 wx 0,
    by rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, packDisturbance_succ]
       exact indicatorIooLp_notMem_sobolevH1Domain⟩

end ConvL2

/-! #### Erratum sharpness: even $b \in L^2(\mathbb{R})$ with $b * b \notin L^2(\mathbb{R})$ -/

private def subcriticalL2Profile (z : ℝ) : ℝ := (1 + |z|) ^ (-(3 : ℝ) / 4)

private lemma subcriticalL2Profile_pos (z : ℝ) : 0 < subcriticalL2Profile z :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma memLp_two_subcriticalL2Profile :
    MeasureTheory.MemLp subcriticalL2Profile 2 MeasureTheory.volume := by
  have hcont : Continuous subcriticalL2Profile := Continuous.rpow_const
    (continuous_const.add continuous_abs) fun z ↦ Or.inl (by linarith [abs_nonneg z])
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  let g : ℝ → ℝ := fun z ↦ (1 + |z|) ^ (-(3 : ℝ) / 2)
  rw [show (fun z : ℝ ↦ ‖subcriticalL2Profile z‖ ^ 2) = g by
    ext z; have hbase : 0 < 1 + |z| := by positivity
    rw [Real.norm_of_nonneg (subcriticalL2Profile_pos z).le, subcriticalL2Profile,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase.le]; dsimp [g]; ring_nf]
  have hg_cont : Continuous g := Continuous.rpow_const (continuous_const.add continuous_abs)
    fun z ↦ Or.inl (by linarith [abs_nonneg z])
  have hIcc : IntegrableOn g (Set.Icc (-1) 1) MeasureTheory.volume :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hIoi : IntegrableOn g (Set.Ioi 1) MeasureTheory.volume := by
    refine (integrableOn_Ioi_rpow_of_lt (show (-(3 : ℝ) / 2) < -1 by norm_num) zero_lt_one).mono'
      hg_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hz) (by linarith [le_abs_self z])
      (by norm_num)
  have hneg := ((Measure.measurePreserving_neg
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr hIoi
  rw [show Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) by ext z; simp [lt_neg]] at hneg
  have hIio : IntegrableOn g (Set.Iio (-1)) MeasureTheory.volume :=
    hneg.congr_fun (g := g) (fun _ _ ↦ by simp [g]) measurableSet_Iio
  have huniv : (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi 1) ∪ Set.Iio (-1) = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
    rcases lt_trichotomy z (-1) with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact Or.inl (Or.inl ⟨le_rfl, by norm_num⟩)
    · exact (le_or_gt z 1).elim (fun h ↦ Or.inl (Or.inl ⟨hgt.le, h⟩)) (Or.inl ∘ Or.inr)
  exact integrableOn_univ.mp (huniv ▸ (hIcc.union hIoi).union hIio)

/-- Sharpness theorem for Example 2: $b(z) = (1 + |z|)^{-3/4}$ is even and in $L^2(\mathbb{R})$,
$(b * b)(z)$ converges absolutely everywhere, yet $b * b \notin L^2(\mathbb{R})$. -/
theorem exists_even_memLp_two_conv_not_memLp_two :
    let b : ℝ → ℝ := fun z ↦ (1 + |z|) ^ (-(3 : ℝ) / 4)
    (∀ z : ℝ, b (-z) = b z) ∧ MeasureTheory.MemLp b 2 MeasureTheory.volume ∧
      (∀ z : ℝ, MeasureTheory.Integrable (fun z' : ℝ ↦ b (z - z') * b z') MeasureTheory.volume) ∧
      ¬ MeasureTheory.MemLp (fun z : ℝ ↦ ∫ z' : ℝ, b (z - z') * b z') 2 MeasureTheory.volume := by
  have hint_conv : ∀ z : ℝ, MeasureTheory.Integrable
      (fun z' : ℝ ↦ subcriticalL2Profile (z - z') * subcriticalL2Profile z')
      MeasureTheory.volume := fun z ↦
    (memLp_two_subcriticalL2Profile.comp_measurePreserving
      (Measure.measurePreserving_sub_left MeasureTheory.volume z)).integrable_mul
      memLp_two_subcriticalL2Profile
  refine ⟨fun _ ↦ by simp, memLp_two_subcriticalL2Profile, hint_conv, fun hmem ↦ ?_⟩
  have hlower : ∀ z : ℝ, 1 < z → (1 / 8 : ℝ) * z ^ (-1 : ℝ) ≤
      ‖∫ z' : ℝ, subcriticalL2Profile (z - z') * subcriticalL2Profile z'‖ ^ 2 := by
    intro z hz1
    have hz0 : 0 < z := zero_lt_one.trans hz1
    have h2z : 0 < 2 * z := by positivity
    have hpt : ∀ z' ∈ Set.Icc (0 : ℝ) z,
        (2 * z) ^ (-(3 : ℝ) / 2) ≤ subcriticalL2Profile (z - z') * subcriticalL2Profile z' := by
      intro z' hz'
      have hb1 : (2 * z) ^ (-(3 : ℝ) / 4) ≤ subcriticalL2Profile (z - z') :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by rw [abs_of_nonneg (sub_nonneg.mpr hz'.2)]; linarith [hz'.1]) (by norm_num)
      have hb2 : (2 * z) ^ (-(3 : ℝ) / 4) ≤ subcriticalL2Profile z' :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by rw [abs_of_nonneg hz'.1]; linarith [hz'.2]) (by norm_num)
      have hprod := mul_le_mul hb1 hb2 (Real.rpow_pos_of_pos h2z _).le
        (subcriticalL2Profile_pos _).le
      rwa [← Real.rpow_add h2z,
        show (-(3 : ℝ) / 4) + (-(3 : ℝ) / 4) = -(3 : ℝ) / 2 by ring] at hprod
    have hset_le : z * (2 * z) ^ (-(3 : ℝ) / 2) ≤
        ∫ z' : ℝ, subcriticalL2Profile (z - z') * subcriticalL2Profile z' := by
      have hconst : z * (2 * z) ^ (-(3 : ℝ) / 2) =
          ∫ _ in Set.Icc (0 : ℝ) z, (2 * z) ^ (-(3 : ℝ) / 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hz0.le, smul_eq_mul]
      exact hconst.trans_le ((setIntegral_mono_on
        ((continuous_const : Continuous fun _ : ℝ ↦ (2 * z) ^ (-(3 : ℝ) / 2)
          ).continuousOn.integrableOn_compact isCompact_Icc)
        (hint_conv z).integrableOn measurableSet_Icc hpt).trans
        (setIntegral_le_integral (hint_conv z) (.of_forall fun _ ↦
          mul_nonneg (subcriticalL2Profile_pos _).le (subcriticalL2Profile_pos _).le)))
    have hpos_lhs : 0 ≤ z * (2 * z) ^ (-(3 : ℝ) / 2) := by positivity
    have hp1 : ((2 * z) ^ (-(3 : ℝ) / 2)) ^ 2 = (1 / 8 : ℝ) * z ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2z.le,
        show (-(3 : ℝ) / 2) * (2 : ℕ) = -3 by norm_num, Real.mul_rpow zero_le_two hz0.le]
      norm_num
    have hsimp : (z * (2 * z) ^ (-(3 : ℝ) / 2)) ^ 2 = (1 / 8 : ℝ) * z ^ (-1 : ℝ) := by
      rw [mul_pow, hp1,
        show z ^ 2 * ((1 / 8 : ℝ) * z ^ (-3 : ℝ)) = (1 / 8 : ℝ) * (z ^ (2 : ℝ) * z ^ (-3 : ℝ)) by
          rw [Real.rpow_ofNat]; ring, ← Real.rpow_add hz0]
      norm_num
    rw [← hsimp, Real.norm_of_nonneg (hpos_lhs.trans hset_le)]
    exact pow_le_pow_left₀ hpos_lhs hset_le 2
  have hm : ContinuousOn (fun z : ℝ ↦ (1 / 8 : ℝ) * z ^ (-1 : ℝ)) (Set.Ioi 1) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
      Or.inl (zero_lt_one.trans hz).ne')
  have harmonic_int : IntegrableOn (fun z : ℝ ↦ (1 / 8 : ℝ) * z ^ (-1 : ℝ)) (Set.Ioi 1)
      MeasureTheory.volume := by
    refine hmem.norm.integrable_sq.integrableOn.mono' (hm.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := zero_lt_one.trans hz
    rw [Real.norm_of_nonneg (by positivity)]; exact hlower z hz
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (le_refl (-1 : ℝ))
    (IntegrableOn.congr_fun (harmonic_int.const_mul (8 : ℝ)) (fun _ _ ↦ by ring) measurableSet_Ioi)

/-! ### Section 3.3: Convexity of constrained SLS optimization & Boltzmann locality constraints -/

/-- Pair of bounded state-feedback closed-loop operators $(\theta_x, \theta_u)$. -/
abbrev BoundedSFCLMPair (T : ℕ) (X U : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] : Type _ :=
  (HorizonSpace T X →L[ℝ] HorizonSpace T X) × (HorizonSpace T U →L[ℝ] HorizonSpace T X)

/-- Four-tuple of bounded output-feedback closed-loop operators. -/
abbrev BoundedOFCLMTuple (T : ℕ) (X U Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Type _ :=
  (HorizonSpace T X →L[ℝ] HorizonSpace T X) × (HorizonSpace T U →L[ℝ] HorizonSpace T X) ×
    (HorizonSpace T U →L[ℝ] HorizonSpace T Y) × (HorizonSpace T X →L[ℝ] HorizonSpace T Y)

section ConstrainedConvexity

variable {T : ℕ} {X U Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma isUpperBlockTriangular_clm_combo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M₁ M₂ : HorizonSpace T E →L[ℝ] HorizonSpace T F}
    (h₁ : IsUpperBlockTriangular (M₁.toLinearMap.toPMap ⊤))
    (h₂ : IsUpperBlockTriangular (M₂.toLinearMap.toPMap ⊤)) (a b : ℝ) :
    IsUpperBlockTriangular (((a • M₁ + b • M₂).toLinearMap).toPMap ⊤) := by
  refine ⟨fun _ _ _ ↦ Submodule.mem_top, fun s t v _ hts ↦ ?_⟩
  change a • (M₁.toLinearMap.toPMap ⊤ ⟨horizonSingle T t v, Submodule.mem_top⟩) s +
    b • (M₂.toLinearMap.toPMap ⊤ ⟨horizonSingle T t v, Submodule.mem_top⟩) s = 0
  rw [h₁.2 s t v Submodule.mem_top hts, h₂.2 s t v Submodule.mem_top hts,
    smul_zero, smul_zero, add_zero]

/-- Bounded causal state-feedback SLP feasible set. -/
def boundedSLPSFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) : Set (BoundedSFCLMPair T X U) :=
  {p | IsUpperBlockTriangular (p.1.toLinearMap.toPMap ⊤) ∧
    IsUpperBlockTriangular (p.2.toLinearMap.toPMap ⊤) ∧
    ∀ fHat : horizonJointDomain T A B,
      p.1 fHat.1 = p.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        p.2 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) + fHat.1}

/-- Definitional membership characterization for `boundedSLPSFSet`. -/
@[simp, grind =]
theorem mem_boundedSLPSFSet_iff {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {p : BoundedSFCLMPair T X U} :
    p ∈ boundedSLPSFSet T A B ↔ IsUpperBlockTriangular (p.1.toLinearMap.toPMap ⊤) ∧
      IsUpperBlockTriangular (p.2.toLinearMap.toPMap ⊤) ∧
      ∀ fHat : horizonJointDomain T A B, p.1 fHat.1 = p.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        p.2 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) + fHat.1 := Iff.rfl

/-- Equivalence between `boundedSLPSFSet` and the weak inner-product SLP-SF constraint. -/
theorem mem_boundedSLPSFSet_iff_inner {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {p : BoundedSFCLMPair T X U} :
    p ∈ boundedSLPSFSet T A B ↔ IsUpperBlockTriangular (p.1.toLinearMap.toPMap ⊤) ∧
      IsUpperBlockTriangular (p.2.toLinearMap.toPMap ⊤) ∧
      ∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B),
        ⟪f, p.1 fHat.1⟫_ℝ = ⟪f, p.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩)⟫_ℝ +
          ⟪f, p.2 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩)⟫_ℝ + ⟪f, fHat.1⟫_ℝ :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun heq f fHat ↦ by rw [heq fHat, inner_add_right, inner_add_right],
     fun hinner fHat ↦ ext_inner_left ℝ fun f ↦ by
       rw [inner_add_right, inner_add_right]; exact hinner f fHat⟩

/-- `boundedSLPSFSet T A B` is convex over $\mathbb{R}$. -/
theorem convex_boundedSLPSFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) :
    Convex ℝ (boundedSLPSFSet T A B) := by
  intro p hp q hq a b _ _ hab
  refine ⟨isUpperBlockTriangular_clm_combo hp.1 hq.1 a b,
    isUpperBlockTriangular_clm_combo hp.2.1 hq.2.1 a b, fun fHat ↦ ?_⟩
  change (a • p.1 + b • q.1) fHat.1 =
    (a • p.1 + b • q.1) (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
      (a • p.2 + b • q.2) (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) + fHat.1
  simp only [add_apply, smul_apply]; rw [hp.2.2 fHat, hq.2.2 fHat]; simp only [smul_add]
  have hf : a • fHat.1 + b • fHat.1 = fHat.1 := by rw [← add_smul, hab, one_smul]
  exact (by abel : _ = (a • p.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
      b • q.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩)) +
    (a • p.2 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) +
      b • q.2 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩)) +
    (a • fHat.1 + b • fHat.1)).trans (by rw [hf])

/-- Constrained state-feedback SLP domain `boundedSLPSFSet T A B ∩ S`. -/
def constrainedSLPSFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (S : Set (BoundedSFCLMPair T X U)) : Set (BoundedSFCLMPair T X U) :=
  boundedSLPSFSet T A B ∩ S

/-- Definitional unfolding of `constrainedSLPSFSet`. -/
theorem constrainedSLPSFSet_def (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (S : Set (BoundedSFCLMPair T X U)) :
    constrainedSLPSFSet T A B S = boundedSLPSFSet T A B ∩ S := rfl

/-- Intersecting `boundedSLPSFSet` with a convex structural constraint set `S` is convex. -/
theorem convex_constrainedSLPSFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    {S : Set (BoundedSFCLMPair T X U)} (hS : Convex ℝ S) :
    Convex ℝ (constrainedSLPSFSet T A B S) := (convex_boundedSLPSFSet T A B).inter hS

/-- Any globally convex objective `J` remains convex on `constrainedSLPSFSet T A B S`. -/
theorem convexOn_constrainedSLPSFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    {S : Set (BoundedSFCLMPair T X U)} (hS : Convex ℝ S)
    {J : BoundedSFCLMPair T X U → ℝ} (hJ : ConvexOn ℝ Set.univ J) :
    ConvexOn ℝ (constrainedSLPSFSet T A B S) J :=
  hJ.subset (Set.subset_univ _) (convex_constrainedSLPSFSet T A B hS)

/-- Non-vacuity of `boundedSLPSFSet`: for bounded `A_clm` and `B_clm`, the open-loop Neumann
resolvent pair $(\sum_{k=0}^T \mathcal{A}^k, 0)$ lies in `boundedSLPSFSet`. -/
theorem boundedSLPSFSet_nonempty_of_clm (T : ℕ) (A_clm : X →L[ℝ] X) (B_clm : X →L[ℝ] U) :
    (boundedSLPSFSet T (A_clm.toLinearMap.toPMap ⊤) (B_clm.toLinearMap.toPMap ⊤)).Nonempty := by
  let shiftA : HorizonSpace T X →L[ℝ] HorizonSpace T X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (T + 1) ↦ X)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun t : Fin (T + 1) ↦
        if h : t.val < T then A_clm.comp ((ContinuousLinearMap.proj (Fin.succ ⟨t.val, h⟩)).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (T + 1) ↦ X)).toContinuousLinearMap)
        else 0)
  have hshift_eq : ∀ (f : HorizonSpace T X)
      (hf : f ∈ (horizonShiftOp T (A_clm.toLinearMap.toPMap ⊤)).domain),
      shiftA f = horizonShiftOp T (A_clm.toLinearMap.toPMap ⊤) ⟨f, hf⟩ := by
    intro f hf; ext t; rw [horizonShiftOp_def]
    simp only [shiftA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have hpow_zero : ∀ (k : ℕ) (f : HorizonSpace T X) (s : Fin (T + 1)),
      T < s.val + k → ((shiftA ^ k) f) s = 0 := by
    intro k; induction k with
    | zero => intro _ s hs; exact absurd hs (by have := s.isLt; omega)
    | succ k ih =>
      intro f s hs
      rw [show (shiftA ^ (k + 1)) f = shiftA ((shiftA ^ k) f) by rw [pow_succ']; rfl,
        hshift_eq _ (by simp [mem_horizonShiftOp_domain]), horizonShiftOp_def]
      split_ifs with hlt
      · change A_clm (((shiftA ^ k) f) (Fin.succ ⟨s.val, hlt⟩)) = 0
        rw [ih f (Fin.succ ⟨s.val, hlt⟩) (by simp only [Fin.val_succ]; omega), map_zero]
      · rfl
  have hpow_tri : ∀ k : ℕ, IsUpperBlockTriangular (((shiftA ^ k).toLinearMap).toPMap ⊤) := by
    intro k; induction k with
    | zero => exact ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ v _ hts ↦
        horizonSingle_apply_of_ne (ne_of_gt hts) v⟩
    | succ k ih =>
      refine ⟨fun _ _ _ ↦ Submodule.mem_top, fun s t v _ hts ↦ ?_⟩
      change ((shiftA ^ (k + 1)) (horizonSingle T t v)) s = 0
      rw [show (shiftA ^ (k + 1)) (horizonSingle T t v) =
          shiftA ((shiftA ^ k) (horizonSingle T t v)) by rw [pow_succ']; rfl,
        hshift_eq _ (by simp [mem_horizonShiftOp_domain]), horizonShiftOp_def]
      split_ifs with hlt
      · change A_clm (((shiftA ^ k).toLinearMap.toPMap ⊤
          ⟨horizonSingle T t v, Submodule.mem_top⟩) (Fin.succ ⟨s.val, hlt⟩)) = 0
        rw [ih.2 (Fin.succ ⟨s.val, hlt⟩) t v Submodule.mem_top
          (by change t.val < s.val + 1; have : t.val < s.val := hts; omega), map_zero]
      · rfl
  let θx : HorizonSpace T X →L[ℝ] HorizonSpace T X := ∑ k ∈ Finset.range (T + 1), shiftA ^ k
  refine ⟨(θx, 0), ⟨fun _ _ _ ↦ Submodule.mem_top, fun s t v _ hts ↦ by
      change (θx (horizonSingle T t v)) s = 0
      rw [show θx (horizonSingle T t v) =
          ∑ k ∈ Finset.range (T + 1), (shiftA ^ k) (horizonSingle T t v) by
        simp only [θx, sum_apply], horizonSpace_sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ (hpow_tri k).2 s t v Submodule.mem_top hts⟩,
    ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ _ ↦ rfl⟩, fun fHat ↦ ?_⟩
  have hnil : (shiftA ^ (T + 1)) fHat.1 = 0 := by ext s; exact hpow_zero (T + 1) fHat.1 s (by omega)
  rw [← hshift_eq fHat.1 fHat.2.1, zero_apply, add_zero]
  change θx fHat.1 = θx (shiftA fHat.1) + fHat.1
  simp only [θx, sum_apply]
  rw [show ∑ k ∈ Finset.range (T + 1), (shiftA ^ k) (shiftA fHat.1) =
    ∑ k ∈ Finset.range (T + 1), (shiftA ^ (k + 1)) fHat.1 from
      Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; rfl,
    Finset.sum_range_succ' _ T, pow_zero, one_apply_eq_self,
    Finset.sum_range_succ _ T, hnil, add_zero]

/-- Bounded causal output-feedback SLP feasible set. -/
def boundedSLPOFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X) :
    Set (BoundedOFCLMTuple T X U Y) :=
  {θ | IsUpperBlockTriangular (θ.1.toLinearMap.toPMap ⊤) ∧
    IsUpperBlockTriangular (θ.2.1.toLinearMap.toPMap ⊤) ∧
    IsUpperBlockTriangular (θ.2.2.1.toLinearMap.toPMap ⊤) ∧
    IsUpperBlockTriangular (θ.2.2.2.toLinearMap.toPMap ⊤) ∧
    (∀ fHat : horizonJointDomain T A B,
      θ.1 fHat.1 = θ.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        θ.2.1 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) + fHat.1) ∧
    (∀ fHat : horizonJointDomain T A B,
      θ.2.2.2 fHat.1 = θ.2.2.2 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        θ.2.2.1 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩)) ∧
    (∀ fHat : horizonJointDomain T A B,
      ∃ (hA : θ.1 fHat.1 ∈ (horizonShiftOp T A).domain)
        (hC : θ.2.2.2 fHat.1 ∈ (horizonDiagOp T C).domain),
        θ.1 fHat.1 = horizonShiftOp T A ⟨θ.1 fHat.1, hA⟩ +
          horizonDiagOp T C ⟨θ.2.2.2 fHat.1, hC⟩ + fHat.1) ∧
    (∀ h : HorizonSpace T U,
      ∃ (hA : θ.2.1 h ∈ (horizonShiftOp T A).domain)
        (hC : θ.2.2.1 h ∈ (horizonDiagOp T C).domain),
        θ.2.1 h = horizonShiftOp T A ⟨θ.2.1 h, hA⟩ + horizonDiagOp T C ⟨θ.2.2.1 h, hC⟩)}

private lemma pmap_combo_eq {E₁ F₁ E₂ F₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup F₂] [Module ℝ F₂]
    (P : E₁ →ₗ.[ℝ] F₁) (Q : E₂ →ₗ.[ℝ] F₂) {a b : ℝ}
    {x₁ y₁ : E₁} (hx₁ : x₁ ∈ P.domain) (hy₁ : y₁ ∈ P.domain)
    {x₂ y₂ : E₂} (hx₂ : x₂ ∈ Q.domain) (hy₂ : y₂ ∈ Q.domain) :
    P ⟨a • x₁ + b • y₁, P.domain.add_mem (P.domain.smul_mem a hx₁) (P.domain.smul_mem b hy₁)⟩ =
      a • P ⟨x₁, hx₁⟩ + b • P ⟨y₁, hy₁⟩ ∧
    Q ⟨a • x₂ + b • y₂, Q.domain.add_mem (Q.domain.smul_mem a hx₂) (Q.domain.smul_mem b hy₂)⟩ =
      a • Q ⟨x₂, hx₂⟩ + b • Q ⟨y₂, hy₂⟩ := by
  constructor
  · rw [show (⟨a • x₁ + b • y₁, _⟩ : P.domain) = a • ⟨x₁, hx₁⟩ + b • ⟨y₁, hy₁⟩ from rfl,
      LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul]
  · rw [show (⟨a • x₂ + b • y₂, _⟩ : Q.domain) = a • ⟨x₂, hx₂⟩ + b • ⟨y₂, hy₂⟩ from rfl,
      LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul]

/-- `boundedSLPOFSet T A B C` is convex over $\mathbb{R}$. -/
theorem convex_boundedSLPOFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X) :
    Convex ℝ (boundedSLPOFSet T A B C) := by
  intro p hp q hq a b _ _ hab
  rcases hp with ⟨hp1, hp2, hp3, hp4, hpa, hpb, hpc, hpd⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hqa, hqb, hqc, hqd⟩
  have hf : ∀ v : HorizonSpace T X, a • v + b • v = v := fun v ↦ by rw [← add_smul, hab, one_smul]
  refine ⟨isUpperBlockTriangular_clm_combo hp1 hq1 a b,
    isUpperBlockTriangular_clm_combo hp2 hq2 a b,
    isUpperBlockTriangular_clm_combo hp3 hq3 a b,
    isUpperBlockTriangular_clm_combo hp4 hq4 a b, ?_, ?_, ?_, ?_⟩
  · intro fHat
    change (a • p.1 + b • q.1) fHat.1 =
      (a • p.1 + b • q.1) (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        (a • p.2.1 + b • q.2.1) (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) + fHat.1
    simp only [add_apply, smul_apply]; rw [hpa fHat, hqa fHat]; simp only [smul_add]
    exact (by abel : _ = (a • p.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        b • q.1 (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩)) +
      (a • p.2.1 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩) +
        b • q.2.1 (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩)) +
      (a • fHat.1 + b • fHat.1)).trans (by rw [hf])
  · intro fHat
    change (a • p.2.2.2 + b • q.2.2.2) fHat.1 =
      (a • p.2.2.2 + b • q.2.2.2) (horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩) +
        (a • p.2.2.1 + b • q.2.2.1) (horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩)
    simp only [add_apply, smul_apply]; rw [hpb fHat, hqb fHat]; simp only [smul_add]; abel
  · intro fHat
    rcases hpc fHat with ⟨hpA, hpC, hpc_eq⟩; rcases hqc fHat with ⟨hqA, hqC, hqc_eq⟩
    rcases pmap_combo_eq (horizonShiftOp T A) (horizonDiagOp T C) (a := a) (b := b)
      hpA hqA hpC hqC with ⟨h1, h2⟩
    refine ⟨(horizonShiftOp T A).domain.add_mem ((horizonShiftOp T A).domain.smul_mem a hpA)
        ((horizonShiftOp T A).domain.smul_mem b hqA),
      (horizonDiagOp T C).domain.add_mem ((horizonDiagOp T C).domain.smul_mem a hpC)
        ((horizonDiagOp T C).domain.smul_mem b hqC), ?_⟩
    change a • p.1 fHat.1 + b • q.1 fHat.1 =
      horizonShiftOp T A ⟨a • p.1 fHat.1 + b • q.1 fHat.1, _⟩ +
        horizonDiagOp T C ⟨a • p.2.2.2 fHat.1 + b • q.2.2.2 fHat.1, _⟩ + fHat.1
    rw [h1, h2]; conv_lhs => rw [hpc_eq, hqc_eq]
    simp only [smul_add]
    exact (by abel : _ =
      (a • horizonShiftOp T A ⟨p.1 fHat.1, hpA⟩ + b • horizonShiftOp T A ⟨q.1 fHat.1, hqA⟩) +
      (a • horizonDiagOp T C ⟨p.2.2.2 fHat.1, hpC⟩ +
        b • horizonDiagOp T C ⟨q.2.2.2 fHat.1, hqC⟩) +
      (a • fHat.1 + b • fHat.1)).trans (by rw [hf])
  · intro h
    rcases hpd h with ⟨hpA, hpC, hpd_eq⟩; rcases hqd h with ⟨hqA, hqC, hqd_eq⟩
    rcases pmap_combo_eq (horizonShiftOp T A) (horizonDiagOp T C) (a := a) (b := b)
      hpA hqA hpC hqC with ⟨h1, h2⟩
    refine ⟨(horizonShiftOp T A).domain.add_mem ((horizonShiftOp T A).domain.smul_mem a hpA)
        ((horizonShiftOp T A).domain.smul_mem b hqA),
      (horizonDiagOp T C).domain.add_mem ((horizonDiagOp T C).domain.smul_mem a hpC)
        ((horizonDiagOp T C).domain.smul_mem b hqC), ?_⟩
    change a • p.2.1 h + b • q.2.1 h =
      horizonShiftOp T A ⟨a • p.2.1 h + b • q.2.1 h, _⟩ +
        horizonDiagOp T C ⟨a • p.2.2.1 h + b • q.2.2.1 h, _⟩
    rw [h1, h2]; conv_lhs => rw [hpd_eq, hqd_eq]
    simp only [smul_add]; abel

/-- Constrained output-feedback SLP domain `boundedSLPOFSet T A B C ∩ S`. -/
def constrainedSLPOFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (S : Set (BoundedOFCLMTuple T X U Y)) : Set (BoundedOFCLMTuple T X U Y) :=
  boundedSLPOFSet T A B C ∩ S

/-- Definitional unfolding of `constrainedSLPOFSet`. -/
theorem constrainedSLPOFSet_def (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (S : Set (BoundedOFCLMTuple T X U Y)) :
    constrainedSLPOFSet T A B C S = boundedSLPOFSet T A B C ∩ S := rfl

/-- Intersecting `boundedSLPOFSet` with a convex structural constraint set `S` is convex. -/
theorem convex_constrainedSLPOFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    {S : Set (BoundedOFCLMTuple T X U Y)} (hS : Convex ℝ S) :
    Convex ℝ (constrainedSLPOFSet T A B C S) := (convex_boundedSLPOFSet T A B C).inter hS

/-- Any globally convex objective `J` remains convex on `constrainedSLPOFSet T A B C S`. -/
theorem convexOn_constrainedSLPOFSet (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    {S : Set (BoundedOFCLMTuple T X U Y)} (hS : Convex ℝ S)
    {J : BoundedOFCLMTuple T X U Y → ℝ} (hJ : ConvexOn ℝ Set.univ J) :
    ConvexOn ℝ (constrainedSLPOFSet T A B C S) J :=
  hJ.subset (Set.subset_univ _) (convex_constrainedSLPOFSet T A B C hS)

end ConstrainedConvexity

/-! #### Example 3: Linear Boltzmann integral dynamics & locality constraints -/

/-- Planar spatial $L^2(\Omega)$ Hilbert space on $\Omega \subseteq \mathbb{R}^2$. -/
abbrev L2Domain (Ω : Set Plane2) : Type := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)

/-- Planar Hilbert–Schmidt kernel space $L^2(\Omega \times \Omega)$. -/
abbrev L2Kernel (Ω : Set Plane2) : Type :=
  MeasureTheory.Lp ℝ 2 ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))

/-- Continuous linear actuator point-evaluation operator $T_u : C(\Omega, \mathbb{R}) \to
\mathbb{R}^{n_u}$. -/
def actuatorEvalCLM {Ω : Set Plane2} {nu : ℕ} (uLoc : Fin nu → Ω) :
    C(Ω, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nu) where
  toLinearMap := { toFun := fun v ↦ WithLp.toLp 2 fun l ↦ v (uLoc l)
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ continuous_eval_const (uLoc l))

/-- Definitional unfolding of `actuatorEvalCLM`. -/
theorem actuatorEvalCLM_def {Ω : Set Plane2} {nu : ℕ} (uLoc : Fin nu → Ω) (v : C(Ω, ℝ)) :
    actuatorEvalCLM uLoc v = WithLp.toLp 2 fun l ↦ v (uLoc l) := rfl

/-- Coordinatewise evaluation of `actuatorEvalCLM`. -/
@[simp, grind =] theorem actuatorEvalCLM_apply {Ω : Set Plane2} {nu : ℕ} (uLoc : Fin nu → Ω)
    (v : C(Ω, ℝ)) (l : Fin nu) : actuatorEvalCLM uLoc v l = v (uLoc l) := rfl

/-- Restricting continuous $v : \mathbb{R}^2 \to \mathbb{R}$ to $\Omega$ agrees with
`actuatorEval`. -/
theorem actuatorEvalCLM_restrict_eq_actuatorEval {Ω : Set Plane2} {nu : ℕ} (uLoc : Fin nu → Ω)
    (v : Plane2 → ℝ) (hv : Continuous v) :
    actuatorEvalCLM uLoc ⟨Ω.domRestrict v, hv.continuousOn.domRestrict⟩ =
      actuatorEval (fun l ↦ (uLoc l : Plane2)) v := rfl

/-- Bounded self-adjoint Boltzmann scattering convolution operator on $L^2(\Omega)$. -/
def boltzmannScatteringCLM (Ω : Set Plane2) {r : ℝ} (hr : 0 < r) : L2Domain Ω →L[ℝ] L2Domain Ω :=
  MeasureTheory.domainConvL2CLM (cosineBumpKernel_even r)
    (((continuous_cosineBumpKernel hr).integrable_of_hasCompactSupport
      (hasCompactSupport_cosineBumpKernel r)).hasBoundedKernelSlice Ω)

/-- Almost-everywhere integral formula for `boltzmannScatteringCLM` on $\Omega$. -/
theorem coeFn_boltzmannScatteringCLM_ae (Ω : Set Plane2) {r : ℝ} (hr : 0 < r) (x : L2Domain Ω) :
    (boltzmannScatteringCLM Ω hr x : Plane2 → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω]
      fun z ↦ ∫ z' in Ω, cosineBumpKernel r (z - z') * x z' := by
  filter_upwards [MeasureTheory.coeFn_domainConvL2CLM (cosineBumpKernel_even r)
    (((continuous_cosineBumpKernel hr).integrable_of_hasCompactSupport
      (hasCompactSupport_cosineBumpKernel r)).hasBoundedKernelSlice Ω) x] with z hz
  rw [boltzmannScatteringCLM, hz, MeasureTheory.domainConv_apply]

/-- `boltzmannScatteringCLM Ω hr` is self-adjoint on $L^2(\Omega)$. -/
theorem isSelfAdjoint_boltzmannScatteringCLM (Ω : Set Plane2) {r : ℝ} (hr : 0 < r) :
    IsSelfAdjoint (boltzmannScatteringCLM Ω hr) :=
  MeasureTheory.isSelfAdjoint_domainConvL2CLM (cosineBumpKernel_even r)
    (((continuous_cosineBumpKernel hr).integrable_of_hasCompactSupport
      (hasCompactSupport_cosineBumpKernel r)).hasBoundedKernelSlice Ω)

/-- Bounded finite-rank Boltzmann control operator $B^* : \mathbb{R}^{n_u} \to L^2(\Omega)$. -/
def boltzmannControlCLM {nu : ℕ} (Ω : Set Plane2) (b : Fin nu → L2Domain Ω) :
    EuclideanSpace ℝ (Fin nu) →L[ℝ] L2Domain Ω :=
  ∑ l : Fin nu, (((ContinuousLinearMap.proj (R := ℝ) l).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nu ↦ ℝ)).toContinuousLinearMap)).smulRight (b l)

/-- Definitional unfolding of `boltzmannControlCLM`. -/
theorem boltzmannControlCLM_def {nu : ℕ} (Ω : Set Plane2) (b : Fin nu → L2Domain Ω) :
    boltzmannControlCLM Ω b = ∑ l : Fin nu, (((ContinuousLinearMap.proj (R := ℝ) l).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nu ↦ ℝ)).toContinuousLinearMap)).smulRight
      (b l) := rfl

/-- Action of `boltzmannControlCLM Ω b` on $u \in \mathbb{R}^{n_u}$. -/
@[simp, grind =] theorem boltzmannControlCLM_apply {nu : ℕ} (Ω : Set Plane2)
    (b : Fin nu → L2Domain Ω) (u : EuclideanSpace ℝ (Fin nu)) :
    boltzmannControlCLM Ω b u = ∑ l : Fin nu, u l • b l := by simp [boltzmannControlCLM_def]

/-- Hilbert-space adjoint $B : L^2(\Omega) \to \mathbb{R}^{n_u}$ of `boltzmannControlCLM`. -/
theorem boltzmannControlCLM_adjoint_apply {nu : ℕ} (Ω : Set Plane2) (b : Fin nu → L2Domain Ω)
    (f : L2Domain Ω) : (boltzmannControlCLM Ω b).adjoint f = WithLp.toLp 2 fun l ↦ ⟪b l, f⟫_ℝ := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, boltzmannControlCLM_apply, sum_inner,
    PiLp.inner_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [inner_smul_left, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Coordinatewise evaluation of `(boltzmannControlCLM Ω b).adjoint f`. -/
@[simp, grind =] theorem boltzmannControlCLM_adjoint_coord {nu : ℕ} (Ω : Set Plane2)
    (b : Fin nu → L2Domain Ω) (f : L2Domain Ω) (l : Fin nu) :
    (boltzmannControlCLM Ω b).adjoint f l = ⟪b l, f⟫_ℝ := by rw [boltzmannControlCLM_adjoint_apply]

/-- Radius-$r$ locality kernel subspace of $L^2(\Omega \times \Omega)$. -/
def localKernelSubmodule (Ω : Set Plane2) (r : ℝ) : Submodule ℝ (L2Kernel Ω) where
  carrier := {k : L2Kernel Ω |
    ∀ᵐ p ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)),
      r < ‖p.1 - p.2‖ → (k : Plane2 × Plane2 → ℝ) p = 0}
  zero_mem' := by
    change ∀ᵐ p ∂_, _; filter_upwards [Lp.coeFn_zero ℝ 2
      ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))] with _ hp _
    exact hp
  add_mem' {k₁ k₂} hk₁ hk₂ := by
    change ∀ᵐ p ∂_, _; filter_upwards [Lp.coeFn_add k₁ k₂, hk₁, hk₂] with p hp h1 h2 hr
    rw [hp, Pi.add_apply, h1 hr, h2 hr, add_zero]
  smul_mem' c {k} hk := by
    change ∀ᵐ p ∂_, _; filter_upwards [Lp.coeFn_smul c k, hk] with p hp h1 hr
    rw [hp, Pi.smul_apply, h1 hr, smul_zero]

/-- Membership criterion for `localKernelSubmodule Ω r`. -/
@[simp, grind =] theorem mem_localKernelSubmodule_iff {Ω : Set Plane2} {r : ℝ} {k : L2Kernel Ω} :
    k ∈ localKernelSubmodule Ω r ↔
      ∀ᵐ p ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)),
        r < ‖p.1 - p.2‖ → (k : Plane2 × Plane2 → ℝ) p = 0 := Iff.rfl

/-- The radius-$r$ locality kernel constraint set is convex over $\mathbb{R}$. -/
theorem convex_localKernelSubmodule (Ω : Set Plane2) (r : ℝ) :
    Convex ℝ (localKernelSubmodule Ω r : Set (L2Kernel Ω)) := (localKernelSubmodule Ω r).convex

/-- Square-integrability of $(\tilde z, z) \mapsto \mathrm{cosineBumpKernel}\,r\,(z - \tilde z)$
on compact $\Omega \times \Omega$. -/
theorem memLp_two_localCosineBump {Ω : Set Plane2} (hΩc : IsCompact Ω) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.MemLp (fun p : Plane2 × Plane2 ↦ cosineBumpKernel r (p.2 - p.1)) 2
      ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) := by
  have _ : Fact (MeasureTheory.volume Ω < ⊤) := ⟨hΩc.measure_lt_top⟩
  refine MeasureTheory.MemLp.of_bound (((continuous_cosineBumpKernel hr).comp
    (continuous_snd.sub continuous_fst)).aestronglyMeasurable) 1 (.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (cosineBumpKernel_nonneg r _)]; exact cosineBumpKernel_le_one r _

/-- Concrete locality-constrained kernel $(\tilde z, z) \mapsto a(z - \tilde z)$ in `L2Kernel Ω`. -/
def localCosineBumpKernel (Ω : Set Plane2) (hΩc : IsCompact Ω) {r : ℝ} (hr : 0 < r) : L2Kernel Ω :=
  (memLp_two_localCosineBump hΩc hr).toLp fun p ↦ cosineBumpKernel r (p.2 - p.1)

/-- Almost-everywhere representative of `localCosineBumpKernel`. -/
theorem coeFn_localCosineBumpKernel_ae (Ω : Set Plane2) (hΩc : IsCompact Ω) {r : ℝ} (hr : 0 < r) :
    (localCosineBumpKernel Ω hΩc hr : Plane2 × Plane2 → ℝ) =ᵐ[
      (MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)]
      fun p ↦ cosineBumpKernel r (p.2 - p.1) := (memLp_two_localCosineBump hΩc hr).coeFn_toLp

/-- `localCosineBumpKernel Ω hΩc hr` belongs to `localKernelSubmodule Ω r`. -/
theorem localCosineBumpKernel_mem_localKernelSubmodule (Ω : Set Plane2) (hΩc : IsCompact Ω)
    {r : ℝ} (hr : 0 < r) : localCosineBumpKernel Ω hΩc hr ∈ localKernelSubmodule Ω r := by
  rw [mem_localKernelSubmodule_iff]
  filter_upwards [coeFn_localCosineBumpKernel_ae Ω hΩc hr] with p hp hdist
  rw [hp]; exact cosineBumpKernel_eq_zero_of_lt_norm (by rwa [norm_sub_rev])

/-- Non-degeneracy of `localCosineBumpKernel` whenever compact $\Omega \subseteq \mathbb{R}^2$
contains `Metric.ball z₀ δ` ($\delta > 0$). -/
theorem localCosineBumpKernel_ne_zero_of_ball_subset {Ω : Set Plane2} (hΩc : IsCompact Ω)
    {r : ℝ} (hr : 0 < r) {z₀ : Plane2} {δ : ℝ} (hδ : 0 < δ) (hsub : Metric.ball z₀ δ ⊆ Ω) :
    localCosineBumpKernel Ω hΩc hr ≠ 0 := by
  intro hzero; let ρ : ℝ := min δ (r / 4); have hρ : 0 < ρ := lt_min hδ (by positivity)
  let B : Set Plane2 := Metric.ball z₀ ρ
  have hBΩ : B ⊆ Ω := (Metric.ball_subset_ball (min_le_left δ (r / 4))).trans hsub
  let μ₂ := (MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)
  have hae0 : (fun p : Plane2 × Plane2 ↦ cosineBumpKernel r (p.2 - p.1)) =ᵐ[μ₂] 0 :=
    (coeFn_localCosineBumpKernel_ae Ω hΩc hr).symm.trans (hzero ▸ Lp.coeFn_zero ℝ 2 μ₂)
  have hB_meas0 : μ₂ (B ×ˢ B) = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae0)
    rcases p with ⟨z₁, z₂⟩; rcases hp with ⟨hz₁, hz₂⟩
    have hnorm : ‖z₂ - z₁‖ < r / 2 := by
      have h1 := lt_of_lt_of_le (Metric.mem_ball.mp hz₁) (min_le_right δ (r / 4))
      have h2 := lt_of_lt_of_le (Metric.mem_ball.mp hz₂) (min_le_right δ (r / 4))
      calc ‖z₂ - z₁‖ = ‖(z₂ - z₀) - (z₁ - z₀)‖ := by congr 1; abel
        _ ≤ ‖z₂ - z₀‖ + ‖z₁ - z₀‖ := norm_sub_le _ _
        _ < r / 4 + r / 4 := add_lt_add h2 h1
        _ = r / 2 := by ring
    have hcos : 0 ≤ Real.cos (Real.pi * ‖z₂ - z₁‖ / r) := Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (by positivity)).trans
        (div_nonneg (mul_nonneg Real.pi_pos.le (norm_nonneg (z₂ - z₁))) hr.le),
       (div_le_iff₀ hr).mpr (by nlinarith [Real.pi_pos])⟩
    have hval : (1 / 2 : ℝ) ≤ cosineBumpKernel r (z₂ - z₁) := by
      rw [cosineBumpKernel_of_norm_le (by linarith)]; linarith
    change cosineBumpKernel r (z₂ - z₁) ≠ 0; linarith
  have hB_pos : 0 < μ₂ (B ×ˢ B) := by
    rw [Measure.prod_prod, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_self_of_subset_left hBΩ]
    exact ENNReal.mul_pos (Metric.measure_ball_pos MeasureTheory.volume z₀ hρ).ne'
      (Metric.measure_ball_pos MeasureTheory.volume z₀ hρ).ne'
  exact hB_pos.ne' hB_meas0

/-- Concrete benchmark witness on $\overline{B}(0, 1) \subseteq \mathbb{R}^2$ at $r = 1$. -/
theorem localCosineBumpKernel_closedBall_ne_zero :
    localCosineBumpKernel (Metric.closedBall (0 : Plane2) 1) (isCompact_closedBall 0 1)
      (r := 1) zero_lt_one ≠ 0 :=
  localCosineBumpKernel_ne_zero_of_ball_subset (isCompact_closedBall 0 1) zero_lt_one
    zero_lt_one Metric.ball_subset_closedBall

/-! ### Section 3.4: Disturbance-parallelizable and $xuy$-parallelizable synthesis -/

/-- Disturbance-parallelizable objective and constraint over a normed profile subspace
`E₁ : Submodule ℝ (Ω → ℝ)` and monotone outer map `φ₁ : ℝ → EReal`. -/
def IsDisturbanceParallelizable {Z M M₁ : Type*} (Ω : Set Z)
    (slice₁ : M → (Ω → M₁)) (J : M → EReal) (J₁ : M₁ → EReal)
    (P : M → ℝ) (P₁ : Ω → M₁ → ℝ) : Prop :=
  ∃ (E₁ : Submodule ℝ (Ω → ℝ)) (ng : NormedAddCommGroup E₁)
    (_ : @NormedSpace ℝ E₁ _ ng.toSeminormedAddCommGroup) (φ₁ : ℝ → EReal),
    Monotone φ₁ ∧
    (∀ ϑ : M, P ϑ = 0 → ∃ hψ : (fun zTilde : Ω ↦ (J₁ (slice₁ ϑ zTilde)).toReal) ∈ E₁,
      J ϑ = φ₁ (@Norm.norm E₁ ng.toNorm ⟨_, hψ⟩)) ∧
    (∀ ϑBar : M, (P ϑBar = 0 ∧ ∀ ϑ : M, P ϑ = 0 → J ϑBar ≤ J ϑ) ↔
      ∀ zTilde : Ω, P₁ zTilde (slice₁ ϑBar zTilde) = 0 ∧
        ∀ m : M₁, P₁ zTilde m = 0 → J₁ (slice₁ ϑBar zTilde) ≤ J₁ m)

/-- Definitional unfolding of `IsDisturbanceParallelizable`. -/
theorem isDisturbanceParallelizable_def {Z M M₁ : Type*} (Ω : Set Z)
    (slice₁ : M → (Ω → M₁)) (J : M → EReal) (J₁ : M₁ → EReal)
    (P : M → ℝ) (P₁ : Ω → M₁ → ℝ) :
    IsDisturbanceParallelizable Ω slice₁ J J₁ P P₁ ↔
      ∃ (E₁ : Submodule ℝ (Ω → ℝ)) (ng : NormedAddCommGroup E₁)
        (_ : @NormedSpace ℝ E₁ _ ng.toSeminormedAddCommGroup) (φ₁ : ℝ → EReal),
        Monotone φ₁ ∧
        (∀ ϑ : M, P ϑ = 0 → ∃ hψ : (fun zTilde : Ω ↦ (J₁ (slice₁ ϑ zTilde)).toReal) ∈ E₁,
          J ϑ = φ₁ (@Norm.norm E₁ ng.toNorm ⟨_, hψ⟩)) ∧
        (∀ ϑBar : M, (P ϑBar = 0 ∧ ∀ ϑ : M, P ϑ = 0 → J ϑBar ≤ J ϑ) ↔
          ∀ zTilde : Ω, P₁ zTilde (slice₁ ϑBar zTilde) = 0 ∧
            ∀ m : M₁, P₁ zTilde m = 0 → J₁ (slice₁ ϑBar zTilde) ≤ J₁ m) := Iff.rfl

/-- $xuy$-parallelizable objective and constraint over a normed profile subspace
`E₂ : Submodule ℝ (Ω → ℝ)` and monotone outer map `φ₂ : ℝ → EReal`. -/
def IsXUYParallelizable {Z M M₂ : Type*} (Ω : Set Z) (slice₂ : M → (Ω → M₂))
    (J : M → EReal) (J₂ : M₂ → EReal) (P : M → ℝ) (P₂ : Ω → M₂ → ℝ) : Prop :=
  IsDisturbanceParallelizable Ω slice₂ J J₂ P P₂

/-- Explicit existential unfolding of `IsXUYParallelizable`. -/
theorem isXUYParallelizable_def {Z M M₂ : Type*} (Ω : Set Z) (slice₂ : M → (Ω → M₂))
    (J : M → EReal) (J₂ : M₂ → EReal) (P : M → ℝ) (P₂ : Ω → M₂ → ℝ) :
    IsXUYParallelizable Ω slice₂ J J₂ P P₂ ↔
      ∃ (E₂ : Submodule ℝ (Ω → ℝ)) (ng : NormedAddCommGroup E₂)
        (_ : @NormedSpace ℝ E₂ _ ng.toSeminormedAddCommGroup) (φ₂ : ℝ → EReal),
        Monotone φ₂ ∧
        (∀ ϑ : M, P ϑ = 0 → ∃ hψ : (fun z : Ω ↦ (J₂ (slice₂ ϑ z)).toReal) ∈ E₂,
          J ϑ = φ₂ (@Norm.norm E₂ ng.toNorm ⟨_, hψ⟩)) ∧
        (∀ ϑBar : M, (P ϑBar = 0 ∧ ∀ ϑ : M, P ϑ = 0 → J ϑBar ≤ J ϑ) ↔
          ∀ z : Ω, P₂ z (slice₂ ϑBar z) = 0 ∧ ∀ m : M₂, P₂ z m = 0 → J₂ (slice₂ ϑBar z) ≤ J₂ m) :=
  Iff.rfl

/-- Row-column duality between `IsXUYParallelizable` and `IsDisturbanceParallelizable`. -/
theorem isXUYParallelizable_iff_isDisturbanceParallelizable {Z M M₂ : Type*} (Ω : Set Z)
    (slice₂ : M → (Ω → M₂)) (J : M → EReal) (J₂ : M₂ → EReal) (P : M → ℝ) (P₂ : Ω → M₂ → ℝ) :
    IsXUYParallelizable Ω slice₂ J J₂ P P₂ ↔ IsDisturbanceParallelizable Ω slice₂ J J₂ P P₂ :=
  Iff.rfl

/-! #### Monotone $L^1(\Omega)$ sufficient criterion for disturbance-parallelizability -/

/-- Zero-extension of a domain profile `ψ : Ω → ℝ` to the ambient space `Z`. -/
def extendProfileZero {Z : Type*} (Ω : Set Z) (ψ : Ω → ℝ) (z : Z) : ℝ :=
  Function.extend Subtype.val ψ 0 z

/-- On `z : Ω`, `extendProfileZero Ω ψ z.1` evaluates to `ψ z`. -/
@[simp, grind =]
theorem extendProfileZero_coe {Z : Type*} (Ω : Set Z) (ψ : Ω → ℝ) (z : Ω) :
    extendProfileZero Ω ψ z.1 = ψ z := Subtype.val_injective.extend_apply ψ 0 z

/-- Subspace of continuous real profiles on `Ω : Set Z`. -/
def continuousProfileSubmodule {Z : Type*} [TopologicalSpace Z] (Ω : Set Z) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {ψ : Ω → ℝ | Continuous ψ}
  zero_mem' := continuous_const
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' _ {_} h := continuous_const.smul h

private lemma memLp_one_extendProfileZero {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Z) {Ω : Set Z} (hΩm : MeasurableSet Ω) (hΩc : IsCompact Ω)
    [IsFiniteMeasure (μ.restrict Ω)] (ψ : continuousProfileSubmodule Ω) :
    MeasureTheory.MemLp (extendProfileZero Ω ψ.1) 1 (μ.restrict Ω) := by
  have hcontOn : ContinuousOn (extendProfileZero Ω ψ.1) Ω := by
    rw [continuousOn_iff_continuous_domRestrict, show Ω.domRestrict (extendProfileZero Ω ψ.1) = ψ.1
      from funext fun x ↦ extendProfileZero_coe Ω ψ.1 x]; exact ψ.2
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp hΩc).exists_bound_of_continuousOn
    ψ.2.continuousOn
  refine MeasureTheory.MemLp.of_bound (hcontOn.aestronglyMeasurable hΩm) C ?_
  filter_upwards [ae_restrict_mem hΩm] with z hz
  rw [extendProfileZero_coe Ω ψ.1 ⟨z, hz⟩]; exact hC ⟨z, hz⟩ (Set.mem_univ _)

private def continuousProfileToL1 {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Z) {Ω : Set Z} (hΩm : MeasurableSet Ω) (hΩc : IsCompact Ω)
    [IsFiniteMeasure (μ.restrict Ω)] :
    continuousProfileSubmodule Ω →ₗ[ℝ] MeasureTheory.Lp ℝ 1 (μ.restrict Ω) where
  toFun ψ := (memLp_one_extendProfileZero μ hΩm hΩc ψ).toLp (extendProfileZero Ω ψ.1)
  map_add' _ _ := by
    rw [← MeasureTheory.MemLp.toLp_add]; refine MeasureTheory.MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem hΩm] with z hz; simp [extendProfileZero_coe Ω _ ⟨z, hz⟩]
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← MeasureTheory.MemLp.toLp_const_smul]
    refine MeasureTheory.MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem hΩm] with z hz; simp [extendProfileZero_coe Ω _ ⟨z, hz⟩]

private lemma continuousProfileToL1_injective {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Z) {Ω : Set Z} (hΩm : MeasurableSet Ω) (hΩc : IsCompact Ω)
    [IsFiniteMeasure (μ.restrict Ω)]
    (hPos : ∀ U : Set Z, IsOpen U → (U ∩ Ω).Nonempty → 0 < μ (U ∩ Ω)) :
    Function.Injective (continuousProfileToL1 μ hΩm hΩc) := by
  intro ψ₁ ψ₂ hEq; let ψ := ψ₁ - ψ₂
  have hψ0 : continuousProfileToL1 μ hΩm hΩc ψ = 0 := by simp [ψ, map_sub, hEq]
  suffices hzero : ψ = 0 from sub_eq_zero.mp hzero
  by_contra hne
  have hex : ∃ x₀ : Ω, ψ.1 x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
  rcases hex with ⟨x₀, hx₀⟩
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp (isOpen_ne_fun ψ.2 continuous_const)
  have hx₀U : x₀.1 ∈ U ∩ Ω := ⟨by change x₀ ∈ Subtype.val ⁻¹' U; rw [hU_pre]; exact hx₀, x₀.2⟩
  have hae0 : extendProfileZero Ω ψ.1 =ᵐ[μ.restrict Ω] 0 :=
    ((memLp_one_extendProfileZero μ hΩm hΩc ψ).coeFn_toLp).symm.trans
      (by
        change (continuousProfileToL1 μ hΩm hΩc ψ : Z → ℝ) =ᵐ[μ.restrict Ω] 0
        rw [hψ0]
        exact Lp.coeFn_zero ℝ 1 (μ.restrict Ω))
  have hnull : (μ.restrict Ω) (U ∩ Ω) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae0)
    have hmem : (⟨z, hz.2⟩ : Ω) ∈ Subtype.val ⁻¹' U := hz.1
    rw [hU_pre] at hmem; change extendProfileZero Ω ψ.1 z ≠ 0
    rwa [extendProfileZero_coe Ω ψ.1 ⟨z, hz.2⟩]
  rw [Measure.restrict_apply (hU_open.measurableSet.inter hΩm), Set.inter_assoc,
    Set.inter_self] at hnull
  exact (hPos U hU_open ⟨x₀.1, hx₀U⟩).ne' hnull

private lemma continuousProfileToL1_norm_eq_integral {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) {Ω : Set Z} (hΩm : MeasurableSet Ω)
    (hΩc : IsCompact Ω) [IsFiniteMeasure (μ.restrict Ω)] (ψ : continuousProfileSubmodule Ω) :
    ‖continuousProfileToL1 μ hΩm hΩc ψ‖ = ∫ z in Ω, |extendProfileZero Ω ψ.1 z| ∂μ := by
  have hmem := memLp_one_extendProfileZero μ hΩm hΩc ψ
  calc ‖continuousProfileToL1 μ hΩm hΩc ψ‖
    _ = (∫⁻ z in Ω, ‖extendProfileZero Ω ψ.1 z‖ₑ ∂μ).toReal := by
        change ‖hmem.toLp (extendProfileZero Ω ψ.1)‖ = _
        rw [Lp.norm_toLp _ hmem, MeasureTheory.eLpNorm_one_eq_lintegral_eNorm]
        exact hmem.aestronglyMeasurable
    _ = ∫ z in Ω, ‖extendProfileZero Ω ψ.1 z‖ ∂μ :=
        (integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable).symm
    _ = ∫ z in Ω, |extendProfileZero Ω ψ.1 z| ∂μ := by simp_rw [Real.norm_eq_abs]

/-- **General $L^1(\Omega)$ sufficient criterion for disturbance-parallelizability**. -/
theorem isDisturbanceParallelizable_of_lp_monotone {Z M M₁ : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z)
    {Ω : Set Z} (hΩm : MeasurableSet Ω) (hΩc : IsCompact Ω) [IsFiniteMeasure (μ.restrict Ω)]
    (hPos : ∀ U : Set Z, IsOpen U → (U ∩ Ω).Nonempty → 0 < μ (U ∩ Ω))
    (slice₁ : M → (Ω → M₁)) (J : M → EReal) (J₀ : M₁ → ℝ)
    (P : M → ℝ) (P₁ : Ω → M₁ → ℝ) (φ₁ : ℝ → EReal) (hJ₀_nonneg : ∀ m : M₁, 0 ≤ J₀ m)
    (hφ_mono : Monotone φ₁) (hφ_strict : StrictMonoOn φ₁ (Set.Ici 0))
    (hP_iff : ∀ ϑ : M, P ϑ = 0 ↔ ∀ zTilde : Ω, P₁ zTilde (slice₁ ϑ zTilde) = 0)
    (hCont : ∀ ϑ : M, P ϑ = 0 → Continuous (fun zTilde : Ω ↦ J₀ (slice₁ ϑ zTilde)))
    (hJ_eq : ∀ ϑ : M, P ϑ = 0 →
      J ϑ = φ₁ (∫ z in Ω, extendProfileZero Ω (fun zTilde ↦ J₀ (slice₁ ϑ zTilde)) z ∂μ))
    (hOpt : ∃ ϑOpt : M, P ϑOpt = 0 ∧
      ∀ (zTilde : Ω) (m : M₁), P₁ zTilde m = 0 → J₀ (slice₁ ϑOpt zTilde) ≤ J₀ m) :
    IsDisturbanceParallelizable Ω slice₁ J (fun m ↦ (J₀ m : EReal)) P P₁ := by
  let L := continuousProfileToL1 μ hΩm hΩc
  have hL_inj := continuousProfileToL1_injective μ hΩm hΩc hPos
  let ng := NormedAddCommGroup.induced (continuousProfileSubmodule Ω)
    (MeasureTheory.Lp ℝ 1 (μ.restrict Ω)) L hL_inj
  let ns : @NormedSpace ℝ (continuousProfileSubmodule Ω) _ ng.toSeminormedAddCommGroup :=
    NormedSpace.induced ℝ (continuousProfileSubmodule Ω) (MeasureTheory.Lp ℝ 1 (μ.restrict Ω)) L
  have hnorm_nn : ∀ (ψ : continuousProfileSubmodule Ω), (∀ x : Ω, 0 ≤ ψ.1 x) →
      @Norm.norm (continuousProfileSubmodule Ω) ng.toNorm ψ =
        ∫ z in Ω, extendProfileZero Ω ψ.1 z ∂μ := fun ψ hnn ↦ by
    change ‖L ψ‖ = _; rw [continuousProfileToL1_norm_eq_integral μ hΩm hΩc ψ]
    exact setIntegral_congr_fun hΩm fun z hz ↦ by
      rw [extendProfileZero_coe Ω ψ.1 ⟨z, hz⟩, abs_of_nonneg (hnn ⟨z, hz⟩)]
  have hint_prof : ∀ ψ : continuousProfileSubmodule Ω,
      IntegrableOn (extendProfileZero Ω ψ.1) Ω μ := fun ψ ↦
    MeasureTheory.memLp_one_iff_integrable.mp (memLp_one_extendProfileZero μ hΩm hΩc ψ)
  refine ⟨continuousProfileSubmodule Ω, ng, ns, φ₁, hφ_mono, fun ϑ hP ↦ ?_, fun ϑBar ↦ ?_⟩
  · have hψ_mem : (fun zTilde : Ω ↦ ((J₀ (slice₁ ϑ zTilde) : EReal)).toReal) ∈
        continuousProfileSubmodule Ω := by
      rw [show (fun zTilde : Ω ↦ ((J₀ (slice₁ ϑ zTilde) : EReal)).toReal) =
        fun zTilde : Ω ↦ J₀ (slice₁ ϑ zTilde) from funext fun _ ↦ EReal.toReal_coe _]
      exact hCont ϑ hP
    refine ⟨hψ_mem, ?_⟩; rw [hJ_eq ϑ hP]; congr 1; symm
    rw [hnorm_nn ⟨_, hψ_mem⟩ (fun x ↦ by
      change 0 ≤ ((J₀ (slice₁ ϑ x) : EReal)).toReal; rw [EReal.toReal_coe]; exact hJ₀_nonneg _)]
    refine setIntegral_congr_fun hΩm fun z hz ↦ ?_
    rw [extendProfileZero_coe Ω _ ⟨z, hz⟩, extendProfileZero_coe Ω _ ⟨z, hz⟩]
    exact EReal.toReal_coe _
  · refine ⟨?_, fun hPointwise ↦ ?_⟩
    · rintro ⟨hP_bar, hMin_global⟩; obtain ⟨ϑOpt, hP_opt, hMin_opt⟩ := hOpt
      have hSlices_bar := (hP_iff ϑBar).mp hP_bar
      let ψBar : continuousProfileSubmodule Ω := ⟨_, hCont ϑBar hP_bar⟩
      let ψOpt : continuousProfileSubmodule Ω := ⟨_, hCont ϑOpt hP_opt⟩
      have hJ_le : J ϑBar ≤ J ϑOpt := hMin_global ϑOpt hP_opt
      rw [hJ_eq ϑBar hP_bar, hJ_eq ϑOpt hP_opt] at hJ_le
      have hint_le : (∫ z in Ω, extendProfileZero Ω ψBar.1 z ∂μ) ≤
          ∫ z in Ω, extendProfileZero Ω ψOpt.1 z ∂μ := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hJ_le (hφ_strict
          (setIntegral_nonneg hΩm fun z hz ↦ by
            rw [extendProfileZero_coe Ω _ ⟨z, hz⟩]; exact hJ₀_nonneg _)
          (setIntegral_nonneg hΩm fun z hz ↦ by
            rw [extendProfileZero_coe Ω _ ⟨z, hz⟩]; exact hJ₀_nonneg _) hgt)
      let ψDiff : continuousProfileSubmodule Ω := ψBar - ψOpt
      have hnorm_diff : @Norm.norm (continuousProfileSubmodule Ω) ng.toNorm ψDiff ≤ 0 := by
        rw [hnorm_nn ψDiff (fun x ↦ sub_nonneg.mpr (hMin_opt x _ (hSlices_bar x)))]
        have hsub_eq : ∫ z in Ω, extendProfileZero Ω ψDiff.1 z ∂μ =
            (∫ z in Ω, extendProfileZero Ω ψBar.1 z ∂μ) -
              ∫ z in Ω, extendProfileZero Ω ψOpt.1 z ∂μ := by
          rw [← integral_sub (hint_prof ψBar) (hint_prof ψOpt)]
          refine setIntegral_congr_fun hΩm fun z hz ↦ ?_
          rw [extendProfileZero_coe Ω ψDiff.1 ⟨z, hz⟩]; change ψBar.1 ⟨z, hz⟩ - ψOpt.1 ⟨z, hz⟩ = _
          rw [extendProfileZero_coe Ω ψBar.1 ⟨z, hz⟩, extendProfileZero_coe Ω ψOpt.1 ⟨z, hz⟩]
        linarith
      have hDiff0 : ψDiff = 0 := hL_inj (by
        rw [map_zero]; exact norm_eq_zero.mp (le_antisymm hnorm_diff (norm_nonneg (L ψDiff))))
      exact fun zTilde ↦ ⟨hSlices_bar zTilde, fun m hm ↦ EReal.coe_le_coe_iff.mpr
        ((sub_eq_zero.mp (congrFun (congrArg Subtype.val hDiff0) zTilde)).trans_le
          (hMin_opt zTilde m hm))⟩
    · have hP_bar : P ϑBar = 0 := (hP_iff ϑBar).mpr fun zTilde ↦ (hPointwise zTilde).1
      refine ⟨hP_bar, fun ϑ hP ↦ ?_⟩; rw [hJ_eq ϑBar hP_bar, hJ_eq ϑ hP]; apply hφ_mono
      refine setIntegral_mono_on (hint_prof ⟨_, hCont ϑBar hP_bar⟩)
        (hint_prof ⟨_, hCont ϑ hP⟩) hΩm fun z hz ↦ ?_
      rw [extendProfileZero_coe Ω _ ⟨z, hz⟩, extendProfileZero_coe Ω _ ⟨z, hz⟩]
      exact EReal.coe_le_coe_iff.mp ((hPointwise ⟨z, hz⟩).2 _ ((hP_iff ϑ).mp hP ⟨z, hz⟩))

/-! #### Concrete Section 4 Boltzmann LQR instantiation of `IsDisturbanceParallelizable` -/

/-- Space of continuous closed-loop kernel pairs $(\vartheta_x, \vartheta_u)$ on $\mathbb{R}^2
\times \mathbb{R}^2$. -/
abbrev Section4KernelSpace : Type :=
  {p : (Fin 1 → Plane2 → Plane2 → ℝ) × (Fin 1 → Plane2 → Plane2 → ℝ) //
    Continuous (Function.uncurry (p.1 0)) ∧ Continuous (Function.uncurry (p.2 0))}

/-- Space of continuous spatial slice pairs $(\vartheta_x(\tilde z, \cdot),
\vartheta_u(\tilde z, \cdot))$ on $\mathbb{R}^2$. -/
abbrev Section4SliceSpace : Type :=
  {p : (Fin 1 → Plane2 → ℝ) × (Fin 1 → Plane2 → ℝ) // Continuous (p.1 0) ∧ Continuous (p.2 0)}

/-- Disturbance-slice extraction map from `Section4KernelSpace` to `Ω → Section4SliceSpace`. -/
def section4Slice₁ (Ω : Set Plane2) (ϑ : Section4KernelSpace) (zTilde : Ω) : Section4SliceSpace :=
  ⟨(fun idx ↦ ϑ.1.1 idx zTilde.1, fun idx ↦ ϑ.1.2 idx zTilde.1),
    ⟨ϑ.2.1.comp (continuous_const.prodMk continuous_id),
      ϑ.2.2.comp (continuous_const.prodMk continuous_id)⟩⟩

/-- Squared-$L^2(\Omega)$ slice SLP residual. -/
def section4SliceResidual (Ω : Set Plane2) (r : ℝ) (uLoc : Fin 1 → Plane2) (zTilde : Ω)
    (m : Section4SliceSpace) : ℝ :=
  ∫ z in Ω, (m.1.1 0 z - (cosineBumpKernel r (z - zTilde.1) +
    actuatorProfile r uLoc 0 z * actuatorEval uLoc (m.1.2 0) 0)) ^ 2

/-- Integrated $L^2(\Omega \times \Omega)$ global SLP residual on `Section4KernelSpace`. -/
def section4GlobalResidual (Ω : Set Plane2) (r : ℝ) (uLoc : Fin 1 → Plane2)
    (ϑ : Section4KernelSpace) : ℝ :=
  ∫ zTilde in Ω, ∫ z in Ω, (ϑ.1.1 0 zTilde z - (cosineBumpKernel r (z - zTilde) +
    actuatorProfile r uLoc 0 z * actuatorEval uLoc (ϑ.1.2 0 zTilde) 0)) ^ 2

private lemma closedBall_open_inter_volume_pos {R₀ : ℝ} (hR₀ : 0 < R₀) (U : Set Plane2)
    (hU : IsOpen U) (hNe : (U ∩ Metric.closedBall (0 : Plane2) R₀).Nonempty) :
    0 < MeasureTheory.volume (U ∩ Metric.closedBall (0 : Plane2) R₀) := by
  rcases hNe with ⟨x, hxU, hxB⟩
  have hcl : x ∈ closure (Metric.ball (0 : Plane2) R₀) := by
    rwa [closure_ball (0 : Plane2) hR₀.ne']
  obtain ⟨y, hyU, hyBall⟩ := mem_closure_iff.mp hcl U hU hxU
  exact ((hU.inter Metric.isOpen_ball).measure_pos MeasureTheory.volume ⟨y, hyU, hyBall⟩).trans_le
    (measure_mono (Set.inter_subset_inter_right U Metric.ball_subset_closedBall))

private lemma continuous_parametric_setIntegral_closedBall {R₀ : ℝ} (F : Plane2 → Plane2 → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun zTilde : Plane2 ↦ ∫ z in Metric.closedBall (0 : Plane2) R₀, F zTilde z := by
  let Ω := Metric.closedBall (0 : Plane2) R₀
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod
    (isCompact_closedBall (0 : Plane2) R₀)).exists_bound_of_continuousOn hF.continuousOn
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume.restrict Ω) (fun _ ↦ max M 0) ?_ ?_ ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with _ _
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact (hM (x, z) ⟨hx, hz⟩).trans (le_max_left M 0)
  · exact (continuous_const : Continuous fun _ : Plane2 ↦ max M 0).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane2) R₀)
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with _ _
    exact (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma setIntegral_eq_zero_iff_of_nonneg_closedBall {R₀ : ℝ} (hR₀ : 0 < R₀)
    {g : Plane2 → ℝ} (hg : Continuous g) (hnn : ∀ z ∈ Metric.closedBall (0 : Plane2) R₀, 0 ≤ g z) :
    (∫ z in Metric.closedBall (0 : Plane2) R₀, g z) = 0 ↔
      ∀ z ∈ Metric.closedBall (0 : Plane2) R₀, g z = 0 := by
  let Ω := Metric.closedBall (0 : Plane2) R₀
  have hΩc : IsCompact Ω := isCompact_closedBall 0 R₀
  refine ⟨fun hint0 z₀ hz₀ ↦ ?_, fun hall ↦ by
    rw [setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ hall z hz, integral_zero]⟩
  by_contra hne
  have hpos0 : 0 < g z₀ := lt_of_le_of_ne (hnn z₀ hz₀) (Ne.symm hne)
  let U : Set Plane2 := {z : Plane2 | g z₀ / 2 < g z}
  have hU : IsOpen U := isOpen_lt continuous_const hg
  have hvol_pos := closedBall_open_inter_volume_pos hR₀ U hU ⟨z₀, by simp [U]; linarith, hz₀⟩
  have hvol_lt_top : MeasureTheory.volume (U ∩ Ω) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top
  have hc_int : IntegrableOn (fun _ : Plane2 ↦ g z₀ / 2) (U ∩ Ω) MeasureTheory.volume :=
    ((continuous_const : Continuous fun _ : Plane2 ↦ g z₀ / 2).continuousOn.integrableOn_compact
      hΩc).mono_set Set.inter_subset_right
  have hconst_int : MeasureTheory.volume.real (U ∩ Ω) * (g z₀ / 2) = ∫ x in U ∩ Ω, g z₀ / 2 := by
    rw [setIntegral_const, smul_eq_mul]
  have hlow : MeasureTheory.volume.real (U ∩ Ω) * (g z₀ / 2) ≤ ∫ z in Ω, g z := by
    calc MeasureTheory.volume.real (U ∩ Ω) * (g z₀ / 2) = ∫ x in U ∩ Ω, g z₀ / 2 := hconst_int
      _ ≤ ∫ z in U ∩ Ω, g z := setIntegral_mono_on hc_int
        ((hg.continuousOn.integrableOn_compact hΩc).mono_set Set.inter_subset_right)
        (hU.measurableSet.inter measurableSet_closedBall) fun _ hz ↦ hz.1.le
      _ ≤ ∫ z in Ω, g z := setIntegral_mono_set (hg.continuousOn.integrableOn_compact hΩc)
        ((ae_restrict_mem measurableSet_closedBall).mono hnn)
        (Eventually.of_forall Set.inter_subset_right)
  have hstrict : 0 < MeasureTheory.volume.real (U ∩ Ω) * (g z₀ / 2) :=
    mul_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne) (by linarith)
  linarith

/-- **Concrete instantiation of `IsDisturbanceParallelizable` on Section 4's Boltzmann LQR
synthesis** on $\Omega = \overline{B}(0, R_0) \subseteq \mathbb{R}^2$ ($R_0, r, Q, R > 0$). -/
theorem isDisturbanceParallelizable_section4_boltzmann {R₀ r Q R : ℝ}
    (hR₀ : 0 < R₀) (hr : 0 < r) (hQ : 0 < Q) (hR : 0 < R) (uLoc : Fin 1 → Plane2) :
    let Ω : Set Plane2 := Metric.closedBall (0 : Plane2) R₀
    IsDisturbanceParallelizable Ω (section4Slice₁ Ω)
      (fun ϑ ↦ (disturbanceTotalCost Ω uLoc Q R ϑ.1.1 ϑ.1.2 : EReal))
      (fun m ↦ (disturbanceSliceCost Ω uLoc Q R m.1.1 m.1.2 : EReal))
      (section4GlobalResidual Ω r uLoc) (section4SliceResidual Ω r uLoc) := by
  let Ω : Set Plane2 := Metric.closedBall (0 : Plane2) R₀; let a := cosineBumpKernel r
  let b := actuatorProfile r uLoc 0; have hΩm : MeasurableSet Ω := measurableSet_closedBall
  have hΩc : IsCompact Ω := isCompact_closedBall (0 : Plane2) R₀
  have ha_cont : Continuous a := continuous_cosineBumpKernel hr
  have hb_cont : Continuous b := continuous_actuatorProfile hr uLoc 0
  have _ : Fact (MeasureTheory.volume Ω < ⊤) := ⟨measure_closedBall_lt_top⟩
  let D : ℝ := Q * (∫ z in Ω, (b z) ^ 2) + R
  have hD_pos : 0 < D := by
    have hb_nn : 0 ≤ ∫ z in Ω, (b z) ^ 2 := setIntegral_nonneg hΩm fun z _ ↦ sq_nonneg (b z)
    dsimp [D]; nlinarith
  let crossInt : Plane2 → ℝ := fun zTilde ↦ ∫ z in Ω, a (z - zTilde) * b z
  have hcross_cont := continuous_parametric_setIntegral_closedBall (R₀ := R₀)
    (fun zTilde z ↦ a (z - zTilde) * b z)
    ((ha_cont.comp (continuous_snd.sub continuous_fst)).mul (hb_cont.comp continuous_snd))
  let uStar : Plane2 → ℝ := fun zTilde ↦ -(Q * crossInt zTilde) / D
  have huStar_cont : Continuous uStar := (continuous_const.mul hcross_cont).neg.div_const D
  let ϑOpt : Section4KernelSpace :=
    ⟨(fun _ zTilde z ↦ a (z - zTilde) + b z * uStar zTilde, fun _ zTilde _ ↦ uStar zTilde),
      ⟨(ha_cont.comp (continuous_snd.sub continuous_fst)).add
        ((hb_cont.comp continuous_snd).mul (huStar_cont.comp continuous_fst)),
        huStar_cont.comp continuous_fst⟩⟩
  have hSliceRes_iff : ∀ (zTilde : Ω) (m : Section4SliceSpace),
      section4SliceResidual Ω r uLoc zTilde m = 0 ↔
        ∀ z ∈ Ω, m.1.1 0 z = a (z - zTilde.1) + b z * m.1.2 0 (uLoc 0) := fun zTilde m ↦
    (setIntegral_eq_zero_iff_of_nonneg_closedBall hR₀
      ((m.2.1.sub ((ha_cont.comp (continuous_id.sub continuous_const)).add
        (hb_cont.mul continuous_const))).pow 2) fun _ _ ↦ sq_nonneg _).trans
      (forall₂_congr fun _ _ ↦ sq_eq_zero_iff.trans sub_eq_zero)
  have hP_iff : ∀ ϑ : Section4KernelSpace, section4GlobalResidual Ω r uLoc ϑ = 0 ↔
      ∀ zTilde : Ω, section4SliceResidual Ω r uLoc zTilde (section4Slice₁ Ω ϑ zTilde) = 0 := by
    intro ϑ
    exact (setIntegral_eq_zero_iff_of_nonneg_closedBall hR₀
      (continuous_parametric_setIntegral_closedBall (R₀ := R₀)
        (fun (zTilde z : Plane2) ↦ (ϑ.1.1 0 zTilde z -
          (a (z - zTilde) + b z * ϑ.1.2 0 zTilde (uLoc 0))) ^ 2)
        (by exact (ϑ.2.1.sub ((ha_cont.comp (continuous_snd.sub continuous_fst)).add
          ((hb_cont.comp continuous_snd).mul
            (ϑ.2.2.comp (continuous_fst.prodMk (continuous_const (y := uLoc 0))))))).pow 2))
      fun _ _ ↦ setIntegral_nonneg hΩm fun _ _ ↦ sq_nonneg _).trans
      ⟨fun h zTilde ↦ h zTilde.1 zTilde.2, fun h w hw ↦ h ⟨w, hw⟩⟩
  have hCost_quad : ∀ (zTilde : Ω) (m : Section4SliceSpace),
      section4SliceResidual Ω r uLoc zTilde m = 0 → disturbanceSliceCost Ω uLoc Q R m.1.1 m.1.2 =
        D * (m.1.2 0 (uLoc 0)) ^ 2 + 2 * (Q * crossInt zTilde.1) * (m.1.2 0 (uLoc 0)) +
          Q * (∫ z in Ω, (a (z - zTilde.1)) ^ 2) := by
    intro zTilde m hm; have hall := (hSliceRes_iff zTilde m).mp hm; let u₀ : ℝ := m.1.2 0 (uLoc 0)
    have hint1 : IntegrableOn (fun z : Plane2 ↦ (a (z - zTilde.1)) ^ 2) Ω MeasureTheory.volume :=
      ((ha_cont.comp (continuous_id.sub (continuous_const (y := zTilde.1)))).pow 2).continuousOn
        |>.integrableOn_compact hΩc
    have hint2 : IntegrableOn (fun z : Plane2 ↦ 2 * u₀ * (a (z - zTilde.1) * b z))
        Ω MeasureTheory.volume :=
      ((continuous_const (y := 2 * u₀)).mul
        ((ha_cont.comp (continuous_id.sub (continuous_const (y := zTilde.1)))).mul hb_cont))
        |>.continuousOn.integrableOn_compact hΩc
    have hint3 : IntegrableOn (fun z : Plane2 ↦ u₀ ^ 2 * (b z) ^ 2) Ω MeasureTheory.volume :=
      ((continuous_const (y := u₀ ^ 2)).mul (hb_cont.pow 2)).continuousOn.integrableOn_compact hΩc
    have hint_eq : ∫ z in Ω, (m.1.1 0 z) ^ 2 = (∫ z in Ω, (a (z - zTilde.1)) ^ 2) +
        2 * u₀ * crossInt zTilde.1 + u₀ ^ 2 * (∫ z in Ω, (b z) ^ 2) := by
      calc ∫ z in Ω, (m.1.1 0 z) ^ 2
        _ = ∫ z in Ω, ((a (z - zTilde.1)) ^ 2 + 2 * u₀ * (a (z - zTilde.1) * b z)) +
              u₀ ^ 2 * (b z) ^ 2 :=
            setIntegral_congr_fun hΩm fun z hz ↦ by rw [hall z hz]; ring
        _ = (∫ z in Ω, (a (z - zTilde.1)) ^ 2 + 2 * u₀ * (a (z - zTilde.1) * b z)) +
              ∫ z in Ω, u₀ ^ 2 * (b z) ^ 2 :=
            integral_add ((hint1.add hint2).congr_fun (fun _ _ ↦ rfl) hΩm) hint3
        _ = (∫ z in Ω, (a (z - zTilde.1)) ^ 2) + 2 * u₀ * crossInt zTilde.1 +
              u₀ ^ 2 * (∫ z in Ω, (b z) ^ 2) := by
            rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    rw [disturbanceSliceCost_def, Fin.sum_univ_one]
    rw [hint_eq, show ‖actuatorEval uLoc (m.1.2 0)‖ ^ 2 = u₀ ^ 2 by
      simp [EuclideanSpace.real_norm_sq_eq, u₀]]; dsimp [D, u₀]; ring
  refine isDisturbanceParallelizable_of_lp_monotone MeasureTheory.volume hΩm hΩc
    (closedBall_open_inter_volume_pos hR₀) (section4Slice₁ Ω)
    (fun ϑ ↦ (disturbanceTotalCost Ω uLoc Q R ϑ.1.1 ϑ.1.2 : EReal))
    (fun m ↦ disturbanceSliceCost Ω uLoc Q R m.1.1 m.1.2)
    (section4GlobalResidual Ω r uLoc) (section4SliceResidual Ω r uLoc) Real.toEReal
    (fun _ ↦ by rw [disturbanceSliceCost_def, Fin.sum_univ_one]; positivity)
    EReal.coe_strictMono.monotone (EReal.coe_strictMono.strictMonoOn _) hP_iff ?_ ?_
    ⟨ϑOpt, (hP_iff ϑOpt).mpr fun zTilde ↦ (hSliceRes_iff zTilde _).mpr fun _ _ ↦ rfl, ?_⟩
  · intro ϑ _
    have h1 := continuous_parametric_setIntegral_closedBall (R₀ := R₀)
      (fun (zTilde z : Plane2) ↦ (ϑ.1.1 0 zTilde z) ^ 2) (by exact ϑ.2.1.pow 2)
    have h2 : Continuous fun zTilde : Plane2 ↦ (ϑ.1.2 0 zTilde (uLoc 0)) ^ 2 :=
      (ϑ.2.2.comp (continuous_id.prodMk continuous_const)).pow 2
    have htot : Continuous fun zTilde : Plane2 ↦ disturbanceSliceCost Ω uLoc Q R
        (fun idx ↦ ϑ.1.1 idx zTilde) (fun idx ↦ ϑ.1.2 idx zTilde) := by
      rw [show (fun zTilde : Plane2 ↦ disturbanceSliceCost Ω uLoc Q R
          (fun idx ↦ ϑ.1.1 idx zTilde) (fun idx ↦ ϑ.1.2 idx zTilde)) =
        fun zTilde : Plane2 ↦ Q * (∫ z in Ω, (ϑ.1.1 0 zTilde z) ^ 2) +
          R * (ϑ.1.2 0 zTilde (uLoc 0)) ^ 2 by
          ext zTilde; simp [disturbanceSliceCost_def, EuclideanSpace.real_norm_sq_eq]]
      exact (continuous_const.mul h1).add (continuous_const.mul h2)
    exact htot.comp continuous_subtype_val
  · intro ϑ _; congr 1; rw [disturbanceTotalCost_def]
    refine setIntegral_congr_fun hΩm fun z hz ↦ ?_; rw [extendProfileZero_coe Ω _ ⟨z, hz⟩]; rfl
  · intro zTilde m hm
    have hOpt_res := (hSliceRes_iff zTilde (section4Slice₁ Ω ϑOpt zTilde)).mpr fun _ _ ↦ rfl
    rw [hCost_quad zTilde m hm, hCost_quad zTilde (section4Slice₁ Ω ϑOpt zTilde) hOpt_res,
      show (section4Slice₁ Ω ϑOpt zTilde).1.2 0 (uLoc 0) = uStar zTilde.1 from rfl]
    have hgap : (D * (m.1.2 0 (uLoc 0)) ^ 2 + 2 * (Q * crossInt zTilde.1) * (m.1.2 0 (uLoc 0)) +
        Q * ∫ z in Ω, (a (z - zTilde.1)) ^ 2) -
      (D * (uStar zTilde.1) ^ 2 + 2 * (Q * crossInt zTilde.1) * (uStar zTilde.1) +
        Q * ∫ z in Ω, (a (z - zTilde.1)) ^ 2) = D * (m.1.2 0 (uLoc 0) - uStar zTilde.1) ^ 2 := by
      dsimp [uStar]; field_simp [hD_pos.ne']; ring
    linarith [mul_nonneg hD_pos.le (sq_nonneg (m.1.2 0 (uLoc 0) - uStar zTilde.1))]
end
end Papers.arxiv_2410_02658
