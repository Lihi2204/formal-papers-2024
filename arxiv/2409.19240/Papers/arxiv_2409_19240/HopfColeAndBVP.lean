module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2409_19240.Defs

import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Hopf–Cole Reduction and Laplace-Domain Two-Point BVP

Formalizes the first half of Section 2 (`(eq01)–(eq16)`, L163–242) of Kwassi Anani and
Mensah Folly-Gbetoula, *"Exact solution to a class of problems for the Burgers' equation on
bounded intervals"* (`arXiv:2409.19240`):

1. **Hopf–Cole reduction `(eq05)–(eq09)`**: verification of the initial potential `(eq07)`,
   equivalence of the Burgers Dirichlet conditions `(eq03)–(eq04)` with the homogeneous Robin
   conditions `(eq08)–(eq09)`, and the domain reduction theorem
   `isDirichletBurgersIBVP_coleHopfTransform` from `IsHomRobinHeatIBVP` to
   `IsDirichletBurgersIBVP` via `TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform`.
2. **Time-domain to Laplace-domain two-point BVP `(eq10)–(eq16)`**: real Laplace differentiation
   in time, dominated Leibniz differentiation in space, reduction of `IsReactionDiffusionIBVP`
   to `IsLaplaceTwoPointBVP` (and `IsHomRobinHeatIBVP` to `IsHeatLaplaceTwoPointBVP`), and
   the exact $4\times 4$ boundary matrix determinant formula with global dissipative-Robin and
   large-parameter invertibility.

## Main declarations

* `Papers.arxiv_2409_19240.hopfColeInitialPotential_hasDerivWithinAt`,
  `Papers.arxiv_2409_19240.hopfColeInitialPotential_eq_eq07`: `(eq07)` verification.
* `Papers.arxiv_2409_19240.coleHopf_robin_bc_iff`,
  `Papers.arxiv_2409_19240.isDirichletBurgersIBVP_coleHopfTransform`: Hopf–Cole IBVP reduction.
* `Papers.arxiv_2409_19240.realLaplaceTransform_deriv_eq`,
  `Papers.arxiv_2409_19240.isLaplaceTwoPointBVP_realLaplaceTransform`,
  `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_realLaplaceTransform`: Laplace reduction
  `(eq10)–(eq16)`.
* `Papers.arxiv_2409_19240.det_boundaryMatrix`,
  `Papers.arxiv_2409_19240.boundaryMatrix_isUnit_of_dissipative`,
  `Papers.arxiv_2409_19240.exists_boundaryMatrix_isUnit`: exact determinant and invertibility
  of the $4\times 4$ boundary matrix.

## Source correspondence

* Equations `(eq01)–(eq09)` (`Anani_Folly_elsarticle-template-num_R1.tex`, L163–206).
* Equations `(eq10)–(eq16)` (`Anani_Folly_elsarticle-template-num_R1.tex`, L209–242).
-/

noncomputable section

public section

namespace Papers.arxiv_2409_19240

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### Hopf–Cole initial potential `(eq07)`, boundary equivalence `(eq08)–(eq09)`, and IBVP -/

section HopfColeReduction

/-- At the left endpoint `l₁`, `hopfColeInitialPotential a l₁ u₀ w₀ l₁ = u₀`. -/
theorem hopfColeInitialPotential_left (a l₁ u₀ : ℝ) (w₀ : ℝ → ℝ) :
    hopfColeInitialPotential a l₁ u₀ w₀ l₁ = u₀ := by
  simp [hopfColeInitialPotential_apply]

/-- Nonvanishing of `hopfColeInitialPotential` whenever `u₀ ≠ 0`. -/
theorem hopfColeInitialPotential_ne_zero {a l₁ u₀ : ℝ} (hu₀ : u₀ ≠ 0) (w₀ : ℝ → ℝ) (x : ℝ) :
    hopfColeInitialPotential a l₁ u₀ w₀ x ≠ 0 := by
  rw [hopfColeInitialPotential_apply]
  exact mul_ne_zero hu₀ (Real.exp_ne_zero _)

/-- Within `[l₁, l₂]`, `hopfColeInitialPotential` has derivative
`-(w₀ x / (2 * a ^ 2)) * φ x` when `w₀` is continuous on `[l₁, l₂]`. -/
theorem hopfColeInitialPotential_hasDerivWithinAt {a l₁ l₂ u₀ : ℝ} {w₀ : ℝ → ℝ} (hl : l₁ ≤ l₂)
    (hw₀ : ContinuousOn w₀ (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Icc l₁ l₂) :
    HasDerivWithinAt (hopfColeInitialPotential a l₁ u₀ w₀)
      (-(w₀ x / (2 * a ^ 2)) * hopfColeInitialPotential a l₁ u₀ w₀ x) (Icc l₁ l₂) x := by
  have hint_x : IntervalIntegrable w₀ volume l₁ x :=
    (hw₀.mono (uIcc_subset_Icc ⟨le_rfl, hl⟩ hx)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter w₀ (𝓝[Icc l₁ l₂] x) :=
    hw₀.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
  have _ : Fact (x ∈ Icc l₁ l₂) := ⟨hx⟩
  have hftc : HasDerivWithinAt (fun y ↦ ∫ z in l₁..y, w₀ z) (w₀ x) (Icc l₁ l₂) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hint_x hmeas (hw₀ x hx)
  have hexp : HasDerivWithinAt
      (fun y ↦ Real.exp (-(1 / (2 * a ^ 2)) * ∫ z in l₁..y, w₀ z))
      (Real.exp (-(1 / (2 * a ^ 2)) * ∫ z in l₁..x, w₀ z) *
        (-(1 / (2 * a ^ 2)) * w₀ x))
      (Icc l₁ l₂) x :=
    (hftc.const_mul (-(1 / (2 * a ^ 2)))).exp
  have hmul : HasDerivWithinAt (hopfColeInitialPotential a l₁ u₀ w₀)
      (u₀ * (Real.exp (-(1 / (2 * a ^ 2)) * ∫ z in l₁..x, w₀ z) *
        (-(1 / (2 * a ^ 2)) * w₀ x)))
      (Icc l₁ l₂) x := by
    have heq : hopfColeInitialPotential a l₁ u₀ w₀ =
        fun y ↦ u₀ * Real.exp (-(1 / (2 * a ^ 2)) * ∫ z in l₁..y, w₀ z) :=
      hopfColeInitialPotential_def a l₁ u₀ w₀
    rw [heq]
    exact hexp.const_mul u₀
  refine hmul.congr_deriv ?_
  rw [hopfColeInitialPotential_apply]
  ring

/-- On the interior `(l₁, l₂)`, `hopfColeInitialPotential` has full derivative
`-(w₀ x / (2 * a ^ 2)) * φ x` when `w₀` is continuous on `[l₁, l₂]`. -/
theorem hopfColeInitialPotential_hasDerivAt {a l₁ l₂ u₀ : ℝ} {w₀ : ℝ → ℝ}
    (hw₀ : ContinuousOn w₀ (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Ioo l₁ l₂) :
    HasDerivAt (hopfColeInitialPotential a l₁ u₀ w₀)
      (-(w₀ x / (2 * a ^ 2)) * hopfColeInitialPotential a l₁ u₀ w₀ x) x := by
  have hwithin := hopfColeInitialPotential_hasDerivWithinAt (a := a) (u₀ := u₀)
    (le_trans hx.1.le hx.2.le) hw₀ (Ioo_subset_Icc_self hx)
  exact hwithin.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Interior derivative identity `(eq07)`: for continuous `w₀` on `[l₁, l₂]`, `a ≠ 0`, `u₀ ≠ 0`,
and `x ∈ (l₁, l₂)`, the Hopf–Cole transform of `φ = hopfColeInitialPotential a l₁ u₀ w₀`
recovers `w₀ x`. -/
theorem hopfColeInitialPotential_eq_eq07 {a l₁ l₂ u₀ : ℝ} {w₀ : ℝ → ℝ} (ha : a ≠ 0) (hu₀ : u₀ ≠ 0)
    (hw₀ : ContinuousOn w₀ (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Ioo l₁ l₂) :
    -2 * a ^ 2 * deriv (hopfColeInitialPotential a l₁ u₀ w₀) x /
      hopfColeInitialPotential a l₁ u₀ w₀ x = w₀ x := by
  rw [(hopfColeInitialPotential_hasDerivAt hw₀ hx).deriv]
  have hne := hopfColeInitialPotential_ne_zero (a := a) (l₁ := l₁) hu₀ w₀ x
  field_simp [ha, hne]

/-- Within `[l₁, l₂]`, `derivWithin` of `hopfColeInitialPotential` satisfies the logarithmic
derivative identity `-2 * a ^ 2 * φ'(x) / φ(x) = w₀ x` on the whole closed interval `[l₁, l₂]`. -/
theorem hopfColeInitialPotential_within_eq_eq07 {a l₁ l₂ u₀ : ℝ} {w₀ : ℝ → ℝ} (ha : a ≠ 0)
    (hl : l₁ < l₂) (hu₀ : u₀ ≠ 0) (hw₀ : ContinuousOn w₀ (Icc l₁ l₂)) {x : ℝ}
    (hx : x ∈ Icc l₁ l₂) :
    -2 * a ^ 2 * derivWithin (hopfColeInitialPotential a l₁ u₀ w₀) (Icc l₁ l₂) x /
      hopfColeInitialPotential a l₁ u₀ w₀ x = w₀ x := by
  have hderiv := (hopfColeInitialPotential_hasDerivWithinAt (a := a) (u₀ := u₀)
    hl.le hw₀ hx).derivWithin (uniqueDiffOn_Icc hl x hx)
  rw [hderiv]
  have hne := hopfColeInitialPotential_ne_zero (a := a) (l₁ := l₁) hu₀ w₀ x
  field_simp [ha, hne]

/-- Equivalence `(eq08)–(eq09)` between the Burgers Dirichlet boundary condition
`w(lᵢ, t) = αᵢ` (under the Hopf–Cole formula `w = -2 a² u_x / u`) and the homogeneous Robin
boundary condition `αᵢ u(lᵢ, t) + 2 a² u_x(lᵢ, t) = 0`, provided `u(lᵢ, t) ≠ 0`. -/
theorem coleHopf_robin_bc_iff {a lᵢ t αᵢ : ℝ} {u : ℝ → ℝ → ℝ} (hu : u lᵢ t ≠ 0) :
    TauCeti.PDE.coleHopfTransform (a ^ 2) u lᵢ t = αᵢ ↔
      αᵢ * u lᵢ t + 2 * a ^ 2 * deriv (fun y ↦ u y t) lᵢ = 0 := by
  rw [TauCeti.PDE.coleHopfTransform_apply, div_eq_iff hu]
  constructor <;> intro h <;> linarith

/-- **Hopf–Cole IBVP Reduction `(eq01)–(eq09)`**: if `u` solves `IsHomRobinHeatIBVP` on
`[l₁, l₂] × I` (for an open or arbitrary time set `I`), is nonvanishing on `[l₁, l₂] × ({0} ∪ I)`,
has spatial `C^3` regularity and mixed-partial commutativity on `(l₁, l₂) × I`, has continuous
spatial derivative `u_x(·, t)` on `[l₁, l₂]` for `t ∈ {0} ∪ I`, and satisfies the initial
condition `(eq07)` `u(x, 0) = hopfColeInitialPotential a l₁ u₀ w₀ x` with `w₀` continuous on
`[l₁, l₂]` and `u₀ ≠ 0`, then `w = TauCeti.PDE.coleHopfTransform (a ^ 2) u` solves
`IsDirichletBurgersIBVP a l₁ l₂ α₁ α₂ I w₀ w`. -/
theorem isDirichletBurgersIBVP_coleHopfTransform {a l₁ l₂ α₁ α₂ u₀ : ℝ} {I : Set ℝ}
    {w₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_heat : IsHomRobinHeatIBVP a l₁ l₂ α₁ α₂ I (hopfColeInitialPotential a l₁ u₀ w₀) u)
    (hu₀ : u₀ ≠ 0)
    (hw₀_cont : ContinuousOn w₀ (Icc l₁ l₂))
    (hu_ne : ∀ x ∈ Icc l₁ l₂, ∀ t ∈ ({0} ∪ I : Set ℝ), u x t ≠ 0)
    (hu_x_cont : ∀ t ∈ ({0} ∪ I : Set ℝ), ContinuousOn (deriv (fun y ↦ u y t)) (Icc l₁ l₂))
    (hu_xxx : ∀ x ∈ Ioo l₁ l₂, ∀ t ∈ I,
      DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x)
    (hu_xt : ∀ x ∈ Ioo l₁ l₂, ∀ t ∈ I,
      DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ u y s) x) t)
    (hu_comm : ∀ x ∈ Ioo l₁ l₂, ∀ t ∈ I,
      deriv (fun s ↦ deriv (fun y ↦ u y s) x) t =
        deriv (fun y ↦ deriv (fun s ↦ u y s) t) x) :
    IsDirichletBurgersIBVP a l₁ l₂ α₁ α₂ I w₀ (TauCeti.PDE.coleHopfTransform (a ^ 2) u) := by
  rw [isHomRobinHeatIBVP_iff, isReactionDiffusionIBVP_iff] at hu_heat
  rcases hu_heat with ⟨ha, hl, _, _, hpde, hbc, hinit⟩
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  refine isDirichletBurgersIBVP_iff.mpr ⟨ha, hl, ?_, ?_, ?_, ?_⟩
  · refine TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform ha2_pos isOpen_Ioo
      (fun x hx t ht ↦ hu_ne x (Ioo_subset_Icc_self hx) t (Or.inr ht))
      (fun x hx t ht ↦ (hpde x hx t ht).1)
      (fun x hx t ht ↦ (hpde x hx t ht).2.1)
      hu_xxx
      (fun x hx t ht ↦ (hpde x hx t ht).2.2.1)
      hu_xt
      (fun x hx t ht ↦ ?_)
      hu_comm
    have h_eq := (hpde x hx t ht).2.2.2
    simp only [zero_mul, add_zero] at h_eq
    linarith
  · intro t ht
    have hu_cont : ContinuousOn (fun y ↦ u y t) (Icc l₁ l₂) := (hbc t ht).1
    have hnum_cont : ContinuousOn (fun y ↦ -2 * a ^ 2 * deriv (fun z ↦ u z t) y) (Icc l₁ l₂) :=
      continuousOn_const.mul (hu_x_cont t ht)
    have hdiv := hnum_cont.div hu_cont (fun x hx ↦ hu_ne x hx t ht)
    refine hdiv.congr (fun x _ ↦ ?_)
    simp [TauCeti.PDE.coleHopfTransform_apply]
  · intro x hx
    have hφ_eq : ∀ y ∈ Icc l₁ l₂, u y 0 = hopfColeInitialPotential a l₁ u₀ w₀ y :=
      fun y hy ↦ hinit y hy
    have hφ_cont : ContinuousOn (hopfColeInitialPotential a l₁ u₀ w₀) (Icc l₁ l₂) :=
      fun y hy ↦ (hopfColeInitialPotential_hasDerivWithinAt (a := a) (u₀ := u₀)
        hl.le hw₀_cont hy).continuousWithinAt
    have hux0_cont : ContinuousOn (deriv (fun y ↦ u y 0)) (Icc l₁ l₂) := hu_x_cont 0 (Or.inl rfl)
    have h_deriv_within :
        ∀ y ∈ Ioo l₁ l₂, deriv (fun z ↦ u z 0) y =
          deriv (hopfColeInitialPotential a l₁ u₀ w₀) y := by
      intro y hy
      have hev : (fun z ↦ u z 0) =ᶠ[𝓝 y] hopfColeInitialPotential a l₁ u₀ w₀ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          hφ_eq z (Ioo_subset_Icc_self hz)
      exact hev.deriv_eq
    have h_rhs_cont : ContinuousOn
        (fun y ↦ -(w₀ y / (2 * a ^ 2)) * hopfColeInitialPotential a l₁ u₀ w₀ y) (Icc l₁ l₂) :=
      ((hw₀_cont.div_const (2 * a ^ 2)).neg).mul hφ_cont
    have h_ux_eq : EqOn (deriv (fun z ↦ u z 0))
        (fun y ↦ -(w₀ y / (2 * a ^ 2)) * hopfColeInitialPotential a l₁ u₀ w₀ y) (Ioo l₁ l₂) := by
      intro y hy
      rw [h_deriv_within y hy, (hopfColeInitialPotential_hasDerivAt hw₀_cont hy).deriv]
    have h_eq_Icc : EqOn (deriv (fun z ↦ u z 0))
        (fun y ↦ -(w₀ y / (2 * a ^ 2)) * hopfColeInitialPotential a l₁ u₀ w₀ y) (Icc l₁ l₂) :=
      h_ux_eq.of_subset_closure hux0_cont h_rhs_cont Ioo_subset_Icc_self
        (by rw [closure_Ioo hl.ne])
    rw [TauCeti.PDE.coleHopfTransform_apply, h_eq_Icc hx, hinit x hx]
    have hne := hopfColeInitialPotential_ne_zero (a := a) (l₁ := l₁) hu₀ w₀ x
    field_simp [ha, hne]
  · intro t ht
    obtain ⟨_, _, _, hbc₁, hbc₂⟩ := hbc t ht
    have h1 : α₁ * u l₁ t + 2 * a ^ 2 * deriv (fun y ↦ u y t) l₁ = 0 := hbc₁
    have h2 : α₂ * u l₂ t + 2 * a ^ 2 * deriv (fun y ↦ u y t) l₂ = 0 := hbc₂
    exact ⟨(coleHopf_robin_bc_iff (hu_ne l₁ (left_mem_Icc.mpr hl.le) t ht)).mpr h1,
      (coleHopf_robin_bc_iff (hu_ne l₂ (right_mem_Icc.mpr hl.le) t ht)).mpr h2⟩

end HopfColeReduction

/-! ### Real Laplace transform calculus and `(eq10)–(eq16)` BVP reduction -/

section LaplaceBVP

/-- Time-derivative rule for `LaplaceTransform.realLaplaceTransform`:
`L{f'}(p) = p * L{f}(p) - f(0)`. -/
theorem realLaplaceTransform_deriv_eq {f f' : ℝ → ℝ} {p : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * f' t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform f' p =
      p * LaplaceTransform.realLaplaceTransform f p - f 0 := by
  have hof : ∀ (g : ℝ → ℝ) (t : ℝ),
      Complex.exp (-(p : ℂ) * (t : ℂ)) * (g t : ℂ) = ((Real.exp (-p * t) * g t : ℝ) : ℂ) := by
    intro g t
    have hexp : -(p : ℂ) * (t : ℂ) = ((-p * t : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hfC : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(p : ℂ) * t) * (f t : ℂ)) (Ioi 0) := by
    refine (hf_int.ofReal (𝕜 := ℂ)).congr_fun (fun t _ ↦ (hof f t).symm) measurableSet_Ioi
  have hf'C : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(p : ℂ) * t) * (f' t : ℂ)) (Ioi 0) := by
    refine (hf'_int.ofReal (𝕜 := ℂ)).congr_fun (fun t _ ↦ (hof f' t).symm) measurableSet_Ioi
  have hC := LaplaceTransform.complexLaplace_deriv_eq
    (f := fun t ↦ (f t : ℂ)) (f' := fun t ↦ (f' t : ℂ)) (s := (p : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hcont)
    (fun t ht ↦ (hderiv t ht).ofReal_comp) hfC hf'C
  have hlhs : LaplaceTransform.complexLaplace (fun t ↦ (f' t : ℂ)) (p : ℂ) =
      (LaplaceTransform.realLaplaceTransform f' p : ℂ) := by
    rw [LaplaceTransform.complexLaplace_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hof f' t
  have hrhs : LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) (p : ℂ) =
      (LaplaceTransform.realLaplaceTransform f p : ℂ) := by
    rw [LaplaceTransform.complexLaplace_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hof f t
  rw [hlhs, hrhs] at hC
  exact_mod_cast hC

/-- Additivity of `LaplaceTransform.realLaplaceTransform` under `(Ioi 0)` integrability. -/
theorem realLaplaceTransform_add {f g : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ f t + g t) p =
      LaplaceTransform.realLaplaceTransform f p + LaplaceTransform.realLaplaceTransform g p := by
  simp only [LaplaceTransform.realLaplaceTransform_def, mul_add]
  exact integral_add hf hg

/-- Scalar homogeneity of `LaplaceTransform.realLaplaceTransform`. -/
theorem realLaplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (p : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ c * f t) p =
      c * LaplaceTransform.realLaplaceTransform f p := by
  simp only [LaplaceTransform.realLaplaceTransform_def, mul_left_comm _ c]
  exact integral_const_mul c _

/-- Congruence of `LaplaceTransform.realLaplaceTransform` on `(Ioi 0)`. -/
theorem realLaplaceTransform_congr_Ioi {f g : ℝ → ℝ} {p : ℝ}
    (h : ∀ t ∈ Ioi (0 : ℝ), f t = g t) :
    LaplaceTransform.realLaplaceTransform f p = LaplaceTransform.realLaplaceTransform g p := by
  simp only [LaplaceTransform.realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h t ht]

/-- Dominated differentiation of `x ↦ realLaplaceTransform (u x) p` under the integral sign
when `y ↦ u y t` is differentiable on `(l₁, l₂)` with a `(Ioi 0)`-integrable weighted spatial
derivative bound `bound(t)`. -/
theorem hasDerivAt_realLaplaceTransform_space {u : ℝ → ℝ → ℝ} {p l₁ l₂ x : ℝ}
    (hx : x ∈ Ioo l₁ l₂) {bound : ℝ → ℝ}
    (hu_meas : ∀ y ∈ Ioo l₁ l₂,
      AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * u y t) (volume.restrict (Ioi 0)))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * u x t) (Ioi 0))
    (hux_meas : AEStronglyMeasurable
      (fun t ↦ Real.exp (-p * t) * deriv (fun y ↦ u y t) x) (volume.restrict (Ioi 0)))
    (hbound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ y ∈ Ioo l₁ l₂,
      ‖Real.exp (-p * t) * deriv (fun z ↦ u z t) y‖ ≤ bound t)
    (hbound_int : IntegrableOn bound (Ioi 0))
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Ioo l₁ l₂, DifferentiableAt ℝ (fun z ↦ u z t) y) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun y ↦ u y t) x) (Ioi 0) ∧
      HasDerivAt (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p)
        (LaplaceTransform.realLaplaceTransform (fun t ↦ deriv (fun y ↦ u y t) x) p) x := by
  have hs : Ioo l₁ l₂ ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * u y t) (volume.restrict (Ioi 0)) :=
    Filter.eventually_of_mem hs hu_meas
  have hF_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ y ∈ Ioo l₁ l₂,
      HasDerivAt (fun z ↦ Real.exp (-p * t) * u z t)
        (Real.exp (-p * t) * deriv (fun z ↦ u z t) y) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    exact (hdiff t ht y hy).hasDerivAt.const_mul (Real.exp (-p * t))
  obtain ⟨hint', hderiv'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hu_int
    hux_meas hbound hbound_int hF_diff
  exact ⟨hint', by simpa only [LaplaceTransform.realLaplaceTransform_def] using hderiv'⟩

/-- **Time-domain to Laplace-domain two-point BVP reduction `(eq10)–(eq16)`**:
given a classical solution `u` of
`IsReactionDiffusionIBVP a b l₁ l₂ α₁ β₁ α₂ β₂ (Ioi 0) f φ g₁ g₂ u`
and fixed Laplace parameter `p : ℝ` such that `u`, `u_t`, `u_x` at the endpoints, and `u_{xx}`
are `e^{-p t}`-integrable on `(0, ∞)` and Leibniz differentiation under `realLaplaceTransform`
holds up to second spatial order on `[l₁, l₂]` / `(l₁, l₂)`, the real Laplace transform
`U(x) = realLaplaceTransform (u x) p` satisfies
`IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂ G₁(p) G₂(p) (F(·, p) + φ) U`. -/
theorem isLaplaceTwoPointBVP_realLaplaceTransform
    {a b p l₁ l₂ α₁ β₁ α₂ β₂ : ℝ} {f : ℝ → ℝ → ℝ} {φ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsReactionDiffusionIBVP a b l₁ l₂ α₁ β₁ α₂ β₂ (Ioi 0) f φ g₁ g₂ u)
    (hu_cont_t : ∀ x ∈ Icc l₁ l₂, ContinuousOn (fun t ↦ u x t) (Ici 0))
    (hu_int : ∀ x ∈ Icc l₁ l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * u x t) (Ioi 0))
    (hut_int : ∀ x ∈ Ioo l₁ l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun s ↦ u x s) t) (Ioi 0))
    (huxx_int : ∀ x ∈ Ioo l₁ l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (deriv (fun y ↦ u y t)) x) (Ioi 0))
    (hux₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun y ↦ u y t) l₁) (Ioi 0))
    (hux₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun y ↦ u y t) l₂) (Ioi 0))
    (hU_cont : ContinuousOn (fun x ↦ LaplaceTransform.realLaplaceTransform (u x) p) (Icc l₁ l₂))
    (hUx_cont : ContinuousOn
      (fun x ↦ deriv (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p) x) (Icc l₁ l₂))
    (hUx_leibniz : ∀ x ∈ Icc l₁ l₂,
      HasDerivAt (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p)
        (LaplaceTransform.realLaplaceTransform (fun t ↦ deriv (fun y ↦ u y t) x) p) x)
    (hUxx_leibniz : ∀ x ∈ Ioo l₁ l₂,
      HasDerivAt (deriv (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p))
        (LaplaceTransform.realLaplaceTransform
          (fun t ↦ deriv (deriv (fun y ↦ u y t)) x) p) x) :
    IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂
      (LaplaceTransform.realLaplaceTransform g₁ p)
      (LaplaceTransform.realLaplaceTransform g₂ p)
      (fun x ↦ LaplaceTransform.realLaplaceTransform (f x) p + φ x)
      (fun x ↦ LaplaceTransform.realLaplaceTransform (u x) p) := by
  rw [isReactionDiffusionIBVP_iff] at hu
  rcases hu with ⟨ha, hl, hα₁, hα₂, hpde, hbc, hinit⟩
  refine isLaplaceTwoPointBVP_iff.mpr
    ⟨ha, hl, hα₁, hα₂, hU_cont, hUx_cont, fun x hx ↦ (hUx_leibniz x hx).differentiableAt,
      fun x hx ↦ ?_, ?_, ?_⟩
  · have huxx_deriv : DifferentiableAt ℝ
        (deriv (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p)) x :=
      (hUxx_leibniz x hx).differentiableAt
    refine ⟨huxx_deriv, ?_⟩
    rw [(hUxx_leibniz x hx).deriv]
    have hL_ut :
        LaplaceTransform.realLaplaceTransform (fun t ↦ deriv (fun s ↦ u x s) t) p =
          p * LaplaceTransform.realLaplaceTransform (u x) p - φ x := by
      have h1 := realLaplaceTransform_deriv_eq (hu_cont_t x (Ioo_subset_Icc_self hx))
        (fun t ht ↦ (hpde x hx t ht).2.2.1.hasDerivAt) (hu_int x (Ioo_subset_Icc_self hx))
        (hut_int x hx)
      rwa [hinit x (Ioo_subset_Icc_self hx)] at h1
    have h_lin : LaplaceTransform.realLaplaceTransform
        (fun t ↦ deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x + b * u x t)
        p =
        LaplaceTransform.realLaplaceTransform (f x) p :=
      realLaplaceTransform_congr_Ioi fun t ht ↦ (hpde x hx t ht).2.2.2
    have hsub_int : IntegrableOn
        (fun t ↦ Real.exp (-p * t) *
          (deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x)) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-p * t) *
          (deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x)) =
          (fun t ↦ Real.exp (-p * t) * deriv (fun s ↦ u x s) t -
            a ^ 2 * (Real.exp (-p * t) * deriv (deriv (fun y ↦ u y t)) x)) := by
        ext t; ring
      rw [heq]
      exact (hut_int x hx).sub ((huxx_int x hx).const_mul (a ^ 2))
    have hbu_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * (b * u x t)) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-p * t) * (b * u x t)) =
          fun t ↦ b * (Real.exp (-p * t) * u x t) := by ext t; ring
      rw [heq]
      exact (hu_int x (Ioo_subset_Icc_self hx)).const_mul b
    have hsplit1 : LaplaceTransform.realLaplaceTransform
        (fun t ↦ deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x + b * u x t)
        p =
        LaplaceTransform.realLaplaceTransform
          (fun t ↦ deriv (fun s ↦ u x s) t + -(a ^ 2 * deriv (deriv (fun y ↦ u y t)) x)) p +
        LaplaceTransform.realLaplaceTransform (fun t ↦ b * u x t) p := by
      have h1 := realLaplaceTransform_add (p := p) hsub_int hbu_int
      simpa only [sub_eq_add_neg] using h1
    have hsplit2 : LaplaceTransform.realLaplaceTransform
        (fun t ↦ deriv (fun s ↦ u x s) t + -(a ^ 2 * deriv (deriv (fun y ↦ u y t)) x)) p =
        LaplaceTransform.realLaplaceTransform (fun t ↦ deriv (fun s ↦ u x s) t) p +
        (-(a ^ 2)) * LaplaceTransform.realLaplaceTransform
          (fun t ↦ deriv (deriv (fun y ↦ u y t)) x) p := by
      have hneg : IntegrableOn
          (fun t ↦ Real.exp (-p * t) *
            (-(a ^ 2 * deriv (deriv (fun y ↦ u y t)) x))) (Ioi 0) := by
        have heq : (fun t ↦ Real.exp (-p * t) *
            (-(a ^ 2 * deriv (deriv (fun y ↦ u y t)) x))) =
            fun t ↦ -(a ^ 2) * (Real.exp (-p * t) * deriv (deriv (fun y ↦ u y t)) x) := by
          ext t; ring
        rw [heq]
        exact (huxx_int x hx).const_mul (-(a ^ 2))
      rw [realLaplaceTransform_add (hut_int x hx) hneg]
      congr 1
      have hcon : (fun t ↦ -(a ^ 2 * deriv (deriv (fun y ↦ u y t)) x)) =
          fun t ↦ -(a ^ 2) * deriv (deriv (fun y ↦ u y t)) x := by ext t; ring
      rw [hcon, realLaplaceTransform_const_mul]
    rw [hsplit1, hsplit2, hL_ut, realLaplaceTransform_const_mul] at h_lin
    linarith
  · rw [(hUx_leibniz l₁ (left_mem_Icc.mpr hl.le)).deriv,
      ← realLaplaceTransform_const_mul α₁ (fun t ↦ u l₁ t) p,
      ← realLaplaceTransform_const_mul β₁ (fun t ↦ deriv (fun y ↦ u y t) l₁) p]
    have h1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * (α₁ * u l₁ t)) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-p * t) * (α₁ * u l₁ t)) =
          fun t ↦ α₁ * (Real.exp (-p * t) * u l₁ t) := by ext t; ring
      rw [heq]
      exact (hu_int l₁ (left_mem_Icc.mpr hl.le)).const_mul α₁
    have h2_int : IntegrableOn
        (fun t ↦ Real.exp (-p * t) * (β₁ * deriv (fun y ↦ u y t) l₁)) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-p * t) * (β₁ * deriv (fun y ↦ u y t) l₁)) =
          fun t ↦ β₁ * (Real.exp (-p * t) * deriv (fun y ↦ u y t) l₁) := by ext t; ring
      rw [heq]
      exact hux₁_int.const_mul β₁
    rw [← realLaplaceTransform_add h1_int h2_int]
    exact realLaplaceTransform_congr_Ioi fun t ht ↦ (hbc t (Or.inr ht)).2.2.2.1
  · rw [(hUx_leibniz l₂ (right_mem_Icc.mpr hl.le)).deriv,
      ← realLaplaceTransform_const_mul α₂ (fun t ↦ u l₂ t) p,
      ← realLaplaceTransform_const_mul β₂ (fun t ↦ deriv (fun y ↦ u y t) l₂) p]
    have h1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * (α₂ * u l₂ t)) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-p * t) * (α₂ * u l₂ t)) =
          fun t ↦ α₂ * (Real.exp (-p * t) * u l₂ t) := by ext t; ring
      rw [heq]
      exact (hu_int l₂ (right_mem_Icc.mpr hl.le)).const_mul α₂
    have h2_int : IntegrableOn
        (fun t ↦ Real.exp (-p * t) * (β₂ * deriv (fun y ↦ u y t) l₂)) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-p * t) * (β₂ * deriv (fun y ↦ u y t) l₂)) =
          fun t ↦ β₂ * (Real.exp (-p * t) * deriv (fun y ↦ u y t) l₂) := by ext t; ring
      rw [heq]
      exact hux₂_int.const_mul β₂
    rw [← realLaplaceTransform_add h1_int h2_int]
    exact realLaplaceTransform_congr_Ioi fun t ht ↦ (hbc t (Or.inr ht)).2.2.2.2

/-- Specialization of `isLaplaceTwoPointBVP_realLaplaceTransform` to the homogeneous Robin
heat IBVP `(eq06)–(eq09)`, yielding `IsHeatLaplaceTwoPointBVP a p l₁ l₂ α₁ α₂ φ U`
(`(eq25)–(eq26)`). -/
theorem isHeatLaplaceTwoPointBVP_realLaplaceTransform
    {a p l₁ l₂ α₁ α₂ : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHomRobinHeatIBVP a l₁ l₂ α₁ α₂ (Ioi 0) φ u)
    (hu_cont_t : ∀ x ∈ Icc l₁ l₂, ContinuousOn (fun t ↦ u x t) (Ici 0))
    (hu_int : ∀ x ∈ Icc l₁ l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * u x t) (Ioi 0))
    (hut_int : ∀ x ∈ Ioo l₁ l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun s ↦ u x s) t) (Ioi 0))
    (huxx_int : ∀ x ∈ Ioo l₁ l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (deriv (fun y ↦ u y t)) x) (Ioi 0))
    (hux₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun y ↦ u y t) l₁) (Ioi 0))
    (hux₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun y ↦ u y t) l₂) (Ioi 0))
    (hU_cont : ContinuousOn (fun x ↦ LaplaceTransform.realLaplaceTransform (u x) p) (Icc l₁ l₂))
    (hUx_cont : ContinuousOn
      (fun x ↦ deriv (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p) x) (Icc l₁ l₂))
    (hUx_leibniz : ∀ x ∈ Icc l₁ l₂,
      HasDerivAt (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p)
        (LaplaceTransform.realLaplaceTransform (fun t ↦ deriv (fun y ↦ u y t) x) p) x)
    (hUxx_leibniz : ∀ x ∈ Ioo l₁ l₂,
      HasDerivAt (deriv (fun y ↦ LaplaceTransform.realLaplaceTransform (u y) p))
        (LaplaceTransform.realLaplaceTransform
          (fun t ↦ deriv (deriv (fun y ↦ u y t)) x) p) x) :
    IsHeatLaplaceTwoPointBVP a p l₁ l₂ α₁ α₂ φ
      (fun x ↦ LaplaceTransform.realLaplaceTransform (u x) p) := by
  have h := isLaplaceTwoPointBVP_realLaplaceTransform (isHomRobinHeatIBVP_iff.mp hu)
    hu_cont_t hu_int hut_int huxx_int hux₁_int hux₂_int hU_cont hUx_cont hUx_leibniz hUxx_leibniz
  have h0 : LaplaceTransform.realLaplaceTransform (fun _ : ℝ ↦ (0 : ℝ)) p = 0 := by
    simp [LaplaceTransform.realLaplaceTransform_def]
  rw [h0] at h
  simpa only [isHeatLaplaceTwoPointBVP_iff, zero_add] using h

end LaplaceBVP

/-! ### Determinant and invertibility of the `4 × 4` boundary matrix -/

section BoundaryMatrix

/-- Exact determinant identity for the `4 × 4` boundary matrix `boundaryMatrix`:
`4 * (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂).det =`
`(α₁ * c - β₁) * (α₂ * c + β₂) - χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - β₂)`
where `c = a / Real.sqrt (b + p)` and `χ = boundaryChi a b p (l₂ - l₁)`. -/
theorem det_boundaryMatrix (a b p l₁ l₂ α₁ β₁ α₂ β₂ : ℝ) :
    4 * (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂).det =
      let c := a / Real.sqrt (b + p)
      let χ := boundaryChi a b p (l₂ - l₁)
      (α₁ * c - β₁) * (α₂ * c + β₂) - χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - β₂) := by
  dsimp only
  rw [Matrix.det_fin_four]
  simp only [boundaryMatrix_apply]
  ring

/-- In the dissipative Robin regime `α₁ ≤ 0 ≤ α₂`, `β₁ > 0`, `β₂ > 0`, `a > 0`, `l₁ < l₂`, and
`0 < b + p`, we have `0 < χ < 1` and the `4 × 4` boundary matrix determinant is strictly negative,
so `boundaryMatrix` is invertible (`IsUnit`) for **all** `b + p > 0`. -/
theorem boundaryMatrix_det_neg_of_dissipative {a b p l₁ l₂ α₁ β₁ α₂ β₂ : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hp : 0 < b + p)
    (hα₁ : α₁ ≤ 0) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂).det < 0 := by
  set q := Real.sqrt (b + p)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  set c := a / q
  set χ := boundaryChi a b p (l₂ - l₁)
  have hχ_pos : 0 < χ := Real.exp_pos _
  have hχ_lt : χ < 1 := by
    rw [show χ = boundaryChi a b p (l₂ - l₁) from rfl, boundaryChi_apply, Real.exp_lt_one_iff]
    have hnum : 0 < (l₂ - l₁) * Real.sqrt (b + p) := mul_pos (sub_pos.mpr hl) hq
    rw [show -(l₂ - l₁) * Real.sqrt (b + p) = -((l₂ - l₁) * Real.sqrt (b + p)) by ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) ha
  have hχ2_lt : χ ^ 2 < 1 := by nlinarith
  have hχ2_nonneg : 0 ≤ χ ^ 2 := sq_nonneg χ
  have hc_pos : 0 < c := div_pos ha hq
  have hA : 0 < -(α₁ * c) + β₁ := by nlinarith
  have hB : 0 < α₂ * c + β₂ := by nlinarith
  have hmain_pos : 0 < (-(α₁ * c) + β₁) * (α₂ * c + β₂) := mul_pos hA hB
  have h1 : |α₁ * c + β₁| ≤ -(α₁ * c) + β₁ := by
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : |α₂ * c - β₂| ≤ α₂ * c + β₂ := by
    rw [abs_le]
    constructor <;> nlinarith
  have hprod : |(α₁ * c + β₁) * (α₂ * c - β₂)| ≤ (-(α₁ * c) + β₁) * (α₂ * c + β₂) := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hA.le
  have hdet := det_boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂
  have h4det : 4 * (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂).det < 0 := by
    rw [hdet]
    have hrem : -(χ ^ 2 * ((-(α₁ * c) + β₁) * (α₂ * c + β₂))) ≤
        χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - β₂) := by
      have hge := neg_abs_le ((α₁ * c + β₁) * (α₂ * c - β₂))
      have hge2 := (neg_le_neg hprod).trans hge
      nlinarith
    nlinarith
  linarith

/-- Invertibility (`IsUnit`) of `boundaryMatrix` throughout the dissipative Robin regime
`α₁ ≤ 0 ≤ α₂`, `β₁ > 0`, `β₂ > 0`, `a > 0`, `l₁ < l₂`, `0 < b + p`. -/
theorem boundaryMatrix_isUnit_of_dissipative {a b p l₁ l₂ α₁ β₁ α₂ β₂ : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hp : 0 < b + p)
    (hα₁ : α₁ ≤ 0) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    IsUnit (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (boundaryMatrix_det_neg_of_dissipative ha hl hp hα₁ hα₂ hβ₁ hβ₂).ne.isUnit

private lemma mul_le_half_of_le_div {α β c : ℝ} (hc : 0 < c)
    (hle : c ≤ |β| / (2 * (|α| + 1))) : |α * c| ≤ |β| / 2 := by
  have hpos : (|α| + 1 : ℝ) ≠ 0 := by positivity
  calc |α * c| = |α| * c := by rw [abs_mul, abs_of_pos hc]
    _ ≤ |α| * (|β| / (2 * (|α| + 1))) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = (|α| / (|α| + 1)) * (|β| / 2) := by field_simp [hpos]
    _ ≤ 1 * (|β| / 2) := by
      gcongr; rw [div_le_one (by positivity)]; linarith [abs_nonneg α]
    _ = |β| / 2 := one_mul _

private lemma boundaryMatrix_poly_ne_zero {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : α₁ ^ 2 + β₁ ^ 2 ≠ 0) (h₂ : α₂ ^ 2 + β₂ ^ 2 ≠ 0) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ χ : ℝ, 0 < χ → χ ≤ 1 / 4 →
      (α₁ * c - β₁) * (α₂ * c + β₂) - χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - β₂) ≠ 0 := by
  have hβ1_or : β₁ ≠ 0 ∨ (β₁ = 0 ∧ α₁ ≠ 0) := by
    by_cases hβ : β₁ = 0
    · right; refine ⟨hβ, fun hα ↦ h₁ ?_⟩; simp [hα, hβ]
    · left; exact hβ
  have hβ2_or : β₂ ≠ 0 ∨ (β₂ = 0 ∧ α₂ ≠ 0) := by
    by_cases hβ : β₂ = 0
    · right; refine ⟨hβ, fun hα ↦ h₂ ?_⟩; simp [hα, hβ]
    · left; exact hβ
  rcases hβ1_or with hβ₁ | ⟨rfl, hα₁⟩ <;> rcases hβ2_or with hβ₂ | ⟨rfl, hα₂⟩
  · refine ⟨min (|β₁| / (2 * (|α₁| + 1))) (|β₂| / (2 * (|α₂| + 1))), by positivity, ?_⟩
    intro c hc hc_le χ hχ hχ_le heq
    have hc1 := mul_le_half_of_le_div hc (hc_le.trans (min_le_left _ _))
    have hc2 := mul_le_half_of_le_div hc (hc_le.trans (min_le_right _ _))
    have hL1 : |β₁| / 2 ≤ |α₁ * c - β₁| := by
      have htri := abs_sub_abs_le_abs_sub β₁ (α₁ * c)
      rw [abs_sub_comm] at htri
      linarith
    have hL2 : |β₂| / 2 ≤ |α₂ * c + β₂| := by
      have htri := abs_sub_abs_le_abs_sub β₂ (-(α₂ * c))
      rw [abs_neg, show β₂ - -(α₂ * c) = α₂ * c + β₂ by ring] at htri
      linarith
    have hR1 : |α₁ * c + β₁| ≤ 3 / 2 * |β₁| := by
      calc |α₁ * c + β₁| ≤ |α₁ * c| + |β₁| := abs_add_le _ _
        _ ≤ |β₁| / 2 + |β₁| := by linarith
        _ = 3 / 2 * |β₁| := by ring
    have hR2 : |α₂ * c - β₂| ≤ 3 / 2 * |β₂| := by
      calc |α₂ * c - β₂| = |α₂ * c + -β₂| := by ring_nf
        _ ≤ |α₂ * c| + |-β₂| := abs_add_le _ _
        _ = |α₂ * c| + |β₂| := by rw [abs_neg]
        _ ≤ |β₂| / 2 + |β₂| := by linarith
        _ = 3 / 2 * |β₂| := by ring
    have hmain_pos : 0 < |β₁| * |β₂| := mul_pos (abs_pos.mpr hβ₁) (abs_pos.mpr hβ₂)
    have hχ2 : χ ^ 2 ≤ 1 / 16 := by nlinarith
    have hbig : (1 / 4 : ℝ) * (|β₁| * |β₂|) ≤ |(α₁ * c - β₁) * (α₂ * c + β₂)| := by
      rw [abs_mul]
      calc (1 / 4 : ℝ) * (|β₁| * |β₂|) = (|β₁| / 2) * (|β₂| / 2) := by ring
        _ ≤ |α₁ * c - β₁| * |α₂ * c + β₂| := mul_le_mul hL1 hL2 (by positivity) (by positivity)
    have hsmall : |χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - β₂)| ≤ (9 / 64 : ℝ) * (|β₁| * |β₂|) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg χ), abs_mul]
      calc χ ^ 2 * (|α₁ * c + β₁| * |α₂ * c - β₂|)
        _ ≤ (1 / 16 : ℝ) * (3 / 2 * |β₁| * (3 / 2 * |β₂|)) :=
          mul_le_mul hχ2 (mul_le_mul hR1 hR2 (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
        _ = (9 / 64 : ℝ) * (|β₁| * |β₂|) := by ring
    have hsub := sub_eq_zero.mp heq
    have habs : |(α₁ * c - β₁) * (α₂ * c + β₂)| = |χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - β₂)| :=
      congrArg abs hsub
    linarith
  · refine ⟨|β₁| / (2 * (|α₁| + 1)), by positivity, ?_⟩
    intro c hc hc_le χ hχ hχ_le heq
    have hc1 := mul_le_half_of_le_div hc hc_le
    have hL1 : |β₁| / 2 ≤ |α₁ * c - β₁| := by
      have htri := abs_sub_abs_le_abs_sub β₁ (α₁ * c)
      rw [abs_sub_comm] at htri
      linarith
    have hR1 : |α₁ * c + β₁| ≤ 3 / 2 * |β₁| := by
      calc |α₁ * c + β₁| ≤ |α₁ * c| + |β₁| := abs_add_le _ _
        _ ≤ |β₁| / 2 + |β₁| := by linarith
        _ = 3 / 2 * |β₁| := by ring
    have hfac : (α₁ * c - β₁) * (α₂ * c + 0) - χ ^ 2 * (α₁ * c + β₁) * (α₂ * c - 0) =
        ((α₁ * c - β₁) - χ ^ 2 * (α₁ * c + β₁)) * (α₂ * c) := by ring
    rw [hfac, mul_eq_zero] at heq
    rcases heq with heq1 | heq2
    · have hsub := sub_eq_zero.mp heq1
      have habs : |α₁ * c - β₁| = χ ^ 2 * |α₁ * c + β₁| := by
        rw [hsub, abs_mul, abs_of_nonneg (sq_nonneg χ)]
      have hχ2 : χ ^ 2 ≤ 1 / 16 := by nlinarith
      have hbd : χ ^ 2 * |α₁ * c + β₁| ≤ 3 / 32 * |β₁| := by
        calc χ ^ 2 * |α₁ * c + β₁| ≤ (1 / 16 : ℝ) * (3 / 2 * |β₁|) :=
          mul_le_mul hχ2 hR1 (abs_nonneg _) (by positivity)
          _ = 3 / 32 * |β₁| := by ring
      have hβ_pos : 0 < |β₁| := abs_pos.mpr hβ₁
      linarith
    · exact mul_ne_zero hα₂ hc.ne' heq2
  · refine ⟨|β₂| / (2 * (|α₂| + 1)), by positivity, ?_⟩
    intro c hc hc_le χ hχ hχ_le heq
    have hc2 := mul_le_half_of_le_div hc hc_le
    have hL2 : |β₂| / 2 ≤ |α₂ * c + β₂| := by
      have htri := abs_sub_abs_le_abs_sub β₂ (-(α₂ * c))
      rw [abs_neg, show β₂ - -(α₂ * c) = α₂ * c + β₂ by ring] at htri
      linarith
    have hR2 : |α₂ * c - β₂| ≤ 3 / 2 * |β₂| := by
      calc |α₂ * c - β₂| = |α₂ * c + -β₂| := by ring_nf
        _ ≤ |α₂ * c| + |-β₂| := abs_add_le _ _
        _ = |α₂ * c| + |β₂| := by rw [abs_neg]
        _ ≤ |β₂| / 2 + |β₂| := by linarith
        _ = 3 / 2 * |β₂| := by ring
    have hfac : (α₁ * c - 0) * (α₂ * c + β₂) - χ ^ 2 * (α₁ * c + 0) * (α₂ * c - β₂) =
        (α₁ * c) * ((α₂ * c + β₂) - χ ^ 2 * (α₂ * c - β₂)) := by ring
    rw [hfac, mul_eq_zero] at heq
    rcases heq with heq1 | heq2
    · exact mul_ne_zero hα₁ hc.ne' heq1
    · have hsub := sub_eq_zero.mp heq2
      have habs : |α₂ * c + β₂| = χ ^ 2 * |α₂ * c - β₂| := by
        rw [hsub, abs_mul, abs_of_nonneg (sq_nonneg χ)]
      have hχ2 : χ ^ 2 ≤ 1 / 16 := by nlinarith
      have hbd : χ ^ 2 * |α₂ * c - β₂| ≤ 3 / 32 * |β₂| := by
        calc χ ^ 2 * |α₂ * c - β₂| ≤ (1 / 16 : ℝ) * (3 / 2 * |β₂|) :=
          mul_le_mul hχ2 hR2 (abs_nonneg _) (by positivity)
          _ = 3 / 32 * |β₂| := by ring
      have hβ_pos : 0 < |β₂| := abs_pos.mpr hβ₂
      linarith
  · refine ⟨1, one_pos, ?_⟩
    intro c hc _ χ hχ hχ_le heq
    have hfac : (α₁ * c - 0) * (α₂ * c + 0) - χ ^ 2 * (α₁ * c + 0) * (α₂ * c - 0) =
        (α₁ * α₂ * c ^ 2) * (1 - χ ^ 2) := by ring
    rw [hfac, mul_eq_zero] at heq
    rcases heq with h1 | h2
    · exact mul_ne_zero (mul_ne_zero hα₁ hα₂) (pow_ne_zero 2 hc.ne') h1
    · have hχ2 : χ ^ 2 ≤ 1 / 16 := by nlinarith
      linarith

/-- General large-`p` invertibility of `boundaryMatrix`: for ANY nondegenerate Robin coefficients
`(α₁, β₁) ≠ (0, 0)`, `(α₂, β₂) ≠ (0, 0)`, `a > 0`, `l₁ < l₂`, there exists `P₀` such that for
all `p ≥ P₀` with `0 < b + p`, `boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂` is invertible (`IsUnit`). -/
theorem exists_boundaryMatrix_isUnit {a b l₁ l₂ α₁ β₁ α₂ β₂ : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂)
    (h₁ : α₁ ^ 2 + β₁ ^ 2 ≠ 0) (h₂ : α₂ ^ 2 + β₂ ^ 2 ≠ 0) :
    ∃ P₀ : ℝ, ∀ p ≥ P₀, 0 < b + p → IsUnit (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂) := by
  obtain ⟨c₀, hc₀, hpoly⟩ := boundaryMatrix_poly_ne_zero h₁ h₂
  set Q₁ := a / c₀
  set Q₂ := (a * Real.log 4) / (l₂ - l₁)
  set Q := max Q₁ Q₂
  refine ⟨Q ^ 2 - b, fun p hp hbp ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  have hq_pos : 0 < Real.sqrt (b + p) := Real.sqrt_pos.mpr hbp
  have hQ_nonneg : 0 ≤ Q := le_trans (div_pos ha hc₀).le (le_max_left Q₁ Q₂)
  have hq_ge : Q ≤ Real.sqrt (b + p) := by
    rw [← Real.sqrt_sq hQ_nonneg]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc_pos : 0 < a / Real.sqrt (b + p) := div_pos ha hq_pos
  have hc_le : a / Real.sqrt (b + p) ≤ c₀ := by
    have hq_ge1 : Q₁ ≤ Real.sqrt (b + p) := (le_max_left Q₁ Q₂).trans hq_ge
    rw [div_le_iff₀ hq_pos]
    calc a = c₀ * Q₁ := by dsimp [Q₁]; field_simp [hc₀.ne']
      _ ≤ c₀ * Real.sqrt (b + p) := mul_le_mul_of_nonneg_left hq_ge1 hc₀.le
  have hχ_pos : 0 < boundaryChi a b p (l₂ - l₁) := Real.exp_pos _
  have hχ_le : boundaryChi a b p (l₂ - l₁) ≤ 1 / 4 := by
    rw [boundaryChi_apply, show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    rw [Real.exp_le_exp]
    have hq_ge2 : Q₂ ≤ Real.sqrt (b + p) := (le_max_right Q₁ Q₂).trans hq_ge
    have hmul := mul_le_mul_of_nonneg_left hq_ge2 (sub_pos.mpr hl).le
    have hdiv := div_le_div_of_nonneg_right hmul ha.le
    have hl_ne : l₂ - l₁ ≠ 0 := (sub_pos.mpr hl).ne'
    have heq : (l₂ - l₁) * Q₂ / a = Real.log 4 := by
      dsimp [Q₂]
      field_simp [ha.ne', hl_ne]
    rw [heq] at hdiv
    have hneg : -(l₂ - l₁) * Real.sqrt (b + p) / a = -((l₂ - l₁) * Real.sqrt (b + p) / a) := by
      ring
    rw [hneg]
    linarith
  have h4det : 4 * (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂).det ≠ 0 := by
    rw [det_boundaryMatrix]
    exact hpoly _ hc_pos hc_le _ hχ_pos hχ_le
  have hdet_ne : (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂).det ≠ 0 :=
    fun h ↦ h4det (by simp [h])
  exact hdet_ne.isUnit

end BoundaryMatrix

end Papers.arxiv_2409_19240
