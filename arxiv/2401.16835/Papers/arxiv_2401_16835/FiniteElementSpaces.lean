module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16835.ConformingPartition
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import PaperLib.NumericalAnalysis.FiniteElement.SobolevDivergence

/-!
# Finite Element Spaces, L2 Projection, and Discrete Laplacian

This module formalizes the real and complex conforming Dirichlet finite element spaces
$\mathcal{V}_h(\mathcal{T}_h; \mathbb{R})$ and $\mathcal{V}_h(\mathcal{T}_h; \mathbb{C})$, the
discrete $L^2$-projection operator $\mathcal{P}_h$, and the discrete Laplacian operator
$-\Delta_h$ for the non-conservative nonlinear Schrödinger equation (NCNLS) on a bounded open
domain $\Omega \subset \mathbb{R}^d$ (`main.tex`, Notation) for any conforming, shape-regular,
quasi-uniform partition `T : ConformingPartition Ω` consisting of either simplices
($\mathbb{P}^\ell$) or $d$-dimensional cubes ($\mathbb{Q}^\ell$):

1. **Real Dirichlet finite element space `RealDirichletFESpace`**: the submodule
   `realDirichletFESubmodule T ℓ` of conforming scalar finite element functions
   `ConformingScalarSpace T ℓ` vanishing on `frontier Ω`, inheriting finite-dimensional real
   Hilbert space structure and embedding into `TauCeti.w1p0Submodule volume ⟨Ω, T.isOpen⟩ 2`
   via `realFEToW1p0`.
2. **Complex Dirichlet finite element space `ComplexDirichletFESpace`**: pairs `(re, im)` in
   `RealDirichletFESpace T ℓ` equipped with complex scalar multiplication, the $L^2(\Omega)$
   complex inner product, finite-dimensionality, completeness, conjugation `conjFE`, real
   embedding `ofRealFE`, real-valuedness predicate `isRealValued`, piecewise spatial gradient
   `gradFE`, kinetic energy functional `gradNormSq`, and $L^4$ potential functional `l4NormPow4`.
3. **Discrete $L^2$-projection `l2Projection`**: defined via Riesz representation on
   `RealDirichletFESpace T ℓ` for real and imaginary parts, satisfying the real and complex
   variational characterization, uniqueness, and preservation of real-valued functions.
4. **Discrete Laplacian `negDiscreteLaplacian`**: defined via Riesz representation of the
   Dirichlet form on `RealDirichletFESpace T ℓ`, satisfying real and complex variational
   identities, specialization `negDiscreteLaplacianOfFE` on `ComplexDirichletFESpace`, and
   uniqueness.
5. **Non-vacuity**: `exists_nonempty_realDirichletFESpace_1d` and
   `exists_nonempty_cube_realDirichletFESpace_2d` construct explicit nontrivial quadratic bubble
   elements on a $1\mathrm{D}$ simplicial mesh ($\mathbb{P}^2$) and a $2\mathrm{D}$ unit-square
   cube mesh ($\mathbb{Q}^2$).

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Gradient InnerProductSpace
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Real Dirichlet Finite Element Space -/

section RealDirichletFE

variable {d : ℕ} {Ω : Set Euc[d]}

/-- Real conforming Dirichlet finite element submodule
`𝒱_h(𝒯_h; ℝ) = {χ ∈ ConformingScalarSpace T ℓ : ∀ x ∈ frontier Ω, χ x = 0}`. -/
@[expose]
def realDirichletFESubmodule (T : ConformingPartition Ω) (ℓ : ℕ) :
    Submodule ℝ (ConformingScalarSpace T ℓ) where
  carrier := {χ | ∀ x ∈ frontier Ω, χ x = 0}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  smul_mem' c _ h x hx := by simp [h x hx]

@[simp, grind =]
theorem mem_realDirichletFESubmodule_iff {T : ConformingPartition Ω} {ℓ : ℕ}
    {χ : ConformingScalarSpace T ℓ} :
    χ ∈ realDirichletFESubmodule T ℓ ↔ ∀ x ∈ frontier Ω, χ x = 0 := Iff.rfl

/-- Real conforming Dirichlet finite element space `𝒱_h(𝒯_h; ℝ)` as a real Hilbert space. -/
abbrev RealDirichletFESpace (T : ConformingPartition Ω) (ℓ : ℕ) :=
  realDirichletFESubmodule T ℓ

theorem realDirichletFESpace_inner_def {T : ConformingPartition Ω} {ℓ : ℕ}
    (u v : RealDirichletFESpace T ℓ) :
    ⟪u, v⟫_ℝ = ∫ x in Ω,
      (u : ConformingScalarSpace T ℓ) x * (v : ConformingScalarSpace T ℓ) x := by
  rw [Submodule.coe_inner, ConformingScalarSpace.inner_def u.1 v.1]

theorem realDirichletFESpace_norm_sq {T : ConformingPartition Ω} {ℓ : ℕ}
    (u : RealDirichletFESpace T ℓ) :
    ‖u‖ ^ 2 = ∫ x in Ω, ((u : ConformingScalarSpace T ℓ) x) ^ 2 := by
  change ‖(u : ConformingScalarSpace T ℓ)‖ ^ 2 = _
  exact ConformingScalarSpace.norm_sq_eq_setIntegral _

theorem realDirichletFESpace_ext {T : ConformingPartition Ω} {ℓ : ℕ}
    {u v : RealDirichletFESpace T ℓ}
    (h : ∀ x ∈ Ω,
      (u : ConformingScalarSpace T ℓ) x = (v : ConformingScalarSpace T ℓ) x) : u = v :=
  Subtype.ext ((ConformingScalarSpace.ext_iff_eqOn_domain (f := u.1) (g := v.1)).mpr h)

/-- Canonical `ℝ`-linear embedding `RealDirichletFESpace T ℓ →ₗ[ℝ] W^{1,2}_0(Ω)`. -/
@[expose]
def realFEToW1p0 [NeZero d] (T : ConformingPartition Ω) (ℓ : ℕ) :
    RealDirichletFESpace T ℓ →ₗ[ℝ] TauCeti.w1p0Submodule volume ⟨Ω, T.isOpen⟩ 2 where
  toFun χ := ⟨ConformingScalarSpace.toW1p (χ : ConformingScalarSpace T ℓ),
    ConformingScalarSpace.toW1p_mem_w1p0Submodule χ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem coe_realFEToW1p0_apply [NeZero d] (T : ConformingPartition Ω)
    (ℓ : ℕ) (χ : RealDirichletFESpace T ℓ) :
    ((realFEToW1p0 T ℓ χ : TauCeti.w1p0Submodule volume ⟨Ω, T.isOpen⟩ 2) :
        TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) =
      ConformingScalarSpace.toW1p (χ : ConformingScalarSpace T ℓ) := rfl

end RealDirichletFE

/-! ### 2. Complex Dirichlet Finite Element Space -/

/-- Complex conforming Dirichlet finite element space
`𝒱_h(𝒯_h; ℂ) = {χ_R + i χ_I : χ_R, χ_I ∈ 𝒱_h(𝒯_h; ℝ)}`. -/
@[ext]
structure ComplexDirichletFESpace {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    (T : ConformingPartition Ω) (ℓ : ℕ) where
  /-- Real part in `𝒱_h(𝒯_h; ℝ)`. -/
  re : RealDirichletFESpace T ℓ
  /-- Imaginary part in `𝒱_h(𝒯_h; ℝ)`. -/
  im : RealDirichletFESpace T ℓ

namespace ComplexDirichletFESpace

section Algebraic

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {T : ConformingPartition Ω} {ℓ : ℕ}

instance instFunLike : FunLike (ComplexDirichletFESpace T ℓ) Euc[d] ℂ where
  coe u x :=
    ((u.re : ConformingScalarSpace T ℓ) x : ℂ) +
      Complex.I * ((u.im : ConformingScalarSpace T ℓ) x : ℂ)
  coe_injective u v h := by
    have hre : u.re = v.re := realDirichletFESpace_ext fun x _ ↦ by
      have hx := congrArg Complex.re (congrFun h x)
      simpa using hx
    have him : u.im = v.im := realDirichletFESpace_ext fun x _ ↦ by
      have hx := congrArg Complex.im (congrFun h x)
      simpa using hx
    cases u; cases v; congr

@[simp, grind =]
theorem coe_apply (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    u x = ((u.re : ConformingScalarSpace T ℓ) x : ℂ) +
      Complex.I * ((u.im : ConformingScalarSpace T ℓ) x : ℂ) := rfl

theorem re_coe_apply (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    (u x).re = (u.re : ConformingScalarSpace T ℓ) x := by simp

theorem im_coe_apply (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    (u x).im = (u.im : ConformingScalarSpace T ℓ) x := by simp

theorem continuousOn_closure (u : ComplexDirichletFESpace T ℓ) :
    ContinuousOn (u : Euc[d] → ℂ) (closure Ω) := by
  have hre : ContinuousOn
      (fun x ↦ ((u.re : ConformingScalarSpace T ℓ) x : ℂ)) (closure Ω) :=
    Complex.continuous_ofReal.comp_continuousOn u.re.1.continuousOn_closure
  have him : ContinuousOn
      (fun x ↦ Complex.I * ((u.im : ConformingScalarSpace T ℓ) x : ℂ)) (closure Ω) :=
    continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn u.im.1.continuousOn_closure)
  exact hre.add him

theorem apply_eq_zero_of_mem_frontier (u : ComplexDirichletFESpace T ℓ) {x : Euc[d]}
    (hx : x ∈ frontier Ω) : u x = 0 := by
  simp [u.re.2 x hx, u.im.2 x hx]

theorem apply_eq_zero_of_notMem_closure (u : ComplexDirichletFESpace T ℓ) {x : Euc[d]}
    (hx : x ∉ closure Ω) : u x = 0 := by
  simp [u.re.1.apply_eq_zero_of_notMem_closure hx, u.im.1.apply_eq_zero_of_notMem_closure hx]

theorem ext_iff_eqOn_domain {u v : ComplexDirichletFESpace T ℓ} :
    u = v ↔ EqOn (u : Euc[d] → ℂ) v Ω := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ ?_⟩
  ext1
  · exact realDirichletFESpace_ext fun x hx ↦ by
      have hxu := congrArg Complex.re (h hx)
      simpa using hxu
  · exact realDirichletFESpace_ext fun x hx ↦ by
      have hxu := congrArg Complex.im (h hx)
      simpa using hxu

instance instZero : Zero (ComplexDirichletFESpace T ℓ) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (ComplexDirichletFESpace T ℓ) :=
  ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
instance instNeg : Neg (ComplexDirichletFESpace T ℓ) := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
instance instSub : Sub (ComplexDirichletFESpace T ℓ) :=
  ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
instance instSMulNat : SMul ℕ (ComplexDirichletFESpace T ℓ) :=
  ⟨fun n u ↦ ⟨n • u.re, n • u.im⟩⟩
instance instSMulInt : SMul ℤ (ComplexDirichletFESpace T ℓ) :=
  ⟨fun n u ↦ ⟨n • u.re, n • u.im⟩⟩
instance instSMulReal : SMul ℝ (ComplexDirichletFESpace T ℓ) :=
  ⟨fun r u ↦ ⟨r • u.re, r • u.im⟩⟩
instance instSMulComplex : SMul ℂ (ComplexDirichletFESpace T ℓ) :=
  ⟨fun z u ↦ ⟨z.re • u.re - z.im • u.im, z.re • u.im + z.im • u.re⟩⟩

@[simp, grind =] theorem re_zero : (0 : ComplexDirichletFESpace T ℓ).re = 0 := rfl
@[simp, grind =] theorem im_zero : (0 : ComplexDirichletFESpace T ℓ).im = 0 := rfl
@[simp, grind =] theorem coe_zero : ⇑(0 : ComplexDirichletFESpace T ℓ) = 0 := by ext; simp

@[simp, grind =] theorem re_add (u v : ComplexDirichletFESpace T ℓ) :
    (u + v).re = u.re + v.re := rfl
@[simp, grind =] theorem im_add (u v : ComplexDirichletFESpace T ℓ) :
    (u + v).im = u.im + v.im := rfl
@[simp, grind =] theorem coe_add (u v : ComplexDirichletFESpace T ℓ) :
    ⇑(u + v) = ⇑u + ⇑v := by ext x; simp; ring

@[simp, grind =] theorem re_neg (u : ComplexDirichletFESpace T ℓ) : (-u).re = -u.re := rfl
@[simp, grind =] theorem im_neg (u : ComplexDirichletFESpace T ℓ) : (-u).im = -u.im := rfl
@[simp, grind =] theorem coe_neg (u : ComplexDirichletFESpace T ℓ) :
    ⇑(-u) = -⇑u := by ext x; simp; ring

@[simp, grind =] theorem re_sub (u v : ComplexDirichletFESpace T ℓ) :
    (u - v).re = u.re - v.re := rfl
@[simp, grind =] theorem im_sub (u v : ComplexDirichletFESpace T ℓ) :
    (u - v).im = u.im - v.im := rfl
@[simp, grind =] theorem coe_sub (u v : ComplexDirichletFESpace T ℓ) :
    ⇑(u - v) = ⇑u - ⇑v := by ext x; simp; ring

@[simp, grind =] theorem re_smul_real (r : ℝ) (u : ComplexDirichletFESpace T ℓ) :
    (r • u).re = r • u.re := rfl
@[simp, grind =] theorem im_smul_real (r : ℝ) (u : ComplexDirichletFESpace T ℓ) :
    (r • u).im = r • u.im := rfl
@[simp, grind =] theorem coe_smul_real (r : ℝ) (u : ComplexDirichletFESpace T ℓ) :
    ⇑(r • u) = r • ⇑u := by ext x; simp [Complex.real_smul]; ring

@[simp, grind =] theorem re_smul (z : ℂ) (u : ComplexDirichletFESpace T ℓ) :
    (z • u).re = z.re • u.re - z.im • u.im := rfl
@[simp, grind =] theorem im_smul (z : ℂ) (u : ComplexDirichletFESpace T ℓ) :
    (z • u).im = z.re • u.im + z.im • u.re := rfl
@[simp, grind =] theorem coe_smul (z : ℂ) (u : ComplexDirichletFESpace T ℓ) :
    ⇑(z • u) = z • ⇑u := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, coe_apply, re_smul, im_smul, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_smul, ConformingScalarSpace.coe_add,
    ConformingScalarSpace.coe_sub, ConformingScalarSpace.coe_smul, Pi.add_apply,
    Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [← Complex.re_add_im z]
  ring_nf
  simp [Complex.I_sq]
  ring

instance instAddCommGroup : AddCommGroup (ComplexDirichletFESpace T ℓ) :=
  Function.Injective.addCommGroup (fun u : ComplexDirichletFESpace T ℓ ↦ (u.re, u.im))
    (fun _ _ h ↦ ComplexDirichletFESpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (ComplexDirichletFESpace T ℓ) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ComplexDirichletFESpace T ℓ →+ (Euc[d] → ℂ)) coe_smul_real

instance instModuleComplex : Module ℂ (ComplexDirichletFESpace T ℓ) :=
  DFunLike.coe_injective.module ℂ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ComplexDirichletFESpace T ℓ →+ (Euc[d] → ℂ)) coe_smul

instance instIsScalarTower : IsScalarTower ℝ ℂ (ComplexDirichletFESpace T ℓ) where
  smul_assoc r z u := by
    apply DFunLike.coe_injective
    ext x
    simp only [coe_smul, coe_smul_real, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring

end Algebraic

section HilbertAndFiniteDim

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {T : ConformingPartition Ω} {ℓ : ℕ}

private lemma integrableOn_conj_mul (u v : ComplexDirichletFESpace T ℓ) :
    IntegrableOn (fun x ↦ starRingEnd ℂ (u x) * v x) Ω volume := by
  have hc : ContinuousOn (fun x ↦ starRingEnd ℂ (u x) * v x) (closure Ω) :=
    (Complex.continuous_conj.comp_continuousOn u.continuousOn_closure).mul v.continuousOn_closure
  exact (hc.integrableOn_compact T.isCompact_closure).mono_set subset_closure

/-- `InnerProductSpace.Core ℂ` on `ComplexDirichletFESpace T ℓ` with `L^2(Ω)` inner product. -/
@[expose, instance_reducible]
def innerProductCore : InnerProductSpace.Core ℂ (ComplexDirichletFESpace T ℓ) where
  inner u v := ∫ x in Ω, starRingEnd ℂ (u x) * v x
  conj_inner_symm u v := by
    change starRingEnd ℂ (∫ x in Ω, starRingEnd ℂ (v x) * u x) = ∫ x in Ω, starRingEnd ℂ (u x) * v x
    rw [← integral_conj]
    refine setIntegral_congr_fun T.isOpen.measurableSet fun x _ ↦ ?_
    simp [mul_comm]
  re_inner_nonneg u := by
    rw [RCLike.re_to_complex]
    change (Complex.reCLM (∫ x in Ω, starRingEnd ℂ (u x) * u x)) ≥ 0
    rw [← Complex.reCLM.integral_comp_comm (integrableOn_conj_mul u u)]
    refine integral_nonneg fun x ↦ ?_
    change (starRingEnd ℂ (u x) * u x).re ≥ 0
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  add_left u₁ u₂ v := by
    have h₁ := integrableOn_conj_mul u₁ v
    have h₂ := integrableOn_conj_mul u₂ v
    have h_eq : (∫ x in Ω, starRingEnd ℂ ((u₁ + u₂) x) * v x) =
        ∫ x in Ω, (starRingEnd ℂ (u₁ x) * v x + starRingEnd ℂ (u₂ x) * v x) :=
      setIntegral_congr_fun T.isOpen.measurableSet fun x _ ↦ by
        apply Complex.ext <;> simp <;> ring
    rw [h_eq]
    exact integral_add h₁ h₂
  smul_left u v z := by
    have h_eq : (∫ x in Ω, starRingEnd ℂ ((z • u) x) * v x) =
        ∫ x in Ω, starRingEnd ℂ z * (starRingEnd ℂ (u x) * v x) :=
      setIntegral_congr_fun T.isOpen.measurableSet fun x _ ↦ by
        apply Complex.ext <;> simp <;> ring
    rw [h_eq]
    exact integral_const_mul (starRingEnd ℂ z) _
  definite u hu := ext_iff_eqOn_domain.mpr fun x hx ↦ by
    have hre : ∫ y in Ω, ‖u y‖ ^ 2 = 0 := by
      have h0 : Complex.reCLM (∫ y in Ω, starRingEnd ℂ (u y) * u y) = 0 := by
        simpa [Complex.reCLM_apply] using congrArg Complex.re hu
      rw [← Complex.reCLM.integral_comp_comm (integrableOn_conj_mul u u)] at h0
      simpa only [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re] using h0
    have hint : IntegrableOn (fun y ↦ ‖u y‖ ^ 2) Ω volume :=
      (((u.continuousOn_closure.norm.pow 2)).integrableOn_compact
        T.isCompact_closure).mono_set subset_closure
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hre
    have hcont : ContinuousOn (fun y ↦ ‖u y‖ ^ 2) Ω :=
      (u.continuousOn_closure.norm.pow 2).mono subset_closure
    have hsq := Measure.eqOn_open_of_ae_eq hae T.isOpen hcont continuousOn_const hx
    rw [coe_zero, Pi.zero_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

instance instNormedAddCommGroup : NormedAddCommGroup (ComplexDirichletFESpace T ℓ) :=
  innerProductCore.toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℂ (ComplexDirichletFESpace T ℓ) :=
  InnerProductSpace.ofCore innerProductCore.toCore

theorem inner_def (u v : ComplexDirichletFESpace T ℓ) :
    ⟪u, v⟫_ℂ = ∫ x in Ω, starRingEnd ℂ (u x) * v x := rfl

theorem inner_eq_re_im (u v : ComplexDirichletFESpace T ℓ) :
    ⟪u, v⟫_ℂ = ((⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ : ℝ) : ℂ) := by
  rw [inner_def]
  have h1 : IntegrableOn (fun x ↦
      (u.re : ConformingScalarSpace T ℓ) x * (v.re : ConformingScalarSpace T ℓ) x) Ω volume :=
    ((u.re.1.continuousOn_closure.mul v.re.1.continuousOn_closure).integrableOn_compact
      T.isCompact_closure).mono_set subset_closure
  have h2 : IntegrableOn (fun x ↦
      (u.im : ConformingScalarSpace T ℓ) x * (v.im : ConformingScalarSpace T ℓ) x) Ω volume :=
    ((u.im.1.continuousOn_closure.mul v.im.1.continuousOn_closure).integrableOn_compact
      T.isCompact_closure).mono_set subset_closure
  have h3 : IntegrableOn (fun x ↦
      (u.re : ConformingScalarSpace T ℓ) x * (v.im : ConformingScalarSpace T ℓ) x) Ω volume :=
    ((u.re.1.continuousOn_closure.mul v.im.1.continuousOn_closure).integrableOn_compact
      T.isCompact_closure).mono_set subset_closure
  have h4 : IntegrableOn (fun x ↦
      (u.im : ConformingScalarSpace T ℓ) x * (v.re : ConformingScalarSpace T ℓ) x) Ω volume :=
    ((u.im.1.continuousOn_closure.mul v.re.1.continuousOn_closure).integrableOn_compact
      T.isCompact_closure).mono_set subset_closure
  have h12 : Integrable (fun x ↦
      (u.re : ConformingScalarSpace T ℓ) x * (v.re : ConformingScalarSpace T ℓ) x +
      (u.im : ConformingScalarSpace T ℓ) x * (v.im : ConformingScalarSpace T ℓ) x)
      (volume.restrict Ω) := h1.add h2
  have h34 : Integrable (fun x ↦
      (u.re : ConformingScalarSpace T ℓ) x * (v.im : ConformingScalarSpace T ℓ) x -
      (u.im : ConformingScalarSpace T ℓ) x * (v.re : ConformingScalarSpace T ℓ) x)
      (volume.restrict Ω) := h3.sub h4
  have hpt : (fun x : Euc[d] ↦ starRingEnd ℂ (u x) * v x) = fun x ↦
      Complex.ofRealCLM
          ((u.re : ConformingScalarSpace T ℓ) x * (v.re : ConformingScalarSpace T ℓ) x +
          (u.im : ConformingScalarSpace T ℓ) x * (v.im : ConformingScalarSpace T ℓ) x) +
        Complex.I * Complex.ofRealCLM
          ((u.re : ConformingScalarSpace T ℓ) x * (v.im : ConformingScalarSpace T ℓ) x -
          (u.im : ConformingScalarSpace T ℓ) x * (v.re : ConformingScalarSpace T ℓ) x) := by
    ext x
    apply Complex.ext
    · simp
    · simp; ring
  rw [hpt, integral_add (Complex.ofRealCLM.integrable_comp h12)
      ((Complex.ofRealCLM.integrable_comp h34).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm h12,
    Complex.ofRealCLM.integral_comp_comm h34,
    integral_add h1 h2, integral_sub h3 h4]
  simp only [Complex.ofRealCLM_apply, realDirichletFESpace_inner_def]

@[simp]
theorem norm_sq_eq_setIntegral (u : ComplexDirichletFESpace T ℓ) :
    ‖u‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_def, RCLike.re_to_complex]
  change (Complex.reCLM (∫ x in Ω, starRingEnd ℂ (u x) * u x)) = _
  rw [← Complex.reCLM.integral_comp_comm (integrableOn_conj_mul u u)]
  refine setIntegral_congr_fun T.isOpen.measurableSet fun x _ ↦ ?_
  change (starRingEnd ℂ (u x) * u x).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem norm_sq_eq_re_add_im (u : ComplexDirichletFESpace T ℓ) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  have h0 : ‖u‖ ^ 2 =
      ((((⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪u.re, u.im⟫_ℝ - ⟪u.im, u.re⟫_ℝ : ℝ) : ℂ))).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_eq_re_im]
  simpa [real_inner_self_eq_norm_sq] using h0

/-- `ℝ`-linear equivalence `ComplexDirichletFESpace T ℓ ≃ₗ[ℝ] (𝒱_h(ℝ) × 𝒱_h(ℝ))`. -/
def toProdRealLinearEquiv :
    ComplexDirichletFESpace T ℓ ≃ₗ[ℝ] RealDirichletFESpace T ℓ × RealDirichletFESpace T ℓ where
  toFun u := (u.re, u.im)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalReal : FiniteDimensional ℝ (ComplexDirichletFESpace T ℓ) :=
  toProdRealLinearEquiv.symm.finiteDimensional

instance instFiniteDimensionalComplex : FiniteDimensional ℂ (ComplexDirichletFESpace T ℓ) := by
  obtain ⟨s, hs⟩ :=
    (Module.finite_def (R := ℝ) (M := ComplexDirichletFESpace T ℓ)).mp instFiniteDimensionalReal
  refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ Submodule.span ℝ (s : Set (ComplexDirichletFESpace T ℓ)) :=
    hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) (fun r y _ hy ↦ ?_) hx
  have hsmul : r • y = (r : ℂ) • y := by
    apply DFunLike.coe_injective
    ext z
    simp only [coe_smul, coe_smul_real, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  exact hsmul ▸ Submodule.smul_mem _ (r : ℂ) hy

instance instCompleteSpace : CompleteSpace (ComplexDirichletFESpace T ℓ) :=
  FiniteDimensional.completeSpace ℂ (ComplexDirichletFESpace T ℓ)

end HilbertAndFiniteDim

section OperationsAndFunctionals

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {T : ConformingPartition Ω} {ℓ : ℕ}

/-- Pointwise complex conjugation on `ComplexDirichletFESpace T ℓ`. -/
@[expose]
def conjFE (u : ComplexDirichletFESpace T ℓ) : ComplexDirichletFESpace T ℓ :=
  ⟨u.re, -u.im⟩

theorem conjFE_def (u : ComplexDirichletFESpace T ℓ) : u.conjFE = ⟨u.re, -u.im⟩ := rfl

@[simp, grind =]
theorem conjFE_re (u : ComplexDirichletFESpace T ℓ) : u.conjFE.re = u.re := rfl

@[simp, grind =]
theorem conjFE_im (u : ComplexDirichletFESpace T ℓ) : u.conjFE.im = -u.im := rfl

theorem conjFE_apply (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    u.conjFE x = starRingEnd ℂ (u x) := by
  apply Complex.ext <;> simp

@[simp, grind =]
theorem conjFE_conjFE (u : ComplexDirichletFESpace T ℓ) : u.conjFE.conjFE = u := by
  ext <;> simp

end OperationsAndFunctionals

end ComplexDirichletFESpace

section RealEmbedding

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]}

/-- Canonical `ℝ`-linear embedding `RealDirichletFESpace T ℓ →ₗ[ℝ] ComplexDirichletFESpace T ℓ`.
-/
@[expose]
def ofRealFE (T : ConformingPartition Ω) (ℓ : ℕ) :
    RealDirichletFESpace T ℓ →ₗ[ℝ] ComplexDirichletFESpace T ℓ where
  toFun χ := ⟨χ, 0⟩
  map_add' _ _ := by
    ext1
    · rfl
    · exact (add_zero 0).symm
  map_smul' _ _ := by
    ext1
    · rfl
    · exact (smul_zero _).symm

@[simp, grind =]
theorem ofRealFE_re (T : ConformingPartition Ω) (ℓ : ℕ) (χ : RealDirichletFESpace T ℓ) :
    (ofRealFE T ℓ χ).re = χ := rfl

@[simp, grind =]
theorem ofRealFE_im (T : ConformingPartition Ω) (ℓ : ℕ) (χ : RealDirichletFESpace T ℓ) :
    (ofRealFE T ℓ χ).im = 0 := rfl

theorem ofRealFE_apply (T : ConformingPartition Ω) (ℓ : ℕ)
    (χ : RealDirichletFESpace T ℓ) (x : Euc[d]) :
    ofRealFE T ℓ χ x = ((χ : ConformingScalarSpace T ℓ) x : ℂ) := by
  simp [ofRealFE]

end RealEmbedding

namespace ComplexDirichletFESpace

section Functionals

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {T : ConformingPartition Ω} {ℓ : ℕ}

/-- Predicate expressing that `u ∈ 𝒱_h(𝒯_h; ℂ)` is real-valued (`u.im = 0`). -/
@[expose]
def isRealValued (u : ComplexDirichletFESpace T ℓ) : Prop := u.im = 0

theorem isRealValued_def (u : ComplexDirichletFESpace T ℓ) : u.isRealValued ↔ u.im = 0 :=
  (Iff.rfl : u.isRealValued ↔ u.im = 0)

@[simp, grind =]
theorem isRealValued_iff_im_eq_zero (u : ComplexDirichletFESpace T ℓ) :
    u.isRealValued ↔ u.im = 0 := (Iff.rfl : u.isRealValued ↔ u.im = 0)

theorem isRealValued_iff_forall_im_eq_zero (u : ComplexDirichletFESpace T ℓ) :
    u.isRealValued ↔ ∀ x ∈ Ω, (u x).im = 0 := by
  rw [isRealValued_iff_im_eq_zero]
  refine ⟨fun h x _ ↦ by simp [h], fun h ↦ realDirichletFESpace_ext fun x hx ↦ ?_⟩
  simpa using h x hx

theorem eq_ofRealFE_re_of_isRealValued {u : ComplexDirichletFESpace T ℓ}
    (hu : u.isRealValued) : u = ofRealFE T ℓ u.re := by
  ext <;> simp [(isRealValued_iff_im_eq_zero u).mp hu]

/-- Piecewise spatial gradient `∇_h u : ℝ^d → ℂ^d` of `u : ComplexDirichletFESpace T ℓ`. -/
@[expose]
def gradFE (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    (((u.re : ConformingScalarSpace T ℓ).grad x).ofLp j : ℂ) +
      Complex.I * (((u.im : ConformingScalarSpace T ℓ).grad x).ofLp j : ℂ)

theorem gradFE_def (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    u.gradFE x = WithLp.toLp 2 fun j : Fin d ↦
      (((u.re : ConformingScalarSpace T ℓ).grad x).ofLp j : ℂ) +
        Complex.I * (((u.im : ConformingScalarSpace T ℓ).grad x).ofLp j : ℂ) :=
  rfl

@[simp, grind =]
theorem gradFE_ofLp (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) (j : Fin d) :
    (u.gradFE x).ofLp j =
      (((u.re : ConformingScalarSpace T ℓ).grad x).ofLp j : ℂ) +
        Complex.I * (((u.im : ConformingScalarSpace T ℓ).grad x).ofLp j : ℂ) :=
  rfl

@[simp, grind =]
theorem gradFE_zero (x : Euc[d]) :
    (0 : ComplexDirichletFESpace T ℓ).gradFE x = 0 := by
  ext j
  have h0 : (0 : ConformingScalarSpace T ℓ).grad x = 0 :=
    congrFun ConformingScalarSpace.gradLM.map_zero x
  simp [gradFE_ofLp, h0]

@[simp, grind =]
theorem gradFE_add (u v : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    (u + v).gradFE x = u.gradFE x + v.gradFE x := by
  ext j
  simp only [gradFE_ofLp, re_add, im_add, Submodule.coe_add, PiLp.add_apply]
  have hre : ((u.re : ConformingScalarSpace T ℓ) + (v.re : ConformingScalarSpace T ℓ)).grad x =
      (u.re : ConformingScalarSpace T ℓ).grad x + (v.re : ConformingScalarSpace T ℓ).grad x :=
    congrFun (ConformingScalarSpace.gradLM.map_add _ _) x
  have him : ((u.im : ConformingScalarSpace T ℓ) + (v.im : ConformingScalarSpace T ℓ)).grad x =
      (u.im : ConformingScalarSpace T ℓ).grad x + (v.im : ConformingScalarSpace T ℓ).grad x :=
    congrFun (ConformingScalarSpace.gradLM.map_add _ _) x
  rw [hre, him]
  simp only [PiLp.add_apply, Complex.ofReal_add]
  ring

@[simp, grind =]
theorem gradFE_neg (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    (-u).gradFE x = -u.gradFE x := by
  ext j
  simp only [gradFE_ofLp, re_neg, im_neg, Submodule.coe_neg, PiLp.neg_apply]
  have hre : (-(u.re : ConformingScalarSpace T ℓ)).grad x =
      -(u.re : ConformingScalarSpace T ℓ).grad x :=
    congrFun (ConformingScalarSpace.gradLM.map_neg _) x
  have him : (-(u.im : ConformingScalarSpace T ℓ)).grad x =
      -(u.im : ConformingScalarSpace T ℓ).grad x :=
    congrFun (ConformingScalarSpace.gradLM.map_neg _) x
  rw [hre, him]
  simp only [PiLp.neg_apply, Complex.ofReal_neg]
  ring

@[simp, grind =]
theorem gradFE_sub (u v : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    (u - v).gradFE x = u.gradFE x - v.gradFE x := by
  have hsub : u - v = u + -v := sub_eq_add_neg u v
  rw [hsub, gradFE_add, gradFE_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem gradFE_smul (z : ℂ) (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    (z • u).gradFE x = z • u.gradFE x := by
  ext j
  simp only [gradFE_ofLp, re_smul, im_smul, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
  have hlin : ∀ (a b : ℝ) (f g : ConformingScalarSpace T ℓ),
      (a • f + b • g).grad x = a • f.grad x + b • g.grad x := fun a b f g ↦ by
    have h1 := congrFun (ConformingScalarSpace.gradLM.map_add (a • f) (b • g)) x
    have h2 := congrFun (ConformingScalarSpace.gradLM.map_smul a f) x
    have h3 := congrFun (ConformingScalarSpace.gradLM.map_smul b g) x
    simp only [ConformingScalarSpace.gradLM_apply, Pi.add_apply, Pi.smul_apply] at h1 h2 h3
    rw [h1, h2, h3]
  have hre : (z.re • (u.re : ConformingScalarSpace T ℓ) -
      z.im • (u.im : ConformingScalarSpace T ℓ)).grad x =
      z.re • (u.re : ConformingScalarSpace T ℓ).grad x -
        z.im • (u.im : ConformingScalarSpace T ℓ).grad x := by
    rw [sub_eq_add_neg, ← neg_smul, hlin, neg_smul, ← sub_eq_add_neg]
  rw [hre, hlin]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  rw [← Complex.re_add_im z]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem norm_gradFE_sq (u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    ‖u.gradFE x‖ ^ 2 =
      ‖(u.re : ConformingScalarSpace T ℓ).grad x‖ ^ 2 +
        ‖(u.im : ConformingScalarSpace T ℓ).grad x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradFE_ofLp, ← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.normSq_add_mul_I]

theorem inner_gradFE_eq_re_im (ψ u : ComplexDirichletFESpace T ℓ) (x : Euc[d]) :
    ⟪ψ.gradFE x, u.gradFE x⟫_ℂ =
      ((⟪(u.re : ConformingScalarSpace T ℓ).grad x,
          (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ +
        ⟪(u.im : ConformingScalarSpace T ℓ).grad x,
          (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪(u.im : ConformingScalarSpace T ℓ).grad x,
          (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ -
        ⟪(u.re : ConformingScalarSpace T ℓ).grad x,
          (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradFE_ofLp,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply Complex.ext <;> simp <;> ring

private lemma integrableOn_scalarGrad_norm_sq (χ : RealDirichletFESpace T ℓ) :
    IntegrableOn (fun x ↦ ‖(χ : ConformingScalarSpace T ℓ).grad x‖ ^ 2) Ω volume :=
  (ConformingScalarSpace.memLp_grad (χ : ConformingScalarSpace T ℓ)).norm.integrable_sq

theorem integrableOn_norm_gradFE_sq (u : ComplexDirichletFESpace T ℓ) :
    IntegrableOn (fun x ↦ ‖u.gradFE x‖ ^ 2) Ω volume :=
  ((integrableOn_scalarGrad_norm_sq u.re).add (integrableOn_scalarGrad_norm_sq u.im)).congr
    (.of_forall fun x ↦ (norm_gradFE_sq u x).symm)

/-- Discrete kinetic energy functional `‖∇_h u‖_{L^2(Ω)}^2 = ∫_Ω ‖∇_h u(x)‖^2 dx`. -/
@[expose]
def gradNormSq (u : ComplexDirichletFESpace T ℓ) : ℝ :=
  ∫ x in Ω, ‖u.gradFE x‖ ^ 2

theorem gradNormSq_def (u : ComplexDirichletFESpace T ℓ) :
    u.gradNormSq = ∫ x in Ω, ‖u.gradFE x‖ ^ 2 := rfl

theorem gradNormSq_nonneg (u : ComplexDirichletFESpace T ℓ) : 0 ≤ u.gradNormSq :=
  integral_nonneg fun x ↦ sq_nonneg ‖u.gradFE x‖

theorem gradNormSq_eq_re_add_im (u : ComplexDirichletFESpace T ℓ) :
    u.gradNormSq =
      (∫ x in Ω, ‖(u.re : ConformingScalarSpace T ℓ).grad x‖ ^ 2) +
        ∫ x in Ω, ‖(u.im : ConformingScalarSpace T ℓ).grad x‖ ^ 2 := by
  rw [gradNormSq_def]
  simp_rw [norm_gradFE_sq]
  exact integral_add (integrableOn_scalarGrad_norm_sq u.re) (integrableOn_scalarGrad_norm_sq u.im)

/-- Discrete $L^4$ potential functional `‖u‖_{L^4(Ω)}^4 = ∫_Ω ‖u(x)‖^4 dx`. -/
@[expose]
def l4NormPow4 (u : ComplexDirichletFESpace T ℓ) : ℝ :=
  ∫ x in Ω, ‖u x‖ ^ 4

theorem l4NormPow4_def (u : ComplexDirichletFESpace T ℓ) :
    u.l4NormPow4 = ∫ x in Ω, ‖u x‖ ^ 4 := rfl

theorem l4NormPow4_nonneg (u : ComplexDirichletFESpace T ℓ) : 0 ≤ u.l4NormPow4 :=
  integral_nonneg fun x ↦ pow_nonneg (norm_nonneg (u x)) 4

end Functionals

end ComplexDirichletFESpace

/-! ### 3. Discrete $L^2$-Projection -/

section L2Projection

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]}

omit [NeZero d] in
private lemma integrableOn_real_mul_fe (T : ConformingPartition Ω) {ℓ : ℕ}
    {f : Euc[d] → ℝ} (hf : IntegrableOn f Ω volume) (χ : RealDirichletFESpace T ℓ) :
    IntegrableOn (fun x ↦ f x * (χ : ConformingScalarSpace T ℓ) x) Ω volume := by
  obtain ⟨C, hC⟩ := T.isCompact_closure.exists_bound_of_continuousOn χ.1.continuousOn_closure
  have hb := hf.bdd_mul
    ((χ.1.continuousOn_closure.aestronglyMeasurable
      T.isCompact_closure.measurableSet).mono_set subset_closure)
    (by
      filter_upwards [ae_restrict_mem T.isOpen.measurableSet] with x hx
      exact (hC x (subset_closure hx)).trans (le_max_left C 0))
  exact hb.congr (.of_forall fun x ↦ mul_comm _ _)

/-- Real `L^2(Ω)` linear functional `χ ↦ ∫_Ω f χ dx` on `RealDirichletFESpace T ℓ`. -/
def l2RealFunctional (T : ConformingPartition Ω) (ℓ : ℕ) (f : Euc[d] → ℝ) :
    RealDirichletFESpace T ℓ →ₗ[ℝ] ℝ := by
  classical
  exact if hf : IntegrableOn f Ω volume then
    { toFun := fun χ ↦ ∫ x in Ω, f x * (χ : ConformingScalarSpace T ℓ) x
      map_add' := fun χ₁ χ₂ ↦ by
        simp_rw [Submodule.coe_add, ConformingScalarSpace.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrableOn_real_mul_fe T hf χ₁)
          (integrableOn_real_mul_fe T hf χ₂)
      map_smul' := fun c χ ↦ by
        simp only [Submodule.coe_smul, ConformingScalarSpace.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        have hpt : ∀ x : Euc[d], f x * (c * (χ : ConformingScalarSpace T ℓ) x) =
            c * (f x * (χ : ConformingScalarSpace T ℓ) x) := fun x ↦ by ring
        simp_rw [hpt]
        exact integral_const_mul c _ }
  else 0

omit [NeZero d] in
private theorem l2RealFunctional_apply_of_integrableOn (T : ConformingPartition Ω) (ℓ : ℕ)
    {f : Euc[d] → ℝ} (hf : IntegrableOn f Ω volume) (χ : RealDirichletFESpace T ℓ) :
    l2RealFunctional T ℓ f χ = ∫ x in Ω, f x * (χ : ConformingScalarSpace T ℓ) x := by
  simp [l2RealFunctional, hf]

omit [NeZero d] in
private theorem integrableOn_complex_mul_fe (T : ConformingPartition Ω) {ℓ : ℕ}
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω)) (χ : RealDirichletFESpace T ℓ) :
    IntegrableOn (fun x ↦ v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) Ω volume := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [T.isBounded.measure_lt_top]⟩
  have hre2 : MemLp (fun x ↦ (v x).re) 2 (volume.restrict Ω) := hv.re
  have him2 : MemLp (fun x ↦ (v x).im) 2 (volume.restrict Ω) := hv.im
  have hre : IntegrableOn (fun x ↦ (v x).re) Ω volume :=
    hre2.integrable (μ := volume.restrict Ω) one_le_two
  have him : IntegrableOn (fun x ↦ (v x).im) Ω volume :=
    him2.integrable (μ := volume.restrict Ω) one_le_two
  have h1 := Complex.ofRealCLM.integrable_comp (integrableOn_real_mul_fe T hre χ)
  have h2 := (Complex.ofRealCLM.integrable_comp (integrableOn_real_mul_fe T him χ)).const_mul
    Complex.I
  refine (h1.add h2).congr (.of_forall fun x ↦ ?_)
  apply Complex.ext <;> simp

private lemma memLp_two_of_complexFE (T : ConformingPartition Ω) {ℓ : ℕ}
    (u : ComplexDirichletFESpace T ℓ) : MemLp (u : Euc[d] → ℂ) 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [T.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, T.isOpen⟩) volume
    T.isBounded u.continuousOn_closure).mono_exponent (μ := volume.restrict Ω) le_top

private lemma eq_zero_of_integral_mul_real_eq_zero (T : ConformingPartition Ω) {ℓ : ℕ}
    {w : ComplexDirichletFESpace T ℓ}
    (hw : ∀ χ : RealDirichletFESpace T ℓ,
      ∫ x in Ω, w x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) = 0) :
    w = 0 := by
  have hint_w : ∀ χ : RealDirichletFESpace T ℓ,
      IntegrableOn (fun x ↦ w x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) Ω volume := fun χ ↦
    integrableOn_complex_mul_fe T (memLp_two_of_complexFE T w) χ
  have hre0 : w.re = 0 := by
    have h0 : Complex.reCLM (∫ x in Ω, w x * ((w.re : ConformingScalarSpace T ℓ) x : ℂ)) = 0 := by
      simpa [Complex.reCLM_apply] using congrArg Complex.re (hw w.re)
    rw [← Complex.reCLM.integral_comp_comm (hint_w w.re)] at h0
    have hinner : ⟪w.re, w.re⟫_ℝ = 0 := by
      rw [realDirichletFESpace_inner_def]
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, ComplexDirichletFESpace.re_coe_apply] using h0
    exact inner_self_eq_zero.mp hinner
  have him0 : w.im = 0 := by
    have h0 : Complex.imCLM (∫ x in Ω, w x * ((w.im : ConformingScalarSpace T ℓ) x : ℂ)) = 0 := by
      simpa [Complex.imCLM_apply] using congrArg Complex.im (hw w.im)
    rw [← Complex.imCLM.integral_comp_comm (hint_w w.im)] at h0
    have hinner : ⟪w.im, w.im⟫_ℝ = 0 := by
      rw [realDirichletFESpace_inner_def]
      simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, ComplexDirichletFESpace.im_coe_apply] using h0
    exact inner_self_eq_zero.mp hinner
  exact ComplexDirichletFESpace.ext hre0 him0

/-- Discrete $L^2$-projection `𝒫_h : L^2(Ω) → 𝒱_h(𝒯_h; ℂ)` (Eq. (1.3)), constructed via
Riesz representation on `RealDirichletFESpace T ℓ` for real and imaginary parts. -/
@[expose]
def l2Projection (T : ConformingPartition Ω) (ℓ : ℕ) (v : Euc[d] → ℂ) :
    ComplexDirichletFESpace T ℓ where
  re := (InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
    (l2RealFunctional T ℓ fun x ↦ (v x).re).toContinuousLinearMap
  im := (InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
    (l2RealFunctional T ℓ fun x ↦ (v x).im).toContinuousLinearMap

theorem l2Projection_def (T : ConformingPartition Ω) (ℓ : ℕ) (v : Euc[d] → ℂ) :
    l2Projection T ℓ v =
      ⟨(InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
          (l2RealFunctional T ℓ fun x ↦ (v x).re).toContinuousLinearMap,
        (InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
          (l2RealFunctional T ℓ fun x ↦ (v x).im).toContinuousLinearMap⟩ := rfl

/-- Variational defining property (Eq. (1.3)) of `l2Projection`:
`∫_Ω (𝒫_h v)(x) χ(x) dx = ∫_Ω v(x) χ(x) dx` for all `χ ∈ 𝒱_h(𝒯_h; ℝ)`. -/
theorem l2Projection_spec (T : ConformingPartition Ω) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
    (χ : RealDirichletFESpace T ℓ) :
    ∫ x in Ω, l2Projection T ℓ v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) =
      ∫ x in Ω, v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [T.isBounded.measure_lt_top]⟩
  have hre2 : MemLp (fun x ↦ (v x).re) 2 (volume.restrict Ω) := hv.re
  have him2 : MemLp (fun x ↦ (v x).im) 2 (volume.restrict Ω) := hv.im
  have hre_int : IntegrableOn (fun x ↦ (v x).re) Ω volume :=
    hre2.integrable (μ := volume.restrict Ω) one_le_two
  have him_int : IntegrableOn (fun x ↦ (v x).im) Ω volume :=
    him2.integrable (μ := volume.restrict Ω) one_le_two
  have hre : ∫ x in Ω,
      ((l2Projection T ℓ v).re : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x =
      ∫ x in Ω, (v x).re * (χ : ConformingScalarSpace T ℓ) x := by
    rw [← realDirichletFESpace_inner_def, l2Projection_def, InnerProductSpace.toDual_symm_apply]
    exact l2RealFunctional_apply_of_integrableOn T ℓ hre_int χ
  have him : ∫ x in Ω,
      ((l2Projection T ℓ v).im : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x =
      ∫ x in Ω, (v x).im * (χ : ConformingScalarSpace T ℓ) x := by
    rw [← realDirichletFESpace_inner_def, l2Projection_def, InnerProductSpace.toDual_symm_apply]
    exact l2RealFunctional_apply_of_integrableOn T ℓ him_int χ
  have h1 := integrableOn_real_mul_fe T hre_int χ
  have h2 := integrableOn_real_mul_fe T him_int χ
  have h3 : IntegrableOn (fun x ↦
      ((l2Projection T ℓ v).re : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x) Ω volume :=
    (((l2Projection T ℓ v).re.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact T.isCompact_closure).mono_set
      subset_closure
  have h4 : IntegrableOn (fun x ↦
      ((l2Projection T ℓ v).im : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x) Ω volume :=
    (((l2Projection T ℓ v).im.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact T.isCompact_closure).mono_set
      subset_closure
  have hsplit_lhs : (fun x : Euc[d] ↦
      l2Projection T ℓ v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) =
      fun x ↦
        Complex.ofRealCLM
            (((l2Projection T ℓ v).re : ConformingScalarSpace T ℓ) x *
              (χ : ConformingScalarSpace T ℓ) x) +
          Complex.I * Complex.ofRealCLM
            (((l2Projection T ℓ v).im : ConformingScalarSpace T ℓ) x *
              (χ : ConformingScalarSpace T ℓ) x) := by
    ext x; apply Complex.ext <;> simp
  have hsplit_rhs : (fun x : Euc[d] ↦ v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) =
      fun x ↦
        Complex.ofRealCLM ((v x).re * (χ : ConformingScalarSpace T ℓ) x) +
          Complex.I * Complex.ofRealCLM ((v x).im * (χ : ConformingScalarSpace T ℓ) x) := by
    ext x; apply Complex.ext <;> simp
  rw [hsplit_lhs, hsplit_rhs,
    integral_add (Complex.ofRealCLM.integrable_comp h3)
      ((Complex.ofRealCLM.integrable_comp h4).const_mul Complex.I),
    integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm h3, Complex.ofRealCLM.integral_comp_comm h4,
    Complex.ofRealCLM.integral_comp_comm h1, Complex.ofRealCLM.integral_comp_comm h2,
    hre, him]

/-- Sesquilinear complex test-function identity for `l2Projection`:
`∫_Ω (𝒫_h v)(x) \overline{ψ(x)} dx = ∫_Ω v(x) \overline{ψ(x)} dx` for all `ψ ∈ 𝒱_h(𝒯_h; ℂ)`. -/
theorem l2Projection_spec_complex (T : ConformingPartition Ω) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω)) (ψ : ComplexDirichletFESpace T ℓ) :
    ∫ x in Ω, l2Projection T ℓ v x * starRingEnd ℂ (ψ x) =
      ∫ x in Ω, v x * starRingEnd ℂ (ψ x) := by
  have hlhs_re := integrableOn_complex_mul_fe T (memLp_two_of_complexFE T (l2Projection T ℓ v)) ψ.re
  have hlhs_im := integrableOn_complex_mul_fe T (memLp_two_of_complexFE T (l2Projection T ℓ v)) ψ.im
  have hrhs_re := integrableOn_complex_mul_fe T hv ψ.re
  have hrhs_im := integrableOn_complex_mul_fe T hv ψ.im
  have hsplit : ∀ w : Euc[d] → ℂ, (fun x : Euc[d] ↦ w x * starRingEnd ℂ (ψ x)) = fun x ↦
      w x * ((ψ.re : ConformingScalarSpace T ℓ) x : ℂ) -
        Complex.I * (w x * ((ψ.im : ConformingScalarSpace T ℓ) x : ℂ)) := fun w ↦ by
    ext x
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsplit (l2Projection T ℓ v), hsplit v,
    integral_sub hlhs_re (hlhs_im.const_mul Complex.I),
    integral_sub hrhs_re (hrhs_im.const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    l2Projection_spec T ℓ hv ψ.re, l2Projection_spec T ℓ hv ψ.im]

/-- Uniqueness of `l2Projection` in `ComplexDirichletFESpace T ℓ`. -/
theorem l2Projection_unique (T : ConformingPartition Ω) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω)) {u : ComplexDirichletFESpace T ℓ}
    (hu : ∀ χ : RealDirichletFESpace T ℓ,
      ∫ x in Ω, u x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) =
        ∫ x in Ω, v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) :
    u = l2Projection T ℓ v := by
  have hdiff : ∀ χ : RealDirichletFESpace T ℓ,
      ∫ x in Ω, (u - l2Projection T ℓ v) x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) = 0 :=
    fun χ ↦ by
      have h1 := integrableOn_complex_mul_fe T (memLp_two_of_complexFE T u) χ
      have h2 := integrableOn_complex_mul_fe T (memLp_two_of_complexFE T (l2Projection T ℓ v)) χ
      have hpt : (fun x : Euc[d] ↦
          (u - l2Projection T ℓ v) x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) = fun x ↦
          u x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) -
            l2Projection T ℓ v x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) := by
        ext x; apply Complex.ext <;> simp <;> ring
      rw [hpt, integral_sub h1 h2, hu χ, l2Projection_spec T ℓ hv χ, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_integral_mul_real_eq_zero T hdiff)

/-- If `v` is real-valued almost everywhere on `Ω`, then `l2Projection T ℓ v` is real-valued. -/
theorem l2Projection_isRealValued (T : ConformingPartition Ω) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : ∀ᵐ x ∂volume.restrict Ω, (v x).im = 0) :
    (l2Projection T ℓ v).isRealValued := by
  rw [ComplexDirichletFESpace.isRealValued_iff_im_eq_zero, l2Projection_def]
  have hfunc0 : l2RealFunctional T ℓ (fun x ↦ (v x).im) = 0 := by
    ext χ
    by_cases hf : IntegrableOn (fun x ↦ (v x).im) Ω volume
    · rw [l2RealFunctional_apply_of_integrableOn T ℓ hf χ, LinearMap.zero_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with x hx
      simp [hx]
    · simp only [l2RealFunctional, dite_eq_right hf, LinearMap.zero_apply]
  rw [hfunc0, map_zero, map_zero]

end L2Projection

/-! ### 4. Discrete Laplacian -/

section DiscreteLaplacian

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]}

omit [NeZero d] in
private lemma integrableOn_inner_of_memLp {f g : Euc[d] → Euc[d]}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) Ω volume := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with x
  exact norm_inner_le_norm (f x) (g x)

private lemma integrableOn_w1pGrad_inner_feGrad (T : ConformingPartition Ω) {ℓ : ℕ}
    (w : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) (χ : RealDirichletFESpace T ℓ) :
    IntegrableOn (fun x ↦
      ⟪TauCeti.W1p.gradient w x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ) Ω volume :=
  integrableOn_inner_of_memLp (Lp.memLp (TauCeti.W1p.gradient w))
    (ConformingScalarSpace.memLp_grad (χ : ConformingScalarSpace T ℓ))

/-- Dirichlet form linear functional `χ ↦ ∫_Ω ⟪∇w(x), ∇χ(x)⟫ dx` on `RealDirichletFESpace`. -/
def dirichletFormFunctional (T : ConformingPartition Ω) (ℓ : ℕ)
    (w : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) : RealDirichletFESpace T ℓ →ₗ[ℝ] ℝ where
  toFun χ := ∫ x in Ω, ⟪TauCeti.W1p.gradient w x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ
  map_add' χ₁ χ₂ := by
    have hpt : ∀ x : Euc[d],
        ⟪TauCeti.W1p.gradient w x,
            ((χ₁ + χ₂ : RealDirichletFESpace T ℓ) : ConformingScalarSpace T ℓ).grad x⟫_ℝ =
          ⟪TauCeti.W1p.gradient w x, (χ₁ : ConformingScalarSpace T ℓ).grad x⟫_ℝ +
            ⟪TauCeti.W1p.gradient w x, (χ₂ : ConformingScalarSpace T ℓ).grad x⟫_ℝ :=
      fun x ↦ by
        have hg : ((χ₁ + χ₂ : RealDirichletFESpace T ℓ) : ConformingScalarSpace T ℓ).grad x =
            (χ₁ : ConformingScalarSpace T ℓ).grad x +
              (χ₂ : ConformingScalarSpace T ℓ).grad x :=
          congrFun (ConformingScalarSpace.gradLM.map_add _ _) x
        rw [hg, inner_add_right]
    simp_rw [hpt]
    exact integral_add (integrableOn_w1pGrad_inner_feGrad T w χ₁)
      (integrableOn_w1pGrad_inner_feGrad T w χ₂)
  map_smul' c χ := by
    simp only [RingHom.id_apply]
    have hpt : ∀ x : Euc[d],
        ⟪TauCeti.W1p.gradient w x,
            ((c • χ : RealDirichletFESpace T ℓ) : ConformingScalarSpace T ℓ).grad x⟫_ℝ =
          c * ⟪TauCeti.W1p.gradient w x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ := fun x ↦ by
      have hg : ((c • χ : RealDirichletFESpace T ℓ) : ConformingScalarSpace T ℓ).grad x =
          c • (χ : ConformingScalarSpace T ℓ).grad x :=
        congrFun (ConformingScalarSpace.gradLM.map_smul c _) x
      rw [hg, real_inner_smul_right]
    simp_rw [hpt]
    exact integral_const_mul c _

/-- Discrete negative Laplacian `-Δ_h : H^1_0(Ω) × H^1_0(Ω) → 𝒱_h(𝒯_h; ℂ)` (Eq. (1.4)),
constructed via Riesz representation of the Dirichlet form on `RealDirichletFESpace T ℓ`. -/
@[expose]
def negDiscreteLaplacian (T : ConformingPartition Ω) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) : ComplexDirichletFESpace T ℓ where
  re := (InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
    (dirichletFormFunctional T ℓ v_re).toContinuousLinearMap
  im := (InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
    (dirichletFormFunctional T ℓ v_im).toContinuousLinearMap

theorem negDiscreteLaplacian_def (T : ConformingPartition Ω) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) :
    negDiscreteLaplacian T ℓ v_re v_im =
      ⟨(InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
          (dirichletFormFunctional T ℓ v_re).toContinuousLinearMap,
        (InnerProductSpace.toDual ℝ (RealDirichletFESpace T ℓ)).symm
          (dirichletFormFunctional T ℓ v_im).toContinuousLinearMap⟩ := rfl

/-- Specialization of `negDiscreteLaplacian` to finite element functions
`u ∈ ComplexDirichletFESpace T ℓ`. -/
@[expose]
def negDiscreteLaplacianOfFE (T : ConformingPartition Ω) (ℓ : ℕ)
    (u : ComplexDirichletFESpace T ℓ) : ComplexDirichletFESpace T ℓ :=
  negDiscreteLaplacian T ℓ
    (ConformingScalarSpace.toW1p (u.re : ConformingScalarSpace T ℓ))
    (ConformingScalarSpace.toW1p (u.im : ConformingScalarSpace T ℓ))

theorem negDiscreteLaplacian_of_fe_def (T : ConformingPartition Ω) (ℓ : ℕ)
    (u : ComplexDirichletFESpace T ℓ) :
    negDiscreteLaplacianOfFE T ℓ u =
      negDiscreteLaplacian T ℓ
        (ConformingScalarSpace.toW1p (u.re : ConformingScalarSpace T ℓ))
        (ConformingScalarSpace.toW1p (u.im : ConformingScalarSpace T ℓ)) := rfl

/-- Variational defining property (Eq. (1.4)) of `negDiscreteLaplacian`:
`∫_Ω (-Δ_h v)(x) χ(x) dx = ∫_Ω ⟪∇v_re(x), ∇χ(x)⟫ dx + i ∫_Ω ⟪∇v_im(x), ∇χ(x)⟫ dx`
for all `χ ∈ 𝒱_h(𝒯_h; ℝ)`. -/
theorem negDiscreteLaplacian_spec (T : ConformingPartition Ω) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) (χ : RealDirichletFESpace T ℓ) :
    ∫ x in Ω, negDiscreteLaplacian T ℓ v_re v_im x *
        ((χ : ConformingScalarSpace T ℓ) x : ℂ) =
      ((∫ x in Ω,
        ⟪TauCeti.W1p.gradient v_re x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((∫ x in Ω,
        ⟪TauCeti.W1p.gradient v_im x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) := by
  have hre : ∫ x in Ω,
      ((negDiscreteLaplacian T ℓ v_re v_im).re : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient v_re x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ := by
    rw [← realDirichletFESpace_inner_def, negDiscreteLaplacian_def,
      InnerProductSpace.toDual_symm_apply]
    rfl
  have him : ∫ x in Ω,
      ((negDiscreteLaplacian T ℓ v_re v_im).im : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient v_im x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ := by
    rw [← realDirichletFESpace_inner_def, negDiscreteLaplacian_def,
      InnerProductSpace.toDual_symm_apply]
    rfl
  have h3 : IntegrableOn (fun x ↦
      ((negDiscreteLaplacian T ℓ v_re v_im).re : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x) Ω volume :=
    (((negDiscreteLaplacian T ℓ v_re v_im).re.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact T.isCompact_closure).mono_set
      subset_closure
  have h4 : IntegrableOn (fun x ↦
      ((negDiscreteLaplacian T ℓ v_re v_im).im : ConformingScalarSpace T ℓ) x *
        (χ : ConformingScalarSpace T ℓ) x) Ω volume :=
    (((negDiscreteLaplacian T ℓ v_re v_im).im.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact T.isCompact_closure).mono_set
      subset_closure
  have hsplit : (fun x : Euc[d] ↦
      negDiscreteLaplacian T ℓ v_re v_im x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) =
      fun x ↦
        Complex.ofRealCLM
            (((negDiscreteLaplacian T ℓ v_re v_im).re : ConformingScalarSpace T ℓ) x *
              (χ : ConformingScalarSpace T ℓ) x) +
          Complex.I * Complex.ofRealCLM
            (((negDiscreteLaplacian T ℓ v_re v_im).im : ConformingScalarSpace T ℓ) x *
              (χ : ConformingScalarSpace T ℓ) x) := by
    ext x; apply Complex.ext <;> simp
  rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp h3)
      ((Complex.ofRealCLM.integrable_comp h4).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm h3,
    Complex.ofRealCLM.integral_comp_comm h4]
  simp only [Complex.ofRealCLM_apply, hre, him]

/-- Sesquilinear complex test-function identity for `negDiscreteLaplacian`. -/
theorem negDiscreteLaplacian_spec_complex (T : ConformingPartition Ω) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) (ψ : ComplexDirichletFESpace T ℓ) :
    ∫ x in Ω, negDiscreteLaplacian T ℓ v_re v_im x * starRingEnd ℂ (ψ x) =
      (((∫ x in Ω, ⟪TauCeti.W1p.gradient v_re x,
          (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ) +
        ∫ x in Ω, ⟪TauCeti.W1p.gradient v_im x,
          (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * (((∫ x in Ω, ⟪TauCeti.W1p.gradient v_im x,
          (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ) -
        ∫ x in Ω, ⟪TauCeti.W1p.gradient v_re x,
          (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) := by
  have hlhs_re := integrableOn_complex_mul_fe T
    (memLp_two_of_complexFE T (negDiscreteLaplacian T ℓ v_re v_im)) ψ.re
  have hlhs_im := integrableOn_complex_mul_fe T
    (memLp_two_of_complexFE T (negDiscreteLaplacian T ℓ v_re v_im)) ψ.im
  have hsplit : (fun x : Euc[d] ↦
      negDiscreteLaplacian T ℓ v_re v_im x * starRingEnd ℂ (ψ x)) = fun x ↦
        negDiscreteLaplacian T ℓ v_re v_im x * ((ψ.re : ConformingScalarSpace T ℓ) x : ℂ) -
          Complex.I * (negDiscreteLaplacian T ℓ v_re v_im x *
            ((ψ.im : ConformingScalarSpace T ℓ) x : ℂ)) := by
    ext x
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsplit, integral_sub hlhs_re (hlhs_im.const_mul Complex.I), integral_const_mul,
    negDiscreteLaplacian_spec T ℓ v_re v_im ψ.re, negDiscreteLaplacian_spec T ℓ v_re v_im ψ.im]
  apply Complex.ext
  · simp
  · simp

/-- Sesquilinear discrete Dirichlet identity on `ComplexDirichletFESpace T ℓ`:
`∫_Ω (-Δ_h u)(x) \overline{ψ(x)} dx = ∫_Ω ⟪∇_h ψ(x), ∇_h u(x)⟫_ℂ dx`. -/
theorem negDiscreteLaplacian_of_fe_spec_complex (T : ConformingPartition Ω) (ℓ : ℕ)
    (u ψ : ComplexDirichletFESpace T ℓ) :
    ∫ x in Ω, negDiscreteLaplacianOfFE T ℓ u x * starRingEnd ℂ (ψ x) =
      ∫ x in Ω, ⟪ψ.gradFE x, u.gradFE x⟫_ℂ := by
  rw [negDiscreteLaplacian_of_fe_def, negDiscreteLaplacian_spec_complex]
  have hgr : ∀ (a b : RealDirichletFESpace T ℓ),
      ∫ x in Ω, ⟪TauCeti.W1p.gradient
          (ConformingScalarSpace.toW1p (a : ConformingScalarSpace T ℓ)) x,
          (b : ConformingScalarSpace T ℓ).grad x⟫_ℝ =
      ∫ x in Ω,
        ⟪(a : ConformingScalarSpace T ℓ).grad x, (b : ConformingScalarSpace T ℓ).grad x⟫_ℝ :=
    fun a b ↦ by
      refine integral_congr_ae ?_
      filter_upwards [ConformingScalarSpace.gradient_toW1p_ae
        (a : ConformingScalarSpace T ℓ)] with x hx
      rw [hx]
  rw [hgr u.re ψ.re, hgr u.im ψ.im, hgr u.im ψ.re, hgr u.re ψ.im]
  have hint : ∀ (a b : RealDirichletFESpace T ℓ),
      IntegrableOn (fun x ↦
        ⟪(a : ConformingScalarSpace T ℓ).grad x, (b : ConformingScalarSpace T ℓ).grad x⟫_ℝ)
        Ω volume :=
    fun a b ↦ integrableOn_inner_of_memLp
      (ConformingScalarSpace.memLp_grad (a : ConformingScalarSpace T ℓ))
      (ConformingScalarSpace.memLp_grad (b : ConformingScalarSpace T ℓ))
  have h12 : Integrable (fun x ↦
      ⟪(u.re : ConformingScalarSpace T ℓ).grad x, (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ +
      ⟪(u.im : ConformingScalarSpace T ℓ).grad x, (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ)
      (volume.restrict Ω) :=
    (hint u.re ψ.re).add (hint u.im ψ.im)
  have h34 : Integrable (fun x ↦
      ⟪(u.im : ConformingScalarSpace T ℓ).grad x, (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ -
      ⟪(u.re : ConformingScalarSpace T ℓ).grad x, (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ)
      (volume.restrict Ω) :=
    (hint u.im ψ.re).sub (hint u.re ψ.im)
  have hpt : (fun x : Euc[d] ↦ ⟪ψ.gradFE x, u.gradFE x⟫_ℂ) = fun x ↦
      Complex.ofRealCLM
          (⟪(u.re : ConformingScalarSpace T ℓ).grad x,
              (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ +
            ⟪(u.im : ConformingScalarSpace T ℓ).grad x,
              (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ) +
        Complex.I * Complex.ofRealCLM
          (⟪(u.im : ConformingScalarSpace T ℓ).grad x,
              (ψ.re : ConformingScalarSpace T ℓ).grad x⟫_ℝ -
            ⟪(u.re : ConformingScalarSpace T ℓ).grad x,
              (ψ.im : ConformingScalarSpace T ℓ).grad x⟫_ℝ) :=
    funext fun x ↦ ComplexDirichletFESpace.inner_gradFE_eq_re_im ψ u x
  rw [hpt, integral_add (Complex.ofRealCLM.integrable_comp h12)
      ((Complex.ofRealCLM.integrable_comp h34).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm h12,
    Complex.ofRealCLM.integral_comp_comm h34,
    integral_add (hint u.re ψ.re) (hint u.im ψ.im),
    integral_sub (hint u.im ψ.re) (hint u.re ψ.im)]
  simp only [Complex.ofRealCLM_apply]

/-- Diagonal evaluation `∫_Ω (-Δ_h u)(x) \overline{u(x)} dx = ‖∇_h u‖_{L^2(Ω)}^2`. -/
theorem negDiscreteLaplacian_of_fe_self (T : ConformingPartition Ω) (ℓ : ℕ)
    (u : ComplexDirichletFESpace T ℓ) :
    ∫ x in Ω, negDiscreteLaplacianOfFE T ℓ u x * starRingEnd ℂ (u x) = (u.gradNormSq : ℂ) := by
  rw [negDiscreteLaplacian_of_fe_spec_complex, ComplexDirichletFESpace.gradNormSq_def]
  have hpt : (fun x : Euc[d] ↦ ⟪u.gradFE x, u.gradFE x⟫_ℂ) =
      fun x ↦ Complex.ofRealCLM (‖u.gradFE x‖ ^ 2) := by
    ext x
    apply Complex.ext <;> simp
  rw [hpt, Complex.ofRealCLM.integral_comp_comm
    (ComplexDirichletFESpace.integrableOn_norm_gradFE_sq u)]
  rfl

/-- Uniqueness of `negDiscreteLaplacian` in `ComplexDirichletFESpace T ℓ`. -/
theorem negDiscreteLaplacian_unique (T : ConformingPartition Ω) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2) {u : ComplexDirichletFESpace T ℓ}
    (hu : ∀ χ : RealDirichletFESpace T ℓ,
      ∫ x in Ω, u x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) =
        ((∫ x in Ω,
          ⟪TauCeti.W1p.gradient v_re x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((∫ x in Ω,
          ⟪TauCeti.W1p.gradient v_im x, (χ : ConformingScalarSpace T ℓ).grad x⟫_ℝ : ℝ) : ℂ)) :
    u = negDiscreteLaplacian T ℓ v_re v_im := by
  refine sub_eq_zero.mp (eq_zero_of_integral_mul_real_eq_zero T fun χ ↦ ?_)
  have h1 := integrableOn_complex_mul_fe T (memLp_two_of_complexFE T u) χ
  have h2 := integrableOn_complex_mul_fe T
    (memLp_two_of_complexFE T (negDiscreteLaplacian T ℓ v_re v_im)) χ
  have hpt : (fun x : Euc[d] ↦
      (u - negDiscreteLaplacian T ℓ v_re v_im) x * ((χ : ConformingScalarSpace T ℓ) x : ℂ)) =
      fun x ↦ u x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) -
        negDiscreteLaplacian T ℓ v_re v_im x * ((χ : ConformingScalarSpace T ℓ) x : ℂ) := by
    ext x; apply Complex.ext <;> simp <;> ring
  rw [hpt, integral_sub h1 h2, hu χ, negDiscreteLaplacian_spec T ℓ v_re v_im χ, sub_self]

end DiscreteLaplacian

/-! ### 5. Non-Vacuity Witness -/

section NonVacuity

private lemma quadraticBubble1D_mem_polyFunSubmodule :
    (fun x : Euc[1] ↦ (x.ofLp 0) * (1 - x.ofLp 0)) ∈ Module.polyFunSubmodule Euc[1] 2 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 * (1 - MvPolynomial.X 0)
  refine ⟨p, ?_, fun x ↦ by simp [p]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  have hx : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X 0
  have h1 : (1 : MvPolynomial (Fin 1) ℝ).totalDegree = 0 := MvPolynomial.totalDegree_one
  have hneg : (-MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [neg_eq_neg_one_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hc : (-1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C (-1 : ℝ) := by simp
    rw [hc, MvPolynomial.totalDegree_C, hx]
  have hsub : (1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [h1]
    exact max_le (Nat.zero_le 1) hneg
  calc p.totalDegree
      ≤ (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree +
          (1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- Non-vacuity witness in `1D`: on the singleton reference $1$-simplex conforming mesh in `ℝ^1`,
both `RealDirichletFESpace (.simplicial hmesh) 2` and
`ComplexDirichletFESpace (.simplicial hmesh) 2` are nontrivial. -/
theorem exists_nonempty_realDirichletFESpace_1d :
    ∃ (Ω : Set Euc[1]) (mesh : Finset MeshSimplex[1]) (σ Q : ℝ)
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q),
      Nontrivial (RealDirichletFESpace (.simplicial hmesh) 2) ∧
        Nontrivial (ComplexDirichletFESpace (.simplicial hmesh) 2) := by
  let S : MeshSimplex[1] := FiniteElement.refSimplex 1
  let Ω : Set Euc[1] := interior S.closedInterior
  let mesh : Finset MeshSimplex[1] := {S}
  let σ : ℝ := Metric.diam S.closedInterior / FiniteElement.simplexInradius S
  let Q : ℝ := 1
  let hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q :=
    FiniteElement.isConformingMesh_singleton S
  let b : Euc[1] → ℝ := fun x ↦ (x.ofLp 0) * (1 - x.ofLp 0)
  have hb_cont : Continuous b :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous).mul
      (continuous_const.sub (EuclideanSpace.proj (0 : Fin 1)).continuous)
  let q_sub : FiniteElement.lagrangeSimplexSubmodule Ω mesh 2 :=
    ⟨b, hb_cont.continuousOn, fun _ _ ↦ ⟨b, quadraticBubble1D_mem_polyFunSubmodule, eqOn_refl _ _⟩⟩
  let χs : FiniteElement.ConformingScalarFE hmesh 2 :=
    FiniteElement.toConformingScalarFE hmesh q_sub
  let χ₀ : ConformingScalarSpace (.simplicial hmesh) 2 :=
    (ConformingScalarSpace.toSimplicialEquiv hmesh).symm χs
  have hχ₀_mem : χ₀ ∈ realDirichletFESubmodule (.simplicial hmesh) 2 := by
    intro x hx
    have hfr : frontier Ω = frontier S.closedInterior := by
      simp only [Ω, frontier, FiniteElement.closure_interior_closedInterior, interior_interior,
        (FiniteElement.isClosed_closedInterior S).closure_eq]
    rw [hfr, FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace S, mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    have hxb : x ∈ closure Ω := by
      rw [FiniteElement.closure_interior_closedInterior]
      exact hxi.1
    change χs x = 0
    rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh q_sub hxb]
    have hsum_w :
        FiniteElement.barycentricCoord S 0 x + FiniteElement.barycentricCoord S 1 x = 1 := by
      have hs := FiniteElement.sum_barycentricCoord S x
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hx_comb : x =
        FiniteElement.barycentricCoord S 0 x • S.points 0 +
          FiniteElement.barycentricCoord S 1 x • S.points 1 := by
      have hc := (FiniteElement.simplexAffineBasis S).affineCombination_coord_eq_self x
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        ((FiniteElement.simplexAffineBasis S).sum_coord_apply_eq_one x), Fin.sum_univ_two] at hc
      simp only [FiniteElement.simplexAffineBasis_apply, ← FiniteElement.barycentricCoord_def]
        at hc
      exact hc.symm
    fin_cases i
    · have hw0 : FiniteElement.barycentricCoord S 0 x = 0 := hxi.2
      have hw1 : FiniteElement.barycentricCoord S 1 x = 1 := by linarith
      have hx1 : x = EuclideanSpace.single (0 : Fin 1) 1 := by
        rw [hx_comb, hw0, hw1, zero_smul, one_smul, zero_add]
        exact FiniteElement.refSimplex_points_succ 1 0
      dsimp only [q_sub, b]
      rw [hx1]
      simp
    · have hw1 : FiniteElement.barycentricCoord S 1 x = 0 := hxi.2
      have hw0 : FiniteElement.barycentricCoord S 0 x = 1 := by linarith
      have hx0 : x = 0 := by
        rw [hx_comb, hw0, hw1, one_smul, zero_smul, add_zero]
        exact FiniteElement.refSimplex_points_zero 1
      dsimp only [q_sub, b]
      rw [hx0]
      simp
  let u₀ : RealDirichletFESpace (.simplicial hmesh) 2 := ⟨χ₀, hχ₀_mem⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    let x₀ : Euc[1] := FiniteElement.simplexIncenter S
    have hx₀_mem : x₀ ∈ closure Ω := by
      rw [FiniteElement.closure_interior_closedInterior]
      exact FiniteElement.simplexIncenter_mem_closedInterior S
    have hval0 : χ₀ x₀ = 0 := congrArg (fun u : RealDirichletFESpace (.simplicial hmesh) 2 ↦
      (u : ConformingScalarSpace (.simplicial hmesh) 2) x₀) h0
    change χs x₀ = 0 at hval0
    rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh q_sub hx₀_mem] at hval0
    have hw0_pos : 0 < FiniteElement.barycentricCoord S 0 x₀ := by
      rw [FiniteElement.barycentricCoord_apply_simplexIncenter]
      exact mul_pos (FiniteElement.simplexInradius_pos S)
        (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero S 0))
    have hw1_pos : 0 < FiniteElement.barycentricCoord S 1 x₀ := by
      rw [FiniteElement.barycentricCoord_apply_simplexIncenter]
      exact mul_pos (FiniteElement.simplexInradius_pos S)
        (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero S 1))
    have hsum_w :
        FiniteElement.barycentricCoord S 0 x₀ + FiniteElement.barycentricCoord S 1 x₀ = 1 := by
      have hs := FiniteElement.sum_barycentricCoord S x₀
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hx₀_comb : x₀ =
        FiniteElement.barycentricCoord S 0 x₀ • S.points 0 +
          FiniteElement.barycentricCoord S 1 x₀ • S.points 1 := by
      have hc := (FiniteElement.simplexAffineBasis S).affineCombination_coord_eq_self x₀
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        ((FiniteElement.simplexAffineBasis S).sum_coord_apply_eq_one x₀), Fin.sum_univ_two] at hc
      simp only [FiniteElement.simplexAffineBasis_apply, ← FiniteElement.barycentricCoord_def]
        at hc
      exact hc.symm
    have hx₀_eq :
        x₀ = FiniteElement.barycentricCoord S 1 x₀ • EuclideanSpace.single (0 : Fin 1) 1 := by
      have hp0 : S.points 0 = 0 := FiniteElement.refSimplex_points_zero 1
      have hp1 : S.points 1 = EuclideanSpace.single (0 : Fin 1) 1 :=
        FiniteElement.refSimplex_points_succ 1 0
      conv_lhs => rw [hx₀_comb, hp0, hp1]
      simp
    have hcoord : x₀.ofLp 0 = FiniteElement.barycentricCoord S 1 x₀ := by
      conv_lhs => rw [hx₀_eq]
      simp
    have h1sub : 1 - x₀.ofLp 0 = FiniteElement.barycentricCoord S 0 x₀ := by linarith
    have hpos : 0 < b x₀ := by
      dsimp only [b]
      rw [h1sub, hcoord]
      exact mul_pos hw1_pos hw0_pos
    exact hpos.ne' hval0
  refine ⟨Ω, mesh, σ, Q, hmesh, ⟨⟨u₀, 0, hu₀_ne⟩⟩, ?_⟩
  refine ⟨⟨ofRealFE (.simplicial hmesh) 2 u₀, 0, fun h0 ↦ hu₀_ne ?_⟩⟩
  exact congrArg ComplexDirichletFESpace.re h0

/-- Non-vacuity witness in `2D`: on the singleton unit-square cube conforming mesh in `ℝ^2`,
both `RealDirichletFESpace (.cube hmesh) 2` and `ComplexDirichletFESpace (.cube hmesh) 2`
are nontrivial. -/
theorem exists_nonempty_cube_realDirichletFESpace_2d :
    ∃ (Ω : Set Euc[2]) (mesh : Finset (CubeCell 2)) (Q : ℝ)
      (hmesh : IsConformingCubeMesh Ω mesh Q),
      Nontrivial (RealDirichletFESpace (.cube hmesh) 2) ∧
        Nontrivial (ComplexDirichletFESpace (.cube hmesh) 2) := by
  obtain ⟨Ω, mesh, Q, hmesh, χ, hbd, hne⟩ := exists_nontrivial_cube_dirichlet_2d
  let u₀ : RealDirichletFESpace (.cube hmesh) 2 := ⟨χ, hbd⟩
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ hne (congrArg Subtype.val h0)
  refine ⟨Ω, mesh, Q, hmesh, ⟨⟨u₀, 0, hu₀⟩⟩,
    ⟨⟨ofRealFE (.cube hmesh) 2 u₀, 0, fun h0 ↦ hu₀ (congrArg ComplexDirichletFESpace.re h0)⟩⟩⟩

end NonVacuity

end Papers.arxiv_2401_16835

end
