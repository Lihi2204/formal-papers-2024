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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SobolevDivergence
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Finite Element Spaces, L2 Projection, and Discrete Laplacian

This module formalizes the real and complex conforming Dirichlet finite element spaces
$\mathcal{V}_h(\mathcal{T}_h; \mathbb{R})$ and $\mathcal{V}_h(\mathcal{T}_h; \mathbb{C})$, the
discrete $L^2$-projection operator $\mathcal{P}_h$, and the discrete Laplacian operator
$-\Delta_h$ for the non-conservative nonlinear Schrödinger equation (NCNLS) on a bounded open
domain $\Omega \subset \mathbb{R}^d$ (`main.tex`, Notation):

1. **Real Dirichlet finite element space `RealDirichletFESpace`**: the submodule
   `realDirichletFESubmodule hmesh ℓ` of conforming scalar Lagrange elements
   `FiniteElement.ConformingScalarFE hmesh ℓ` vanishing on `frontier Ω`, inheriting
   finite-dimensional real Hilbert space structure and embedding into
   `TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2` via `realFEToW1p0`.
2. **Complex Dirichlet finite element space `ComplexDirichletFESpace`**: pairs `(re, im)` in
   `RealDirichletFESpace hmesh ℓ` equipped with complex scalar multiplication, the $L^2(\Omega)$
   complex inner product, finite-dimensionality, completeness, conjugation `conjFE`, real
   embedding `ofRealFE`, real-valuedness predicate `isRealValued`, piecewise spatial gradient
   `gradFE`, kinetic energy functional `gradNormSq`, and $L^4$ potential functional `l4NormPow4`.
3. **Discrete $L^2$-projection `l2Projection`**: defined via Riesz representation on
   `RealDirichletFESpace hmesh ℓ` for real and imaginary parts, satisfying the real and complex
   variational characterization, uniqueness, and preservation of real-valued functions.
4. **Discrete Laplacian `negDiscreteLaplacian`**: defined via Riesz representation of the
   Dirichlet form on `RealDirichletFESpace hmesh ℓ`, satisfying real and complex variational
   identities, specialization `negDiscreteLaplacian_of_fe` on `ComplexDirichletFESpace`, and
   uniqueness.
5. **Non-vacuity**: `exists_nonempty_realDirichletFESpace_1d` constructs an explicit nontrivial
   quadratic bubble element on the reference $1$-simplex mesh in $\mathbb{R}^1$.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_16835

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Gradient InnerProductSpace
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Real Dirichlet Finite Element Space -/

section RealDirichletFE

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Real conforming Dirichlet finite element submodule
`𝒱_h(𝒯_h; ℝ) = {χ ∈ ConformingScalarFE hmesh ℓ : ∀ x ∈ frontier Ω, χ x = 0}`. -/
def realDirichletFESubmodule (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :
    Submodule ℝ (FiniteElement.ConformingScalarFE hmesh ℓ) where
  carrier := {χ | ∀ x ∈ frontier Ω, χ x = 0}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  smul_mem' c _ h x hx := by simp [h x hx]

@[simp, grind =]
theorem mem_realDirichletFESubmodule_iff {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {ℓ : ℕ} {χ : FiniteElement.ConformingScalarFE hmesh ℓ} :
    χ ∈ realDirichletFESubmodule hmesh ℓ ↔ ∀ x ∈ frontier Ω, χ x = 0 := Iff.rfl

/-- Real conforming Dirichlet finite element space `𝒱_h(𝒯_h; ℝ)` as a real Hilbert space. -/
abbrev RealDirichletFESpace (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :=
  realDirichletFESubmodule hmesh ℓ

theorem realDirichletFESpace_inner_def {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u v : RealDirichletFESpace hmesh ℓ) :
    ⟪u, v⟫_ℝ = ∫ x in Ω,
      (u : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v : FiniteElement.ConformingScalarFE hmesh ℓ) x := by
  rw [Submodule.coe_inner, FiniteElement.ConformingFE.inner_def]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

theorem realDirichletFESpace_norm_sq {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : RealDirichletFESpace hmesh ℓ) :
    ‖u‖ ^ 2 = ∫ x in Ω, ((u : FiniteElement.ConformingScalarFE hmesh ℓ) x) ^ 2 := by
  change ‖(u : FiniteElement.ConformingScalarFE hmesh ℓ)‖ ^ 2 = _
  rw [FiniteElement.ConformingFE.norm_sq_eq_setIntegral]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem realDirichletFESpace_ext {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {u v : RealDirichletFESpace hmesh ℓ}
    (h : ∀ x ∈ Ω,
      (u : FiniteElement.ConformingScalarFE hmesh ℓ) x =
        (v : FiniteElement.ConformingScalarFE hmesh ℓ) x) : u = v :=
  Subtype.ext (FiniteElement.ConformingFE.ext_iff_eqOn_domain.mpr h)

/-- Canonical `ℝ`-linear embedding `RealDirichletFESpace hmesh ℓ →ₗ[ℝ] W^{1,2}_0(Ω)`. -/
def realFEToW1p0 [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :
    RealDirichletFESpace hmesh ℓ →ₗ[ℝ] TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 where
  toFun χ := ⟨FiniteElement.scalarFEToW1p hmesh (χ : FiniteElement.ConformingScalarFE hmesh ℓ),
    FiniteElement.scalarFEToW1p_mem_w1p0Submodule hmesh χ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem coe_realFEToW1p0_apply [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (ℓ : ℕ) (χ : RealDirichletFESpace hmesh ℓ) :
    ((realFEToW1p0 hmesh ℓ χ : TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
        TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) =
      FiniteElement.scalarFEToW1p hmesh (χ : FiniteElement.ConformingScalarFE hmesh ℓ) := rfl

end RealDirichletFE

/-! ### 2. Complex Dirichlet Finite Element Space -/

/-- Complex conforming Dirichlet finite element space
`𝒱_h(𝒯_h; ℂ) = {χ_R + i χ_I : χ_R, χ_I ∈ 𝒱_h(𝒯_h; ℝ)}`. -/
@[ext]
structure ComplexDirichletFESpace {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) where
  /-- Real part in `𝒱_h(𝒯_h; ℝ)`. -/
  re : RealDirichletFESpace hmesh ℓ
  /-- Imaginary part in `𝒱_h(𝒯_h; ℝ)`. -/
  im : RealDirichletFESpace hmesh ℓ

namespace ComplexDirichletFESpace

section Algebraic

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

instance instFunLike : FunLike (ComplexDirichletFESpace hmesh ℓ) Euc[d] ℂ where
  coe u x :=
    ((u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) +
      Complex.I * ((u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)
  coe_injective u v h := by
    have hre : u.re = v.re := realDirichletFESpace_ext fun x _ ↦ by
      have hx := congrArg Complex.re (congrFun h x)
      simpa using hx
    have him : u.im = v.im := realDirichletFESpace_ext fun x _ ↦ by
      have hx := congrArg Complex.im (congrFun h x)
      simpa using hx
    cases u; cases v; congr

@[simp, grind =]
theorem coe_apply (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    u x = ((u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) +
      Complex.I * ((u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) := rfl

theorem re_coe_apply (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (u x).re = (u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x := by simp

theorem im_coe_apply (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (u x).im = (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x := by simp

theorem continuousOn_closure (u : ComplexDirichletFESpace hmesh ℓ) :
    ContinuousOn (u : Euc[d] → ℂ) (closure Ω) := by
  have hre : ContinuousOn
      (fun x ↦ ((u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) (closure Ω) :=
    Complex.continuous_ofReal.comp_continuousOn u.re.1.continuousOn_closure
  have him : ContinuousOn
      (fun x ↦ Complex.I * ((u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ))
      (closure Ω) :=
    continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn u.im.1.continuousOn_closure)
  exact hre.add him

theorem apply_eq_zero_of_mem_frontier (u : ComplexDirichletFESpace hmesh ℓ) {x : Euc[d]}
    (hx : x ∈ frontier Ω) : u x = 0 := by
  simp [u.re.2 x hx, u.im.2 x hx]

theorem apply_eq_zero_of_notMem_closure (u : ComplexDirichletFESpace hmesh ℓ) {x : Euc[d]}
    (hx : x ∉ closure Ω) : u x = 0 := by
  simp [u.re.1.apply_eq_zero_of_notMem_closure hx, u.im.1.apply_eq_zero_of_notMem_closure hx]

theorem ext_iff_eqOn_domain {u v : ComplexDirichletFESpace hmesh ℓ} :
    u = v ↔ EqOn (u : Euc[d] → ℂ) v Ω := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ ?_⟩
  ext1
  · exact realDirichletFESpace_ext fun x hx ↦ by
      have hxu := congrArg Complex.re (h hx)
      simpa using hxu
  · exact realDirichletFESpace_ext fun x hx ↦ by
      have hxu := congrArg Complex.im (h hx)
      simpa using hxu

instance instZero : Zero (ComplexDirichletFESpace hmesh ℓ) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (ComplexDirichletFESpace hmesh ℓ) :=
  ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
instance instNeg : Neg (ComplexDirichletFESpace hmesh ℓ) := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
instance instSub : Sub (ComplexDirichletFESpace hmesh ℓ) :=
  ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
instance instSMulNat : SMul ℕ (ComplexDirichletFESpace hmesh ℓ) :=
  ⟨fun n u ↦ ⟨n • u.re, n • u.im⟩⟩
instance instSMulInt : SMul ℤ (ComplexDirichletFESpace hmesh ℓ) :=
  ⟨fun n u ↦ ⟨n • u.re, n • u.im⟩⟩
instance instSMulReal : SMul ℝ (ComplexDirichletFESpace hmesh ℓ) :=
  ⟨fun r u ↦ ⟨r • u.re, r • u.im⟩⟩
instance instSMulComplex : SMul ℂ (ComplexDirichletFESpace hmesh ℓ) :=
  ⟨fun z u ↦ ⟨z.re • u.re - z.im • u.im, z.re • u.im + z.im • u.re⟩⟩

@[simp, grind =] theorem re_zero : (0 : ComplexDirichletFESpace hmesh ℓ).re = 0 := rfl
@[simp, grind =] theorem im_zero : (0 : ComplexDirichletFESpace hmesh ℓ).im = 0 := rfl
@[simp, grind =] theorem coe_zero : ⇑(0 : ComplexDirichletFESpace hmesh ℓ) = 0 := by ext; simp

@[simp, grind =] theorem re_add (u v : ComplexDirichletFESpace hmesh ℓ) :
    (u + v).re = u.re + v.re := rfl
@[simp, grind =] theorem im_add (u v : ComplexDirichletFESpace hmesh ℓ) :
    (u + v).im = u.im + v.im := rfl
@[simp, grind =] theorem coe_add (u v : ComplexDirichletFESpace hmesh ℓ) :
    ⇑(u + v) = ⇑u + ⇑v := by ext x; simp; ring

@[simp, grind =] theorem re_neg (u : ComplexDirichletFESpace hmesh ℓ) : (-u).re = -u.re := rfl
@[simp, grind =] theorem im_neg (u : ComplexDirichletFESpace hmesh ℓ) : (-u).im = -u.im := rfl
@[simp, grind =] theorem coe_neg (u : ComplexDirichletFESpace hmesh ℓ) :
    ⇑(-u) = -⇑u := by ext x; simp; ring

@[simp, grind =] theorem re_sub (u v : ComplexDirichletFESpace hmesh ℓ) :
    (u - v).re = u.re - v.re := rfl
@[simp, grind =] theorem im_sub (u v : ComplexDirichletFESpace hmesh ℓ) :
    (u - v).im = u.im - v.im := rfl
@[simp, grind =] theorem coe_sub (u v : ComplexDirichletFESpace hmesh ℓ) :
    ⇑(u - v) = ⇑u - ⇑v := by ext x; simp; ring

@[simp, grind =] theorem re_smul_real (r : ℝ) (u : ComplexDirichletFESpace hmesh ℓ) :
    (r • u).re = r • u.re := rfl
@[simp, grind =] theorem im_smul_real (r : ℝ) (u : ComplexDirichletFESpace hmesh ℓ) :
    (r • u).im = r • u.im := rfl
@[simp, grind =] theorem coe_smul_real (r : ℝ) (u : ComplexDirichletFESpace hmesh ℓ) :
    ⇑(r • u) = r • ⇑u := by ext x; simp [Complex.real_smul]; ring

@[simp, grind =] theorem re_smul (z : ℂ) (u : ComplexDirichletFESpace hmesh ℓ) :
    (z • u).re = z.re • u.re - z.im • u.im := rfl
@[simp, grind =] theorem im_smul (z : ℂ) (u : ComplexDirichletFESpace hmesh ℓ) :
    (z • u).im = z.re • u.im + z.im • u.re := rfl
@[simp, grind =] theorem coe_smul (z : ℂ) (u : ComplexDirichletFESpace hmesh ℓ) :
    ⇑(z • u) = z • ⇑u := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, coe_apply, re_smul, im_smul, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_smul, FiniteElement.ConformingFE.coe_add,
    FiniteElement.ConformingFE.coe_sub, FiniteElement.ConformingFE.coe_smul, Pi.add_apply,
    Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [← Complex.re_add_im z]
  ring_nf
  simp [Complex.I_sq]
  ring

instance instAddCommGroup : AddCommGroup (ComplexDirichletFESpace hmesh ℓ) :=
  Function.Injective.addCommGroup (fun u : ComplexDirichletFESpace hmesh ℓ ↦ (u.re, u.im))
    (fun _ _ h ↦ ComplexDirichletFESpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (ComplexDirichletFESpace hmesh ℓ) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ComplexDirichletFESpace hmesh ℓ →+ (Euc[d] → ℂ)) coe_smul_real

instance instModuleComplex : Module ℂ (ComplexDirichletFESpace hmesh ℓ) :=
  DFunLike.coe_injective.module ℂ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ComplexDirichletFESpace hmesh ℓ →+ (Euc[d] → ℂ)) coe_smul

instance instIsScalarTower : IsScalarTower ℝ ℂ (ComplexDirichletFESpace hmesh ℓ) where
  smul_assoc r z u := by
    apply DFunLike.coe_injective
    ext x
    simp only [coe_smul, coe_smul_real, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring

end Algebraic

section HilbertAndFiniteDim

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

private lemma integrableOn_conj_mul (u v : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ starRingEnd ℂ (u x) * v x) Ω volume := by
  have hc : ContinuousOn (fun x ↦ starRingEnd ℂ (u x) * v x) (closure Ω) :=
    (Complex.continuous_conj.comp_continuousOn u.continuousOn_closure).mul v.continuousOn_closure
  exact (hc.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure

/-- `InnerProductSpace.Core ℂ` on `ComplexDirichletFESpace hmesh ℓ` with `L^2(Ω)` inner product.
-/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℂ (ComplexDirichletFESpace hmesh ℓ) where
  inner u v := ∫ x in Ω, starRingEnd ℂ (u x) * v x
  conj_inner_symm u v := by
    change starRingEnd ℂ (∫ x in Ω, starRingEnd ℂ (v x) * u x) = ∫ x in Ω, starRingEnd ℂ (u x) * v x
    rw [← integral_conj]
    refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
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
      setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
        apply Complex.ext <;> simp <;> ring
    rw [h_eq]
    exact integral_add h₁ h₂
  smul_left u v z := by
    have h_eq : (∫ x in Ω, starRingEnd ℂ ((z • u) x) * v x) =
        ∫ x in Ω, starRingEnd ℂ z * (starRingEnd ℂ (u x) * v x) :=
      setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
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
        hmesh.isCompact_closure).mono_set subset_closure
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hre
    have hcont : ContinuousOn (fun y ↦ ‖u y‖ ^ 2) Ω :=
      (u.continuousOn_closure.norm.pow 2).mono subset_closure
    have hsq := Measure.eqOn_open_of_ae_eq hae hmesh.isOpen hcont continuousOn_const hx
    rw [coe_zero, Pi.zero_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

instance instNormedAddCommGroup : NormedAddCommGroup (ComplexDirichletFESpace hmesh ℓ) :=
  innerProductCore.toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℂ (ComplexDirichletFESpace hmesh ℓ) :=
  InnerProductSpace.ofCore innerProductCore.toCore

theorem inner_def (u v : ComplexDirichletFESpace hmesh ℓ) :
    ⟪u, v⟫_ℂ = ∫ x in Ω, starRingEnd ℂ (u x) * v x := rfl

theorem inner_eq_re_im (u v : ComplexDirichletFESpace hmesh ℓ) :
    ⟪u, v⟫_ℂ = ((⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ : ℝ) : ℂ) := by
  rw [inner_def]
  have h1 : IntegrableOn (fun x ↦
      (u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.re : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    ((u.re.1.continuousOn_closure.mul v.re.1.continuousOn_closure).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have h2 : IntegrableOn (fun x ↦
      (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.im : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    ((u.im.1.continuousOn_closure.mul v.im.1.continuousOn_closure).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have h3 : IntegrableOn (fun x ↦
      (u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.im : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    ((u.re.1.continuousOn_closure.mul v.im.1.continuousOn_closure).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have h4 : IntegrableOn (fun x ↦
      (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.re : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    ((u.im.1.continuousOn_closure.mul v.re.1.continuousOn_closure).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have h12 : Integrable (fun x ↦
      (u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.re : FiniteElement.ConformingScalarFE hmesh ℓ) x +
      (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.im : FiniteElement.ConformingScalarFE hmesh ℓ) x) (volume.restrict Ω) :=
    h1.add h2
  have h34 : Integrable (fun x ↦
      (u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.im : FiniteElement.ConformingScalarFE hmesh ℓ) x -
      (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (v.re : FiniteElement.ConformingScalarFE hmesh ℓ) x) (volume.restrict Ω) :=
    h3.sub h4
  have hpt : (fun x : Euc[d] ↦ starRingEnd ℂ (u x) * v x) = fun x ↦
      Complex.ofRealCLM
          ((u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
            (v.re : FiniteElement.ConformingScalarFE hmesh ℓ) x +
          (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
            (v.im : FiniteElement.ConformingScalarFE hmesh ℓ) x) +
        Complex.I * Complex.ofRealCLM
          ((u.re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
            (v.im : FiniteElement.ConformingScalarFE hmesh ℓ) x -
          (u.im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
            (v.re : FiniteElement.ConformingScalarFE hmesh ℓ) x) := by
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
theorem norm_sq_eq_setIntegral (u : ComplexDirichletFESpace hmesh ℓ) :
    ‖u‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_def, RCLike.re_to_complex]
  change (Complex.reCLM (∫ x in Ω, starRingEnd ℂ (u x) * u x)) = _
  rw [← Complex.reCLM.integral_comp_comm (integrableOn_conj_mul u u)]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
  change (starRingEnd ℂ (u x) * u x).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem norm_sq_eq_re_add_im (u : ComplexDirichletFESpace hmesh ℓ) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  have h0 : ‖u‖ ^ 2 =
      ((((⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪u.re, u.im⟫_ℝ - ⟪u.im, u.re⟫_ℝ : ℝ) : ℂ))).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_eq_re_im]
  simpa [real_inner_self_eq_norm_sq] using h0

/-- `ℝ`-linear equivalence `ComplexDirichletFESpace hmesh ℓ ≃ₗ[ℝ] (𝒱_h(ℝ) × 𝒱_h(ℝ))`. -/
def toProdRealLinearEquiv :
    ComplexDirichletFESpace hmesh ℓ ≃ₗ[ℝ]
      RealDirichletFESpace hmesh ℓ × RealDirichletFESpace hmesh ℓ where
  toFun u := (u.re, u.im)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalReal : FiniteDimensional ℝ (ComplexDirichletFESpace hmesh ℓ) :=
  toProdRealLinearEquiv.symm.finiteDimensional

instance instFiniteDimensionalComplex : FiniteDimensional ℂ (ComplexDirichletFESpace hmesh ℓ) := by
  obtain ⟨s, hs⟩ :=
    (Module.finite_def (R := ℝ) (M := ComplexDirichletFESpace hmesh ℓ)).mp instFiniteDimensionalReal
  refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ Submodule.span ℝ (s : Set (ComplexDirichletFESpace hmesh ℓ)) :=
    hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) (fun r y _ hy ↦ ?_) hx
  have hsmul : r • y = (r : ℂ) • y := by
    apply DFunLike.coe_injective
    ext z
    simp only [coe_smul, coe_smul_real, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  exact hsmul ▸ Submodule.smul_mem _ (r : ℂ) hy

instance instCompleteSpace : CompleteSpace (ComplexDirichletFESpace hmesh ℓ) :=
  FiniteDimensional.completeSpace ℂ (ComplexDirichletFESpace hmesh ℓ)

end HilbertAndFiniteDim

section OperationsAndFunctionals

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

/-- Pointwise complex conjugation on `ComplexDirichletFESpace hmesh ℓ`. -/
def conjFE (u : ComplexDirichletFESpace hmesh ℓ) : ComplexDirichletFESpace hmesh ℓ :=
  ⟨u.re, -u.im⟩

theorem conjFE_def (u : ComplexDirichletFESpace hmesh ℓ) : u.conjFE = ⟨u.re, -u.im⟩ := rfl

@[simp, grind =]
theorem conjFE_re (u : ComplexDirichletFESpace hmesh ℓ) : u.conjFE.re = u.re := rfl

@[simp, grind =]
theorem conjFE_im (u : ComplexDirichletFESpace hmesh ℓ) : u.conjFE.im = -u.im := rfl

theorem conjFE_apply (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    u.conjFE x = starRingEnd ℂ (u x) := by
  apply Complex.ext <;> simp

@[simp, grind =]
theorem conjFE_conjFE (u : ComplexDirichletFESpace hmesh ℓ) : u.conjFE.conjFE = u := by
  ext <;> simp

end OperationsAndFunctionals

end ComplexDirichletFESpace

section RealEmbedding

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Canonical `ℝ`-linear embedding
`RealDirichletFESpace hmesh ℓ →ₗ[ℝ] ComplexDirichletFESpace hmesh ℓ`. -/
def ofRealFE (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :
    RealDirichletFESpace hmesh ℓ →ₗ[ℝ] ComplexDirichletFESpace hmesh ℓ where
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
theorem ofRealFE_re (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (χ : RealDirichletFESpace hmesh ℓ) : (ofRealFE hmesh ℓ χ).re = χ := rfl

@[simp, grind =]
theorem ofRealFE_im (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (χ : RealDirichletFESpace hmesh ℓ) : (ofRealFE hmesh ℓ χ).im = 0 := rfl

theorem ofRealFE_apply (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (χ : RealDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    ofRealFE hmesh ℓ χ x = ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) := by
  simp [ofRealFE]

end RealEmbedding

namespace ComplexDirichletFESpace

section Functionals

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

/-- Predicate expressing that `u ∈ 𝒱_h(𝒯_h; ℂ)` is real-valued (`u.im = 0`). -/
def isRealValued (u : ComplexDirichletFESpace hmesh ℓ) : Prop := u.im = 0

theorem isRealValued_def (u : ComplexDirichletFESpace hmesh ℓ) : u.isRealValued ↔ u.im = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isRealValued_iff_im_eq_zero (u : ComplexDirichletFESpace hmesh ℓ) :
    u.isRealValued ↔ u.im = 0 := Iff.rfl

theorem isRealValued_iff_forall_im_eq_zero (u : ComplexDirichletFESpace hmesh ℓ) :
    u.isRealValued ↔ ∀ x ∈ Ω, (u x).im = 0 := by
  rw [isRealValued_iff_im_eq_zero]
  refine ⟨fun h x _ ↦ by simp [h], fun h ↦ realDirichletFESpace_ext fun x hx ↦ ?_⟩
  simpa using h x hx

theorem eq_ofRealFE_re_of_isRealValued {u : ComplexDirichletFESpace hmesh ℓ}
    (hu : u.isRealValued) : u = ofRealFE hmesh ℓ u.re := by
  ext <;> simp [(isRealValued_iff_im_eq_zero u).mp hu]

/-- Piecewise spatial gradient `∇_h u : ℝ^d → ℂ^d` of `u : ComplexDirichletFESpace hmesh ℓ`. -/
def gradFE (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    (((u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ) +
      Complex.I * (((u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ)

theorem gradFE_def (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    u.gradFE x = WithLp.toLp 2 fun j : Fin d ↦
      (((u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ) +
        Complex.I * (((u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ) :=
  rfl

@[simp, grind =]
theorem gradFE_ofLp (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) (j : Fin d) :
    (u.gradFE x).ofLp j =
      (((u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ) +
        Complex.I * (((u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ) :=
  rfl

@[simp, grind =]
theorem gradFE_zero (x : Euc[d]) :
    (0 : ComplexDirichletFESpace hmesh ℓ).gradFE x = 0 := by
  ext j
  have h0 : (0 : FiniteElement.ConformingScalarFE hmesh ℓ).grad x = 0 :=
    congrFun FiniteElement.ConformingFE.gradLM.map_zero x
  simp [gradFE_ofLp, h0]

@[simp, grind =]
theorem gradFE_add (u v : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (u + v).gradFE x = u.gradFE x + v.gradFE x := by
  ext j
  simp only [gradFE_ofLp, re_add, im_add, Submodule.coe_add, PiLp.add_apply]
  have hre : ((u.re : FiniteElement.ConformingScalarFE hmesh ℓ) +
      (v.re : FiniteElement.ConformingScalarFE hmesh ℓ)).grad x =
      (u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x +
        (v.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x :=
    congrFun (FiniteElement.ConformingFE.gradLM.map_add _ _) x
  have him : ((u.im : FiniteElement.ConformingScalarFE hmesh ℓ) +
      (v.im : FiniteElement.ConformingScalarFE hmesh ℓ)).grad x =
      (u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x +
        (v.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x :=
    congrFun (FiniteElement.ConformingFE.gradLM.map_add _ _) x
  rw [hre, him]
  simp only [PiLp.add_apply, Complex.ofReal_add]
  ring

@[simp, grind =]
theorem gradFE_neg (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (-u).gradFE x = -u.gradFE x := by
  ext j
  simp only [gradFE_ofLp, re_neg, im_neg, Submodule.coe_neg, PiLp.neg_apply]
  have hre : (-(u.re : FiniteElement.ConformingScalarFE hmesh ℓ)).grad x =
      -(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x :=
    congrFun (FiniteElement.ConformingFE.gradLM.map_neg _) x
  have him : (-(u.im : FiniteElement.ConformingScalarFE hmesh ℓ)).grad x =
      -(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x :=
    congrFun (FiniteElement.ConformingFE.gradLM.map_neg _) x
  rw [hre, him]
  simp only [PiLp.neg_apply, Complex.ofReal_neg]
  ring

@[simp, grind =]
theorem gradFE_sub (u v : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (u - v).gradFE x = u.gradFE x - v.gradFE x := by
  have hsub : u - v = u + -v := sub_eq_add_neg u v
  rw [hsub, gradFE_add, gradFE_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem gradFE_smul (z : ℂ) (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (z • u).gradFE x = z • u.gradFE x := by
  ext j
  simp only [gradFE_ofLp, re_smul, im_smul, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
  have hlin : ∀ (a b : ℝ) (f g : FiniteElement.ConformingScalarFE hmesh ℓ),
      (a • f + b • g).grad x = a • f.grad x + b • g.grad x := fun a b f g ↦ by
    have h1 := congrFun (FiniteElement.ConformingFE.gradLM.map_add (a • f) (b • g)) x
    have h2 := congrFun (FiniteElement.ConformingFE.gradLM.map_smul a f) x
    have h3 := congrFun (FiniteElement.ConformingFE.gradLM.map_smul b g) x
    simp only [FiniteElement.ConformingFE.gradLM_apply, Pi.add_apply, Pi.smul_apply] at h1 h2 h3
    rw [h1, h2, h3]
  have hre : (z.re • (u.re : FiniteElement.ConformingScalarFE hmesh ℓ) -
      z.im • (u.im : FiniteElement.ConformingScalarFE hmesh ℓ)).grad x =
      z.re • (u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x -
        z.im • (u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x := by
    rw [sub_eq_add_neg, ← neg_smul, hlin, neg_smul, ← sub_eq_add_neg]
  rw [hre, hlin]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  rw [← Complex.re_add_im z]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem norm_gradFE_sq (u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    ‖u.gradFE x‖ ^ 2 =
      ‖(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x‖ ^ 2 +
        ‖(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradFE_ofLp, ← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.normSq_add_mul_I]

theorem inner_gradFE_eq_re_im (ψ u : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    ⟪ψ.gradFE x, u.gradFE x⟫_ℂ =
      ((⟪(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
          (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ +
        ⟪(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
          (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
          (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ -
        ⟪(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
          (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradFE_ofLp,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply Complex.ext <;> simp <;> ring

private lemma integrableOn_scalarGrad_norm_sq (χ : RealDirichletFESpace hmesh ℓ) :
    IntegrableOn
      (fun x ↦ ‖(χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x‖ ^ 2) Ω volume :=
  (FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM
      (χ : FiniteElement.ConformingScalarFE hmesh ℓ))).norm.integrable_sq

theorem integrableOn_norm_gradFE_sq (u : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ ‖u.gradFE x‖ ^ 2) Ω volume :=
  ((integrableOn_scalarGrad_norm_sq u.re).add (integrableOn_scalarGrad_norm_sq u.im)).congr
    (.of_forall fun x ↦ (norm_gradFE_sq u x).symm)

/-- Discrete kinetic energy functional `‖∇_h u‖_{L^2(Ω)}^2 = ∫_Ω ‖∇_h u(x)‖^2 dx`. -/
def gradNormSq (u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  ∫ x in Ω, ‖u.gradFE x‖ ^ 2

theorem gradNormSq_def (u : ComplexDirichletFESpace hmesh ℓ) :
    u.gradNormSq = ∫ x in Ω, ‖u.gradFE x‖ ^ 2 := rfl

theorem gradNormSq_nonneg (u : ComplexDirichletFESpace hmesh ℓ) : 0 ≤ u.gradNormSq :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem gradNormSq_eq_re_add_im (u : ComplexDirichletFESpace hmesh ℓ) :
    u.gradNormSq =
      (∫ x in Ω, ‖(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x‖ ^ 2) +
        ∫ x in Ω, ‖(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x‖ ^ 2 := by
  rw [gradNormSq_def]
  simp_rw [norm_gradFE_sq]
  exact integral_add (integrableOn_scalarGrad_norm_sq u.re) (integrableOn_scalarGrad_norm_sq u.im)

/-- Discrete $L^4$ potential functional `‖u‖_{L^4(Ω)}^4 = ∫_Ω ‖u(x)‖^4 dx`. -/
def l4NormPow4 (u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  ∫ x in Ω, ‖u x‖ ^ 4

theorem l4NormPow4_def (u : ComplexDirichletFESpace hmesh ℓ) :
    u.l4NormPow4 = ∫ x in Ω, ‖u x‖ ^ 4 := rfl

theorem l4NormPow4_nonneg (u : ComplexDirichletFESpace hmesh ℓ) : 0 ≤ u.l4NormPow4 :=
  integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4

end Functionals

end ComplexDirichletFESpace

/-! ### 3. Discrete $L^2$-Projection -/

section L2Projection

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

omit [NeZero d] in
private lemma integrableOn_real_mul_fe (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {ℓ : ℕ} {f : Euc[d] → ℝ} (hf : IntegrableOn f Ω volume)
    (χ : RealDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ f x * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume := by
  obtain ⟨C, hC⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn χ.1.continuousOn_closure
  have hb := hf.bdd_mul
    ((χ.1.continuousOn_closure.aestronglyMeasurable
      hmesh.isCompact_closure.measurableSet).mono_set subset_closure)
    (by
      filter_upwards [ae_restrict_mem hmesh.isOpen.measurableSet] with x hx
      exact (hC x (subset_closure hx)).trans (le_max_left C 0))
  exact hb.congr (.of_forall fun x ↦ mul_comm _ _)

/-- Real `L^2(Ω)` linear functional `χ ↦ ∫_Ω f χ dx` on `RealDirichletFESpace hmesh ℓ`. -/
def l2RealFunctional (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (f : Euc[d] → ℝ) : RealDirichletFESpace hmesh ℓ →ₗ[ℝ] ℝ := by
  classical
  exact if hf : IntegrableOn f Ω volume then
    { toFun := fun χ ↦ ∫ x in Ω, f x * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x
      map_add' := fun χ₁ χ₂ ↦ by
        simp_rw [Submodule.coe_add, FiniteElement.ConformingFE.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrableOn_real_mul_fe hmesh hf χ₁)
          (integrableOn_real_mul_fe hmesh hf χ₂)
      map_smul' := fun c χ ↦ by
        simp only [Submodule.coe_smul, FiniteElement.ConformingFE.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        have hpt : ∀ x : Euc[d], f x * (c * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) =
            c * (f x * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) := fun x ↦ by ring
        simp_rw [hpt]
        exact integral_const_mul c _ }
  else 0

omit [NeZero d] in
private theorem l2RealFunctional_apply_of_integrableOn
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) {f : Euc[d] → ℝ}
    (hf : IntegrableOn f Ω volume) (χ : RealDirichletFESpace hmesh ℓ) :
    l2RealFunctional hmesh ℓ f χ =
      ∫ x in Ω, f x * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x := by
  simp [l2RealFunctional, hf]

omit [NeZero d] in
private theorem integrableOn_complex_mul_fe
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {ℓ : ℕ} {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
    (χ : RealDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ))
      Ω volume := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hre2 : MemLp (fun x ↦ (v x).re) 2 (volume.restrict Ω) := hv.re
  have him2 : MemLp (fun x ↦ (v x).im) 2 (volume.restrict Ω) := hv.im
  have hre : IntegrableOn (fun x ↦ (v x).re) Ω volume :=
    hre2.integrable (μ := volume.restrict Ω) one_le_two
  have him : IntegrableOn (fun x ↦ (v x).im) Ω volume :=
    him2.integrable (μ := volume.restrict Ω) one_le_two
  have h1 := Complex.ofRealCLM.integrable_comp (integrableOn_real_mul_fe hmesh hre χ)
  have h2 := (Complex.ofRealCLM.integrable_comp (integrableOn_real_mul_fe hmesh him χ)).const_mul
    Complex.I
  refine (h1.add h2).congr (.of_forall fun x ↦ ?_)
  apply Complex.ext <;> simp

private lemma memLp_two_of_complexFE (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {ℓ : ℕ} (u : ComplexDirichletFESpace hmesh ℓ) :
    MemLp (u : Euc[d] → ℂ) 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded u.continuousOn_closure).mono_exponent (μ := volume.restrict Ω) le_top

private lemma eq_zero_of_integral_mul_real_eq_zero
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {ℓ : ℕ}
    {w : ComplexDirichletFESpace hmesh ℓ}
    (hw : ∀ χ : RealDirichletFESpace hmesh ℓ,
      ∫ x in Ω, w x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) = 0) :
    w = 0 := by
  have hint_w : ∀ χ : RealDirichletFESpace hmesh ℓ,
      IntegrableOn (fun x ↦
        w x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) Ω volume := fun χ ↦
    integrableOn_complex_mul_fe hmesh (memLp_two_of_complexFE hmesh w) χ
  have hre0 : w.re = 0 := by
    have h0 : Complex.reCLM
        (∫ x in Ω, w x * ((w.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) = 0 := by
      simpa [Complex.reCLM_apply] using congrArg Complex.re (hw w.re)
    rw [← Complex.reCLM.integral_comp_comm (hint_w w.re)] at h0
    have hinner : ⟪w.re, w.re⟫_ℝ = 0 := by
      rw [realDirichletFESpace_inner_def]
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, ComplexDirichletFESpace.re_coe_apply] using h0
    exact inner_self_eq_zero.mp hinner
  have him0 : w.im = 0 := by
    have h0 : Complex.imCLM
        (∫ x in Ω, w x * ((w.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) = 0 := by
      simpa [Complex.imCLM_apply] using congrArg Complex.im (hw w.im)
    rw [← Complex.imCLM.integral_comp_comm (hint_w w.im)] at h0
    have hinner : ⟪w.im, w.im⟫_ℝ = 0 := by
      rw [realDirichletFESpace_inner_def]
      simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, ComplexDirichletFESpace.im_coe_apply] using h0
    exact inner_self_eq_zero.mp hinner
  exact ComplexDirichletFESpace.ext hre0 him0

/-- Discrete $L^2$-projection `𝒫_h : L^2(Ω) → 𝒱_h(𝒯_h; ℂ)` (`\eqref{L2pr}`), constructed via
Riesz representation on `RealDirichletFESpace hmesh ℓ` for real and imaginary parts. -/
def l2Projection (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v : Euc[d] → ℂ) : ComplexDirichletFESpace hmesh ℓ where
  re := (InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
    (l2RealFunctional hmesh ℓ fun x ↦ (v x).re).toContinuousLinearMap
  im := (InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
    (l2RealFunctional hmesh ℓ fun x ↦ (v x).im).toContinuousLinearMap

theorem l2Projection_def (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v : Euc[d] → ℂ) :
    l2Projection hmesh ℓ v =
      ⟨(InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
          (l2RealFunctional hmesh ℓ fun x ↦ (v x).re).toContinuousLinearMap,
        (InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
          (l2RealFunctional hmesh ℓ fun x ↦ (v x).im).toContinuousLinearMap⟩ := rfl

/-- Variational defining property `\eqref{L2pr}` of `l2Projection`:
`∫_Ω (𝒫_h v)(x) χ(x) dx = ∫_Ω v(x) χ(x) dx` for all `χ ∈ 𝒱_h(𝒯_h; ℝ)`. -/
theorem l2Projection_spec (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
    (χ : RealDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, l2Projection hmesh ℓ v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) =
      ∫ x in Ω, v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hre2 : MemLp (fun x ↦ (v x).re) 2 (volume.restrict Ω) := hv.re
  have him2 : MemLp (fun x ↦ (v x).im) 2 (volume.restrict Ω) := hv.im
  have hre_int : IntegrableOn (fun x ↦ (v x).re) Ω volume :=
    hre2.integrable (μ := volume.restrict Ω) one_le_two
  have him_int : IntegrableOn (fun x ↦ (v x).im) Ω volume :=
    him2.integrable (μ := volume.restrict Ω) one_le_two
  have hre : ∫ x in Ω,
      ((l2Projection hmesh ℓ v).re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x =
      ∫ x in Ω, (v x).re * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x := by
    rw [← realDirichletFESpace_inner_def, l2Projection_def,
      InnerProductSpace.toDual_symm_apply]
    exact l2RealFunctional_apply_of_integrableOn hmesh ℓ hre_int χ
  have him : ∫ x in Ω,
      ((l2Projection hmesh ℓ v).im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x =
      ∫ x in Ω, (v x).im * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x := by
    rw [← realDirichletFESpace_inner_def, l2Projection_def,
      InnerProductSpace.toDual_symm_apply]
    exact l2RealFunctional_apply_of_integrableOn hmesh ℓ him_int χ
  have h1 := integrableOn_real_mul_fe hmesh hre_int χ
  have h2 := integrableOn_real_mul_fe hmesh him_int χ
  have h3 : IntegrableOn (fun x ↦
      ((l2Projection hmesh ℓ v).re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    (((l2Projection hmesh ℓ v).re.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact hmesh.isCompact_closure).mono_set
      subset_closure
  have h4 : IntegrableOn (fun x ↦
      ((l2Projection hmesh ℓ v).im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    (((l2Projection hmesh ℓ v).im.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact hmesh.isCompact_closure).mono_set
      subset_closure
  have hsplit_lhs : (fun x : Euc[d] ↦
      l2Projection hmesh ℓ v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) =
      fun x ↦
        Complex.ofRealCLM
            (((l2Projection hmesh ℓ v).re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
              (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) +
          Complex.I * Complex.ofRealCLM
            (((l2Projection hmesh ℓ v).im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
              (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) := by
    ext x; apply Complex.ext <;> simp
  have hsplit_rhs : (fun x : Euc[d] ↦
      v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) =
      fun x ↦
        Complex.ofRealCLM ((v x).re * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) +
          Complex.I * Complex.ofRealCLM
            ((v x).im * (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) := by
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
theorem l2Projection_spec_complex (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
    (ψ : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, l2Projection hmesh ℓ v x * starRingEnd ℂ (ψ x) =
      ∫ x in Ω, v x * starRingEnd ℂ (ψ x) := by
  have hlhs_re := integrableOn_complex_mul_fe hmesh
    (memLp_two_of_complexFE hmesh (l2Projection hmesh ℓ v)) ψ.re
  have hlhs_im := integrableOn_complex_mul_fe hmesh
    (memLp_two_of_complexFE hmesh (l2Projection hmesh ℓ v)) ψ.im
  have hrhs_re := integrableOn_complex_mul_fe hmesh hv ψ.re
  have hrhs_im := integrableOn_complex_mul_fe hmesh hv ψ.im
  have hsplit : ∀ w : Euc[d] → ℂ,
      (fun x : Euc[d] ↦ w x * starRingEnd ℂ (ψ x)) = fun x ↦
        w x * ((ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) -
          Complex.I * (w x * ((ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) :=
    fun w ↦ by
      ext x
      apply Complex.ext
      · simp
      · simp; ring
  rw [hsplit (l2Projection hmesh ℓ v), hsplit v,
    integral_sub hlhs_re (hlhs_im.const_mul Complex.I),
    integral_sub hrhs_re (hrhs_im.const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    l2Projection_spec hmesh ℓ hv ψ.re, l2Projection_spec hmesh ℓ hv ψ.im]

/-- Uniqueness of `l2Projection` in `ComplexDirichletFESpace hmesh ℓ`. -/
theorem l2Projection_unique (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
    {u : ComplexDirichletFESpace hmesh ℓ}
    (hu : ∀ χ : RealDirichletFESpace hmesh ℓ,
      ∫ x in Ω, u x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) =
        ∫ x in Ω, v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) :
    u = l2Projection hmesh ℓ v := by
  have hdiff : ∀ χ : RealDirichletFESpace hmesh ℓ,
      ∫ x in Ω, (u - l2Projection hmesh ℓ v) x *
        ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) = 0 := fun χ ↦ by
    have h1 := integrableOn_complex_mul_fe hmesh (memLp_two_of_complexFE hmesh u) χ
    have h2 := integrableOn_complex_mul_fe hmesh
      (memLp_two_of_complexFE hmesh (l2Projection hmesh ℓ v)) χ
    have hpt : (fun x : Euc[d] ↦
        (u - l2Projection hmesh ℓ v) x *
          ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) = fun x ↦
        u x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) -
          l2Projection hmesh ℓ v x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) := by
      ext x; apply Complex.ext <;> simp <;> ring
    rw [hpt, integral_sub h1 h2, hu χ, l2Projection_spec hmesh ℓ hv χ, sub_self]
  set w := u - l2Projection hmesh ℓ v
  have hint_w : ∀ χ : RealDirichletFESpace hmesh ℓ,
      IntegrableOn (fun x ↦
        w x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) Ω volume := fun χ ↦
    integrableOn_complex_mul_fe hmesh (memLp_two_of_complexFE hmesh w) χ
  have hre0 : w.re = 0 := by
    have h0 : Complex.reCLM
        (∫ x in Ω, w x * ((w.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) = 0 := by
      simpa [Complex.reCLM_apply] using congrArg Complex.re (hdiff w.re)
    rw [← Complex.reCLM.integral_comp_comm (hint_w w.re)] at h0
    have hinner : ⟪w.re, w.re⟫_ℝ = 0 := by
      rw [realDirichletFESpace_inner_def]
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, ComplexDirichletFESpace.re_coe_apply] using h0
    exact inner_self_eq_zero.mp hinner
  have him0 : w.im = 0 := by
    have h0 : Complex.imCLM
        (∫ x in Ω, w x * ((w.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) = 0 := by
      simpa [Complex.imCLM_apply] using congrArg Complex.im (hdiff w.im)
    rw [← Complex.imCLM.integral_comp_comm (hint_w w.im)] at h0
    have hinner : ⟪w.im, w.im⟫_ℝ = 0 := by
      rw [realDirichletFESpace_inner_def]
      simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, ComplexDirichletFESpace.im_coe_apply] using h0
    exact inner_self_eq_zero.mp hinner
  have hw0 : u - l2Projection hmesh ℓ v = 0 := ComplexDirichletFESpace.ext hre0 him0
  exact sub_eq_zero.mp hw0

/-- If `v` is real-valued almost everywhere on `Ω`, then `l2Projection hmesh ℓ v` is real-valued.
-/
theorem l2Projection_isRealValued (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    {v : Euc[d] → ℂ} (hv : ∀ᵐ x ∂volume.restrict Ω, (v x).im = 0) :
    (l2Projection hmesh ℓ v).isRealValued := by
  rw [ComplexDirichletFESpace.isRealValued_iff_im_eq_zero, l2Projection_def]
  have hfunc0 : l2RealFunctional hmesh ℓ (fun x ↦ (v x).im) = 0 := by
    ext χ
    by_cases hf : IntegrableOn (fun x ↦ (v x).im) Ω volume
    · rw [l2RealFunctional_apply_of_integrableOn hmesh ℓ hf χ, LinearMap.zero_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with x hx
      simp [hx]
    · simp only [l2RealFunctional, dite_eq_right hf, LinearMap.zero_apply]
  rw [hfunc0, map_zero, map_zero]

end L2Projection

/-! ### 4. Discrete Laplacian -/

section DiscreteLaplacian

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

omit [NeZero d] in
private lemma integrableOn_inner_of_memLp {f g : Euc[d] → Euc[d]}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) Ω volume := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with x
  exact norm_inner_le_norm (f x) (g x)

private lemma integrableOn_w1pGrad_inner_feGrad
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {ℓ : ℕ}
    (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (χ : RealDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦
      ⟪TauCeti.W1p.gradient w x, (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ)
      Ω volume :=
  integrableOn_inner_of_memLp (Lp.memLp (TauCeti.W1p.gradient w))
    (FiniteElement.memLp_piecewiseGrad hmesh
      (FiniteElement.ConformingFE.toSubmoduleLM (χ : FiniteElement.ConformingScalarFE hmesh ℓ)))

/-- Dirichlet form linear functional `χ ↦ ∫_Ω ⟪∇w(x), ∇χ(x)⟫ dx` on `RealDirichletFESpace`. -/
def dirichletFormFunctional (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : RealDirichletFESpace hmesh ℓ →ₗ[ℝ] ℝ where
  toFun χ := ∫ x in Ω,
    ⟪TauCeti.W1p.gradient w x, (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ
  map_add' χ₁ χ₂ := by
    have hpt : ∀ x : Euc[d],
        ⟪TauCeti.W1p.gradient w x,
            ((χ₁ + χ₂ : RealDirichletFESpace hmesh ℓ) :
              FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ =
          ⟪TauCeti.W1p.gradient w x, (χ₁ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ +
            ⟪TauCeti.W1p.gradient w x, (χ₂ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ :=
      fun x ↦ by
        have hg : ((χ₁ + χ₂ : RealDirichletFESpace hmesh ℓ) :
              FiniteElement.ConformingScalarFE hmesh ℓ).grad x =
            (χ₁ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x +
              (χ₂ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x :=
          congrFun (FiniteElement.ConformingFE.gradLM.map_add _ _) x
        rw [hg, inner_add_right]
    simp_rw [hpt]
    exact integral_add (integrableOn_w1pGrad_inner_feGrad hmesh w χ₁)
      (integrableOn_w1pGrad_inner_feGrad hmesh w χ₂)
  map_smul' c χ := by
    simp only [RingHom.id_apply]
    have hpt : ∀ x : Euc[d],
        ⟪TauCeti.W1p.gradient w x,
            ((c • χ : RealDirichletFESpace hmesh ℓ) :
              FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ =
          c * ⟪TauCeti.W1p.gradient w x,
            (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ := fun x ↦ by
      have hg : ((c • χ : RealDirichletFESpace hmesh ℓ) :
            FiniteElement.ConformingScalarFE hmesh ℓ).grad x =
          c • (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x :=
        congrFun (FiniteElement.ConformingFE.gradLM.map_smul c _) x
      rw [hg, real_inner_smul_right]
    simp_rw [hpt]
    exact integral_const_mul c _

/-- Discrete negative Laplacian `-Δ_h : H^1_0(Ω) × H^1_0(Ω) → 𝒱_h(𝒯_h; ℂ)` (`\eqref{DLapl}`),
constructed via Riesz representation of the Dirichlet form on `RealDirichletFESpace hmesh ℓ`. -/
def negDiscreteLaplacian (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : ComplexDirichletFESpace hmesh ℓ where
  re := (InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
    (dirichletFormFunctional hmesh ℓ v_re).toContinuousLinearMap
  im := (InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
    (dirichletFormFunctional hmesh ℓ v_im).toContinuousLinearMap

theorem negDiscreteLaplacian_def (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
    negDiscreteLaplacian hmesh ℓ v_re v_im =
      ⟨(InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
          (dirichletFormFunctional hmesh ℓ v_re).toContinuousLinearMap,
        (InnerProductSpace.toDual ℝ (RealDirichletFESpace hmesh ℓ)).symm
          (dirichletFormFunctional hmesh ℓ v_im).toContinuousLinearMap⟩ := rfl

/-- Specialization of `negDiscreteLaplacian` to finite element functions
`u ∈ ComplexDirichletFESpace hmesh ℓ`. -/
def negDiscreteLaplacian_of_fe (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (u : ComplexDirichletFESpace hmesh ℓ) : ComplexDirichletFESpace hmesh ℓ :=
  negDiscreteLaplacian hmesh ℓ
    (FiniteElement.scalarFEToW1p hmesh (u.re : FiniteElement.ConformingScalarFE hmesh ℓ))
    (FiniteElement.scalarFEToW1p hmesh (u.im : FiniteElement.ConformingScalarFE hmesh ℓ))

theorem negDiscreteLaplacian_of_fe_def (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (u : ComplexDirichletFESpace hmesh ℓ) :
    negDiscreteLaplacian_of_fe hmesh ℓ u =
      negDiscreteLaplacian hmesh ℓ
        (FiniteElement.scalarFEToW1p hmesh (u.re : FiniteElement.ConformingScalarFE hmesh ℓ))
        (FiniteElement.scalarFEToW1p hmesh (u.im : FiniteElement.ConformingScalarFE hmesh ℓ)) := rfl

/-- Variational defining property `\eqref{DLapl}` of `negDiscreteLaplacian`:
`∫_Ω (-Δ_h v)(x) χ(x) dx = ∫_Ω ⟪∇v_re(x), ∇χ(x)⟫ dx + i ∫_Ω ⟪∇v_im(x), ∇χ(x)⟫ dx`
for all `χ ∈ 𝒱_h(𝒯_h; ℝ)`. -/
theorem negDiscreteLaplacian_spec (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (χ : RealDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, negDiscreteLaplacian hmesh ℓ v_re v_im x *
        ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) =
      ((∫ x in Ω,
        ⟪TauCeti.W1p.gradient v_re x,
          (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((∫ x in Ω,
        ⟪TauCeti.W1p.gradient v_im x,
          (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) := by
  have hre : ∫ x in Ω,
      ((negDiscreteLaplacian hmesh ℓ v_re v_im).re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x =
      ∫ x in Ω,
        ⟪TauCeti.W1p.gradient v_re x,
          (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ := by
    rw [← realDirichletFESpace_inner_def, negDiscreteLaplacian_def,
      InnerProductSpace.toDual_symm_apply]
    rfl
  have him : ∫ x in Ω,
      ((negDiscreteLaplacian hmesh ℓ v_re v_im).im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x =
      ∫ x in Ω,
        ⟪TauCeti.W1p.gradient v_im x,
          (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ := by
    rw [← realDirichletFESpace_inner_def, negDiscreteLaplacian_def,
      InnerProductSpace.toDual_symm_apply]
    rfl
  have h3 : IntegrableOn (fun x ↦
      ((negDiscreteLaplacian hmesh ℓ v_re v_im).re : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    (((negDiscreteLaplacian hmesh ℓ v_re v_im).re.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact hmesh.isCompact_closure).mono_set
      subset_closure
  have h4 : IntegrableOn (fun x ↦
      ((negDiscreteLaplacian hmesh ℓ v_re v_im).im : FiniteElement.ConformingScalarFE hmesh ℓ) x *
        (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) Ω volume :=
    (((negDiscreteLaplacian hmesh ℓ v_re v_im).im.1.continuousOn_closure.mul
      χ.1.continuousOn_closure).integrableOn_compact hmesh.isCompact_closure).mono_set
      subset_closure
  have hsplit : (fun x : Euc[d] ↦
      negDiscreteLaplacian hmesh ℓ v_re v_im x *
          ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) =
      fun x ↦
        Complex.ofRealCLM
            (((negDiscreteLaplacian hmesh ℓ v_re v_im).re :
              FiniteElement.ConformingScalarFE hmesh ℓ) x *
              (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) +
          Complex.I * Complex.ofRealCLM
            (((negDiscreteLaplacian hmesh ℓ v_re v_im).im :
              FiniteElement.ConformingScalarFE hmesh ℓ) x *
              (χ : FiniteElement.ConformingScalarFE hmesh ℓ) x) := by
    ext x; apply Complex.ext <;> simp
  rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp h3)
      ((Complex.ofRealCLM.integrable_comp h4).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm h3,
    Complex.ofRealCLM.integral_comp_comm h4]
  simp only [Complex.ofRealCLM_apply, hre, him]

/-- Sesquilinear complex test-function identity for `negDiscreteLaplacian`. -/
theorem negDiscreteLaplacian_spec_complex
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (ψ : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, negDiscreteLaplacian hmesh ℓ v_re v_im x * starRingEnd ℂ (ψ x) =
      (((∫ x in Ω, ⟪TauCeti.W1p.gradient v_re x,
          (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) +
        ∫ x in Ω, ⟪TauCeti.W1p.gradient v_im x,
          (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * (((∫ x in Ω, ⟪TauCeti.W1p.gradient v_im x,
          (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) -
        ∫ x in Ω, ⟪TauCeti.W1p.gradient v_re x,
          (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) := by
  have hlhs_re := integrableOn_complex_mul_fe hmesh
    (memLp_two_of_complexFE hmesh (negDiscreteLaplacian hmesh ℓ v_re v_im)) ψ.re
  have hlhs_im := integrableOn_complex_mul_fe hmesh
    (memLp_two_of_complexFE hmesh (negDiscreteLaplacian hmesh ℓ v_re v_im)) ψ.im
  have hsplit : (fun x : Euc[d] ↦
      negDiscreteLaplacian hmesh ℓ v_re v_im x * starRingEnd ℂ (ψ x)) = fun x ↦
        negDiscreteLaplacian hmesh ℓ v_re v_im x *
            ((ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) -
          Complex.I * (negDiscreteLaplacian hmesh ℓ v_re v_im x *
            ((ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) := by
    ext x
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsplit, integral_sub hlhs_re (hlhs_im.const_mul Complex.I), integral_const_mul,
    negDiscreteLaplacian_spec hmesh ℓ v_re v_im ψ.re,
    negDiscreteLaplacian_spec hmesh ℓ v_re v_im ψ.im]
  apply Complex.ext
  · simp
  · simp

/-- Sesquilinear discrete Dirichlet identity on `ComplexDirichletFESpace hmesh ℓ`:
`∫_Ω (-Δ_h u)(x) \overline{ψ(x)} dx = ∫_Ω ⟪∇_h ψ(x), ∇_h u(x)⟫_ℂ dx`. -/
theorem negDiscreteLaplacian_of_fe_spec_complex
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (u ψ : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, negDiscreteLaplacian_of_fe hmesh ℓ u x * starRingEnd ℂ (ψ x) =
      ∫ x in Ω, ⟪ψ.gradFE x, u.gradFE x⟫_ℂ := by
  rw [negDiscreteLaplacian_of_fe_def, negDiscreteLaplacian_spec_complex]
  have hgr : ∀ (a b : RealDirichletFESpace hmesh ℓ),
      ∫ x in Ω,
        ⟪TauCeti.W1p.gradient
            (FiniteElement.scalarFEToW1p hmesh (a : FiniteElement.ConformingScalarFE hmesh ℓ)) x,
          (b : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ =
      ∫ x in Ω,
        ⟪(a : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
          (b : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ := fun a b ↦ by
    refine integral_congr_ae ?_
    filter_upwards [FiniteElement.gradient_scalarFEToW1p_ae hmesh
      (a : FiniteElement.ConformingScalarFE hmesh ℓ)] with x hx
    rw [hx]
  rw [hgr u.re ψ.re, hgr u.im ψ.im, hgr u.im ψ.re, hgr u.re ψ.im]
  have hint : ∀ (a b : RealDirichletFESpace hmesh ℓ),
      IntegrableOn (fun x ↦
        ⟪(a : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
          (b : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) Ω volume := fun a b ↦
    integrableOn_inner_of_memLp
      (FiniteElement.memLp_piecewiseGrad hmesh
        (FiniteElement.ConformingFE.toSubmoduleLM
          (a : FiniteElement.ConformingScalarFE hmesh ℓ)))
      (FiniteElement.memLp_piecewiseGrad hmesh
        (FiniteElement.ConformingFE.toSubmoduleLM
          (b : FiniteElement.ConformingScalarFE hmesh ℓ)))
  have h12 : Integrable (fun x ↦
      ⟪(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ +
      ⟪(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) (volume.restrict Ω) :=
    (hint u.re ψ.re).add (hint u.im ψ.im)
  have h34 : Integrable (fun x ↦
      ⟪(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ -
      ⟪(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) (volume.restrict Ω) :=
    (hint u.im ψ.re).sub (hint u.re ψ.im)
  have hpt : (fun x : Euc[d] ↦ ⟪ψ.gradFE x, u.gradFE x⟫_ℂ) = fun x ↦
      Complex.ofRealCLM
          (⟪(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ +
            ⟪(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) +
        Complex.I * Complex.ofRealCLM
          (⟪(u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (ψ.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ -
            ⟪(u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (ψ.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) :=
    funext fun x ↦ ComplexDirichletFESpace.inner_gradFE_eq_re_im ψ u x
  rw [hpt, integral_add (Complex.ofRealCLM.integrable_comp h12)
      ((Complex.ofRealCLM.integrable_comp h34).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm h12,
    Complex.ofRealCLM.integral_comp_comm h34,
    integral_add (hint u.re ψ.re) (hint u.im ψ.im),
    integral_sub (hint u.im ψ.re) (hint u.re ψ.im)]
  simp only [Complex.ofRealCLM_apply]

/-- Diagonal evaluation `∫_Ω (-Δ_h u)(x) \overline{u(x)} dx = ‖∇_h u‖_{L^2(Ω)}^2`. -/
theorem negDiscreteLaplacian_of_fe_self
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (u : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, negDiscreteLaplacian_of_fe hmesh ℓ u x * starRingEnd ℂ (u x) =
      (u.gradNormSq : ℂ) := by
  rw [negDiscreteLaplacian_of_fe_spec_complex, ComplexDirichletFESpace.gradNormSq_def]
  have hpt : (fun x : Euc[d] ↦ ⟪u.gradFE x, u.gradFE x⟫_ℂ) =
      fun x ↦ Complex.ofRealCLM (‖u.gradFE x‖ ^ 2) := by
    ext x
    apply Complex.ext <;> simp
  rw [hpt, Complex.ofRealCLM.integral_comp_comm
    (ComplexDirichletFESpace.integrableOn_norm_gradFE_sq u)]
  rfl

/-- Uniqueness of `negDiscreteLaplacian` in `ComplexDirichletFESpace hmesh ℓ`. -/
theorem negDiscreteLaplacian_unique (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (v_re v_im : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {u : ComplexDirichletFESpace hmesh ℓ}
    (hu : ∀ χ : RealDirichletFESpace hmesh ℓ,
      ∫ x in Ω, u x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) =
        ((∫ x in Ω,
          ⟪TauCeti.W1p.gradient v_re x,
            (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((∫ x in Ω,
          ⟪TauCeti.W1p.gradient v_im x,
            (χ : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ : ℝ) : ℂ)) :
    u = negDiscreteLaplacian hmesh ℓ v_re v_im := by
  refine sub_eq_zero.mp (eq_zero_of_integral_mul_real_eq_zero hmesh fun χ ↦ ?_)
  have h1 := integrableOn_complex_mul_fe hmesh (memLp_two_of_complexFE hmesh u) χ
  have h2 := integrableOn_complex_mul_fe hmesh
    (memLp_two_of_complexFE hmesh (negDiscreteLaplacian hmesh ℓ v_re v_im)) χ
  have hpt : (fun x : Euc[d] ↦
      (u - negDiscreteLaplacian hmesh ℓ v_re v_im) x *
        ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ)) = fun x ↦
      u x * ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) -
        negDiscreteLaplacian hmesh ℓ v_re v_im x *
          ((χ : FiniteElement.ConformingScalarFE hmesh ℓ) x : ℂ) := by
    ext x; apply Complex.ext <;> simp <;> ring
  rw [hpt, integral_sub h1 h2, hu χ, negDiscreteLaplacian_spec hmesh ℓ v_re v_im χ, sub_self]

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
both `RealDirichletFESpace hmesh 2` and `ComplexDirichletFESpace hmesh 2` are nontrivial. -/
theorem exists_nonempty_realDirichletFESpace_1d :
    ∃ (Ω : Set Euc[1]) (mesh : Finset MeshSimplex[1]) (σ Q : ℝ)
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q),
      Nontrivial (RealDirichletFESpace hmesh 2) ∧
        Nontrivial (ComplexDirichletFESpace hmesh 2) := by
  let T : MeshSimplex[1] := FiniteElement.refSimplex 1
  let Ω : Set Euc[1] := interior T.closedInterior
  let mesh : Finset MeshSimplex[1] := {T}
  let σ : ℝ := Metric.diam T.closedInterior / FiniteElement.simplexInradius T
  let Q : ℝ := 1
  let hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q :=
    FiniteElement.isConformingMesh_singleton T
  let b : Euc[1] → ℝ := fun x ↦ (x.ofLp 0) * (1 - x.ofLp 0)
  have hb_cont : Continuous b :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous).mul
      (continuous_const.sub (EuclideanSpace.proj (0 : Fin 1)).continuous)
  let q_sub : FiniteElement.lagrangeSimplexSubmodule Ω mesh 2 :=
    ⟨b, hb_cont.continuousOn, fun _ _ ↦ ⟨b, quadraticBubble1D_mem_polyFunSubmodule, eqOn_refl _ _⟩⟩
  let χ₀ : FiniteElement.ConformingScalarFE hmesh 2 :=
    FiniteElement.toConformingScalarFE hmesh q_sub
  have hχ₀_mem : χ₀ ∈ realDirichletFESubmodule hmesh 2 := by
    intro x hx
    have hfr : frontier Ω = frontier T.closedInterior := by
      simp only [Ω, frontier, FiniteElement.closure_interior_closedInterior, interior_interior,
        (FiniteElement.isClosed_closedInterior T).closure_eq]
    rw [hfr, FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace T, mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    have hxb : x ∈ closure Ω := by
      rw [FiniteElement.closure_interior_closedInterior]
      exact hxi.1
    rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh q_sub hxb]
    have hsum_w :
        FiniteElement.barycentricCoord T 0 x + FiniteElement.barycentricCoord T 1 x = 1 := by
      have hs := FiniteElement.sum_barycentricCoord T x
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hx_comb : x =
        FiniteElement.barycentricCoord T 0 x • T.points 0 +
          FiniteElement.barycentricCoord T 1 x • T.points 1 := by
      have hc := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        ((FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x), Fin.sum_univ_two] at hc
      simp only [FiniteElement.simplexAffineBasis_apply, ← FiniteElement.barycentricCoord_def]
        at hc
      exact hc.symm
    fin_cases i
    · have hw0 : FiniteElement.barycentricCoord T 0 x = 0 := hxi.2
      have hw1 : FiniteElement.barycentricCoord T 1 x = 1 := by linarith
      have hx1 : x = EuclideanSpace.single (0 : Fin 1) 1 := by
        rw [hx_comb, hw0, hw1, zero_smul, one_smul, zero_add]
        exact FiniteElement.refSimplex_points_succ 1 0
      dsimp only [q_sub, b]
      rw [hx1]
      simp
    · have hw1 : FiniteElement.barycentricCoord T 1 x = 0 := hxi.2
      have hw0 : FiniteElement.barycentricCoord T 0 x = 1 := by linarith
      have hx0 : x = 0 := by
        rw [hx_comb, hw0, hw1, one_smul, zero_smul, add_zero]
        exact FiniteElement.refSimplex_points_zero 1
      dsimp only [q_sub, b]
      rw [hx0]
      simp
  let u₀ : RealDirichletFESpace hmesh 2 := ⟨χ₀, hχ₀_mem⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    let x₀ : Euc[1] := FiniteElement.simplexIncenter T
    have hx₀_mem : x₀ ∈ closure Ω := by
      rw [FiniteElement.closure_interior_closedInterior]
      exact FiniteElement.simplexIncenter_mem_closedInterior T
    have hval0 : χ₀ x₀ = 0 := congrArg (fun u : RealDirichletFESpace hmesh 2 ↦
      (u : FiniteElement.ConformingScalarFE hmesh 2) x₀) h0
    rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh q_sub hx₀_mem] at hval0
    have hw0_pos : 0 < FiniteElement.barycentricCoord T 0 x₀ := by
      rw [FiniteElement.barycentricCoord_apply_simplexIncenter]
      exact mul_pos (FiniteElement.simplexInradius_pos T)
        (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T 0))
    have hw1_pos : 0 < FiniteElement.barycentricCoord T 1 x₀ := by
      rw [FiniteElement.barycentricCoord_apply_simplexIncenter]
      exact mul_pos (FiniteElement.simplexInradius_pos T)
        (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T 1))
    have hsum_w :
        FiniteElement.barycentricCoord T 0 x₀ + FiniteElement.barycentricCoord T 1 x₀ = 1 := by
      have hs := FiniteElement.sum_barycentricCoord T x₀
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hx₀_comb : x₀ =
        FiniteElement.barycentricCoord T 0 x₀ • T.points 0 +
          FiniteElement.barycentricCoord T 1 x₀ • T.points 1 := by
      have hc := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x₀
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        ((FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x₀), Fin.sum_univ_two] at hc
      simp only [FiniteElement.simplexAffineBasis_apply, ← FiniteElement.barycentricCoord_def]
        at hc
      exact hc.symm
    have hx₀_eq :
        x₀ = FiniteElement.barycentricCoord T 1 x₀ • EuclideanSpace.single (0 : Fin 1) 1 := by
      have hp0 : T.points 0 = 0 := FiniteElement.refSimplex_points_zero 1
      have hp1 : T.points 1 = EuclideanSpace.single (0 : Fin 1) 1 :=
        FiniteElement.refSimplex_points_succ 1 0
      conv_lhs => rw [hx₀_comb, hp0, hp1]
      simp
    have hcoord : x₀.ofLp 0 = FiniteElement.barycentricCoord T 1 x₀ := by
      conv_lhs => rw [hx₀_eq]
      simp
    have h1sub : 1 - x₀.ofLp 0 = FiniteElement.barycentricCoord T 0 x₀ := by linarith
    have hpos : 0 < b x₀ := by
      dsimp only [b]
      rw [h1sub, hcoord]
      exact mul_pos hw1_pos hw0_pos
    exact hpos.ne' hval0
  refine ⟨Ω, mesh, σ, Q, hmesh, ⟨⟨u₀, 0, hu₀_ne⟩⟩, ?_⟩
  refine ⟨⟨ofRealFE hmesh 2 u₀, 0, fun h0 ↦ hu₀_ne ?_⟩⟩
  exact congrArg ComplexDirichletFESpace.re h0

end NonVacuity

end Papers.arxiv_2401_16835

end
