module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roxane Atchekzai, Xavier Claeys,
   "Accelerating non-local exchange in generalized optimized Schwarz methods", arXiv:2401.03073v1,
   https://arxiv.org/abs/2401.03073v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Helmholtz Boundary Value Problem, Finite Elements, and Domain Decomposition

Variational formulation of the time-harmonic scalar Helmholtz scattering problem with Robin
impedance boundary condition on a bounded domain $\Omega \subset \mathbb{R}^d$, conforming
$\mathbb{P}_k$-Lagrange finite element discretization, and non-overlapping substructuring into
multi-volume and multi-trace spaces.

## Main declarations

- `Papers.arxiv_2401_03073.h1KappaNormSq`, `Papers.arxiv_2401_03073.helmholtzForm`,
  `Papers.arxiv_2401_03073.helmholtzRhs`, `Papers.arxiv_2401_03073.IsDiscreteHelmholtzSol`.
- `Papers.arxiv_2401_03073.im_helmholtzForm_self`,
  `Papers.arxiv_2401_03073.im_helmholtzForm_self_nonpos`.
- `Papers.arxiv_2401_03073.ComplexLagrangeFE`,
  `Papers.arxiv_2401_03073.ComplexLagrangeFE.rePart`,
  `Papers.arxiv_2401_03073.ComplexLagrangeFE.imPart`,
  `Papers.arxiv_2401_03073.ComplexLagrangeFE.grad`.
- `Papers.arxiv_2401_03073.MultiVolumeSpace`, `Papers.arxiv_2401_03073.MultiTraceSpace`,
  `Papers.arxiv_2401_03073.multiTraceMap`, `Papers.arxiv_2401_03073.skeletonRestriction`,
  `Papers.arxiv_2401_03073.multiVolumeForm`, `Papers.arxiv_2401_03073.multiVolumeRhs`,
  `Papers.arxiv_2401_03073.conformingMultiVolumeSubspace`,
  `Papers.arxiv_2401_03073.isDiscreteHelmholtzSol_iff_multiVolume`.

## Source correspondence

- `draft.tex` (`arXiv:2401.03073v1`):
  - Section 1 (Eqs. (1)–(3)):
    `h1KappaNormSq`, `helmholtzForm`, `helmholtzRhs`, `IsDiscreteHelmholtzSol`,
    `im_helmholtzForm_self`, `im_helmholtzForm_self_nonpos`, `ComplexLagrangeFE`.
  - Section 2 (Eqs. (6)–(10)):
    `MultiVolumeSpace`, `MultiTraceSpace`, `multiTraceMap`, `skeletonRestriction`,
    `multiVolumeForm`, `multiVolumeRhs`, `conformingMultiVolumeSubspace`,
    `isDiscreteHelmholtzSol_iff_multiVolume`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03073

open MeasureTheory Set
open scoped ComplexConjugate

section VariationalFormulation

variable {d : ℕ}

/-- Squared wavenumber-weighted $H^1(\Omega)$ norm
$\|v\|_{H^1(\Omega)}^2 = \|\nabla v\|_{L^2(\Omega)}^2 + \kappa^2 \|v\|_{L^2(\Omega)}^2$. -/
noncomputable def h1KappaNormSq (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℂ) (gradV : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) : ℝ :=
  (∫ x in Ω, ∑ c : Fin d, Complex.normSq (gradV x c)) +
    κ ^ 2 * ∫ x in Ω, Complex.normSq (v x)

/-- Definitional expansion of `h1KappaNormSq`. -/
theorem h1KappaNormSq_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℂ) (gradV : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) :
    h1KappaNormSq Ω κ v gradV =
      (∫ x in Ω, ∑ c : Fin d, Complex.normSq (gradV x c)) +
        κ ^ 2 * ∫ x in Ω, Complex.normSq (v x) := rfl

/-- The $H^1_\kappa$ squared norm is nonnegative whenever $\kappa \in \mathbb{R}$. -/
theorem h1KappaNormSq_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℂ) (gradV : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) :
    0 ≤ h1KappaNormSq Ω κ v gradV := by
  rw [h1KappaNormSq_def]
  refine add_nonneg (integral_nonneg fun x ↦ Finset.sum_nonneg fun c _ ↦ Complex.normSq_nonneg _) ?_
  exact mul_nonneg (sq_nonneg κ) (integral_nonneg fun x ↦ Complex.normSq_nonneg _)

/-- Helmholtz Robin sesquilinear form on $\Omega$ with boundary surface measure $\sigma$:
$$a(u, v) = \int_\Omega (\nabla u \cdot \nabla \overline{v} - \kappa^2 u \overline{v})\,d\mathbf{x}
- i\kappa \int_{\partial\Omega} u \overline{v}\,d\sigma.$$ -/
noncomputable def helmholtzForm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℂ)
    (gradU gradV : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) : ℂ :=
  (∫ x in Ω, ((∑ c : Fin d, gradU x c * conj (gradV x c)) -
      (κ : ℂ) ^ 2 * u x * conj (v x))) -
    Complex.I * (κ : ℂ) * ∫ x in frontier Ω, u x * conj (v x) ∂σ

/-- Definitional expansion of `helmholtzForm`. -/
theorem helmholtzForm_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℂ)
    (gradU gradV : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) :
    helmholtzForm Ω σ κ u v gradU gradV =
      (∫ x in Ω, ((∑ c : Fin d, gradU x c * conj (gradV x c)) -
          (κ : ℂ) ^ 2 * u x * conj (v x))) -
        Complex.I * (κ : ℂ) * ∫ x in frontier Ω, u x * conj (v x) ∂σ := rfl

/-- Boundary Robin source antilinear functional
$\ell(v) = \int_{\partial\Omega} f \overline{v}\,d\sigma$. -/
noncomputable def helmholtzRhs (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (f v : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  ∫ x in frontier Ω, f x * conj (v x) ∂σ

/-- Definitional expansion of `helmholtzRhs`. -/
theorem helmholtzRhs_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (f v : EuclideanSpace ℝ (Fin d) → ℂ) :
    helmholtzRhs Ω σ f v = ∫ x in frontier Ω, f x * conj (v x) ∂σ := rfl

/-- Imaginary part of the diagonal Helmholtz sesquilinear evaluation $a(u, u)$:
$\mathrm{Im}\,a(u, u) = -\kappa \int_{\partial\Omega} |u|^2\,d\sigma$. -/
theorem im_helmholtzForm_self (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (gradU : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) :
    (helmholtzForm Ω σ κ u u gradU gradU).im =
      -κ * ∫ x in frontier Ω, Complex.normSq (u x) ∂σ := by
  have hvol_real : ∀ x : EuclideanSpace ℝ (Fin d),
      (((∑ c : Fin d, gradU x c * conj (gradU x c)) -
        (κ : ℂ) ^ 2 * u x * conj (u x))).im = 0 := fun x ↦ by
    have hsum : (∑ c : Fin d, gradU x c * conj (gradU x c)) =
        ((∑ c : Fin d, Complex.normSq (gradU x c) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun c _ ↦ Complex.mul_conj _
    have hmass : (κ : ℂ) ^ 2 * u x * conj (u x) =
        ((κ ^ 2 * Complex.normSq (u x) : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hsum, hmass, ← Complex.ofReal_sub, Complex.ofReal_im]
  have hvol_int : (∫ x in Ω, ((∑ c : Fin d, gradU x c * conj (gradU x c)) -
      (κ : ℂ) ^ 2 * u x * conj (u x))).im = 0 := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (∑ c : Fin d, Complex.normSq (gradU x c)) - κ ^ 2 * Complex.normSq (u x)
    have hcongr : (fun x ↦ ((∑ c : Fin d, gradU x c * conj (gradU x c)) -
        (κ : ℂ) ^ 2 * u x * conj (u x))) = fun x ↦ (g x : ℂ) := by
      ext x
      have h1 : (∑ c : Fin d, gradU x c * conj (gradU x c)) =
          ((∑ c : Fin d, Complex.normSq (gradU x c) : ℝ) : ℂ) := by
        push_cast; exact Finset.sum_congr rfl fun c _ ↦ Complex.mul_conj _
      have h2 : (κ : ℂ) ^ 2 * u x * conj (u x) = ((κ ^ 2 * Complex.normSq (u x) : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_pow]
      simp only [g, h1, h2, Complex.ofReal_sub]
    have hint : (∫ x in Ω, (g x : ℂ)) = ((∫ x in Ω, g x : ℝ) : ℂ) := integral_ofReal
    rw [hcongr, hint, Complex.ofReal_im]
  have hbnd_int : (∫ x in frontier Ω, u x * conj (u x) ∂σ) =
      ((∫ x in frontier Ω, Complex.normSq (u x) ∂σ : ℝ) : ℂ) := by
    let gb : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Complex.normSq (u x)
    have hcongr : (fun x ↦ u x * conj (u x)) = fun x ↦ (gb x : ℂ) := by
      ext x; exact Complex.mul_conj _
    rw [hcongr]
    exact integral_ofReal
  rw [helmholtzForm_def, Complex.sub_im, hvol_int, zero_sub, hbnd_int]
  have hIk : (Complex.I * (κ : ℂ) * ((∫ x in frontier Ω, Complex.normSq (u x) ∂σ : ℝ) : ℂ)).im =
      κ * ∫ x in frontier Ω, Complex.normSq (u x) ∂σ := by
    simp [mul_assoc]
  rw [hIk]; ring

/-- Dissipativity of the Robin Helmholtz form for $\kappa \ge 0$: $\mathrm{Im}\,a(u, u) \le 0$. -/
theorem im_helmholtzForm_self_nonpos (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) {κ : ℝ} (hκ : 0 ≤ κ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (gradU : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) :
    (helmholtzForm Ω σ κ u u gradU gradU).im ≤ 0 := by
  rw [im_helmholtzForm_self]
  have hint : 0 ≤ ∫ x in frontier Ω, Complex.normSq (u x) ∂σ :=
    integral_nonneg fun x ↦ Complex.normSq_nonneg _
  nlinarith

end VariationalFormulation

section ComplexLagrangeSpace

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ₀ Q : ℝ}

/-- Complex-valued degree-$k$ conforming Lagrange finite element space $V_h(\Omega)$ on a
conforming simplicial triangulation `mesh` of $\Omega \subset \mathbb{R}^d$, represented by its
real and imaginary `FiniteElement.ConformingScalarFE` components. -/
abbrev ComplexLagrangeFE (hmesh : FiniteElement.IsConformingMesh Ω mesh σ₀ Q) (k : ℕ) :=
  FiniteElement.ConformingScalarFE hmesh k × FiniteElement.ConformingScalarFE hmesh k

/-- Real part of a complex-valued conforming Lagrange finite element function. -/
def ComplexLagrangeFE.rePart {hmesh : FiniteElement.IsConformingMesh Ω mesh σ₀ Q}
    {k : ℕ} (u : ComplexLagrangeFE hmesh k) : FiniteElement.ConformingScalarFE hmesh k :=
  u.1

/-- Imaginary part of a complex-valued conforming Lagrange finite element function. -/
def ComplexLagrangeFE.imPart {hmesh : FiniteElement.IsConformingMesh Ω mesh σ₀ Q}
    {k : ℕ} (u : ComplexLagrangeFE hmesh k) : FiniteElement.ConformingScalarFE hmesh k :=
  u.2

/-- Pointwise evaluation $u_h(x) = \mathrm{Re}\,u_h(x) + i\,\mathrm{Im}\,u_h(x)$ of a
complex-valued Lagrange finite element function. -/
noncomputable def ComplexLagrangeFE.eval {hmesh : FiniteElement.IsConformingMesh Ω mesh σ₀ Q}
    {k : ℕ} (u : ComplexLagrangeFE hmesh k) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (u.rePart x : ℂ) + Complex.I * (u.imPart x : ℂ)

/-- Piecewise complex gradient $\nabla u_h = \nabla(\mathrm{Re}\,u_h) + i\,\nabla(\mathrm{Im}\,u_h)$
of a complex-valued Lagrange finite element function $u_h \in V_h(\Omega)$. -/
noncomputable def ComplexLagrangeFE.grad {hmesh : FiniteElement.IsConformingMesh Ω mesh σ₀ Q}
    {k : ℕ} (u : ComplexLagrangeFE hmesh k) (x : EuclideanSpace ℝ (Fin d)) (c : Fin d) : ℂ :=
  (u.rePart.grad x).ofLp c + Complex.I * (u.imPart.grad x).ofLp c

/-- Discrete variational Helmholtz problem: $u_h \in V_h(\Omega)$ satisfies
$a(u_h, v_h) = \ell(v_h)$ for all $v_h \in V_h(\Omega)$. -/
def IsDiscreteHelmholtzSol {hmesh : FiniteElement.IsConformingMesh Ω mesh σ₀ Q} {k : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (u : ComplexLagrangeFE hmesh k) : Prop :=
  ∀ v : ComplexLagrangeFE hmesh k,
    helmholtzForm Ω σ κ u.eval v.eval u.grad v.grad = helmholtzRhs Ω σ f v.eval

end ComplexLagrangeSpace

section Substructuring

/-- Multi-volume discrete space
$\mathbb{V}_h(\Omega) = V_h(\Omega_1) \times \dots \times V_h(\Omega_J)$
of subdomain-local finite element tuples. -/
abbrev MultiVolumeSpace (J : ℕ) (VVol : Fin J → Type*) :=
  ∀ j : Fin J, VVol j

/-- Multi-trace discrete space
$\mathbb{V}_h(\Sigma) = V_h(\Gamma_1) \times \dots \times V_h(\Gamma_J)$
of subdomain boundary trace tuples. -/
abbrev MultiTraceSpace (J : ℕ) (VTr : Fin J → Type*) :=
  ∀ j : Fin J, VTr j

/-- Subdomain-wise trace operator $B : \mathbb{V}_h(\Omega) \to \mathbb{V}_h(\Sigma)$,
$B(\mathbf{v}) = (B_1 v_1, \dots, B_J v_J)$. -/
def multiTraceMap {J : ℕ} {VVol VTr : Fin J → Type*}
    [∀ j, AddCommGroup (VVol j)] [∀ j, Module ℂ (VVol j)]
    [∀ j, AddCommGroup (VTr j)] [∀ j, Module ℂ (VTr j)]
    (B_loc : ∀ j : Fin J, VVol j →ₗ[ℂ] VTr j) :
    MultiVolumeSpace J VVol →ₗ[ℂ] MultiTraceSpace J VTr where
  toFun v j := B_loc j (v j)
  map_add' u v := by ext j; exact map_add (B_loc j) (u j) (v j)
  map_smul' c v := by ext j; exact map_smul (B_loc j) c (v j)

/-- Evaluation of `multiTraceMap` on subdomain $j$. -/
@[simp, grind =] theorem multiTraceMap_apply {J : ℕ} {VVol VTr : Fin J → Type*}
    [∀ j, AddCommGroup (VVol j)] [∀ j, Module ℂ (VVol j)]
    [∀ j, AddCommGroup (VTr j)] [∀ j, Module ℂ (VTr j)]
    (B_loc : ∀ j : Fin J, VVol j →ₗ[ℂ] VTr j) (v : MultiVolumeSpace J VVol) (j : Fin J) :
    multiTraceMap B_loc v j = B_loc j (v j) := rfl

/-- Skeleton-to-local-boundary restriction operator $R : V_h(\Sigma) \to \mathbb{V}_h(\Sigma)$,
$R(v) = (R_1 v, \dots, R_J v)$. -/
def skeletonRestriction {J : ℕ} {VSkel : Type*} {VTr : Fin J → Type*}
    [AddCommGroup VSkel] [Module ℂ VSkel]
    [∀ j, AddCommGroup (VTr j)] [∀ j, Module ℂ (VTr j)]
    (R_loc : ∀ j : Fin J, VSkel →ₗ[ℂ] VTr j) :
    VSkel →ₗ[ℂ] MultiTraceSpace J VTr where
  toFun v j := R_loc j v
  map_add' u v := by ext j; exact map_add (R_loc j) u v
  map_smul' c v := by ext j; exact map_smul (R_loc j) c v

/-- Evaluation of `skeletonRestriction` on subdomain $j$. -/
@[simp, grind =] theorem skeletonRestriction_apply {J : ℕ} {VSkel : Type*} {VTr : Fin J → Type*}
    [AddCommGroup VSkel] [Module ℂ VSkel]
    [∀ j, AddCommGroup (VTr j)] [∀ j, Module ℂ (VTr j)]
    (R_loc : ∀ j : Fin J, VSkel →ₗ[ℂ] VTr j) (v : VSkel) (j : Fin J) :
    skeletonRestriction R_loc v j = R_loc j v := rfl

/-- Block-diagonal decomposed sesquilinear form
$\langle A(\mathbf{u}), \mathbf{v} \rangle = \sum_{j=1}^J a_j(u_j, v_j)$
on $\mathbb{V}_h(\Omega)$. -/
def multiVolumeForm {J : ℕ} {VVol : Fin J → Type*}
    (a_loc : ∀ j : Fin J, VVol j → VVol j → ℂ)
    (u v : MultiVolumeSpace J VVol) : ℂ :=
  ∑ j : Fin J, a_loc j (u j) (v j)

/-- Block-decomposed boundary load functional
$\langle \mathbf{l}, \mathbf{v} \rangle = \sum_{j=1}^J \ell_j(v_j)$
on $\mathbb{V}_h(\Omega)$. -/
def multiVolumeRhs {J : ℕ} {VVol : Fin J → Type*}
    (l_loc : ∀ j : Fin J, VVol j → ℂ)
    (v : MultiVolumeSpace J VVol) : ℂ :=
  ∑ j : Fin J, l_loc j (v j)

/-- Conforming global multi-volume subspace
$\mathbb{X}_h(\Omega) = \{(v|_{\Omega_1}, \dots, v|_{\Omega_J}) : v \in V_h(\Omega)\}
\subset \mathbb{V}_h(\Omega)$. -/
def conformingMultiVolumeSubspace {J : ℕ} {VGlob : Type*} {VVol : Fin J → Type*}
    [AddCommGroup VGlob] [Module ℂ VGlob]
    [∀ j, AddCommGroup (VVol j)] [∀ j, Module ℂ (VVol j)]
    (rest_loc : ∀ j : Fin J, VGlob →ₗ[ℂ] VVol j) :
    Submodule ℂ (MultiVolumeSpace J VVol) :=
  LinearMap.range (skeletonRestriction rest_loc)

/-- Equivalence between the global discrete Helmholtz variational formulation and the
substructured variational formulation on $\mathbb{X}_h(\Omega)$ when the global form and load
decompose additively across the non-overlapping subdomains $\Omega_1, \dots, \Omega_J$. -/
theorem isDiscreteHelmholtzSol_iff_multiVolume {J : ℕ} {VGlob : Type*} {VVol : Fin J → Type*}
    [AddCommGroup VGlob] [Module ℂ VGlob]
    [∀ j, AddCommGroup (VVol j)] [∀ j, Module ℂ (VVol j)]
    (rest_loc : ∀ j : Fin J, VGlob →ₗ[ℂ] VVol j)
    (a_glob : VGlob → VGlob → ℂ) (l_glob : VGlob → ℂ)
    (a_loc : ∀ j : Fin J, VVol j → VVol j → ℂ) (l_loc : ∀ j : Fin J, VVol j → ℂ)
    (ha_decomp : ∀ u v : VGlob,
      a_glob u v = multiVolumeForm a_loc (skeletonRestriction rest_loc u)
        (skeletonRestriction rest_loc v))
    (hl_decomp : ∀ v : VGlob,
      l_glob v = multiVolumeRhs l_loc (skeletonRestriction rest_loc v))
    (u : VGlob) :
    (∀ v : VGlob, a_glob u v = l_glob v) ↔
      (skeletonRestriction rest_loc u ∈ conformingMultiVolumeSubspace rest_loc ∧
        ∀ bv ∈ conformingMultiVolumeSubspace rest_loc,
          multiVolumeForm a_loc (skeletonRestriction rest_loc u) bv =
            multiVolumeRhs l_loc bv) := by
  refine ⟨fun h ↦ ⟨⟨u, rfl⟩, ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [← ha_decomp u v, ← hl_decomp v, h v]
  · rw [ha_decomp u v, hl_decomp v]
    exact h (skeletonRestriction rest_loc v) ⟨v, rfl⟩

end Substructuring

end Papers.arxiv_2401_03073
