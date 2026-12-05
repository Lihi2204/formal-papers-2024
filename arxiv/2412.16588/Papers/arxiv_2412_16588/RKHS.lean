module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bochner.PolyaCriterion
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.Approximation.GaussianRBF
public import Papers.arxiv_2412_16588.Defs

import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Section 3.1: Reproducing Kernel Hilbert Spaces

Formalizes the Section 3.1 reproducing kernel Hilbert space (RKHS) foundations from
`main_122024.tex` (`arXiv:2412.16588`) under standard Lean axioms:

1. **Definition bridge**: equivalence between the three-axiom predicate `IsPaperRKHS` and
   Mathlib's `RKHS ℝ H X ℝ` typeclass (`paperRKHS_of_rkhs`, `rkhs_of_paperRKHS`,
   `kernel_rkhs_of_paperRKHS`).
2. **Proposition 1**: uniqueness, symmetry, positive semidefiniteness (both
   `Matrix.PosSemidef` and finite quadratic forms), and reproducing kernel inner products
   (`prop1_unique`, `prop1_symm`, `prop1_posSemidef`, `prop1_quadForm_nonneg`,
   `prop1_inner_kerFun`).
3. **Kernel examples**: positive semidefiniteness of the constant, linear inner-product,
   polynomial (`RKHS.posSemidef_polyKernel`), Laplace, and Gaussian radial kernels, together with
   subset restriction, and exact analysis of Section 3.1 Examples (6) and (7) (erratum disproofs
   and sharp repairs reusing `TauCeti.tentKernel` / `TauCeti.isPositiveDefiniteSub_tentKernel`).
4. **Theorem 1 (`\label{thm1}`, Moore--Aronszajn and converse)**: construction of an RKHS
   admitting a symmetric positive semidefinite kernel, isometric uniqueness of the RKHS, and
   construction of the unique reproducing kernel from pointwise bounded evaluations.
5. **Theorem 4 (`\label{thm4}`, kernel trick)**: Hilbert-space feature realization of positive
   semidefinite kernels on arbitrary sets/domains/manifolds, with concrete Gaussian and polynomial
   non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2412_16588.paperRKHS_of_rkhs`,
  `Papers.arxiv_2412_16588.rkhs_of_paperRKHS`,
  `Papers.arxiv_2412_16588.kernel_rkhs_of_paperRKHS`: Section 3.1 definition bridge.
* `Papers.arxiv_2412_16588.prop1_unique`, `Papers.arxiv_2412_16588.prop1_symm`,
  `Papers.arxiv_2412_16588.prop1_posSemidef`,
  `Papers.arxiv_2412_16588.prop1_quadForm_nonneg`,
  `Papers.arxiv_2412_16588.prop1_inner_kerFun`,
  `Papers.arxiv_2412_16588.prop1_inner_paperRKHS`: Proposition 1.
* `Papers.arxiv_2412_16588.posSemidef_constKernel`,
  `Papers.arxiv_2412_16588.posSemidef_linearKernel`,
  `Papers.arxiv_2412_16588.posSemidef_polyKernel`,
  `Papers.arxiv_2412_16588.posSemidef_laplaceKernel`,
  `Papers.arxiv_2412_16588.posSemidef_gaussianKernel`: reproducing kernel examples (1)-(5).
* `Papers.arxiv_2412_16588.triangularSqKernel`,
  `Papers.arxiv_2412_16588.not_posSemidef_triangularSqKernel`,
  `Papers.arxiv_2412_16588.not_posSemidef_triangularSqKernel_real`,
  `Papers.arxiv_2412_16588.posSemidef_tentKernel`,
  `Papers.arxiv_2412_16588.posSemidef_triangularKernel1D`: Example (6) disproof and 1D repair.
* `Papers.arxiv_2412_16588.locallyPeriodicKernel`,
  `Papers.arxiv_2412_16588.posSemidef_locallyPeriodicKernel_real`,
  `Papers.arxiv_2412_16588.not_posSemidef_locallyPeriodicKernel_box`,
  `Papers.arxiv_2412_16588.not_posSemidef_locallyPeriodicKernel_plane`,
  `Papers.arxiv_2412_16588.not_posSemidef_locallyPeriodicKernel_euclidean`:
  Example (7) 1D positivity and `n ≥ 2` disproofs.
* `Papers.arxiv_2412_16588.thm1_moore_aronszajn`,
  `Papers.arxiv_2412_16588.thm1_moore_aronszajn_unique_iso`,
  `Papers.arxiv_2412_16588.rkhs_of_bounded_eval`,
  `Papers.arxiv_2412_16588.thm1_converse_of_bounded_eval`: Theorem 1.
* `Papers.arxiv_2412_16588.thm4_feature_map`,
  `Papers.arxiv_2412_16588.nonvacuity_gaussian_rkhs_and_feature`,
  `Papers.arxiv_2412_16588.nonvacuity_poly_rkhs_and_feature`: Theorem 4.

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * §3.1 RKHS Definition, `L435-448`
  * Proposition 1, `L451-460`
  * Kernel examples (1)-(7), `L461-468`
  * Theorem 1, `L474-481`
  * Theorem 4, `L489-494`

## Formalization Notes

* §3.1 Example (6) (`main_122024.tex:467`, `arXiv:2412.16588`): the literal squared-norm formula
  `max(0, 1 - ‖x - y‖_2^2 / σ)` is not positive semidefinite even on `[0, 1] ⊂ ℝ`
  (`not_posSemidef_triangularSqKernel`, `not_posSemidef_triangularSqKernel_real`); replacing
  `‖x - y‖_2^2` with `|x - y|` in dimension `1` gives `TauCeti.tentKernel σ (x - y)`, which is
  positive semidefinite (`posSemidef_tentKernel`, `posSemidef_triangularKernel1D`).
* §3.1 Example (7) (`main_122024.tex:468`, `arXiv:2412.16588`): the locally periodic kernel with
  Euclidean norm `‖x - y‖_2` is positive semidefinite in dimension `1`
  (`posSemidef_locallyPeriodicKernel_real`), but fails positive semidefiniteness in every
  dimension `n ≥ 2` even on the compact box `[-1 / 4, 1 / 4]^2`
  (`not_posSemidef_locallyPeriodicKernel_box`, `not_posSemidef_locallyPeriodicKernel_plane`,
  `not_posSemidef_locallyPeriodicKernel_euclidean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16588

open InnerProductSpace
open scoped RealInnerProductSpace

universe u v

section RKHSBridge

private lemma rkhs_kernel_symm_aux {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  have h1 : RKHS.kernel H x y 1 = ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ := by simp
  have h2 : RKHS.kernel H y x 1 = ⟪RKHS.kernel H y x 1, (1 : ℝ)⟫_ℝ := by simp
  rw [h1, h2, RKHS.kernel_inner, RKHS.kernel_inner, real_inner_comm]

/-- Any real complete `RKHS ℝ H X ℝ` satisfies the three-axiom predicate `IsPaperRKHS` with
respect to its canonical continuous inclusion `RKHS.coeCLM ℝ` and scalar kernel
`(x, y) ↦ RKHS.kernel H x y 1`. -/
theorem paperRKHS_of_rkhs {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] :
    IsPaperRKHS X H (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap
      (fun x y ↦ RKHS.kernel H x y 1) := by
  rw [isPaperRKHS_iff]
  refine ⟨RKHS.coeCLM_injective (𝕜 := ℝ) (H := H), fun x ↦ RKHS.kerFun H x 1, ?_, ?_, ?_⟩
  · intro x y
    change (RKHS.kerFun H x 1 : H) y = RKHS.kernel H x y 1
    rw [RKHS.kerFun_apply, rkhs_kernel_symm_aux]
  · have hsub : Submodule.span ℝ {RKHS.kerFun H x v | (x : X) (v : ℝ)} ≤
        Submodule.span ℝ (Set.range fun x ↦ RKHS.kerFun H x 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, v, rfl⟩
      have hv : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hv]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
    exact top_unique ((RKHS.kerFun_dense H).symm ▸ Submodule.topologicalClosure_mono hsub)
  · intro f x
    change f x = ⟪f, RKHS.kerFun H x 1⟫_ℝ
    rw [RKHS.inner_kerFun]
    simp

/-- Construct an `RKHS ℝ H X ℝ` instance from `IsPaperRKHS X H coeFn k`, using Cauchy--Schwarz
`|coeFn f x| = |⟪f, kFun x⟫_ℝ| ≤ ‖kFun x‖ * ‖f‖` to certify continuity of point evaluation. -/
@[instance_reducible]
def rkhs_of_paperRKHS {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ} (h : IsPaperRKHS X H coeFn k) :
    RKHS ℝ H X ℝ where
  coeCLM :=
    let h' := (isPaperRKHS_iff _ _ _ _).mp h
    ContinuousLinearMap.pi fun x ↦
      (LinearMap.proj x ∘ₗ coeFn).mkContinuous ‖h'.2.choose x‖ fun f ↦ by
        have hrep := h'.2.choose_spec.2.2 f x
        change |coeFn f x| ≤ ‖h'.2.choose x‖ * ‖f‖
        rw [hrep, mul_comm]
        exact abs_real_inner_le_norm f (h'.2.choose x)
  coeCLM_injective := fun f g hfg ↦ ((isPaperRKHS_iff _ _ _ _).mp h).1 (by
    ext x
    have hx := congrFun hfg x
    simpa using hx)

/-- Pointwise evaluation under `rkhs_of_paperRKHS h` coincides with `coeFn`. -/
theorem rkhs_of_paperRKHS_coeCLM_apply {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ}
    (h : IsPaperRKHS X H coeFn k) (f : H) (x : X) :
    (rkhs_of_paperRKHS h).coeCLM f x = coeFn f x := by
  dsimp [rkhs_of_paperRKHS]
  rfl

/-- Under `rkhs_of_paperRKHS h` (assuming `[CompleteSpace H]`), the Mathlib kernel
`RKHS.kernel H x y 1` recovers `k x y`. -/
theorem kernel_rkhs_of_paperRKHS {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ}
    (h : IsPaperRKHS X H coeFn k) (x y : X) :
    let _ : RKHS ℝ H X ℝ := rkhs_of_paperRKHS h
    RKHS.kernel H x y 1 = k x y := by
  dsimp only
  let _ : RKHS ℝ H X ℝ := rkhs_of_paperRKHS h
  obtain ⟨kFun, hk_eval, _, hrep⟩ := ((isPaperRKHS_iff _ _ _ _).mp h).2
  have hker : RKHS.kerFun H y 1 = kFun y := by
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_kerFun]
    simp only [RCLike.inner_apply, one_mul, starRingEnd_apply]
    rw [← hrep f y, ← RKHS.coeCLM_apply (𝕜 := ℝ) f, rkhs_of_paperRKHS_coeCLM_apply h]
    simp
  rw [← RKHS.kerFun_apply H y 1 x, hker, ← RKHS.coeCLM_apply (𝕜 := ℝ) (kFun y),
    rkhs_of_paperRKHS_coeCLM_apply h]
  rw [hrep (kFun y) x, real_inner_comm, ← hrep (kFun x) y, hk_eval x y]

/-- Existence form of the converse bridge: any complete `IsPaperRKHS X H coeFn k` admits an
`RKHS ℝ H X ℝ` structure with the same underlying functions and reproducing kernel `k`. -/
theorem rkhs_of_paperRKHS_exists {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ}
    (h : IsPaperRKHS X H coeFn k) :
    ∃ (_ : RKHS ℝ H X ℝ),
      (∀ f x, (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap f x = coeFn f x) ∧
        ∀ x y, RKHS.kernel H x y 1 = k x y :=
  ⟨rkhs_of_paperRKHS h, fun f x ↦ rkhs_of_paperRKHS_coeCLM_apply h f x,
    fun x y ↦ kernel_rkhs_of_paperRKHS h x y⟩

end RKHSBridge

section Proposition1

/-- Uniqueness of any kernel satisfying the reproducing property on `(H, coeFn)`. -/
theorem prop1_unique_of_reproducing {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k₁ k₂ : X → X → ℝ} {kFun₁ kFun₂ : X → H}
    (hk₁ : ∀ x y, coeFn (kFun₁ x) y = k₁ x y)
    (hrep₁ : ∀ (f : H) (x : X), coeFn f x = ⟪f, kFun₁ x⟫_ℝ)
    (hk₂ : ∀ x y, coeFn (kFun₂ x) y = k₂ x y)
    (hrep₂ : ∀ (f : H) (x : X), coeFn f x = ⟪f, kFun₂ x⟫_ℝ) :
    k₁ = k₂ := by
  have hfun : ∀ x, kFun₁ x = kFun₂ x := fun x ↦
    ext_inner_left ℝ fun f ↦ by rw [← hrep₁ f x, ← hrep₂ f x]
  funext x y
  rw [← hk₁ x y, ← hk₂ x y, hfun x]

/-- Proposition 1(i): a reproducing kernel of `(H, coeFn)` is unique. -/
theorem prop1_unique {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k₁ k₂ : X → X → ℝ}
    (h₁ : IsPaperRKHS X H coeFn k₁) (h₂ : IsPaperRKHS X H coeFn k₂) : k₁ = k₂ := by
  obtain ⟨kFun₁, hk₁, _, hrep₁⟩ := ((isPaperRKHS_iff _ _ _ _).mp h₁).2
  obtain ⟨kFun₂, hk₂, _, hrep₂⟩ := ((isPaperRKHS_iff _ _ _ _).mp h₂).2
  exact prop1_unique_of_reproducing hk₁ hrep₁ hk₂ hrep₂

/-- Proposition 1(i) in `RKHS`: any function satisfying the reproducing property equals
`RKHS.kernel H x y 1`. -/
theorem prop1_unique_rkhs {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ} {kFun : X → H}
    (hk : ∀ x y, kFun x y = k x y) (hrep : ∀ (f : H) (x : X), f x = ⟪f, kFun x⟫_ℝ)
    (x y : X) :
    k x y = RKHS.kernel H x y 1 := by
  have hfun : kFun x = RKHS.kerFun H x 1 := ext_inner_left ℝ fun f ↦ by
    rw [RKHS.inner_kerFun, ← hrep f x]
    simp
  rw [← hk x y, hfun, RKHS.kerFun_apply, rkhs_kernel_symm_aux]

/-- Proposition 1(ii): symmetry `k x y = k y x` for `IsPaperRKHS`. -/
theorem prop1_symm {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ} (h : IsPaperRKHS X H coeFn k)
    (x y : X) : k x y = k y x := by
  obtain ⟨kFun, hk, _, hrep⟩ := ((isPaperRKHS_iff _ _ _ _).mp h).2
  rw [← hk x y, hrep (kFun x) y, real_inner_comm, ← hrep (kFun y) x, hk y x]

/-- Proposition 1(ii) in `RKHS`: symmetry `RKHS.kernel H x y 1 = RKHS.kernel H y x 1`. -/
theorem prop1_symm_rkhs {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 :=
  rkhs_kernel_symm_aux x y

/-- Any positive semidefinite real kernel satisfies the finite quadratic-form inequality
`0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j)`. -/
theorem quadForm_nonneg_of_posSemidef {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (q : ℕ) (α : Fin q → ℝ) (xs : Fin q → X) :
    0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j) := by
  have hfin := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 xs α
  refine hfin.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial]
  ring

/-- Equivalence between `Matrix.PosSemidef k` and symmetry plus nonnegativity of all finite
quadratic forms over `Fin q`. -/
theorem posSemidef_iff_symm_quadForm {X : Type*} (k : X → X → ℝ) :
    Matrix.PosSemidef k ↔
      (∀ x y, k x y = k y x) ∧
        ∀ (q : ℕ) (α : Fin q → ℝ) (xs : Fin q → X),
          0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j) := by
  refine ⟨fun hk ↦ ⟨fun x y ↦ ?_, quadForm_nonneg_of_posSemidef hk⟩, fun ⟨hsymm, hquad⟩ ↦ ?_⟩
  · simpa using hk.isHermitian.apply y x
  · refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
        ⟨fun x y ↦ by simpa using hsymm x y, ?_⟩
    intro ι _ xs α
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hsum :
        (∑ i : ι, ∑ j : ι, star (α i) * k (xs i) (xs j) * α j) =
          ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
            α (e i) * α (e j) * k (xs (e i)) (xs (e j)) := by
      rw [← Fintype.sum_equiv e
        (fun i ↦ ∑ j : ι, star (α (e i)) * k (xs (e i)) (xs j) * α j) _ fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Fintype.sum_equiv e (fun j ↦ α (e i) * α (e j) * k (xs (e i)) (xs (e j))) _ ?_]
      intro j
      simp only [star_trivial]
      ring
    rw [hsum]
    exact hquad (Fintype.card ι) (α ∘ e) (xs ∘ e)

/-- Proposition 1(iii) (`Matrix.PosSemidef`): every kernel of an `IsPaperRKHS` is positive
semidefinite. -/
theorem prop1_posSemidef {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ} (h : IsPaperRKHS X H coeFn k) :
    Matrix.PosSemidef k := by
  obtain ⟨kFun, hk, _, hrep⟩ := ((isPaperRKHS_iff _ _ _ _).mp h).2
  refine TauCeti.posSemidef_of_inner_eq (Φ₀ := kFun) fun x y ↦ ?_
  rw [← hrep (kFun x) y, hk x y]

/-- Proposition 1(iii) (quadratic form): every kernel of an `IsPaperRKHS` satisfies
`0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j)`. -/
theorem prop1_quadForm_nonneg {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ} (h : IsPaperRKHS X H coeFn k)
    (q : ℕ) (α : Fin q → ℝ) (xs : Fin q → X) :
    0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j) :=
  quadForm_nonneg_of_posSemidef (prop1_posSemidef h) q α xs

/-- Proposition 1(iii) in `RKHS`: both `Matrix.PosSemidef` and finite quadratic-form positivity
for `RKHS.kernel H x y 1`. -/
theorem prop1_posSemidef_rkhs {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] :
    Matrix.PosSemidef (fun x y ↦ RKHS.kernel H x y 1) ∧
      ∀ (q : ℕ) (α : Fin q → ℝ) (xs : Fin q → X),
        0 ≤ ∑ i, ∑ j, α i * α j * RKHS.kernel H (xs i) (xs j) 1 := by
  have hpsd := prop1_posSemidef (paperRKHS_of_rkhs (X := X) (H := H))
  exact ⟨hpsd, quadForm_nonneg_of_posSemidef hpsd⟩

/-- Proposition 1(iv): inner product of reproducing kernel functions in `RKHS`. -/
theorem prop1_inner_kerFun {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) fun _ _ ↦ rfl).2 x y

/-- Proposition 1(iv) for a kernel `k` matching `RKHS.kernel H`. -/
theorem prop1_inner_kerFun_eq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : ∀ a b, RKHS.kernel H a b 1 = k a b) (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = k x y :=
  (prop1_inner_kerFun x y).trans (hk x y)

/-- Proposition 1(iv) in `IsPaperRKHS`: `⟪kFun x, kFun y⟫_ℝ = k x y`. -/
theorem prop1_inner_paperRKHS {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {coeFn : H →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ} {kFun : X → H}
    (hk : ∀ x y, coeFn (kFun x) y = k x y)
    (hrep : ∀ (f : H) (x : X), coeFn f x = ⟪f, kFun x⟫_ℝ) (x y : X) :
    ⟪kFun x, kFun y⟫_ℝ = k x y := by
  rw [← hrep (kFun x) y, hk x y]

end Proposition1

section KernelExamples

/-- Example (1): any constant kernel `(x, y) ↦ m` with `0 ≤ m` is positive semidefinite. -/
theorem posSemidef_constKernel {X : Type*} {m : ℝ} (hm : 0 ≤ m) :
    Matrix.PosSemidef (fun _ _ : X ↦ m) :=
  TauCeti.posSemidef_const_of_nonneg hm

/-- Example (1), strict parameter: constant kernel `(x, y) ↦ m` for `0 < m`. -/
theorem posSemidef_constKernel_pos {X : Type*} {m : ℝ} (hm : 0 < m) :
    Matrix.PosSemidef (fun _ _ : X ↦ m) :=
  posSemidef_constKernel hm.le

/-- Example (2): the linear inner-product kernel `(x, y) ↦ ⟪x, y⟫_ℝ` is positive semidefinite. -/
theorem posSemidef_linearKernel {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Matrix.PosSemidef (fun x y : V ↦ ⟪x, y⟫_ℝ) :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun _ _ ↦ rfl

/-- Example (3): the polynomial kernel `(x, y) ↦ (1 + ⟪x, y⟫_ℝ) ^ d` is positive semidefinite for
every `d : ℕ` (including `d ∈ ℕ₊`), via `RKHS.polyKernel` and `RKHS.posSemidef_polyKernel`. -/
theorem posSemidef_polyKernel {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : ℕ) : Matrix.PosSemidef (fun x y : V ↦ (1 + ⟪x, y⟫_ℝ) ^ d) := by
  have heq : RKHS.polyKernel (E := V) 1 1 d = fun x y : V ↦ (1 + ⟪x, y⟫_ℝ) ^ d := by
    ext x y
    rw [RKHS.polyKernel_apply, one_mul, add_comm]
  exact heq ▸ RKHS.posSemidef_polyKernel zero_le_one zero_le_one d

/-- Example (4): the Laplace kernel `(x, y) ↦ Real.exp (-‖x - y‖ / σ ^ 2)` is positive
semidefinite for `σ ≠ 0`. -/
theorem posSemidef_laplaceKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {σ : ℝ} (_hσ : σ ≠ 0) :
    Matrix.PosSemidef (fun x y : V ↦ Real.exp (-‖x - y‖ / σ ^ 2)) := by
  have h := Matrix.posSemidef_rexp_neg_mul_norm (V := V) (c := (σ ^ 2)⁻¹)
    (inv_nonneg.mpr (sq_nonneg σ))
  have heq : (fun x y : V ↦ Real.exp (-((σ ^ 2)⁻¹ * ‖x - y‖))) =
      fun x y : V ↦ Real.exp (-‖x - y‖ / σ ^ 2) := by
    ext x y
    congr 1
    ring
  exact heq ▸ h

/-- Example (5) via `RadialBasis.sqExpKernel`: `RadialBasis.sqExpKernel 1 (σ ^ 2)` is positive
semidefinite for `σ ≠ 0`. -/
theorem posSemidef_sqExpKernel_paper {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.PosSemidef (RadialBasis.sqExpKernel (V := V) 1 (σ ^ 2)) :=
  RadialBasis.posSemidef_sqExpKernel zero_le_one (sq_pos_of_ne_zero hσ)

/-- Example (5): the Gaussian kernel `(x, y) ↦ Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)` is positive
semidefinite for `σ ≠ 0`. -/
theorem posSemidef_gaussianKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.PosSemidef (fun x y : V ↦ Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)) := by
  have heq : RadialBasis.sqExpKernel (V := V) 1 (σ ^ 2) =
      fun x y : V ↦ Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by
    ext x y
    rw [RadialBasis.sqExpKernel_def, one_mul, neg_div]
  exact heq ▸ posSemidef_sqExpKernel_paper (V := V) hσ

/-- Restriction of a positive semidefinite kernel on `V` to any subset `S : Set V` (in particular
any compact domain) remains positive semidefinite. -/
theorem posSemidef_restrict {V : Type*} {k : V → V → ℝ} (hk : Matrix.PosSemidef k) (S : Set V) :
    Matrix.PosSemidef (fun x y : S ↦ k x.1 y.1) :=
  hk.submatrix Subtype.val

/-- Literal squared-norm triangular formula from Section 3.1 Example (6)
(`main_122024.tex:467`): `(x, y) ↦ max 0 (1 - ‖x - y‖ ^ 2 / σ)`. Even on `[0, 1] ⊂ ℝ`, this
literal squared-norm formula fails positive semidefiniteness. -/
def triangularSqKernel {V : Type*} [SeminormedAddCommGroup V] (σ : ℝ) (x y : V) : ℝ :=
  max 0 (1 - ‖x - y‖ ^ 2 / σ)

/-- Explicit formula for `triangularSqKernel`. -/
theorem triangularSqKernel_def {V : Type*} [SeminormedAddCommGroup V] (σ : ℝ) (x y : V) :
    triangularSqKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ) := by
  rfl

/-- Example (6) erratum disproof (`main_122024.tex:467`): on the compact interval `[0, 1] ⊂ ℝ`,
the literal squared-norm formula `triangularSqKernel 1` is not positive semidefinite, witnessed by
nodes `![0, 1 / 2, 1]` and weights `![2, -3, 2]` giving quadratic form `-1 < 0`. -/
theorem not_posSemidef_triangularSqKernel :
    ¬ Matrix.PosSemidef (fun x y : Set.Icc (0 : ℝ) 1 ↦ triangularSqKernel 1 x.1 y.1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  let xs : Fin 3 → Set.Icc (0 : ℝ) 1 := fun
    | 0 => ⟨0, h0⟩
    | 1 => ⟨1 / 2, h1⟩
    | 2 => ⟨1, h2⟩
  let α : Fin 3 → ℝ := fun
    | 0 => 2
    | 1 => -3
    | 2 => 2
  have hnn := quadForm_nonneg_of_posSemidef h 3 α xs
  have hval :
      (∑ i : Fin 3, ∑ j : Fin 3, α i * α j * triangularSqKernel 1 (xs i).1 (xs j).1) = -1 := by
    simp only [Fin.sum_univ_three, triangularSqKernel_def, Real.norm_eq_abs]
    dsimp [xs, α]
    norm_num
  linarith

/-- Example (6) erratum disproof on `ℝ` for every `0 < σ`: `triangularSqKernel σ` fails positive
semidefiniteness for every `σ > 0`, witnessed by nodes `![0, √σ / 2, √σ]` and weights `![2, -3, 2]`
giving quadratic form `-1 < 0`. -/
theorem not_posSemidef_triangularSqKernel_real {σ : ℝ} (hσ : 0 < σ) :
    ¬ Matrix.PosSemidef (triangularSqKernel (V := ℝ) σ) := by
  intro h
  let xs : Fin 3 → ℝ := fun
    | 0 => 0
    | 1 => Real.sqrt σ / 2
    | 2 => Real.sqrt σ
  let α : Fin 3 → ℝ := fun
    | 0 => 2
    | 1 => -3
    | 2 => 2
  have hnn := quadForm_nonneg_of_posSemidef h 3 α xs
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have h01 : ‖xs 0 - xs 1‖ ^ 2 / σ = 1 / 4 := by
    dsimp [xs]
    rw [sq_abs]
    ring_nf
    rw [hsq]
    field_simp [hσ.ne']
  have h02 : ‖xs 0 - xs 2‖ ^ 2 / σ = 1 := by
    dsimp [xs]
    rw [sq_abs]
    ring_nf
    rw [hsq, mul_inv_cancel₀ hσ.ne']
  have h12 : ‖xs 1 - xs 2‖ ^ 2 / σ = 1 / 4 := by
    dsimp [xs]
    rw [sq_abs]
    ring_nf
    rw [hsq]
    field_simp [hσ.ne']
  have hval :
      (∑ i : Fin 3, ∑ j : Fin 3, α i * α j * triangularSqKernel σ (xs i) (xs j)) = -1 := by
    simp only [Fin.sum_univ_three, triangularSqKernel_def, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, norm_sub_rev,
      h01, h02, h12]
    dsimp [α]
    norm_num
  linarith

open scoped ComplexOrder in
/-- Repaired Example (6) via `TauCeti.tentKernel`: for every `σ : ℝ`,
`(x, y) ↦ TauCeti.tentKernel σ (x - y)` is positive semidefinite on `ℝ` (and hence on any subset
`S : Set ℝ` via `posSemidef_restrict`), using `TauCeti.isPositiveDefiniteSub_tentKernel`. -/
theorem posSemidef_tentKernel (σ : ℝ) :
    Matrix.PosSemidef (fun x y : ℝ ↦ TauCeti.tentKernel σ (x - y)) := by
  have hC : Matrix.PosSemidef (fun x y : ℝ ↦ (TauCeti.tentKernel σ (x - y) : ℂ)) :=
    (TauCeti.isPositiveDefiniteSub_tentKernel σ).posSemidef
  refine (posSemidef_iff_symm_quadForm _).mpr ⟨fun x y ↦ ?_, fun q α xs ↦ ?_⟩
  · rw [← neg_sub x y, TauCeti.tentKernel_neg]
  · have hC_sum := (TauCeti.posSemidef_iff_finite_sum.mp hC).2 xs (fun i ↦ (α i : ℂ))
    have hre :
        (0 : ℝ) ≤
          (∑ i, ∑ j, star (α i : ℂ) * (TauCeti.tentKernel σ (xs i - xs j) : ℂ) *
            (α j : ℂ)).re :=
      (Complex.le_def.mp hC_sum).1
    simp only [Complex.re_sum, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    refine le_trans hre (le_of_eq (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring))

/-- Repaired Example (6) (`main_122024.tex:467`): for every `0 < σ`, the 1D triangular (tent)
kernel `(x, y) ↦ max 0 (1 - |x - y| / σ)` is positive semidefinite on `ℝ` (and hence on any
subset `S : Set ℝ` via `posSemidef_restrict`), directly via `posSemidef_tentKernel`. -/
theorem posSemidef_triangularKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (fun x y : ℝ ↦ max 0 (1 - |x - y| / σ)) := by
  have heq : (fun x y : ℝ ↦ TauCeti.tentKernel σ (x - y)) =
      fun x y : ℝ ↦ max 0 (1 - |x - y| / σ) := by
    ext x y
    exact TauCeti.tentKernel_of_pos hσ (x - y)
  exact heq ▸ posSemidef_tentKernel σ

/-- Locally periodic kernel from Section 3.1 Example (7) (`main_122024.tex:468`):
`(x, y) ↦ σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / l ^ 2) *
  Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2))`. Positive semidefinite in dimension `1` (`ℝ`), yet
fails positive semidefiniteness in dimension `n ≥ 2` even on a compact box. -/
def locallyPeriodicKernel {V : Type*} [SeminormedAddCommGroup V] (σ l p : ℝ) (x y : V) : ℝ :=
  σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / l ^ 2) *
    Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2))

/-- Explicit formula for `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_def {V : Type*} [SeminormedAddCommGroup V]
    (σ l p : ℝ) (x y : V) :
    locallyPeriodicKernel σ l p x y =
      σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / l ^ 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) := by
  rfl

/-- Symmetry of `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_symm {V : Type*} [SeminormedAddCommGroup V]
    (σ l p : ℝ) (x y : V) :
    locallyPeriodicKernel σ l p x y = locallyPeriodicKernel σ l p y x := by
  simp only [locallyPeriodicKernel_def, norm_sub_rev]

/-- Example (7) in dimension `1`: `locallyPeriodicKernel (V := ℝ) σ l p` is unconditionally
positive semidefinite on `ℝ` (and hence on any compact subset `S : Set ℝ` via
`posSemidef_restrict`). -/
theorem posSemidef_locallyPeriodicKernel_real (σ l p : ℝ) :
    Matrix.PosSemidef (locallyPeriodicKernel (V := ℝ) σ l p) := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * x / p), Real.sin (2 * Real.pi * x / p)]
  have hcos : Matrix.PosSemidef (fun x y : ℝ ↦ Real.cos (2 * Real.pi * (x - y) / p)) := by
    refine TauCeti.posSemidef_of_inner_eq (Φ₀ := Φ) fun x y ↦ ?_
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Φ, RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have harg : 2 * Real.pi * x / p - 2 * Real.pi * y / p = 2 * Real.pi * (x - y) / p := by ring
    rw [← harg, Real.cos_sub]
    ring
  have hexp_per :
      Matrix.PosSemidef
        (fun x y : ℝ ↦ Real.exp ((l ^ 2)⁻¹ * Real.cos (2 * Real.pi * (x - y) / p))) :=
    (hcos.smul (inv_nonneg.mpr (sq_nonneg l))).real_exp
  have hexp_sq :
      Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (-((2 * l ^ 2)⁻¹ * ‖x - y‖ ^ 2))) :=
    Matrix.posSemidef_rexp_neg_mul_sq_norm (V := ℝ) (c := (2 * l ^ 2)⁻¹)
      (inv_nonneg.mpr (by positivity))
  have hprod :=
    (hexp_per.smul (mul_nonneg (sq_nonneg σ) (Real.exp_pos (-(l ^ 2)⁻¹)).le)).hadamard hexp_sq
  have heq :
      Matrix.hadamard
          ((σ ^ 2 * Real.exp (-(l ^ 2)⁻¹)) •
            fun x y : ℝ ↦ Real.exp ((l ^ 2)⁻¹ * Real.cos (2 * Real.pi * (x - y) / p)))
          (fun x y : ℝ ↦ Real.exp (-((2 * l ^ 2)⁻¹ * ‖x - y‖ ^ 2))) =
        locallyPeriodicKernel (V := ℝ) σ l p := by
    ext x y
    dsimp only [Matrix.hadamard, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [locallyPeriodicKernel_def]
    have hcos_abs :
        Real.cos (2 * Real.pi * ‖x - y‖ / p) = Real.cos (2 * Real.pi * (x - y) / p) := by
      rw [Real.norm_eq_abs]
      rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, show 2 * Real.pi * -(x - y) / p = -(2 * Real.pi * (x - y) / p) by ring,
          Real.cos_neg]
    have hsin_sq : -2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / l ^ 2 =
        -(l ^ 2)⁻¹ + (l ^ 2)⁻¹ * Real.cos (2 * Real.pi * (x - y) / p) := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (Real.pi * ‖x - y‖ / p) =
        2 * Real.pi * ‖x - y‖ / p by ring, hcos_abs]
      ring
    have hsq : -((2 * l ^ 2)⁻¹ * ‖x - y‖ ^ 2) = -‖x - y‖ ^ 2 / (2 * l ^ 2) := by ring
    rw [hsin_sq, Real.exp_add, hsq]
    ring
  exact heq ▸ hprod

private lemma norm_toLp_finTwo_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂]‖ =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma locallyPeriodicKernel_finTwo_of_norm_quarter
    {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x - y‖ = 1 / 4) :
    locallyPeriodicKernel 1 1 (1 / 4) x y = Real.exp (-(1 / 32)) := by
  rw [locallyPeriodicKernel_def, h]
  have hsin : Real.sin (Real.pi * (1 / 4) / (1 / 4)) = 0 := by
    rw [show Real.pi * (1 / 4) / (1 / 4) = Real.pi by ring, Real.sin_pi]
  rw [hsin]
  norm_num

private lemma locallyPeriodicKernel_finTwo_of_norm_half
    {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x - y‖ = 1 / 2) :
    locallyPeriodicKernel 1 1 (1 / 4) x y = Real.exp (-(1 / 8)) := by
  rw [locallyPeriodicKernel_def, h]
  have hsin : Real.sin (Real.pi * (1 / 2) / (1 / 4)) = 0 := by
    rw [show Real.pi * (1 / 2) / (1 / 4) = ((2 : ℕ) : ℝ) * Real.pi by norm_num; ring,
      Real.sin_nat_mul_pi]
  rw [hsin]
  norm_num

private lemma locallyPeriodicKernel_finTwo_of_norm_diag
    {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x - y‖ = Real.sqrt 2 / 4) :
    locallyPeriodicKernel 1 1 (1 / 4) x y =
      Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) * Real.exp (-(1 / 16)) := by
  rw [locallyPeriodicKernel_def, h]
  have harg : Real.pi * (Real.sqrt 2 / 4) / (1 / 4) = Real.pi * Real.sqrt 2 := by ring
  have hsq : -(Real.sqrt 2 / 4) ^ 2 / (2 * 1 ^ 2) = -(1 / 16) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [harg, hsq, one_pow, one_mul, div_one]

/-- Example (7) erratum disproof (`main_122024.tex:468`): on the compact box
`[-1 / 4, 1 / 4]^2 ⊂ EuclideanSpace ℝ (Fin 2)`, `locallyPeriodicKernel 1 1 (1 / 4)` fails
positive semidefiniteness, witnessed by nodes `[(0,0), (1/4,0), (-1/4,0), (0,1/4), (0,-1/4)]` and
weights `(-2, 1, 1, 1, 1)`. -/
theorem not_posSemidef_locallyPeriodicKernel_box :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)}
    IsCompact S ∧
      ¬ Matrix.PosSemidef (fun x y : S ↦ locallyPeriodicKernel 1 1 (1 / 4) x.1 y.1) := by
  intro S
  have hbox_eq :
      (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) = S := by
    ext x
    simp only [S, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i
    · intro hx
      exact ⟨x.ofLp, hx, rfl⟩
  refine ⟨hbox_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _),
    fun h ↦ ?_⟩
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 4), 0]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 4]
  let p4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(1 / 4)]
  have hp0 : p0 ∈ S := fun i ↦ by fin_cases i <;> norm_num [p0]
  have hp1 : p1 ∈ S := fun i ↦ by fin_cases i <;> norm_num [p1]
  have hp2 : p2 ∈ S := fun i ↦ by fin_cases i <;> norm_num [p2]
  have hp3 : p3 ∈ S := fun i ↦ by fin_cases i <;> norm_num [p3]
  have hp4 : p4 ∈ S := fun i ↦ by fin_cases i <;> norm_num [p4]
  let xs : Fin 5 → S := fun
    | 0 => ⟨p0, hp0⟩
    | 1 => ⟨p1, hp1⟩
    | 2 => ⟨p2, hp2⟩
    | 3 => ⟨p3, hp3⟩
    | 4 => ⟨p4, hp4⟩
  let α : Fin 5 → ℝ := fun
    | 0 => -2
    | _ => 1
  have hnn := quadForm_nonneg_of_posSemidef h 5 α xs
  let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    locallyPeriodicKernel 1 1 (1 / 4)
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin 2), k x x = 1 := fun x ↦ by
    simp [k, locallyPeriodicKernel_def]
  have hnorm_q : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = (1 / 4) ^ 2 →
      ‖WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂]‖ = 1 / 4 := fun _ _ _ _ hq ↦ by
    rw [norm_toLp_finTwo_sub, hq, Real.sqrt_sq (by norm_num)]
  have hnorm_h : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = (1 / 2) ^ 2 →
      ‖WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂]‖ = 1 / 2 := fun _ _ _ _ hh ↦ by
    rw [norm_toLp_finTwo_sub, hh, Real.sqrt_sq (by norm_num)]
  have hnorm_d : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = 2 * (1 / 4) ^ 2 →
      ‖WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂]‖ = Real.sqrt 2 / 4 := fun _ _ _ _ hd ↦ by
    rw [norm_toLp_finTwo_sub, hd, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by norm_num)]
    ring
  have hk01 : k p0 p1 = Real.exp (-(1 / 32)) :=
    locallyPeriodicKernel_finTwo_of_norm_quarter (hnorm_q _ _ _ _ (by norm_num))
  have hk02 : k p0 p2 = Real.exp (-(1 / 32)) :=
    locallyPeriodicKernel_finTwo_of_norm_quarter (hnorm_q _ _ _ _ (by norm_num))
  have hk03 : k p0 p3 = Real.exp (-(1 / 32)) :=
    locallyPeriodicKernel_finTwo_of_norm_quarter (hnorm_q _ _ _ _ (by norm_num))
  have hk04 : k p0 p4 = Real.exp (-(1 / 32)) :=
    locallyPeriodicKernel_finTwo_of_norm_quarter (hnorm_q _ _ _ _ (by norm_num))
  have hk12 : k p1 p2 = Real.exp (-(1 / 8)) :=
    locallyPeriodicKernel_finTwo_of_norm_half (hnorm_h _ _ _ _ (by norm_num))
  have hk34 : k p3 p4 = Real.exp (-(1 / 8)) :=
    locallyPeriodicKernel_finTwo_of_norm_half (hnorm_h _ _ _ _ (by norm_num))
  have hk13 : k p1 p3 = Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) *
      Real.exp (-(1 / 16)) :=
    locallyPeriodicKernel_finTwo_of_norm_diag (hnorm_d _ _ _ _ (by norm_num))
  have hk14 : k p1 p4 = Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) *
      Real.exp (-(1 / 16)) :=
    locallyPeriodicKernel_finTwo_of_norm_diag (hnorm_d _ _ _ _ (by norm_num))
  have hk23 : k p2 p3 = Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) *
      Real.exp (-(1 / 16)) :=
    locallyPeriodicKernel_finTwo_of_norm_diag (hnorm_d _ _ _ _ (by norm_num))
  have hk24 : k p2 p4 = Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) *
      Real.exp (-(1 / 16)) :=
    locallyPeriodicKernel_finTwo_of_norm_diag (hnorm_d _ _ _ _ (by norm_num))
  have hsym : ∀ a b, k a b = k b a := locallyPeriodicKernel_symm 1 1 (1 / 4)
  have hsum :
      (∑ i : Fin 5, ∑ j : Fin 5, α i * α j * k (xs i).1 (xs j).1) =
        8 - 16 * Real.exp (-(1 / 32)) + 4 * Real.exp (-(1 / 8)) +
          8 * (Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) * Real.exp (-(1 / 16))) := by
    simp only [Fin.sum_univ_five]
    dsimp [xs, α]
    rw [hdiag, hdiag, hdiag, hdiag, hdiag, hsym p1 p0, hsym p2 p0, hsym p3 p0, hsym p4 p0,
      hsym p2 p1, hsym p3 p1, hsym p4 p1, hsym p3 p2, hsym p4 p2, hsym p4 p3, hk01, hk02, hk03,
      hk04, hk12, hk34, hk13, hk14, hk23, hk24]
    norm_num
    ring
  have hexp32 : (31 : ℝ) / 32 ≤ Real.exp (-(1 / 32)) := by
    linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  have hexp8 : Real.exp (-(1 / 8)) ≤ 8 / 9 := by
    have h1 : (9 : ℝ) / 8 ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hexp_diag :
      Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) * Real.exp (-(1 / 16)) ≤ 2 / 5 := by
    have hlo : (4 / 3 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hhi : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi * (Real.sqrt 2 - 1)) := by
      rw [← Real.sin_pi_div_three]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have hsin_sq : 3 / 4 ≤ Real.sin (Real.pi * Real.sqrt 2) ^ 2 := by
      have hshift : Real.pi * Real.sqrt 2 = Real.pi * (Real.sqrt 2 - 1) + Real.pi := by ring
      rw [hshift, Real.sin_add_pi, neg_sq]
      have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    have hexp_per : Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) ≤ 2 / 5 := by
      have hle : Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) ≤ Real.exp (-(3 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h1 : (5 : ℝ) / 2 ≤ Real.exp (3 / 2) := by linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
      have h2 : Real.exp (-(3 / 2)) ≤ 2 / 5 := by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
      exact hle.trans h2
    have hexp16 : Real.exp (-(1 / 16)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hexp16).trans hexp_per
  have hneg :
      8 - 16 * Real.exp (-(1 / 32)) + 4 * Real.exp (-(1 / 8)) +
        8 * (Real.exp (-2 * Real.sin (Real.pi * Real.sqrt 2) ^ 2) * Real.exp (-(1 / 16))) < 0 := by
    linarith
  change 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, α i * α j * k (xs i).1 (xs j).1 at hnn
  linarith

/-- Example (7) erratum disproof on `EuclideanSpace ℝ (Fin 2)`:
`locallyPeriodicKernel (V := EuclideanSpace ℝ (Fin 2)) 1 1 (1 / 4)` is not positive
semidefinite. -/
theorem not_posSemidef_locallyPeriodicKernel_plane :
    ¬ Matrix.PosSemidef (locallyPeriodicKernel (V := EuclideanSpace ℝ (Fin 2)) 1 1 (1 / 4)) := by
  intro h
  exact not_posSemidef_locallyPeriodicKernel_box.2 (posSemidef_restrict h _)

/-- Example (7) erratum disproof in every dimension `n ≥ 2`:
`locallyPeriodicKernel (V := EuclideanSpace ℝ (Fin n)) 1 1 (1 / 4)` fails positive
semidefiniteness for all `2 ≤ n`. -/
theorem not_posSemidef_locallyPeriodicKernel_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ¬ Matrix.PosSemidef (locallyPeriodicKernel (V := EuclideanSpace ℝ (Fin n)) 1 1 (1 / 4)) := by
  intro h
  let ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) := fun v ↦
    WithLp.toLp 2 fun i : Fin n ↦
      if i.1 = 0 then v 0 else if i.1 = 1 then v 1 else 0
  have hnorm : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖ι x - ι y‖ = ‖x - y‖ := by
    intro x y
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h0ne1 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsplit :
        (∑ i : Fin n, ‖(ι x - ι y).ofLp i‖ ^ 2) =
          ‖(ι x - ι y).ofLp i0‖ ^ 2 + ‖(ι x - ι y).ofLp i1‖ ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖(ι x - ι y).ofLp i‖ ^ 2)
        (Finset.mem_univ i0)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i0)
        (fun i : Fin n ↦ ‖(ι x - ι y).ofLp i‖ ^ 2)
        (Finset.mem_erase.mpr ⟨h0ne1.symm, Finset.mem_univ i1⟩)
      have hzero :
          ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖(ι x - ι y).ofLp i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi0 : i.1 ≠ 0 := fun h0 ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h0)
        have hi1 : i.1 ≠ 1 := fun h1 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h1)
        simp [ι, PiLp.sub_apply, hi0, hi1]
      linarith
    rw [hsplit]
    simp [ι, i0, i1, PiLp.sub_apply]
  have hsub := h.submatrix ι
  have heq :
      Matrix.submatrix (locallyPeriodicKernel (V := EuclideanSpace ℝ (Fin n)) 1 1 (1 / 4)) ι ι =
        locallyPeriodicKernel (V := EuclideanSpace ℝ (Fin 2)) 1 1 (1 / 4) := by
    ext x y
    dsimp [Matrix.submatrix]
    simp only [locallyPeriodicKernel_def, hnorm x y]
  exact not_posSemidef_locallyPeriodicKernel_plane (heq ▸ hsub)

end KernelExamples

section Theorem1

/-- Theorem 1 (Moore--Aronszajn, `Matrix.PosSemidef` form): every positive semidefinite kernel
`k : X → X → ℝ` is the reproducing kernel of a complete `RKHS ℝ H X ℝ` (and `IsPaperRKHS`). -/
theorem thm1_moore_aronszajn_of_posSemidef {X : Type v} (k : X → X → ℝ)
    (hk : Matrix.PosSemidef k) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
      (∀ x y, RKHS.kernel H x y 1 = k x y) ∧
        IsPaperRKHS X H (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap k := by
  obtain ⟨H, _, _, _, _, hker⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae (𝕜 := ℝ) k).out 1 4).mp hk
  have hpaper : IsPaperRKHS X H (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap k := by
    have h := paperRKHS_of_rkhs (X := X) (H := H)
    rwa [show (fun x y ↦ RKHS.kernel H x y 1) = k from funext₂ hker] at h
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker, hpaper⟩

/-- Theorem 1 (Moore--Aronszajn, paper hypothesis form): every symmetric kernel `k : X → X → ℝ`
with nonnegative finite quadratic forms admits a Hilbert space `H` with `RKHS ℝ H X ℝ` and
`IsPaperRKHS` reproducing kernel `k`. -/
theorem thm1_moore_aronszajn {X : Type v} (k : X → X → ℝ)
    (hsymm : ∀ x y, k x y = k y x)
    (hpos : ∀ (q : ℕ) (α : Fin q → ℝ) (xs : Fin q → X),
      0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j)) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
      (∀ x y, RKHS.kernel H x y 1 = k x y) ∧
        IsPaperRKHS X H (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap k :=
  thm1_moore_aronszajn_of_posSemidef k ((posSemidef_iff_symm_quadForm k).mpr ⟨hsymm, hpos⟩)

/-- Uniqueness up to function-preserving linear isometry equivalence for two `RKHS` spaces sharing
the same scalar kernel `k`. -/
theorem thm1_moore_aronszajn_unique_iso {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {k : X → X → ℝ}
    (h₁ : ∀ x y, RKHS.kernel H₁ x y 1 = k x y)
    (h₂ : ∀ x y, RKHS.kernel H₂ x y 1 = k x y) :
    ∃ U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ f₁ x, U f₁ x = f₁ x := by
  refine (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℝ)).mpr ?_
  ext x y
  rw [h₁ x y, h₂ x y]

/-- Uniqueness up to function-preserving linear isometry equivalence for two complete
`IsPaperRKHS` spaces with the same reproducing kernel `k`. -/
theorem thm1_paperRKHS_unique_iso {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {coeFn₁ : H₁ →ₗ[ℝ] (X → ℝ)} {coeFn₂ : H₂ →ₗ[ℝ] (X → ℝ)} {k : X → X → ℝ}
    (h₁ : IsPaperRKHS X H₁ coeFn₁ k) (h₂ : IsPaperRKHS X H₂ coeFn₂ k) :
    ∃ U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ f₁ x, coeFn₂ (U f₁) x = coeFn₁ f₁ x := by
  let _ : RKHS ℝ H₁ X ℝ := rkhs_of_paperRKHS h₁
  let _ : RKHS ℝ H₂ X ℝ := rkhs_of_paperRKHS h₂
  obtain ⟨U, hU⟩ := thm1_moore_aronszajn_unique_iso (H₁ := H₁) (H₂ := H₂)
    (kernel_rkhs_of_paperRKHS h₁) (kernel_rkhs_of_paperRKHS h₂)
  refine ⟨U, fun f₁ x ↦ ?_⟩
  have h := hU f₁ x
  rwa [← RKHS.coeCLM_apply (𝕜 := ℝ) (U f₁), ← RKHS.coeCLM_apply (𝕜 := ℝ) f₁,
    rkhs_of_paperRKHS_coeCLM_apply h₂, rkhs_of_paperRKHS_coeCLM_apply h₁] at h

/-- Explicit `RKHS ℝ H X ℝ` instance on `(H, coeFn)` when every point evaluation is bounded,
constructed via `ContinuousLinearMap.pi` of `LinearMap.mkContinuous`. -/
@[instance_reducible]
def rkhs_of_bounded_eval {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (hinj : Function.Injective coeFn)
    (hbdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) :
    RKHS ℝ H X ℝ where
  coeCLM :=
    ContinuousLinearMap.pi fun x ↦
      (LinearMap.proj x ∘ₗ coeFn).mkContinuous (hbdd x).choose fun f ↦ by
        simpa [Real.norm_eq_abs] using (hbdd x).choose_spec.2 f
  coeCLM_injective := fun f g hfg ↦ hinj (by
    ext x
    have hx := congrFun hfg x
    simpa using hx)

/-- Pointwise evaluation under `rkhs_of_bounded_eval` coincides with `coeFn`. -/
theorem rkhs_of_bounded_eval_coeCLM_apply {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (coeFn : H →ₗ[ℝ] (X → ℝ)) (hinj : Function.Injective coeFn)
    (hbdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖)
    (f : H) (x : X) :
    (rkhs_of_bounded_eval coeFn hinj hbdd).coeCLM f x = coeFn f x := by
  dsimp [rkhs_of_bounded_eval]
  rfl

/-- Theorem 1 (converse): if a real Hilbert space `H` is linearly embedded in `X → ℝ` with
pointwise bounded evaluations, then `(H, coeFn)` admits a unique reproducing kernel `k`. -/
theorem thm1_converse_of_bounded_eval {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (coeFn : H →ₗ[ℝ] (X → ℝ))
    (hinj : Function.Injective coeFn)
    (hbdd : ∀ x : X, ∃ κ : ℝ, 0 < κ ∧ ∀ f : H, |coeFn f x| ≤ κ * ‖f‖) :
    ∃! k : X → X → ℝ, IsPaperRKHS X H coeFn k := by
  let _ : RKHS ℝ H X ℝ := rkhs_of_bounded_eval coeFn hinj hbdd
  have hclm : (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap = coeFn := by
    ext f x
    exact rkhs_of_bounded_eval_coeCLM_apply coeFn hinj hbdd f x
  have hpaper : IsPaperRKHS X H coeFn (fun x y ↦ RKHS.kernel H x y 1) := by
    simpa [hclm] using paperRKHS_of_rkhs (X := X) (H := H)
  exact ⟨fun x y ↦ RKHS.kernel H x y 1, hpaper, fun k' hk' ↦ prop1_unique hk' hpaper⟩

end Theorem1

section Theorem4

/-- Theorem 4 (kernel trick, `Matrix.PosSemidef` form): every positive semidefinite kernel
`k : X → X → ℝ` admits a real Hilbert feature space `F` and feature map `Φ : X → F` satisfying
`⟪Φ x, Φ y⟫_ℝ = k x y`. -/
theorem thm4_feature_map_of_posSemidef {X : Type v} (k : X → X → ℝ)
    (hk : Matrix.PosSemidef k) :
    ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : X → F), ∀ x y, ⟪Φ x, Φ y⟫_ℝ = k x y :=
  ((TauCeti.posSemidef_feature_rkhs_tfae (𝕜 := ℝ) k).out 1 2).mp hk

/-- Theorem 4 (kernel trick, paper hypothesis form): every symmetric positive semidefinite kernel
`k : X → X → ℝ` admits a real Hilbert feature space `F` and feature map `Φ : X → F` with
`⟪Φ x, Φ y⟫_ℝ = k x y`. -/
theorem thm4_feature_map {X : Type v} (k : X → X → ℝ)
    (hsymm : ∀ x y, k x y = k y x)
    (hpos : ∀ (q : ℕ) (α : Fin q → ℝ) (xs : Fin q → X),
      0 ≤ ∑ i, ∑ j, α i * α j * k (xs i) (xs j)) :
    ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : X → F), ∀ x y, ⟪Φ x, Φ y⟫_ℝ = k x y :=
  thm4_feature_map_of_posSemidef k ((posSemidef_iff_symm_quadForm k).mpr ⟨hsymm, hpos⟩)

/-- Non-vacuity witness on the Gaussian radial kernel restricted to any subset `S : Set V`
(such as a compact domain): both an `IsPaperRKHS` space and a Hilbert feature map exist. -/
theorem nonvacuity_gaussian_rkhs_and_feature {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : Set V) {σ : ℝ} (hσ : σ ≠ 0) :
    let k : S → S → ℝ := fun x y ↦ Real.exp (-‖x.1 - y.1‖ ^ 2 / σ ^ 2)
    (∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H S ℝ),
        (∀ x y, RKHS.kernel H x y 1 = k x y) ∧
          IsPaperRKHS S H (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap k) ∧
      ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : CompleteSpace F) (Φ : S → F), ∀ x y, ⟪Φ x, Φ y⟫_ℝ = k x y := by
  have hk : Matrix.PosSemidef (fun x y : S ↦ Real.exp (-‖x.1 - y.1‖ ^ 2 / σ ^ 2)) :=
    posSemidef_restrict (posSemidef_gaussianKernel hσ) S
  exact ⟨thm1_moore_aronszajn_of_posSemidef _ hk, thm4_feature_map_of_posSemidef _ hk⟩

/-- Non-vacuity witness on the polynomial kernel `(x, y) ↦ (1 + ⟪x, y⟫_ℝ) ^ d`: both an
`IsPaperRKHS` space and a Hilbert feature map exist. -/
theorem nonvacuity_poly_rkhs_and_feature {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (d : ℕ) :
    let k : V → V → ℝ := fun x y ↦ (1 + ⟪x, y⟫_ℝ) ^ d
    (∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H V ℝ),
        (∀ x y, RKHS.kernel H x y 1 = k x y) ∧
          IsPaperRKHS V H (RKHS.coeCLM (𝕜 := ℝ) (H := H)).toLinearMap k) ∧
      ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : CompleteSpace F) (Φ : V → F), ∀ x y, ⟪Φ x, Φ y⟫_ℝ = k x y := by
  have hk : Matrix.PosSemidef (fun x y : V ↦ (1 + ⟪x, y⟫_ℝ) ^ d) := posSemidef_polyKernel d
  exact ⟨thm1_moore_aronszajn_of_posSemidef _ hk, thm4_feature_map_of_posSemidef _ hk⟩

end Theorem4

end Papers.arxiv_2412_16588
