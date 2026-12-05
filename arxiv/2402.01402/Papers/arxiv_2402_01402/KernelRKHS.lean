module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Analysis.SpecialFunctions.MaternKernel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Strictly Positive Definite Kernels, Moore–Aronszajn RKHS, and Radial Basis Kernels

Lean 4 formalization of the reproducing kernel Hilbert space (RKHS) foundations, linear kernel
spans, and Gaussian, exponential, and Matérn radial basis kernels from Subsections 3.1 and 3.3 of
Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised learning
techniques for the approximation of high dimensional functions and feedback control*
(`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.RKHS.IsStrictlyPosDefKernel`,
  `Papers.arxiv_2402_01402.RKHS.IsStrictlyPosDefKernel.posSemidef`,
  `Papers.arxiv_2402_01402.RKHS.IsStrictlyPosDefKernel.exists_rkhs`,
  `Papers.arxiv_2402_01402.RKHS.existsUnique_linearIsometryEquiv_coe_eq_of_scalar_kernel_eq`,
  `Papers.arxiv_2402_01402.RKHS.moore_aronszajn_strictlyPosDefKernel`,
  `Papers.arxiv_2402_01402.RKHS.IsStrictlyPosDefKernel.linearIndependent_kernel_translates`,
  `Papers.arxiv_2402_01402.RKHS.kernelSpan`, `Papers.arxiv_2402_01402.RKHS.kernelSpanEquiv`,
  `Papers.arxiv_2402_01402.RKHS.rank_kernelSpan_eq`.
* `Papers.arxiv_2402_01402.RKHS.gaussianKernel`,
  `Papers.arxiv_2402_01402.RKHS.scaledGaussianKernel`,
  `Papers.arxiv_2402_01402.RKHS.exponentialKernel`, `Papers.arxiv_2402_01402.RKHS.maternKernel`,
  `Papers.arxiv_2402_01402.RKHS.quadraticMaternKernel`,
  `Papers.arxiv_2402_01402.RKHS.isStrictlyPosDefKernel_scaledGaussianKernel`,
  `Papers.arxiv_2402_01402.RKHS.isStrictlyPosDefKernel_gaussianKernel`,
  `Papers.arxiv_2402_01402.RKHS.isStrictlyPosDefKernel_maternKernel`,
  `Papers.arxiv_2402_01402.RKHS.isStrictlyPosDefKernel_exponentialKernel`,
  `Papers.arxiv_2402_01402.RKHS.isStrictlyPosDefKernel_quadraticMaternKernel`,
  `Papers.arxiv_2402_01402.RKHS.exists_continuousLinearEquiv_realFracSobolev_exponentialKernel`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Subsection 3.1 (line 294, linearity of kernel model class): `kernelSpan`, `kernelSpanEquiv`,
    `rank_kernelSpan_eq`.
  - Subsection 3.3 (`\label{eq:kernels_example}`, lines 489–529,
    plus lines 653, 943, 1019): `IsStrictlyPosDefKernel` through
    `exists_continuousLinearEquiv_realFracSobolev_exponentialKernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.RKHS

open Filter MeasureTheory _root_.RKHS Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix NNReal Real Topology

universe u

section StrictlyPosDef

/-- A real-valued kernel `k : Ω → Ω → ℝ` on `Ω` is **strictly positive definite** if it is symmetric
and for every `n : ℕ` and every injective tuple `pts : Fin n → Ω` of pairwise distinct points, the
`n × n` kernel Gram matrix `(k (pts i) (pts j))_{i, j}` is positive definite. -/
def IsStrictlyPosDefKernel {Ω : Type*} (k : Ω → Ω → ℝ) : Prop :=
  (∀ x y, k x y = k y x) ∧
    ∀ (n : ℕ) (pts : Fin n → Ω), Function.Injective pts →
      (Matrix.of fun i j ↦ k (pts i) (pts j)).PosDef

/-- Definitional formula for `RKHS.IsStrictlyPosDefKernel`. -/
theorem isStrictlyPosDefKernel_def {Ω : Type*} (k : Ω → Ω → ℝ) :
    IsStrictlyPosDefKernel k =
      ((∀ x y, k x y = k y x) ∧
        ∀ (n : ℕ) (pts : Fin n → Ω), Function.Injective pts →
          (Matrix.of fun i j ↦ k (pts i) (pts j)).PosDef) := rfl

@[simp, grind =]
theorem isStrictlyPosDefKernel_iff {Ω : Type*} {k : Ω → Ω → ℝ} :
    IsStrictlyPosDefKernel k ↔
      (∀ x y, k x y = k y x) ∧
        ∀ (n : ℕ) (pts : Fin n → Ω), Function.Injective pts →
          (Matrix.of fun i j ↦ k (pts i) (pts j)).PosDef := Iff.rfl

/-- `RKHS.IsStrictlyPosDefKernel` coincides over `ℝ` with `Matrix.IsStrictlyPosDef`. -/
theorem isStrictlyPosDefKernel_iff_matrixIsStrictlyPosDef {Ω : Type*} {k : Ω → Ω → ℝ} :
    IsStrictlyPosDefKernel k ↔ Matrix.IsStrictlyPosDef k := by
  rw [isStrictlyPosDefKernel_iff, Matrix.isStrictlyPosDef_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hsym
    ext x y
    simpa using hsym y x
  · intro hH x y
    simpa using hH.apply y x

/-- Symmetry of a strictly positive definite real kernel. -/
theorem IsStrictlyPosDefKernel.symm {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) (x y : Ω) : k x y = k y x :=
  hk.1 x y

/-- Positive definiteness of the finite nodal Gram matrix on pairwise distinct points. -/
theorem IsStrictlyPosDefKernel.posDef {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) {n : ℕ} {pts : Fin n → Ω} (hpts : Function.Injective pts) :
    (Matrix.of fun i j ↦ k (pts i) (pts j)).PosDef :=
  hk.2 n pts hpts

/-- Every nodal Gram matrix of a strictly positive definite kernel on pairwise distinct points is
invertible. -/
theorem IsStrictlyPosDefKernel.isUnit {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) {n : ℕ} {pts : Fin n → Ω} (hpts : Function.Injective pts) :
    IsUnit (Matrix.of fun i j ↦ k (pts i) (pts j)) :=
  (hk.posDef hpts).isUnit

/-- Every diagonal entry `k x x` of a strictly positive definite kernel is strictly positive. -/
theorem IsStrictlyPosDefKernel.diag_pos {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) (x : Ω) : 0 < k x x :=
  (isStrictlyPosDefKernel_iff_matrixIsStrictlyPosDef.mp hk).diag_pos x

/-- Every strictly positive definite real kernel `k : Ω → Ω → ℝ` is positive semidefinite
(`Matrix.PosSemidef k`). -/
theorem IsStrictlyPosDefKernel.posSemidef {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) : Matrix.PosSemidef k :=
  (isStrictlyPosDefKernel_iff_matrixIsStrictlyPosDef.mp hk).posSemidef

/-- **Moore–Aronszajn existence for strictly positive definite kernels**: every strictly positive
definite kernel `k : Ω → Ω → ℝ` is realized as the reproducing kernel
(`∀ x y, kernel H x y 1 = k x y`) of a complete real scalar reproducing kernel Hilbert space `H`
on `Ω`. -/
theorem IsStrictlyPosDefKernel.exists_rkhs {Ω : Type u} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Ω ℝ),
      ∀ x y : Ω, RKHS.kernel H x y 1 = k x y :=
  ((TauCeti.posSemidef_feature_rkhs_tfae (𝕜 := ℝ) k).out 1 4).mp hk.posSemidef

private lemma scalar_kernel_eq_of_apply_one_eq {Ω H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]
    {k : Ω → Ω → ℝ}
    (h₁ : ∀ x y : Ω, RKHS.kernel H₁ x y 1 = k x y)
    (h₂ : ∀ x y : Ω, RKHS.kernel H₂ x y 1 = k x y) :
    RKHS.kernel H₁ = RKHS.kernel H₂ := by
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun c ↦ ?_
  have hc₁ : RKHS.kernel H₁ x y c = c * RKHS.kernel H₁ x y 1 := by
    simpa using (RKHS.kernel H₁ x y).map_smul c (1 : ℝ)
  have hc₂ : RKHS.kernel H₂ x y c = c * RKHS.kernel H₂ x y 1 := by
    simpa using (RKHS.kernel H₂ x y).map_smul c (1 : ℝ)
  rw [hc₁, hc₂, h₁ x y, h₂ x y]

/-- **Moore–Aronszajn uniqueness for real scalar RKHSs**: any two complete real scalar reproducing
kernel Hilbert spaces `H₁` and `H₂` on `Ω` with the same scalar reproducing kernel `k` admit a
unique linear isometry equivalence `U : H₁ ≃ₗᵢ[ℝ] H₂` preserving all point evaluations. -/
theorem existsUnique_linearIsometryEquiv_coe_eq_of_scalar_kernel_eq
    {Ω H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]
    {k : Ω → Ω → ℝ}
    (h₁ : ∀ x y : Ω, RKHS.kernel H₁ x y 1 = k x y)
    (h₂ : ∀ x y : Ω, RKHS.kernel H₂ x y 1 = k x y) :
    ∃! U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ (f₁ : H₁) (x : Ω), U f₁ x = f₁ x := by
  have hker : RKHS.kernel H₁ = RKHS.kernel H₂ := scalar_kernel_eq_of_apply_one_eq h₁ h₂
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_coe_eq_iff_kernel_eq.mpr hker
  refine ⟨U, hU, fun U' hU' ↦ LinearIsometryEquiv.ext fun f₁ ↦ RKHS.ext fun x ↦ ?_⟩
  rw [hU' f₁ x, hU f₁ x]

/-- **Moore–Aronszajn existence and canonical isometric uniqueness** for strictly positive definite
kernels `k : Ω → Ω → ℝ`: `k` generates a complete real scalar RKHS on `Ω`, unique up to a unique
evaluation-preserving linear isometry equivalence. -/
theorem moore_aronszajn_strictlyPosDefKernel {Ω : Type u} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H Ω ℝ),
        ∀ x y : Ω, RKHS.kernel H x y 1 = k x y) ∧
      ∀ (H₁ H₂ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
        [RKHS ℝ H₁ Ω ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
        [RKHS ℝ H₂ Ω ℝ],
        (∀ x y : Ω, RKHS.kernel H₁ x y 1 = k x y) →
        (∀ x y : Ω, RKHS.kernel H₂ x y 1 = k x y) →
        ∃! U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ (f₁ : H₁) (x : Ω), U f₁ x = f₁ x :=
  ⟨hk.exists_rkhs, fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ ↦
    existsUnique_linearIsometryEquiv_coe_eq_of_scalar_kernel_eq h₁ h₂⟩

/-- For a strictly positive definite kernel `k : Ω → Ω → ℝ` and an injective family of centers
`pts : Fin M → Ω`, the kernel translates `j ↦ (fun x ↦ k x (pts j))` are linearly independent over
`ℝ` in `Ω → ℝ`. -/
theorem IsStrictlyPosDefKernel.linearIndependent_kernel_translates {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) {M : ℕ} {pts : Fin M → Ω} (hpts : Function.Injective pts) :
    LinearIndependent ℝ (fun j : Fin M ↦ fun x : Ω ↦ k x (pts j)) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  by_contra hne
  have hα_ne : α ≠ 0 := fun h0 ↦ hne (fun j ↦ by simp [h0])
  let K : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ k (pts i) (pts j)
  have hK : K.PosDef := hk.posDef hpts
  have hmul : K *ᵥ α = 0 := by
    ext i
    have hi := congrFun hα (pts i)
    simpa [K, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
  have hpos := hK.dotProduct_mulVec_pos hα_ne
  rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- Fixed-center kernel model class (`s_X = ∑_{j=1}^M α_j k(·, x_j)`): the `ℝ`-linear subspace of
`Ω → ℝ` consisting of all finite linear combinations of kernel translates centered at `pts`. -/
def kernelSpan {Ω : Type*} (k : Ω → Ω → ℝ) {M : ℕ} (pts : Fin M → Ω) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {s : Ω → ℝ | ∃ α : Fin M → ℝ, s = fun x ↦ ∑ j : Fin M, α j * k x (pts j)}
  zero_mem' := ⟨0, by ext x; simp⟩
  add_mem' := by
    rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
    exact ⟨α + β, by ext x; simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨α, rfl⟩
    exact ⟨c • α, by ext x; simp [mul_assoc, Finset.mul_sum]⟩

/-- Definitional carrier formula for `RKHS.kernelSpan`. -/
theorem kernelSpan_def {Ω : Type*} (k : Ω → Ω → ℝ) {M : ℕ} (pts : Fin M → Ω) :
    (kernelSpan k pts : Set (Ω → ℝ)) =
      {s : Ω → ℝ | ∃ α : Fin M → ℝ, s = fun x ↦ ∑ j : Fin M, α j * k x (pts j)} := rfl

@[simp, grind =]
theorem mem_kernelSpan_iff {Ω : Type*} {k : Ω → Ω → ℝ} {M : ℕ} {pts : Fin M → Ω} {s : Ω → ℝ} :
    s ∈ kernelSpan k pts ↔ ∃ α : Fin M → ℝ, s = fun x ↦ ∑ j : Fin M, α j * k x (pts j) := Iff.rfl

/-- `RKHS.kernelSpan k pts` equals the `ℝ`-linear span of `{x ↦ k x (pts j) | j : Fin M}`. -/
theorem kernelSpan_eq_span {Ω : Type*} (k : Ω → Ω → ℝ) {M : ℕ} (pts : Fin M → Ω) :
    kernelSpan k pts = Submodule.span ℝ (Set.range fun j : Fin M ↦ fun x : Ω ↦ k x (pts j)) := by
  ext s
  rw [mem_kernelSpan_iff, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α, by ext x; simp⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α, by ext x; simp⟩

/-- When `IsStrictlyPosDefKernel k` and `pts : Fin M → Ω` is injective, the coefficient map
`α ↦ (x ↦ ∑ j, α j * k x (pts j))` is a linear isomorphism `(Fin M → ℝ) ≃ₗ[ℝ] kernelSpan k pts`. -/
noncomputable def kernelSpanEquiv {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) {M : ℕ} {pts : Fin M → Ω} (hpts : Function.Injective pts) :
    (Fin M → ℝ) ≃ₗ[ℝ] kernelSpan k pts :=
  let F : (Fin M → ℝ) →ₗ[ℝ] kernelSpan k pts :=
    { toFun := fun α ↦ ⟨fun x ↦ ∑ j : Fin M, α j * k x (pts j), ⟨α, rfl⟩⟩
      map_add' := fun α β ↦ Subtype.ext <| funext fun x ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ Subtype.ext <| funext fun x ↦ by simp [mul_assoc, Finset.mul_sum] }
  LinearEquiv.ofBijective F
    ⟨fun α β hαβ ↦ by
      have hli := hk.linearIndependent_kernel_translates hpts
      rw [Fintype.linearIndependent_iff] at hli
      ext j
      refine sub_eq_zero.mp (hli (α - β) ?_ j)
      ext x
      have hx := congrFun (congrArg Subtype.val hαβ) x
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Pi.zero_apply]
      exact sub_eq_zero.mpr hx,
     fun ⟨s, α, hs⟩ ↦ ⟨α, Subtype.ext hs.symm⟩⟩

@[simp, grind =]
theorem kernelSpanEquiv_apply {Ω : Type*} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) {M : ℕ} {pts : Fin M → Ω} (hpts : Function.Injective pts)
    (α : Fin M → ℝ) (x : Ω) :
    (kernelSpanEquiv hk hpts α : Ω → ℝ) x = ∑ j : Fin M, α j * k x (pts j) := rfl

/-- For a strictly positive definite kernel `k` and `M` pairwise distinct centers `pts : Fin M → Ω`,
the linear model class `RKHS.kernelSpan k pts` has dimension `M` (`Module.rank` equal to `M`). -/
theorem rank_kernelSpan_eq {Ω : Type u} {k : Ω → Ω → ℝ}
    (hk : IsStrictlyPosDefKernel k) {M : ℕ} {pts : Fin M → Ω} (hpts : Function.Injective pts) :
    Module.rank ℝ (kernelSpan k pts) = (M : Cardinal) := by
  have h := (kernelSpanEquiv hk hpts).symm.lift_rank_eq
  rw [Cardinal.lift_uzero, rank_fun', Fintype.card_fin, Cardinal.lift_natCast] at h
  exact h

end StrictlyPosDef

/-! ### 2. Gaussian, Exponential, and Matérn Kernels on `EuclideanSpace ℝ (Fin d)` -/

section ConcreteKernels

/-- Unscaled **Gaussian radial basis kernel** `k_Gaussian(x, y) = exp (-‖x - y‖ ^ 2)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianKernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2)

/-- Definitional formula for `RKHS.gaussianKernel`. -/
theorem gaussianKernel_def (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d x y = Real.exp (-‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem gaussianKernel_apply (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d x y = Real.exp (-‖x - y‖ ^ 2) := rfl

/-- Scaled **Gaussian radial basis kernel** `k_{Gaussian, γ}(x, y) = exp (-γ * ‖x - y‖ ^ 2)` on
`EuclideanSpace ℝ (Fin d)` with precision parameter `γ : ℝ`. -/
noncomputable def scaledGaussianKernel (d : ℕ) (γ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-γ * ‖x - y‖ ^ 2)

/-- Definitional formula for `RKHS.scaledGaussianKernel`. -/
theorem scaledGaussianKernel_def (d : ℕ) (γ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianKernel d γ x y = Real.exp (-γ * ‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem scaledGaussianKernel_apply (d : ℕ) (γ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianKernel d γ x y = Real.exp (-γ * ‖x - y‖ ^ 2) := rfl

/-- At `γ = 1`, `RKHS.scaledGaussianKernel d 1` reduces to `RKHS.gaussianKernel d`. -/
@[simp, grind =]
theorem scaledGaussianKernel_one (d : ℕ) : scaledGaussianKernel d 1 = gaussianKernel d := by
  ext x y
  simp

/-- **Exponential (Laplace) radial basis kernel** `k_exp(x, y) = exp (-‖x - y‖)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def exponentialKernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖)

/-- Definitional formula for `RKHS.exponentialKernel`. -/
theorem exponentialKernel_def (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    exponentialKernel d x y = Real.exp (-‖x - y‖) := rfl

@[simp, grind =]
theorem exponentialKernel_apply (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    exponentialKernel d x y = Real.exp (-‖x - y‖) := rfl

/-- Isotropic **Matérn kernel** `k_{ν, a}(x, y) = Real.maternCorrelation ν a (x - y)` on
`EuclideanSpace ℝ (Fin d)` with smoothness `ν` and inverse length scale `a`. -/
noncomputable def maternKernel (d : ℕ) (ν a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.maternCorrelation ν a (x - y)

/-- Definitional formula for `RKHS.maternKernel`. -/
theorem maternKernel_def (d : ℕ) (ν a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    maternKernel d ν a x y = Real.maternCorrelation ν a (x - y) := rfl

@[simp, grind =]
theorem maternKernel_apply (d : ℕ) (ν a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    maternKernel d ν a x y = Real.maternCorrelation ν a (x - y) := rfl

/-- **Quadratic Matérn kernel** `(1 + c * ‖x - y‖ + (c ^ 2 / 3) * ‖x - y‖ ^ 2) * exp (-c * ‖x - y‖)`
on `EuclideanSpace ℝ (Fin d)` with shape parameter `c` (used in the numerical experiments of
Sections 4.1–4.3). -/
noncomputable def quadraticMaternKernel (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + c * ‖x - y‖ + (c ^ 2 / 3) * ‖x - y‖ ^ 2) * Real.exp (-c * ‖x - y‖)

/-- Definitional formula for `RKHS.quadraticMaternKernel`. -/
theorem quadraticMaternKernel_def (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    quadraticMaternKernel d c x y =
      (1 + c * ‖x - y‖ + (c ^ 2 / 3) * ‖x - y‖ ^ 2) * Real.exp (-c * ‖x - y‖) := rfl

@[simp, grind =]
theorem quadraticMaternKernel_apply (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    quadraticMaternKernel d c x y =
      (1 + c * ‖x - y‖ + (c ^ 2 / 3) * ‖x - y‖ ^ 2) * Real.exp (-c * ‖x - y‖) := rfl

/-- Exact Gaussian convolution-feature factorization of `RKHS.scaledGaussianKernel`: for `0 < γ`,
`scaledGaussianKernel d γ x y` equals the `L²(ℝ^d)` inner product of `Real.maternGaussianFeature`
centered at `x` and `y`. -/
theorem scaledGaussianKernel_eq_integral_maternGaussianFeature_mul (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianKernel d γ x y =
      ∫ z : EuclideanSpace ℝ (Fin d),
        Real.maternGaussianFeature γ 1 x z * Real.maternGaussianFeature γ 1 y z := by
  rw [Real.integral_maternGaussianFeature_mul hγ zero_lt_one zero_lt_one x y,
    Real.maternGaussianKernel_def, Real.maternConvDetFactor_self _ zero_lt_one, one_mul,
    scaledGaussianKernel_def]
  congr 1
  ring

/-- At smoothness `ν = 1 / 2` and scale `a > 0`, `RKHS.maternKernel d (1 / 2) a x y` equals
`exp (-a * ‖x - y‖)`. -/
theorem maternKernel_one_half (d : ℕ) {a : ℝ} (ha : 0 < a) (x y : EuclideanSpace ℝ (Fin d)) :
    maternKernel d (1 / 2) a x y = Real.exp (-a * ‖x - y‖) := by
  rw [maternKernel_def, Real.maternCorrelation_one_half ha]

/-- At smoothness `ν = 1 / 2` and unit scale `a = 1`, `RKHS.maternKernel d (1 / 2) 1` is identically
`RKHS.exponentialKernel d`. -/
theorem maternKernel_one_half_one (d : ℕ) :
    maternKernel d (1 / 2) 1 = exponentialKernel d := by
  ext x y
  rw [maternKernel_one_half d zero_lt_one, exponentialKernel_def, neg_one_mul]

/-- At smoothness `ν = 3 / 2` and scale `a > 0`, `RKHS.maternKernel d (3 / 2) a x y` equals the
linear Matérn kernel `(1 + a * ‖x - y‖) * exp (-a * ‖x - y‖)`. -/
theorem maternKernel_three_halves (d : ℕ) {a : ℝ} (ha : 0 < a) (x y : EuclideanSpace ℝ (Fin d)) :
    maternKernel d (3 / 2) a x y = (1 + a * ‖x - y‖) * Real.exp (-a * ‖x - y‖) := by
  rw [maternKernel_def, Real.maternCorrelation_three_halves ha]

/-- At smoothness `ν = 5 / 2` and scale `c > 0`, `RKHS.maternKernel d (5 / 2) c` is identically
`RKHS.quadraticMaternKernel d c`. -/
theorem maternKernel_five_halves (d : ℕ) {c : ℝ} (hc : 0 < c) :
    maternKernel d (5 / 2) c = quadraticMaternKernel d c := by
  ext x y
  rw [maternKernel_def, quadraticMaternKernel_def]
  by_cases hxy : x - y = 0
  · simp [hxy]
  · rw [Real.maternCorrelation_of_ne_zero _ _ hxy]
    set r : ℝ := c * ‖x - y‖
    have hr : 0 < r := mul_pos hc (norm_pos_iff.mpr hxy)
    have hb52 : Real.besselK (5 / 2) r =
        Real.sqrt (π / (2 * r)) * Real.exp (-r) * (1 + 3 / r + 3 / r ^ 2) := by
      have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hr
      rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by ring, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring,
        show 2 * (3 / 2 : ℝ) = 3 by ring, Real.besselK_one_half hr,
        Real.besselK_three_halves hr] at hrec
      have hlin : Real.besselK (5 / 2) r =
          Real.sqrt (π / (2 * r)) * Real.exp (-r) +
            3 / r * (Real.sqrt (π / (2 * r)) * Real.exp (-r) * (1 + 1 / r)) := by linarith
      rw [hlin]
      field_simp [hr.ne']
      ring
    have hγ : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt π / 4 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have h2 : (2 : ℝ) ^ (1 - (5 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 5 / 2 = -(1 + 1 / 2) by ring, Real.rpow_neg zero_le_two,
        Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hr52 : r ^ (5 / 2 : ℝ) = r ^ 2 * Real.sqrt r := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by ring, Real.rpow_add hr, Real.rpow_two,
        ← Real.sqrt_eq_rpow]
    rw [hb52, hγ, h2, hr52]
    have hsq : ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt r *
        Real.sqrt (π / (2 * r))) ^ 2 = (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, inv_pow, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hr.le,
        Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, hr.ne']
      ring
    have hpos : 0 < (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt r *
        Real.sqrt (π / (2 * r)) := by positivity
    have hprod : (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt r *
        Real.sqrt (π / (2 * r)) = 1 / 3 :=
      (sq_eq_sq₀ hpos.le (by positivity)).mp hsq
    have hrmul : (1 / 3 : ℝ) * r ^ 2 * (1 + 3 / r + 3 / r ^ 2) =
        1 + c * ‖x - y‖ + c ^ 2 / 3 * ‖x - y‖ ^ 2 := by
      dsimp only [r]
      field_simp [hr.ne', hc.ne', (norm_pos_iff.mpr hxy).ne']
      ring
    calc (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * (r ^ 2 * Real.sqrt r) *
          (Real.sqrt (π / (2 * r)) * Real.exp (-r) * (1 + 3 / r + 3 / r ^ 2))
        = ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt r *
            Real.sqrt (π / (2 * r))) * r ^ 2 * (1 + 3 / r + 3 / r ^ 2) * Real.exp (-r) := by ring
      _ = (1 + c * ‖x - y‖ + c ^ 2 / 3 * ‖x - y‖ ^ 2) * Real.exp (-c * ‖x - y‖) := by
          rw [hprod, hrmul]
          simp [r, neg_mul]

/-- Inverse-gamma Gaussian scale mixture representation of `RKHS.maternKernel`: for `0 < ν` and
`0 < a`, `maternKernel d ν a x y` is the integral against `Real.maternMixingDensity ν` of
`scaledGaussianKernel d (t * a ^ 2 / (2 * ν)) x y` over `t ∈ (0, ∞)`. -/
theorem maternKernel_eq_integral_scaledGaussianKernel (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin d)) :
    maternKernel d ν a x y =
      ∫ t in Ioi (0 : ℝ),
        scaledGaussianKernel d (t * a ^ 2 / (2 * ν)) x y * Real.maternMixingDensity ν t := by
  have hm_eq : maternKernel d ν a x y =
      Real.maternProfile ν (a * ‖x - y‖ / Real.sqrt (2 * ν)) := by
    rw [maternKernel_def]
    by_cases hxy : x - y = 0
    · simp [hxy]
    · have hpos : 0 < a * ‖x - y‖ := mul_pos ha (norm_pos_iff.mpr hxy)
      have hs : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (by positivity)
      have hr_ne : a * ‖x - y‖ / Real.sqrt (2 * ν) ≠ 0 := div_ne_zero hpos.ne' hs.ne'
      rw [Real.maternCorrelation_of_ne_zero ν a hxy, Real.maternProfile_of_ne_zero ν hr_ne,
        abs_of_pos (div_pos hpos hs), mul_div_cancel₀ _ hs.ne']
  rw [hm_eq, Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [scaledGaussianKernel_def]
  congr 1
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ν)]
  field_simp [hν.ne']

/-- For every dimension `d : ℕ` and precision `0 < γ`, the scaled Gaussian kernel
`RKHS.scaledGaussianKernel d γ` is strictly positive definite on `EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyPosDefKernel_scaledGaussianKernel (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsStrictlyPosDefKernel (scaledGaussianKernel d γ) := by
  let V := EuclideanSpace ℝ (Fin d)
  have hF_eq : (fun v : V ↦ (Real.exp (-γ * ‖v‖ ^ 2) : ℂ)) =
      fun v : V ↦ Complex.exp (-(γ * ‖v‖ ^ 2 : ℝ)) := by
    ext v
    rw [Complex.ofReal_exp, neg_mul, Complex.ofReal_neg]
  have hpsd : Matrix.PosSemidef (fun a b : V ↦ (Real.exp (-γ * ‖a - b‖ ^ 2) : ℂ)) := by
    simpa [Complex.ofReal_exp, neg_mul] using TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := V) hγ.le
  have hsub : TauCeti.IsPositiveDefiniteSub (fun v : V ↦ (Real.exp (-γ * ‖v‖ ^ 2) : ℂ)) :=
    TauCeti.IsPositiveDefiniteSub.of_posSemidef hpsd
  have hcont : Continuous (fun v : V ↦ (Real.exp (-γ * ‖v‖ ^ 2) : ℂ)) := by
    rw [hF_eq]
    exact TauCeti.continuous_cexp_neg_mul_sq_norm γ
  have hint : Integrable (fun v : V ↦ (Real.exp (-γ * ‖v‖ ^ 2) : ℂ)) := by
    rw [hF_eq]
    exact TauCeti.integrable_cexp_neg_mul_sq_norm hγ
  have hstrict : TauCeti.IsStrictlyPositiveDefiniteSub
      (fun v : V ↦ (Real.exp (-γ * ‖v‖ ^ 2) : ℂ)) :=
    hsub.isStrictlyPositiveDefiniteSub_of_integrable hcont hint ⟨0, by simp⟩
  rw [isStrictlyPosDefKernel_iff_matrixIsStrictlyPosDef,
    ← Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)]
  exact TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hstrict

/-- For every dimension `d : ℕ`, the Gaussian kernel `RKHS.gaussianKernel d` is strictly positive
definite on `EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyPosDefKernel_gaussianKernel (d : ℕ) :
    IsStrictlyPosDefKernel (gaussianKernel d) := by
  rw [← scaledGaussianKernel_one d]
  exact isStrictlyPosDefKernel_scaledGaussianKernel d zero_lt_one

/-- For every dimension `d : ℕ`, smoothness `0 < ν`, and inverse length scale `0 < a`, the isotropic
Matérn kernel `RKHS.maternKernel d ν a` is strictly positive definite on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyPosDefKernel_maternKernel (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    IsStrictlyPosDefKernel (maternKernel d ν a) := by
  let V := EuclideanSpace ℝ (Fin d)
  have hsub : TauCeti.IsPositiveDefiniteSub (fun h : V ↦ (Real.maternCorrelation ν a h : ℂ)) :=
    Real.isPositiveDefiniteSub_maternCorrelation hν ha
  have hcont : Continuous (fun h : V ↦ (Real.maternCorrelation ν a h : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation hν ha)
  have hint : Integrable (fun h : V ↦ (Real.maternCorrelation ν a h : ℂ)) :=
    (Real.integrable_maternCorrelation hν ha).ofReal
  have hstrict : TauCeti.IsStrictlyPositiveDefiniteSub
      (fun h : V ↦ (Real.maternCorrelation ν a h : ℂ)) :=
    hsub.isStrictlyPositiveDefiniteSub_of_integrable hcont hint ⟨0, by simp⟩
  rw [isStrictlyPosDefKernel_iff_matrixIsStrictlyPosDef,
    ← Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)]
  exact TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hstrict

/-- For every dimension `d : ℕ`, the exponential kernel `RKHS.exponentialKernel d` is strictly
positive definite on `EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyPosDefKernel_exponentialKernel (d : ℕ) :
    IsStrictlyPosDefKernel (exponentialKernel d) := by
  rw [← maternKernel_one_half_one d]
  exact isStrictlyPosDefKernel_maternKernel d (by norm_num) zero_lt_one

/-- For every dimension `d : ℕ` and shape parameter `0 < c`, the quadratic Matérn kernel
`RKHS.quadraticMaternKernel d c` is strictly positive definite on `EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyPosDefKernel_quadraticMaternKernel (d : ℕ) {c : ℝ} (hc : 0 < c) :
    IsStrictlyPosDefKernel (quadraticMaternKernel d c) := by
  rw [← maternKernel_five_halves d hc]
  exact isStrictlyPosDefKernel_maternKernel d (by norm_num) hc

namespace TauCeti
export PaperLib (RealFracSobolev)
end TauCeti

/-- **Fractional Sobolev `H^{(d+1)/2}(ℝ^d)` norm equivalence for the exponential kernel RKHS**:
any complete real scalar RKHS `H` on `EuclideanSpace ℝ (Fin d)` whose reproducing kernel is
`RKHS.exponentialKernel d` admits a continuous linear equivalence onto
`TauCeti.RealFracSobolev (EuclideanSpace ℝ (Fin d)) (((d : ℝ) + 1) / 2)` agreeing almost everywhere
with point evaluation and satisfying explicit two-sided norm bounds. -/
theorem exists_continuousLinearEquiv_realFracSobolev_exponentialKernel (d : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (hker : ∀ x y : EuclideanSpace ℝ (Fin d), RKHS.kernel H x y 1 = exponentialKernel d x y) :
    ∃ e : H ≃L[ℝ] TauCeti.RealFracSobolev (EuclideanSpace ℝ (Fin d)) (((d : ℝ) + 1) / 2),
      (∀ f : H, ((e f).toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑f) ∧
      (∀ f : H, Real.maternNormLowerConst d (1 / 2) 1 * ‖e f‖ ≤ ‖f‖) ∧
      (∀ f : H, ‖f‖ ≤ Real.maternNormUpperConst d (1 / 2) 1 * ‖e f‖) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hord : (1 / 2 : ℝ) + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 =
      ((d : ℝ) + 1) / 2 := by rw [hfin]; ring
  have hker' : ∀ x y : EuclideanSpace ℝ (Fin d),
      RKHS.kernel H x y 1 = 1 * Real.maternCorrelation (1 / 2) 1 (x - y) := fun x y ↦ by
    rw [one_mul, ← maternKernel_def, maternKernel_one_half_one, hker x y]
  obtain ⟨e, he_coe, he_low, he_high⟩ :=
    Real.exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_mul_matern
      (E := EuclideanSpace ℝ (Fin d)) (H := H) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      zero_lt_one hker'
  simp only [Real.sqrt_one, inv_one, one_mul, hfin] at he_low he_high
  have hae : ∀ f : H, ((e f).toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑f := fun f ↦ by
    filter_upwards [Real.toLp_ae_eq_maternContinuousRep
      (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (e f)] with x hx
    rw [hx, ← he_coe f x]
  exact hord ▸ ⟨e, hae, he_low, he_high⟩

end ConcreteKernels

end Papers.arxiv_2402_01402.RKHS
