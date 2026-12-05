module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Philipp, Manuel Schaller, Karl
   Worthmann, Sebastian Peitz, Feliks Nüske, "Invariance of Gaussian RKHSs under Koopman
   operators of stochastic differential equations with constant matrix coefficients",
   arXiv:2405.14429, https://arxiv.org/abs/2405.14429. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.PositiveDefinite.MercerTrace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Reproducing Kernel Hilbert Space Inclusions and One-Dimensional Gaussian Kernels

This module formalizes the scalar kernel Loewner partial order, Aronszajn's inclusion and bounded
embedding equivalences for scalar reproducing kernel Hilbert spaces, tensor-product and
finite-product kernel order monotonicity, and sharp one-dimensional Gaussian kernel inclusion and
strict non-inclusion results under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_14429.KernelLoewnerLe`: the Loewner partial order `k₁ ≼ k₂` on real scalar
  kernels (`Matrix.PosSemidef (k₂ - k₁)`), together with quadratic-form, order, scaling, and
  pullback lemmas.
* `Papers.arxiv_2405_14429.rkhsSubset`, `Papers.arxiv_2405_14429.rkhsContEmbedded`,
  `Papers.arxiv_2405_14429.rkhsContEmbeddedBound`: set-theoretic and continuous embeddings
  between scalar reproducing kernel Hilbert spaces, with Aronszajn's inclusion equivalences
  `rkhsSubset_iff_rkhsContEmbedded` and `rkhsContEmbeddedBound_iff_kernelLoewnerLe`.
* `Papers.arxiv_2405_14429.tensorKernel`,
  `Papers.arxiv_2405_14429.kernelLoewnerLe_tensorKernel`,
  `Papers.arxiv_2405_14429.kernelLoewnerLe_piKernel`: tensor-product and finite-product kernels
  and monotonicity of the Loewner order under tensor products.
* `Papers.arxiv_2405_14429.gaussianKernelReal`, `Papers.arxiv_2405_14429.GaussianRKHSReal`,
  `Papers.arxiv_2405_14429.kernelLoewnerLe_gaussianKernelReal_of_ge`,
  `Papers.arxiv_2405_14429.gaussianRKHSReal_contEmbeddedBound_of_ge`,
  `Papers.arxiv_2405_14429.not_exists_kernelLoewnerLe_gaussianKernelReal_of_lt`: one-dimensional
  Gaussian kernels, sharp inclusion bounds for `σ₂ ≤ σ₁`, and strict non-inclusion for `σ₁ < σ₂`.

## Source correspondence

* Section 2 notation (`main.tex`, lines 347–352):
  `KernelLoewnerLe`, `rkhsContEmbedded`, `rkhsContEmbeddedBound`.
* Section 3, Lemma 3.2 (`\label{l:ist_bekannt}`, lines 375–380) and converse (line 406):
  `gaussianKernelReal`, `GaussianRKHSReal`, `kernelLoewnerLe_gaussianKernelReal_of_ge`,
  `gaussianRKHSReal_contEmbeddedBound_of_ge`,
  `exists_gaussianRKHSReal_coe_eq_and_norm_le_of_ge`,
  `not_exists_kernelLoewnerLe_gaussianKernelReal_of_lt`.
* Appendix A, Theorem A.1 (`\label{t:aronszajn}`, lines 833–835) and Lemma A.2
  (`\label{l:tensor}`, lines 843–871):
  `rkhsSubset_iff_rkhsContEmbedded`, `rkhsContEmbeddedBound_iff_kernelLoewnerLe`, `tensorKernel`,
  `posSemidef_tensorKernel`, `kernelLoewnerLe_tensorKernel`, `kernelLoewnerLe_piKernel`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Matrix
open scoped MatrixOrder RealInnerProductSpace Topology ComplexOrder

namespace Papers.arxiv_2405_14429

/-! ### Scalar kernel Loewner order and Aronszajn continuous embeddings -/

/-- The Loewner order `k₁ ≼ k₂` on real-valued scalar kernels `X → X → ℝ`, defined by positive
semidefiniteness of the difference kernel `k₂ - k₁`. -/
def KernelLoewnerLe {X : Type*} (k₁ k₂ : X → X → ℝ) : Prop := Matrix.PosSemidef (k₂ - k₁)

/-- Explicit formula for `KernelLoewnerLe`. -/
theorem kernelLoewnerLe_def {X : Type*} (k₁ k₂ : X → X → ℝ) :
    KernelLoewnerLe k₁ k₂ = Matrix.PosSemidef (k₂ - k₁) := by rfl

/-- Unfolding equivalence for `KernelLoewnerLe`. -/
@[simp, grind =]
theorem kernelLoewnerLe_iff {X : Type*} {k₁ k₂ : X → X → ℝ} :
    KernelLoewnerLe k₁ k₂ ↔ Matrix.PosSemidef (k₂ - k₁) := by rfl

/-- Quadratic-form characterization of `KernelLoewnerLe` for symmetric real kernels `k₁` and `k₂`.
-/
theorem kernelLoewnerLe_iff_sum_le {X : Type*} {k₁ k₂ : X → X → ℝ}
    (hk₁ : ∀ x y, k₁ x y = k₁ y x) (hk₂ : ∀ x y, k₂ x y = k₂ y x) :
    KernelLoewnerLe k₁ k₂ ↔ ∀ (m : ℕ) (α : Fin m → ℝ) (x : Fin m → X),
      ∑ i, ∑ j, α i * α j * k₁ (x i) (x j) ≤ ∑ i, ∑ j, α i * α j * k₂ (x i) (x j) := by
  rw [kernelLoewnerLe_iff, TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  constructor
  · rintro ⟨_, hpos⟩ m α x
    have h := hpos x α
    simp only [star_trivial, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
      sub_nonneg] at h
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring).le.trans
      (h.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring).le)
  · refine fun hle ↦ ⟨fun a b ↦ by simp [hk₁ a b, hk₂ a b], fun {ι} _ v α ↦ ?_⟩
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have h := hle (Fintype.card ι) (fun i ↦ α (e i)) (fun i ↦ v (e i))
    have hrew (k : X → X → ℝ) : (∑ i, ∑ j, α (e i) * α (e j) * k (v (e i)) (v (e j))) =
        ∑ i : ι, ∑ j : ι, α i * k (v i) (v j) * α j := by
      rw [e.sum_comp (fun i : ι ↦ ∑ j, α i * α (e j) * k (v i) (v (e j)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [e.sum_comp (fun j : ι ↦ α i * α j * k (v i) (v j))]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew k₁, hrew k₂] at h
    have hsub : (∑ i : ι, ∑ j : ι, star (α i) * (k₂ - k₁) (v i) (v j) * α j) =
        (∑ i : ι, ∑ j : ι, α i * k₂ (v i) (v j) * α j) -
          ∑ i : ι, ∑ j : ι, α i * k₁ (v i) (v j) * α j := by
      simp_rw [star_trivial, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    linarith

/-- Reflexivity of the kernel Loewner order `KernelLoewnerLe`. -/
theorem KernelLoewnerLe.refl {X : Type*} (k : X → X → ℝ) : KernelLoewnerLe k k := by
  rw [kernelLoewnerLe_iff, sub_self]; exact Matrix.PosSemidef.zero

/-- Transitivity of the kernel Loewner order `KernelLoewnerLe`. -/
theorem KernelLoewnerLe.trans {X : Type*} {k₁ k₂ k₃ : X → X → ℝ}
    (h₁₂ : KernelLoewnerLe k₁ k₂) (h₂₃ : KernelLoewnerLe k₂ k₃) : KernelLoewnerLe k₁ k₃ := by
  rw [kernelLoewnerLe_iff] at h₁₂ h₂₃ ⊢
  exact (show k₃ - k₁ = (k₃ - k₂) + (k₂ - k₁) by abel) ▸ h₂₃.add h₁₂

/-- Antisymmetry of the kernel Loewner order `KernelLoewnerLe`. -/
theorem KernelLoewnerLe.antisymm {X : Type*} {k₁ k₂ : X → X → ℝ}
    (h₁₂ : KernelLoewnerLe k₁ k₂) (h₂₁ : KernelLoewnerLe k₂ k₁) : k₁ = k₂ := by
  change (Matrix.of k₁ : Matrix X X ℝ) = Matrix.of k₂
  exact le_antisymm (Matrix.le_iff.mpr h₁₂) (Matrix.le_iff.mpr h₂₁)

/-- Scaling both kernels by a nonnegative real scalar preserves `KernelLoewnerLe`. -/
theorem KernelLoewnerLe.smul_of_nonneg {X : Type*} {k₁ k₂ : X → X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : KernelLoewnerLe k₁ k₂) : KernelLoewnerLe (c • k₁) (c • k₂) := by
  rw [kernelLoewnerLe_iff, ← smul_sub]; exact h.smul hc

/-- Pulling back both kernels along a map `φ : Y → X` preserves `KernelLoewnerLe`. -/
theorem KernelLoewnerLe.comp {X Y : Type*} {k₁ k₂ : X → X → ℝ} (φ : Y → X)
    (h : KernelLoewnerLe k₁ k₂) :
    KernelLoewnerLe (fun x y ↦ k₁ (φ x) (φ y)) (fun x y ↦ k₂ (φ x) (φ y)) :=
  h.submatrix φ

/-- Set-theoretic inclusion `H₁ ⊂ H₂` of scalar reproducing kernel Hilbert spaces over `X`. -/
def rkhsSubset (X H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] : Prop :=
  ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁

/-- Explicit formula for `rkhsSubset`. -/
theorem rkhsSubset_def (X H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] :
    rkhsSubset X H₁ H₂ = (∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) := by rfl

/-- Unfolding equivalence for `rkhsSubset`. -/
@[simp, grind =]
theorem rkhsSubset_iff {X H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] :
    rkhsSubset X H₁ H₂ ↔ ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁ := by rfl

/-- Continuous embedding `H₁ ↪ H₂` of scalar reproducing kernel Hilbert spaces over `X`. -/
def rkhsContEmbedded (X H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] : Prop :=
  ∃ T : H₁ →L[ℝ] H₂, ∀ f₁ : H₁, ⇑(T f₁) = ⇑f₁

/-- Explicit formula for `rkhsContEmbedded`. -/
theorem rkhsContEmbedded_def (X H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] :
    rkhsContEmbedded X H₁ H₂ = (∃ T : H₁ →L[ℝ] H₂, ∀ f₁ : H₁, ⇑(T f₁) = ⇑f₁) := by rfl

/-- Unfolding equivalence for `rkhsContEmbedded`. -/
@[simp, grind =]
theorem rkhsContEmbedded_iff {X H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] :
    rkhsContEmbedded X H₁ H₂ ↔ ∃ T : H₁ →L[ℝ] H₂, ∀ f₁ : H₁, ⇑(T f₁) = ⇑f₁ := by rfl

/-- Continuous embedding `H₁ ↪ H₂` of scalar reproducing kernel Hilbert spaces with operator-norm
bound `‖T‖ ≤ c`. -/
def rkhsContEmbeddedBound (X H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ]
    (c : ℝ) : Prop :=
  ∃ T : H₁ →L[ℝ] H₂, (∀ f₁ : H₁, ⇑(T f₁) = ⇑f₁) ∧ ‖T‖ ≤ c

/-- Explicit formula for `rkhsContEmbeddedBound`. -/
theorem rkhsContEmbeddedBound_def (X H₁ H₂ : Type*) [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [RKHS ℝ H₂ X ℝ] (c : ℝ) :
    rkhsContEmbeddedBound X H₁ H₂ c =
      (∃ T : H₁ →L[ℝ] H₂, (∀ f₁ : H₁, ⇑(T f₁) = ⇑f₁) ∧ ‖T‖ ≤ c) := by rfl

/-- Unfolding equivalence for `rkhsContEmbeddedBound`. -/
@[simp, grind =]
theorem rkhsContEmbeddedBound_iff {X H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [RKHS ℝ H₂ X ℝ] {c : ℝ} :
    rkhsContEmbeddedBound X H₁ H₂ c ↔
      ∃ T : H₁ →L[ℝ] H₂, (∀ f₁ : H₁, ⇑(T f₁) = ⇑f₁) ∧ ‖T‖ ≤ c := by rfl

/-- `rkhsContEmbedded X H₁ H₂` is equivalent to set-theoretic inclusion together with a positive
norm-comparison constant `K > 0` such that `‖f₂‖ ≤ K * ‖f₁‖` whenever `⇑f₂ = ⇑f₁`. -/
theorem rkhsContEmbedded_iff_subset_and_exists_pos_norm_le {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RKHS ℝ H₂ X ℝ] :
    rkhsContEmbedded X H₁ H₂ ↔ (∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) ∧
      ∃ K > 0, ∀ (f₁ : H₁) (f₂ : H₂), ⇑f₂ = ⇑f₁ → ‖f₂‖ ≤ K * ‖f₁‖ := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun f₁ ↦ ⟨T f₁, hT f₁⟩, ⟨‖T‖ + 1, by positivity, fun f₁ f₂ hf ↦ ?_⟩⟩
    rw [RKHS.ext fun x ↦ congrFun (hf.trans (hT f₁).symm) x]
    exact (T.le_opNorm f₁).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f₁))
  · rintro ⟨hinc, K, _, hbound⟩
    choose L hL using hinc
    let L_lin : H₁ →ₗ[ℝ] H₂ :=
      { toFun := L
        map_add' := fun f g ↦ RKHS.ext fun x ↦ by simp [hL]
        map_smul' := fun r f ↦ RKHS.ext fun x ↦ by simp [hL] }
    exact ⟨L_lin.mkContinuous K fun f₁ ↦ hbound f₁ (L f₁) (hL f₁), fun f₁ ↦ hL f₁⟩

private lemma posSemidef_positiveDefiniteKernelOperator_iff {X : Type*} {K : X → X → ℝ} :
    (TauCeti.positiveDefiniteKernelOperator K).PosSemidef ↔ Matrix.PosSemidef K := by
  refine ⟨fun hOp ↦ ?_, TauCeti.posSemidef_positiveDefiniteKernelOperator⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef := ⟨hOp⟩
  refine (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
    (H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) fun x y ↦ ?_).1
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

private lemma kernel_eq_positiveDefiniteKernelOperator {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) :
    RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator k := by
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ?_
  conv_lhs => rw [show z = z • (1 : ℝ) by simp, map_smul, hk x y]
  simp [mul_comm]

/-- **Aronszajn's closed-graph inclusion theorem** for scalar reproducing kernel Hilbert spaces. -/
theorem rkhsSubset_iff_rkhsContEmbedded {X H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ] :
    rkhsSubset X H₁ H₂ ↔ rkhsContEmbedded X H₁ H₂ := by
  rw [rkhsSubset_iff, rkhsContEmbedded_iff, RKHS.forall_exists_coe_eq_iff_exists_posSemidef]
  refine ⟨fun ⟨c, hc, hpsd⟩ ↦ ?_, fun ⟨T, hT⟩ ↦
    ⟨‖T‖, norm_nonneg T, (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef
      (norm_nonneg T)).mp ⟨T, fun f₁ x ↦ congrFun (hT f₁) x, le_rfl⟩⟩⟩
  obtain ⟨T, hT, _⟩ := (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
  exact ⟨T, fun f₁ ↦ funext (hT f₁)⟩

/-- **Aronszajn's bounded inclusion theorem** for scalar reproducing kernel Hilbert spaces
(`c ≥ 0`): `rkhsContEmbeddedBound X H₁ H₂ c` holds if and only if `k₁ ≼ c² • k₂` in the Loewner
order. -/
theorem rkhsContEmbeddedBound_iff_kernelLoewnerLe {X H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {k₁ k₂ : X → X → ℝ} (hk₁ : ∀ x y, RKHS.kernel H₁ x y 1 = k₁ x y)
    (hk₂ : ∀ x y, RKHS.kernel H₂ x y 1 = k₂ x y) {c : ℝ} (hc : 0 ≤ c) :
    rkhsContEmbeddedBound X H₁ H₂ c ↔ KernelLoewnerLe k₁ ((c ^ 2) • k₂) := by
  have heq : (c ^ 2) • RKHS.kernel H₂ - RKHS.kernel H₁ =
      TauCeti.positiveDefiniteKernelOperator ((c ^ 2) • k₂ - k₁) := by
    rw [kernel_eq_positiveDefiniteKernelOperator hk₁, kernel_eq_positiveDefiniteKernelOperator hk₂]
    exact Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [sub_mul, mul_assoc]
  rw [rkhsContEmbeddedBound_iff, kernelLoewnerLe_iff,
    ← posSemidef_positiveDefiniteKernelOperator_iff, ← heq]
  exact (exists_congr fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h f₁ x ↦ congrFun (h f₁) x, fun h f₁ ↦ funext (h f₁)⟩).trans
    (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef hc)

/-- Strict-positivity (`c > 0`) specialization of `rkhsContEmbeddedBound_iff_kernelLoewnerLe`. -/
theorem rkhsContEmbeddedBound_iff_kernelLoewnerLe_of_pos {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {k₁ k₂ : X → X → ℝ} (hk₁ : ∀ x y, RKHS.kernel H₁ x y 1 = k₁ x y)
    (hk₂ : ∀ x y, RKHS.kernel H₂ x y 1 = k₂ x y) {c : ℝ} (hc : 0 < c) :
    rkhsContEmbeddedBound X H₁ H₂ c ↔ KernelLoewnerLe k₁ ((c ^ 2) • k₂) :=
  rkhsContEmbeddedBound_iff_kernelLoewnerLe hk₁ hk₂ hc.le

/-- Continuous embedding `rkhsContEmbedded X H₁ H₂` holds if and only if `k₁ ≼ α • k₂` for some
strictly positive scalar `α > 0`. -/
theorem rkhsContEmbedded_iff_exists_pos_kernelLoewnerLe {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {k₁ k₂ : X → X → ℝ} (hk₁ : ∀ x y, RKHS.kernel H₁ x y 1 = k₁ x y)
    (hk₂ : ∀ x y, RKHS.kernel H₂ x y 1 = k₂ x y) :
    rkhsContEmbedded X H₁ H₂ ↔ ∃ α : ℝ, 0 < α ∧ KernelLoewnerLe k₁ (α • k₂) := by
  constructor
  · rintro ⟨T, hT⟩
    have hc : 0 < ‖T‖ + 1 := by positivity
    exact ⟨(‖T‖ + 1) ^ 2, sq_pos_of_pos hc,
      (rkhsContEmbeddedBound_iff_kernelLoewnerLe hk₁ hk₂ hc.le).mp ⟨T, hT, by linarith⟩⟩
  · rintro ⟨α, hα, hle⟩
    have hle' : KernelLoewnerLe k₁ ((Real.sqrt α ^ 2) • k₂) := by rwa [Real.sq_sqrt hα.le]
    obtain ⟨T, hT, _⟩ :=
      (rkhsContEmbeddedBound_iff_kernelLoewnerLe hk₁ hk₂ (Real.sqrt_nonneg α)).mpr hle'
    exact ⟨T, hT⟩

/-! ### Tensor product and finite product of scalar kernels -/

/-- Tensor product `(k_X ⊗ k_Y)((x, y), (x', y')) = k_X(x, x') * k_Y(y, y')` of two scalar kernels
on `X` and `Y`. -/
def tensorKernel {X Y : Type*} (kX : X → X → ℝ) (kY : Y → Y → ℝ) (p q : X × Y) : ℝ :=
  kX p.1 q.1 * kY p.2 q.2

/-- Explicit formula for `tensorKernel`. -/
theorem tensorKernel_def {X Y : Type*} (kX : X → X → ℝ) (kY : Y → Y → ℝ) (p q : X × Y) :
    tensorKernel kX kY p q = kX p.1 q.1 * kY p.2 q.2 := by rfl

/-- Pointwise evaluation rule for `tensorKernel`. -/
@[simp, grind =]
theorem tensorKernel_apply {X Y : Type*} (kX : X → X → ℝ) (kY : Y → Y → ℝ) (p q : X × Y) :
    tensorKernel kX kY p q = kX p.1 q.1 * kY p.2 q.2 := by rfl

/-- The tensor product of two positive-semidefinite real kernels is positive semidefinite. -/
theorem posSemidef_tensorKernel {X Y : Type*} {kX : X → X → ℝ} {kY : Y → Y → ℝ}
    (hkX : Matrix.PosSemidef kX) (hkY : Matrix.PosSemidef kY) :
    Matrix.PosSemidef (tensorKernel kX kY) := by
  change (Matrix.of (tensorKernel kX kY)).PosSemidef
  rw [show Matrix.of (tensorKernel kX kY) =
      (Matrix.of kX).submatrix Prod.fst Prod.fst ⊙ (Matrix.of kY).submatrix Prod.snd Prod.snd from
    Matrix.ext fun _ _ ↦ rfl]
  exact (hkX.submatrix Prod.fst).hadamard (hkY.submatrix Prod.snd)

/-- Monotonicity of the kernel tensor product with respect to the Loewner order. -/
theorem kernelLoewnerLe_tensorKernel {X Y : Type*} {kX kX' : X → X → ℝ} {kY kY' : Y → Y → ℝ}
    (hkX : Matrix.PosSemidef kX) (hkY : Matrix.PosSemidef kY)
    (hX : KernelLoewnerLe kX kX') (hY : KernelLoewnerLe kY kY') :
    KernelLoewnerLe (tensorKernel kX kY) (tensorKernel kX' kY') := by
  have hkY' : Matrix.PosSemidef kY' := (show kY' = kY + (kY' - kY) by abel) ▸ hkY.add hY
  rw [kernelLoewnerLe_iff, show tensorKernel kX' kY' - tensorKernel kX kY =
      tensorKernel (kX' - kX) kY' + tensorKernel kX (kY' - kY) from
    funext fun _ ↦ funext fun _ ↦ by simp [tensorKernel]; ring]
  exact (posSemidef_tensorKernel hX hkY').add (posSemidef_tensorKernel hkX hY)

/-- Positive semidefiniteness of a finite coordinatewise product kernel on `(ι → ℝ)`. -/
private theorem posSemidef_piKernel {ι : Type*} [Fintype ι] {k : ι → ℝ → ℝ → ℝ}
    (hk : ∀ i, Matrix.PosSemidef (k i)) :
    Matrix.PosSemidef (fun x y : ι → ℝ ↦ ∏ i : ι, k i (x i) (y i)) :=
  TauCeti.posSemidef_schur_finset_prod fun i _ ↦ (hk i).submatrix fun x : ι → ℝ ↦ x i

/-- Finite-product monotonicity in the kernel Loewner order. -/
theorem kernelLoewnerLe_piKernel {ι : Type*} [Fintype ι] {k k' : ι → ℝ → ℝ → ℝ}
    (hk : ∀ i, Matrix.PosSemidef (k i)) (hle : ∀ i, KernelLoewnerLe (k i) (k' i)) :
    KernelLoewnerLe (fun x y : ι → ℝ ↦ ∏ i : ι, k i (x i) (y i))
      (fun x y : ι → ℝ ↦ ∏ i : ι, k' i (x i) (y i)) := by
  classical
  suffices hfin : ∀ s : Finset ι,
      KernelLoewnerLe (fun x y : ι → ℝ ↦ ∏ i ∈ s, k i (x i) (y i))
        (fun x y : ι → ℝ ↦ ∏ i ∈ s, k' i (x i) (y i)) from hfin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using KernelLoewnerLe.refl (fun _ _ : ι → ℝ ↦ (1 : ℝ))
  | @insert a s ha ih =>
    have hps_s : Matrix.PosSemidef (fun x y : ι → ℝ ↦ ∏ i ∈ s, k i (x i) (y i)) :=
      TauCeti.posSemidef_schur_finset_prod fun i _ ↦ (hk i).submatrix fun x : ι → ℝ ↦ x i
    simpa [tensorKernel, Finset.prod_insert ha] using
      (kernelLoewnerLe_tensorKernel (hk a) hps_s (hle a) ih).comp (fun x : ι → ℝ ↦ (x a, x))

/-! ### One-dimensional Gaussian kernels and sharp RKHS inclusion / non-inclusion -/

/-- One-dimensional Gaussian kernel `k^σ(x, y) = exp(-(x - y)² / σ²)` on `ℝ`. -/
noncomputable def gaussianKernelReal (σ : ℝ) (x y : ℝ) : ℝ := Real.exp (-(x - y) ^ 2 / σ ^ 2)

/-- Explicit formula for `gaussianKernelReal`. -/
theorem gaussianKernelReal_def (σ : ℝ) (x y : ℝ) :
    gaussianKernelReal σ x y = Real.exp (-(x - y) ^ 2 / σ ^ 2) := by rfl

/-- Pointwise evaluation rule for `gaussianKernelReal`. -/
@[simp, grind =]
theorem gaussianKernelReal_apply (σ : ℝ) (x y : ℝ) :
    gaussianKernelReal σ x y = Real.exp (-(x - y) ^ 2 / σ ^ 2) := by rfl

/-- Diagonal evaluation `k^σ(x, x) = 1` for `gaussianKernelReal`. -/
theorem gaussianKernelReal_self (σ x : ℝ) : gaussianKernelReal σ x x = 1 := by
  simp [gaussianKernelReal]

/-- Symmetry `k^σ(x, y) = k^σ(y, x)` of `gaussianKernelReal`. -/
theorem gaussianKernelReal_symm (σ x y : ℝ) :
    gaussianKernelReal σ x y = gaussianKernelReal σ y x := by
  simp only [gaussianKernelReal_apply]; congr 1; ring

/-- The one-dimensional Gaussian kernel `gaussianKernelReal σ` is positive semidefinite. -/
theorem posSemidef_gaussianKernelReal (σ : ℝ) : Matrix.PosSemidef (gaussianKernelReal σ) := by
  have hinner : Matrix.PosSemidef (fun x y : ℝ ↦ 2 * (x / σ) * (y / σ)) := by
    refine TauCeti.posSemidef_of_inner_eq (Φ₀ := fun x : ℝ ↦ Real.sqrt 2 * (x / σ)) fun x y ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    calc (Real.sqrt 2 * (y / σ)) * (Real.sqrt 2 * (x / σ))
        = (Real.sqrt 2 * Real.sqrt 2) * (x / σ) * (y / σ) := by ring
      _ = 2 * (x / σ) * (y / σ) := by rw [Real.mul_self_sqrt (by norm_num)]
  have hdiag : Matrix.PosSemidef (fun x y : ℝ ↦
      Real.exp (-(x / σ) ^ 2) * Real.exp (-(y / σ) ^ 2)) := by
    simpa using TauCeti.posSemidef_rankOne (fun x : ℝ ↦ Real.exp (-(x / σ) ^ 2))
  change (Matrix.of (gaussianKernelReal σ)).PosSemidef
  rw [show Matrix.of (gaussianKernelReal σ) =
      (Matrix.of fun x y : ℝ ↦ Real.exp (-(x / σ) ^ 2) * Real.exp (-(y / σ) ^ 2)) ⊙
        (Matrix.of fun x y : ℝ ↦ Real.exp (2 * (x / σ) * (y / σ))) from by
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.of_apply, gaussianKernelReal_apply, ← Real.exp_add]
    congr 1
    by_cases hσ : σ = 0
    · simp [hσ]
    · field_simp; ring]
  exact hdiag.hadamard hinner.real_exp

/-- Operator-kernel positive-semidefiniteness `Fact` instance for `gaussianKernelReal σ`. -/
instance instFactPosSemidefGaussianKernelRealOp (σ : ℝ) :
    Fact (TauCeti.positiveDefiniteKernelOperator (gaussianKernelReal σ)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianKernelReal σ)⟩

/-- Reproducing kernel Hilbert space `ℍ_σ` on `ℝ` associated with `gaussianKernelReal σ`. -/
noncomputable abbrev GaussianRKHSReal (σ : ℝ) : Type :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (gaussianKernelReal σ))

/-- Reproducing kernel evaluation identity for `GaussianRKHSReal σ`. -/
theorem kernel_gaussianRKHSReal_apply_one (σ x y : ℝ) :
    RKHS.kernel (GaussianRKHSReal σ) x y 1 = gaussianKernelReal σ x y := by
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

private lemma gaussianKernelReal_eq_fourier_cos_integral {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    gaussianKernelReal σ x y =
      (σ / (2 * Real.sqrt Real.pi)) *
        ∫ ξ : ℝ, Real.cos (ξ * (x - y)) * Real.exp (-σ ^ 2 * ξ ^ 2 / 4) := by
  let b : ℂ := ((σ ^ 2 / 4 : ℝ) : ℂ)
  have hb_re : 0 < b.re := by rw [show b.re = σ ^ 2 / 4 from Complex.ofReal_re _]; positivity
  have hfour := fourierIntegral_gaussian hb_re (x - y : ℂ)
  have hcpow : (Real.pi / b) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi / σ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = ((4 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
      dsimp [b]; push_cast; field_simp
    have h4pi : 0 ≤ 4 * Real.pi / σ ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg σ)
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h4pi, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_div (mul_nonneg (by norm_num) Real.pi_pos.le), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hσ.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hexp_rhs : Complex.exp (-(x - y : ℂ) ^ 2 / (4 * b)) =
      ((gaussianKernelReal σ x y : ℝ) : ℂ) := by
    rw [gaussianKernelReal_apply, Complex.ofReal_exp]; congr 1; dsimp [b]; push_cast
    have hσ2 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'; field_simp
  have hlhs_re : (∫ ξ : ℝ, Complex.exp (Complex.I * (x - y : ℂ) * ξ) *
      Complex.exp (-b * ξ ^ 2)).re =
      ∫ ξ : ℝ, Real.cos (ξ * (x - y)) * Real.exp (-σ ^ 2 * ξ ^ 2 / 4) := by
    have hint : Integrable (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (x - y : ℂ) * ξ) * Complex.exp (-b * ξ ^ 2)) :=
      (integrable_cexp_quadratic hb_re (Complex.I * (x - y : ℂ)) 0).congr
        (ae_of_all _ fun ξ ↦ by dsimp only; rw [add_zero, add_comm, Complex.exp_add])
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.re_eq_complex_re, show Complex.I * (x - y : ℂ) * (ξ : ℂ) =
        ((ξ * (x - y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -b * (ξ : ℂ) ^ 2 = ((-σ ^ 2 * ξ ^ 2 / 4 : ℝ) : ℂ) by dsimp [b]; push_cast; ring,
      ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre := congrArg Complex.re hfour
  rw [hlhs_re, hcpow, hexp_rhs, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hpos_pi : (Real.sqrt Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  calc gaussianKernelReal σ x y
      = (σ / (2 * Real.sqrt Real.pi)) *
          ((2 * Real.sqrt Real.pi / σ) * gaussianKernelReal σ x y) := by field_simp
    _ = (σ / (2 * Real.sqrt Real.pi)) *
          ∫ ξ : ℝ, Real.cos (ξ * (x - y)) * Real.exp (-σ ^ 2 * ξ ^ 2 / 4) := by rw [← hre]

/-- **One-dimensional Gaussian kernel Loewner monotonicity**: for `0 < σ₂ ≤ σ₁`,
`gaussianKernelReal σ₁ ≼ (σ₁ / σ₂) • gaussianKernelReal σ₂`. -/
theorem kernelLoewnerLe_gaussianKernelReal_of_ge {σ₁ σ₂ : ℝ} (h₂ : 0 < σ₂) (h₁₂ : σ₂ ≤ σ₁) :
    KernelLoewnerLe (gaussianKernelReal σ₁) ((σ₁ / σ₂) • gaussianKernelReal σ₂) := by
  have h₁ : 0 < σ₁ := h₂.trans_le h₁₂
  rw [kernelLoewnerLe_iff_sum_le (gaussianKernelReal_symm σ₁)
    (fun x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; rw [gaussianKernelReal_symm])]
  intro m α x
  let w : ℝ → ℝ := fun ξ ↦ Real.exp (-σ₂ ^ 2 * ξ ^ 2 / 4) - Real.exp (-σ₁ ^ 2 * ξ ^ 2 / 4)
  have hw_nn (ξ : ℝ) : 0 ≤ w ξ := by
    dsimp [w]; rw [sub_nonneg, Real.exp_le_exp]
    nlinarith [pow_le_pow_left₀ h₂.le h₁₂ 2, sq_nonneg ξ]
  have hint_cos (σ : ℝ) (hσ : 0 < σ) (a b : ℝ) :
      Integrable (fun ξ : ℝ ↦ Real.cos (ξ * (a - b)) * Real.exp (-σ ^ 2 * ξ ^ 2 / 4)) := by
    have hexp : Integrable (fun ξ : ℝ ↦ Real.exp (-σ ^ 2 * ξ ^ 2 / 4)) := by
      simpa [show ∀ ξ : ℝ, -(σ ^ 2 / 4) * ξ ^ 2 = -σ ^ 2 * ξ ^ 2 / 4 from fun _ ↦ by ring]
        using integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 4)
    refine hexp.mono' (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hint_ij (i j : Fin m) :
      Integrable (fun ξ : ℝ ↦ α i * α j * Real.cos (ξ * (x i - x j)) * w ξ) :=
    (((hint_cos σ₂ h₂ (x i) (x j)).sub (hint_cos σ₁ h₁ (x i) (x j))).const_mul (α i * α j)).congr
      (ae_of_all _ fun _ ↦ by dsimp [w]; ring)
  have hpair (i j : Fin m) :
      ((σ₁ / σ₂) * gaussianKernelReal σ₂ (x i) (x j) - gaussianKernelReal σ₁ (x i) (x j)) =
        (σ₁ / (2 * Real.sqrt Real.pi)) * ∫ ξ : ℝ, Real.cos (ξ * (x i - x j)) * w ξ := by
    rw [gaussianKernelReal_eq_fourier_cos_integral h₂,
      gaussianKernelReal_eq_fourier_cos_integral h₁, ← mul_assoc,
      show (σ₁ / σ₂) * (σ₂ / (2 * Real.sqrt Real.pi)) = σ₁ / (2 * Real.sqrt Real.pi) by
        have := h₂.ne'; field_simp,
      ← mul_sub, ← integral_sub (hint_cos σ₂ h₂ (x i) (x j)) (hint_cos σ₁ h₁ (x i) (x j))]
    exact congrArg ((σ₁ / (2 * Real.sqrt Real.pi)) * ·)
      (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [w]; ring))
  have hdiff_eq :
      (∑ i, ∑ j, α i * α j * (((σ₁ / σ₂) • gaussianKernelReal σ₂) (x i) (x j))) -
        (∑ i, ∑ j, α i * α j * gaussianKernelReal σ₁ (x i) (x j)) =
      (σ₁ / (2 * Real.sqrt Real.pi)) * ∫ ξ : ℝ,
        ((∑ i, α i * Real.cos (ξ * x i)) ^ 2 + (∑ i, α i * Real.sin (ξ * x i)) ^ 2) * w ξ := by
    rw [← Finset.sum_sub_distrib]
    have hsum1 : (∑ i, ((∑ j, α i * α j * (((σ₁ / σ₂) • gaussianKernelReal σ₂) (x i) (x j))) -
          ∑ j, α i * α j * gaussianKernelReal σ₁ (x i) (x j))) =
        (σ₁ / (2 * Real.sqrt Real.pi)) * ∑ i, ∑ j,
          ∫ ξ : ℝ, (α i * α j * Real.cos (ξ * (x i - x j)) * w ξ) := by
      simp_rw [← Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul, ← mul_sub, hpair]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (α i * α j), mul_assoc, ← integral_const_mul]
      exact congrArg ((σ₁ / (2 * Real.sqrt Real.pi)) * ·)
        (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
    rw [hsum1]
    congr 1
    rw [Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm,
      (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp_rw [mul_sub, Real.cos_sub]
    rw [sq, sq, add_mul, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_nn : 0 ≤ (σ₁ / (2 * Real.sqrt Real.pi)) * ∫ ξ : ℝ,
      ((∑ i, α i * Real.cos (ξ * x i)) ^ 2 + (∑ i, α i * Real.sin (ξ * x i)) ^ 2) * w ξ :=
    mul_nonneg (div_nonneg h₁.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      (integral_nonneg fun ξ ↦ mul_nonneg (by positivity) (hw_nn ξ))
  linarith

/-- **One-dimensional Gaussian RKHS continuous inclusion**: for `0 < σ₂ ≤ σ₁`,
`GaussianRKHSReal σ₁` embeds continuously into `GaussianRKHSReal σ₂` with operator-norm bound
`(σ₁ / σ₂) ^ (1 / 2 : ℝ)`. -/
theorem gaussianRKHSReal_contEmbeddedBound_of_ge {σ₁ σ₂ : ℝ} (h₂ : 0 < σ₂) (h₁₂ : σ₂ ≤ σ₁) :
    rkhsContEmbeddedBound ℝ (GaussianRKHSReal σ₁) (GaussianRKHSReal σ₂)
      ((σ₁ / σ₂) ^ ((1 : ℝ) / 2)) := by
  have hratio : 0 ≤ σ₁ / σ₂ := div_nonneg (h₂.trans_le h₁₂).le h₂.le
  rw [rkhsContEmbeddedBound_iff_kernelLoewnerLe (kernel_gaussianRKHSReal_apply_one σ₁)
    (kernel_gaussianRKHSReal_apply_one σ₂) (Real.rpow_nonneg hratio _),
    show ((σ₁ / σ₂) ^ ((1 : ℝ) / 2)) ^ 2 = σ₁ / σ₂ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hratio]; norm_num]
  exact kernelLoewnerLe_gaussianKernelReal_of_ge h₂ h₁₂

/-- Explicit function-level norm bound for the one-dimensional Gaussian RKHS inclusion when
`0 < σ₂ ≤ σ₁`. -/
theorem exists_gaussianRKHSReal_coe_eq_and_norm_le_of_ge {σ₁ σ₂ : ℝ} (h₂ : 0 < σ₂)
    (h₁₂ : σ₂ ≤ σ₁) (f : GaussianRKHSReal σ₁) :
    ∃ g : GaussianRKHSReal σ₂, ⇑g = ⇑f ∧ ‖g‖ ≤ (σ₁ / σ₂) ^ ((1 : ℝ) / 2) * ‖f‖ := by
  obtain ⟨T, hT_coe, hT_norm⟩ := gaussianRKHSReal_contEmbeddedBound_of_ge h₂ h₁₂
  exact ⟨T f, hT_coe f, (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg f))⟩

private lemma integral_quadForm_nonneg_of_posSemidef {K : ℝ → ℝ → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_psd : Matrix.PosSemidef K)
    {C : ℝ} (hC : 0 ≤ C) (hK_bd : ∀ x y, |K x y| ≤ C)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_int : Integrable u volume) :
    0 ≤ ∫ p : ℝ × ℝ, u p.1 * K p.1 p.2 * u p.2 ∂(volume.prod volume) := by
  let B : ℝ × ℝ → ℝ := fun p ↦ C * (|u p.1| * |u p.2|)
  have hB_int : Integrable B (volume.prod volume) :=
    (hu_int.norm.mul_prod hu_int.norm).const_mul C
  let F : ℕ → ℝ × ℝ → ℝ := fun N p ↦
    if p ∈ Set.Icc (-(N : ℝ) - 1) (N + 1) ×ˢ Set.Icc (-(N : ℝ) - 1) (N + 1) then
      u p.1 * K p.1 p.2 * u p.2
    else 0
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ u p.1 * K p.1 p.2 * u p.2) :=
      ((hu_cont.comp continuous_fst).mul hK_cont).mul (hu_cont.comp continuous_snd)
    exact AEStronglyMeasurable.piecewise
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      hcont.aestronglyMeasurable aestronglyMeasurable_const
  have hF_bd (N : ℕ) : ∀ᵐ p ∂(volume.prod volume), ‖F N p‖ ≤ B p :=
    ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp [F, B]; split_ifs
      · rw [show u p.1 * K p.1 p.2 * u p.2 = K p.1 p.2 * (u p.1 * u p.2) by ring, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK_bd p.1 p.2) (by positivity)
      · rw [abs_zero]; exact mul_nonneg hC (by positivity)
  have hF_lim : ∀ᵐ p ∂(volume.prod volume),
      Tendsto (fun N ↦ F N p) atTop (𝓝 (u p.1 * K p.1 p.2 * u p.2)) :=
    ae_of_all _ fun p ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max |p.1| |p.2|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hp1 : |p.1| ≤ (N : ℝ) + 1 :=
        (le_max_left _ _).trans (hN₀.trans ((Nat.cast_le.mpr hN).trans (by linarith)))
      have hp2 : |p.2| ≤ (N : ℝ) + 1 :=
        (le_max_right _ _).trans (hN₀.trans ((Nat.cast_le.mpr hN).trans (by linarith)))
      have hmem : p ∈ Set.Icc (-(N : ℝ) - 1) (N + 1) ×ˢ Set.Icc (-(N : ℝ) - 1) (N + 1) := by
        refine ⟨⟨?_, (abs_le.mp hp1).2⟩, ⟨?_, (abs_le.mp hp2).2⟩⟩ <;>
          linarith [(abs_le.mp hp1).1, (abs_le.mp hp2).1]
      dsimp [F]; exact (ite_eq_left (by simpa using hmem)).symm
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence B hF_meas hB_int hF_bd hF_lim)
    fun N ↦ ?_
  let a : ℝ := -(N : ℝ) - 1
  let b : ℝ := (N : ℝ) + 1
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  let K_I : C(Set.Icc a b × Set.Icc a b, ℝ) := ⟨fun q ↦ K q.1 q.2,
    hK_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  let u_I : C(Set.Icc a b, ℝ) := ⟨fun x ↦ u x, hu_cont.comp continuous_subtype_val⟩
  have hpos := MeasureTheory.isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ)
    (K := K_I) fun n x ↦ hK_psd.submatrix (fun i ↦ (x i : ℝ))
  have hinner_nn : 0 ≤ ⟪u_I.toLp 2 μ ℝ,
      hilbertSchmidtIntegralCLM (K_I.toLp 2 (μ.prod μ) ℝ) (u_I.toLp 2 μ ℝ)⟫ := by
    rw [real_inner_comm]
    exact ContinuousLinearMap.IsPositive.inner_nonneg_left hpos _
  have hinner_eq : ⟪u_I.toLp 2 μ ℝ,
      hilbertSchmidtIntegralCLM (K_I.toLp 2 (μ.prod μ) ℝ) (u_I.toLp 2 μ ℝ)⟫ =
      ∫ q : Set.Icc a b × Set.Icc a b, u q.1 * K q.1 q.2 * u q.2 ∂(μ.prod μ) := by
    rw [inner_hilbertSchmidtIntegralCLM_right]
    have hae1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp
      (u_I.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ))
    have hae2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp
      (u_I.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ))
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2, K_I.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with q hq1 hq2 hqK
    dsimp only [Function.comp_apply] at hq1 hq2
    rw [hq1, hq2, hqK, conj_trivial]; rfl
  rw [hinner_eq] at hinner_nn
  have hprod_eq : ∫ q : Set.Icc a b × Set.Icc a b, u q.1 * K q.1 q.2 * u q.2 ∂(μ.prod μ) =
      ∫ p : ℝ × ℝ, F N p ∂(volume.prod volume) := by
    have hcont_I : Continuous (fun q : Set.Icc a b × Set.Icc a b ↦ u q.1 * K q.1 q.2 * u q.2) :=
      ((u_I.continuous.comp continuous_fst).mul K_I.continuous).mul
        (u_I.continuous.comp continuous_snd)
    rw [integral_prod _ (hcont_I.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace fun q : Set.Icc a b × Set.Icc a b ↦
        u q.1 * K q.1 q.2 * u q.2))]
    rw [MeasureTheory.integral_comap_subtype_Icc_eq_setIntegral (a := a) (b := b)
      (g' := fun x ↦ ∫ y : Set.Icc a b, u x * K x y * u y ∂μ) (fun _ ↦ rfl)]
    have hinner_I (x : ℝ) : (∫ y : Set.Icc a b, u x * K x y * u y ∂μ) =
        ∫ y in Set.Icc a b, u x * K x y * u y :=
      MeasureTheory.integral_comap_subtype_Icc_eq_setIntegral (a := a) (b := b)
        (g' := fun y ↦ u x * K x y * u y) (fun _ ↦ rfl)
    simp_rw [hinner_I]
    have hF_ind : F N = (Set.Icc a b ×ˢ Set.Icc a b).indicator
        (fun p : ℝ × ℝ ↦ u p.1 * K p.1 p.2 * u p.2) := by
      ext p
      dsimp only [F, Set.indicator]
      split_ifs <;> rfl
    have hint_FN : Integrable (F N) (volume.prod volume) := hB_int.mono' (hF_meas N) (hF_bd N)
    rw [hF_ind] at hint_FN ⊢
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)] at hint_FN
    exact (setIntegral_prod _ hint_FN).symm
  rwa [← hprod_eq]

private lemma double_gaussian_cos_integral_eval {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    ∫ p : ℝ × ℝ, Real.cos (ω * (p.1 - p.2)) * gaussianKernelReal σ p.1 p.2 *
      Real.exp (-p.1 ^ 2 - p.2 ^ 2) ∂(volume.prod volume) =
      (Real.pi * σ / Real.sqrt (σ ^ 2 + 2)) *
        Real.exp (-σ ^ 2 * ω ^ 2 / (2 * (σ ^ 2 + 2))) := by
  let g : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (ω : ℂ) * (p.1 - p.2) -
    (p.1 - p.2 : ℂ) ^ 2 / (σ : ℂ) ^ 2 - (p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_norm (p : ℝ × ℝ) : ‖g p‖ ≤ Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by
    dsimp [g]
    rw [show Complex.I * (ω : ℂ) * (p.1 - p.2) -
        (p.1 - p.2 : ℂ) ^ 2 / (σ : ℂ) ^ 2 - (p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2 =
        ((-(p.1 - p.2) ^ 2 / σ ^ 2 - p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) +
          ((ω * (p.1 - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      ← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ (p.1 - p.2) ^ 2 / σ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc -(p.1 - p.2) ^ 2 / σ ^ 2 - p.1 ^ 2 - p.2 ^ 2
        = -((p.1 - p.2) ^ 2 / σ ^ 2) + (-p.1 ^ 2 + -p.2 ^ 2) := by ring
      _ ≤ 0 + (-p.1 ^ 2 + -p.2 ^ 2) := add_le_add_left (neg_nonpos.mpr hsq) _
      _ = -p.1 ^ 2 + -p.2 ^ 2 := zero_add _
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hg_int : Integrable g (volume.prod volume) :=
    (h1.mul_prod h1).mono' hg_cont.aestronglyMeasurable (ae_of_all _ hg_norm)
  have hre_eq : (∫ p : ℝ × ℝ, g p ∂(volume.prod volume)).re =
      ∫ p : ℝ × ℝ, Real.cos (ω * (p.1 - p.2)) * gaussianKernelReal σ p.1 p.2 *
        Real.exp (-p.1 ^ 2 - p.2 ^ 2) ∂(volume.prod volume) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hg_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [g]
    rw [RCLike.re_eq_complex_re, show Complex.I * (ω : ℂ) * (p.1 - p.2) -
        (p.1 - p.2 : ℂ) ^ 2 / (σ : ℂ) ^ 2 - (p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2 =
        ((-(p.1 - p.2) ^ 2 / σ ^ 2 + (-p.1 ^ 2 - p.2 ^ 2) : ℝ) : ℂ) +
          ((ω * (p.1 - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.exp_add, ← gaussianKernelReal_apply]
    ring
  rw [← hre_eq, integral_prod_symm _ hg_int]
  let b₁ : ℂ := -(((σ ^ 2 + 1) / σ ^ 2 : ℝ) : ℂ)
  have hb₁ : b₁.re < 0 := by
    change (-(((σ ^ 2 + 1) / σ ^ 2 : ℝ) : ℂ)).re < 0
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith [div_pos (by positivity : 0 < σ ^ 2 + 1) (sq_pos_of_pos hσ)]
  have hinner (y : ℝ) : (∫ x : ℝ, g (x, y)) =
      (Real.pi / -b₁) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((σ ^ 2 + 2) / (σ ^ 2 + 1) : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          ((-Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ) / (σ ^ 2 + 1 : ℂ)) * (y : ℂ)) +
          (-(ω : ℂ) ^ 2 * (σ ^ 2 : ℂ) / (4 * (σ ^ 2 + 1 : ℂ)))) := by
    have hg_xy (x : ℝ) : g (x, y) =
        Complex.exp (b₁ * (x : ℂ) ^ 2 +
          (2 * (y : ℂ) / (σ : ℂ) ^ 2 + Complex.I * (ω : ℂ)) * (x : ℂ) +
          (b₁ * (y : ℂ) ^ 2 - Complex.I * (ω : ℂ) * (y : ℂ))) := by
      dsimp [g, b₁]; congr 1
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      push_cast; field_simp; ring
    simp_rw [hg_xy]
    rw [integral_cexp_quadratic hb₁]; congr 2; dsimp [b₁]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hσ1 : ((σ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : σ ^ 2 + 1 ≠ 0)
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hinner_eq : (fun y : ℝ ↦ ∫ x : ℝ, g (x, y)) = fun y : ℝ ↦
      (Real.pi / -b₁) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((σ ^ 2 + 2) / (σ ^ 2 + 1) : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          ((-Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ) / (σ ^ 2 + 1 : ℂ)) * (y : ℂ)) +
          (-(ω : ℂ) ^ 2 * (σ ^ 2 : ℂ) / (4 * (σ ^ 2 + 1 : ℂ)))) :=
    funext hinner
  rw [show (∫ y : ℝ, ∫ x : ℝ, g (x, y)) = ∫ y : ℝ, (fun y' : ℝ ↦ ∫ x : ℝ, g (x, y')) y from rfl,
    hinner_eq, integral_const_mul]
  let b₂ : ℂ := -(((σ ^ 2 + 2) / (σ ^ 2 + 1) : ℝ) : ℂ)
  have hb₂ : b₂.re < 0 := by
    change (-(((σ ^ 2 + 2) / (σ ^ 2 + 1) : ℝ) : ℂ)).re < 0
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith [div_pos (by positivity : 0 < σ ^ 2 + 2) (by positivity : 0 < σ ^ 2 + 1)]
  rw [integral_cexp_quadratic hb₂]
  have hc1 : (Real.pi / -b₁) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * σ / Real.sqrt (σ ^ 2 + 1) : ℝ) : ℂ) := by
    have hnn : 0 ≤ Real.pi * σ ^ 2 / (σ ^ 2 + 1) :=
      div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg σ)) (by positivity)
    rw [show (Real.pi : ℂ) / -b₁ = ((Real.pi * σ ^ 2 / (σ ^ 2 + 1) : ℝ) : ℂ) by
        dsimp [b₁]; push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_div (mul_nonneg Real.pi_pos.le (sq_nonneg σ)), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hσ.le]
  have hc2 : (Real.pi / -b₂) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * Real.sqrt (σ ^ 2 + 1) / Real.sqrt (σ ^ 2 + 2) : ℝ) : ℂ) := by
    have hnn : 0 ≤ Real.pi * (σ ^ 2 + 1) / (σ ^ 2 + 2) :=
      div_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) (by positivity)
    rw [show (Real.pi : ℂ) / -b₂ = ((Real.pi * (σ ^ 2 + 1) / (σ ^ 2 + 2) : ℝ) : ℂ) by
        dsimp [b₂]; push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_div (mul_nonneg Real.pi_pos.le (by positivity)), Real.sqrt_mul Real.pi_pos.le]
  have hexp2 : Complex.exp (-(ω : ℂ) ^ 2 * (σ ^ 2 : ℂ) / (4 * (σ ^ 2 + 1 : ℂ)) -
      (-Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ) / (σ ^ 2 + 1 : ℂ)) ^ 2 / (4 * b₂)) =
      ((Real.exp (-σ ^ 2 * ω ^ 2 / (2 * (σ ^ 2 + 2))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; dsimp [b₂]
    have hσ1 : ((σ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : σ ^ 2 + 1 ≠ 0)
    have hσ2 : ((σ : ℂ) ^ 2 + 2) ≠ 0 := by exact_mod_cast (by positivity : σ ^ 2 + 2 ≠ 0)
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [hc1, hc2, hexp2, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  have h1_ne : Real.sqrt (σ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2_ne : Real.sqrt (σ ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp; nlinarith [hpi_sq]

/-- **Strict non-inclusion of one-dimensional Gaussian kernels**: if `0 < σ₁ < σ₂`, then for every
`α > 0`, `gaussianKernelReal σ₁` is not bounded by `α • gaussianKernelReal σ₂` in the Loewner
order. -/
theorem not_exists_kernelLoewnerLe_gaussianKernelReal_of_lt {σ₁ σ₂ α : ℝ}
    (h₁ : 0 < σ₁) (h₁₂ : σ₁ < σ₂) (hα : 0 < α) :
    ¬ KernelLoewnerLe (gaussianKernelReal σ₁) (α • gaussianKernelReal σ₂) := by
  intro hle
  have h₂ : 0 < σ₂ := h₁.trans h₁₂
  let K : ℝ → ℝ → ℝ := α • gaussianKernelReal σ₂ - gaussianKernelReal σ₁
  have hK_cont : Continuous (Function.uncurry K) := by
    rw [show Function.uncurry K = fun p : ℝ × ℝ ↦
      α * Real.exp (-(p.1 - p.2) ^ 2 / σ₂ ^ 2) - Real.exp (-(p.1 - p.2) ^ 2 / σ₁ ^ 2) from
      funext fun _ ↦ rfl]
    fun_prop
  have hK_bd (x y : ℝ) : |K x y| ≤ α + 1 := by
    have hk_le (σ : ℝ) : |gaussianKernelReal σ x y| ≤ 1 := by
      rw [gaussianKernelReal_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
    calc |α * gaussianKernelReal σ₂ x y - gaussianKernelReal σ₁ x y|
        ≤ |α * gaussianKernelReal σ₂ x y| + |gaussianKernelReal σ₁ x y| := abs_sub _ _
      _ = α * |gaussianKernelReal σ₂ x y| + |gaussianKernelReal σ₁ x y| := by
          rw [abs_mul, abs_of_pos hα]
      _ ≤ α * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left (hk_le σ₂) hα.le) (hk_le σ₁)
      _ = α + 1 := by ring
  have hquad_nn (ω : ℝ) :
      0 ≤ α * ((Real.pi * σ₂ / Real.sqrt (σ₂ ^ 2 + 2)) *
          Real.exp (-σ₂ ^ 2 * ω ^ 2 / (2 * (σ₂ ^ 2 + 2)))) -
        (Real.pi * σ₁ / Real.sqrt (σ₁ ^ 2 + 2)) *
          Real.exp (-σ₁ ^ 2 * ω ^ 2 / (2 * (σ₁ ^ 2 + 2))) := by
    let u₁ : ℝ → ℝ := fun x ↦ Real.cos (ω * x) * Real.exp (-x ^ 2)
    let u₂ : ℝ → ℝ := fun x ↦ Real.sin (ω * x) * Real.exp (-x ^ 2)
    have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hu₁_cont : Continuous u₁ := by dsimp [u₁]; fun_prop
    have hu₂_cont : Continuous u₂ := by dsimp [u₂]; fun_prop
    have hu₁_int : Integrable u₁ volume := hexp_int.mono' hu₁_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp [u₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have hu₂_int : Integrable u₂ volume := hexp_int.mono' hu₂_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp [u₂]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _))
    have hsum_nn := add_nonneg
      (integral_quadForm_nonneg_of_posSemidef hK_cont hle (by positivity) hK_bd hu₁_cont hu₁_int)
      (integral_quadForm_nonneg_of_posSemidef hK_cont hle (by positivity) hK_bd hu₂_cont hu₂_int)
    have hint_k (σ : ℝ) : Integrable (fun p : ℝ × ℝ ↦
        Real.cos (ω * (p.1 - p.2)) * gaussianKernelReal σ p.1 p.2 *
          Real.exp (-p.1 ^ 2 - p.2 ^ 2)) (volume.prod volume) := by
      refine (hexp_int.mul_prod hexp_int).mono'
        (by dsimp [gaussianKernelReal]; fun_prop) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        gaussianKernelReal_apply, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      have hk1 : Real.exp (-(p.1 - p.2) ^ 2 / σ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
      rw [show -p.1 ^ 2 - p.2 ^ 2 = -p.1 ^ 2 + -p.2 ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.abs_cos_le_one _) hk1 (Real.exp_pos _).le zero_le_one)
        (Real.exp_pos _).le).trans_eq (by ring)
    have hint_q (u : ℝ → ℝ) (hu_c : Continuous u) (hu_i : Integrable u volume) :
        Integrable (fun p : ℝ × ℝ ↦ u p.1 * K p.1 p.2 * u p.2) (volume.prod volume) :=
      ((hu_i.norm.mul_prod hu_i.norm).const_mul (α + 1)).mono'
        (((hu_c.comp continuous_fst).mul hK_cont).mul
          (hu_c.comp continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, show u p.1 * K p.1 p.2 * u p.2 = K p.1 p.2 * (u p.1 * u p.2) by
            ring, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hK_bd p.1 p.2) (by positivity))
    rw [← integral_add (hint_q u₁ hu₁_cont hu₁_int) (hint_q u₂ hu₂_cont hu₂_int)] at hsum_nn
    have hcomb : (∫ p : ℝ × ℝ,
        (u₁ p.1 * K p.1 p.2 * u₁ p.2 + u₂ p.1 * K p.1 p.2 * u₂ p.2) ∂(volume.prod volume)) =
        α * (∫ p : ℝ × ℝ, Real.cos (ω * (p.1 - p.2)) * gaussianKernelReal σ₂ p.1 p.2 *
          Real.exp (-p.1 ^ 2 - p.2 ^ 2) ∂(volume.prod volume)) -
        ∫ p : ℝ × ℝ, Real.cos (ω * (p.1 - p.2)) * gaussianKernelReal σ₁ p.1 p.2 *
          Real.exp (-p.1 ^ 2 - p.2 ^ 2) ∂(volume.prod volume) := by
      rw [← integral_const_mul, ← integral_sub ((hint_k σ₂).const_mul α) (hint_k σ₁)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp [u₁, u₂, K]
      rw [show Real.cos (ω * (p.1 - p.2)) =
          Real.cos (ω * p.1) * Real.cos (ω * p.2) + Real.sin (ω * p.1) * Real.sin (ω * p.2) by
          rw [mul_sub, Real.cos_sub],
        show Real.exp (-p.1 ^ 2 - p.2 ^ 2) = Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) by
          rw [← Real.exp_add, sub_eq_add_neg]]
      ring
    rwa [hcomb, double_gaussian_cos_integral_eval h₂ ω,
      double_gaussian_cos_integral_eval h₁ ω] at hsum_nn
  let c₁ : ℝ := σ₁ ^ 2 / (2 * (σ₁ ^ 2 + 2))
  let c₂ : ℝ := σ₂ ^ 2 / (2 * (σ₂ ^ 2 + 2))
  have hc_lt : c₁ < c₂ := by
    dsimp [c₁, c₂]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_lt_pow_left₀ h₁₂ h₁.le two_ne_zero]
  let A₂ : ℝ := α * (Real.pi * σ₂ / Real.sqrt (σ₂ ^ 2 + 2))
  let A₁ : ℝ := Real.pi * σ₁ / Real.sqrt (σ₁ ^ 2 + 2)
  have hA₁_pos : 0 < A₁ := div_pos (mul_pos Real.pi_pos h₁) (Real.sqrt_pos.mpr (by positivity))
  have hA₂_pos : 0 < A₂ :=
    mul_pos hα (div_pos (mul_pos Real.pi_pos h₂) (Real.sqrt_pos.mpr (by positivity)))
  let M : ℝ := max 0 (Real.log (2 * A₂ / A₁))
  let ω₀ : ℝ := Real.sqrt ((M + 1) / (c₂ - c₁))
  have hω₀_sq : ω₀ ^ 2 = (M + 1) / (c₂ - c₁) :=
    Real.sq_sqrt (div_nonneg (by linarith [le_max_left 0 (Real.log (2 * A₂ / A₁))])
      (sub_pos.mpr hc_lt).le)
  have hratio_lt : 2 * A₂ / A₁ < Real.exp ((c₂ - c₁) * ω₀ ^ 2) := by
    rw [← Real.exp_log (div_pos (mul_pos two_pos hA₂_pos) hA₁_pos), Real.exp_lt_exp, hω₀_sq,
      mul_div_cancel₀ _ (sub_pos.mpr hc_lt).ne']
    linarith [le_max_right 0 (Real.log (2 * A₂ / A₁))]
  have hneg : A₂ * Real.exp (-c₂ * ω₀ ^ 2) < A₁ * Real.exp (-c₁ * ω₀ ^ 2) := by
    rw [show Real.exp ((c₂ - c₁) * ω₀ ^ 2) =
        Real.exp (-c₁ * ω₀ ^ 2) / Real.exp (-c₂ * ω₀ ^ 2) by
        rw [← Real.exp_sub]; congr 1; ring,
      div_lt_div_iff₀ hA₁_pos (Real.exp_pos _)] at hratio_lt
    nlinarith [Real.exp_pos (-c₂ * ω₀ ^ 2)]
  have hge := hquad_nn ω₀
  rw [show -σ₁ ^ 2 * ω₀ ^ 2 / (2 * (σ₁ ^ 2 + 2)) = -c₁ * ω₀ ^ 2 by dsimp [c₁]; ring,
    show -σ₂ ^ 2 * ω₀ ^ 2 / (2 * (σ₂ ^ 2 + 2)) = -c₂ * ω₀ ^ 2 by dsimp [c₂]; ring] at hge
  dsimp [A₁, A₂] at hneg
  linarith


end Papers.arxiv_2405_14429
