module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, Xianjing Zheng, "Universal
   inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian
   manifolds", arXiv:2412.15643, https://arxiv.org/abs/2412.15643. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15643.ConformalSum

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Universal Inequalities on the Upper Half-Space and Hyperbolic Space (Sections 4 & 6)

Formalization of Section 4, Theorems 1.3 and 1.6, Corollary 1.7, and Proposition 6.1 of Luo and
Zheng (`arXiv:2412.15643`):

* `proposition_1_2` (Proposition 1.2 / Equation `(1.7)`): on `(ℝ₊ⁿ, x_n^(-t) g)`,
  ```
    ∑ i, (λ_k - λ_i)^2 * (n * ∫_Ω x_n^t u_i^2)
      ≤ ∑ i, (λ_k - λ_i) * (4 λ_i ∫_Ω x_n^t u_i^2 +
          ((-n^2/4 + n + 1) t^2 - n t) ∫_Ω x_n^(2t - 2) u_i^2).
  ```
* `theorem_1_3` (Theorem 1.3 / Equation `(1.8)`): at `t = 2` (hyperbolic space `ℍⁿ(-1)`),
  `λ₁ - λ₀ ≤ (4 / n) * (λ₀ - (n^2 - 2n - 4) / 4)`.
* `theorem_1_6` (Theorem 1.6 / Equation `(1.11)`) & `corollary_1_7` (Corollary 1.7 / `(1.12)`):
  weighted multi-eigenvalue inequalities with ratio `ρ_max / ρ_min` and `b / a`.
* `proposition_6_1` (Proposition 6.1 / Equation `(6.1)`): sharp Payne–Pólya–Weinberger–Yang
  bound `λ₁ - λ₀ ≤ (4 / n) * λ₀` across the three parameter regimes `(i)`–`(iii)`.

## Main declarations

* `lastIdx`, `upperHalfSpace`, `upperHalfSpaceFactor`, `contMDiff_upperHalfSpaceFactor`
* `exp_neg_two_mul_upperHalfSpaceFactor`, `exp_neg_four_mul_upperHalfSpaceFactor`
* `flatNormSqGrad_upperHalfSpaceFactor`, `flatLaplacian_upperHalfSpaceFactor`
* `proposition_1_2`, `theorem_1_3`, `theorem_1_6`, `corollary_1_7`
* `upperHalfSpace_coeff_nonpos`, `proposition_6_1`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.15643`):
* Section 1: Proposition 1.2 (`\label{Yang inequality in hyperbolic space}`, `(1.7)`),
  Theorem 1.3 (`\label{case t=2}`, `(1.8)`), Theorem 1.6 (`(1.11)`), Corollary 1.7 (`(1.12)`).
* Section 4: Equations `(4.1)`–`(4.9)` (`\label{equ 1}`–`\label{equ 5}`).
* Section 6: Proposition 6.1 (`\label{more results 1}`, Equation `(6.1)` `\label{more 1}`).

## Formalization Notes

None for these sections.
-/

public section

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2412_15643

section UpperHalfSpaceResults

/-- The index `n - 1 : Fin n` corresponding to the last coordinate `x_n` when `1 ≤ n`. -/
@[expose] def lastIdx (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- The upper half-space `ℝ₊ⁿ = {x ∈ ℝⁿ | x_n > 0}` (`arXiv:2412.15643`, Section 4). -/
@[expose] def upperHalfSpace {n : ℕ} (hn : 1 ≤ n) : Opens (Eucl n) where
  carrier := {x : Eucl n | 0 < x (lastIdx n hn)}
  is_open' := isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).continuous

/-- Conformal factor `f(x) = -(t / 2) * ln x_n` on `ℝ₊ⁿ`, giving `g̃ = e^(2f) g = x_n^(-t) g`. -/
@[expose] def upperHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (y : upperHalfSpace hn) : ℝ :=
  -(t / 2) * Real.log (y.1 (lastIdx n hn))

@[simp] theorem upperHalfSpaceFactor_apply {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (y : upperHalfSpace hn) :
    upperHalfSpaceFactor hn t y = -(t / 2) * Real.log (y.1 (lastIdx n hn)) := rfl

/-- Smoothness (`C^∞`) of `upperHalfSpaceFactor hn t` on `ℝ₊ⁿ`. -/
lemma contMDiff_upperHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (upperHalfSpaceFactor hn t) := by
  intro y
  have hlog : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ Real.log (z (lastIdx n hn))) y.1 :=
    (Real.contDiffOn_log.contDiffAt
      (isOpen_ne.mem_nhds (y.2 : 0 < y.1 (lastIdx n hn)).ne')).comp y.1
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).contDiff.contDiffAt
  have hamb : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ -(t / 2) * Real.log (z (lastIdx n hn))) y.1 :=
    contDiffAt_const.mul hlog
  exact hamb.contMDiffAt.comp y (contMDiff_subtype_val.contMDiffAt)

lemma exp_neg_two_mul_upperHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (y : upperHalfSpace hn) :
    Real.exp (-2 * upperHalfSpaceFactor hn t y) = (y.1 (lastIdx n hn)) ^ t := by
  rw [upperHalfSpaceFactor_apply, Real.rpow_def_of_pos y.2]
  congr 1
  ring

lemma exp_neg_four_mul_upperHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (y : upperHalfSpace hn) :
    Real.exp (-4 * upperHalfSpaceFactor hn t y) = (y.1 (lastIdx n hn)) ^ (2 * t) := by
  rw [upperHalfSpaceFactor_apply, Real.rpow_def_of_pos y.2]
  congr 1
  ring

private lemma hasFDerivAt_upperHalfSpace_amb {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {z : Eucl n}
    (hz : z (lastIdx n hn) ≠ 0) :
    HasFDerivAt (fun w : Eucl n ↦ -(t / 2) * Real.log (w (lastIdx n hn)))
      ((-(t / 2) * (z (lastIdx n hn))⁻¹) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap) z := by
  have hproj_fd : HasFDerivAt (fun w : Eucl n ↦ w (lastIdx n hn))
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap.hasFDerivAt
  have h1 := ((Real.hasDerivAt_log hz).comp_hasFDerivAt z hproj_fd).const_mul (-(t / 2))
  refine h1.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, mul_assoc]

/-- `‖∇ f‖_g^2 = t^2 / (4 x_n^2)` for `f(x) = -(t / 2) ln x_n` on `ℝ₊ⁿ` (Section 4). -/
lemma flatNormSqGrad_upperHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (y : upperHalfSpace hn) :
    flatNormSqGrad (contMDiff_upperHalfSpaceFactor hn t) y =
      t ^ 2 / (4 * (y.1 (lastIdx n hn)) ^ 2) := by
  let _ : RiemannianBundle (fun z : upperHalfSpace hn ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen (upperHalfSpace hn)).toRiemannianMetric⟩
  have hy_ne : y.1 (lastIdx n hn) ≠ 0 := (y.2 : 0 < y.1 (lastIdx n hn)).ne'
  let fAmb : Eucl n → ℝ := fun z ↦ -(t / 2) * Real.log (z (lastIdx n hn))
  have hlog_fd := hasFDerivAt_upperHalfSpace_amb hn t hy_ne
  have hgrad : gradient fAmb y.1 =
      (-(t / 2) * (y.1 (lastIdx n hn))⁻¹) • EuclideanSpace.single (lastIdx n hn) 1 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, hlog_fd.fderiv, smul_apply, smul_eq_mul,
      real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hcomp : upperHalfSpaceFactor hn t = fAmb ∘ Subtype.val := rfl
  rw [flatNormSqGrad_apply]
  simp only
  rw [← real_inner_self_eq_norm_sq, hcomp, inner_mgradient_flat_comp_val (upperHalfSpace hn)
      hlog_fd.differentiableAt hlog_fd.differentiableAt,
    hgrad, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left]
  simp
  field_simp [hy_ne]
  ring

/-- `Δ_g f = t / (2 x_n^2)` for `f(x) = -(t / 2) ln x_n` on `ℝ₊ⁿ` (Section 4). -/
lemma flatLaplacian_upperHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (y : upperHalfSpace hn) :
    flatLaplacian (contMDiff_upperHalfSpaceFactor hn t) y =
      t / (2 * (y.1 (lastIdx n hn)) ^ 2) := by
  let _ : RiemannianBundle (fun z : upperHalfSpace hn ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen (upperHalfSpace hn)).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Eucl n ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
    ⟨(riemannianMetricVectorSpace (Eucl n)).toRiemannianMetric⟩
  have hy_ne : y.1 (lastIdx n hn) ≠ 0 := (y.2 : 0 < y.1 (lastIdx n hn)).ne'
  have hiso := isLocalRiemannianIsometry_subtypeVal (upperHalfSpace hn)
  let fAmb : Eucl n → ℝ := fun z ↦ -(t / 2) * Real.log (z (lastIdx n hn))
  have hfAmb_c2 : ContDiffAt ℝ 2 fAmb y.1 :=
    (contDiffAt_const.mul
      ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hy_ne)).comp y.1
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).contDiff.contDiffAt)).of_le
      le_top
  have hcomp : upperHalfSpaceFactor hn t = fAmb ∘ Subtype.val := rfl
  rw [flatLaplacian_apply, hcomp, hiso.laplaceBeltrami_comp (x := y) hfAmb_c2.contMDiffAt]
  let gradFormula : Eucl n → Eucl n :=
    fun z ↦ (-(t / 2) * (z (lastIdx n hn))⁻¹) • EuclideanSpace.single (lastIdx n hn) 1
  have hgrad_ev : gradient fAmb =ᶠ[𝓝 y.1] gradFormula := by
    have hopen : IsOpen {z : Eucl n | 0 < z (lastIdx n hn)} :=
      isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).continuous
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds y.2) fun z hz ↦ ?_
    have hlog_fd := hasFDerivAt_upperHalfSpace_amb hn t (hz : 0 < z (lastIdx n hn)).ne'
    apply ext_inner_right ℝ
    intro w
    dsimp only [gradFormula]
    rw [inner_gradient_left, hlog_fd.fderiv, smul_apply, smul_eq_mul,
      real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hgf_diff : DifferentiableAt ℝ gradFormula y.1 := by
    have hproj_d : DifferentiableAt ℝ (fun z : Eucl n ↦ z (lastIdx n hn)) y.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).differentiableAt
    exact ((hproj_d.inv hy_ne).const_mul (-(t / 2))).smul_const _
  rw [laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient
    (hgf_diff.congr_of_eventuallyEq hgrad_ev),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  dsimp only
  have hf1_ev : fderiv ℝ fAmb =ᶠ[𝓝 y.1]
      fun z : Eucl n ↦ (-(t / 2) * (z (lastIdx n hn))⁻¹) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap := by
    have hopen : IsOpen {z : Eucl n | 0 < z (lastIdx n hn)} :=
      isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).continuous
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds y.2) fun z hz ↦
      (hasFDerivAt_upperHalfSpace_amb hn t (hz : 0 < z (lastIdx n hn)).ne').fderiv
  have hf2 : fderiv ℝ (fderiv ℝ fAmb) y.1 =
      fderiv ℝ (fun z : Eucl n ↦ (-(t / 2) * (z (lastIdx n hn))⁻¹) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap) y.1 :=
    Filter.EventuallyEq.fderiv_eq hf1_ev
  have hproj_fd : HasFDerivAt (fun w : Eucl n ↦ w (lastIdx n hn))
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap y.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap.hasFDerivAt
  have hcoeff_fd : HasFDerivAt (fun z : Eucl n ↦ -(t / 2) * (z (lastIdx n hn))⁻¹)
      ((-(t / 2) * (-((y.1 (lastIdx n hn)) ^ 2)⁻¹)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap) y.1 := by
    have h1 := ((hasDerivAt_inv hy_ne).comp_hasFDerivAt y.1 hproj_fd).const_mul (-(t / 2))
    refine h1.congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_assoc]
  have hf2_val :
      fderiv ℝ (fun z : Eucl n ↦ (-(t / 2) * (z (lastIdx n hn))⁻¹) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap) y.1 =
      ((-(t / 2) * (-((y.1 (lastIdx n hn)) ^ 2)⁻¹)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap :=
    (hcoeff_fd.smul_const _).fderiv
  rw [Finset.sum_eq_single (lastIdx n hn)]
  · simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hf2, hf2_val, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    have hbasis :
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap
          (EuclideanSpace.single (lastIdx n hn) (1 : ℝ)) = 1 := by
      change (Pi.single (lastIdx n hn) (1 : ℝ) : Fin n → ℝ) (lastIdx n hn) = 1
      simp
    rw [hbasis]
    field_simp [hy_ne]
  · intro j _ hj
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hf2, hf2_val, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    have hbasis :
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (lastIdx n hn)).toContinuousLinearMap
          (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      change (Pi.single j (1 : ℝ) : Fin n → ℝ) (lastIdx n hn) = 0
      rw [Pi.single_apply]
      simp [hj.symm]
    rw [hbasis]
    ring
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Proposition 1.2** (`arXiv:2412.15643`, Proposition 1.2 / Equation `(1.7)`):
for `(ℝ₊ⁿ, g̃)` with `g̃ = x_n^(-t) g` (`1 ≤ n`, `t : ℝ`), Dirichlet eigenvalues `lam 0, …, lam k`
(`lam i ≤ lam k`), and `L²`-orthonormal eigenfunctions `u 0, …, u (k - 1)` on `Ω`,
```
  ∑ i, (lam k - lam i)^2 * (n * ∫_Ω x_n^t u_i^2)
    ≤ ∑ i, (lam k - lam i) *
        (4 * lam i * ∫_Ω x_n^t u_i^2
          + ((-n^2 / 4 + n + 1) * t^2 - n * t) * ∫_Ω x_n^(2*t - 2) u_i^2).
``` -/
theorem proposition_1_2 {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (Ω : Opens (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn t) → ℝ)
        (X : (x : ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen (contMDiff_upperHalfSpaceFactor hn t) → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i,
      Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
      laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn t) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))) →
      (∀ j : Fin k,
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))), v x * u j x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) = 0) →
      lam (Fin.last k) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        ((n : ℝ) * ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
          (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t * (u i x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (4 * lam i.castSucc *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
              (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) +
          ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t ^ 2 - (n : ℝ) * t) *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
              (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ (2 * t - 2) *
                (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))) := by
  have hgen := proposition_1_1_general_conformal (contMDiff_upperHalfSpaceFactor hn t) Ω
    hΩ_compact hdiv lam hlam_le u hu_smooth hu_bdry hu_eig hu_ortho hrayleigh
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))
  let sΩ : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) :=
    (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hexp_t : ∀ i : Fin k,
      ∫ x in sΩ, Real.exp (-2 * upperHalfSpaceFactor hn t x.ofWithMetric) * (u i x) ^ 2 ∂dV =
        ∫ x in sΩ,
          (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t *
            (u i x) ^ 2 ∂dV := fun i ↦
    setIntegral_congr_fun hsΩ fun x _ ↦ by
      rw [exp_neg_two_mul_upperHalfSpaceFactor]
      rfl
  have hgrad_int : ∀ i : Fin k,
      ∫ x in sΩ, Real.exp (-4 * upperHalfSpaceFactor hn t x.ofWithMetric) *
          flatNormSqGrad (contMDiff_upperHalfSpaceFactor hn t) x.ofWithMetric * (u i x) ^ 2 ∂dV =
        (t ^ 2 / 4) * ∫ x in sΩ,
          (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ (2 * t - 2) *
            (u i x) ^ 2 ∂dV := by
    intro i
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
    rw [exp_neg_four_mul_upperHalfSpaceFactor, flatNormSqGrad_upperHalfSpaceFactor]
    have hx_pos : 0 < x.ofWithMetric.1 (lastIdx n hn) := x.ofWithMetric.2
    have hrpow : (x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t) /
        (x.ofWithMetric.1 (lastIdx n hn)) ^ 2 =
        (x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t - 2) := by
      rw [Real.rpow_sub hx_pos, Real.rpow_two]
    calc (x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t) *
          (t ^ 2 / (4 * (x.ofWithMetric.1 (lastIdx n hn)) ^ 2)) * (u i x) ^ 2
        = (t ^ 2 / 4) * (((x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t) /
            (x.ofWithMetric.1 (lastIdx n hn)) ^ 2) * (u i x) ^ 2) := by ring
      _ = _ := by rw [hrpow]; rfl
  have hlap_int : ∀ i : Fin k,
      ∫ x in sΩ, Real.exp (-4 * upperHalfSpaceFactor hn t x.ofWithMetric) *
          flatLaplacian (contMDiff_upperHalfSpaceFactor hn t) x.ofWithMetric * (u i x) ^ 2 ∂dV =
        (t / 2) * ∫ x in sΩ,
          (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ (2 * t - 2) *
            (u i x) ^ 2 ∂dV := by
    intro i
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
    rw [exp_neg_four_mul_upperHalfSpaceFactor, flatLaplacian_upperHalfSpaceFactor]
    have hx_pos : 0 < x.ofWithMetric.1 (lastIdx n hn) := x.ofWithMetric.2
    have hrpow : (x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t) /
        (x.ofWithMetric.1 (lastIdx n hn)) ^ 2 =
        (x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t - 2) := by
      rw [Real.rpow_sub hx_pos, Real.rpow_two]
    calc (x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t) *
          (t / (2 * (x.ofWithMetric.1 (lastIdx n hn)) ^ 2)) * (u i x) ^ 2
        = (t / 2) * (((x.ofWithMetric.1 (lastIdx n hn)) ^ (2 * t) /
            (x.ofWithMetric.1 (lastIdx n hn)) ^ 2) * (u i x) ^ 2) := by ring
      _ = _ := by rw [hrpow]; rfl
  dsimp only [sΩ, dV] at hexp_t hgrad_int hlap_int
  simp_rw [hexp_t, hgrad_int, hlap_int] at hgen
  refine hgen.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma pos_integral_coord_rpow_mul_sq {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (Ω : Opens (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))))
    (u0 : ConformalOpen (contMDiff_upperHalfSpaceFactor hn t) → ℝ)
    (hu0_cont : Continuous u0)
    (hu0_norm : ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
      u0 x * u0 x ∂riemannianVolume 𝓘(ℝ, Eucl n)
        (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) = 1) :
    0 < ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))),
      (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t * (u0 x) ^ 2
      ∂riemannianVolume 𝓘(ℝ, Eucl n)
        (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) := by
  have : T2Space (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) :=
    (WithMetric.homeomorph _).symm.t2Space
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t))
  let sΩ : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)) :=
    (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn t)))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hnonneg : 0 ≤ ∫ x in sΩ,
      (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t * (u0 x) ^ 2 ∂dV :=
    setIntegral_nonneg hsΩ fun x _ ↦
      mul_nonneg (Real.rpow_nonneg x.ofWithMetric.2.le _) (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg (fun heq0 ↦ ?_)
  have hc_rpow : Continuous (fun x : ConformalOpen (contMDiff_upperHalfSpaceFactor hn t) ↦
      (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t) :=
    (contMDiff_coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn)).continuous.rpow_const
      fun x ↦ Or.inl (x.ofWithMetric.2 : 0 < x.ofWithMetric.1 (lastIdx n hn)).ne'
  have hint : IntegrableOn (fun x ↦
      (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t * (u0 x) ^ 2) sΩ dV :=
    ((hc_rpow.mul (hu0_cont.pow 2)).continuousOn.integrableOn_compact hΩ_compact).mono_set
      subset_closure
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg x.ofWithMetric.2.le _) (sq_nonneg _)) hint).mp heq0.symm
  have hu0_ae : ∀ᵐ x ∂(dV.restrict sΩ), u0 x * u0 x = 0 := by
    filter_upwards [hae] with x hx
    have hpos : (coordFun (contMDiff_upperHalfSpaceFactor hn t) (lastIdx n hn) x) ^ t ≠ 0 :=
      (Real.rpow_pos_of_pos x.ofWithMetric.2 _).ne'
    have hsq0 : (u0 x) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left hpos
    simpa only [sq] using hsq0
  have hzero : ∫ x in sΩ, u0 x * u0 x ∂dV = 0 := integral_eq_zero_of_ae hu0_ae
  linarith [hu0_norm]

/-- **Theorem 1.3** (`arXiv:2412.15643`, Theorem 1.3 / Equation `(1.8)`):
on the upper half-space model `ℍⁿ(-1) = (ℝ₊ⁿ, x_n^(-2) g)` (`1 ≤ n`), the first two Dirichlet
eigenvalues `0 < λ₀ < λ₁` satisfy `λ₁ - λ₀ ≤ (4 / n) * (λ₀ - (n^2 - 2n - 4) / 4)`. -/
theorem theorem_1_3 {n : ℕ} (hn : 1 ≤ n)
    (Ω : Opens (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ)
        (X : (x : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    (lam : Fin 2 → ℝ) (hlam_lt : lam 0 < lam 1)
    (u0 : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ)
    (hu0_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u0)
    (hu0_bdry :
      Set.EqOn u0 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))))
    (hu0_eig : ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
      laplaceBeltrami 𝓘(ℝ, Eucl n) u0 x = -lam 0 * u0 x)
    (hu0_norm :
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), u0 x * u0 x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = 1)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      (∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x * u0 x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = 0) →
      lam 1 * ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))) :
    lam 1 - lam 0 ≤ (4 / (n : ℝ)) * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) := by
  have hp12 := proposition_1_2 hn 2 Ω hΩ_compact hdiv (k := 1) lam
    (fun i ↦ by fin_cases i; exact hlam_lt.le) (fun _ ↦ u0) (fun _ ↦ hu0_smooth)
    (fun _ ↦ hu0_bdry) (fun i x hx ↦ by fin_cases i; exact hu0_eig x hx)
    (fun i j ↦ by fin_cases i; fin_cases j; simpa using hu0_norm)
    (fun v hv hv0 hortho ↦ hrayleigh v hv hv0 (hortho 0))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.castSucc_zero,
    Finset.sum_singleton] at hp12
  have hexp_eq : (2 : ℝ) * 2 - 2 = 2 := by norm_num
  rw [hexp_eq] at hp12
  set W := ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
    (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) * (u0 x) ^ 2
    ∂riemannianVolume 𝓘(ℝ, Eucl n)
      (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))
  have hp12' : (lam 1 - lam 0) ^ 2 * ((n : ℝ) * W) ≤
      (lam 1 - lam 0) * (4 * lam 0 * W + ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * (2 : ℝ) ^ 2 -
        (n : ℝ) * 2) * W) := hp12
  have hW_pos : 0 < W :=
    pos_integral_coord_rpow_mul_sq hn 2 Ω hΩ_compact u0 hu0_smooth.continuous hu0_norm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgap_pos : 0 < lam 1 - lam 0 := sub_pos.mpr hlam_lt
  have hfactor :
      (lam 1 - lam 0) * W * ((lam 1 - lam 0) * (n : ℝ)) ≤
        (lam 1 - lam 0) * W * (4 * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4)) := by
    linarith
  have hcancel : (lam 1 - lam 0) * (n : ℝ) ≤ 4 * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) :=
    le_of_mul_le_mul_left hfactor (mul_pos hgap_pos hW_pos)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  linarith

/-- **Theorem 1.6** (`arXiv:2412.15643`, Theorem 1.6 / Equation `(1.11)`):
on `ℍⁿ(-1) = (ℝ₊ⁿ, x_n^(-2) g)` (`1 ≤ n`), if `0 < ρ_min ≤ x_n^(-2) ≤ ρ_max` on `Ω` and
`0 < λ₀ < λ₁ ≤ … ≤ λ_k`, then
```
  ∑ i, (lam k - lam i)^2 ≤
    (ρ_max / ρ_min) * (4 / n) * ∑ i, (lam k - lam i) * (lam i - (n^2 - 2n - 4) / 4).
``` -/
theorem theorem_1_6 {n : ℕ} (hn : 1 ≤ n)
    (Ω : Opens (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ)
        (X : (x : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    {k : ℕ} (hk : 1 ≤ k) (lam : Fin (k + 1) → ℝ)
    (hlam_01 : lam ⟨0, by omega⟩ < lam ⟨1, by omega⟩)
    (hlam_mono : Monotone lam)
    (u : Fin k → ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i,
      Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
      laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      (∀ j : Fin k,
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x * u j x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = 0) →
      lam (Fin.last k) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    (hrayleigh_1 : ∀ v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      (∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
        v x * u ⟨0, by omega⟩ x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = 0) →
      lam ⟨1, by omega⟩ *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    {rhoMin rhoMax : ℝ} (hrhoMin : 0 < rhoMin)
    (hrho_bounds : ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
      rhoMin ≤ ((coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2)⁻¹ ∧
        ((coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2)⁻¹ ≤ rhoMax) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 ≤
      (rhoMax / rhoMin) * (4 / (n : ℝ)) *
        ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) := by
  have : T2Space (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) :=
    (WithMetric.homeomorph _).symm.t2Space
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))
  let sΩ : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) :=
    (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h13 := theorem_1_3 hn Ω hΩ_compact hdiv
    (fun j : Fin 2 ↦ lam ⟨j.1, by omega⟩) hlam_01 (u ⟨0, by omega⟩)
    (hu_smooth ⟨0, by omega⟩) (hu_bdry ⟨0, by omega⟩) (hu_eig ⟨0, by omega⟩)
    (hu_ortho ⟨0, by omega⟩ ⟨0, by omega⟩) hrayleigh_1
  have hshift_nonneg : ∀ i : Fin k,
      0 ≤ lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4 := by
    intro i
    have h0i : lam ⟨0, by omega⟩ ≤ lam i.castSucc := hlam_mono (Fin.zero_le _)
    have hgap01 : (0 : ℝ) < lam ⟨1, by omega⟩ - lam ⟨0, by omega⟩ := sub_pos.mpr hlam_01
    have hpos0 : 0 ≤ (4 / (n : ℝ)) *
        (lam ⟨0, by omega⟩ - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) := le_trans hgap01.le h13
    have hpos0' : 0 ≤ lam ⟨0, by omega⟩ - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4 :=
      nonneg_of_mul_nonneg_right hpos0 (by positivity)
    linarith
  have hp12 := proposition_1_2 hn 2 Ω hΩ_compact hdiv lam
    (fun i ↦ hlam_mono (Fin.le_last _)) u hu_smooth hu_bdry hu_eig hu_ortho hrayleigh
  have hexp_eq : (2 : ℝ) * 2 - 2 = 2 := by norm_num
  rw [hexp_eq] at hp12
  have hrhoMax_pos : 0 < rhoMax := by
    by_contra hle
    push Not at hle
    have hW0 := pos_integral_coord_rpow_mul_sq hn 2 Ω hΩ_compact (u ⟨0, by omega⟩)
      (hu_smooth ⟨0, by omega⟩).continuous (hu_ortho ⟨0, by omega⟩ ⟨0, by omega⟩)
    have hle0 : ∫ x in sΩ,
        (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
          (u ⟨0, by omega⟩ x) ^ 2 ∂dV ≤ 0 := by
      refine setIntegral_nonpos hsΩ fun x hx ↦ ?_
      have hb := hrho_bounds x hx
      have hsq_pos : 0 < (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2 :=
        sq_pos_of_pos x.ofWithMetric.2
      have hinv_le :
          ((coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2)⁻¹ ≤ 0 :=
        le_trans hb.2 hle
      exact absurd (inv_pos.mpr hsq_pos) (not_lt.mpr hinv_le)
    exact not_lt_of_ge hle0 hW0
  have hx2_bounds : ∀ x ∈ sΩ,
      rhoMax⁻¹ ≤ (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) ∧
        (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) ≤ rhoMin⁻¹ := by
    intro x hx
    rcases hrho_bounds x hx with ⟨h1, h2⟩
    have hsq_pos : 0 < (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2 :=
      sq_pos_of_pos x.ofWithMetric.2
    rw [Real.rpow_two]
    exact ⟨(inv_le_comm₀ hsq_pos hrhoMax_pos).mp h2, (le_inv_comm₀ hrhoMin hsq_pos).mp h1⟩
  have hW_bounds : ∀ i : Fin k,
      rhoMax⁻¹ ≤ ∫ x in sΩ,
          (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
            (u i x) ^ 2 ∂dV ∧
        ∫ x in sΩ,
          (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
            (u i x) ^ 2 ∂dV ≤ rhoMin⁻¹ := by
    intro i
    have hc_x2 : Continuous (fun x : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) ↦
        (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ)) :=
      (contMDiff_coordFun (contMDiff_upperHalfSpaceFactor hn 2)
        (lastIdx n hn)).continuous.rpow_const
        fun x ↦ Or.inl (x.ofWithMetric.2 : 0 < x.ofWithMetric.1 (lastIdx n hn)).ne'
    have hu2_int : IntegrableOn (fun x ↦ (u i x) ^ 2) sΩ dV :=
      (((hu_smooth i).continuous.pow 2).continuousOn.integrableOn_compact hΩ_compact).mono_set
        subset_closure
    have hxu2_int : IntegrableOn (fun x ↦
        (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
          (u i x) ^ 2) sΩ dV :=
      ((hc_x2.mul ((hu_smooth i).continuous.pow 2)).continuousOn.integrableOn_compact
        hΩ_compact).mono_set subset_closure
    have hu2_one : ∫ x in sΩ, (u i x) ^ 2 ∂dV = 1 := by
      have h := hu_ortho i i
      simp only [reduceIte] at h
      simpa only [sq] using h
    constructor
    · have hle := setIntegral_mono_on (hu2_int.const_mul rhoMax⁻¹) hxu2_int hsΩ fun x hx ↦
        mul_le_mul_of_nonneg_right (hx2_bounds x hx).1 (sq_nonneg _)
      rw [integral_const_mul, hu2_one, mul_one] at hle
      exact hle
    · have hle := setIntegral_mono_on hxu2_int (hu2_int.const_mul rhoMin⁻¹) hsΩ fun x hx ↦
        mul_le_mul_of_nonneg_right (hx2_bounds x hx).2 (sq_nonneg _)
      rw [integral_const_mul, hu2_one, mul_one] at hle
      exact hle
  have hlhs_le :
      (n : ℝ) * rhoMax⁻¹ * ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 ≤
        ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          ((n : ℝ) * ∫ x in sΩ,
            (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
              (u i x) ^ 2 ∂dV) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hW_bounds i).1 hn_pos.le
    calc (n : ℝ) * rhoMax⁻¹ * (lam (Fin.last k) - lam i.castSucc) ^ 2
        = (lam (Fin.last k) - lam i.castSucc) ^ 2 * ((n : ℝ) * rhoMax⁻¹) := by ring
      _ ≤ (lam (Fin.last k) - lam i.castSucc) ^ 2 *
            ((n : ℝ) * ∫ x in sΩ,
              (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                (u i x) ^ 2 ∂dV) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hrhs_le :
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (4 * lam i.castSucc *
              ∫ x in sΩ,
                (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                  (u i x) ^ 2 ∂dV +
            ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * (2 : ℝ) ^ 2 - (n : ℝ) * 2) *
              ∫ x in sΩ,
                (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                  (u i x) ^ 2 ∂dV) ≤
        4 * rhoMin⁻¹ * ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgap : 0 ≤ lam (Fin.last k) - lam i.castSucc :=
      sub_nonneg.mpr (hlam_mono (Fin.le_last _))
    have hshift_i := hshift_nonneg i
    have h1 :
        4 * (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) *
            ∫ x in sΩ,
              (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                (u i x) ^ 2 ∂dV ≤
          4 * (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) * rhoMin⁻¹ :=
      mul_le_mul_of_nonneg_left (hW_bounds i).2 (by positivity)
    have hid :
        4 * lam i.castSucc *
            ∫ x in sΩ,
              (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                (u i x) ^ 2 ∂dV +
          ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * (2 : ℝ) ^ 2 - (n : ℝ) * 2) *
            ∫ x in sΩ,
              (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                (u i x) ^ 2 ∂dV =
          4 * (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) *
            ∫ x in sΩ,
              (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                (u i x) ^ 2 ∂dV := by ring
    rw [hid]
    calc (lam (Fin.last k) - lam i.castSucc) *
          (4 * (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) *
            ∫ x in sΩ,
              (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
                (u i x) ^ 2 ∂dV)
        ≤ (lam (Fin.last k) - lam i.castSucc) *
            (4 * (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) * rhoMin⁻¹) :=
          mul_le_mul_of_nonneg_left h1 hgap
      _ = 4 * rhoMin⁻¹ * ((lam (Fin.last k) - lam i.castSucc) *
            (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4)) := by ring
  have hchain : (n : ℝ) * rhoMax⁻¹ * ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 ≤
      4 * rhoMin⁻¹ * ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) :=
    le_trans hlhs_le (le_trans hp12 hrhs_le)
  have hpos_coef : 0 < (n : ℝ) * rhoMax⁻¹ := mul_pos hn_pos (inv_pos.mpr hrhoMax_pos)
  rw [← le_div_iff₀' hpos_coef] at hchain
  refine hchain.trans_eq ?_
  field_simp [hn_pos.ne', hrhoMin.ne', hrhoMax_pos.ne']

/-- **Corollary 1.7** (`arXiv:2412.15643`, Corollary 1.7 / Equation `(1.12)`):
when `Ω ⊂ {0 < a ≤ x_n^2 ≤ b}` in `ℍⁿ(-1) = (ℝ₊ⁿ, x_n^(-2) g)`,
```
  ∑ i, (lam k - lam i)^2 ≤
    (b / a) * (4 / n) * ∑ i, (lam k - lam i) * (lam i - (n^2 - 2n - 4) / 4).
``` -/
theorem corollary_1_7 {n : ℕ} (hn : 1 ≤ n)
    (Ω : Opens (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ)
        (X : (x : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    {k : ℕ} (hk : 1 ≤ k) (lam : Fin (k + 1) → ℝ)
    (hlam_01 : lam ⟨0, by omega⟩ < lam ⟨1, by omega⟩)
    (hlam_mono : Monotone lam)
    (u : Fin k → ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i,
      Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
      laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      (∀ j : Fin k,
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x * u j x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = 0) →
      lam (Fin.last k) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    (hrayleigh_1 : ∀ v : ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))) →
      (∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
        v x * u ⟨0, by omega⟩ x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) = 0) →
      lam ⟨1, by omega⟩ *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)))
    {a b : ℝ} (ha : 0 < a)
    (hab : ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
      a ≤ (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2 ∧
        (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2 ≤ b) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 ≤
      (b / a) * (4 / (n : ℝ)) *
        ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (lam i.castSucc - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) := by
  have hb_pos : 0 < b := by
    by_contra hb_le
    push Not at hb_le
    have hW0 := pos_integral_coord_rpow_mul_sq hn 2 Ω hΩ_compact (u ⟨0, by omega⟩)
      (hu_smooth ⟨0, by omega⟩).continuous (hu_ortho ⟨0, by omega⟩ ⟨0, by omega⟩)
    have hle0 : ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2))),
        (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ (2 : ℝ) *
          (u ⟨0, by omega⟩ x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor hn 2)) ≤ 0 := by
      refine setIntegral_nonpos Ω.isOpen.measurableSet fun x hx ↦ ?_
      have hx2 := (hab x hx).2
      have hsq_pos : 0 < (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2 :=
        sq_pos_of_pos x.ofWithMetric.2
      linarith
    exact not_lt_of_ge hle0 hW0
  have h16 := theorem_1_6 hn Ω hΩ_compact hdiv hk lam hlam_01 hlam_mono u hu_smooth hu_bdry
    hu_eig hu_ortho hrayleigh hrayleigh_1 (inv_pos.mpr hb_pos) fun x hx ↦ by
    rcases hab x hx with ⟨h1, h2⟩
    have hsq_pos : 0 < (coordFun (contMDiff_upperHalfSpaceFactor hn 2) (lastIdx n hn) x) ^ 2 :=
      sq_pos_of_pos x.ofWithMetric.2
    exact ⟨(inv_le_inv₀ hb_pos hsq_pos).mpr h2, (inv_le_inv₀ hsq_pos ha).mpr h1⟩
  refine h16.trans_eq ?_
  field_simp [ha.ne', hb_pos.ne']

/-- Algebraic sign lemma for Proposition 6.1: in each of the three regimes `(i)`, `(ii)`, `(iii)`,
`(-n^2 / 4 + n + 1) t^2 - n t ≤ 0`. -/
lemma upperHalfSpace_coeff_nonpos {n : ℕ} {t : ℝ}
    (hregime : (5 ≤ n ∧ 0 ≤ t) ∨
      (2 ≤ n ∧ n ≤ 4 ∧ 0 ≤ t ∧ t ≤ (n : ℝ) / (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1)) ∨
      (5 ≤ n ∧ t ≤ (n : ℝ) / (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1))) :
    (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t ^ 2 - (n : ℝ) * t ≤ 0 := by
  have hfactor : (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t ^ 2 - (n : ℝ) * t =
      t * (((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t) - (n : ℝ)) := by ring
  rw [hfactor]
  rcases hregime with ⟨hn5, ht0⟩ | ⟨hn2, hn4, ht0, ht_le⟩ | ⟨hn5, ht_le⟩
  · have hn_ge : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hA_neg : -(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1 < 0 := by nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hinner : (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t - (n : ℝ) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos ht0 hinner
  · have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_le : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
    have hA_pos : 0 < -(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1 := by nlinarith
    have hmul := (le_div_iff₀ hA_pos).mp ht_le
    rw [mul_comm] at hmul
    exact mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hmul)
  · have hn_ge : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hA_neg : -(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1 < 0 := by nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have ht_neg : t < 0 := lt_of_le_of_lt ht_le (div_neg_of_pos_of_neg hn_pos hA_neg)
    have hmul : (n : ℝ) ≤ t * (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) :=
      (le_div_iff_of_neg hA_neg).mp ht_le
    rw [mul_comm] at hmul
    exact mul_nonpos_of_nonpos_of_nonneg ht_neg.le (sub_nonneg.mpr hmul)

/-- **Proposition 6.1** (`arXiv:2412.15643`, Proposition 6.1 / Equation `(6.1)`):
on `(ℝ₊ⁿ, x_n^(-t) g)`, under any of the parameter regimes `(i)` `n ≥ 5, t ≥ 0`,
`(ii)` `2 ≤ n ≤ 4, 0 ≤ t ≤ n / (-n^2/4 + n + 1)`, or `(iii)` `n ≥ 5, t ≤ n / (-n^2/4 + n + 1)`,
the first two Dirichlet eigenvalues `0 < λ₀ < λ₁` satisfy `λ₁ - λ₀ ≤ (4 / n) * λ₀`. -/
theorem proposition_6_1 {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    (hregime : (5 ≤ n ∧ 0 ≤ t) ∨
      (2 ≤ n ∧ n ≤ 4 ∧ 0 ≤ t ∧ t ≤ (n : ℝ) / (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1)) ∨
      (5 ≤ n ∧ t ≤ (n : ℝ) / (-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1)))
    (Ω : Opens (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))
    (hΩ_compact : IsCompact (closure (Ω : Set
      (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t) → ℝ)
        (X : (x : ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set
        (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))) →
      ∫ x in (Ω : Set
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)) =
        -∫ x in (Ω : Set
            (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))
    (lam : Fin 2 → ℝ) (hlam_lt : lam 0 < lam 1)
    (u0 : ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t) → ℝ)
    (hu0_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u0)
    (hu0_bdry : Set.EqOn u0 0 (frontier (Ω : Set
      (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))))
    (hu0_eig :
      ∀ x : ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t),
        x ∈ (Ω : Set
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))) →
      laplaceBeltrami 𝓘(ℝ, Eucl n) u0 x = -lam 0 * u0 x)
    (hu0_norm : ∫ x in (Ω : Set
        (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))),
      u0 x * u0 x ∂riemannianVolume 𝓘(ℝ, Eucl n)
        (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)) = 1)
    (hrayleigh : ∀ v :
        ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set
        (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)))) →
      (∫ x in (Ω : Set
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))),
        v x * u0 x ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)) = 0) →
      lam 1 * ∫ x in (Ω : Set
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))),
        v x ^ 2 ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t)) ≤
        ∫ x in (Ω : Set
            (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_upperHalfSpaceFactor (le_trans (by norm_num) hn) t))) :
    lam 1 - lam 0 ≤ (4 / (n : ℝ)) * lam 0 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hp12 := proposition_1_2 hn1 t Ω hΩ_compact hdiv (k := 1) lam
    (fun i ↦ by fin_cases i; exact hlam_lt.le) (fun _ ↦ u0) (fun _ ↦ hu0_smooth)
    (fun _ ↦ hu0_bdry) (fun i x hx ↦ by fin_cases i; exact hu0_eig x hx)
    (fun i j ↦ by fin_cases i; fin_cases j; simpa using hu0_norm)
    (fun v hv hv0 hortho ↦ hrayleigh v hv hv0 (hortho 0))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.castSucc_zero,
    Finset.sum_singleton] at hp12
  set W := ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn1 t))),
    (coordFun (contMDiff_upperHalfSpaceFactor hn1 t) (lastIdx n hn1) x) ^ t * (u0 x) ^ 2
    ∂riemannianVolume 𝓘(ℝ, Eucl n)
      (ConformalOpen (contMDiff_upperHalfSpaceFactor hn1 t))
  set W2 := ∫ x in (Ω : Set (ConformalOpen (contMDiff_upperHalfSpaceFactor hn1 t))),
    (coordFun (contMDiff_upperHalfSpaceFactor hn1 t) (lastIdx n hn1) x) ^ (2 * t - 2) * (u0 x) ^ 2
    ∂riemannianVolume 𝓘(ℝ, Eucl n)
      (ConformalOpen (contMDiff_upperHalfSpaceFactor hn1 t))
  have hp12' : (lam 1 - lam 0) ^ 2 * ((n : ℝ) * W) ≤
      (lam 1 - lam 0) * (4 * lam 0 * W +
        ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t ^ 2 - (n : ℝ) * t) * W2) := hp12
  have hW_pos : 0 < W :=
    pos_integral_coord_rpow_mul_sq hn1 t Ω hΩ_compact u0 hu0_smooth.continuous hu0_norm
  have hW2_nonneg : 0 ≤ W2 :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
      mul_nonneg (Real.rpow_nonneg x.ofWithMetric.2.le _) (sq_nonneg _)
  have hcoeff := upperHalfSpace_coeff_nonpos hregime
  have hgap_pos : 0 < lam 1 - lam 0 := sub_pos.mpr hlam_lt
  have hdrop :
      (lam 1 - lam 0) *
        (4 * lam 0 * W + ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t ^ 2 - (n : ℝ) * t) * W2) ≤
      (lam 1 - lam 0) * (4 * lam 0 * W) := by
    refine mul_le_mul_of_nonneg_left ?_ hgap_pos.le
    have hneg : ((-(n : ℝ) ^ 2 / 4 + (n : ℝ) + 1) * t ^ 2 - (n : ℝ) * t) * W2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hW2_nonneg
    linarith
  have h1 : (lam 1 - lam 0) ^ 2 * ((n : ℝ) * W) ≤ (lam 1 - lam 0) * (4 * lam 0 * W) :=
    le_trans hp12' hdrop
  have hquad : (lam 1 - lam 0) * W * ((lam 1 - lam 0) * (n : ℝ)) ≤
      (lam 1 - lam 0) * W * (4 * lam 0) := by
    linarith
  have hcancel : (lam 1 - lam 0) * (n : ℝ) ≤ 4 * lam 0 :=
    le_of_mul_le_mul_left hquad (mul_pos hgap_pos hW_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  exact hcancel

end UpperHalfSpaceResults

end Papers.arxiv_2412_15643
