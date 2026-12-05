module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.PoincareKorn

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2405_01441.SecondOrderGaussianPoincare

/-!
# Coordinate Divergence Identity and Centered Gaussian Bochner--Korn Inequality

Coordinate Ornstein--Uhlenbeck divergence identity and the centered $C^3$ Gaussian Bochner--Korn
inequality $\int \|z\|^2\,d\gamma \le 2\int \|\nabla_s z\|_{\mathrm{HS}}^2\,d\gamma$,
supporting Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality*
(`arXiv:2405.01441v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_01441.integral_divergence_coord_inner`: Gaussian $L^2(\gamma)$
  inner product identity for the Ornstein--Uhlenbeck coordinate divergence $\delta_i z_i$.
- `Papers.arxiv_2405_01441.gaussian_bochner_identity_centered`: sharp Korn bound
  $\int \|z\|^2\,d\gamma \le 2\int \|\nabla_s z\|_{\mathrm{HS}}^2\,d\gamma$ for $C^3$ centered
  fields with $\int D z\,d\gamma = 0$.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): Bochner--Korn identity on smooth
  Gaussian fields with vanishing mean and mean Jacobian.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Coordinate Derivative Bounds and Gaussian Polynomial Integrability -/

section PolyAndCoordHelpers

private lemma poly1_le_add {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℝ) :
    A + B * r ≤ (A + B) + (A + B) * r ^ 2 := by
  nlinarith [sq_nonneg (r - 1)]

private lemma poly2_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℝ) :
    A + B * r ^ 2 ≤ (A + B) * (1 + r ^ 2) := by
  nlinarith [sq_nonneg r]

private lemma mul_one_add_sq_le (r : ℝ) :
    (1 + r ^ 2) * (1 + r ^ 2) ≤ 2 * (1 + r ^ 4) := by
  nlinarith [sq_nonneg (r ^ 2 - 1)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma coord_fderiv {z : E → E} (hz : ContDiff ℝ 1 z) (u x v : E) :
    fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ) x v = ⟪fderiv ℝ z x v, u⟫_ℝ := by
  rw [(((hz.differentiable one_ne_zero x).hasFDerivAt.inner (𝕜 := ℝ)
    (hasFDerivAt_const u x)).fderiv)]
  simp

private lemma coord_sndFDeriv {z : E → E} (hz : ContDiff ℝ 2 z) (u x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ)) x v w = ⟪fderiv ℝ (fderiv ℝ z) x v w, u⟫_ℝ := by
  have hdz : ContDiff ℝ 1 (fderiv ℝ z) := (contDiff_succ_iff_fderiv.mp hz).2.2
  have heq : fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ) = fun y ↦ (innerSL ℝ u).comp (fderiv ℝ z y) := by
    ext y v'
    rw [coord_fderiv (hz.of_le one_le_two) u y v', ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, real_inner_comm]
  rw [heq]
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ u)
  have hcomp : (fun y ↦ (innerSL ℝ u).comp (fderiv ℝ z y)) = L ∘ fderiv ℝ z := rfl
  rw [hcomp, (L.hasFDerivAt.comp x (hdz.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp [L, real_inner_comm]

private lemma coord_thirdFDeriv {z : E → E} (hz : ContDiff ℝ 3 z) (u x p v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ))) x p v w =
      ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x p v w, u⟫_ℝ := by
  have hdz2 : ContDiff ℝ 2 (fderiv ℝ z) := (contDiff_succ_iff_fderiv.mp hz).2.2
  have hddz1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ z)) := (contDiff_succ_iff_fderiv.mp hdz2).2.2
  have heq : fderiv ℝ (fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ)) =
      fun y ↦ ((ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ u)).comp
        (fderiv ℝ (fderiv ℝ z) y) := by
    ext y v' w'
    rw [coord_sndFDeriv (hz.of_le (by norm_num)) u y v' w']
    simp [real_inner_comm]
  rw [heq]
  let L2 : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ u))
  have hcomp : (fun y ↦ ((ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ u)).comp
      (fderiv ℝ (fderiv ℝ z) y)) = L2 ∘ fderiv ℝ (fderiv ℝ z) := rfl
  rw [hcomp, (L2.hasFDerivAt.comp x (hddz1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp [L2, real_inner_comm]

private lemma abs_coord_le {z : E → E} {A₀ A₁ : ℝ} (hA : ∀ x : E, ‖z x‖ ≤ A₀ + A₁ * ‖x‖)
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    |⟪z x, u⟫_ℝ| ≤ max A₀ 0 + max A₁ 0 * ‖x‖ := by
  have hA' : ‖z x‖ ≤ max A₀ 0 + max A₁ 0 * ‖x‖ :=
    (hA x).trans (add_le_add (le_max_left A₀ 0)
      (mul_le_mul_of_nonneg_right (le_max_left A₁ 0) (norm_nonneg x)))
  simpa [hu] using (abs_real_inner_le_norm (z x) u).trans
    (mul_le_mul_of_nonneg_right hA' (norm_nonneg u))

private lemma abs_coord_mul_inner_le {z : E → E} {A₀ A₁ : ℝ}
    (hA : ∀ x : E, ‖z x‖ ≤ A₀ + A₁ * ‖x‖) {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (x : E) :
    |⟪x, e⟫_ℝ * ⟪z x, u⟫_ℝ| ≤ max A₀ 0 + (max A₀ 0 + max A₁ 0) * ‖x‖ ^ 2 := by
  have hxe : |⟪x, e⟫_ℝ| ≤ ‖x‖ := (abs_real_inner_le_norm x e).trans_eq (by rw [he, mul_one])
  have h1 := abs_coord_le hA hu x
  have hA₀ : 0 ≤ max A₀ 0 := le_max_right A₀ 0
  have hA₁ : 0 ≤ max A₁ 0 := le_max_right A₁ 0
  have hx := norm_nonneg x
  have hx_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  rw [abs_mul]
  calc |⟪x, e⟫_ℝ| * |⟪z x, u⟫_ℝ| ≤ ‖x‖ * (max A₀ 0 + max A₁ 0 * ‖x‖) := by gcongr
    _ ≤ (1 + ‖x‖ ^ 2) * max A₀ 0 + max A₁ 0 * ‖x‖ ^ 2 := by nlinarith
    _ = max A₀ 0 + (max A₀ 0 + max A₁ 0) * ‖x‖ ^ 2 := by ring

private lemma abs_fderiv_coord_le {z : E → E} (hz : ContDiff ℝ 1 z) {B₀ : ℝ}
    (hB₀ : ∀ x : E, ‖fderiv ℝ z x‖ ≤ B₀) {u : E} (hu : ‖u‖ = 1) (x v : E) :
    |fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ) x v| ≤ B₀ * ‖v‖ := by
  rw [coord_fderiv hz u x v]
  calc |⟪fderiv ℝ z x v, u⟫_ℝ|
      ≤ ‖fderiv ℝ z x v‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ z x‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ z x).le_opNorm v) (norm_nonneg _)
    _ = ‖fderiv ℝ z x‖ * ‖v‖ := by rw [hu, mul_one]
    _ ≤ B₀ * ‖v‖ := mul_le_mul_of_nonneg_right (hB₀ x) (norm_nonneg v)

private lemma abs_sndFDeriv_coord_le {z : E → E} (hz : ContDiff ℝ 2 z) {B₁ : ℝ}
    (hB₁ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ z) x‖ ≤ B₁) {u : E} (hu : ‖u‖ = 1) (x v w : E) :
    |fderiv ℝ (fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ)) x v w| ≤ B₁ * ‖v‖ * ‖w‖ := by
  rw [coord_sndFDeriv hz u x v w]
  have hv := norm_nonneg v; have hw := norm_nonneg w
  calc |⟪fderiv ℝ (fderiv ℝ z) x v w, u⟫_ℝ|
      ≤ ‖fderiv ℝ (fderiv ℝ z) x v w‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ ((‖fderiv ℝ (fderiv ℝ z) x‖ * ‖v‖) * ‖w‖) * ‖u‖ := by
        gcongr
        exact (fderiv ℝ (fderiv ℝ z) x v).le_opNorm w |>.trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ z) x).le_opNorm v) hw)
    _ = ‖fderiv ℝ (fderiv ℝ z) x‖ * ‖v‖ * ‖w‖ := by rw [hu]; ring
    _ ≤ B₁ * ‖v‖ * ‖w‖ := by gcongr; exact hB₁ x

private lemma abs_thirdFDeriv_coord_le {z : E → E} (hz : ContDiff ℝ 3 z) {B₂ : ℝ}
    (hB₂ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x‖ ≤ B₂) {u : E} (hu : ‖u‖ = 1)
    (x p v w : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ⟪z y, u⟫_ℝ))) x p v w| ≤ B₂ * ‖p‖ * ‖v‖ * ‖w‖ := by
  rw [coord_thirdFDeriv hz u x p v w]
  have hp := norm_nonneg p; have hv := norm_nonneg v; have hw := norm_nonneg w
  calc |⟪fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x p v w, u⟫_ℝ|
      ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x p v w‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (((‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x‖ * ‖p‖) * ‖v‖) * ‖w‖) * ‖u‖ := by
        gcongr
        exact (fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x p v).le_opNorm w |>.trans
          (mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x p).le_opNorm v |>.trans
              (mul_le_mul_of_nonneg_right
                ((fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x).le_opNorm p) hv)) hw)
    _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x‖ * ‖p‖ * ‖v‖ * ‖w‖ := by rw [hu]; ring
    _ ≤ B₂ * ‖p‖ * ‖v‖ * ‖w‖ := by gcongr; exact hB₂ x

private lemma abs_coordDiv_le {z : E → E} (hz1 : ContDiff ℝ 1 z) {A₀ A₁ B₀ : ℝ}
    (hA : ∀ x : E, ‖z x‖ ≤ A₀ + A₁ * ‖x‖) (hB₀ : ∀ x : E, ‖fderiv ℝ z x‖ ≤ B₀)
    {e : E} (he : ‖e‖ = 1) (x : E) :
    |⟪x, e⟫_ℝ * ⟪z x, e⟫_ℝ - fderiv ℝ (fun y ↦ ⟪z y, e⟫_ℝ) x e| ≤
      (max A₀ 0 + B₀) + (max A₀ 0 + max A₁ 0) * ‖x‖ ^ 2 := by
  have h1 := abs_coord_mul_inner_le hA he he x
  have h2 : |fderiv ℝ (fun y ↦ ⟪z y, e⟫_ℝ) x e| ≤ B₀ := by
    simpa [he] using abs_fderiv_coord_le hz1 hB₀ he x e
  calc |⟪x, e⟫_ℝ * ⟪z x, e⟫_ℝ - fderiv ℝ (fun y ↦ ⟪z y, e⟫_ℝ) x e|
      ≤ |⟪x, e⟫_ℝ * ⟪z x, e⟫_ℝ| + |fderiv ℝ (fun y ↦ ⟪z y, e⟫_ℝ) x e| := abs_sub _ _
    _ ≤ (max A₀ 0 + (max A₀ 0 + max A₁ 0) * ‖x‖ ^ 2) + B₀ := add_le_add h1 h2
    _ = (max A₀ 0 + B₀) + (max A₀ 0 + max A₁ 0) * ‖x‖ ^ 2 := by ring

end PolyAndCoordHelpers

section GaussianBochner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_mul_poly_one_two {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) {C A B : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_bd : ∀ x : E, |f x| ≤ C) (hg_bd : ∀ x : E, |g x| ≤ A + B * ‖x‖ ^ 2) :
    Integrable (fun x ↦ f x * g x) (stdGaussian E) := by
  refine integrable_of_poly_bound_stdGaussian (C := C * (A + B) + 1) (k := 2)
    (hf.mul hg).aestronglyMeasurable fun x ↦ ?_
  have h2 := (hg_bd x).trans (poly2_le hA hB ‖x‖)
  rw [abs_mul]
  calc |f x| * |g x| ≤ C * ((A + B) * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul (hf_bd x) h2 (abs_nonneg _) hC
    _ ≤ (C * (A + B) + 1) * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]

private lemma integrable_mul_poly_two_two {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) {A₁ B₁ A₂ B₂ : ℝ}
    (hA1 : 0 ≤ A₁) (hB1 : 0 ≤ B₁) (hA2 : 0 ≤ A₂) (hB2 : 0 ≤ B₂)
    (hf_bd : ∀ x : E, |f x| ≤ A₁ + B₁ * ‖x‖ ^ 2)
    (hg_bd : ∀ x : E, |g x| ≤ A₂ + B₂ * ‖x‖ ^ 2) :
    Integrable (fun x ↦ f x * g x) (stdGaussian E) := by
  refine integrable_of_poly_bound_stdGaussian
    (C := 2 * ((A₁ + B₁) * (A₂ + B₂)) + 1) (k := 4)
    (hf.mul hg).aestronglyMeasurable fun x ↦ ?_
  have hp1 := (hf_bd x).trans (poly2_le hA1 hB1 ‖x‖)
  have hp2 := (hg_bd x).trans (poly2_le hA2 hB2 ‖x‖)
  have hp3 := mul_one_add_sq_le ‖x‖
  have hC : 0 ≤ (A₁ + B₁) * (A₂ + B₂) := by positivity
  rw [abs_mul]
  calc |f x| * |g x|
      ≤ ((A₁ + B₁) * (1 + ‖x‖ ^ 2)) * ((A₂ + B₂) * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul hp1 hp2 (abs_nonneg _) (by positivity)
    _ = ((A₁ + B₁) * (A₂ + B₂)) * ((1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2)) := by ring
    _ ≤ ((A₁ + B₁) * (A₂ + B₂)) * (2 * (1 + ‖x‖ ^ 4)) := mul_le_mul_of_nonneg_left hp3 hC
    _ ≤ (2 * ((A₁ + B₁) * (A₂ + B₂)) + 1) * (1 + ‖x‖ ^ 4) := by nlinarith [sq_nonneg (‖x‖ ^ 2)]

private lemma integrable_coord_mul_stdGaussian {z : E → E} (hz_cont : Continuous z)
    {A₀ A₁ : ℝ} (hA : ∀ x : E, ‖z x‖ ≤ A₀ + A₁ * ‖x‖)
    (i j : Fin (Module.finrank ℝ E)) :
    let b := stdOrthonormalBasis ℝ E
    Integrable (fun x ↦ ⟪b i, b j⟫_ℝ * ⟪z x, b i⟫_ℝ * ⟪z x, b j⟫_ℝ) (stdGaussian E) := by
  intro b
  let A₀' := max A₀ 0; let A₁' := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0; have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  have hcont : Continuous (fun x ↦ ⟪b i, b j⟫_ℝ * ⟪z x, b i⟫_ℝ) :=
    continuous_const.mul (hz_cont.inner continuous_const)
  have hbd1 (x : E) : |⟪b i, b j⟫_ℝ * ⟪z x, b i⟫_ℝ| ≤ (A₀' + A₁') + (A₀' + A₁') * ‖x‖ ^ 2 := by
    have h0 : |⟪b i, b j⟫_ℝ| ≤ 1 := by
      simpa [b.orthonormal.1 i, b.orthonormal.1 j] using abs_real_inner_le_norm (b i) (b j)
    rw [abs_mul]
    calc |⟪b i, b j⟫_ℝ| * |⟪z x, b i⟫_ℝ|
        ≤ 1 * (A₀' + A₁' * ‖x‖) := mul_le_mul h0 (abs_coord_le hA (b.orthonormal.1 i) x)
            (abs_nonneg _) zero_le_one
      _ ≤ (A₀' + A₁') + (A₀' + A₁') * ‖x‖ ^ 2 := by simpa using poly1_le_add hA₀'_nn hA₁'_nn ‖x‖
  exact integrable_mul_poly_two_two hcont (hz_cont.inner continuous_const) (by positivity)
    (by positivity) (by positivity) (by positivity) hbd1
    (fun x ↦ (abs_coord_le hA (b.orthonormal.1 j) x).trans (poly1_le_add hA₀'_nn hA₁'_nn ‖x‖))

private lemma integrable_fderiv_coord_mul_stdGaussian {z : E → E} (hz : ContDiff ℝ 1 z)
    {B₀ : ℝ} (hB₀ : ∀ x : E, ‖fderiv ℝ z x‖ ≤ B₀) (i j k l : Fin (Module.finrank ℝ E)) :
    let b := stdOrthonormalBasis ℝ E
    Integrable (fun x ↦
      fderiv ℝ (fun y ↦ ⟪z y, b i⟫_ℝ) x (b j) * fderiv ℝ (fun y ↦ ⟪z y, b k⟫_ℝ) x (b l))
      (stdGaussian E) := by
  intro b
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ z 0)).trans (hB₀ 0)
  have hcont (p q : Fin (Module.finrank ℝ E)) :
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ ⟪z y, b p⟫_ℝ) x (b q)) := by
    simp_rw [coord_fderiv hz]
    exact ((hz.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner continuous_const
  refine Integrable.of_bound ((hcont i j).mul (hcont k l)).aestronglyMeasurable (B₀ ^ 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |fderiv ℝ (fun y ↦ ⟪z y, b i⟫_ℝ) x (b j)| ≤ B₀ := by
    simpa [b.orthonormal.1 j] using abs_fderiv_coord_le hz hB₀ (b.orthonormal.1 i) x (b j)
  have h2 : |fderiv ℝ (fun y ↦ ⟪z y, b k⟫_ℝ) x (b l)| ≤ B₀ := by
    simpa [b.orthonormal.1 l] using abs_fderiv_coord_le hz hB₀ (b.orthonormal.1 k) x (b l)
  calc _ ≤ B₀ * B₀ := mul_le_mul h1 h2 (abs_nonneg _) hB0
    _ = B₀ ^ 2 := by ring

/-! ### 2. Coordinate Divergence Identity and Centered Bochner--Korn Bound -/

/-- Coordinate Ornstein--Uhlenbeck divergence $L^2(\gamma)$ inner product identity: for
$\delta_i z_i(x) = \langle x, e_i\rangle z_i(x) - \partial_i z_i(x)$,
$\int \delta_i z_i\,\delta_j z_j\,d\gamma =
\int \delta_{ij} z_i z_j\,d\gamma + \int \partial_j z_i\,\partial_i z_j\,d\gamma$. -/
theorem integral_divergence_coord_inner {z : E → E} (hz_cd : ContDiff ℝ 3 z)
    {A₀ A₁ B₀ B₁ : ℝ} (hA : ∀ x : E, ‖z x‖ ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ z x‖ ≤ B₀) (hB₁ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ z) x‖ ≤ B₁)
    (i j : Fin (Module.finrank ℝ E)) :
    let b := stdOrthonormalBasis ℝ E
    let zi : E → ℝ := fun x ↦ ⟪z x, b i⟫_ℝ
    let zj : E → ℝ := fun x ↦ ⟪z x, b j⟫_ℝ
    let δi : E → ℝ := fun x ↦ ⟪x, b i⟫_ℝ * zi x - fderiv ℝ zi x (b i)
    let δj : E → ℝ := fun x ↦ ⟪x, b j⟫_ℝ * zj x - fderiv ℝ zj x (b j)
    ∫ x, δi x * δj x ∂stdGaussian E =
      ∫ x, ⟪b i, b j⟫_ℝ * zi x * zj x ∂stdGaussian E +
        ∫ x, fderiv ℝ zi x (b j) * fderiv ℝ zj x (b i) ∂stdGaussian E := by
  intro b zi zj δi δj
  let γ := stdGaussian E
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ z 0)).trans (hB₀ 0)
  have hB1 : 0 ≤ B₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ z) 0)).trans (hB₁ 0)
  let A₀' : ℝ := max A₀ 0; let A₁' : ℝ := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0; have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  have hz1 : ContDiff ℝ 1 z := hz_cd.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz_cd.of_le (by norm_num)
  have hzi_cd : ContDiff ℝ 3 zi := hz_cd.inner (𝕜 := ℝ) contDiff_const
  have hzj_cd : ContDiff ℝ 3 zj := hz_cd.inner (𝕜 := ℝ) contDiff_const
  have hdzj_cd2 : ContDiff ℝ 2 (fderiv ℝ zj) := (contDiff_succ_iff_fderiv.mp hzj_cd).2.2
  have hδj_cd : ContDiff ℝ 2 δj :=
    (((contDiff_id : ContDiff ℝ 2 id).inner (𝕜 := ℝ) contDiff_const).mul
      (hzj_cd.of_le (by norm_num))).sub (hdzj_cd2.clm_apply contDiff_const)
  have hd_cont (k m : Fin (Module.finrank ℝ E)) :
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ ⟪z y, b k⟫_ℝ) x (b m)) := by
    simp_rw [coord_fderiv hz1]
    exact ((hz1.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner continuous_const
  have hdd_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ zj) x (b j) (b i)) :=
    ((hdzj_cd2.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
      continuous_const
  have hdδj_cont : Continuous (fun x ↦ fderiv ℝ δj x (b i)) :=
    (hδj_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hδj_fd (x : E) :
      fderiv ℝ δj x (b i) =
        ⟪b i, b j⟫_ℝ * zj x + ⟪x, b j⟫_ℝ * fderiv ℝ zj x (b i) -
          fderiv ℝ (fderiv ℝ zj) x (b i) (b j) := by
    have ha := (hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_const (b j) x)
    have hb := (hzj_cd.differentiable (by norm_num) x).hasFDerivAt
    have hc := ((hdzj_cd2.differentiable (by norm_num) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (b j) x))
    change fderiv ℝ ((fun y ↦ ⟪id y, b j⟫_ℝ) * zj - (fun y ↦ fderiv ℝ zj y (b j))) x (b i) = _
    rw [((ha.mul hb).sub hc).fderiv]
    simp [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hδj_bd (x : E) : |δj x| ≤ (A₀' + B₀) + (A₀' + A₁') * ‖x‖ ^ 2 :=
    abs_coordDiv_le hz1 hA hB₀ (b.orthonormal.1 j) x
  have hstep1 : ∫ x, δi x * δj x ∂γ = ∫ x, zi x * fderiv ℝ δj x (b i) ∂γ := by
    have hprod_cd : ContDiff ℝ 1 (fun x ↦ zi x * δj x) :=
      (hzi_cd.of_le (by norm_num)).mul (hδj_cd.of_le one_le_two)
    have hprod_fd (x : E) :
        fderiv ℝ (fun y ↦ zi y * δj y) x (b i) =
          fderiv ℝ zi x (b i) * δj x + zi x * fderiv ℝ δj x (b i) := by
      have h1 := ((hzi_cd.differentiable (by norm_num) x).hasFDerivAt.mul
        (hδj_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
      change fderiv ℝ (zi * δj) x (b i) = _
      rw [h1]; simp [add_apply, smul_apply, smul_eq_mul]; ring
    have hxh : Integrable (fun x ↦ ⟪x, b i⟫_ℝ * (zi x * δj x)) γ :=
      (integrable_mul_poly_two_two ((continuous_id.inner continuous_const).mul hzi_cd.continuous)
        hδj_cd.continuous hA₀'_nn (by positivity) (by positivity) (by positivity)
        (abs_coord_mul_inner_le hA (b.orthonormal.1 i) (b.orthonormal.1 i)) hδj_bd).congr
        (ae_of_all _ fun x ↦ mul_assoc _ _ _)
    have hδj_fd_bd (x : E) :
        |fderiv ℝ δj x (b i)| ≤ (A₀' + B₀ + B₁ + A₁') + (A₁' + B₀) * ‖x‖ ^ 2 := by
      rw [hδj_fd]
      have hxj : |⟪x, b j⟫_ℝ| ≤ ‖x‖ :=
        (abs_real_inner_le_norm x (b j)).trans_eq (by rw [b.orthonormal.1 j, mul_one])
      have h1 : |⟪b i, b j⟫_ℝ| ≤ 1 := by
        simpa [b.orthonormal.1 i, b.orthonormal.1 j] using abs_real_inner_le_norm (b i) (b j)
      have h2 := abs_coord_le hA (b.orthonormal.1 j) x
      have h3 : |fderiv ℝ zj x (b i)| ≤ B₀ := by
        simpa [b.orthonormal.1 i] using abs_fderiv_coord_le hz1 hB₀ (b.orthonormal.1 j) x (b i)
      have h4 : |fderiv ℝ (fderiv ℝ zj) x (b i) (b j)| ≤ B₁ := by
        simpa [b.orthonormal.1 i, b.orthonormal.1 j] using
          abs_sndFDeriv_coord_le hz2 hB₁ (b.orthonormal.1 j) x (b i) (b j)
      have hx := norm_nonneg x
      calc |⟪b i, b j⟫_ℝ * zj x + ⟪x, b j⟫_ℝ * fderiv ℝ zj x (b i) -
              fderiv ℝ (fderiv ℝ zj) x (b i) (b j)|
          ≤ |⟪b i, b j⟫_ℝ| * |zj x| + |⟪x, b j⟫_ℝ| * |fderiv ℝ zj x (b i)| +
              |fderiv ℝ (fderiv ℝ zj) x (b i) (b j)| := by
            have h12 := abs_add_le (⟪b i, b j⟫_ℝ * zj x) (⟪x, b j⟫_ℝ * fderiv ℝ zj x (b i))
            simp only [abs_mul] at h12
            exact (abs_sub _ _).trans (add_le_add h12 le_rfl)
        _ ≤ 1 * (A₀' + A₁' * ‖x‖) + ‖x‖ * B₀ + B₁ := by gcongr
        _ ≤ (A₀' + B₀ + B₁ + A₁') + (A₁' + B₀) * ‖x‖ ^ 2 := by
            nlinarith [sq_nonneg (‖x‖ - 1)]
    have hint_t1 : Integrable (fun x ↦ fderiv ℝ zi x (b i) * δj x) γ :=
      integrable_mul_poly_one_two (hd_cont i i) hδj_cd.continuous hB0 (by positivity)
        (by positivity) (fun x ↦ by
          simpa [b.orthonormal.1 i] using abs_fderiv_coord_le hz1 hB₀ (b.orthonormal.1 i) x (b i))
        hδj_bd
    have hint_t2 : Integrable (fun x ↦ zi x * fderiv ℝ δj x (b i)) γ :=
      integrable_mul_poly_two_two hzi_cd.continuous hdδj_cont (by positivity) (by positivity)
        (by positivity) (by positivity)
        (fun x ↦ (abs_coord_le hA (b.orthonormal.1 i) x).trans (poly1_le_add hA₀'_nn hA₁'_nn ‖x‖))
        hδj_fd_bd
    have hdh : Integrable (fun x ↦ fderiv ℝ (fun y ↦ zi y * δj y) x (b i)) γ :=
      (hint_t1.add hint_t2).congr (ae_of_all _ fun x ↦ (hprod_fd x).symm)
    have hibp' : ∫ x, ⟪x, b i⟫_ℝ * (zi x * δj x) ∂γ =
        ∫ x, (fderiv ℝ zi x (b i) * δj x + zi x * fderiv ℝ δj x (b i)) ∂γ :=
      (integral_inner_mul_eq_integral_fderiv_stdGaussian hprod_cd i hxh hdh).trans
        (integral_congr_ae (ae_of_all _ hprod_fd))
    rw [integral_add hint_t1 hint_t2] at hibp'
    have hδi_mul (x : E) :
        δi x * δj x = ⟪x, b i⟫_ℝ * (zi x * δj x) - fderiv ℝ zi x (b i) * δj x := by
      dsimp only [δi]; ring
    simp_rw [hδi_mul]
    rw [integral_sub hxh hint_t1, hibp']
    ring
  have hxh2 : Integrable (fun x ↦ ⟪x, b j⟫_ℝ * (zi x * fderiv ℝ zj x (b i))) γ :=
    (integrable_mul_poly_one_two (hd_cont j i)
      ((continuous_id.inner continuous_const).mul hzi_cd.continuous) hB0 hA₀'_nn (by positivity)
      (fun x ↦ by
        simpa [b.orthonormal.1 i] using abs_fderiv_coord_le hz1 hB₀ (b.orthonormal.1 j) x (b i))
      (abs_coord_mul_inner_le hA (b.orthonormal.1 i) (b.orthonormal.1 j))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, id_eq]; ring)
  have hint_b : Integrable (fun x ↦ zi x * fderiv ℝ (fderiv ℝ zj) x (b j) (b i)) γ :=
    (integrable_mul_poly_one_two hdd_cont hzi_cd.continuous hB1 (by positivity) (by positivity)
      (fun x ↦ by
        simpa [b.orthonormal.1 j, b.orthonormal.1 i] using
          abs_sndFDeriv_coord_le hz2 hB₁ (b.orthonormal.1 j) x (b j) (b i))
      (fun x ↦ (abs_coord_le hA (b.orthonormal.1 i) x).trans
        (poly1_le_add hA₀'_nn hA₁'_nn ‖x‖))).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
  have hstep2 :
      ∫ x, ⟪x, b j⟫_ℝ * (zi x * fderiv ℝ zj x (b i)) ∂γ =
        ∫ x, fderiv ℝ zi x (b j) * fderiv ℝ zj x (b i) ∂γ +
          ∫ x, zi x * fderiv ℝ (fderiv ℝ zj) x (b j) (b i) ∂γ := by
    let g2 : E → ℝ := fun x ↦ zi x * fderiv ℝ zj x (b i)
    have hg2_cd : ContDiff ℝ 1 g2 :=
      (hzi_cd.of_le (by norm_num)).mul ((hdzj_cd2.of_le one_le_two).clm_apply contDiff_const)
    have hg2_fd (x : E) :
        fderiv ℝ g2 x (b j) =
          fderiv ℝ zi x (b j) * fderiv ℝ zj x (b i) +
            zi x * fderiv ℝ (fderiv ℝ zj) x (b j) (b i) := by
      have ha := (hzi_cd.differentiable (by norm_num) x).hasFDerivAt
      have hb := ((hdzj_cd2.differentiable (by norm_num) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const (b i) x))
      change fderiv ℝ (zi * fun y ↦ fderiv ℝ zj y (b i)) x (b j) = _
      rw [(ha.mul hb).fderiv]; simp [add_apply, smul_apply, smul_eq_mul]; ring
    have hint_a := integrable_fderiv_coord_mul_stdGaussian hz1 hB₀ i j j i
    have hdh2 : Integrable (fun x ↦ fderiv ℝ g2 x (b j)) γ :=
      (hint_a.add hint_b).congr (ae_of_all _ fun x ↦ (hg2_fd x).symm)
    have hibp' : ∫ x, ⟪x, b j⟫_ℝ * (zi x * fderiv ℝ zj x (b i)) ∂γ =
        ∫ x, (fderiv ℝ zi x (b j) * fderiv ℝ zj x (b i) +
          zi x * fderiv ℝ (fderiv ℝ zj) x (b j) (b i)) ∂γ :=
      (integral_inner_mul_eq_integral_fderiv_stdGaussian hg2_cd j hxh2 hdh2).trans
        (integral_congr_ae (ae_of_all _ hg2_fd))
    rwa [integral_add hint_a hint_b] at hibp'
  have hsymm (x : E) :
      fderiv ℝ (fderiv ℝ zj) x (b i) (b j) = fderiv ℝ (fderiv ℝ zj) x (b j) (b i) :=
    ((hzj_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq (b i) (b j)
  have hint_c1 := integrable_coord_mul_stdGaussian hz_cd.continuous hA i j
  have h12 : Integrable
      (fun x ↦ ⟪b i, b j⟫_ℝ * zi x * zj x + ⟪x, b j⟫_ℝ * (zi x * fderiv ℝ zj x (b i))) γ :=
    hint_c1.add hxh2
  have hrewrite (x : E) :
      zi x * fderiv ℝ δj x (b i) =
        ⟪b i, b j⟫_ℝ * zi x * zj x + ⟪x, b j⟫_ℝ * (zi x * fderiv ℝ zj x (b i)) -
          zi x * fderiv ℝ (fderiv ℝ zj) x (b j) (b i) := by
    rw [hδj_fd, hsymm]; ring
  rw [hstep1]; simp_rw [hrewrite]
  rw [integral_sub h12 hint_b, integral_add hint_c1 hxh2, hstep2]; ring

private lemma hs_sym_sum_expand {n : ℕ} (a : Fin n → Fin n → ℝ) :
    2 * ∑ j : Fin n, ∑ i : Fin n, ((a i j + a j i) / 2) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (a i j ^ 2 + a i j * a j i) := by
  have hsum : (∑ j : Fin n, ∑ i : Fin n, ((a i j + a j i) / 2) ^ 2) =
      (1 / 4 : ℝ) * (∑ j, ∑ i, a i j ^ 2) + (1 / 2 : ℝ) * (∑ j, ∑ i, a i j * a j i) +
        (1 / 4 : ℝ) * (∑ j, ∑ i, a j i ^ 2) := by
    simp_rw [show ∀ u v : ℝ, ((u + v) / 2) ^ 2 =
        (1 / 4 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * (u * v) + (1 / 4 : ℝ) * v ^ 2 by intro u v; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, Finset.sum_comm (f := fun j i ↦ a j i ^ 2),
    Finset.sum_comm (f := fun j i ↦ a i j ^ 2),
    Finset.sum_comm (f := fun j i ↦ a i j * a j i)]
  simp_rw [Finset.sum_add_distrib]; ring

/-- **Gaussian Bochner--Korn identity on centered smooth fields**: for any $z \in C^3(E, E)$ with
linear growth, bounded derivatives up to order 3, $\int z\,d\gamma = 0$, and
$\int D z\,d\gamma = 0$, $\int \|z\|^2\,d\gamma \le 2\int \|\nabla_s z\|_{\mathrm{HS}}^2\,d\gamma$.
-/
theorem gaussian_bochner_identity_centered {z : E → E} (hz_cd : ContDiff ℝ 3 z)
    {A₀ A₁ B₀ B₁ B₂ : ℝ} (hA : ∀ x : E, ‖z x‖ ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ z x‖ ≤ B₀) (hB₁ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ z) x‖ ≤ B₁)
    (hB₂ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ z)) x‖ ≤ B₂)
    (hz_mean : ∫ x, z x ∂stdGaussian E = 0) (hdz_mean : ∫ x, fderiv ℝ z x ∂stdGaussian E = 0) :
    ∫ x, ‖z x‖ ^ 2 ∂stdGaussian E ≤
      2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad z x) ∂stdGaussian E := by
  let γ := stdGaussian E; let b := stdOrthonormalBasis ℝ E
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ z 0)).trans (hB₀ 0)
  have hB1 : 0 ≤ B₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ z) 0)).trans (hB₁ 0)
  have hB2 : 0 ≤ B₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ z)) 0)).trans (hB₂ 0)
  let A₀' : ℝ := max A₀ 0; let A₁' : ℝ := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0; have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  have hA' (x : E) : ‖z x‖ ≤ A₀' + A₁' * ‖x‖ :=
    (hA x).trans (add_le_add (le_max_left A₀ 0)
      (mul_le_mul_of_nonneg_right (le_max_left A₁ 0) (norm_nonneg x)))
  have hz1 : ContDiff ℝ 1 z := hz_cd.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz_cd.of_le (by norm_num)
  let zk (k : Fin (Module.finrank ℝ E)) : E → ℝ := fun x ↦ ⟪z x, b k⟫_ℝ
  let δk (k : Fin (Module.finrank ℝ E)) : E → ℝ :=
    fun x ↦ ⟪x, b k⟫_ℝ * zk k x - fderiv ℝ (zk k) x (b k)
  have hzk_cont (k : Fin (Module.finrank ℝ E)) : Continuous (zk k) :=
    hz_cd.continuous.inner continuous_const
  have hfd_cont (k j : Fin (Module.finrank ℝ E)) :
      Continuous (fun x ↦ fderiv ℝ (zk k) x (b j)) := by
    dsimp only [zk]; simp_rw [coord_fderiv hz1]
    exact ((hz1.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner continuous_const
  have hint_f1 (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ (fderiv ℝ (zk i) x (b j)) ^ 2) γ := by
    simpa only [sq] using integrable_fderiv_coord_mul_stdGaussian hz1 hB₀ i j i j
  have hint_f2 (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ fderiv ℝ (zk i) x (b j) * fderiv ℝ (zk j) x (b i)) γ :=
    integrable_fderiv_coord_mul_stdGaussian hz1 hB₀ i j j i
  have hhs_pt (x : E) :
      TauCeti.PDE.eucHsSq (fderiv ℝ z x) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (fderiv ℝ (zk i) x (b j)) ^ 2 := by
    rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord_fderiv hz1, real_inner_comm (b i), sq]
  have hgap :
      2 * ∫ x, ‖z x‖ ^ 2 ∂γ ≤ ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ z x) ∂γ := by
    have hcoord (k : Fin (Module.finrank ℝ E)) :
        2 * ∫ x, (zk k x) ^ 2 ∂γ ≤
          ∑ j : Fin (Module.finrank ℝ E), ∫ x, (fderiv ℝ (zk k) x (b j)) ^ 2 ∂γ := by
      have hzk_cd : ContDiff ℝ 3 (zk k) := hz_cd.inner (𝕜 := ℝ) contDiff_const
      have hzk_int : Integrable z γ :=
        (integrable_norm_iff hz_cd.continuous.aestronglyMeasurable).mp
          (integrable_of_poly_bound_stdGaussian hz_cd.continuous.norm.aestronglyMeasurable
            (C := A₀' + A₁') (k := 1) fun x ↦ by
              rw [abs_of_nonneg (norm_nonneg _), pow_one]
              nlinarith [hA' x, hA₀'_nn, hA₁'_nn, norm_nonneg x])
      have hdz_int : Integrable (fderiv ℝ z) γ :=
        Integrable.of_bound (hz_cd.continuous_fderiv (by norm_num)).aestronglyMeasurable B₀
          (ae_of_all _ hB₀)
      refine second_order_gaussian_poincare hzk_cd (A₀ := A₀') (A₁ := A₁') (B₀ := B₀)
        (B₁ := B₁) (B₂ := B₂)
        (fun x ↦ abs_coord_le hA (b.orthonormal.1 k) x |>.trans_eq (by simp [A₀', A₁']))
        (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ hB0 fun v ↦
          abs_fderiv_coord_le hz1 hB₀ (b.orthonormal.1 k) x v)
        (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ hB1 fun v ↦
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB1 (norm_nonneg v)) fun w ↦
            abs_sndFDeriv_coord_le hz2 hB₁ (b.orthonormal.1 k) x v w)
        (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ hB2 fun u ↦
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB2 (norm_nonneg u)) fun v ↦
            ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (mul_nonneg hB2 (norm_nonneg u)) (norm_nonneg v)) fun w ↦
              abs_thirdFDeriv_coord_le hz_cd hB₂ (b.orthonormal.1 k) x u v w)
        (by
          have h1 := (innerSL ℝ (b k)).integral_comp_comm hzk_int
          simp only [innerSL_apply_apply] at h1
          have hcomm0 : ∫ x, ⟪z x, b k⟫_ℝ ∂γ = ∫ x, ⟪b k, z x⟫_ℝ ∂γ :=
            integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
          change ∫ x, ⟪z x, b k⟫_ℝ ∂γ = 0
          rw [hcomm0, h1, hz_mean, inner_zero_right])
        (fun j ↦ by
          dsimp only [zk]; simp_rw [coord_fderiv hz1]
          have hint_j := (ContinuousLinearMap.apply ℝ E (b j)).integrable_comp hdz_int
          have h1 := (innerSL ℝ (b k)).integral_comp_comm hint_j
          simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply] at h1
          have hcomm : ∫ x, ⟪fderiv ℝ z x (b j), b k⟫_ℝ ∂γ =
              ∫ x, ⟪b k, fderiv ℝ z x (b j)⟫_ℝ ∂γ :=
            integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
          have happ : ∫ x, fderiv ℝ z x (b j) ∂γ = (∫ x, fderiv ℝ z x ∂γ) (b j) :=
            (ContinuousLinearMap.integral_apply hdz_int (b j)).symm
          rw [hcomm, h1, happ, hdz_mean, zero_apply, inner_zero_right])
    have hnorm_sum (x : E) : ‖z x‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ E), (zk k x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (z x) (z x)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [zk]; rw [real_inner_comm (b k) (z x), sq]
    have hint_zk (k : Fin (Module.finrank ℝ E)) : Integrable (fun x ↦ (zk k x) ^ 2) γ := by
      simpa only [(stdOrthonormalBasis ℝ E).orthonormal.1 k, real_inner_self_eq_norm_sq,
        one_pow, one_mul, sq, zk] using integrable_coord_mul_stdGaussian hz_cd.continuous hA k k
    simp_rw [hnorm_sum, hhs_pt]
    rw [integral_finsetSum _ fun k _ ↦ hint_zk k, Finset.mul_sum,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint_f1 k j]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_f1 k j]; exact hcoord k
  have hbochner :
      ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ z x) ∂γ ≤
        2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad z x) ∂γ + ∫ x, ‖z x‖ ^ 2 ∂γ := by
    have hδ_cont (k : Fin (Module.finrank ℝ E)) : Continuous (δk k) :=
      ((continuous_id.inner continuous_const).mul (hzk_cont k)).sub (hfd_cont k k)
    have hsym_pt (x : E) :
        2 * TauCeti.PDE.eucHsSq (symGrad z x) =
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ((fderiv ℝ (zk i) x (b j)) ^ 2 +
              fderiv ℝ (zk i) x (b j) * fderiv ℝ (zk j) x (b i)) := by
      rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b]
      have hcol (j : Fin (Module.finrank ℝ E)) :
          ‖symGrad z x (b j)‖ ^ 2 =
            ∑ i : Fin (Module.finrank ℝ E),
              ((fderiv ℝ (zk i) x (b j) + fderiv ℝ (zk j) x (b i)) / 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym_ij : ⟪symGrad z x (b j), b i⟫_ℝ =
            (fderiv ℝ (zk i) x (b j) + fderiv ℝ (zk j) x (b i)) / 2 := by
          rw [inner_symGrad, coord_fderiv hz1, coord_fderiv hz1, real_inner_comm (b j)]; ring
        conv_lhs => arg 2; rw [real_inner_comm]
        rw [hsym_ij]; ring
      simp_rw [hcol]
      exact hs_sym_sum_expand (fun i j ↦ fderiv ℝ (zk i) x (b j))
    have hnorm_pt (x : E) :
        ‖z x‖ ^ 2 =
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ⟪b i, b j⟫_ℝ * zk i x * zk j x := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (z x) (z x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : ∑ j : Fin (Module.finrank ℝ E), ⟪b i, b j⟫_ℝ * zk i x * zk j x =
          zk i x * zk i x := by
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
        · intro j _ hji; rw [b.orthonormal.2 hji.symm]; ring
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hrow]; dsimp only [zk]; rw [real_inner_comm (b i)]
    have hdiv_sq : 0 ≤ ∫ x, (∑ i : Fin (Module.finrank ℝ E), δk i x) ^ 2 ∂γ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hint_δδ (i j : Fin (Module.finrank ℝ E)) : Integrable (fun x ↦ δk i x * δk j x) γ :=
      integrable_mul_poly_two_two (hδ_cont i) (hδ_cont j) (by positivity) (by positivity)
        (by positivity) (by positivity)
        (fun x ↦ abs_coordDiv_le hz1 hA hB₀ (b.orthonormal.1 i) x)
        (fun x ↦ abs_coordDiv_le hz1 hA hB₀ (b.orthonormal.1 j) x)
    have hdiv_expand :
        ∫ x, (∑ i : Fin (Module.finrank ℝ E), δk i x) ^ 2 ∂γ =
          ∫ x, ‖z x‖ ^ 2 ∂γ +
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ∫ x, fderiv ℝ (zk i) x (b j) * fderiv ℝ (zk j) x (b i) ∂γ := by
      have hsq_pt (x : E) :
          (∑ i : Fin (Module.finrank ℝ E), δk i x) ^ 2 =
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E), δk i x * δk j x := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      have hint_c (i j : Fin (Module.finrank ℝ E)) :=
        integrable_coord_mul_stdGaussian hz_cd.continuous hA i j
      simp_rw [hsq_pt, hnorm_pt]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_δδ i j,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_c i j,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_δδ i j,
        integral_finsetSum _ fun j _ ↦ hint_c i j, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ integral_divergence_coord_inner hz_cd hA hB₀ hB₁ i j
    have hsym_int :
        2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad z x) ∂γ =
          ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ z x) ∂γ +
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ∫ x, fderiv ℝ (zk i) x (b j) * fderiv ℝ (zk j) x (b i) ∂γ := by
      rw [← integral_const_mul]
      simp_rw [hsym_pt, hhs_pt, Finset.sum_add_distrib]
      rw [integral_add
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_f1 i j)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_f2 i j),
        add_right_inj,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_f2 i j]
      refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_f2 i j
    linarith
  linarith

end GaussianBochner

end Papers.arxiv_2405_01441
