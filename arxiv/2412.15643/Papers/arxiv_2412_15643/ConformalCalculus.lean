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

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal

/-!
# Conformal Metric Calculus and Dirichlet Eigenvalue Formulation

Foundational conformally flat Riemannian geometry and preliminaries for Luo and Zheng
(`arXiv:2412.15643`):

1. **Conformally flat open domains (`ConformalOpen`)**: for any open subset `U` of
   `EuclideanSpace ℝ (Fin n)` with its canonical flat Riemannian metric `g` and any smooth
   conformal factor `f : U → ℝ`, we construct the conformally rescaled metric
   `g̃ = e^(2f) g` via `Bundle.ContMDiffRiemannianMetric.rescale` and equip `U` with `g̃` via
   `TauCeti.WithMetric`.
2. **Conformal gradient, Laplacian, and divergence identities**:
   * `inner_mgradient_conformal`: `⟪∇̃ u, ∇̃ w⟫_{g̃} = e^(-2f) ⟪∇ u, ∇ v⟫_g`.
   * `laplaceBeltrami_conformal`: `Δ̃ u = e^(-2f) (Δ_g u + (n - 2) ⟪∇ f, ∇ u⟫_g)`.
   * `laplaceBeltrami_mul_conformal`:
     `Δ̃ (u v) = (Δ̃ u) v + (Δ̃ v) u + 2 e^(-2f) ⟪∇ u, ∇ v⟫_g`.
   * `divergence_exp_smul_mgradient_conformal`:
     `diṽ (e^(-2f) ∇̃ f) = e^(-4f) ((n - 4) ‖∇ f‖_g^2 + Δ_g f)`.
3. **Variational Rayleigh–Ritz bridge**:
   * `rayleigh_quotient_le_of_dirichletEigenvalue`: connects `L²`-orthogonal smooth test
     functions on `Ω` to the variational Courant–Fischer eigenvalues
     `TauCeti.Manifold.dirichletEigenvalue`.

## Main declarations

* `Eucl`, `flatMetricOpen`, `conformalMetricOpen`, `ConformalOpen`, `coordFun`
* `inner_mgradient_conformal`, `laplaceBeltrami_conformal`, `laplaceBeltrami_mul_conformal`
* `divergence_exp_smul_mgradient_conformal`
* `rayleigh_quotient_le_of_dirichletEigenvalue`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.15643`):
* Section 1: Dirichlet Laplacian eigenvalue formulation and
  Rayleigh–Ritz characterization.
* Section 2 (unlabelled inner-product identity, `(2.1)`, and `(2.2)` `\label{multiply function}`):
  conformal gradient pairing, conformal Laplace–Beltrami operator, and product rule.
* Section 4 (`(4.4)` `\label{compute}`) and Section 5 (`(5.5)` `\label{compute*2}`):
  conformal divergence formula for `e^(-2f) ∇̃ f`.
-/

public section

open Bundle MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2412_15643

/-! ### Section 1: Conformally Flat Open Domains in `ℝⁿ` -/

/-- Standard `n`-dimensional Euclidean inner product space `ℝⁿ`. -/
abbrev Eucl (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical `C^∞` flat Riemannian metric on an open subset `U` of `EuclideanSpace ℝ (Fin n)`,
obtained by restricting `riemannianMetricVectorSpace`. -/
@[expose] def flatMetricOpen {n : ℕ} (U : Opens (Eucl n)) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Eucl n) ∞ (Eucl n)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
  let g0 := (riemannianMetricVectorSpace (Eucl n)).restrictOpenTangentSpace U
  { inner := g0.inner
    symm := g0.symm
    pos := g0.pos
    isVonNBounded := g0.isVonNBounded
    contMDiff := g0.contMDiff.of_le le_top }

/-- Conformal rescaling `g̃ = e^(2f) g` of the flat Riemannian metric on `U` by a smooth real
function `f : U → ℝ`. -/
@[expose] def conformalMetricOpen {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Eucl n) ∞ (Eucl n)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
  (flatMetricOpen U).rescale (fun x ↦ Real.exp (2 * f x))
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf))
    (fun x ↦ Real.exp_pos (2 * f x))

/-- The open subset `U ⊆ ℝⁿ` equipped with the conformally flat Riemannian metric
`g̃ = e^(2f) g`. -/
abbrev ConformalOpen {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) : Type :=
  TauCeti.WithMetric (conformalMetricOpen hf)

/-- The canonical Euclidean coordinate `x_p` on `ConformalOpen hf`. -/
@[expose] def coordFun {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (p : Fin n) (x : ConformalOpen hf) : ℝ :=
  x.ofWithMetric.1 p

@[simp]
lemma coordFun_apply {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (p : Fin n) (x : ConformalOpen hf) :
    coordFun hf p x = x.ofWithMetric.1 p :=
  rfl

lemma contMDiff_coordFun {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (p : Fin n) :
    ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (coordFun hf p) := by
  have hproj : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).contDiff
  exact hproj.contMDiff.comp
    (contMDiff_subtype_val.comp TauCeti.WithMetric.contMDiff_ofWithMetric)

/-! ### Section 2: Conformal Gradient, Laplace–Beltrami, and Divergence Formulas -/

section ConformalIdentities

variable {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
  (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)

/-- **Conformal gradient inner product** (`arXiv:2412.15643`, Section 2):
for `g̃ = e^(2f) g`, `⟪∇̃ u, ∇̃ w⟫_{g̃} = e^(-2f) ⟪∇ u, ∇ w⟫_g`. -/
theorem inner_mgradient_conformal (u w : U → ℝ) (y : U) :
    inner ℝ
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (u ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric (conformalMetricOpen hf) y))
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (w ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric (conformalMetricOpen hf) y)) =
      Real.exp (-2 * f y) *
        inner ℝ
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (u ∘ TauCeti.WithMetric.ofWithMetric)
            (TauCeti.WithMetric.toWithMetric (flatMetricOpen U) y))
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (w ∘ TauCeti.WithMetric.ofWithMetric)
            (TauCeti.WithMetric.toWithMetric (flatMetricOpen U) y)) := by
  have h := TauCeti.WithMetric.inner_mgradient_rescale
    (I := 𝓘(ℝ, Eucl n)) (g := flatMetricOpen U)
    (hf := Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf))
    (hf_pos := fun z ↦ Real.exp_pos (2 * f z)) u w y
  simp only [conformalMetricOpen, Function.comp_apply, Pi.mul_apply, Real.exp_neg, neg_mul]
    at h ⊢
  exact h

/-- **Conformal Laplace–Beltrami formula** (`arXiv:2412.15643`, Equation `(2.1)`):
for `g̃ = e^(2f) g` on an `n`-dimensional open domain `U ⊆ ℝⁿ`,
`Δ̃ u = e^(-2f) (Δ_g u + (n - 2) ⟪∇ f, ∇ u⟫_g)`. -/
theorem laplaceBeltrami_conformal {u : U → ℝ} {y : U}
    (hu : ContMDiffAt 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u y) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) u y) =
      Real.exp (-2 * f y) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) u y +
            ((n : ℝ) - 2) *
              inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)
                (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) u y)) := by
  have hphi : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (fun z : U ↦ Real.exp (2 * f z)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf)
  have hres := (flatMetricOpen U).laplaceBeltrami_rescale (I := 𝓘(ℝ, Eucl n)) (by simp)
    hphi (fun z ↦ Real.exp_pos (2 * f z)) hu
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ Real.exp (2 * f z)) y =
      (2 * Real.exp (2 * f y)) • TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * f y)) (f y) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (f y) := by
        simpa using (hasDerivAt_id (f y)).const_mul 2
      exact ((Real.hasDerivAt_exp (2 * f y)).comp (f y) h1).congr_deriv (mul_comm _ _)
    exact TauCeti.Manifold.mgradient_comp_hasDerivAt (I := 𝓘(ℝ, Eucl n))
      (g := fun t : ℝ ↦ Real.exp (2 * t)) (f := f) hd
      ((hf.mdifferentiable (by simp)) y)
  have hfin : Module.finrank ℝ (Eucl n) = n := finrank_euclideanSpace_fin
  rw [conformalMetricOpen, hres, hgrad, hfin, real_inner_smul_left]
  have hexp_ne : Real.exp (2 * f y) ≠ 0 := (Real.exp_pos _).ne'
  rw [← Real.exp_neg, neg_mul]
  field_simp [hexp_ne]

/-- **Conformal Laplace–Beltrami product rule** (`arXiv:2412.15643`, Equation `(2.2)`):
`Δ̃ (u v) = (Δ̃ u) v + (Δ̃ v) u + 2 ⟪∇̃ u, ∇̃ v⟫_{g̃}`. -/
theorem laplaceBeltrami_mul_conformal {u v : ConformalOpen hf → ℝ}
    (hu : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u)
    (hv : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v) (x : ConformalOpen hf) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) (u * v) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) u x * v x +
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) v x * u x +
        2 * inner ℝ
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) u x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) v x) := by
  rw [TauCeti.Manifold.laplaceBeltrami_mul 𝓘(ℝ, Eucl n) hu hv x]
  ring

/-- **Conformal vector-field divergence formula** (`arXiv:2412.15643`, Equations `(4.4)` and
`(5.5)`): on `(U, g̃)` with `g̃ = e^(2f) g`,
`diṽ (e^(-2f) ∇̃ f) = e^(-4f) ((n - 4) ‖∇ f‖_g^2 + Δ_g f)`. -/
theorem divergence_exp_smul_mgradient_conformal (y : U) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
      TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n)
        (fun z : U ↦ Real.exp (-2 * f z) • TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f z) y) =
      Real.exp (-4 * f y) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          ((n : ℝ) - 4) * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y‖ ^ 2 +
            TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) f y) := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
  have hweight : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 (fun z : U ↦ Real.exp (-2 * f z)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hf.of_le (by simp)))
  have hgradf : ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
      (fun z : U ↦ (⟨z, TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f z⟩ :
        TangentBundle 𝓘(ℝ, Eucl n) U)) := by
    simpa only [one_add_one_eq_two] using
      TauCeti.Manifold.contMDiff_mgradient (I := 𝓘(ℝ, Eucl n)) (n := 1)
        (f := f) (hf.of_le (by simp))
  have hdiv : TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n)
      ((fun z : U ↦ Real.exp (-2 * f z)) •
        (fun z : U ↦ TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f z)) y =
      Real.exp (-2 * f y) *
        TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n)
          (fun z : U ↦ TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f z) y +
      mvfderiv 𝓘(ℝ, Eucl n) (fun z : U ↦ Real.exp (-2 * f z)) y
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y) :=
    TauCeti.Manifold.divergence_smul_function 𝓘(ℝ, Eucl n)
      (fun z : U ↦ Real.exp (-2 * f z))
      (fun z : U ↦ TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f z) y
      (hweight.mdifferentiableAt one_ne_zero) ((hgradf y).mdifferentiableAt one_ne_zero)
  change TauCeti.Manifold.divergence 𝓘(ℝ, Eucl n)
      ((fun z : U ↦ Real.exp (-2 * f z)) •
        (fun z : U ↦ TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f z)) y = _
  rw [hdiv, ← TauCeti.Manifold.laplaceBeltrami_def, ← TauCeti.Manifold.inner_mgradient]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * f y)) (f y) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) (f y) := by
      simpa using (hasDerivAt_id (f y)).const_mul (-2)
    exact ((Real.hasDerivAt_exp (-2 * f y)).comp (f y) h1).congr_deriv (mul_comm _ _)
  change Real.exp (-2 * f y) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Eucl n) f y +
      inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) ((fun t : ℝ ↦ Real.exp (-2 * t)) ∘ f) y)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y) = _
  rw [TauCeti.Manifold.mgradient_comp_hasDerivAt (I := 𝓘(ℝ, Eucl n))
    (g := fun t : ℝ ↦ Real.exp (-2 * t)) (f := f) hd
    ((hf.mdifferentiable (by simp)) y), real_inner_smul_left]
  have hlap := laplaceBeltrami_conformal hf (hf.of_le (by simp)).contMDiffAt (y := y)
  have hgrad_rescale :
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y) =
      Real.exp (-2 * f y) •
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y) := by
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    apply ext_inner_right ℝ
    intro w
    rw [TauCeti.Manifold.inner_mgradient, real_inner_smul_left]
    set gf := (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)
    have hflat : (flatMetricOpen U).inner y gf w = mvfderiv 𝓘(ℝ, Eucl n) f y w := by
      let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩
      exact TauCeti.Manifold.inner_mgradient (f := f) (x := y) w
    have hconf : (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        inner ℝ gf w) = Real.exp (2 * f y) * (flatMetricOpen U).inner y gf w :=
      (flatMetricOpen U).rescale_inner _ _ _ y gf w
    rw [hconf, hflat, ← mul_assoc, ← Real.exp_add]
    ring_nf; simp only [Real.exp_zero, one_mul]
  have hinner_f :
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)) =
      Real.exp (-2 * f y) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y‖ ^ 2) := by
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    dsimp only
    rw [hgrad_rescale, real_inner_smul_left, real_inner_smul_right]
    set gf := (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)
    have hflat : (flatMetricOpen U).inner y gf gf =
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y‖ ^ 2) := by
      let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩
      exact real_inner_self_eq_norm_sq gf
    have hconf : (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        inner ℝ gf gf) = Real.exp (2 * f y) * (flatMetricOpen U).inner y gf gf :=
      (flatMetricOpen U).rescale_inner _ _ _ y gf gf
    rw [hconf, hflat, ← mul_assoc (Real.exp (-2 * f y)), ← Real.exp_add]
    ring_nf; rw [← Real.exp_add]; ring_nf; rfl
  rw [hlap, hinner_f]
  have hexp : Real.exp (-2 * f y) * Real.exp (-2 * f y) = Real.exp (-4 * f y) := by
    rw [← Real.exp_add]
    ring_nf
  have hinner_flat :
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y)) =
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Eucl n) f y‖ ^ 2) := by
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    exact real_inner_self_eq_norm_sq _
  dsimp only
  rw [hinner_flat, ← hexp]
  ring

end ConformalIdentities

/-! ### Section 3: Variational Rayleigh–Ritz Bridge -/

section RayleighRitzBridge

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma linearIndependent_of_bilin_diag {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Type*} [Finite ι] (b : LinearMap.BilinForm ℝ X) (e : ι → X)
    (hdiag : ∀ i j, i ≠ j → b (e i) (e j) = 0) (hbpos : ∀ i, 0 < b (e i) (e i)) :
    LinearIndependent ℝ e := by
  cases nonempty_fintype ι
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : b (∑ j, c j • e j) (e i) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h0
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hbpos i).ne'
  · intro j _ hji
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hdiag j i hji, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Variational Rayleigh–Ritz inequality** (`arXiv:2412.15643`, Equation `(3.2)`):
if `u₀, …, u_{k-1} ∈ SmoothCompactSupport I Ω` are `L²`-orthonormal eigenfunctions of `-Δ` with
eigenvalues `lam 0, …, lam (k - 1)` strictly below `dirichletEigenvalue I Ω k`, then every
`φ ∈ SmoothCompactSupport I Ω` orthogonal to `u₀, …, u_{k-1}` satisfies
`dirichletEigenvalue I Ω k * massBilinForm I Ω φ φ ≤ dirichletBilinForm I Ω φ φ`. -/
theorem rayleigh_quotient_le_of_dirichletEigenvalue {Ω : Opens M} {k : ℕ}
    {lam : Fin k → ℝ} (u : Fin k → SmoothCompactSupport I Ω)
    (hortho : ∀ i j, massBilinForm I Ω (u i) (u j) = if i = j then 1 else 0)
    (heig : ∀ i, ∀ x ∈ (Ω : Set M),
      laplaceBeltrami I (u i : M → ℝ) x = -lam i * u i x)
    (hstrict : ∀ i, lam i < dirichletEigenvalue I Ω k)
    (φ : SmoothCompactSupport I Ω)
    (hφ_ortho : ∀ i, massBilinForm I Ω φ (u i) = 0) :
    dirichletEigenvalue I Ω k * massBilinForm I Ω φ φ ≤ dirichletBilinForm I Ω φ φ := by
  by_cases hφ0 : φ = 0
  · simp [hφ0]
  have hintegral_eig : ∀ (v : SmoothCompactSupport I Ω) (i : Fin k),
      ∫ x, v x * (-laplaceBeltrami I (u i : M → ℝ) x) ∂riemannianVolume I M =
        lam i * massBilinForm I Ω v (u i) := by
    intro v i
    rw [massBilinForm_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ (Ω : Set M)
    · rw [heig i x hx]
      ring
    · rw [v.eq_zero_of_notMem hx]
      simp
  have hdiag_d_u : ∀ i j, dirichletBilinForm I Ω (u i) (u j) =
      lam j * massBilinForm I Ω (u i) (u j) := by
    intro i j
    rw [dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami (I := I) (Ω := Ω) (u i) (u j)]
    convert hintegral_eig (u i) j using 1
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hdiag_d_φ : ∀ i, dirichletBilinForm I Ω φ (u i) = 0 := by
    intro i
    rw [dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami (I := I) (Ω := Ω) φ (u i)]
    have h0 : -∫ x, φ x * laplaceBeltrami I (u i : M → ℝ) x ∂riemannianVolume I M =
        lam i * massBilinForm I Ω φ (u i) := by
      rw [← hintegral_eig φ i, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [h0, hφ_ortho i, mul_zero]
  let e : Fin (k + 1) → SmoothCompactSupport I Ω := Fin.snoc u φ
  have hdiag_m : ∀ i j : Fin (k + 1), i ≠ j → massBilinForm I Ω (e i) (e j) = 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hij; exact absurd rfl hij
    · intro _; simp only [e, Fin.snoc_last, Fin.snoc_castSucc]; exact hφ_ortho j'
    · intro _
      simp only [e, Fin.snoc_castSucc, Fin.snoc_last, massBilinForm_comm]
      exact hφ_ortho i'
    · intro hij
      simp only [e, Fin.snoc_castSucc]
      have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
      rw [hortho i' j', ite_eq_right_iff]
      exact fun h ↦ absurd h hij'
  have hdiag_d : ∀ i j : Fin (k + 1), i ≠ j → dirichletBilinForm I Ω (e i) (e j) = 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hij; exact absurd rfl hij
    · intro _; simp only [e, Fin.snoc_last, Fin.snoc_castSucc]; exact hdiag_d_φ j'
    · intro _; simp only [e, Fin.snoc_castSucc, Fin.snoc_last, dirichletBilinForm_comm]
      exact hdiag_d_φ i'
    · intro hij
      simp only [e, Fin.snoc_castSucc]
      have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
      rw [hdiag_d_u i' j', hortho i' j', ite_eq_right_iff.mpr (fun h ↦ absurd h hij'), mul_zero]
  have hmpos : ∀ i : Fin (k + 1), 0 < massBilinForm I Ω (e i) (e i) := by
    intro i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simpa [e] using massBilinForm_isPosDefOn Ω φ trivial hφ0
    · simp [e, hortho i' i']
  have hne : ((dirichletBilinForm I Ω).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty := by
    have hli : LinearIndependent ℝ e := linearIndependent_of_bilin_diag _ e hdiag_m hmpos
    refine ⟨_, Submodule.span ℝ (Set.range e),
      ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range e), ?_⟩, rfl⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hcf := LinearMap.BilinForm.courantFischer_le_of_diag (V := ⊤)
    (a := dirichletBilinForm I Ω) (b := massBilinForm I Ω) e (fun _ ↦ trivial)
    (fun i hi ↦ by have h0 := hmpos i; rw [hi, map_zero] at h0; exact lt_irrefl 0 h0)
    (massBilinForm_isPosDefOn Ω) hdiag_m hdiag_d
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (dirichletBilinForm_isNonnegOn Ω) (massBilinForm_isPosDefOn Ω) k)
  rw [← dirichletEigenvalue_eq_smooth hne] at hcf
  have hle_ray : dirichletEigenvalue I Ω k ≤
      (dirichletBilinForm I Ω).rayleighQuotient (massBilinForm I Ω) φ := by
    by_contra hlt
    push Not at hlt
    have hsup_lt : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (k + 1) ↦
          (dirichletBilinForm I Ω).rayleighQuotient (massBilinForm I Ω) (e j)) <
        dirichletEigenvalue I Ω k := by
      rw [Finset.sup'_lt_iff]
      intro j _
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [e] using hlt
      · have hrayj :
            (dirichletBilinForm I Ω).rayleighQuotient (massBilinForm I Ω) (e j'.castSucc) =
              lam j' := by
          simp [e, LinearMap.BilinForm.rayleighQuotient_def, hdiag_d_u j' j', hortho j' j']
        rw [hrayj]
        exact hstrict j'
    exact not_lt_of_ge hcf hsup_lt
  exact (LinearMap.BilinForm.le_rayleighQuotient_iff (massBilinForm_isPosDefOn Ω φ trivial hφ0)).mp
    hle_ray

end RayleighRitzBridge

/-! ### Section 4: Flat Euclidean Submanifold Calculus Bridge -/

section FlatEuclideanBridge

open TauCeti.Manifold

/-- The open-submanifold inclusion `Subtype.val : U → Eucl n` is a local Riemannian isometry
from `(U, flatMetricOpen U)` to `(Eucl n, riemannianMetricVectorSpace (Eucl n))`. -/
theorem isLocalRiemannianIsometry_subtypeVal {n : ℕ} (U : Opens (Eucl n)) :
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun x : Eucl n ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
      ⟨(riemannianMetricVectorSpace (Eucl n)).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) (Subtype.val : U → Eucl n) := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Eucl n ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
    ⟨(riemannianMetricVectorSpace (Eucl n)).toRiemannianMetric⟩
  refine ⟨contMDiff_subtype_val, fun y ↦ ?_, fun y v w ↦ ?_⟩
  · rw [mfderiv_subtype_val]
    exact ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, Eucl n)) y, rfl⟩
  · rw [mfderiv_subtype_val]
    exact ((riemannianMetricVectorSpace (Eucl n)).restrictOpenTangentSpace_inner U y v w).symm

/-- Inner product of flat gradients of ambient functions on `U` equals the Euclidean inner
product of Mathlib's `gradient`s. -/
theorem inner_mgradient_flat_comp_val {n : ℕ} (U : Opens (Eucl n))
    {F G : Eucl n → ℝ} {y : U} (hF : DifferentiableAt ℝ F y.1)
    (hG : DifferentiableAt ℝ G y.1) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      inner ℝ (mgradient 𝓘(ℝ, Eucl n) (F ∘ Subtype.val) y)
        (mgradient 𝓘(ℝ, Eucl n) (G ∘ Subtype.val) y)) =
      inner ℝ (gradient F y.1) (gradient G y.1) := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Eucl n ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
    ⟨(riemannianMetricVectorSpace (Eucl n)).toRiemannianMetric⟩
  have hiso := isLocalRiemannianIsometry_subtypeVal U
  have hF' := hiso.mpullback_mgradient_comp (x := y) hF.mdifferentiableAt
  have hG' := hiso.mpullback_mgradient_comp (x := y) hG.mdifferentiableAt
  dsimp only
  rw [← hF', ← hG', hiso.inner_mpullback, mgradient_eq_gradient, mgradient_eq_gradient]
  rfl

/-- The flat Laplace–Beltrami operator of `F ∘ Subtype.val` on `(U, flatMetricOpen U)` agrees
with Mathlib's flat Euclidean Laplacian `Δ F y.1`. -/
theorem laplaceBeltrami_flat_comp_val {n : ℕ} (U : Opens (Eucl n))
    {F : Eucl n → ℝ} (hF : ContDiff ℝ 2 F) (y : U) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      laplaceBeltrami 𝓘(ℝ, Eucl n) (F ∘ Subtype.val) y) =
      Laplacian.laplacian F y.1 := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Eucl n ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
    ⟨(riemannianMetricVectorSpace (Eucl n)).toRiemannianMetric⟩
  have hiso := isLocalRiemannianIsometry_subtypeVal U
  rw [hiso.laplaceBeltrami_comp (x := y) hF.contMDiff.contMDiffAt,
    laplaceBeltrami_eq_laplacian hF y.1]

end FlatEuclideanBridge

end Papers.arxiv_2412_15643
