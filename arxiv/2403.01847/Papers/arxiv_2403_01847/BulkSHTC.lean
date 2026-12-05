module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Differential
public import Papers.arxiv_2403_01847.BulkGPR

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional SHTC PDE Energy–Entropy Compatibility (`arxiv-2403.01847`)

Lean 4 formalization of the three-dimensional Symmetric Hyperbolic Thermodynamically Compatible
(SHTC) total-energy conservation identity for the bulk GPR PDE system
(`\label{eq:HPR_equations_1}`–`\label{eq:HPR_equations_4}`) of Pascal Mossier, Steven Jöns,
Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, *Numerical Simulation of Phase
Transition with the Hyperbolic Godunov-Peshkov-Romenski Model* (`arXiv:2403.01847v1`), using
Mathlib's `gradient` and `EuclideanGeometry.euclideanDiv` / `EuclideanGeometry.stdBasisVec`.

## Main declarations

- `shtc_energy_entropy_identity`: pointwise SHTC energy–entropy identity expressing the
  conservative total energy residual in terms of the temperature-weighted entropy production and
  thermal-impulse relaxation source terms.
- `gpr_energy_conservation_of_shtc_system`: exact total energy conservation
  $\partial_t(\rho e) + \nabla_{\mathbf{x}} \cdot ((\rho e + p)\mathbf{u} + \mathbf{q}) = 0$
  for any smooth solution of the bulk GPR equations with the repaired SHTC source terms
  `gprThermalSource` and `gprEntropySource`.
- `gpr_shtc_joint_witness`: concrete non-degenerate smooth 3D SHTC solution with nonzero thermal
  impulse $\mathbf{j} \ne 0$, strictly positive entropy production `gprEntropySource = 1 > 0`, and
  nonzero thermal source `gprThermalSource ≠ 0` satisfying all hypotheses of
  `gpr_energy_conservation_of_shtc_system`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 2.1 (`\label{eq:HPR_equations_1}`–`\label{eq:HPR_equations_4}`, lines 155–186) and
Section 2.2 (`\label{eq:source_thermal}`, lines 285–295).

## Formalization Notes

See `Papers/arxiv_2403_01847/BulkGPR.lean` and `README.md#formalization-notes` for the sign
and exponent discrepancies in `\label{eq:HPR_equations_3}`, and
`\label{eq:source_entropy}` repaired here.
-/

@[expose] public section

namespace Papers.arxiv_2403_01847

open EuclideanGeometry
open scoped RealInnerProductSpace

/-! ### Private Euclidean Calculus Helpers -/

section PrivateCalculus

private lemma inner_gradient_eq_fderiv (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

private lemma euclideanDiv_add3 {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    euclideanDiv (fun y ↦ v y + w y) x = euclideanDiv v x + euclideanDiv w x := by
  rw [euclideanDiv_eq_sum_inner (hv.fun_add hw), euclideanDiv_eq_sum_inner hv,
    euclideanDiv_eq_sum_inner hw, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_fun_add hv hw, add_apply, inner_add_right]

private lemma euclideanDiv_const_smul_id (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f x) :
    euclideanDiv (fun y ↦ f y • c) x = inner ℝ (gradient f x) c := by
  rw [euclideanDiv_smul hf (differentiableAt_const c), euclideanDiv_const, mul_zero, add_zero]

private lemma differentiableAt_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ u y k) x := by
  change DifferentiableAt ℝ ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ u) x
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hu

private lemma fderiv_coord_apply {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (k : Fin 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ u y k) x v = fderiv ℝ u x v k := by
  have hfp : HasFDerivAt (fun y ↦ u y k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ u x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hu.hasFDerivAt
  exact congrArg (fun L ↦ L v) hfp.fderiv

private lemma deriv_coord_prod {ρ : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hρ : DifferentiableAt ℝ ρ t) (hu : DifferentiableAt ℝ u t) (k : Fin 3) :
    deriv (fun s ↦ ρ s * u s k) t = deriv ρ t * u t k + ρ t * deriv u t k := by
  have huk : HasDerivAt (fun s ↦ u s k) (deriv u t k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  exact (HasDerivAt.mul hρ.hasDerivAt huk).deriv

private lemma euclideanDiv_prod_coord {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (k : Fin 3) :
    euclideanDiv (fun y ↦ (ρ y * u y k) • v y) x =
      u x k * euclideanDiv (fun y ↦ ρ y • v y) x +
        ρ x * inner ℝ (gradient (fun y ↦ u y k) x) (v x) := by
  have huk : DifferentiableAt ℝ (fun y ↦ u y k) x := differentiableAt_coord hu k
  rw [euclideanDiv_smul (hρ.fun_mul huk) hv, euclideanDiv_smul hρ hv,
    inner_gradient_eq_fderiv (fun y ↦ ρ y * u y k) x (v x),
    inner_gradient_eq_fderiv ρ x (v x), inner_gradient_eq_fderiv (fun y ↦ u y k) x (v x)]
  have hprod := fderiv_fun_mul hρ huk
  have happ := congrArg (fun L ↦ L (v x)) hprod
  simp only [add_apply, smul_apply, smul_eq_mul] at happ
  rw [happ]
  ring

private lemma hasDerivAt_comp_two {ε : ℝ → ℝ → ℝ} {ρ χ : ℝ → ℝ} {t₀ ερ εχ : ℝ}
    (hε : HasFDerivAt (fun z : ℝ × ℝ ↦ ε z.1 z.2)
      (ερ • ContinuousLinearMap.fst ℝ ℝ ℝ + εχ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t₀, χ t₀))
    (hρ : DifferentiableAt ℝ ρ t₀) (hχ : DifferentiableAt ℝ χ t₀) :
    HasDerivAt (fun t ↦ ε (ρ t) (χ t)) (ερ * deriv ρ t₀ + εχ * deriv χ t₀) t₀ := by
  have hpair : HasDerivAt (fun t ↦ (ρ t, χ t)) (deriv ρ t₀, deriv χ t₀) t₀ :=
    HasDerivAt.prodMk hρ.hasDerivAt hχ.hasDerivAt
  have h := hε.comp_hasDerivAt t₀ hpair
  simpa only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] using h

private lemma hasFDerivAt_comp_two {ε : ℝ → ℝ → ℝ}
    {ρ χ : EuclideanSpace ℝ (Fin 3) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {ερ εχ : ℝ}
    (hε : HasFDerivAt (fun z : ℝ × ℝ ↦ ε z.1 z.2)
      (ερ • ContinuousLinearMap.fst ℝ ℝ ℝ + εχ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ x₀, χ x₀))
    (hρ : DifferentiableAt ℝ ρ x₀) (hχ : DifferentiableAt ℝ χ x₀) :
    HasFDerivAt (fun y ↦ ε (ρ y) (χ y))
      (ερ • fderiv ℝ ρ x₀ + εχ • fderiv ℝ χ x₀) x₀ := by
  have hcomp := hε.comp x₀ (HasFDerivAt.prodMk hρ.hasFDerivAt hχ.hasFDerivAt)
  have heq : (ερ • ContinuousLinearMap.fst ℝ ℝ ℝ + εχ • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((fderiv ℝ ρ x₀).prod (fderiv ℝ χ x₀)) =
      ερ • fderiv ℝ ρ x₀ + εχ • fderiv ℝ χ x₀ := by
    ext v
    simp [smul_eq_mul]
  rwa [heq] at hcomp

end PrivateCalculus

/-! ### 3D SHTC PDE Energy–Entropy Compatibility & Energy Conservation -/

section SHTCCompatibility

/-- **3D SHTC Pointwise Energy–Entropy Compatibility Identity**: for any $C^1$ fluid fields
`ρ, χ, p, T, u, j` and thermodynamic internal energy potential `ε(ρ, χ)` satisfying the Gibbs
relation `∂_ρ ε = p / ρ^2` and `∂_χ ε = T` at `(t₀, x₀)` (with `ρ(t₀, x₀) ≠ 0`), combining the
time and spatial derivatives of `e = ε(ρ, χ) + ½ α² ‖j‖² + ½ ‖u‖²` yields the exact identity
between the conservative total energy residual and the `T`-weighted entropy and `α² j`-weighted
thermal-impulse residuals. -/
theorem shtc_energy_entropy_identity
    {ε : ℝ → ℝ → ℝ} {ρ χ p T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u j : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {α S_ρχ : ℝ}
    {S_ρj : EuclideanSpace ℝ (Fin 3)}
    (hρ0 : ρ t₀ x₀ ≠ 0)
    (hgibbs : HasFDerivAt (fun z : ℝ × ℝ ↦ ε z.1 z.2)
      ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        T t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t₀ x₀, χ t₀ x₀))
    (hρ_t : DifferentiableAt ℝ (fun t ↦ ρ t x₀) t₀)
    (hχ_t : DifferentiableAt ℝ (fun t ↦ χ t x₀) t₀)
    (hu_t : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀)
    (hj_t : DifferentiableAt ℝ (fun t ↦ j t x₀) t₀)
    (hρ_x : DifferentiableAt ℝ (ρ t₀) x₀)
    (hχ_x : DifferentiableAt ℝ (χ t₀) x₀)
    (hp_x : DifferentiableAt ℝ (p t₀) x₀)
    (hT_x : DifferentiableAt ℝ (T t₀) x₀)
    (hu_x : DifferentiableAt ℝ (u t₀) x₀)
    (hj_x : DifferentiableAt ℝ (j t₀) x₀)
    (hmass : deriv (fun t ↦ ρ t x₀) t₀ + euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ = 0)
    (hmom : ∀ k : Fin 3,
      deriv (fun t ↦ ρ t x₀ * u t x₀ k) t₀ +
        euclideanDiv (fun y ↦ (ρ t₀ y * u t₀ y k) • u t₀ y + p t₀ y • stdBasisVec k) x₀ = 0)
    (hent : deriv (fun t ↦ ρ t x₀ * χ t x₀) t₀ +
      euclideanDiv (fun y ↦ (ρ t₀ y * χ t₀ y) • u t₀ y + α ^ 2 • j t₀ y) x₀ = S_ρχ)
    (himp : ∀ k : Fin 3,
      deriv (fun t ↦ ρ t x₀ * j t x₀ k) t₀ +
        euclideanDiv (fun y ↦ (ρ t₀ y * j t₀ y k) • u t₀ y + T t₀ y • stdBasisVec k) x₀ =
          S_ρj k) :
    deriv (fun t ↦ ρ t x₀ * gprTotalEnergy (ε (ρ t x₀) (χ t x₀)) α (u t x₀) (j t x₀)) t₀ +
        euclideanDiv (fun y ↦
          (ρ t₀ y * gprTotalEnergy (ε (ρ t₀ y) (χ t₀ y)) α (u t₀ y) (j t₀ y) + p t₀ y) •
            u t₀ y + gprHeatFlux α (T t₀ y) (j t₀ y)) x₀ =
      T t₀ x₀ * S_ρχ + inner ℝ (α ^ 2 • j t₀ x₀) S_ρj := by
  let e_t : ℝ → ℝ := fun t ↦ gprTotalEnergy (ε (ρ t x₀) (χ t x₀)) α (u t x₀) (j t x₀)
  let e_x : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ gprTotalEnergy (ε (ρ t₀ y) (χ t₀ y)) α (u t₀ y) (j t₀ y)
  have he_t_deriv : HasDerivAt e_t
      ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) * deriv (fun t ↦ ρ t x₀) t₀ +
        T t₀ x₀ * deriv (fun t ↦ χ t x₀) t₀ +
        α ^ 2 * inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀) +
        inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀)) t₀ := by
    have h1 := hasDerivAt_comp_two hgibbs hρ_t hχ_t
    have h2 := HasDerivAt.const_mul ((1 / 2 : ℝ) * α ^ 2) (HasDerivAt.norm_sq hj_t.hasDerivAt)
    have h3 := HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.norm_sq hu_t.hasDerivAt)
    have hsum := HasDerivAt.add (HasDerivAt.add h1 h2) h3
    have hfn : ((fun t ↦ ε (ρ t x₀) (χ t x₀)) + (fun y ↦ (1 / 2 : ℝ) * α ^ 2 * ‖j y x₀‖ ^ 2) +
        (fun y ↦ (1 / 2 : ℝ) * ‖u y x₀‖ ^ 2)) = e_t := by
      ext t; rfl
    have hval : (p t₀ x₀ / (ρ t₀ x₀) ^ 2 * deriv (fun t ↦ ρ t x₀) t₀ +
            T t₀ x₀ * deriv (fun t ↦ χ t x₀) t₀) +
          (1 / 2 : ℝ) * α ^ 2 * (2 * inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀)) +
          (1 / 2 : ℝ) * (2 * inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀)) =
        (p t₀ x₀ / (ρ t₀ x₀) ^ 2) * deriv (fun t ↦ ρ t x₀) t₀ +
          T t₀ x₀ * deriv (fun t ↦ χ t x₀) t₀ +
          α ^ 2 * inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀) +
          inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀) := by ring
    rw [hfn, hval] at hsum
    exact hsum
  have he_x_fderiv : HasFDerivAt e_x
      ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) • fderiv ℝ (ρ t₀) x₀ + T t₀ x₀ • fderiv ℝ (χ t₀) x₀ +
        ((1 / 2 : ℝ) * α ^ 2 * 2) • (innerSL ℝ (j t₀ x₀)).comp (fderiv ℝ (j t₀) x₀) +
        ((1 / 2 : ℝ) * 2) • (innerSL ℝ (u t₀ x₀)).comp (fderiv ℝ (u t₀) x₀)) x₀ := by
    have h1 := hasFDerivAt_comp_two hgibbs hρ_x hχ_x
    have h2 := (HasFDerivAt.norm_sq hj_x.hasFDerivAt).const_mul ((1 / 2 : ℝ) * α ^ 2)
    have h3 := (HasFDerivAt.norm_sq hu_x.hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hsum := HasFDerivAt.fun_add (HasFDerivAt.fun_add h1 h2) h3
    have hderiv : ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) • fderiv ℝ (ρ t₀) x₀ + T t₀ x₀ • fderiv ℝ (χ t₀) x₀) +
          ((1 / 2 : ℝ) * α ^ 2) • (2 • (innerSL ℝ (j t₀ x₀)).comp (fderiv ℝ (j t₀) x₀)) +
          (1 / 2 : ℝ) • (2 • (innerSL ℝ (u t₀ x₀)).comp (fderiv ℝ (u t₀) x₀)) =
        (p t₀ x₀ / (ρ t₀ x₀) ^ 2) • fderiv ℝ (ρ t₀) x₀ + T t₀ x₀ • fderiv ℝ (χ t₀) x₀ +
          ((1 / 2 : ℝ) * α ^ 2 * 2) • (innerSL ℝ (j t₀ x₀)).comp (fderiv ℝ (j t₀) x₀) +
          ((1 / 2 : ℝ) * 2) • (innerSL ℝ (u t₀ x₀)).comp (fderiv ℝ (u t₀) x₀) := by
      ext v
      simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [hderiv] at hsum
    exact hsum
  have he_x_diff : DifferentiableAt ℝ e_x x₀ := he_x_fderiv.differentiableAt
  have hdt_re : deriv (fun t ↦ ρ t x₀ * e_t t) t₀ =
      deriv (fun t ↦ ρ t x₀) t₀ * e_t t₀ + ρ t₀ x₀ * deriv e_t t₀ := by
    have hmul := HasDerivAt.fun_mul hρ_t.hasDerivAt he_t_deriv
    rw [hmul.deriv, he_t_deriv.deriv]
  have hq_diff : DifferentiableAt ℝ (fun y ↦ gprHeatFlux α (T t₀ y) (j t₀ y)) x₀ := by
    change DifferentiableAt ℝ (fun y ↦ (α ^ 2 * T t₀ y) • j t₀ y) x₀
    exact ((differentiableAt_const (α ^ 2)).fun_mul hT_x).smul hj_x
  have hdiv_add :
      euclideanDiv (fun y ↦ (ρ t₀ y * e_x y + p t₀ y) • u t₀ y +
          gprHeatFlux α (T t₀ y) (j t₀ y)) x₀ =
        euclideanDiv (fun y ↦ (ρ t₀ y * e_x y) • u t₀ y) x₀ +
          euclideanDiv (fun y ↦ p t₀ y • u t₀ y) x₀ +
          euclideanDiv (fun y ↦ gprHeatFlux α (T t₀ y) (j t₀ y)) x₀ := by
    have h1 : DifferentiableAt ℝ (fun y ↦ (ρ t₀ y * e_x y + p t₀ y) • u t₀ y) x₀ :=
      ((hρ_x.fun_mul he_x_diff).fun_add hp_x).smul hu_x
    have h2 : DifferentiableAt ℝ (fun y ↦ (ρ t₀ y * e_x y) • u t₀ y) x₀ :=
      (hρ_x.fun_mul he_x_diff).smul hu_x
    have h3 : DifferentiableAt ℝ (fun y ↦ p t₀ y • u t₀ y) x₀ := hp_x.smul hu_x
    have hsum_fn : (fun y ↦ (ρ t₀ y * e_x y + p t₀ y) • u t₀ y) =
        (fun y ↦ (ρ t₀ y * e_x y) • u t₀ y + p t₀ y • u t₀ y) := by
      ext y i; simp [add_smul]
    rw [euclideanDiv_add3 h1 hq_diff, hsum_fn, euclideanDiv_add3 h2 h3]
  have hdiv_re : euclideanDiv (fun y ↦ (ρ t₀ y * e_x y) • u t₀ y) x₀ =
      e_t t₀ * euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ +
        ρ t₀ x₀ * inner ℝ (gradient e_x x₀) (u t₀ x₀) := by
    have hprod := euclideanDiv_smul (hρ_x.fun_mul he_x_diff) hu_x
    have hru := euclideanDiv_smul hρ_x hu_x
    rw [inner_gradient_eq_fderiv (fun y ↦ ρ t₀ y * e_x y) x₀ (u t₀ x₀),
      inner_gradient_eq_fderiv (ρ t₀) x₀ (u t₀ x₀),
      inner_gradient_eq_fderiv e_x x₀ (u t₀ x₀)] at *
    have hfmul := congrArg (fun L ↦ L (u t₀ x₀)) (fderiv_fun_mul hρ_x he_x_diff)
    simp only [add_apply, smul_apply, smul_eq_mul] at hfmul
    rw [hprod, hru, hfmul]
    have he_eq : e_x x₀ = e_t t₀ := rfl
    rw [he_eq]
    ring
  have hdiv_pu : euclideanDiv (fun y ↦ p t₀ y • u t₀ y) x₀ =
      inner ℝ (gradient (p t₀) x₀) (u t₀ x₀) + p t₀ x₀ * euclideanDiv (u t₀) x₀ :=
    euclideanDiv_smul hp_x hu_x
  have hdiv_q : euclideanDiv (fun y ↦ gprHeatFlux α (T t₀ y) (j t₀ y)) x₀ =
      α ^ 2 * inner ℝ (gradient (T t₀) x₀) (j t₀ x₀) +
        α ^ 2 * T t₀ x₀ * euclideanDiv (j t₀) x₀ := by
    change euclideanDiv (fun y ↦ (α ^ 2 * T t₀ y) • j t₀ y) x₀ = _
    rw [euclideanDiv_smul ((differentiableAt_const (α ^ 2)).fun_mul hT_x) hj_x,
      inner_gradient_eq_fderiv (fun y ↦ α ^ 2 * T t₀ y) x₀ (j t₀ x₀),
      inner_gradient_eq_fderiv (T t₀) x₀ (j t₀ x₀)]
    have hsm := fderiv_const_mul hT_x (α ^ 2)
    have happ := congrArg (fun L ↦ L (j t₀ x₀)) hsm
    simp only [smul_apply, smul_eq_mul] at happ
    rw [happ, mul_assoc]
  have hgrad_e_u : inner ℝ (gradient e_x x₀) (u t₀ x₀) =
      (p t₀ x₀ / (ρ t₀ x₀) ^ 2) * fderiv ℝ (ρ t₀) x₀ (u t₀ x₀) +
        T t₀ x₀ * fderiv ℝ (χ t₀) x₀ (u t₀ x₀) +
        α ^ 2 * inner ℝ (j t₀ x₀) (fderiv ℝ (j t₀) x₀ (u t₀ x₀)) +
        inner ℝ (u t₀ x₀) (fderiv ℝ (u t₀) x₀ (u t₀ x₀)) := by
    rw [inner_gradient_eq_fderiv e_x x₀ (u t₀ x₀), he_x_fderiv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    ring
  have hp_div_mass : ρ t₀ x₀ * ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) *
      (deriv (fun t ↦ ρ t x₀) t₀ + fderiv ℝ (ρ t₀) x₀ (u t₀ x₀))) +
      p t₀ x₀ * euclideanDiv (u t₀) x₀ = 0 := by
    have hm' : deriv (fun t ↦ ρ t x₀) t₀ + fderiv ℝ (ρ t₀) x₀ (u t₀ x₀) +
        ρ t₀ x₀ * euclideanDiv (u t₀) x₀ = 0 := by
      rw [euclideanDiv_smul hρ_x hu_x, inner_gradient_eq_fderiv (ρ t₀) x₀ (u t₀ x₀)] at hmass
      linarith
    have h1 : ρ t₀ x₀ * ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) *
        (deriv (fun t ↦ ρ t x₀) t₀ + fderiv ℝ (ρ t₀) x₀ (u t₀ x₀))) +
        p t₀ x₀ * euclideanDiv (u t₀) x₀ =
      (p t₀ x₀ / ρ t₀ x₀) * (deriv (fun t ↦ ρ t x₀) t₀ + fderiv ℝ (ρ t₀) x₀ (u t₀ x₀) +
        ρ t₀ x₀ * euclideanDiv (u t₀) x₀) := by
      field_simp [hρ0]
    rw [h1, hm', mul_zero]
  have hent_exp : T t₀ x₀ * S_ρχ =
      T t₀ x₀ * (ρ t₀ x₀ * (deriv (fun t ↦ χ t x₀) t₀ + fderiv ℝ (χ t₀) x₀ (u t₀ x₀)) +
        α ^ 2 * euclideanDiv (j t₀) x₀) := by
    have hdt : deriv (fun t ↦ ρ t x₀ * χ t x₀) t₀ =
        deriv (fun t ↦ ρ t x₀) t₀ * χ t₀ x₀ + ρ t₀ x₀ * deriv (fun t ↦ χ t x₀) t₀ :=
      (HasDerivAt.mul hρ_t.hasDerivAt hχ_t.hasDerivAt).deriv
    have hdiv_ent : euclideanDiv (fun y ↦ (ρ t₀ y * χ t₀ y) • u t₀ y + α ^ 2 • j t₀ y) x₀ =
        euclideanDiv (fun y ↦ (ρ t₀ y * χ t₀ y) • u t₀ y) x₀ +
          α ^ 2 * euclideanDiv (j t₀) x₀ := by
      have h1 : DifferentiableAt ℝ (fun y ↦ (ρ t₀ y * χ t₀ y) • u t₀ y) x₀ :=
        (hρ_x.fun_mul hχ_x).smul hu_x
      have h2 : DifferentiableAt ℝ (fun y ↦ α ^ 2 • j t₀ y) x₀ := hj_x.const_smul (α ^ 2)
      rw [euclideanDiv_add3 h1 h2]
      congr 1
      rw [euclideanDiv_eq_sum_inner h2, euclideanDiv_eq_sum_inner hj_x,
        fderiv_fun_const_smul hj_x (α ^ 2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, real_inner_smul_right]
    have hdiv_rch : euclideanDiv (fun y ↦ (ρ t₀ y * χ t₀ y) • u t₀ y) x₀ =
        χ t₀ x₀ * euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ +
          ρ t₀ x₀ * fderiv ℝ (χ t₀) x₀ (u t₀ x₀) := by
      rw [euclideanDiv_smul (hρ_x.fun_mul hχ_x) hu_x, euclideanDiv_smul hρ_x hu_x,
        inner_gradient_eq_fderiv (fun y ↦ ρ t₀ y * χ t₀ y) x₀ (u t₀ x₀),
        inner_gradient_eq_fderiv (ρ t₀) x₀ (u t₀ x₀)]
      have hfmul := congrArg (fun L ↦ L (u t₀ x₀)) (fderiv_fun_mul hρ_x hχ_x)
      simp only [add_apply, smul_apply, smul_eq_mul] at hfmul
      rw [hfmul]
      ring
    rw [← hent, hdt, hdiv_ent, hdiv_rch]
    rw [show deriv (fun t ↦ ρ t x₀) t₀ * χ t₀ x₀ + ρ t₀ x₀ * deriv (fun t ↦ χ t x₀) t₀ +
        (χ t₀ x₀ * euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ +
          ρ t₀ x₀ * fderiv ℝ (χ t₀) x₀ (u t₀ x₀) + α ^ 2 * euclideanDiv (j t₀) x₀) =
        χ t₀ x₀ * (deriv (fun t ↦ ρ t x₀) t₀ + euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀) +
          (ρ t₀ x₀ * (deriv (fun t ↦ χ t x₀) t₀ + fderiv ℝ (χ t₀) x₀ (u t₀ x₀)) +
            α ^ 2 * euclideanDiv (j t₀) x₀) by ring,
      hmass, mul_zero, zero_add]
  have hmom_exp :
      ρ t₀ x₀ * inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀ + fderiv ℝ (u t₀) x₀ (u t₀ x₀)) +
        inner ℝ (gradient (p t₀) x₀) (u t₀ x₀) = 0 := by
    have hsum_k : ∀ k : Fin 3,
        u t₀ x₀ k * (ρ t₀ x₀ * (deriv (fun t ↦ u t x₀) t₀ k +
          fderiv ℝ (u t₀) x₀ (u t₀ x₀) k) + fderiv ℝ (p t₀) x₀ (stdBasisVec k)) = 0 := fun k ↦ by
      have hk := hmom k
      have h1 : deriv (fun t ↦ ρ t x₀ * u t x₀ k) t₀ =
          deriv (fun t ↦ ρ t x₀) t₀ * u t₀ x₀ k + ρ t₀ x₀ * deriv (fun t ↦ u t x₀) t₀ k :=
        deriv_coord_prod hρ_t hu_t k
      have h2 : euclideanDiv (fun y ↦ (ρ t₀ y * u t₀ y k) • u t₀ y +
            p t₀ y • stdBasisVec k) x₀ =
          u t₀ x₀ k * euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ +
            ρ t₀ x₀ * inner ℝ (gradient (fun y ↦ u t₀ y k) x₀) (u t₀ x₀) +
            inner ℝ (gradient (p t₀) x₀) (stdBasisVec k) := by
        have ha : DifferentiableAt ℝ (fun y ↦ (ρ t₀ y * u t₀ y k) • u t₀ y) x₀ :=
          (hρ_x.fun_mul (differentiableAt_coord hu_x k)).smul hu_x
        have hb : DifferentiableAt ℝ (fun y ↦ p t₀ y • stdBasisVec k) x₀ :=
          hp_x.smul (differentiableAt_const _)
        rw [euclideanDiv_add3 ha hb, euclideanDiv_prod_coord hρ_x hu_x hu_x k,
          euclideanDiv_const_smul_id (stdBasisVec k) hp_x]
      have hcomp_k : inner ℝ (gradient (fun y ↦ u t₀ y k) x₀) (u t₀ x₀) =
          fderiv ℝ (u t₀) x₀ (u t₀ x₀) k := by
        rw [inner_gradient_eq_fderiv (fun y ↦ u t₀ y k) x₀ (u t₀ x₀)]
        exact fderiv_coord_apply hu_x k (u t₀ x₀)
      have hp_k : inner ℝ (gradient (p t₀) x₀) (stdBasisVec k) =
          fderiv ℝ (p t₀) x₀ (stdBasisVec k) := inner_gradient_eq_fderiv (p t₀) x₀ _
      rw [h1, h2, hcomp_k, hp_k] at hk
      have hk' : u t₀ x₀ k * (deriv (fun t ↦ ρ t x₀) t₀ +
            euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀) +
          (ρ t₀ x₀ * (deriv (fun t ↦ u t x₀) t₀ k + fderiv ℝ (u t₀) x₀ (u t₀ x₀) k) +
            fderiv ℝ (p t₀) x₀ (stdBasisVec k)) = 0 := by linear_combination hk
      rw [hmass, mul_zero, zero_add] at hk'
      rw [hk', mul_zero]
    have hsum_zero : ∑ k : Fin 3,
        u t₀ x₀ k * (ρ t₀ x₀ * (deriv (fun t ↦ u t x₀) t₀ k +
          fderiv ℝ (u t₀) x₀ (u t₀ x₀) k) + fderiv ℝ (p t₀) x₀ (stdBasisVec k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hsum_k k
    have hLHS_eq : ρ t₀ x₀ * inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀ +
          fderiv ℝ (u t₀) x₀ (u t₀ x₀)) + inner ℝ (gradient (p t₀) x₀) (u t₀ x₀) =
        ∑ k : Fin 3, u t₀ x₀ k * (ρ t₀ x₀ * (deriv (fun t ↦ u t x₀) t₀ k +
          fderiv ℝ (u t₀) x₀ (u t₀ x₀) k) + fderiv ℝ (p t₀) x₀ (stdBasisVec k)) := by
      rw [PiLp.inner_apply, inner_gradient_eq_fderiv (p t₀) x₀ (u t₀ x₀)]
      have hp_sum : fderiv ℝ (p t₀) x₀ (u t₀ x₀) =
          ∑ k : Fin 3, u t₀ x₀ k * fderiv ℝ (p t₀) x₀ (stdBasisVec k) := by
        conv_lhs => rw [← sum_smul_stdBasisVec (u t₀ x₀), map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [hLHS_eq, hsum_zero]
  have himp_exp : inner ℝ (α ^ 2 • j t₀ x₀) S_ρj =
      α ^ 2 * (ρ t₀ x₀ * inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀ +
        fderiv ℝ (j t₀) x₀ (u t₀ x₀)) + inner ℝ (gradient (T t₀) x₀) (j t₀ x₀)) := by
    have hsum_eq : inner ℝ (α ^ 2 • j t₀ x₀) S_ρj =
        α ^ 2 * ∑ k : Fin 3, j t₀ x₀ k * S_ρj k := by
      rw [real_inner_smul_left, PiLp.inner_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hterm : ∀ k : Fin 3,
        j t₀ x₀ k * S_ρj k =
          j t₀ x₀ k * (ρ t₀ x₀ * (deriv (fun t ↦ j t x₀) t₀ k +
            fderiv ℝ (j t₀) x₀ (u t₀ x₀) k) + fderiv ℝ (T t₀) x₀ (stdBasisVec k)) := by
      intro k
      have hk := himp k
      have h1 : deriv (fun t ↦ ρ t x₀ * j t x₀ k) t₀ =
          deriv (fun t ↦ ρ t x₀) t₀ * j t₀ x₀ k + ρ t₀ x₀ * deriv (fun t ↦ j t x₀) t₀ k :=
        deriv_coord_prod hρ_t hj_t k
      have h2 : euclideanDiv (fun y ↦ (ρ t₀ y * j t₀ y k) • u t₀ y +
            T t₀ y • stdBasisVec k) x₀ =
          j t₀ x₀ k * euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ +
            ρ t₀ x₀ * inner ℝ (gradient (fun y ↦ j t₀ y k) x₀) (u t₀ x₀) +
            inner ℝ (gradient (T t₀) x₀) (stdBasisVec k) := by
        have ha : DifferentiableAt ℝ (fun y ↦ (ρ t₀ y * j t₀ y k) • u t₀ y) x₀ :=
          (hρ_x.fun_mul (differentiableAt_coord hj_x k)).smul hu_x
        have hb : DifferentiableAt ℝ (fun y ↦ T t₀ y • stdBasisVec k) x₀ :=
          hT_x.smul (differentiableAt_const _)
        rw [euclideanDiv_add3 ha hb, euclideanDiv_prod_coord hρ_x hj_x hu_x k,
          euclideanDiv_const_smul_id (stdBasisVec k) hT_x]
      have hcomp_k : inner ℝ (gradient (fun y ↦ j t₀ y k) x₀) (u t₀ x₀) =
          fderiv ℝ (j t₀) x₀ (u t₀ x₀) k := by
        rw [inner_gradient_eq_fderiv (fun y ↦ j t₀ y k) x₀ (u t₀ x₀)]
        exact fderiv_coord_apply hj_x k (u t₀ x₀)
      have hT_k : inner ℝ (gradient (T t₀) x₀) (stdBasisVec k) =
          fderiv ℝ (T t₀) x₀ (stdBasisVec k) := inner_gradient_eq_fderiv (T t₀) x₀ _
      rw [h1, h2, hcomp_k, hT_k] at hk
      rw [← hk]
      have hid : j t₀ x₀ k * (deriv (fun t ↦ ρ t x₀) t₀ * j t₀ x₀ k +
            ρ t₀ x₀ * deriv (fun t ↦ j t x₀) t₀ k +
            (j t₀ x₀ k * euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ +
              ρ t₀ x₀ * fderiv ℝ (j t₀) x₀ (u t₀ x₀) k +
              fderiv ℝ (T t₀) x₀ (stdBasisVec k))) =
          j t₀ x₀ k ^ 2 * (deriv (fun t ↦ ρ t x₀) t₀ +
              euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀) +
            j t₀ x₀ k * (ρ t₀ x₀ * (deriv (fun t ↦ j t x₀) t₀ k +
              fderiv ℝ (j t₀) x₀ (u t₀ x₀) k) + fderiv ℝ (T t₀) x₀ (stdBasisVec k)) := by ring
      rw [hid, hmass, mul_zero, zero_add]
    rw [hsum_eq]
    simp_rw [hterm]
    have hRHS_eq : ρ t₀ x₀ * inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀ +
          fderiv ℝ (j t₀) x₀ (u t₀ x₀)) + inner ℝ (gradient (T t₀) x₀) (j t₀ x₀) =
        ∑ k : Fin 3, j t₀ x₀ k * (ρ t₀ x₀ * (deriv (fun t ↦ j t x₀) t₀ k +
          fderiv ℝ (j t₀) x₀ (u t₀ x₀) k) + fderiv ℝ (T t₀) x₀ (stdBasisVec k)) := by
      rw [PiLp.inner_apply, inner_gradient_eq_fderiv (T t₀) x₀ (j t₀ x₀)]
      have hT_sum : fderiv ℝ (T t₀) x₀ (j t₀ x₀) =
          ∑ k : Fin 3, j t₀ x₀ k * fderiv ℝ (T t₀) x₀ (stdBasisVec k) := by
        conv_lhs => rw [← sum_smul_stdBasisVec (j t₀ x₀), map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hT_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [hRHS_eq]
  rw [hdt_re, he_t_deriv.deriv, hdiv_add, hdiv_re, hdiv_pu, hdiv_q, hgrad_e_u,
    hent_exp, himp_exp]
  have hinner_u : inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀ + fderiv ℝ (u t₀) x₀ (u t₀ x₀)) =
      inner ℝ (u t₀ x₀) (deriv (fun t ↦ u t x₀) t₀) +
        inner ℝ (u t₀ x₀) (fderiv ℝ (u t₀) x₀ (u t₀ x₀)) := inner_add_right _ _ _
  have hinner_j : inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀ + fderiv ℝ (j t₀) x₀ (u t₀ x₀)) =
      inner ℝ (j t₀ x₀) (deriv (fun t ↦ j t x₀) t₀) +
        inner ℝ (j t₀ x₀) (fderiv ℝ (j t₀) x₀ (u t₀ x₀)) := inner_add_right _ _ _
  rw [hinner_u] at hmom_exp
  rw [hinner_j]
  linear_combination e_t t₀ * hmass + hp_div_mass + hmom_exp

/-- **3D GPR Energy Conservation Theorem**: under the SHTC balance laws with the repaired
thermal and entropy relaxation source terms `gprThermalSource` and `gprEntropySource`, any
smooth solution of the bulk GPR equations automatically satisfies the conservative total energy
equation $\partial_t (\rho e) + \nabla_{\mathbf{x}} \cdot ((\rho e + p)\mathbf{u} + \mathbf{q})
= 0$. -/
theorem gpr_energy_conservation_of_shtc_system
    {ε : ℝ → ℝ → ℝ} {ρ χ p T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u j : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {α θ : ℝ}
    (hρ0 : ρ t₀ x₀ ≠ 0) (hθ : θ ≠ 0) (hT0 : T t₀ x₀ ≠ 0)
    (hgibbs : HasFDerivAt (fun z : ℝ × ℝ ↦ ε z.1 z.2)
      ((p t₀ x₀ / (ρ t₀ x₀) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        T t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t₀ x₀, χ t₀ x₀))
    (hρ_t : DifferentiableAt ℝ (fun t ↦ ρ t x₀) t₀)
    (hχ_t : DifferentiableAt ℝ (fun t ↦ χ t x₀) t₀)
    (hu_t : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀)
    (hj_t : DifferentiableAt ℝ (fun t ↦ j t x₀) t₀)
    (hρ_x : DifferentiableAt ℝ (ρ t₀) x₀)
    (hχ_x : DifferentiableAt ℝ (χ t₀) x₀)
    (hp_x : DifferentiableAt ℝ (p t₀) x₀)
    (hT_x : DifferentiableAt ℝ (T t₀) x₀)
    (hu_x : DifferentiableAt ℝ (u t₀) x₀)
    (hj_x : DifferentiableAt ℝ (j t₀) x₀)
    (hmass : deriv (fun t ↦ ρ t x₀) t₀ + euclideanDiv (fun y ↦ ρ t₀ y • u t₀ y) x₀ = 0)
    (hmom : ∀ k : Fin 3,
      deriv (fun t ↦ ρ t x₀ * u t x₀ k) t₀ +
        euclideanDiv (fun y ↦ (ρ t₀ y * u t₀ y k) • u t₀ y + p t₀ y • stdBasisVec k) x₀ = 0)
    (hent : deriv (fun t ↦ ρ t x₀ * χ t x₀) t₀ +
      euclideanDiv (fun y ↦ (ρ t₀ y * χ t₀ y) • u t₀ y + α ^ 2 • j t₀ y) x₀ =
        gprEntropySource α (ρ t₀ x₀) θ (T t₀ x₀) (j t₀ x₀))
    (himp : ∀ k : Fin 3,
      deriv (fun t ↦ ρ t x₀ * j t x₀ k) t₀ +
        euclideanDiv (fun y ↦ (ρ t₀ y * j t₀ y k) • u t₀ y + T t₀ y • stdBasisVec k) x₀ =
          gprThermalSource α (ρ t₀ x₀) θ (j t₀ x₀) k) :
    deriv (fun t ↦ ρ t x₀ * gprTotalEnergy (ε (ρ t x₀) (χ t x₀)) α (u t x₀) (j t x₀)) t₀ +
        euclideanDiv (fun y ↦
          (ρ t₀ y * gprTotalEnergy (ε (ρ t₀ y) (χ t₀ y)) α (u t₀ y) (j t₀ y) + p t₀ y) •
            u t₀ y + gprHeatFlux α (T t₀ y) (j t₀ y)) x₀ = 0 := by
  have hid := shtc_energy_entropy_identity hρ0 hgibbs hρ_t hχ_t hu_t hj_t hρ_x hχ_x hp_x
    hT_x hu_x hj_x hmass hmom hent himp
  rw [hid, gprEntropySource_eq_neg_inner_thermalSource hθ hT0 (j t₀ x₀)]
  have hsm : inner ℝ (α ^ 2 • j t₀ x₀) (gprThermalSource α (ρ t₀ x₀) θ (j t₀ x₀)) =
      T t₀ x₀ * inner ℝ (gprThermalSource α (ρ t₀ x₀) θ (j t₀ x₀))
        ((α ^ 2 / T t₀ x₀) • j t₀ x₀) := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (j t₀ x₀)]
    field_simp [hT0]
  rw [hsm]
  ring

/-- **Joint SHTC Non-Vacuity Witness**: the smooth 3D relaxation state
$\varepsilon(\rho, \chi) = \rho + \chi$, $\rho \equiv 1$, $\mathbf{u} \equiv 0$, $p \equiv 1$,
$T \equiv 1$, $\chi(t, x) = t$, $\mathbf{j}(t, x) = (1 - t)\mathbf{e}_0$ ($\alpha = \theta = 1$)
jointly satisfies all hypotheses of `gpr_energy_conservation_of_shtc_system` at $(t_0, x_0) =
(0, 0)$ with nonzero thermal impulse $\mathbf{j}(0, 0) \ne 0$, strictly positive entropy
production $S_{\rho\chi} = 1 > 0$, nonzero thermal source $\mathbf{S}_{\rho j} = -\mathbf{e}_0
\ne 0$, and exact total energy conservation. -/
theorem gpr_shtc_joint_witness :
    let ε : ℝ → ℝ → ℝ := fun r s ↦ r + s
    let ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
    let χ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ t
    let p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
    let T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
    let u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
    let j : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun t _ ↦ (1 - t) • stdBasisVec 0
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    j 0 x₀ ≠ 0 ∧
      0 < gprEntropySource 1 (ρ 0 x₀) 1 (T 0 x₀) (j 0 x₀) ∧
      gprThermalSource 1 (ρ 0 x₀) 1 (j 0 x₀) ≠ 0 ∧
      deriv (fun t ↦ ρ t x₀ * gprTotalEnergy (ε (ρ t x₀) (χ t x₀)) 1 (u t x₀) (j t x₀)) 0 +
        euclideanDiv (fun y ↦
          (ρ 0 y * gprTotalEnergy (ε (ρ 0 y) (χ 0 y)) 1 (u 0 y) (j 0 y) + p 0 y) • u 0 y +
            gprHeatFlux 1 (T 0 y) (j 0 y)) x₀ = 0 := by
  dsimp only
  have hgibbs : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 + z.2)
      ((1 / 1 ^ 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
    rw [show (1 / 1 ^ 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ by
      simp only [one_pow, div_one, one_smul]]
    exact hasFDerivAt_fst.add hasFDerivAt_snd
  have hjt_deriv : HasDerivAt (fun t : ℝ ↦ (1 - t) • stdBasisVec (d := 3) 0)
      ((-1 : ℝ) • stdBasisVec 0) 0 := by
    have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
    exact h1t.smul_const (stdBasisVec 0)
  have hmass : deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 +
      euclideanDiv (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3)))
        0 = 0 := by
    simp [euclideanDiv_const]
  have hmom : ∀ k : Fin 3,
      deriv (fun _ : ℝ ↦ (1 : ℝ) * (0 : EuclideanSpace ℝ (Fin 3)) k) 0 +
        euclideanDiv (fun _ : EuclideanSpace ℝ (Fin 3) ↦
          ((1 : ℝ) * (0 : EuclideanSpace ℝ (Fin 3)) k) • (0 : EuclideanSpace ℝ (Fin 3)) +
            (1 : ℝ) • stdBasisVec k) 0 = 0 := fun k ↦ by
    simp [euclideanDiv_const]
  have hent : deriv (fun t : ℝ ↦ (1 : ℝ) * t) 0 +
      euclideanDiv (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        ((1 : ℝ) * 0) • (0 : EuclideanSpace ℝ (Fin 3)) +
          (1 : ℝ) ^ 2 • ((1 - 0 : ℝ) • stdBasisVec 0)) 0 =
        gprEntropySource 1 1 1 1 ((1 - 0 : ℝ) • stdBasisVec 0) := by
    have htid : deriv (fun t : ℝ ↦ (1 : ℝ) * t) 0 = 1 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) * t) ((1 : ℝ) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)
      simpa only [mul_one] using hd.deriv
    have hsrc : gprEntropySource 1 1 1 1 ((1 - 0 : ℝ) • stdBasisVec 0) = 1 := by
      rw [gprEntropySource_def]
      simp [norm_stdBasisVec]
    rw [htid, euclideanDiv_const, add_zero, hsrc]
  have himp : ∀ k : Fin 3,
      deriv (fun t : ℝ ↦ (1 : ℝ) * (((1 - t) • stdBasisVec (d := 3) 0) k)) 0 +
        euclideanDiv (fun _ : EuclideanSpace ℝ (Fin 3) ↦
          ((1 : ℝ) * (((1 - 0 : ℝ) • stdBasisVec (d := 3) 0) k)) •
              (0 : EuclideanSpace ℝ (Fin 3)) +
            (1 : ℝ) • stdBasisVec k) 0 =
          gprThermalSource 1 1 1 ((1 - 0 : ℝ) • stdBasisVec 0) k := fun k ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) * (((1 - t) • stdBasisVec (d := 3) 0) k))
        (-stdBasisVec (d := 3) 0 k) 0 := by
      have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
      have hk := (h1t.mul_const (stdBasisVec (d := 3) 0 k)).const_mul (1 : ℝ)
      simpa only [PiLp.smul_apply, smul_eq_mul, neg_one_mul, one_mul] using hk
    rw [hd.deriv, euclideanDiv_const, add_zero, gprThermalSource_def]
    simp
  have hcons := gpr_energy_conservation_of_shtc_system
    (ε := fun r s : ℝ ↦ r + s)
    (ρ := fun _ _ ↦ (1 : ℝ)) (χ := fun t _ ↦ t)
    (p := fun _ _ ↦ (1 : ℝ)) (T := fun _ _ ↦ (1 : ℝ))
    (u := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
    (j := fun t _ ↦ (1 - t) • stdBasisVec 0)
    (t₀ := 0) (x₀ := 0) (α := 1) (θ := 1)
    one_ne_zero one_ne_zero one_ne_zero hgibbs (differentiableAt_const (1 : ℝ)) differentiableAt_id
    (differentiableAt_const (0 : EuclideanSpace ℝ (Fin 3))) hjt_deriv.differentiableAt
    (differentiableAt_const (1 : ℝ)) (differentiableAt_const (0 : ℝ))
    (differentiableAt_const (1 : ℝ)) (differentiableAt_const (1 : ℝ))
    (differentiableAt_const (0 : EuclideanSpace ℝ (Fin 3)))
    (differentiableAt_const ((1 - (0 : ℝ)) • stdBasisVec (d := 3) 0))
    hmass hmom hent himp
  have hj0_ne : ((1 - (0 : ℝ)) • stdBasisVec (d := 3) 0) ≠ 0 := by
    rw [sub_zero, one_smul]
    exact norm_ne_zero_iff.mp (by simp)
  have hent_pos : 0 < gprEntropySource 1 1 1 1 ((1 - (0 : ℝ)) • stdBasisVec 0) := by
    rw [gprEntropySource_def]
    simp [norm_stdBasisVec]
  have hthm_ne : gprThermalSource 1 1 1 ((1 - (0 : ℝ)) • stdBasisVec 0) ≠ 0 := by
    rw [gprThermalSource_def]
    intro h0
    have hnorm := congrArg norm h0
    simp [norm_stdBasisVec] at hnorm
  exact ⟨hj0_ne, hent_pos, hthm_ne, hcons⟩

end SHTCCompatibility

end Papers.arxiv_2403_01847
