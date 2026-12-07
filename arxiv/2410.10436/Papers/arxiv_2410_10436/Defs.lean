module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436v2, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2024-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linear Elasticity Operators and Kelvin Green's Tensors

Foundational continuum-mechanics definitions and fundamental Green's tensors for immersed-interface
linear elasticity boundary value problems in two and three spatial dimensions
(`sn-article.tex`).

1. **Isotropic Hooke's law, Lamé parameters, and the Navier--Lamé operator**: defines `lameMu` and
   `lameLambda`, proves positivity and ellipticity bounds for $E > 0$ and $-1 < \nu < 1/2$, defines
   `pointwiseStrain`, `hookeStressENu`, `hookeStressLame`, and `navierLameOp`, reconciles the
   $(E, \nu)$ and $(\mu, \lambda)$ stress tensors, and expands `navierLameOp` on $C^2$ fields.
2. **Kelvin fundamental solution and literal Green's tensor**: defines `outerSelfCLM`,
   `kelvinGreenTensor`, and `paperGreenTensor`, proving exchange symmetry, Euclidean
   self-adjointness, and pure Lamé prefactor identities.

## Main declarations

* Material moduli & positivity: `Papers.arxiv_2410_10436.lameMu`,
  `Papers.arxiv_2410_10436.lameLambda`, `Papers.arxiv_2410_10436.one_add_nu_pos`,
  `Papers.arxiv_2410_10436.one_sub_two_nu_pos`, `Papers.arxiv_2410_10436.one_sub_nu_pos`,
  `Papers.arxiv_2410_10436.three_sub_four_nu_pos`, `Papers.arxiv_2410_10436.lameMu_pos`,
  `Papers.arxiv_2410_10436.lameMu_add_lameLambda_pos`,
  `Papers.arxiv_2410_10436.two_mul_lameMu_add_lameLambda_pos`,
  `Papers.arxiv_2410_10436.two_mul_lameMu_add_dim_mul_lameLambda_pos`.
* Strain, Hooke stress & Navier--Lamé operator:
  `Papers.arxiv_2410_10436.pointwiseStrain`, `Papers.arxiv_2410_10436.hookeStressENu`,
  `Papers.arxiv_2410_10436.hookeStressLame`,
  `Papers.arxiv_2410_10436.hookeStressENu_eq_hookeStressLame`,
  `Papers.arxiv_2410_10436.navierLameOp`,
  `Papers.arxiv_2410_10436.navierLameOp_apply_of_contDiffAt`.
* Kelvin & paper Green's tensors: `Papers.arxiv_2410_10436.outerSelfCLM`,
  `Papers.arxiv_2410_10436.contDiff_outerSelfCLM`,
  `Papers.arxiv_2410_10436.kelvinGreenTensor`, `Papers.arxiv_2410_10436.paperGreenTensor`,
  `Papers.arxiv_2410_10436.paperGreenTensor_two_eq_kelvin`,
  `Papers.arxiv_2410_10436.paperGreenTensor_three_eq_half_kelvin`,
  `Papers.arxiv_2410_10436.kelvinGreenTensor_two_eq_mu_nu`,
  `Papers.arxiv_2410_10436.kelvinGreenTensor_two_eq_lame`,
  `Papers.arxiv_2410_10436.kelvinGreenTensor_three_eq_lame`.

## Source correspondence

Cites `sn-article.tex`:
* Section 2 — Hooke's law, infinitesimal strain, Lamé moduli, and strong-form elasticity
  operator: `lameMu`, `lameLambda`, `pointwiseStrain`, `hookeStressENu`, `hookeStressLame`,
  `hookeStressENu_eq_hookeStressLame`, `navierLameOp`, `navierLameOp_apply_of_contDiffAt`.
* Section 2.2, Eq. (1) — Fundamental Green's tensors in $\mathbb{R}^2$ and $\mathbb{R}^3$,
  symmetry, and Lamé prefactor identities: `outerSelfCLM`, `kelvinGreenTensor`, `paperGreenTensor`,
  `paperGreenTensor_two_eq_kelvin`, `paperGreenTensor_three_eq_half_kelvin`,
  `kelvinGreenTensor_two_eq_mu_nu`, `kelvinGreenTensor_two_eq_lame`,
  `kelvinGreenTensor_three_eq_lame`.

## Formalization notes

* **3D Kelvin prefactor factor-of-2 discrepancy (Section 2.2, Eq. (1), `sn-article.tex` line 170)**:
  For a unit point force in $\mathbb{R}^3$, the standard Kelvin fundamental tensor has prefactor
  $\frac{1}{16 \pi \mu (1 - \nu)} = \frac{1 + \nu}{8 \pi E (1 - \nu)}$ since
  $\mu = \frac{E}{2 (1 + \nu)}$. In Eq. (1), substituting $E$ for $\mu$ omitted the factor of
  $2$, writing $\frac{1 + \nu}{16 \pi E (1 - \nu)}$ (one half of the true 3D fundamental solution).
  Both `kelvinGreenTensor` (exact 3D Kelvin normalization) and `paperGreenTensor` (literal
  Eq. (1) formula) are formalized, related by `paperGreenTensor_three_eq_half_kelvin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### 1. Material Moduli, Hooke's Law, and Pointwise Navier--Lamé Operator -/

section MaterialModuli

/-- First Lamé shear modulus $\mu = \frac{E}{2 (1 + \nu)}$ from Young's modulus $E$ and Poisson's
ratio $\nu$. -/
def lameMu (E ν : ℝ) : ℝ := E / (2 * (1 + ν))

/-- Definitional unfolding of `lameMu`. -/
theorem lameMu_def (E ν : ℝ) : lameMu E ν = E / (2 * (1 + ν)) := by rfl

/-- Second Lamé modulus $\lambda = \frac{E \nu}{(1 + \nu) (1 - 2 \nu)}$ from Young's modulus $E$
and Poisson's ratio $\nu$. -/
def lameLambda (E ν : ℝ) : ℝ := E * ν / ((1 + ν) * (1 - 2 * ν))

/-- Definitional unfolding of `lameLambda`. -/
theorem lameLambda_def (E ν : ℝ) : lameLambda E ν = E * ν / ((1 + ν) * (1 - 2 * ν)) := by rfl

/-- For $\nu > -1$, the factor $1 + \nu$ is strictly positive. -/
theorem one_add_nu_pos {ν : ℝ} (hν_low : -1 < ν) : 0 < 1 + ν := by linarith

/-- For $\nu < 1 / 2$, the incompressibility factor $1 - 2 \nu$ is strictly positive. -/
theorem one_sub_two_nu_pos {ν : ℝ} (hν_high : ν < 1 / 2) : 0 < 1 - 2 * ν := by linarith

/-- For $\nu < 1 / 2$, the factor $1 - \nu$ in the Kelvin prefactor is strictly positive. -/
theorem one_sub_nu_pos {ν : ℝ} (hν_high : ν < 1 / 2) : 0 < 1 - ν := by linarith

/-- For $\nu < 1 / 2$, the factor $3 - 4 \nu$ in the isotropic Green's tensor is positive. -/
theorem three_sub_four_nu_pos {ν : ℝ} (hν_high : ν < 1 / 2) : 0 < 3 - 4 * ν := by linarith

/-- Positivity of the shear modulus $\mu > 0$ for $E > 0$ and $\nu > -1$. -/
theorem lameMu_pos {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) : 0 < lameMu E ν := by
  rw [lameMu_def]; exact div_pos hE (by linarith)

/-- Identity $\mu + \lambda = \frac{E}{2 (1 + \nu) (1 - 2 \nu)}$ for $-1 < \nu < 1 / 2$. -/
theorem lameMu_add_lameLambda_eq {E ν : ℝ} (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    lameMu E ν + lameLambda E ν = E / (2 * (1 + ν) * (1 - 2 * ν)) := by
  have h1 : 1 + ν ≠ 0 := (one_add_nu_pos hν_low).ne'
  have h2 : 1 - 2 * ν ≠ 0 := (one_sub_two_nu_pos hν_high).ne'
  rw [lameMu_def, lameLambda_def]; field_simp; ring

/-- Identity $3 \mu + \lambda = \frac{E (3 - 4 \nu)}{2 (1 + \nu) (1 - 2 \nu)}$ for
$-1 < \nu < 1 / 2$. -/
theorem three_mul_lameMu_add_lameLambda_eq {E ν : ℝ} (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    3 * lameMu E ν + lameLambda E ν = E * (3 - 4 * ν) / (2 * (1 + ν) * (1 - 2 * ν)) := by
  have h1 : 1 + ν ≠ 0 := (one_add_nu_pos hν_low).ne'
  have h2 : 1 - 2 * ν ≠ 0 := (one_sub_two_nu_pos hν_high).ne'
  rw [lameMu_def, lameLambda_def]; field_simp; ring

/-- Strong ellipticity bound $\mu + \lambda > 0$ under $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem lameMu_add_lameLambda_pos {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν)
    (hν_high : ν < 1 / 2) : 0 < lameMu E ν + lameLambda E ν := by
  rw [lameMu_add_lameLambda_eq hν_low hν_high]
  exact div_pos hE (mul_pos (by linarith) (one_sub_two_nu_pos hν_high))

/-- Identity $2 \mu + \lambda = \frac{E (1 - \nu)}{(1 + \nu) (1 - 2 \nu)}$ for
$-1 < \nu < 1 / 2$. -/
theorem two_mul_lameMu_add_lameLambda_eq {E ν : ℝ} (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    2 * lameMu E ν + lameLambda E ν = E * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) := by
  have h1 : 1 + ν ≠ 0 := (one_add_nu_pos hν_low).ne'
  have h2 : 1 - 2 * ν ≠ 0 := (one_sub_two_nu_pos hν_high).ne'
  rw [lameMu_def, lameLambda_def]; field_simp; ring

/-- Longitudinal wave modulus positivity $2 \mu + \lambda > 0$ under $E > 0$ and
$-1 < \nu < 1 / 2$. -/
theorem two_mul_lameMu_add_lameLambda_pos {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν)
    (hν_high : ν < 1 / 2) : 0 < 2 * lameMu E ν + lameLambda E ν := by
  rw [two_mul_lameMu_add_lameLambda_eq hν_low hν_high]
  exact div_pos (mul_pos hE (one_sub_nu_pos hν_high))
    (mul_pos (one_add_nu_pos hν_low) (one_sub_two_nu_pos hν_high))

/-- Thermodynamic bulk-coercivity bound $2 \mu + d \lambda > 0$ in dimensions $1 \le d \le 3$
under $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem two_mul_lameMu_add_dim_mul_lameLambda_pos {E ν : ℝ} {d : ℕ}
    (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    0 < 2 * lameMu E ν + (d : ℝ) * lameLambda E ν := by
  have h1 : 0 < 1 + ν := one_add_nu_pos hν_low
  have h2 : 0 < 1 - 2 * ν := one_sub_two_nu_pos hν_high
  have hfac : 0 < 1 + ((d : ℝ) - 2) * ν := by interval_cases d <;> norm_num <;> linarith
  have heq : 2 * lameMu E ν + (d : ℝ) * lameLambda E ν =
      E * (1 + ((d : ℝ) - 2) * ν) / ((1 + ν) * (1 - 2 * ν)) := by
    have h1' : 1 + ν ≠ 0 := h1.ne'
    have h2' : 1 - 2 * ν ≠ 0 := h2.ne'
    rw [lameMu_def, lameLambda_def]; field_simp; ring
  rw [heq]; exact div_pos (mul_pos hE hfac) (mul_pos h1 h2)

end MaterialModuli

section HookeAndNavierLame

variable {d : ℕ}

/-- Pointwise linearized symmetric strain tensor $\varepsilon(u)(x) \in \mathbb{R}^{d \times d}$ of
a displacement field $u : \mathbb{R}^d \to \mathbb{R}^d$. -/
def pointwiseStrain (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ((fderiv ℝ u x (EuclideanSpace.single j 1)) i +
      (fderiv ℝ u x (EuclideanSpace.single i 1)) j) / 2

/-- Definitional unfolding of `pointwiseStrain`. -/
theorem pointwiseStrain_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : pointwiseStrain u x = Matrix.of fun i j ↦
      ((fderiv ℝ u x (EuclideanSpace.single j 1)) i +
        (fderiv ℝ u x (EuclideanSpace.single i 1)) j) / 2 := by rfl

@[simp]
theorem pointwiseStrain_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : pointwiseStrain u x i j =
      ((fderiv ℝ u x (EuclideanSpace.single j 1)) i +
        (fderiv ℝ u x (EuclideanSpace.single i 1)) j) / 2 := by rfl

/-- The pointwise strain tensor `pointwiseStrain u x` is symmetric for every $u$ and $x$. -/
theorem isSymm_pointwiseStrain (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (pointwiseStrain u x).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, add_comm]

/-- Isotropic Hooke stress tensor in $(E, \nu)$ form:
$\sigma = \frac{E}{1 + \nu} \varepsilon +
  \frac{E \nu}{(1 + \nu) (1 - 2 \nu)} (\mathrm{tr}\, \varepsilon) I$. -/
def hookeStressENu (E ν : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (E / (1 + ν)) • ε + (E * ν / ((1 + ν) * (1 - 2 * ν)) * Matrix.trace ε) •
    (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `hookeStressENu`. -/
theorem hookeStressENu_def (E ν : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) : hookeStressENu E ν ε =
    (E / (1 + ν)) • ε + (E * ν / ((1 + ν) * (1 - 2 * ν)) * Matrix.trace ε) •
      (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp]
theorem hookeStressENu_apply (E ν : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    hookeStressENu E ν ε i j = (E / (1 + ν)) * ε i j +
      (E * ν / ((1 + ν) * (1 - 2 * ν)) * Matrix.trace ε) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rfl

/-- Isotropic Hooke stress tensor parameterized by the Lamé moduli $\mu$ and $\lambda$:
$\sigma = 2 \mu \varepsilon + \lambda (\mathrm{tr}\, \varepsilon) I$. -/
def hookeStressLame (μ lam : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * μ) • ε + (lam * Matrix.trace ε) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `hookeStressLame`. -/
theorem hookeStressLame_def (μ lam : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) : hookeStressLame μ lam ε =
    (2 * μ) • ε + (lam * Matrix.trace ε) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp]
theorem hookeStressLame_apply (μ lam : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    hookeStressLame μ lam ε i j =
      (2 * μ) * ε i j + (lam * Matrix.trace ε) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl

/-- Equivalence of the $(E, \nu)$ and $(\mu, \lambda)$ Hooke stress formulations for all real
parameters $E, \nu$ and matrices $\varepsilon$. -/
theorem hookeStressENu_eq_hookeStressLame (E ν : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    hookeStressENu E ν ε = hookeStressLame (lameMu E ν) (lameLambda E ν) ε := by
  have hμ : 2 * lameMu E ν = E / (1 + ν) := by
    rw [lameMu_def, ← mul_div_assoc, mul_div_mul_left E (1 + ν) two_ne_zero]
  rw [hookeStressENu_def, hookeStressLame_def, hμ, lameLambda_def]

/-- Strong-form pointwise Navier--Lamé stress-divergence operator
$(\nabla \cdot \sigma(u))(x)_i = \sum_j \partial_j \sigma_{i j}(u)(x)$ in $\mathbb{R}^d$. -/
def navierLameOp (μ lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d,
    fderiv ℝ (fun y ↦ hookeStressLame μ lam (pointwiseStrain u y) i j) x
      (EuclideanSpace.single j 1)

/-- Definitional unfolding of `navierLameOp`. -/
theorem navierLameOp_def (μ lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : navierLameOp μ lam u x = WithLp.toLp 2 fun i ↦ ∑ j : Fin d,
      fderiv ℝ (fun y ↦ hookeStressLame μ lam (pointwiseStrain u y) i j) x
        (EuclideanSpace.single j 1) := by rfl

@[simp]
theorem navierLameOp_apply (μ lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : navierLameOp μ lam u x i = ∑ j : Fin d,
      fderiv ℝ (fun y ↦ hookeStressLame μ lam (pointwiseStrain u y) i j) x
        (EuclideanSpace.single j 1) := by rfl

private lemma fderiv_coord_eq_of_differentiableAt
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u y) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ u y v) i = fderiv ℝ (fun z ↦ u z i) y v := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hcomp : HasFDerivAt (fun z ↦ u z i) (proj.comp (fderiv ℝ u y)) y :=
    proj.hasFDerivAt.comp y hu.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- Classical Navier--Lamé expansion on $C^2$ displacement fields: if `u` is $C^2$ at `x`, then the
$i$-th component of `navierLameOp μ lam u x` equals
$\mu \sum_j \partial_j \partial_j u_i(x) +
  (\mu + \lambda) \partial_i (\sum_j \partial_j u_j)(x)$. -/
theorem navierLameOp_apply_of_contDiffAt (μ lam : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    navierLameOp μ lam u x i =
      μ * (∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1)) +
      (μ + lam) *
        fderiv ℝ (fun y ↦ ∑ j : Fin d,
          fderiv ℝ (fun z ↦ u z j) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun a ↦ EuclideanSpace.single a 1
  let p : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b y ↦ fderiv ℝ (fun z ↦ u z b) y (e a)
  let proj : (b : Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun b ↦ PiLp.proj 2 (fun _ : Fin d ↦ ℝ) b
  have hu_coord : ∀ b : Fin d, ContDiffAt ℝ 2 (fun z ↦ u z b) x := fun b ↦
    (proj b).contDiff.contDiffAt.comp (g := proj b) x hu
  have hp_diff : ∀ a b : Fin d, DifferentiableAt ℝ (p a b) x := fun a b ↦ by
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z ↦ u z b)) x :=
      (hu_coord b).fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (e a)).contDiff.contDiffAt.comp x hf1).differentiableAt
      one_ne_zero
  have hp_symm : ∀ a b c : Fin d,
      fderiv ℝ (p a b) x (e c) = fderiv ℝ (p c b) x (e a) := fun a b c ↦ by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ u z b)) x :=
      ((hu_coord b).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let ev : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      fun v ↦ ContinuousLinearMap.apply ℝ ℝ v
    have h_ev : ∀ v : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z b) y v) x =
          (ev v).comp (fderiv ℝ (fderiv ℝ (fun z ↦ u z b)) x) := fun v ↦
      ((ev v).hasFDerivAt.comp x hf1.hasFDerivAt).fderiv
    have hsym := (hu_coord b).isSymmSndFDerivAt (by norm_num) (e c) (e a)
    calc fderiv ℝ (p a b) x (e c)
        = ((ev (e a)).comp (fderiv ℝ (fderiv ℝ (fun z ↦ u z b)) x)) (e c) := by
            dsimp only [p]; rw [h_ev (e a)]
      _ = fderiv ℝ (fderiv ℝ (fun z ↦ u z b)) x (e c) (e a) := rfl
      _ = fderiv ℝ (fderiv ℝ (fun z ↦ u z b)) x (e a) (e c) := hsym
      _ = ((ev (e c)).comp (fderiv ℝ (fderiv ℝ (fun z ↦ u z b)) x)) (e a) := rfl
      _ = fderiv ℝ (p c b) x (e a) := by dsimp only [p]; rw [h_ev (e c)]
  have hu_ev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hdiv_diff : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin d, p k k y) x :=
    DifferentiableAt.fun_sum fun k _ ↦ hp_diff k k
  have hdiv_fderiv : ∀ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x v = ∑ k : Fin d, fderiv ℝ (p k k) x v := fun v ↦ by
    rw [fderiv_fun_sum fun k _ ↦ hp_diff k k, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ hookeStressLame μ lam (pointwiseStrain u y) i j) x (e j) =
        μ * fderiv ℝ (p j i) x (e j) + μ * fderiv ℝ (p j j) x (e i) +
          (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
            fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x (e j) := fun j ↦ by
    have heq : (fun y ↦ hookeStressLame μ lam (pointwiseStrain u y) i j) =ᶠ[𝓝 x]
        fun y ↦ μ * p j i y + μ * p i j y +
          (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) * ∑ k : Fin d, p k k y := by
      filter_upwards [hu_ev_diff] with y hy
      have htr : Matrix.trace (pointwiseStrain u y) = ∑ k : Fin d, p k k y := by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pointwiseStrain_apply, fderiv_coord_eq_of_differentiableAt hy]; dsimp only [p, e]; ring
      rw [hookeStressLame_apply, pointwiseStrain_apply, htr,
        fderiv_coord_eq_of_differentiableAt hy j, fderiv_coord_eq_of_differentiableAt hy i]
      dsimp only [p, e]; ring
    rw [heq.fderiv_eq]
    have hhas : HasFDerivAt
        (fun y ↦ μ * p j i y + μ * p i j y +
          (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) * ∑ k : Fin d, p k k y)
        (μ • fderiv ℝ (p j i) x + μ • fderiv ℝ (p i j) x +
          (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) •
            fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x) x :=
      (((hp_diff j i).hasFDerivAt.const_mul μ).add ((hp_diff i j).hasFDerivAt.const_mul μ)).add
        (hdiv_diff.hasFDerivAt.const_mul _)
    rw [hhas.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp_symm i j j]
  rw [navierLameOp_apply, Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_one : (∑ j : Fin d, (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
      fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x (e j)) =
      lam * fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x (e i) := by
    have hite : ∀ j : Fin d,
        (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
          fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x (e j) =
          if i = j then lam * fderiv ℝ (fun y ↦ ∑ k : Fin d, p k k y) x (e j) else 0 := fun j ↦ by
      rw [Matrix.one_apply]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_ite_eq Finset.univ i]; simp
  rw [h_one, ← hdiv_fderiv (e i)]; dsimp only [p, e]; ring

end HookeAndNavierLame

/-! ### 2. Kelvin Green's Tensor and Literal Green's Tensor -/

section GreenTensors

/-- Rank-one self-outer continuous linear operator $z \otimes z : \mathbb{R}^d \to \mathbb{R}^d$,
mapping $F \mapsto \langle z, F \rangle_{\mathbb{R}} z$. -/
def outerSelfCLM {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (innerSL ℝ z).smulRight z

/-- Definitional unfolding of `outerSelfCLM`. -/
theorem outerSelfCLM_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    outerSelfCLM z = (innerSL ℝ z).smulRight z := by rfl

@[simp]
theorem outerSelfCLM_apply {d : ℕ} (z F : EuclideanSpace ℝ (Fin d)) :
    outerSelfCLM z F = ⟪z, F⟫_ℝ • z := by rfl

@[simp]
theorem outerSelfCLM_zero {d : ℕ} : outerSelfCLM (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext F i; simp

@[simp]
theorem outerSelfCLM_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    outerSelfCLM (-z) = outerSelfCLM z := by ext F i; simp

/-- Symmetry of `outerSelfCLM z` with respect to the Euclidean inner product. -/
theorem outerSelfCLM_symm_inner {d : ℕ} (z u v : EuclideanSpace ℝ (Fin d)) :
    ⟪outerSelfCLM z u, v⟫_ℝ = ⟪u, outerSelfCLM z v⟫_ℝ := by
  rw [outerSelfCLM_apply, outerSelfCLM_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm u z, mul_comm]

/-- The map $z \mapsto z \otimes z$ is real-analytic (`ContDiff ℝ ⊤`) on $\mathbb{R}^d$. -/
theorem contDiff_outerSelfCLM {d : ℕ} : ContDiff ℝ ⊤ (outerSelfCLM (d := d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L₁ : E →L[ℝ] StrongDual ℝ E := innerSL ℝ
  let L₂ : StrongDual ℝ E →L[ℝ] E →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.smulRightL ℝ E E
  change ContDiff ℝ ⊤ (fun z : E ↦ L₂ (L₁ z) z)
  exact (L₂.contDiff.comp L₁.contDiff).clm_apply contDiff_id

/-- True Kelvin fundamental Green's tensor $G(x, y) \in \mathcal{L}(\mathbb{R}^d, \mathbb{R}^d)$ for
isotropic linear elasticity in dimensions $d = 2$ and $d = 3$ (and $0$ in other dimensions). -/
def kelvinGreenTensor (d : ℕ) (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if d = 2 then
    ((1 + ν) / (4 * Real.pi * E * (1 - ν))) •
      ((-(3 - 4 * ν) * Real.log ‖x - y‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
  else if d = 3 then
    ((1 + ν) / (8 * Real.pi * E * (1 - ν) * ‖x - y‖)) •
      ((3 - 4 * ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
  else 0

/-- Definitional unfolding of `kelvinGreenTensor`. -/
theorem kelvinGreenTensor_def (d : ℕ) (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    kelvinGreenTensor d E ν x y =
      if d = 2 then
        ((1 + ν) / (4 * Real.pi * E * (1 - ν))) •
          ((-(3 - 4 * ν) * Real.log ‖x - y‖) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
            (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
      else if d = 3 then
        ((1 + ν) / (8 * Real.pi * E * (1 - ν) * ‖x - y‖)) •
          ((3 - 4 * ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
            (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
      else 0 := by rfl

/-- Explicit two-dimensional formula for `kelvinGreenTensor`. -/
theorem kelvinGreenTensor_two_def (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kelvinGreenTensor 2 E ν x y = ((1 + ν) / (4 * Real.pi * E * (1 - ν))) •
      ((-(3 - 4 * ν) * Real.log ‖x - y‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y)) := by rfl

/-- Explicit three-dimensional formula for `kelvinGreenTensor`. -/
theorem kelvinGreenTensor_three_def (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    kelvinGreenTensor 3 E ν x y = ((1 + ν) / (8 * Real.pi * E * (1 - ν) * ‖x - y‖)) •
      ((3 - 4 * ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y)) := by rfl

/-- For dimensions $d \notin \{2, 3\}$, `kelvinGreenTensor d E ν x y` vanishes. -/
theorem kelvinGreenTensor_of_ne {d : ℕ} (hd2 : d ≠ 2) (hd3 : d ≠ 3) (E ν : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : kelvinGreenTensor d E ν x y = 0 := by
  simp [kelvinGreenTensor_def, hd2, hd3]

/-- Literal Green's tensor formula from the source text, agreeing with `kelvinGreenTensor` for
$d \ne 3$ and carrying denominator $16 \pi E (1 - \nu) \|x - y\|$ in dimension $d = 3$. -/
def paperGreenTensor (d : ℕ) (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if d = 2 then
    ((1 + ν) / (4 * Real.pi * E * (1 - ν))) •
      ((-(3 - 4 * ν) * Real.log ‖x - y‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
  else if d = 3 then
    ((1 + ν) / (16 * Real.pi * E * (1 - ν) * ‖x - y‖)) •
      ((3 - 4 * ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
  else 0

/-- Definitional unfolding of `paperGreenTensor`. -/
theorem paperGreenTensor_def (d : ℕ) (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    paperGreenTensor d E ν x y =
      if d = 2 then
        ((1 + ν) / (4 * Real.pi * E * (1 - ν))) •
          ((-(3 - 4 * ν) * Real.log ‖x - y‖) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
            (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
      else if d = 3 then
        ((1 + ν) / (16 * Real.pi * E * (1 - ν) * ‖x - y‖)) •
          ((3 - 4 * ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
            (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y))
      else 0 := by rfl

/-- Explicit two-dimensional formula for `paperGreenTensor`. -/
theorem paperGreenTensor_two_def (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    paperGreenTensor 2 E ν x y = ((1 + ν) / (4 * Real.pi * E * (1 - ν))) •
      ((-(3 - 4 * ν) * Real.log ‖x - y‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y)) := by rfl

/-- Explicit three-dimensional formula for `paperGreenTensor`. -/
theorem paperGreenTensor_three_def (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    paperGreenTensor 3 E ν x y = ((1 + ν) / (16 * Real.pi * E * (1 - ν) * ‖x - y‖)) •
      ((3 - 4 * ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y)) := by rfl

/-- For dimensions $d \ne 3$, `paperGreenTensor` coincides identically with `kelvinGreenTensor`. -/
theorem paperGreenTensor_eq_kelvin_of_ne_three {d : ℕ} (hd3 : d ≠ 3) (E ν : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : paperGreenTensor d E ν x y = kelvinGreenTensor d E ν x y :=
  by simp [paperGreenTensor_def, kelvinGreenTensor_def, hd3]

/-- In two dimensions, `paperGreenTensor` coincides identically with `kelvinGreenTensor`. -/
theorem paperGreenTensor_two_eq_kelvin (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    paperGreenTensor 2 E ν x y = kelvinGreenTensor 2 E ν x y := by rfl

/-- In three dimensions, `paperGreenTensor` equals one half of `kelvinGreenTensor`. -/
theorem paperGreenTensor_three_eq_half_kelvin (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    paperGreenTensor 3 E ν x y = (1 / 2 : ℝ) • kelvinGreenTensor 3 E ν x y := by
  rw [paperGreenTensor_three_def, kelvinGreenTensor_three_def, smul_smul]
  congr 1; rw [← mul_div_mul_comm, one_mul]; congr 1; ring

/-- Along the diagonal $y = x$, `kelvinGreenTensor d E ν x x` evaluates to $0$. -/
@[simp]
theorem kelvinGreenTensor_diag_zero (d : ℕ) (E ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kelvinGreenTensor d E ν x x = 0 := by
  ext v i; rw [kelvinGreenTensor_def]; split_ifs <;> simp

/-- Along the diagonal $y = x$, `paperGreenTensor d E ν x x` evaluates to $0$. -/
@[simp]
theorem paperGreenTensor_diag_zero (d : ℕ) (E ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperGreenTensor d E ν x x = 0 := by
  ext v i; rw [paperGreenTensor_def]; split_ifs <;> simp

/-- Exchange symmetry $G(x, y) = G(y, x)$ of `kelvinGreenTensor`. -/
theorem kelvinGreenTensor_swap (d : ℕ) (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    kelvinGreenTensor d E ν x y = kelvinGreenTensor d E ν y x := by
  have hout : outerSelfCLM (x - y) = outerSelfCLM (y - x) := by
    rw [← neg_sub y x, outerSelfCLM_neg]
  rw [kelvinGreenTensor_def, kelvinGreenTensor_def, norm_sub_rev x y, hout]

/-- Exchange symmetry $G(x, y) = G(y, x)$ of `paperGreenTensor`. -/
theorem paperGreenTensor_swap (d : ℕ) (E ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    paperGreenTensor d E ν x y = paperGreenTensor d E ν y x := by
  have hout : outerSelfCLM (x - y) = outerSelfCLM (y - x) := by
    rw [← neg_sub y x, outerSelfCLM_neg]
  rw [paperGreenTensor_def, paperGreenTensor_def, norm_sub_rev x y, hout]

/-- Self-adjointness of `kelvinGreenTensor d E ν x y` with respect to the Euclidean inner
product. -/
theorem kelvinGreenTensor_symm_inner (d : ℕ) (E ν : ℝ) (x y u v : EuclideanSpace ℝ (Fin d)) :
    ⟪kelvinGreenTensor d E ν x y u, v⟫_ℝ = ⟪u, kelvinGreenTensor d E ν x y v⟫_ℝ := by
  rw [kelvinGreenTensor_def]
  split_ifs
  · simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, RCLike.conj_to_real,
      outerSelfCLM_symm_inner]
  · simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, RCLike.conj_to_real,
      outerSelfCLM_symm_inner]
  · simp

/-- Self-adjointness of `paperGreenTensor d E ν x y` with respect to the Euclidean inner
product. -/
theorem paperGreenTensor_symm_inner (d : ℕ) (E ν : ℝ) (x y u v : EuclideanSpace ℝ (Fin d)) :
    ⟪paperGreenTensor d E ν x y u, v⟫_ℝ = ⟪u, paperGreenTensor d E ν x y v⟫_ℝ := by
  rw [paperGreenTensor_def]
  split_ifs
  · simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, RCLike.conj_to_real,
      outerSelfCLM_symm_inner]
  · simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, RCLike.conj_to_real,
      outerSelfCLM_symm_inner]
  · simp

/-- Conversion of the Kelvin scalar prefactor $\frac{1 + \nu}{E (1 - \nu)}$ into pure Lamé form
$\frac{\mu + \lambda}{\mu (2 \mu + \lambda)}$ for $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem kelvinPrefactor_eq_lame {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    (1 + ν) / (E * (1 - ν)) =
      (lameMu E ν + lameLambda E ν) / (lameMu E ν * (2 * lameMu E ν + lameLambda E ν)) := by
  have hE' : E ≠ 0 := hE.ne'
  have h1 : 1 + ν ≠ 0 := (one_add_nu_pos hν_low).ne'
  have h2 : 1 - 2 * ν ≠ 0 := (one_sub_two_nu_pos hν_high).ne'
  have h3 : 1 - ν ≠ 0 := (one_sub_nu_pos hν_high).ne'
  rw [lameMu_add_lameLambda_eq hν_low hν_high, two_mul_lameMu_add_lameLambda_eq hν_low hν_high,
    lameMu_def]
  field_simp; exact (div_self (by linarith)).symm

/-- Conversion of the isotropic ratio $3 - 4 \nu$ into pure Lamé form
$\frac{3 \mu + \lambda}{\mu + \lambda}$ for $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem three_sub_four_nu_eq_lame {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    3 - 4 * ν = (3 * lameMu E ν + lameLambda E ν) / (lameMu E ν + lameLambda E ν) := by
  have hE' : E ≠ 0 := hE.ne'
  have h1 : 1 + ν ≠ 0 := (one_add_nu_pos hν_low).ne'
  have h2 : 1 - 2 * ν ≠ 0 := (one_sub_two_nu_pos hν_high).ne'
  rw [three_mul_lameMu_add_lameLambda_eq hν_low hν_high, lameMu_add_lameLambda_eq hν_low hν_high]
  field_simp; exact (mul_div_cancel_right₀ _ (by linarith)).symm

/-- Two-dimensional `kelvinGreenTensor` written with shear modulus $\mu = \mathrm{lameMu}(E, \nu)$
and prefactor $\frac{1}{8 \pi \mu (1 - \nu)}$ for $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem kelvinGreenTensor_two_eq_mu_nu {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν)
    (hν_high : ν < 1 / 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    kelvinGreenTensor 2 E ν x y = (1 / (8 * Real.pi * lameMu E ν * (1 - ν))) •
      ((-(3 - 4 * ν) * Real.log ‖x - y‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (‖x - y‖ ^ 2)⁻¹ • outerSelfCLM (x - y)) := by
  have hE' : E ≠ 0 := hE.ne'
  have h1 : 1 + ν ≠ 0 := (one_add_nu_pos hν_low).ne'
  have h3 : 1 - ν ≠ 0 := (one_sub_nu_pos hν_high).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [kelvinGreenTensor_two_def, lameMu_def]; congr 1; field_simp; ring

/-- Two-dimensional `kelvinGreenTensor` written purely in terms of $\mu = \mathrm{lameMu}(E, \nu)$
and $\lambda = \mathrm{lameLambda}(E, \nu)$ for $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem kelvinGreenTensor_two_eq_lame {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν)
    (hν_high : ν < 1 / 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    kelvinGreenTensor 2 E ν x y =
      (1 / (4 * Real.pi * lameMu E ν * (2 * lameMu E ν + lameLambda E ν))) •
        ((-(3 * lameMu E ν + lameLambda E ν) * Real.log ‖x - y‖) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          ((lameMu E ν + lameLambda E ν) * (‖x - y‖ ^ 2)⁻¹) • outerSelfCLM (x - y)) := by
  have hpre := kelvinPrefactor_eq_lame hE hν_low hν_high
  have h34 := three_sub_four_nu_eq_lame hE hν_low hν_high
  have hsum : lameMu E ν + lameLambda E ν ≠ 0 :=
    (lameMu_add_lameLambda_pos hE hν_low hν_high).ne'
  have hscalar : (1 + ν) / (4 * Real.pi * E * (1 - ν)) =
      (1 / (4 * Real.pi * lameMu E ν * (2 * lameMu E ν + lameLambda E ν))) *
        (lameMu E ν + lameLambda E ν) := by
    have h1 : (1 + ν) / (4 * Real.pi * E * (1 - ν)) =
        ((1 + ν) / (E * (1 - ν))) / (4 * Real.pi) := by rw [div_div]; congr 1; ring
    rw [h1, hpre, div_div, one_div_mul_eq_div]; congr 1; ring
  rw [kelvinGreenTensor_two_def, hscalar, h34, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  congr 2
  · rw [mul_assoc (1 / _)]; congr 1
    have hcancel := mul_div_cancel₀ (3 * lameMu E ν + lameLambda E ν) hsum
    linear_combination -Real.log ‖x - y‖ * hcancel
  · ring

/-- Three-dimensional `kelvinGreenTensor` written purely in terms of $\mu = \mathrm{lameMu}(E, \nu)$
and $\lambda = \mathrm{lameLambda}(E, \nu)$ for $E > 0$ and $-1 < \nu < 1 / 2$. -/
theorem kelvinGreenTensor_three_eq_lame {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν)
    (hν_high : ν < 1 / 2) (x y : EuclideanSpace ℝ (Fin 3)) :
    kelvinGreenTensor 3 E ν x y =
      (1 / (8 * Real.pi * lameMu E ν * (2 * lameMu E ν + lameLambda E ν) * ‖x - y‖)) •
        ((3 * lameMu E ν + lameLambda E ν) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
          ((lameMu E ν + lameLambda E ν) * (‖x - y‖ ^ 2)⁻¹) • outerSelfCLM (x - y)) := by
  have hpre := kelvinPrefactor_eq_lame hE hν_low hν_high
  have h34 := three_sub_four_nu_eq_lame hE hν_low hν_high
  have hsum : lameMu E ν + lameLambda E ν ≠ 0 :=
    (lameMu_add_lameLambda_pos hE hν_low hν_high).ne'
  have hscalar : (1 + ν) / (8 * Real.pi * E * (1 - ν) * ‖x - y‖) =
      (1 / (8 * Real.pi * lameMu E ν * (2 * lameMu E ν + lameLambda E ν) * ‖x - y‖)) *
        (lameMu E ν + lameLambda E ν) := by
    have h1 : (1 + ν) / (8 * Real.pi * E * (1 - ν) * ‖x - y‖) =
        ((1 + ν) / (E * (1 - ν))) / (8 * Real.pi * ‖x - y‖) := by rw [div_div]; congr 1; ring
    rw [h1, hpre, div_div, one_div_mul_eq_div]; congr 1; ring
  rw [kelvinGreenTensor_three_def, hscalar, h34, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  congr 2
  · rw [mul_assoc (1 / _)]; congr 1; exact mul_div_cancel₀ _ hsum
  · ring

end GreenTensors

end Papers.arxiv_2410_10436
