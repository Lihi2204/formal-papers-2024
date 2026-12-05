module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Complex Wirtinger Formulation of the Airy Stress Equation

This module formalizes in Lean under standard Lean axioms the complex-variable Wirtinger
formulation of the plane elastostatic Airy stress equation, the elementary integration of the split
complex Airy system on the right half-plane, and the higher-order radial polynomial generalizations
together with their exact Schwarz compatibility characterization (`arXiv:2409.07954v1`).

Transforming from Cartesian coordinates $(x_1, x_2)$ to $z = x_1 + i x_2$ and $\bar z = x_1 - i x_2$
expresses the strain ratio $\Lambda = (e_{11} - e_{22}) / e_{12}$ as
$\Lambda(z, \bar z) = 2 i (z^2 - \bar z^2) / (z^2 + \bar z^2)$ and reduces the hyperbolic Airy
partial differential equation $\chi_{,11} - \chi_{,22} - \Lambda \chi_{,12} = 0$ to
$z^2 \chi_{,zz} + \bar z^2 \chi_{,\bar z \bar z} = 0$. For the affine radial source
$J(z, \bar z) = z \bar z + k$, integrating the split equations
$z^2 \chi_{,zz} = J(z, \bar z) = -\bar z^2 \chi_{,\bar z \bar z}$ on $\{z \in \mathbb{C} \mid
0 < \mathrm{Re}\, z\}$ produces $\chi(z, \bar z) = (z \bar z - k) \log(z / \bar z) =
(\|z\|^2 - k) (2 i \arg z)$.

For the generalized radial polynomial source $J_m(z, \bar z) = \sum_{j=1}^m (z \bar z)^j / j! + k$,
a smooth solution to the single-sided equation $z^2 \chi_{,zz} = J_m(z, \bar z)$ exists on
$\{z \in \mathbb{C} \mid 0 < \mathrm{Re}\, z\}$ for every $m \ge 1$, whereas mixed fourth-order
Wirtinger symmetry $\partial_{\bar z}^2 \partial_z^2 \chi = \partial_z^2 \partial_{\bar z}^2 \chi$
obstructs any $C^4$ solution of the two-sided system for every $m \ge 2$.

## Main declarations

* `Papers.arxiv_2409_07954.delZ`, `Papers.arxiv_2409_07954.delZBar`,
  `Papers.arxiv_2409_07954.delZZ`, `Papers.arxiv_2409_07954.delZBarZBar`: first- and
  second-order scalar Wirtinger operators on `ℂ → ℂ` built from `TauCeti.wirtingerDeriv` and
  `TauCeti.conjWirtingerDeriv`.
* `Papers.arxiv_2409_07954.fderiv_one_one_sub_I_I_eq_two_delZZ_add_delZBarZBar`,
  `Papers.arxiv_2409_07954.fderiv_one_I_eq_I_mul_delZZ_sub_delZBarZBar`: second-order Cartesian
  partial derivative identities in terms of `delZZ` and `delZBarZBar`.
* `Papers.arxiv_2409_07954.complexStrain₁₁`, `Papers.arxiv_2409_07954.complexStrain₂₂`,
  `Papers.arxiv_2409_07954.complexStrain₁₂`, `Papers.arxiv_2409_07954.complexLambda`:
  complex-variable strain components (`complexStrain₁₁_def`, `complexStrain₂₂_def`,
  `complexStrain₁₂_def`) and the Lamé-independent ratio $\Lambda(z, \bar z)$, with exact Airy PDE
  reduction `airy_pde_eq_four_div_mul_wirtinger` and `airy_pde_eq_zero_iff`.
* `Papers.arxiv_2409_07954.airySourceJ`, `Papers.arxiv_2409_07954.generalLinearJ`,
  `Papers.arxiv_2409_07954.appendixAPrimitive`, `Papers.arxiv_2409_07954.complexAiryChi`:
  complex Airy source, general antiholomorphic-coefficient primitive on $\{0 < \mathrm{Re}\, z\}$,
  polar form `complexAiryChi_eq_two_I_arg`, and two-sided verification
  `mul_sq_delZZ_complexAiryChi` and `neg_conj_sq_delZBarZBar_complexAiryChi`.
* `Papers.arxiv_2409_07954.generalizedSourceJ`, `Papers.arxiv_2409_07954.singleSidedAiryChi`,
  `Papers.arxiv_2409_07954.delZBarZBar_delZZ_comm`,
  `Papers.arxiv_2409_07954.not_exists_twoSided_generalizedSourceJ_of_two_le`,
  `Papers.arxiv_2409_07954.exists_twoSided_generalizedSourceJ_iff`: generalized radial polynomial
  sources $J_m$, explicit smooth single-sided primitives for all $m \ge 1$, fourth-order Wirtinger
  commutativity, and the sharp characterization that a $C^4$ two-sided solution exists if and only
  if $m = 1$.

## Source correspondence

* Section 5, Equations `\eqref{airy}`–`\eqref{airypol}` (`main.tex` lines 627–698
  in `arXiv:2409.07954v1`): scalar Wirtinger operators, complex strain and $\Lambda(z, \bar z)$,
  complex Airy PDE reduction, split Airy equations for $J(z, \bar z) = z \bar z + k$, logarithmic
  solution, and polar form.
* Section 5, Remark 5.1 (`\label{gensolairy}`, `main.tex` lines 679–686 in `arXiv:2409.07954v1`)
  and Appendix B (`\label{Jgengen}`, Equations `\eqref{Jext}`–`\eqref{genparts}`, `main.tex` lines
  1774–1792): generalized radial source $J_m$, order-$(m + 1)$ vanishing, logarithmic monomial
  derivative identity, single-sided primitive for all $m \ge 1$, and two-sided Schwarz
  compatibility analysis.
* Appendix A (`\label{airyderiv}`, Equations `\eqref{genJ}`–`\eqref{chi2}`, `main.tex` lines
  1712–1773 in `arXiv:2409.07954v1`): general integration of $z^2 \chi_{,zz} = z g(\bar z) +
  f(\bar z)$ and specialization to $\chi(z, \bar z) = (z \bar z - k) \log(z / \bar z)$.

## Formalization Notes

* Polar form factor `2 i` (`main.tex` line 697, `\eqref{airypol}`): on $\{z \in \mathbb{C} \mid
  0 < \mathrm{Re}\, z\}$, $\chi(z, \bar z) = (z \bar z - k) \log(z / \bar z) = (\|z\|^2 - k)
  (2 i \arg z)$ is purely imaginary (`complexAiryChi_re_eq_zero`), so real Cartesian stress fields
  correspond to $\mathrm{Im}\, \chi = -i \chi = 2 (\|z\|^2 - k) \arg z$.
* Two-sided system for $m \ge 2$ in Remark 5.1 (`\label{gensolairy}`, `main.tex` lines 679–686) and
  Appendix B (`\label{Jgengen}`, `main.tex` lines 1774–1792): while the single-sided equation
  $z^2 \chi_{,zz} = J_m(z, \bar z)$ admits the smooth solution `singleSidedAiryChi m k` for every
  $m \ge 1$, any $C^4$ solution of the simultaneous two-sided system $z^2 \chi_{,zz} = J_m =
  -\bar z^2 \chi_{,\bar z \bar z}$ on a nonempty open subset of $\mathbb{C} \setminus \{0\}$
  satisfies $\sum_{r=0}^{m-2} \|z\|^{2 r} / r! = \partial_{\bar z}^2 (J_m / z^2) =
  \partial_z^2 (-J_m / \bar z^2) = -\sum_{r=0}^{m-2} \|z\|^{2 r} / r!$, which is impossible for
  $m \ge 2$ (`not_exists_twoSided_generalizedSourceJ_of_two_le`,
  `not_exists_twoSided_generalizedSourceJ_two_zero`, `exists_twoSided_generalizedSourceJ_iff`).
-/

public section

open Complex Set Topology
open scoped ComplexConjugate ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Scalar Wirtinger Differential Operators on `ℂ → ℂ` -/

/-- The scalar holomorphic Wirtinger derivative $\partial f / \partial z$ of $f : \mathbb{C} \to
\mathbb{C}$ at $z$, defined as the complex-linear Wirtinger derivative evaluated in direction
$1$. -/
noncomputable def delZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f z 1

/-- The scalar conjugate Wirtinger derivative $\partial f / \partial \bar z$ of $f : \mathbb{C} \to
\mathbb{C}$ at $z$, defined as the complex-antilinear Wirtinger derivative evaluated in direction
$1$. -/
noncomputable def delZBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f z 1

/-- The second scalar holomorphic Wirtinger derivative $\partial^2 f / \partial z^2$ of
$f : \mathbb{C} \to \mathbb{C}$ at $z$. -/
noncomputable def delZZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  delZ (delZ f) z

/-- The second scalar conjugate Wirtinger derivative $\partial^2 f / \partial \bar z^2$ of
$f : \mathbb{C} \to \mathbb{C}$ at $z$. -/
noncomputable def delZBarZBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  delZBar (delZBar f) z

theorem delZ_def (f : ℂ → ℂ) (z : ℂ) : delZ f z = TauCeti.wirtingerDeriv f z 1 := by rfl

theorem delZBar_def (f : ℂ → ℂ) (z : ℂ) : delZBar f z = TauCeti.conjWirtingerDeriv f z 1 := by rfl

theorem delZZ_def (f : ℂ → ℂ) (z : ℂ) : delZZ f z = delZ (delZ f) z := by rfl

theorem delZBarZBar_def (f : ℂ → ℂ) (z : ℂ) : delZBarZBar f z = delZBar (delZBar f) z := by rfl

/-- Coordinate representation of $\partial f / \partial z$ in terms of the real directional
derivatives along $1$ ($\partial / \partial x_1$) and $i$ ($\partial / \partial x_2$). -/
theorem delZ_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    delZ f z = (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2 := by
  rw [delZ_def, TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one]
  ring

/-- Coordinate representation of $\partial f / \partial \bar z$ in terms of the real directional
derivatives along $1$ ($\partial / \partial x_1$) and $i$ ($\partial / \partial x_2$). -/
theorem delZBar_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    delZBar f z = (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2 := by
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one]
  ring

@[simp, grind =]
theorem delZ_add_delZBar (f : ℂ → ℂ) (z : ℂ) :
    delZ f z + delZBar f z = fderiv ℝ f z 1 :=
  TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z 1

private lemma conj_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) : starRingEnd ℂ z ≠ 0 :=
  fun h ↦ hz (by simpa using congr_arg (starRingEnd ℂ) h)

private lemma fderiv_comp_conj (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (starRingEnd ℂ w)) z =
      (fderiv ℝ f (starRingEnd ℂ z)).comp Complex.conjCLE.toContinuousLinearMap := by
  change fderiv ℝ (f ∘ Complex.conjCLE) z =
    (fderiv ℝ f (Complex.conjCLE z)).comp Complex.conjCLE.toContinuousLinearMap
  by_cases hf : DifferentiableAt ℝ f (Complex.conjCLE z)
  · exact (hf.hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt).fderiv
  · have hfc : ¬ DifferentiableAt ℝ (f ∘ Complex.conjCLE) z := fun h ↦ by
      have hz_eq : Complex.conjCLE (Complex.conjCLE z) = z := by simp
      have h1 : DifferentiableAt ℝ (f ∘ Complex.conjCLE) (Complex.conjCLE (Complex.conjCLE z)) :=
        hz_eq.symm ▸ h
      have h2 : DifferentiableAt ℝ ((f ∘ Complex.conjCLE) ∘ Complex.conjCLE) (Complex.conjCLE z) :=
        h1.comp (Complex.conjCLE z) Complex.conjCLE.differentiableAt
      have heq : (f ∘ Complex.conjCLE) ∘ Complex.conjCLE = f := by ext w; simp
      exact hf (heq ▸ h2)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hfc]
    ext v; simp

/-- Conjugation intertwines $\partial / \partial \bar z$ and $\partial / \partial z$ without any
differentiability side condition: $(\partial_{\bar z} f)(z) = (\partial_z (f \circ \mathrm{conj}))
(\bar z)$. -/
theorem delZBar_eq_delZ_comp_conj (f : ℂ → ℂ) (z : ℂ) :
    delZBar f z = delZ (fun w ↦ f (starRingEnd ℂ w)) (starRingEnd ℂ z) := by
  have h1 : fderiv ℝ (fun w ↦ f (starRingEnd ℂ w)) (starRingEnd ℂ z) 1 = fderiv ℝ f z 1 := by
    rw [fderiv_comp_conj, ContinuousLinearMap.comp_apply]; simp
  have hI : fderiv ℝ (fun w ↦ f (starRingEnd ℂ w)) (starRingEnd ℂ z) Complex.I =
      -fderiv ℝ f z Complex.I := by
    rw [fderiv_comp_conj, ContinuousLinearMap.comp_apply]; simp
  rw [delZBar_eq_fderiv, delZ_eq_fderiv, h1, hI]; ring

/-- Iterated conjugation symmetry: $(\partial_{\bar z}^n f)(z) =
(\partial_z^n (f \circ \mathrm{conj}))(\bar z)$ for every $n \in \mathbb{N}$. -/
theorem iterate_delZBar_eq_iterate_delZ_comp_conj (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    (Nat.iterate delZBar n f) z =
      (Nat.iterate delZ n (fun w ↦ f (starRingEnd ℂ w))) (starRingEnd ℂ z) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : delZBar f = fun u ↦ (delZ fun w ↦ f (starRingEnd ℂ w)) (starRingEnd ℂ u) :=
      funext (delZBar_eq_delZ_comp_conj f)
    rw [hstep, ih]
    simp only [Complex.conj_conj]

/-- Second-order conjugation symmetry: $(\partial_{\bar z}^2 f)(z) =
(\partial_z^2 (f \circ \mathrm{conj}))(\bar z)$. -/
theorem delZBarZBar_eq_delZZ_comp_conj (f : ℂ → ℂ) (z : ℂ) :
    delZBarZBar f z = delZZ (fun w ↦ f (starRingEnd ℂ w)) (starRingEnd ℂ z) :=
  iterate_delZBar_eq_iterate_delZ_comp_conj 2 f z

private lemma eventuallyEq_delZ {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    delZ f₁ z = delZ f₂ z := by
  rw [delZ_def, delZ_def, h.wirtingerDeriv_eq]

private lemma eventuallyEq_delZBar {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    delZBar f₁ z = delZBar f₂ z := by
  rw [delZBar_def, delZBar_def, h.conjWirtingerDeriv_eq]

private lemma eventuallyEq_delZZ {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    delZZ f₁ z = delZZ f₂ z :=
  eventuallyEq_delZ (h.eventuallyEq_nhds.mono fun _ ↦ eventuallyEq_delZ)

@[simp]
theorem delZ_const (c z : ℂ) : delZ (fun _ ↦ c) z = 0 := by
  simp [delZ_eq_fderiv]

@[simp]
theorem delZBar_const (c z : ℂ) : delZBar (fun _ ↦ c) z = 0 := by
  simp [delZBar_eq_fderiv]

@[simp, grind =]
theorem delZ_zero (z : ℂ) : delZ (0 : ℂ → ℂ) z = 0 := delZ_const 0 z

@[simp, grind =]
theorem delZBar_zero (z : ℂ) : delZBar (0 : ℂ → ℂ) z = 0 := delZBar_const 0 z

@[simp, grind =]
theorem delZ_id (z : ℂ) : delZ (fun w ↦ w) z = 1 := by
  change TauCeti.wirtingerDeriv (id : ℂ → ℂ) z 1 = 1
  rw [TauCeti.wirtingerDeriv_id]; simp

@[simp, grind =]
theorem delZBar_id (z : ℂ) : delZBar (fun w ↦ w) z = 0 := by
  change TauCeti.conjWirtingerDeriv (id : ℂ → ℂ) z 1 = 0
  rw [TauCeti.conjWirtingerDeriv_id]; simp

@[simp, grind =]
theorem delZ_conj (z : ℂ) : delZ (fun w ↦ starRingEnd ℂ w) z = 0 := by
  simpa using (delZBar_eq_delZ_comp_conj (fun w ↦ w) (starRingEnd ℂ z)).symm

@[simp, grind =]
theorem delZBar_conj (z : ℂ) : delZBar (fun w ↦ starRingEnd ℂ w) z = 1 := by
  rw [delZBar_eq_delZ_comp_conj]; simp

theorem delZ_neg (f : ℂ → ℂ) (z : ℂ) : delZ (fun w ↦ -f w) z = -delZ f z := by
  change delZ (-f) z = -delZ f z
  simp only [delZ_eq_fderiv, fderiv_neg, FunLike.coe_neg, Pi.neg_apply]
  ring

theorem delZBar_neg (f : ℂ → ℂ) (z : ℂ) : delZBar (fun w ↦ -f w) z = -delZBar f z := by
  change delZBar (-f) z = -delZBar f z
  simp only [delZBar_eq_fderiv, fderiv_neg, FunLike.coe_neg, Pi.neg_apply]
  ring

private lemma delZZ_neg (f : ℂ → ℂ) (z : ℂ) : delZZ (fun w ↦ -f w) z = -delZZ f z := by
  rw [delZZ_def, show (delZ fun w ↦ -f w) = fun w ↦ -delZ f w from funext (delZ_neg f),
    delZ_neg, ← delZZ_def]

theorem delZ_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    delZ (fun w ↦ c * f w) z = c * delZ f z := by
  change delZ (c • f) z = c * delZ f z
  simp only [delZ_eq_fderiv, fderiv_const_smul_field c, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem delZBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    delZBar (fun w ↦ c * f w) z = c * delZBar f z := by
  change TauCeti.conjWirtingerDeriv (c • f) z 1 = c * delZBar f z
  rw [TauCeti.conjWirtingerDeriv_const_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, delZBar_def]

theorem delZ_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f w + g w) z = delZ f z + delZ g z := by
  change TauCeti.wirtingerDeriv (f + g) z 1 = _
  rw [TauCeti.wirtingerDeriv_add hf hg]; rfl

theorem delZ_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f w - g w) z = delZ f z - delZ g z := by
  change TauCeti.wirtingerDeriv (f - g) z 1 = _
  rw [TauCeti.wirtingerDeriv_sub hf hg]; rfl

theorem delZBar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w + g w) z = delZBar f z + delZBar g z := by
  change TauCeti.conjWirtingerDeriv (f + g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_add hf hg]; rfl

theorem delZBar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w - g w) z = delZBar f z - delZBar g z := by
  change TauCeti.conjWirtingerDeriv (f - g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_sub hf hg]; rfl

theorem delZ_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f w * g w) z = f z * delZ g z + delZ f z * g z :=
  TauCeti.wirtingerDeriv_smul_apply hf hg 1

theorem delZBar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w * g w) z = f z * delZBar g z + g z * delZBar f z := by
  have h := DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_fun_mul hf hg) 1
  simpa only [delZBar_def, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

/-- For a complex-differentiable function $f$, the scalar Wirtinger derivative $\partial f /
\partial z$ coincides with the complex derivative $f'(z)$. -/
theorem delZ_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZ f z = deriv f z := by
  rw [delZ_def, hf.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- For a complex-differentiable function $f$, the scalar conjugate Wirtinger derivative
$\partial f / \partial \bar z$ vanishes. -/
theorem delZBar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZBar f z = 0 := by
  rw [delZBar_def, hf.conjWirtingerDeriv_eq_zero, FunLike.coe_zero, Pi.zero_apply]

private lemma differentiableAt_real_comp_conj {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    DifferentiableAt ℝ (fun w ↦ g (starRingEnd ℂ w)) z :=
  (hg.restrictScalars ℝ).comp z Complex.conjCLE.differentiableAt

/-- For any function $g$ complex-differentiable at $\bar z$, the antiholomorphic composition
$w \mapsto g(\bar w)$ lies in the kernel of $\partial / \partial z$ at $z$. -/
theorem delZ_comp_conj {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    delZ (fun w ↦ g (starRingEnd ℂ w)) z = 0 := by
  have h := delZBar_eq_delZ_comp_conj g (starRingEnd ℂ z)
  rw [Complex.conj_conj] at h
  exact h.symm.trans (delZBar_eq_zero_of_differentiableAt hg)

/-- For any function $g$ complex-differentiable at $\bar z$, the conjugate Wirtinger derivative of
$w \mapsto g(\bar w)$ at $z$ equals the complex derivative $g'(\bar z)$. -/
theorem delZBar_comp_conj {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    delZBar (fun w ↦ g (starRingEnd ℂ w)) z = deriv g (starRingEnd ℂ z) := by
  rw [delZBar_eq_delZ_comp_conj]
  have hinvol : (fun w ↦ g (starRingEnd ℂ (starRingEnd ℂ w))) = g := by ext w; simp
  rw [hinvol, delZ_eq_deriv hg]

/-- Product rule for a holomorphic factor $f(w)$ times an antiholomorphic factor $g(\bar w)$ under
$\partial / \partial z$: only the holomorphic factor is differentiated. -/
theorem delZ_mul_comp_conj {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    delZ (fun w ↦ f w * g (starRingEnd ℂ w)) z = deriv f z * g (starRingEnd ℂ z) := by
  rw [delZ_mul (hf.restrictScalars ℝ) (differentiableAt_real_comp_conj hg), delZ_comp_conj hg,
    delZ_eq_deriv hf, mul_zero, zero_add]

/-- Product rule for a holomorphic factor $f(w)$ times a real-differentiable factor $g(w)$ under
$\partial / \partial \bar z$: only $g$ is differentiated. -/
theorem delZBar_holo_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w * g w) z = f z * delZBar g z := by
  rw [delZBar_mul (hf.restrictScalars ℝ) hg, delZBar_eq_zero_of_differentiableAt hf, mul_zero,
    add_zero]

/-- Product rule for an antiholomorphic factor $f(\bar w)$ times a real-differentiable factor $g(w)$
under $\partial / \partial z$: only $g$ is differentiated. -/
theorem delZ_antiholo_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f (starRingEnd ℂ z))
    (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f (starRingEnd ℂ w) * g w) z = f (starRingEnd ℂ z) * delZ g z := by
  rw [delZ_mul (differentiableAt_real_comp_conj hf) hg, delZ_comp_conj hf, zero_mul, add_zero]

/-! ### Second-Order Real-to-Wirtinger Coordinate Identities -/

private lemma contDiffAt_delZ {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (delZ f) z := by
  have h (u : ℂ) : ContDiffAt ℝ m (fun w ↦ fderiv ℝ f w u) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  have heq : delZ f = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f w 1 - Complex.I • fderiv ℝ f w Complex.I) :=
    funext fun w ↦ by rw [delZ_eq_fderiv]; simp only [smul_eq_mul]; ring
  rw [heq]
  exact ((h 1).sub ((h Complex.I).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

private lemma contDiffAt_delZBar {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (delZBar f) z :=
  hf.conjWirtingerDeriv_apply hmn 1

private lemma hasFDerivAt_fderiv_apply {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (u : ℂ) :
    HasFDerivAt (fun w ↦ fderiv ℝ f w u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).congr_fderiv (by ext; simp)

private lemma fderiv_fderiv_apply_eq {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (u v : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w u) z v = fderiv ℝ (fderiv ℝ f) z v u := by
  rw [(hasFDerivAt_fderiv_apply hf u).fderiv, ContinuousLinearMap.flip_apply]

private lemma hasFDerivAt_delZ {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (delZ f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
        Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I)) z := by
  refine (((hasFDerivAt_fderiv_apply hf 1).sub
    ((hasFDerivAt_fderiv_apply hf Complex.I).const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  change delZ f w = (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I)
  rw [delZ_eq_fderiv]; ring

private lemma hasFDerivAt_delZBar {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (delZBar f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
        Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I)) z := by
  refine (((hasFDerivAt_fderiv_apply hf 1).add
    ((hasFDerivAt_fderiv_apply hf Complex.I).const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  change delZBar f w = (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I)
  rw [delZBar_eq_fderiv]; ring

private lemma delZZ_eq_snd_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    delZZ f z =
      (fderiv ℝ (fderiv ℝ f) z 1 1 - fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I -
        2 * Complex.I * fderiv ℝ (fderiv ℝ f) z Complex.I 1) / 4 := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [delZZ_def, delZ_eq_fderiv, (hasFDerivAt_delZ hf).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.flip_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, hsymm 1 Complex.I]
  ring_nf; rw [Complex.I_sq]; ring

private lemma delZBarZBar_eq_snd_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    delZBarZBar f z =
      (fderiv ℝ (fderiv ℝ f) z 1 1 - fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I +
        2 * Complex.I * fderiv ℝ (fderiv ℝ f) z Complex.I 1) / 4 := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [delZBarZBar_def, delZBar_eq_fderiv, (hasFDerivAt_delZBar hf).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.flip_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hsymm 1 Complex.I]
  ring_nf; rw [Complex.I_sq]; ring

/-- For a $C^2$ map $f : \mathbb{C} \to \mathbb{C}$, the difference of pure second real partial
derivatives $f_{,11} - f_{,22}$ equals $2 (\partial_z^2 f + \partial_{\bar z}^2 f)$. -/
theorem fderiv_one_one_sub_I_I_eq_two_delZZ_add_delZBarZBar {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 -
        fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I =
      2 * (delZZ f z + delZBarZBar f z) := by
  rw [fderiv_fderiv_apply_eq hf 1 1, fderiv_fderiv_apply_eq hf Complex.I Complex.I,
    delZZ_eq_snd_fderiv hf, delZBarZBar_eq_snd_fderiv hf]
  ring

/-- For a $C^2$ map $f : \mathbb{C} \to \mathbb{C}$, the mixed second real partial derivative
$f_{,12}$ equals $i (\partial_z^2 f - \partial_{\bar z}^2 f)$. -/
theorem fderiv_one_I_eq_I_mul_delZZ_sub_delZBarZBar {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I =
      Complex.I * (delZZ f z - delZBarZBar f z) := by
  rw [fderiv_fderiv_apply_eq hf 1 Complex.I, delZZ_eq_snd_fderiv hf,
    delZBarZBar_eq_snd_fderiv hf]
  ring_nf; rw [Complex.I_sq]; ring

/-- Mixed first-order Wirtinger commutativity: for a $C^2$ map $f : \mathbb{C} \to \mathbb{C}$,
$\partial_z (\partial_{\bar z} f)(z) = \partial_{\bar z} (\partial_z f)(z)$, and both equal one
quarter of the Cartesian Laplacian $f_{,11} + f_{,22}$. -/
theorem delZ_delZBar_comm {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    delZ (delZBar f) z = delZBar (delZ f) z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [delZ_eq_fderiv, delZBar_eq_fderiv, (hasFDerivAt_delZBar hf).fderiv,
    (hasFDerivAt_delZ hf).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, ContinuousLinearMap.flip_apply,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hsymm 1 Complex.I]
  ring

/-! ### 2. Complex Strain Components and Reduction of the Airy PDE -/

/-- Complex-variable strain component $e_{11}(z, \bar z) = 0$. -/
def complexStrain₁₁ (_ : ℂ) : ℂ := 0

/-- Complex-variable strain component $e_{22}(z, \bar z) = i (\bar z - z) / (\bar z + z)$. -/
noncomputable def complexStrain₂₂ (z : ℂ) : ℂ :=
  Complex.I * (starRingEnd ℂ z - z) / (starRingEnd ℂ z + z)

/-- Complex-variable shear strain component
$e_{12}(z, \bar z) = (z^2 + \bar z^2) / (2 (z + \bar z)^2)$. -/
noncomputable def complexStrain₁₂ (z : ℂ) : ℂ :=
  (z ^ 2 + (starRingEnd ℂ z) ^ 2) / (2 * (z + starRingEnd ℂ z) ^ 2)

/-- Complex-variable strain ratio
$\Lambda(z, \bar z) = 2 i (z^2 - \bar z^2) / (z^2 + \bar z^2)$. -/
noncomputable def complexLambda (z : ℂ) : ℂ :=
  2 * Complex.I * (z ^ 2 - (starRingEnd ℂ z) ^ 2) / (z ^ 2 + (starRingEnd ℂ z) ^ 2)

theorem complexStrain₁₁_def (z : ℂ) : complexStrain₁₁ z = 0 := by rfl

theorem complexStrain₂₂_def (z : ℂ) :
    complexStrain₂₂ z = Complex.I * (starRingEnd ℂ z - z) / (starRingEnd ℂ z + z) := by rfl

theorem complexStrain₁₂_def (z : ℂ) :
    complexStrain₁₂ z = (z ^ 2 + (starRingEnd ℂ z) ^ 2) / (2 * (z + starRingEnd ℂ z) ^ 2) := by rfl

theorem complexLambda_def (z : ℂ) :
    complexLambda z =
      2 * Complex.I * (z ^ 2 - (starRingEnd ℂ z) ^ 2) / (z ^ 2 + (starRingEnd ℂ z) ^ 2) := by rfl

private lemma add_conj_ne_zero_iff {z : ℂ} : z + starRingEnd ℂ z ≠ 0 ↔ z.re ≠ 0 := by
  rw [Complex.add_conj]; norm_cast; simp

private lemma sq_add_conj_sq_eq_two_mul_re_sq_sub_im_sq (z : ℂ) :
    z ^ 2 + (starRingEnd ℂ z) ^ 2 = ((2 * (z.re ^ 2 - z.im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [sq] <;> ring

private lemma sq_add_conj_sq_ne_zero_iff {z : ℂ} :
    z ^ 2 + (starRingEnd ℂ z) ^ 2 ≠ 0 ↔ z.re ^ 2 ≠ z.im ^ 2 := by
  rw [sq_add_conj_sq_eq_two_mul_re_sq_sub_im_sq, ne_eq, Complex.ofReal_eq_zero,
    mul_eq_zero, sub_eq_zero]
  simp

@[simp, grind =]
theorem complexStrain₁₁_eq_zero (z : ℂ) : complexStrain₁₁ z = ((0 : ℝ) : ℂ) := by
  simp [complexStrain₁₁_def]

/-- Cartesian coordinate identity $e_{22}(z, \bar z) = \mathrm{Im}\, z / \mathrm{Re}\, z$ away from
the imaginary axis $\mathrm{Re}\, z = 0$. -/
theorem complexStrain₂₂_eq_im_div_re {z : ℂ} (hz : z.re ≠ 0) :
    complexStrain₂₂ z = ((z.im / z.re : ℝ) : ℂ) := by
  have hnum : Complex.I * (starRingEnd ℂ z - z) = ((2 * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hden : starRingEnd ℂ z + z = ((2 * z.re : ℝ) : ℂ) := by
    rw [add_comm, Complex.add_conj]
  rw [complexStrain₂₂_def, hnum, hden, ← Complex.ofReal_div]
  congr 1; field_simp [hz]

/-- Cartesian coordinate identity $e_{12}(z, \bar z) = ((\mathrm{Re}\, z)^2 - (\mathrm{Im}\, z)^2) /
(4 (\mathrm{Re}\, z)^2)$ away from the imaginary axis $\mathrm{Re}\, z = 0$. -/
theorem complexStrain₁₂_eq_re_sq_sub_im_sq_div {z : ℂ} (hz : z.re ≠ 0) :
    complexStrain₁₂ z = (((z.re ^ 2 - z.im ^ 2) / (4 * z.re ^ 2) : ℝ) : ℂ) := by
  have hden : 2 * (z + starRingEnd ℂ z) ^ 2 = ((8 * z.re ^ 2 : ℝ) : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  rw [complexStrain₁₂_def, sq_add_conj_sq_eq_two_mul_re_sq_sub_im_sq, hden, ← Complex.ofReal_div]
  congr 1; field_simp [hz]; ring

/-- Away from $\mathrm{Re}\, z = 0$ and $(\mathrm{Re}\, z)^2 = (\mathrm{Im}\, z)^2$, the strain
ratio $(e_{11} - e_{22}) / e_{12}$ agrees with $\Lambda(z, \bar z) =
2 i (z^2 - \bar z^2) / (z^2 + \bar z^2)$. -/
theorem complexStrain_ratio_eq_complexLambda {z : ℂ} (hz : z.re ≠ 0)
    (hsq : z ^ 2 + (starRingEnd ℂ z) ^ 2 ≠ 0) :
    (complexStrain₁₁ z - complexStrain₂₂ z) / complexStrain₁₂ z = complexLambda z := by
  have hadd : z + starRingEnd ℂ z ≠ 0 := add_conj_ne_zero_iff.mpr hz
  have hadd' : starRingEnd ℂ z + z ≠ 0 := by rwa [add_comm]
  rw [complexStrain₁₁_def, complexStrain₂₂_def, complexStrain₁₂_def, complexLambda_def]
  field_simp [hadd, hadd', hsq]; ring

/-- Cartesian coordinate expression $\Lambda(z, \bar z) = -4 (\mathrm{Re}\, z)(\mathrm{Im}\, z) /
((\mathrm{Re}\, z)^2 - (\mathrm{Im}\, z)^2)$ when $z^2 + \bar z^2 \ne 0$. -/
theorem complexLambda_eq_neg_four_re_mul_im_div {z : ℂ}
    (hsq : z ^ 2 + (starRingEnd ℂ z) ^ 2 ≠ 0) :
    complexLambda z = (((-4 * z.re * z.im) / (z.re ^ 2 - z.im ^ 2) : ℝ) : ℂ) := by
  have hre : z.re ^ 2 - z.im ^ 2 ≠ 0 := sub_ne_zero.mpr (sq_add_conj_sq_ne_zero_iff.mp hsq)
  have hnum : 2 * Complex.I * (z ^ 2 - (starRingEnd ℂ z) ^ 2) = ((-8 * z.re * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq]; ring
  rw [complexLambda_def, hnum, sq_add_conj_sq_eq_two_mul_re_sq_sub_im_sq, ← Complex.ofReal_div]
  congr 1; field_simp [hre]; ring

/-- Exact Wirtinger factorization of the plane Airy differential operator: for any $C^2$ function
$\chi : \mathbb{C} \to \mathbb{C}$ at $z$ with $z^2 + \bar z^2 \ne 0$,
$(\chi_{,11} - \chi_{,22}) - \Lambda(z, \bar z) \chi_{,12} =
\frac{4}{z^2 + \bar z^2} (z^2 \partial_z^2 \chi + \bar z^2 \partial_{\bar z}^2 \chi)$. -/
theorem airy_pde_eq_four_div_mul_wirtinger {χ : ℂ → ℂ} {z : ℂ}
    (hχ : ContDiffAt ℝ 2 χ z) (hsq : z ^ 2 + (starRingEnd ℂ z) ^ 2 ≠ 0) :
    (fderiv ℝ (fun w ↦ fderiv ℝ χ w 1) z 1 -
        fderiv ℝ (fun w ↦ fderiv ℝ χ w Complex.I) z Complex.I) -
      complexLambda z * fderiv ℝ (fun w ↦ fderiv ℝ χ w 1) z Complex.I =
      4 / (z ^ 2 + (starRingEnd ℂ z) ^ 2) *
        (z ^ 2 * delZZ χ z + (starRingEnd ℂ z) ^ 2 * delZBarZBar χ z) := by
  rw [fderiv_one_one_sub_I_I_eq_two_delZZ_add_delZBarZBar hχ,
    fderiv_one_I_eq_I_mul_delZZ_sub_delZBarZBar hχ, complexLambda_def]
  field_simp [hsq]; ring_nf; rw [Complex.I_sq]; ring

/-- Away from the characteristic lines $z^2 + \bar z^2 = 0$, a $C^2$ function $\chi : \mathbb{C}
\to \mathbb{C}$ satisfies the Cartesian Airy equation
$\chi_{,11} - \chi_{,22} - \Lambda(z, \bar z) \chi_{,12} = 0$ at $z$ if and only if it satisfies
$z^2 \partial_z^2 \chi(z) + \bar z^2 \partial_{\bar z}^2 \chi(z) = 0$. -/
theorem airy_pde_eq_zero_iff {χ : ℂ → ℂ} {z : ℂ}
    (hχ : ContDiffAt ℝ 2 χ z) (hsq : z ^ 2 + (starRingEnd ℂ z) ^ 2 ≠ 0) :
    (fderiv ℝ (fun w ↦ fderiv ℝ χ w 1) z 1 -
        fderiv ℝ (fun w ↦ fderiv ℝ χ w Complex.I) z Complex.I) -
      complexLambda z * fderiv ℝ (fun w ↦ fderiv ℝ χ w 1) z Complex.I = 0 ↔
      z ^ 2 * delZZ χ z + (starRingEnd ℂ z) ^ 2 * delZBarZBar χ z = 0 := by
  rw [airy_pde_eq_four_div_mul_wirtinger hχ hsq, mul_eq_zero]
  exact or_iff_right (div_ne_zero (by norm_num) hsq)

/-! ### 3. Elementary Integration of the Complex Airy Equation -/

/-- The affine radial source $J(z, \bar z) = z \bar z + k$ of the split complex Airy system. -/
noncomputable def airySourceJ (k : ℝ) (z : ℂ) : ℂ :=
  z * starRingEnd ℂ z + k

/-- The general linear-in-$z$ source $J(z, \bar z) = z g(\bar z) + f(\bar z)$ satisfying
$\partial_z^2 J = 0$ when $g$ and $f$ are holomorphic in $\bar z$. -/
noncomputable def generalLinearJ (g f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * g (starRingEnd ℂ z) + f (starRingEnd ℂ z)

/-- The explicit double-integration primitive
$\chi(z, \bar z) = -J(z) \log z + 2 (\partial_z J)(z) (z \log z - z) + z G(\bar z) + F(\bar z)$
for $z^2 \partial_z^2 \chi = J$ when $\partial_z^2 J = 0$. -/
noncomputable def appendixAPrimitive (J G F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -J z * Complex.log z + 2 * delZ J z * (z * Complex.log z - z) +
    z * G (starRingEnd ℂ z) + F (starRingEnd ℂ z)

/-- The complex Airy stress solution $\chi(z, \bar z) = (z \bar z - k) \log(z / \bar z)$. -/
noncomputable def complexAiryChi (k : ℝ) (z : ℂ) : ℂ :=
  (z * starRingEnd ℂ z - k) * Complex.log (z / starRingEnd ℂ z)

theorem airySourceJ_def (k : ℝ) (z : ℂ) : airySourceJ k z = z * starRingEnd ℂ z + k := by rfl

theorem generalLinearJ_def (g f : ℂ → ℂ) (z : ℂ) :
    generalLinearJ g f z = z * g (starRingEnd ℂ z) + f (starRingEnd ℂ z) := by rfl

theorem appendixAPrimitive_def (J G F : ℂ → ℂ) (z : ℂ) :
    appendixAPrimitive J G F z =
      -J z * Complex.log z + 2 * delZ J z * (z * Complex.log z - z) +
        z * G (starRingEnd ℂ z) + F (starRingEnd ℂ z) := by rfl

theorem complexAiryChi_def (k : ℝ) (z : ℂ) :
    complexAiryChi k z = (z * starRingEnd ℂ z - k) * Complex.log (z / starRingEnd ℂ z) := by rfl

@[simp, grind =]
theorem airySourceJ_conj (k : ℝ) (z : ℂ) :
    airySourceJ k (starRingEnd ℂ z) = airySourceJ k z := by
  simp [airySourceJ_def, mul_comm]

theorem airySourceJ_eq_generalLinearJ (k : ℝ) :
    airySourceJ k = generalLinearJ (fun w ↦ w) (fun _ ↦ (k : ℂ)) := by
  ext z; simp [airySourceJ_def, generalLinearJ_def]

@[simp, grind =]
theorem delZ_airySourceJ (k : ℝ) (z : ℂ) :
    delZ (airySourceJ k) z = starRingEnd ℂ z := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ w * starRingEnd ℂ w) z :=
    differentiableAt_fun_id.fun_mul Complex.conjCLE.differentiableAt
  change delZ (fun w ↦ w * starRingEnd ℂ w + (k : ℂ)) z = starRingEnd ℂ z
  rw [delZ_add h1 (differentiableAt_const _),
    delZ_mul_comp_conj differentiableAt_fun_id differentiableAt_fun_id]
  simp

/-- The source $J(z, \bar z) = z \bar z + k$ satisfies $\partial_z^2 J = 0$ everywhere on
$\mathbb{C}$. -/
@[simp, grind =]
theorem delZZ_airySourceJ (k : ℝ) (z : ℂ) :
    delZZ (airySourceJ k) z = 0 := by
  rw [delZZ_def, show delZ (airySourceJ k) = fun w ↦ starRingEnd ℂ w from
    funext (delZ_airySourceJ k), delZ_conj]

/-- The source $J(z, \bar z) = z \bar z + k$ satisfies $\partial_{\bar z}^2 J = 0$ everywhere on
$\mathbb{C}$. -/
@[simp, grind =]
theorem delZBarZBar_airySourceJ (k : ℝ) (z : ℂ) :
    delZBarZBar (airySourceJ k) z = 0 := by
  rw [delZBarZBar_eq_delZZ_comp_conj,
    show (fun w ↦ airySourceJ k (starRingEnd ℂ w)) = airySourceJ k from funext (airySourceJ_conj k),
    delZZ_airySourceJ]

/-- For functions $g, f : \mathbb{C} \to \mathbb{C}$ complex-differentiable at $\bar z$, the
first Wirtinger derivative of $J(z, \bar z) = z g(\bar z) + f(\bar z)$ is $g(\bar z)$. -/
theorem delZ_generalLinearJ {g f : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (starRingEnd ℂ z))
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ z)) :
    delZ (generalLinearJ g f) z = g (starRingEnd ℂ z) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ w * g (starRingEnd ℂ w)) z :=
    differentiableAt_fun_id.fun_mul (differentiableAt_real_comp_conj hg)
  change delZ (fun w ↦ w * g (starRingEnd ℂ w) + f (starRingEnd ℂ w)) z = g (starRingEnd ℂ z)
  rw [delZ_add h1 (differentiableAt_real_comp_conj hf),
    delZ_mul_comp_conj differentiableAt_fun_id hg, delZ_comp_conj hf]
  simp

/-- For functions $g, f : \mathbb{C} \to \mathbb{C}$ holomorphic at $\bar z$, the general
linear-in-$z$ source $J(z, \bar z) = z g(\bar z) + f(\bar z)$ satisfies $\partial_z^2 J(z) = 0$. -/
theorem delZZ_generalLinearJ {g f : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g (starRingEnd ℂ z))
    (hf : AnalyticAt ℂ f (starRingEnd ℂ z)) :
    delZZ (generalLinearJ g f) z = 0 := by
  have hgev := Complex.conjCLE.continuousAt.eventually
    (analyticAt_iff_eventually_differentiableAt.mp hg)
  have hfev := Complex.conjCLE.continuousAt.eventually
    (analyticAt_iff_eventually_differentiableAt.mp hf)
  have heq : delZ (generalLinearJ g f) =ᶠ[𝓝 z] fun w ↦ g (starRingEnd ℂ w) :=
    (hgev.and hfev).mono fun _ ⟨hgw, hfw⟩ ↦ delZ_generalLinearJ hgw hfw
  rw [delZZ_def, eventuallyEq_delZ heq]
  exact delZ_comp_conj hg.differentiableAt

/-- Simplified form of the double-integration primitive upon substituting
$J(z, \bar z) = z g(\bar z) + f(\bar z)$. -/
theorem appendixAPrimitive_generalLinearJ {g f G F : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (starRingEnd ℂ z))
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ z)) :
    appendixAPrimitive (generalLinearJ g f) G F z =
      (z * Complex.log z - 2 * z) * g (starRingEnd ℂ z) -
        Complex.log z * f (starRingEnd ℂ z) +
        z * G (starRingEnd ℂ z) + F (starRingEnd ℂ z) := by
  rw [appendixAPrimitive_def, delZ_generalLinearJ hg hf, generalLinearJ_def]; ring

/-- First Wirtinger derivative of the primitive on the right half-plane $\{0 < \mathrm{Re}\, z\}$:
$\partial_z \chi(z) = (\log z - 1) g(\bar z) - z^{-1} f(\bar z) + G(\bar z)$. -/
theorem delZ_appendixAPrimitive_generalLinearJ {g f G F : ℂ → ℂ} {z : ℂ}
    (hz : 0 < z.re)
    (hg : AnalyticAt ℂ g (starRingEnd ℂ z))
    (hf : AnalyticAt ℂ f (starRingEnd ℂ z))
    (hG : DifferentiableAt ℂ G (starRingEnd ℂ z))
    (hF : DifferentiableAt ℂ F (starRingEnd ℂ z)) :
    delZ (appendixAPrimitive (generalLinearJ g f) G F) z =
      (Complex.log z - 1) * g (starRingEnd ℂ z) - z⁻¹ * f (starRingEnd ℂ z) +
        G (starRingEnd ℂ z) := by
  have hgev := Complex.conjCLE.continuousAt.eventually
    (analyticAt_iff_eventually_differentiableAt.mp hg)
  have hfev := Complex.conjCLE.continuousAt.eventually
    (analyticAt_iff_eventually_differentiableAt.mp hf)
  have heq : appendixAPrimitive (generalLinearJ g f) G F =ᶠ[𝓝 z] fun w ↦
      (w * Complex.log w - 2 * w) * g (starRingEnd ℂ w) -
        Complex.log w * f (starRingEnd ℂ w) +
        w * G (starRingEnd ℂ w) + F (starRingEnd ℂ w) :=
    (hgev.and hfev).mono fun _ ⟨hgw, hfw⟩ ↦ appendixAPrimitive_generalLinearJ hgw hfw
  rw [eventuallyEq_delZ heq]
  have hslit : z ∈ Complex.slitPlane := Or.inl hz
  have hz₀ : z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_wlog : HasDerivAt (fun w : ℂ ↦ w * Complex.log w - 2 * w) (Complex.log z - 1) z := by
    have hraw : HasDerivAt (fun w : ℂ ↦ w * Complex.log w - 2 * w)
        (1 * Complex.log z + z * z⁻¹ - 2 * 1) z :=
      ((hasDerivAt_id' z).mul (Complex.hasDerivAt_log hslit)).sub
        ((hasDerivAt_id' z).const_mul (2 : ℂ))
    exact hraw.congr_deriv (by field_simp [hz₀]; ring)
  have hd_log : DifferentiableAt ℂ Complex.log z := Complex.differentiableAt_log hslit
  have hr1 := (hd_wlog.differentiableAt.restrictScalars ℝ).fun_mul
    (differentiableAt_real_comp_conj hg.differentiableAt)
  have hr2 := (hd_log.restrictScalars ℝ).fun_mul
    (differentiableAt_real_comp_conj hf.differentiableAt)
  have hr3 := differentiableAt_fun_id.fun_mul (differentiableAt_real_comp_conj hG)
  have hr4 := differentiableAt_real_comp_conj hF
  rw [delZ_add ((hr1.fun_sub hr2).fun_add hr3) hr4, delZ_add (hr1.fun_sub hr2) hr3,
    delZ_sub hr1 hr2, delZ_mul_comp_conj hd_wlog.differentiableAt hg.differentiableAt,
    hd_wlog.deriv, delZ_mul_comp_conj hd_log hf.differentiableAt, Complex.deriv_log hslit,
    delZ_mul_comp_conj differentiableAt_fun_id hG, deriv_id'', delZ_comp_conj hF]
  ring

/-- Verification of the general primitive formula on the right half-plane: for $g, f, G, F$
holomorphic at $\bar z$ and $0 < \mathrm{Re}\, z$, the function
`appendixAPrimitive (generalLinearJ g f) G F` satisfies
$z^2 \partial_z^2 \chi(z) = z g(\bar z) + f(\bar z)$. -/
theorem mul_sq_delZZ_appendixAPrimitive_generalLinearJ {g f G F : ℂ → ℂ} {z : ℂ}
    (hz : 0 < z.re)
    (hg : AnalyticAt ℂ g (starRingEnd ℂ z))
    (hf : AnalyticAt ℂ f (starRingEnd ℂ z))
    (hG : AnalyticAt ℂ G (starRingEnd ℂ z))
    (hF : AnalyticAt ℂ F (starRingEnd ℂ z)) :
    z ^ 2 * delZZ (appendixAPrimitive (generalLinearJ g f) G F) z =
      generalLinearJ g f z := by
  have hre_ev : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hgev := Complex.conjCLE.continuousAt.eventually hg.eventually_analyticAt
  have hfev := Complex.conjCLE.continuousAt.eventually hf.eventually_analyticAt
  have hGev := Complex.conjCLE.continuousAt.eventually
    (analyticAt_iff_eventually_differentiableAt.mp hG)
  have hFev := Complex.conjCLE.continuousAt.eventually
    (analyticAt_iff_eventually_differentiableAt.mp hF)
  have heq : delZ (appendixAPrimitive (generalLinearJ g f) G F) =ᶠ[𝓝 z] fun w ↦
      (Complex.log w - 1) * g (starRingEnd ℂ w) - w⁻¹ * f (starRingEnd ℂ w) +
        G (starRingEnd ℂ w) := by
    filter_upwards [hre_ev, hgev, hfev, hGev, hFev] with w hw hgw hfw hGw hFw
    exact delZ_appendixAPrimitive_generalLinearJ hw hgw hfw hGw hFw
  rw [delZZ_def, eventuallyEq_delZ heq]
  have hslit : z ∈ Complex.slitPlane := Or.inl hz
  have hz₀ : z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.log w - 1) z⁻¹ z :=
    (Complex.hasDerivAt_log hslit).sub_const 1
  have hd2 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz₀
  have hr1 := (hd1.differentiableAt.restrictScalars ℝ).fun_mul
    (differentiableAt_real_comp_conj hg.differentiableAt)
  have hr2 := (hd2.differentiableAt.restrictScalars ℝ).fun_mul
    (differentiableAt_real_comp_conj hf.differentiableAt)
  have hr3 := differentiableAt_real_comp_conj hG.differentiableAt
  rw [delZ_add (hr1.fun_sub hr2) hr3, delZ_sub hr1 hr2,
    delZ_mul_comp_conj hd1.differentiableAt hg.differentiableAt, hd1.deriv,
    delZ_mul_comp_conj hd2.differentiableAt hf.differentiableAt, hd2.deriv,
    delZ_comp_conj hG.differentiableAt, generalLinearJ_def]
  field_simp [hz₀]; ring

private lemma log_div_conj_eq_sub_log {z : ℂ} (hz : 0 < z.re) :
    Complex.log (z / starRingEnd ℂ z) =
      Complex.log z - Complex.log (starRingEnd ℂ z) := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hcz₀ : starRingEnd ℂ z ≠ 0 := conj_ne_zero_of_ne hz₀
  have harg_bounds := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have harg_ne_pi : Complex.arg z ≠ Real.pi := by linarith [Real.pi_pos]
  have harg_conj : Complex.arg (starRingEnd ℂ z) = -Complex.arg z := by
    rw [Complex.arg_conj, ite_eq_right harg_ne_pi]
  have harg_conj_ne_pi : Complex.arg (starRingEnd ℂ z) ≠ Real.pi := by
    rw [harg_conj]; linarith [Real.pi_pos]
  have harg_inv : Complex.arg (starRingEnd ℂ z)⁻¹ = Complex.arg z := by
    rw [Complex.arg_inv, ite_eq_right harg_conj_ne_pi, harg_conj, neg_neg]
  have hmem : Complex.arg z + Complex.arg (starRingEnd ℂ z)⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_inv]; exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, Complex.log_mul hz₀ (inv_ne_zero hcz₀) hmem,
    Complex.log_inv (starRingEnd ℂ z) harg_conj_ne_pi, sub_eq_add_neg]

/-- On the right half-plane $\{0 < \mathrm{Re}\, z\}$, $\log(z / \bar z) = \log z - \log \bar z$,
so `complexAiryChi` expands as $(z \bar z - k) (\log z - \log \bar z)$. -/
theorem complexAiryChi_eq_sub_log (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    complexAiryChi k z =
      (z * starRingEnd ℂ z - k) * (Complex.log z - Complex.log (starRingEnd ℂ z)) := by
  rw [complexAiryChi_def, log_div_conj_eq_sub_log hz]

/-- Specialization of the general integration primitive to $g(w) = w$, $f(w) = k$,
$G(w) = 2 w - w \log w$, and $F(w) = k \log w$ yields `complexAiryChi k z` on
$\{0 < \mathrm{Re}\, z\}$. -/
theorem appendixAPrimitive_eq_complexAiryChi (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    appendixAPrimitive (airySourceJ k) (fun w ↦ 2 * w - w * Complex.log w)
        (fun w ↦ (k : ℂ) * Complex.log w) z =
      complexAiryChi k z := by
  rw [airySourceJ_eq_generalLinearJ,
    appendixAPrimitive_generalLinearJ differentiableAt_fun_id (differentiableAt_const _),
    complexAiryChi_eq_sub_log k hz]
  ring

/-- Polar representation of the complex Airy solution on $\{0 < \mathrm{Re}\, z\}$:
$\chi(z, \bar z) = (\|z\|^2 - k) (2 i \arg z)$. -/
theorem complexAiryChi_eq_two_I_arg (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    complexAiryChi k z = (‖z‖ ^ 2 - k) * (2 * Complex.I * Complex.arg z) := by
  have harg_ne_pi : Complex.arg z ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Or.inl hz)
  have hlog_sub : Complex.log z - Complex.log (starRingEnd ℂ z) =
      2 * Complex.I * Complex.arg z := by
    rw [Complex.log_conj z harg_ne_pi, Complex.log]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hmul : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [complexAiryChi_eq_sub_log k hz, hlog_sub, hmul]

/-- On the right half-plane $\{0 < \mathrm{Re}\, z\}$, `complexAiryChi k z` is purely imaginary. -/
@[simp, grind =]
theorem complexAiryChi_re_eq_zero (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (complexAiryChi k z).re = 0 := by
  have heq : complexAiryChi k z = (((2 * (‖z‖ ^ 2 - k) * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    rw [complexAiryChi_eq_two_I_arg k hz]; push_cast; ring
  rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- Imaginary part of `complexAiryChi k z` on $\{0 < \mathrm{Re}\, z\}$:
$\mathrm{Im}\, \chi(z, \bar z) = 2 (\|z\|^2 - k) \arg z$. -/
@[simp, grind =]
theorem complexAiryChi_im_eq (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (complexAiryChi k z).im = 2 * (‖z‖ ^ 2 - k) * Complex.arg z := by
  have heq : complexAiryChi k z = (((2 * (‖z‖ ^ 2 - k) * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    rw [complexAiryChi_eq_two_I_arg k hz]; push_cast; ring
  rw [heq, Complex.mul_I_im, Complex.ofReal_re]

/-- Smoothness of `complexAiryChi k` on the open right half-plane $\{0 < \mathrm{Re}\, z\}$. -/
theorem contDiffOn_complexAiryChi (k : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (complexAiryChi k) {z : ℂ | 0 < z.re} := by
  refine ContDiffOn.congr (f := fun z : ℂ ↦
      (z * starRingEnd ℂ z - k) * (Complex.log z - Complex.log (starRingEnd ℂ z))) ?_
    fun z hz ↦ complexAiryChi_eq_sub_log k hz
  intro z hz
  have hlog1 : ContDiffAt ℝ n Complex.log z :=
    (Complex.contDiffAt_log (Or.inl hz) (n := n)).restrict_scalars ℝ
  have hlog2 : ContDiffAt ℝ n (fun w ↦ Complex.log (starRingEnd ℂ w)) z :=
    ((Complex.contDiffAt_log (Or.inl (by simpa using hz)) (n := n)).restrict_scalars ℝ).comp z
      Complex.conjCLE.contDiff.contDiffAt
  have hpoly : ContDiffAt ℝ n (fun w : ℂ ↦ w * starRingEnd ℂ w - (k : ℂ)) z :=
    (contDiffAt_id.mul Complex.conjCLE.contDiff.contDiffAt).sub contDiffAt_const
  exact (hpoly.mul (hlog1.sub hlog2)).contDiffWithinAt

/-- Left half of the split complex Airy equation on $\{0 < \mathrm{Re}\, z\}$:
$z^2 \partial_z^2 \chi(z) = z \bar z + k$. -/
theorem mul_sq_delZZ_complexAiryChi (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * delZZ (complexAiryChi k) z = airySourceJ k z := by
  have hre_ev : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have heq : complexAiryChi k =ᶠ[𝓝 z]
      appendixAPrimitive (airySourceJ k) (fun w ↦ 2 * w - w * Complex.log w)
        (fun w ↦ (k : ℂ) * Complex.log w) :=
    hre_ev.mono fun _ hw ↦ (appendixAPrimitive_eq_complexAiryChi k hw).symm
  have halog : AnalyticAt ℂ Complex.log (starRingEnd ℂ z) :=
    analyticAt_clog (Or.inl (by simpa using hz))
  have haG : AnalyticAt ℂ (fun w ↦ 2 * w - w * Complex.log w) (starRingEnd ℂ z) :=
    (analyticAt_const.mul analyticAt_id).sub (analyticAt_id.mul halog)
  rw [eventuallyEq_delZZ heq, airySourceJ_eq_generalLinearJ]
  exact mul_sq_delZZ_appendixAPrimitive_generalLinearJ hz analyticAt_id analyticAt_const haG
    (analyticAt_const.mul halog)

/-- Right half of the split complex Airy equation on $\{0 < \mathrm{Re}\, z\}$:
$-\bar z^2 \partial_{\bar z}^2 \chi(z) = z \bar z + k$. -/
theorem neg_conj_sq_delZBarZBar_complexAiryChi (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    -(starRingEnd ℂ z) ^ 2 * delZBarZBar (complexAiryChi k) z = airySourceJ k z := by
  have hcz : 0 < (starRingEnd ℂ z).re := by simpa using hz
  have hre_ev : ∀ᶠ w : ℂ in 𝓝 (starRingEnd ℂ z), 0 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hcz
  have heq : (fun w ↦ complexAiryChi k (starRingEnd ℂ w)) =ᶠ[𝓝 (starRingEnd ℂ z)]
      fun w ↦ -complexAiryChi k w := by
    filter_upwards [hre_ev] with w hw
    rw [complexAiryChi_eq_sub_log k (by simpa using hw), complexAiryChi_eq_sub_log k hw]
    simp only [Complex.conj_conj]; ring
  rw [delZBarZBar_eq_delZZ_comp_conj, eventuallyEq_delZZ heq, delZZ_neg, neg_mul_neg,
    mul_sq_delZZ_complexAiryChi k hcz, airySourceJ_conj]

/-- On the right half-plane $\{0 < \mathrm{Re}\, z\}$, `complexAiryChi k` satisfies the complex Airy
equation $z^2 \partial_z^2 \chi(z) + \bar z^2 \partial_{\bar z}^2 \chi(z) = 0$. -/
theorem complexAiryChi_wirtinger_pde (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * delZZ (complexAiryChi k) z +
      (starRingEnd ℂ z) ^ 2 * delZBarZBar (complexAiryChi k) z = 0 := by
  linear_combination mul_sq_delZZ_complexAiryChi k hz - neg_conj_sq_delZBarZBar_complexAiryChi k hz

/-! ### 4. Generalized Radial Sources $J_m$ and Schwarz Compatibility -/

/-- The generalized radial polynomial source
$J_m(z, \bar z) = \sum_{j=1}^m \frac{(z \bar z)^j}{j!} + k$. -/
noncomputable def generalizedSourceJ (m : ℕ) (k : ℝ) (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.Icc 1 m, (z * starRingEnd ℂ z) ^ j / (j.factorial : ℂ)) + k

/-- Explicit smooth solution on $\{0 < \mathrm{Re}\, z\}$ to the single-sided equation
$z^2 \partial_z^2 \chi = J_m(z, \bar z)$ for every $m \ge 1$. -/
noncomputable def singleSidedAiryChi (m : ℕ) (k : ℝ) (z : ℂ) : ℂ :=
  complexAiryChi k z +
    ∑ j ∈ Finset.Icc 2 m,
      (z * starRingEnd ℂ z) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))

theorem generalizedSourceJ_def (m : ℕ) (k : ℝ) (z : ℂ) :
    generalizedSourceJ m k z =
      (∑ j ∈ Finset.Icc 1 m, (z * starRingEnd ℂ z) ^ j / (j.factorial : ℂ)) + k := by rfl

theorem singleSidedAiryChi_def (m : ℕ) (k : ℝ) (z : ℂ) :
    singleSidedAiryChi m k z =
      complexAiryChi k z +
        ∑ j ∈ Finset.Icc 2 m,
          (z * starRingEnd ℂ z) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ)) := by rfl

/-- At $m = 1$, the generalized source $J_1(z, \bar z)$ equals $J(z, \bar z) = z \bar z + k$. -/
@[simp, grind =]
theorem generalizedSourceJ_one (k : ℝ) (z : ℂ) :
    generalizedSourceJ 1 k z = airySourceJ k z := by
  simp [generalizedSourceJ_def, airySourceJ_def]

/-- At $m = 1$, `singleSidedAiryChi 1 k` coincides with `complexAiryChi k`. -/
@[simp, grind =]
theorem singleSidedAiryChi_one (k : ℝ) (z : ℂ) :
    singleSidedAiryChi 1 k z = complexAiryChi k z := by
  simp [singleSidedAiryChi_def]

@[simp, grind =]
theorem generalizedSourceJ_conj (m : ℕ) (k : ℝ) (z : ℂ) :
    generalizedSourceJ m k (starRingEnd ℂ z) = generalizedSourceJ m k z := by
  simp [generalizedSourceJ_def, mul_comm]

private lemma iterate_delZ_zero (n : ℕ) : Nat.iterate delZ n (0 : ℂ → ℂ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact funext delZ_zero

private lemma contDiff_delZ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (delZ f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_delZ hf.contDiffAt (by simp)

private lemma iterate_delZ_add {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    Nat.iterate delZ n (fun w ↦ f w + g w) =
      fun w ↦ Nat.iterate delZ n f w + Nat.iterate delZ n g w := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : delZ (fun w ↦ f w + g w) = fun w ↦ delZ f w + delZ g w :=
      funext fun _ ↦ delZ_add (hf.contDiffAt.differentiableAt (by simp))
        (hg.contDiffAt.differentiableAt (by simp))
    rw [hstep, ih (contDiff_delZ hf) (contDiff_delZ hg)]

private lemma iterate_delZ_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (n : ℕ) :
    Nat.iterate delZ n (fun w ↦ ∑ i ∈ s, f i w) =
      fun w ↦ ∑ i ∈ s, Nat.iterate delZ n (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iterate_delZ_zero n
  | insert a s ha ih =>
    have hsum : ContDiff ℝ ∞ (fun w ↦ ∑ i ∈ s, f i w) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hcongr, iterate_delZ_add (hf a (Finset.mem_insert_self a s)) hsum n,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    ext z; simp [Finset.sum_insert ha]

private lemma iterate_delZ_pow_mul_comp_conj (m : ℕ) :
    ∀ {j : ℕ}, j ≤ m → ∀ {h : ℂ → ℂ}, Differentiable ℂ h →
      Nat.iterate delZ (m + 1) (fun w ↦ w ^ j * h (starRingEnd ℂ w)) = 0 := by
  induction m with
  | zero =>
    intro j hj h hh
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    ext z; simp [delZ_comp_conj (hh _)]
  | succ m ih =>
    intro j hj h hh
    rcases j with _ | j
    · have h0 : delZ (fun w ↦ w ^ 0 * h (starRingEnd ℂ w)) = 0 := by
        ext z; simp [delZ_comp_conj (hh _)]
      rw [Function.iterate_succ_apply, h0, iterate_delZ_zero]
    · have hstep : delZ (fun w ↦ w ^ (j + 1) * h (starRingEnd ℂ w)) =
          fun w ↦ w ^ j * ((j + 1 : ℂ) * h (starRingEnd ℂ w)) := by
        ext z
        rw [delZ_mul_comp_conj (differentiableAt_fun_id.fun_pow (j + 1)) (hh _), deriv_pow_field]
        push_cast; ring
      rw [Function.iterate_succ_apply, hstep]
      exact ih (Nat.succ_le_succ_iff.mp hj) (hh.const_mul (j + 1 : ℂ))

/-- Order-$(m + 1)$ holomorphic Wirtinger vanishing of $J_m$:
$\partial_z^{m+1} J_m(z, \bar z) = 0$. -/
@[simp, grind =]
theorem iterate_delZ_generalizedSourceJ (m : ℕ) (k : ℝ) (z : ℂ) :
    (Nat.iterate delZ (m + 1) (generalizedSourceJ m k)) z = 0 := by
  have hcd (j : ℕ) : ContDiff ℝ ∞ (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) :=
    ((contDiff_id.mul Complex.conjCLE.contDiff).pow j).div_const _
  have hconst : Nat.iterate delZ (m + 1) (fun _ : ℂ ↦ (k : ℂ)) = 0 := by
    rw [Function.iterate_succ_apply, show delZ (fun _ : ℂ ↦ (k : ℂ)) = 0 from
      funext (delZ_const (k : ℂ)), iterate_delZ_zero]
  change Nat.iterate delZ (m + 1)
    (fun w ↦ (∑ j ∈ Finset.Icc 1 m, (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) + k) z = 0
  rw [iterate_delZ_add (ContDiff.sum fun j _ ↦ hcd j) contDiff_const, hconst,
    iterate_delZ_sum _ (fun j _ ↦ hcd j)]
  simp only [Pi.zero_apply, add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hterm : (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) =
      fun w : ℂ ↦ w ^ j * ((starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) := by
    ext w; rw [mul_pow, mul_div_assoc]
  rw [hterm]
  exact congr_fun (iterate_delZ_pow_mul_comp_conj m (Finset.mem_Icc.mp hj).2
    ((differentiable_id.pow j).div_const _)) z

/-- Order-$(m + 1)$ conjugate Wirtinger vanishing of $J_m$:
$\partial_{\bar z}^{m+1} J_m(z, \bar z) = 0$. -/
@[simp, grind =]
theorem iterate_delZBar_generalizedSourceJ (m : ℕ) (k : ℝ) (z : ℂ) :
    (Nat.iterate delZBar (m + 1) (generalizedSourceJ m k)) z = 0 := by
  rw [iterate_delZBar_eq_iterate_delZ_comp_conj,
    show (fun w ↦ generalizedSourceJ m k (starRingEnd ℂ w)) = generalizedSourceJ m k from
      funext (generalizedSourceJ_conj m k),
    iterate_delZ_generalizedSourceJ]

/-- Logarithmic monomial derivative identity on the slit plane: for every $n \ge 1$ and
$z \in \mathrm{slitPlane}$, $\frac{d}{dz}(n z^n \log z - z^n) = n^2 z^{n-1} \log z$. -/
theorem deriv_mul_pow_log_sub_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (fun w : ℂ ↦ (n : ℂ) * w ^ n * Complex.log w - w ^ n) z =
      (n : ℂ) ^ 2 * z ^ (n - 1) * Complex.log z := by
  have hz₀ : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z := hasDerivAt_pow n z
  have hd : HasDerivAt (fun w : ℂ ↦ (n : ℂ) * w ^ n * Complex.log w - w ^ n)
      (((n : ℂ) * ((n : ℂ) * z ^ (n - 1)) * Complex.log z + (n : ℂ) * z ^ n * z⁻¹) -
        (n : ℂ) * z ^ (n - 1)) z :=
    ((hpow.const_mul (n : ℂ)).mul (Complex.hasDerivAt_log hz)).sub hpow
  rw [hd.deriv]
  have hpow_inv : z ^ n * z⁻¹ = z ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_assoc, mul_inv_cancel₀ hz₀, mul_one]
  rw [mul_assoc (n : ℂ) (z ^ n) z⁻¹, hpow_inv]; ring

/-- Wirtinger form of the logarithmic monomial derivative identity on the slit plane: for $n \ge 1$
and $z \in \mathrm{slitPlane}$, $\partial_z (n z^n \log z - z^n) = n^2 z^{n-1} \log z$. -/
theorem delZ_mul_pow_log_sub_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    delZ (fun w : ℂ ↦ (n : ℂ) * w ^ n * Complex.log w - w ^ n) z =
      (n : ℂ) ^ 2 * z ^ (n - 1) * Complex.log z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (n : ℂ) * w ^ n * Complex.log w - w ^ n) z :=
    (((differentiableAt_const _).fun_mul (differentiableAt_fun_id.fun_pow n)).fun_mul
      (Complex.differentiableAt_log hz)).fun_sub (differentiableAt_fun_id.fun_pow n)
  rw [delZ_eq_deriv hd, deriv_mul_pow_log_sub_pow hn hz]

/-- Smoothness of the explicit single-sided primitive `singleSidedAiryChi m k` on the open right
half-plane $\{0 < \mathrm{Re}\, z\}$. -/
theorem contDiffOn_singleSidedAiryChi (m : ℕ) (k : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (singleSidedAiryChi m k) {z : ℂ | 0 < z.re} :=
  (contDiffOn_complexAiryChi k n).add (ContDiffOn.sum fun j _ ↦
    (((contDiff_id.mul Complex.conjCLE.contDiff).pow j).div_const _).contDiffOn)

private lemma delZZ_radial_monomial {j : ℕ} (hj : 2 ≤ j) (z : ℂ) :
    z ^ 2 * delZZ
        (fun w : ℂ ↦
          (w * starRingEnd ℂ w) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))) z =
      (z * starRingEnd ℂ z) ^ j / (j.factorial : ℂ) := by
  set c : ℂ := ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))⁻¹
  have hfun : (fun w : ℂ ↦
      (w * starRingEnd ℂ w) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))) =
      fun w : ℂ ↦ w ^ j * (c * (starRingEnd ℂ w) ^ j) := by
    ext w; simp only [c, div_eq_mul_inv, mul_pow]; ring
  have h1 : delZ (fun w : ℂ ↦ w ^ j * (c * (starRingEnd ℂ w) ^ j)) =
      fun w : ℂ ↦ ((j : ℂ) * w ^ (j - 1)) * (c * (starRingEnd ℂ w) ^ j) := by
    ext w
    rw [delZ_mul_comp_conj (differentiableAt_fun_id.fun_pow j)
      ((differentiableAt_fun_id.fun_pow j).const_mul c), deriv_pow_field]
  have h2 : delZ (fun w : ℂ ↦ ((j : ℂ) * w ^ (j - 1)) * (c * (starRingEnd ℂ w) ^ j)) z =
      ((j : ℂ) * (((j - 1 : ℕ) : ℂ) * z ^ (j - 2))) * (c * (starRingEnd ℂ z) ^ j) := by
    have hf : HasDerivAt (fun w : ℂ ↦ (j : ℂ) * w ^ (j - 1))
        ((j : ℂ) * (((j - 1 : ℕ) : ℂ) * z ^ (j - 2))) z := by
      simpa [Nat.sub_sub] using (hasDerivAt_pow (j - 1) z).const_mul (j : ℂ)
    rw [delZ_mul_comp_conj hf.differentiableAt ((differentiableAt_fun_id.fun_pow j).const_mul c),
      hf.deriv]
  rw [hfun, delZZ_def, h1, h2]
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1 : ((j - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpow : z ^ 2 * z ^ (j - 2) = z ^ j := by rw [← pow_add, Nat.add_comm, Nat.sub_add_cancel hj]
  have hrearrange :
      z ^ 2 * (((j : ℂ) * (((j - 1 : ℕ) : ℂ) * z ^ (j - 2))) * (c * (starRingEnd ℂ z) ^ j)) =
        (j : ℂ) * ((j - 1 : ℕ) : ℂ) * c * ((z ^ 2 * z ^ (j - 2)) * (starRingEnd ℂ z) ^ j) := by
    ring
  rw [hrearrange, hpow, ← mul_pow]
  simp only [c]; field_simp [hj0, hj1, hfac]

/-- Single-sided existence for every $m \ge 1$: on the right half-plane $\{0 < \mathrm{Re}\, z\}$,
`singleSidedAiryChi m k` satisfies $z^2 \partial_z^2 \chi(z) = J_m(z, \bar z)$. -/
theorem mul_sq_delZZ_singleSidedAiryChi {m : ℕ} (hm : 1 ≤ m) (k : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * delZZ (singleSidedAiryChi m k) z = generalizedSourceJ m k z := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hchi2 : ContDiffAt ℝ 2 (complexAiryChi k) z :=
    (contDiffOn_complexAiryChi k 2).contDiffAt (hopen.mem_nhds hz)
  have hcd_term (j : ℕ) : ContDiff ℝ ∞ (fun w : ℂ ↦
      (w * starRingEnd ℂ w) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))) :=
    ((contDiff_id.mul Complex.conjCLE.contDiff).pow j).div_const _
  let P : ℂ → ℂ := fun u ↦ ∑ j ∈ Finset.Icc 2 m,
    (u * starRingEnd ℂ u) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))
  have hP_cd : ContDiff ℝ ∞ P := ContDiff.sum fun j _ ↦ hcd_term j
  have h1 : delZ (singleSidedAiryChi m k) =ᶠ[𝓝 z] fun w ↦ delZ (complexAiryChi k) w + delZ P w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact delZ_add
      (((contDiffOn_complexAiryChi k 1).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero)
      (hP_cd.contDiffAt.differentiableAt (by simp))
  have hd_chi : DifferentiableAt ℝ (delZ (complexAiryChi k)) z :=
    (contDiffAt_delZ hchi2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_P : DifferentiableAt ℝ (delZ P) z :=
    (contDiff_delZ hP_cd).contDiffAt.differentiableAt (by simp)
  rw [delZZ_def, eventuallyEq_delZ h1, delZ_add hd_chi hd_P, ← delZZ_def]
  have hsum_iter : delZ (delZ P) z = ∑ j ∈ Finset.Icc 2 m,
      delZZ (fun u ↦
        (u * starRingEnd ℂ u) ^ j / ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (j.factorial : ℂ))) z :=
    congr_fun (iterate_delZ_sum (Finset.Icc 2 m) (fun j _ ↦ hcd_term j) 2) z
  rw [hsum_iter, mul_add, mul_sq_delZZ_complexAiryChi k hz, Finset.mul_sum,
    Finset.sum_congr rfl fun j hj ↦ delZZ_radial_monomial (Finset.mem_Icc.mp hj).1 z,
    generalizedSourceJ_def, airySourceJ_def]
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]; ring

/-! ### Fourth-Order Wirtinger Symmetry and Two-Sided Obstruction for $m \ge 2$ -/

private lemma contDiffOn_delZ {f : ℂ → ℂ} {U : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (delZ f) U :=
  fun _ hz ↦ (contDiffAt_delZ (hf.contDiffAt (hU.mem_nhds hz)) hmn).contDiffWithinAt

private lemma contDiffOn_delZBar {f : ℂ → ℂ} {U : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (delZBar f) U :=
  hf.conjWirtingerDeriv_apply_of_isOpen hU hmn 1

/-- Fourth-order mixed Wirtinger commutativity: for any $C^4$ function $\chi : \mathbb{C} \to
\mathbb{C}$ on an open set $U \subseteq \mathbb{C}$,
$\partial_{\bar z}^2 (\partial_z^2 \chi)(z) = \partial_z^2 (\partial_{\bar z}^2 \chi)(z)$ at every
$z \in U$. -/
theorem delZBarZBar_delZZ_comm {χ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hχ : ContDiffOn ℝ 4 χ U) {z : ℂ} (hz : z ∈ U) :
    delZBarZBar (delZZ χ) z = delZZ (delZBarZBar χ) z := by
  have h_z : ContDiffOn ℝ 3 (delZ χ) U := contDiffOn_delZ hχ hU (by norm_num)
  have h_zb : ContDiffOn ℝ 3 (delZBar χ) U := contDiffOn_delZBar hχ hU (by norm_num)
  have h_zb_z : ContDiffOn ℝ 2 (delZBar (delZ χ)) U := contDiffOn_delZBar h_z hU (by norm_num)
  have hstep1 : delZBar (delZBar (delZ (delZ χ))) z = delZBar (delZ (delZBar (delZ χ))) z := by
    apply eventuallyEq_delZBar
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (delZ_delZBar_comm ((h_z.contDiffAt (hU.mem_nhds hw)).of_le (by norm_num))).symm
  have hstep2 : delZBar (delZ (delZBar (delZ χ))) z = delZ (delZBar (delZBar (delZ χ))) z :=
    (delZ_delZBar_comm (h_zb_z.contDiffAt (hU.mem_nhds hz))).symm
  have hstep3 : ∀ w ∈ U, delZBar (delZBar (delZ χ)) w = delZ (delZBar (delZBar χ)) w :=
    fun w hw ↦ by
      have heq_in : delZBar (delZ χ) =ᶠ[𝓝 w] delZ (delZBar χ) := by
        filter_upwards [hU.mem_nhds hw] with u hu
        exact (delZ_delZBar_comm ((hχ.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num))).symm
      rw [eventuallyEq_delZBar heq_in]
      exact (delZ_delZBar_comm ((h_zb.contDiffAt (hU.mem_nhds hw)).of_le (by norm_num))).symm
  have hstep4 : delZ (delZBar (delZBar (delZ χ))) z = delZ (delZ (delZBar (delZBar χ))) z := by
    apply eventuallyEq_delZ
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hstep3 w hw
  exact (hstep1.trans hstep2).trans hstep4

private lemma delZZ_generalizedSourceJ_eq (m : ℕ) (k : ℝ) (z : ℂ) :
    delZZ (generalizedSourceJ m k) z =
      (starRingEnd ℂ z) ^ 2 *
        ∑ r ∈ Finset.range (m - 1), (z * starRingEnd ℂ z) ^ r / (r.factorial : ℂ) := by
  have hcd_term (j : ℕ) :
      ContDiff ℝ ∞ (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) :=
    ((contDiff_id.mul Complex.conjCLE.contDiff).pow j).div_const _
  have hconst2 : Nat.iterate delZ 2 (fun _ : ℂ ↦ (k : ℂ)) = 0 := by
    rw [Function.iterate_succ_apply, show delZ (fun _ : ℂ ↦ (k : ℂ)) = 0 from
      funext (delZ_const (k : ℂ)), iterate_delZ_zero]
  have hsplit_const : delZZ (generalizedSourceJ m k) z =
      ∑ j ∈ Finset.Icc 1 m,
        delZZ (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) z := by
    change Nat.iterate delZ 2
      (fun w ↦ (∑ j ∈ Finset.Icc 1 m, (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) + k) z = _
    rw [iterate_delZ_add (ContDiff.sum fun j _ ↦ hcd_term j) contDiff_const 2, hconst2,
      iterate_delZ_sum (Finset.Icc 1 m) (fun j _ ↦ hcd_term j) 2]
    simp [delZZ_def]
  rw [hsplit_const]
  rcases lt_or_ge m 1 with hm0 | hm1
  · obtain rfl : m = 0 := by omega
    simp
  · have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hj1 : delZZ (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ 1 / ((1 : ℕ).factorial : ℂ)) z = 0 := by
      rw [show (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ 1 / ((1 : ℕ).factorial : ℂ)) = airySourceJ 0
        from by ext w; simp [airySourceJ_def], delZZ_airySourceJ]
    rw [hIcc, Finset.sum_insert (by simp), hj1, zero_add]
    have hbij : ∑ j ∈ Finset.Icc 2 m,
          delZZ (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ j / (j.factorial : ℂ)) z =
        ∑ r ∈ Finset.range (m - 1),
          delZZ (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ (r + 2) / ((r + 2).factorial : ℂ)) z :=
      (Finset.sum_bij (fun r _ ↦ r + 2)
        (fun _ hr ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrewrite : (fun w : ℂ ↦ (w * starRingEnd ℂ w) ^ (r + 2) / ((r + 2).factorial : ℂ)) =
        fun w : ℂ ↦ w ^ (r + 2) * ((starRingEnd ℂ w) ^ (r + 2) / ((r + 2).factorial : ℂ)) := by
      ext w; rw [mul_pow, mul_div_assoc]
    have hd1 : delZ (fun w : ℂ ↦
          w ^ (r + 2) * ((starRingEnd ℂ w) ^ (r + 2) / ((r + 2).factorial : ℂ))) =
        fun w : ℂ ↦ ((r + 2 : ℕ) : ℂ) * w ^ (r + 1) *
          ((starRingEnd ℂ w) ^ (r + 2) / ((r + 2).factorial : ℂ)) := by
      ext w
      rw [delZ_mul_comp_conj (differentiableAt_fun_id.fun_pow (r + 2))
        ((differentiableAt_fun_id.fun_pow (r + 2)).div_const _), deriv_pow_field]
      simp
    have hd2 : delZ (fun w : ℂ ↦ ((r + 2 : ℕ) : ℂ) * w ^ (r + 1) *
          ((starRingEnd ℂ w) ^ (r + 2) / ((r + 2).factorial : ℂ))) z =
        ((r + 2 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) * z ^ r *
          ((starRingEnd ℂ z) ^ (r + 2) / ((r + 2).factorial : ℂ)) := by
      have hf : HasDerivAt (fun w : ℂ ↦ ((r + 2 : ℕ) : ℂ) * w ^ (r + 1))
          (((r + 2 : ℕ) : ℂ) * (((r + 1 : ℕ) : ℂ) * z ^ r)) z := by
        simpa using (hasDerivAt_pow (r + 1) z).const_mul ((r + 2 : ℕ) : ℂ)
      rw [delZ_mul_comp_conj hf.differentiableAt
        ((differentiableAt_fun_id.fun_pow (r + 2)).div_const _), hf.deriv]
      ring
    rw [hrewrite, delZZ_def, hd1, hd2]
    have hfac_split : ((r + 2).factorial : ℂ) =
        ((r + 2 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hr2 : ((r + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hfac_split, pow_add (starRingEnd ℂ z) r 2, mul_pow z (starRingEnd ℂ z) r]
    field_simp [hr2, hr1, hrf]

private lemma delZBarZBar_generalizedSourceJ_eq (m : ℕ) (k : ℝ) (z : ℂ) :
    delZBarZBar (generalizedSourceJ m k) z =
      z ^ 2 *
        ∑ r ∈ Finset.range (m - 1), (z * starRingEnd ℂ z) ^ r / (r.factorial : ℂ) := by
  rw [delZBarZBar_eq_delZZ_comp_conj,
    show (fun w ↦ generalizedSourceJ m k (starRingEnd ℂ w)) = generalizedSourceJ m k from
      funext (generalizedSourceJ_conj m k),
    delZZ_generalizedSourceJ_eq]
  simp [mul_comm]

/-- Schwarz incompatibility obstruction for $m \ge 2$: on any nonempty open subset
$U \subseteq \mathbb{C} \setminus \{0\}$, there exists no $C^4$ function $\chi : \mathbb{C} \to
\mathbb{C}$ solving both $z^2 \partial_z^2 \chi = J_m(z, \bar z)$ and
$-\bar z^2 \partial_{\bar z}^2 \chi = J_m(z, \bar z)$ on $U$. -/
theorem not_exists_twoSided_generalizedSourceJ_of_two_le {U : Set ℂ}
    (hU : IsOpen U) (hne : U.Nonempty) (hU₀ : U ⊆ {z : ℂ | z ≠ 0})
    {m : ℕ} (hm : 2 ≤ m) (k : ℝ) :
    ¬ ∃ χ : ℂ → ℂ, ContDiffOn ℝ 4 χ U ∧
        (∀ z ∈ U, z ^ 2 * delZZ χ z = generalizedSourceJ m k z) ∧
        (∀ z ∈ U, -(starRingEnd ℂ z) ^ 2 * delZBarZBar χ z = generalizedSourceJ m k z) := by
  rintro ⟨χ, hχ, h1, h2⟩
  obtain ⟨z, hz⟩ := hne
  have hz₀ : z ≠ 0 := hU₀ hz
  have hcd_J : ContDiff ℝ ∞ (generalizedSourceJ m k) :=
    (ContDiff.sum fun j _ ↦ ((contDiff_id.mul Complex.conjCLE.contDiff).pow j).div_const _).add
      contDiff_const
  have heq_zz : ∀ w ∈ U, delZZ χ w = (w ^ 2)⁻¹ * generalizedSourceJ m k w := fun w hw ↦ by
    rw [← h1 w hw, inv_mul_cancel_left₀ (pow_ne_zero 2 (hU₀ hw))]
  have heq_zbzb : ∀ w ∈ U,
      delZBarZBar χ w = -((starRingEnd ℂ w) ^ 2)⁻¹ * generalizedSourceJ m k w := fun w hw ↦ by
    have hcw2 : (starRingEnd ℂ w) ^ 2 ≠ 0 := pow_ne_zero 2 (conj_ne_zero_of_ne (hU₀ hw))
    rw [← h2 w hw, neg_mul ((starRingEnd ℂ w) ^ 2), neg_mul, mul_neg, neg_neg,
      inv_mul_cancel_left₀ hcw2]
  have hlhs1 : ∀ w ∈ U, delZBar (delZZ χ) w = (w ^ 2)⁻¹ * delZBar (generalizedSourceJ m k) w :=
    fun w hw ↦ by
      have hev : delZZ χ =ᶠ[𝓝 w] fun u ↦ (u ^ 2)⁻¹ * generalizedSourceJ m k u := by
        filter_upwards [hU.mem_nhds hw] with u hu using heq_zz u hu
      rw [eventuallyEq_delZBar hev]
      exact delZBar_holo_mul
        ((differentiableAt_fun_id.fun_pow 2).fun_inv (pow_ne_zero 2 (hU₀ hw)))
        (hcd_J.contDiffAt.differentiableAt (by simp))
  have hlhs2 : delZBarZBar (delZZ χ) z = (z ^ 2)⁻¹ * delZBarZBar (generalizedSourceJ m k) z := by
    have hev : delZBar (delZZ χ) =ᶠ[𝓝 z]
        fun w ↦ (w ^ 2)⁻¹ * delZBar (generalizedSourceJ m k) w := by
      filter_upwards [hU.mem_nhds hz] with w hw using hlhs1 w hw
    rw [delZBarZBar_def, eventuallyEq_delZBar hev,
      delZBar_holo_mul ((differentiableAt_fun_id.fun_pow 2).fun_inv (pow_ne_zero 2 hz₀))
        ((contDiffAt_delZBar hcd_J.contDiffAt (m := 1) (by simp)).differentiableAt one_ne_zero),
      ← delZBarZBar_def]
  have hrhs1 : ∀ w ∈ U,
      delZ (delZBarZBar χ) w = -((starRingEnd ℂ w) ^ 2)⁻¹ * delZ (generalizedSourceJ m k) w :=
    fun w hw ↦ by
      have hev : delZBarZBar χ =ᶠ[𝓝 w]
          fun u ↦ -((starRingEnd ℂ u) ^ 2)⁻¹ * generalizedSourceJ m k u := by
        filter_upwards [hU.mem_nhds hw] with u hu using heq_zbzb u hu
      have hahol : DifferentiableAt ℂ (fun u : ℂ ↦ -(u ^ 2)⁻¹) (starRingEnd ℂ w) :=
        (((differentiableAt_fun_id (𝕜 := ℂ) (x := starRingEnd ℂ w)).fun_pow 2).fun_inv
          (pow_ne_zero 2 (conj_ne_zero_of_ne (hU₀ hw)))).fun_neg
      rw [eventuallyEq_delZ hev]
      exact delZ_antiholo_mul hahol (hcd_J.contDiffAt.differentiableAt (by simp))
  have hrhs2 : delZZ (delZBarZBar χ) z =
      -((starRingEnd ℂ z) ^ 2)⁻¹ * delZZ (generalizedSourceJ m k) z := by
    have hev : delZ (delZBarZBar χ) =ᶠ[𝓝 z]
        fun w ↦ -((starRingEnd ℂ w) ^ 2)⁻¹ * delZ (generalizedSourceJ m k) w := by
      filter_upwards [hU.mem_nhds hz] with w hw using hrhs1 w hw
    have hahol : DifferentiableAt ℂ (fun u : ℂ ↦ -(u ^ 2)⁻¹) (starRingEnd ℂ z) :=
      (((differentiableAt_fun_id (𝕜 := ℂ) (x := starRingEnd ℂ z)).fun_pow 2).fun_inv
        (pow_ne_zero 2 (conj_ne_zero_of_ne hz₀))).fun_neg
    rw [delZZ_def, eventuallyEq_delZ hev,
      delZ_antiholo_mul hahol
        ((contDiffAt_delZ hcd_J.contDiffAt (m := 1) (by simp)).differentiableAt one_ne_zero),
      ← delZZ_def]
  have hcomm := delZBarZBar_delZZ_comm hU hχ hz
  rw [hlhs2, hrhs2, delZBarZBar_generalizedSourceJ_eq, delZZ_generalizedSourceJ_eq,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hz₀), neg_mul,
    inv_mul_cancel_left₀ (pow_ne_zero 2 (conj_ne_zero_of_ne hz₀))] at hcomm
  set S : ℝ := ∑ r ∈ Finset.range (m - 1), (‖z‖ ^ 2) ^ r / (r.factorial : ℝ)
  have hS_coe :
      (∑ r ∈ Finset.range (m - 1), (z * starRingEnd ℂ z) ^ r / (r.factorial : ℂ)) = (S : ℂ) := by
    simp only [S, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hS_coe, ← Complex.ofReal_neg, Complex.ofReal_inj] at hcomm
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  have hS_ge_one : 1 ≤ S := by
    simp only [S, hm1, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hnonneg :
        0 ≤ ∑ r ∈ Finset.range (m - 2), (‖z‖ ^ 2) ^ (r + 1) / ((r + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  linarith

/-- Explicit counterexample at $m = 2, k = 0$ on the open right half-plane
$\{0 < \mathrm{Re}\, z\}$: no $C^4$ function satisfies both sides of the split Airy system
simultaneously for $J_2$. -/
theorem not_exists_twoSided_generalizedSourceJ_two_zero :
    ¬ ∃ χ : ℂ → ℂ, ContDiffOn ℝ 4 χ {z : ℂ | 0 < z.re} ∧
        (∀ z ∈ {z : ℂ | 0 < z.re}, z ^ 2 * delZZ χ z = generalizedSourceJ 2 0 z) ∧
        (∀ z ∈ {z : ℂ | 0 < z.re},
          -(starRingEnd ℂ z) ^ 2 * delZBarZBar χ z = generalizedSourceJ 2 0 z) :=
  not_exists_twoSided_generalizedSourceJ_of_two_le
    (isOpen_lt continuous_const Complex.continuous_re) ⟨1, by simp⟩
    (fun _ hz h0 ↦ by simp [h0] at hz) (by decide) 0

/-- Sharp compatibility characterization on the open right half-plane $\{0 < \mathrm{Re}\, z\}$:
for $1 \le m$, a $C^4$ function solving the two-sided split Airy system
$z^2 \partial_z^2 \chi = J_m(z, \bar z) = -\bar z^2 \partial_{\bar z}^2 \chi$ exists if and only
if $m = 1$. -/
theorem exists_twoSided_generalizedSourceJ_iff {m : ℕ} (hm : 1 ≤ m) (k : ℝ) :
    (∃ χ : ℂ → ℂ, ContDiffOn ℝ 4 χ {z : ℂ | 0 < z.re} ∧
      (∀ z ∈ {z : ℂ | 0 < z.re}, z ^ 2 * delZZ χ z = generalizedSourceJ m k z) ∧
      (∀ z ∈ {z : ℂ | 0 < z.re},
        -(starRingEnd ℂ z) ^ 2 * delZBarZBar χ z = generalizedSourceJ m k z)) ↔
      m = 1 := by
  constructor
  · intro hex
    by_contra hm_ne
    exact not_exists_twoSided_generalizedSourceJ_of_two_le
      (isOpen_lt continuous_const Complex.continuous_re) ⟨1, by simp⟩
      (fun _ hz h0 ↦ by simp [h0] at hz) (by omega) k hex
  · rintro rfl
    refine ⟨complexAiryChi k, contDiffOn_complexAiryChi k 4, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [generalizedSourceJ_one]; exact mul_sq_delZZ_complexAiryChi k hz
    · rw [generalizedSourceJ_one]; exact neg_conj_sq_delZBarZBar_complexAiryChi k hz

end Papers.arxiv_2409_07954
