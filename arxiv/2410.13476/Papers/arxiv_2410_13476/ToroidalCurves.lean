module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Dinkova, R. P. Encheva, A. A. Ali,
   "Focal Curves of Closed Toroidal Curves", arXiv:2410.13476 (v1),
   https://arxiv.org/abs/2410.13476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13476.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed Toroidal Curves and the Toroidal Helix

This module formalizes Section 5.1 (Closed toroidal curves) and Section 5.2 (A helical curve over
torus) of Dinkova, Encheva, and Ali (`arXiv:2410.13476v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13476.torusParam`, `Papers.arxiv_2410_13476.onTorus`,
  `Papers.arxiv_2410_13476.onTorus_torusParam`: standard torus parametrization $S_2(u, v)$,
  Cartesian torus equation $(a - \sqrt{x^2 + y^2})^2 + z^2 = b^2$, and verification that
  $S_2(u, v)$ lies on the torus for $0 < b < a$.
- `Papers.arxiv_2410_13476.toroidalElevation`,
  `Papers.arxiv_2410_13476.onTorus_cylindricalCurve_pos`,
  `Papers.arxiv_2410_13476.onTorus_cylindricalCurve_neg`: vertical height functions
  $f_{1,2}(t) = \pm\sqrt{b^2 - (a - \sqrt{x(t)^2 + y(t)^2})^2}$ lifting a planar curve $\alpha$ to
  the intersection of the right generalized cylinder over $\alpha$ with the torus.
- `Papers.arxiv_2410_13476.contDiffAt_toroidalElevation`,
  `contDiffAt_neg_toroidalElevation`: Proposition 5.1, smoothness of $f_{1,2}$ at any point
  satisfying
  $(a - b)^2 < x(t)^2 + y(t)^2 < (a + b)^2$.
- `Papers.arxiv_2410_13476.contDiffAt_toroidalCurve_pos`,
  `Papers.arxiv_2410_13476.contDiffAt_toroidalCurve_neg`: Theorem 5.2, $C^3$-regularity of the
  lifted toroidal curves $\gamma(t) = \alpha(t) + f_{1,2}(t)\vec{e}_3$.
- `Papers.arxiv_2410_13476.toroidalHelix`, `Papers.arxiv_2410_13476.toroidalHelixProj`,
  `Papers.arxiv_2410_13476.onTorus_toroidalHelix`,
  `Papers.arxiv_2410_13476.generalizedFocalCurve_toroidalHelixProj_zero`,
  `Papers.arxiv_2410_13476.generalizedFocalCurve_toroidalHelixProj_one`,
  `Papers.arxiv_2410_13476.focalElevation_toroidalHelixProj`: the toroidal helix, its planar
  projection, incidence on the torus, and exact closed-form coordinates $(x_\beta, y_\beta,
  \tilde{f})$ of its focal curve $C_\gamma(t) = \beta(t) + \tilde{f}(t)\vec{e}_3$.

## Source correspondence

- Section 5.1 (`Closed toroidal curves`, lines 314–335): `torusParam`, `onTorus`,
  `onTorus_torusParam`, `toroidalElevation`, `onTorus_cylindricalCurve_pos`,
  `onTorus_cylindricalCurve_neg`, `contDiffAt_toroidalElevation`,
  `contDiffAt_neg_toroidalElevation`, `contDiffAt_toroidalCurve_pos`,
  `contDiffAt_toroidalCurve_neg`.
- Section 5.2 (`A helical curve over torus`, lines 340–364): `toroidalHelix`,
  `toroidalHelixProj`, `toroidalHelix_eq_cylindricalCurve`, `onTorus_toroidalHelix`,
  `toroidalHelixFocalDenom`, `toroidalHelixGenFocalX`, `toroidalHelixGenFocalY`,
  `toroidalHelixFocalZ`, `generalizedFocalCurve_toroidalHelixProj_zero`,
  `generalizedFocalCurve_toroidalHelixProj_one`, `focalElevation_toroidalHelixProj`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_13476

/-! ### Section 5.1: Closed Toroidal Curves -/

/-- Standard parametrization of a torus of revolution with major radius $a$ and minor radius $b$:
$S_2(u, v) = ((a + b \cos u)\cos v, (a + b \cos u)\sin v, b \sin u)$. -/
noncomputable def torusParam (a b u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![(a + b * Real.cos u) * Real.cos v, (a + b * Real.cos u) * Real.sin v, b * Real.sin u]

/-- Definitional unfolding of `torusParam`. -/
lemma torusParam_def (a b u v : ℝ) :
    torusParam a b u v =
      toLp 2
        ![(a + b * Real.cos u) * Real.cos v, (a + b * Real.cos u) * Real.sin v, b * Real.sin u] :=
  rfl

@[simp, grind =]
lemma torusParam_apply_zero (a b u v : ℝ) :
    torusParam a b u v 0 = (a + b * Real.cos u) * Real.cos v := by
  simp [torusParam_def]

@[simp, grind =]
lemma torusParam_apply_one (a b u v : ℝ) :
    torusParam a b u v 1 = (a + b * Real.cos u) * Real.sin v := by
  simp [torusParam_def]

@[simp, grind =]
lemma torusParam_apply_two (a b u v : ℝ) :
    torusParam a b u v 2 = b * Real.sin u := by
  simp [torusParam_def]

/-- Cartesian equation $(a - \sqrt{x^2 + y^2})^2 + z^2 = b^2$ of the torus of revolution obtained by
rotating a circle of radius $b$ centered at $(a, 0, 0)$ in the $Oxz$-plane around the $Oz$-axis. -/
def onTorus (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (a - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 + p 2 ^ 2 = b ^ 2

/-- Definitional unfolding of `onTorus`. -/
lemma onTorus_def (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    onTorus a b p ↔ (a - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 + p 2 ^ 2 = b ^ 2 :=
  Iff.rfl

/-- Every point $S_2(u, v)$ of the torus parametrization satisfies the Cartesian torus equation
whenever $0 < b < a$. -/
theorem onTorus_torusParam {a b : ℝ} (hb : 0 < b) (hba : b < a) (u v : ℝ) :
    onTorus a b (torusParam a b u v) := by
  rw [onTorus_def]
  simp only [torusParam_apply_zero, torusParam_apply_one, torusParam_apply_two]
  have hxy :
      ((a + b * Real.cos u) * Real.cos v) ^ 2 + ((a + b * Real.cos u) * Real.sin v) ^ 2 =
        (a + b * Real.cos u) ^ 2 := by
    linear_combination (a + b * Real.cos u) ^ 2 * Real.cos_sq_add_sin_sq v
  have hcos : -1 ≤ Real.cos u := Real.neg_one_le_cos u
  have hrad_nonneg : 0 ≤ a + b * Real.cos u := by nlinarith
  rw [hxy, Real.sqrt_sq hrad_nonneg]
  linear_combination b ^ 2 * Real.cos_sq_add_sin_sq u

/-- Positive branch $f_1(t) = \sqrt{b^2 - (a - \sqrt{x(t)^2 + y(t)^2})^2}$ of the vertical height
function defining the intersection of the right generalized cylinder over $\alpha$ with the torus
of major radius $a$ and minor radius $b$. -/
noncomputable def toroidalElevation (a b : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.sqrt (b ^ 2 - (a - Real.sqrt (α t 0 ^ 2 + α t 1 ^ 2)) ^ 2)

/-- Definitional unfolding of `toroidalElevation`. -/
lemma toroidalElevation_def (a b : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    toroidalElevation a b α t =
      Real.sqrt (b ^ 2 - (a - Real.sqrt (α t 0 ^ 2 + α t 1 ^ 2)) ^ 2) :=
  rfl

private lemma radial_annulus_closed_iff {a b r : ℝ} (hb : 0 < b) (hba : b < a) (hr : 0 ≤ r) :
    (a - b) ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ (a + b) ^ 2 ↔ (a - r) ^ 2 ≤ b ^ 2 := by
  constructor
  · rintro ⟨hlow, hhigh⟩
    have h1 : a - b ≤ r := by nlinarith
    have h2 : r ≤ a + b := by nlinarith
    nlinarith
  · intro h
    have h1 : |a - r| ≤ |b| := sq_le_sq.mp (by simpa [Real.norm_eq_abs] using h)
    rw [abs_of_pos hb, abs_le] at h1
    exact ⟨by nlinarith, by nlinarith⟩

private lemma radial_annulus_open_iff {a b r : ℝ} (hb : 0 < b) (hba : b < a) (hr : 0 ≤ r) :
    (a - b) ^ 2 < r ^ 2 ∧ r ^ 2 < (a + b) ^ 2 ↔ (a - r) ^ 2 < b ^ 2 := by
  constructor
  · rintro ⟨hlow, hhigh⟩
    have h1 : a - b < r := by nlinarith
    have h2 : r < a + b := by nlinarith
    nlinarith
  · intro h
    have h1 : |a - r| < |b| := sq_lt_sq.mp (by simpa [Real.norm_eq_abs] using h)
    rw [abs_of_pos hb, abs_lt] at h1
    exact ⟨by nlinarith, by nlinarith⟩

/-- The positive cylindrical lift $\gamma(t) = \alpha(t) + f_1(t)\vec{e}_3$ lies on the torus at
every parameter $t$ where $(a - b)^2 \le x(t)^2 + y(t)^2 \le (a + b)^2$. -/
theorem onTorus_cylindricalCurve_pos {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hlow : (a - b) ^ 2 ≤ α t 0 ^ 2 + α t 1 ^ 2)
    (hhigh : α t 0 ^ 2 + α t 1 ^ 2 ≤ (a + b) ^ 2) :
    onTorus a b (cylindricalCurve α (toroidalElevation a b α) t) := by
  rw [onTorus_def]
  simp only [cylindricalCurve_apply_zero, cylindricalCurve_apply_one, cylindricalCurve_apply_two,
    toroidalElevation_def]
  set r := Real.sqrt (α t 0 ^ 2 + α t 1 ^ 2)
  have hxy_nonneg : 0 ≤ α t 0 ^ 2 + α t 1 ^ 2 := by positivity
  have hr_sq : r ^ 2 = α t 0 ^ 2 + α t 1 ^ 2 := Real.sq_sqrt hxy_nonneg
  have hrad : (a - r) ^ 2 ≤ b ^ 2 :=
    (radial_annulus_closed_iff hb hba (Real.sqrt_nonneg _)).mp
      ⟨by rwa [hr_sq], by rwa [hr_sq]⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr hrad)]
  ring

/-- The negative cylindrical lift $\gamma(t) = \alpha(t) - f_1(t)\vec{e}_3$ lies on the torus at
every parameter $t$ where $(a - b)^2 \le x(t)^2 + y(t)^2 \le (a + b)^2$. -/
theorem onTorus_cylindricalCurve_neg {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hlow : (a - b) ^ 2 ≤ α t 0 ^ 2 + α t 1 ^ 2)
    (hhigh : α t 0 ^ 2 + α t 1 ^ 2 ≤ (a + b) ^ 2) :
    onTorus a b (cylindricalCurve α (fun s ↦ -toroidalElevation a b α s) t) := by
  rw [onTorus_def]
  simp only [cylindricalCurve_apply_zero, cylindricalCurve_apply_one, cylindricalCurve_apply_two,
    toroidalElevation_def, neg_sq]
  set r := Real.sqrt (α t 0 ^ 2 + α t 1 ^ 2)
  have hxy_nonneg : 0 ≤ α t 0 ^ 2 + α t 1 ^ 2 := by positivity
  have hr_sq : r ^ 2 = α t 0 ^ 2 + α t 1 ^ 2 := Real.sq_sqrt hxy_nonneg
  have hrad : (a - r) ^ 2 ≤ b ^ 2 :=
    (radial_annulus_closed_iff hb hba (Real.sqrt_nonneg _)).mp
      ⟨by rwa [hr_sq], by rwa [hr_sq]⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr hrad)]
  ring

/-- **Proposition 5.1**: if $\alpha$ is $C^n$ at $t$ and
$(a - b)^2 < x(t)^2 + y(t)^2 < (a + b)^2$ with $0 < b < a$, then the positive toroidal elevation
$f_1(t) = \sqrt{b^2 - (a - \sqrt{x(t)^2 + y(t)^2})^2}$ is $C^n$ at $t$ for every order
$n \in \mathbb{N} \cup \{\infty, \omega\}$. -/
theorem contDiffAt_toroidalElevation {n : WithTop ℕ∞} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hα : ContDiffAt ℝ n α t)
    (hlow : (a - b) ^ 2 < α t 0 ^ 2 + α t 1 ^ 2)
    (hhigh : α t 0 ^ 2 + α t 1 ^ 2 < (a + b) ^ 2) :
    ContDiffAt ℝ n (toroidalElevation a b α) t := by
  have hαi := contDiffAt_euclidean.mp hα
  have hxy : ContDiffAt ℝ n (fun s ↦ α s 0 ^ 2 + α s 1 ^ 2) t :=
    ((hαi 0).pow 2).add ((hαi 1).pow 2)
  have hxy_pos : 0 < α t 0 ^ 2 + α t 1 ^ 2 := lt_of_le_of_lt (sq_nonneg _) hlow
  have hr : ContDiffAt ℝ n (fun s ↦ Real.sqrt (α s 0 ^ 2 + α s 1 ^ 2)) t :=
    hxy.sqrt hxy_pos.ne'
  have hinner : ContDiffAt ℝ n (fun s ↦ b ^ 2 - (a - Real.sqrt (α s 0 ^ 2 + α s 1 ^ 2)) ^ 2) t :=
    contDiffAt_const.sub ((contDiffAt_const.sub hr).pow 2)
  set r := Real.sqrt (α t 0 ^ 2 + α t 1 ^ 2)
  have hr_sq : r ^ 2 = α t 0 ^ 2 + α t 1 ^ 2 := Real.sq_sqrt hxy_pos.le
  have hrad : (a - r) ^ 2 < b ^ 2 :=
    (radial_annulus_open_iff hb hba (Real.sqrt_nonneg _)).mp
      ⟨by rwa [hr_sq], by rwa [hr_sq]⟩
  exact hinner.sqrt (sub_pos.mpr hrad).ne'

/-- **Proposition 5.1** (negative branch): under the hypotheses of `contDiffAt_toroidalElevation`,
the negative toroidal elevation $f_2(t) = -f_1(t)$ is also $C^n$ at $t$. -/
theorem contDiffAt_neg_toroidalElevation {n : WithTop ℕ∞} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hα : ContDiffAt ℝ n α t)
    (hlow : (a - b) ^ 2 < α t 0 ^ 2 + α t 1 ^ 2)
    (hhigh : α t 0 ^ 2 + α t 1 ^ 2 < (a + b) ^ 2) :
    ContDiffAt ℝ n (fun s ↦ -toroidalElevation a b α s) t :=
  (contDiffAt_toroidalElevation hb hba hα hlow hhigh).neg

/-- **Theorem 5.2** (positive branch): if $\alpha$ is a $C^3$ plane curve and
$(a - b)^2 < x(t)^2 + y(t)^2 < (a + b)^2$ with $0 < b < a$, then the toroidal space curve
$\gamma(t) = \alpha(t) + f_1(t)\vec{e}_3$ is of class $C^3$ at $t$. -/
theorem contDiffAt_toroidalCurve_pos {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hα : ContDiffAt ℝ 3 α t)
    (hlow : (a - b) ^ 2 < α t 0 ^ 2 + α t 1 ^ 2)
    (hhigh : α t 0 ^ 2 + α t 1 ^ 2 < (a + b) ^ 2) :
    ContDiffAt ℝ 3 (cylindricalCurve α (toroidalElevation a b α)) t :=
  contDiffAt_cylindricalCurve hα (contDiffAt_toroidalElevation hb hba hα hlow hhigh)

/-- **Theorem 5.2** (negative branch): if $\alpha$ is a $C^3$ plane curve and
$(a - b)^2 < x(t)^2 + y(t)^2 < (a + b)^2$ with $0 < b < a$, then the toroidal space curve
$\gamma(t) = \alpha(t) - f_1(t)\vec{e}_3$ is of class $C^3$ at $t$. -/
theorem contDiffAt_toroidalCurve_neg {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hα : ContDiffAt ℝ 3 α t)
    (hlow : (a - b) ^ 2 < α t 0 ^ 2 + α t 1 ^ 2)
    (hhigh : α t 0 ^ 2 + α t 1 ^ 2 < (a + b) ^ 2) :
    ContDiffAt ℝ 3 (cylindricalCurve α (fun s ↦ -toroidalElevation a b α s)) t :=
  contDiffAt_cylindricalCurve hα (contDiffAt_neg_toroidalElevation hb hba hα hlow hhigh)

/-! ### Section 5.2: A Helical Curve over the Torus -/

/-- The toroidal helix $\gamma(t) = (\cos t (a + b \cos(nt)), \sin t (a + b \cos(nt)), b \sin(nt))$
obtained by wrapping a helix onto the torus with major radius $a$, minor radius $b$, and winding
frequency $n$. -/
noncomputable def toroidalHelix (a b n t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![Real.cos t * (a + b * Real.cos (n * t)), Real.sin t * (a + b * Real.cos (n * t)),
    b * Real.sin (n * t)]

/-- Definitional unfolding of `toroidalHelix`. -/
lemma toroidalHelix_def (a b n t : ℝ) :
    toroidalHelix a b n t =
      toLp 2 ![Real.cos t * (a + b * Real.cos (n * t)), Real.sin t * (a + b * Real.cos (n * t)),
        b * Real.sin (n * t)] :=
  rfl

@[simp, grind =]
lemma toroidalHelix_apply_zero (a b n t : ℝ) :
    toroidalHelix a b n t 0 = Real.cos t * (a + b * Real.cos (n * t)) := by
  simp [toroidalHelix_def]

@[simp, grind =]
lemma toroidalHelix_apply_one (a b n t : ℝ) :
    toroidalHelix a b n t 1 = Real.sin t * (a + b * Real.cos (n * t)) := by
  simp [toroidalHelix_def]

@[simp, grind =]
lemma toroidalHelix_apply_two (a b n t : ℝ) :
    toroidalHelix a b n t 2 = b * Real.sin (n * t) := by
  simp [toroidalHelix_def]

/-- Orthogonal projection $\alpha(t) = (\cos t (a + b \cos(nt)), \sin t (a + b \cos(nt)))$ of the
toroidal helix onto the Euclidean plane $\mathbb{E}^2$. -/
noncomputable def toroidalHelixProj (a b n t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![Real.cos t * (a + b * Real.cos (n * t)), Real.sin t * (a + b * Real.cos (n * t))]

/-- Definitional unfolding of `toroidalHelixProj`. -/
lemma toroidalHelixProj_def (a b n t : ℝ) :
    toroidalHelixProj a b n t =
      toLp 2 ![Real.cos t * (a + b * Real.cos (n * t)), Real.sin t * (a + b * Real.cos (n * t))] :=
  rfl

@[simp, grind =]
lemma toroidalHelixProj_apply_zero (a b n t : ℝ) :
    toroidalHelixProj a b n t 0 = Real.cos t * (a + b * Real.cos (n * t)) := by
  simp [toroidalHelixProj_def]

@[simp, grind =]
lemma toroidalHelixProj_apply_one (a b n t : ℝ) :
    toroidalHelixProj a b n t 1 = Real.sin t * (a + b * Real.cos (n * t)) := by
  simp [toroidalHelixProj_def]

/-- The toroidal helix is the cylindrical curve over its planar projection `toroidalHelixProj`
with vertical height function $f(t) = b \sin(nt)$. -/
theorem toroidalHelix_eq_cylindricalCurve (a b n : ℝ) :
    toroidalHelix a b n =
      cylindricalCurve (toroidalHelixProj a b n) (fun t ↦ b * Real.sin (n * t)) := by
  ext t i
  fin_cases i <;> simp

/-- For $0 < b < a$, the toroidal helix lies on the torus $(a - \sqrt{x^2 + y^2})^2 + z^2 = b^2$
for all $t \in \mathbb{R}$. -/
theorem onTorus_toroidalHelix {a b : ℝ} (hb : 0 < b) (hba : b < a) (n t : ℝ) :
    onTorus a b (toroidalHelix a b n t) := by
  have heq : toroidalHelix a b n t = torusParam a b (n * t) t := by
    ext i
    fin_cases i <;> simp [mul_comm]
  rw [heq]
  exact onTorus_torusParam hb hba (n * t) t

/-- Common denominator appearing in the closed-form Cartesian coordinates $(x_\beta, y_\beta,
\tilde{f})$ of the focal curve of the toroidal helix (Section 5.2, lines 347–349). -/
noncomputable def toroidalHelixFocalDenom (a b n t : ℝ) : ℝ :=
  (4 * a ^ 2 * (n ^ 2 - 1) - b ^ 2 * (8 * n ^ 4 + 13 * n ^ 2 + 3)) * Real.cos (n * t) +
    b * (4 * a * (n ^ 4 - 1) - 4 * a * (2 * n ^ 2 + 1) * Real.cos (2 * n * t) +
      b * (n ^ 2 - 1) * Real.cos (3 * n * t))

/-- Definitional unfolding of `toroidalHelixFocalDenom`. -/
lemma toroidalHelixFocalDenom_def (a b n t : ℝ) :
    toroidalHelixFocalDenom a b n t =
      (4 * a ^ 2 * (n ^ 2 - 1) - b ^ 2 * (8 * n ^ 4 + 13 * n ^ 2 + 3)) * Real.cos (n * t) +
        b * (4 * a * (n ^ 4 - 1) - 4 * a * (2 * n ^ 2 + 1) * Real.cos (2 * n * t) +
          b * (n ^ 2 - 1) * Real.cos (3 * n * t)) :=
  rfl

/-- Closed-form $x$-coordinate $x_\beta(t)$ of the generalized focal curve $\beta(t)$ of the
planar projection of the toroidal helix. -/
noncomputable def toroidalHelixGenFocalX (a b n t : ℝ) : ℝ :=
  4 * a * b * n ^ 2 *
      (Real.cos t * (a * (n ^ 2 - 1) - b * (2 * n ^ 2 + 1) * Real.cos (n * t)) +
        3 * b * n * Real.sin t * Real.sin (n * t)) /
    toroidalHelixFocalDenom a b n t

/-- Definitional unfolding of `toroidalHelixGenFocalX`. -/
lemma toroidalHelixGenFocalX_def (a b n t : ℝ) :
    toroidalHelixGenFocalX a b n t =
      4 * a * b * n ^ 2 *
          (Real.cos t * (a * (n ^ 2 - 1) - b * (2 * n ^ 2 + 1) * Real.cos (n * t)) +
            3 * b * n * Real.sin t * Real.sin (n * t)) /
        toroidalHelixFocalDenom a b n t :=
  rfl

/-- Closed-form $y$-coordinate $y_\beta(t)$ of the generalized focal curve $\beta(t)$ of the
planar projection of the toroidal helix. -/
noncomputable def toroidalHelixGenFocalY (a b n t : ℝ) : ℝ :=
  4 * a * b * n ^ 2 *
      (Real.sin t * (a * (n ^ 2 - 1) - b * (2 * n ^ 2 + 1) * Real.cos (n * t)) -
        3 * b * n * Real.cos t * Real.sin (n * t)) /
    toroidalHelixFocalDenom a b n t

/-- Definitional unfolding of `toroidalHelixGenFocalY`. -/
lemma toroidalHelixGenFocalY_def (a b n t : ℝ) :
    toroidalHelixGenFocalY a b n t =
      4 * a * b * n ^ 2 *
          (Real.sin t * (a * (n ^ 2 - 1) - b * (2 * n ^ 2 + 1) * Real.cos (n * t)) -
            3 * b * n * Real.cos t * Real.sin (n * t)) /
        toroidalHelixFocalDenom a b n t :=
  rfl

/-- Closed-form vertical coordinate $\tilde{f}(t)$ of the focal curve $C_\gamma(t) = \beta(t) +
\tilde{f}(t)\vec{e}_3$ of the toroidal helix. -/
noncomputable def toroidalHelixFocalZ (a b n t : ℝ) : ℝ :=
  2 * a * Real.sin (n * t) *
      (-2 * a ^ 2 * (n ^ 2 - 1) + 4 * a * b * (2 * n ^ 2 + 1) * Real.cos (n * t) -
        b ^ 2 * (n ^ 2 - 1) * Real.cos (2 * n * t) + b ^ 2 * (11 * n ^ 2 + 1)) /
    toroidalHelixFocalDenom a b n t

/-- Definitional unfolding of `toroidalHelixFocalZ`. -/
lemma toroidalHelixFocalZ_def (a b n t : ℝ) :
    toroidalHelixFocalZ a b n t =
      2 * a * Real.sin (n * t) *
          (-2 * a ^ 2 * (n ^ 2 - 1) + 4 * a * b * (2 * n ^ 2 + 1) * Real.cos (n * t) -
            b ^ 2 * (n ^ 2 - 1) * Real.cos (2 * n * t) + b ^ 2 * (11 * n ^ 2 + 1)) /
        toroidalHelixFocalDenom a b n t :=
  rfl

/-! #### Rational-Differential Formula for the Focal Curve -/

private lemma hasDerivAt_euclidean3_iff {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt g g' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ g s i) (g' i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ g' =
      ContinuousLinearMap.toSpanSingleton ℝ (g' i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma focalCurve_eq_rational {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t)
    (hW : toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) ≠ 0) :
    let W := fun s ↦ toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
    let u := ‖deriv γ t‖ ^ 2
    let w := ‖W t‖ ^ 2
    let u' := 2 * ⟪deriv (deriv γ) t, deriv γ t⟫
    let w' := 2 * ⟪toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t)), W t⟫
    focalCurve γ t =
      γ t + (u ^ 2 / w) • deriv (deriv γ) t - (u * u' / (2 * w)) • deriv γ t +
        ((3 * w * u' - u * w') / (2 * w * ⟪W t, deriv (deriv (deriv γ)) t⟫)) • W t := by
  intro W u w u' w'
  have hnormW : ‖W t‖ = ‖deriv γ t‖ * ‖InnerProductGeometry.curveNormalAccel γ t‖ :=
    InnerProductGeometry.norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel γ t
  have hnW : ‖W t‖ ≠ 0 := norm_ne_zero_iff.mpr hW
  have hreg : deriv γ t ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_mul] at hnormW
    exact hnW hnormW
  have hacc : InnerProductGeometry.curveNormalAccel γ t ≠ 0 :=
    (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hW
  have hnv : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hna : ‖InnerProductGeometry.curveNormalAccel γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hacc
  have hu_pos : 0 < u := sq_pos_of_ne_zero hnv
  have hw_pos : 0 < w := sq_pos_of_ne_zero hnW
  have hu0 : u ≠ 0 := hu_pos.ne'
  have hw0 : w ≠ 0 := hw_pos.ne'
  have hd1_cd : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hd2_cd : ContDiffAt ℝ 1 (deriv (deriv γ)) t := hd1_cd.derivWithin (m := 1) (by norm_num)
  have hd1 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    (hd1_cd.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv (deriv γ)) (deriv (deriv (deriv γ)) t) t :=
    (hd2_cd.differentiableAt one_ne_zero).hasDerivAt
  let uf : ℝ → ℝ := fun s ↦ ‖deriv γ s‖ ^ 2
  let wf : ℝ → ℝ := fun s ↦ ‖W s‖ ^ 2
  have huf_has : HasDerivAt uf u' t := by
    have h1 : HasDerivAt (fun s ↦ ⟪deriv γ s, deriv γ s⟫)
        (⟪deriv γ t, deriv (deriv γ) t⟫ + ⟪deriv (deriv γ) t, deriv γ t⟫) t :=
      hd1.inner ℝ hd1
    have heq : (fun s ↦ ⟪deriv γ s, deriv γ s⟫) = uf :=
      funext fun s ↦ real_inner_self_eq_norm_sq (deriv γ s)
    have hcomm : ⟪deriv γ t, deriv (deriv γ) t⟫ = ⟪deriv (deriv γ) t, deriv γ t⟫ :=
      real_inner_comm _ _
    rw [heq, hcomm] at h1
    exact h1.congr_deriv (by dsimp only [u']; ring)
  have hW_has : HasDerivAt W (toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t))) t := by
    have h1 := hasDerivAt_euclidean3_iff.mp hd1
    have h2 := hasDerivAt_euclidean3_iff.mp hd2
    refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
    fin_cases i
    · dsimp only [W, Fin.zero_eta, Fin.isValue, cross_apply, Matrix.cons_val_zero]
      exact (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))).congr_deriv (by ring)
    · dsimp only [W, Fin.mk_one, Fin.isValue, cross_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact (((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))).congr_deriv (by ring)
    · dsimp only [W, Fin.reduceFinMk, Fin.isValue, cross_apply, Matrix.cons_val]
      exact (((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).congr_deriv (by ring)
  have hwf_has : HasDerivAt wf w' t := by
    have h1 : HasDerivAt (fun s ↦ ⟪W s, W s⟫)
        (⟪W t, toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t))⟫ +
          ⟪toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t)), W t⟫) t :=
      hW_has.inner ℝ hW_has
    have heq : (fun s ↦ ⟪W s, W s⟫) = wf :=
      funext fun s ↦ real_inner_self_eq_norm_sq (W s)
    have hcomm :
        ⟪W t, toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t))⟫ =
          ⟪toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t)), W t⟫ :=
      real_inner_comm _ _
    rw [heq, hcomm] at h1
    exact h1.congr_deriv (by dsimp only [w']; ring)
  have hc1_ev : focalCurvatureOne γ =ᶠ[nhds t]
      fun s ↦ Real.sqrt (uf s ^ 3) * (Real.sqrt (wf s))⁻¹ := by
    filter_upwards [huf_has.continuousAt.eventually (lt_mem_nhds hu_pos),
      hwf_has.continuousAt.eventually (lt_mem_nhds hw_pos)] with s hus hws
    rw [focalCurvatureOne_def, InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div,
      inv_div, div_eq_mul_inv]
    have hs_v : ‖deriv γ s‖ ^ 3 = Real.sqrt (uf s ^ 3) := by
      rw [← Real.sqrt_sq (pow_nonneg (norm_nonneg (deriv γ s)) 3), ← pow_mul, mul_comm 3 2, pow_mul]
    have hs_w : ‖W s‖ = Real.sqrt (wf s) := (Real.sqrt_sq (norm_nonneg (W s))).symm
    rw [hs_v, hs_w]
  have huf3_has : HasDerivAt (fun s ↦ uf s ^ 3) (3 * u ^ 2 * u') t :=
    (huf_has.pow 3).congr_deriv (by dsimp only [uf]; ring)
  have hsqrt_u3 : HasDerivAt (fun s ↦ Real.sqrt (uf s ^ 3))
      (3 * u ^ 2 * u' / (2 * Real.sqrt (u ^ 3))) t :=
    ((Real.hasDerivAt_sqrt (pow_ne_zero 3 hu0)).comp t huf3_has).congr_deriv (by ring)
  have hsqrt_w : HasDerivAt (fun s ↦ Real.sqrt (wf s)) (w' / (2 * Real.sqrt w)) t :=
    ((Real.hasDerivAt_sqrt hw0).comp t hwf_has).congr_deriv (by ring)
  have hinv_w : HasDerivAt (fun s ↦ (Real.sqrt (wf s))⁻¹)
      (-(w' / (2 * Real.sqrt w)) / Real.sqrt w ^ 2) t :=
    hsqrt_w.inv (Real.sqrt_ne_zero'.mpr hw_pos)
  have hc1_deriv : deriv (focalCurvatureOne γ) t =
      (3 * u ^ 2 * u' / (2 * Real.sqrt (u ^ 3))) * (Real.sqrt w)⁻¹ +
        Real.sqrt (u ^ 3) * (-(w' / (2 * Real.sqrt w)) / Real.sqrt w ^ 2) :=
    ((hsqrt_u3.mul hinv_w).congr_of_eventuallyEq hc1_ev).deriv
  have hsqrt_u3_val : Real.sqrt (u ^ 3) = ‖deriv γ t‖ ^ 3 := by
    rw [← Real.sqrt_sq (pow_nonneg (norm_nonneg (deriv γ t)) 3), ← pow_mul, mul_comm 2 3, pow_mul]
  have hsqrt_w_val : Real.sqrt w = ‖W t‖ := Real.sqrt_sq (norm_nonneg (W t))
  have hc1N : focalCurvatureOne γ t • InnerProductGeometry.principalNormal γ t =
      (u ^ 2 / w) • deriv (deriv γ) t - (u * u' / (2 * w)) • deriv γ t := by
    rw [focalCurvatureOne_def, InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div,
      InnerProductGeometry.principalNormal_def, InnerProductGeometry.curveNormalAccel_def,
      inv_div, smul_smul, smul_sub, smul_smul, smul_smul]
    have hcoeff1 : ‖deriv γ t‖ ^ 3 / ‖W t‖ * ‖InnerProductGeometry.curveNormalAccel γ t‖⁻¹ =
        u ^ 2 / w := by
      have hw_sq : ‖W t‖ ^ 2 = w := rfl
      rw [hnormW] at hw_sq ⊢
      dsimp only [u, w]
      rw [hnormW]
      field_simp [hnv, hna]
    have hcoeff2 :
        ‖deriv γ t‖ ^ 3 / ‖W t‖ * ‖InnerProductGeometry.curveNormalAccel γ t‖⁻¹ *
          ((‖deriv γ t‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) t, deriv γ t⟫) =
        u * u' / (2 * w) := by
      rw [hcoeff1]
      dsimp only [u, u']
      field_simp [hnv, hw0]
    dsimp only [W] at hcoeff1 hcoeff2 ⊢
    rw [hcoeff1] at hcoeff2
    rw [← smul_smul, ← smul_smul, ← InnerProductGeometry.curveNormalAccel_def, smul_smul,
      hcoeff1, hcoeff2]
  have hc2B : focalCurvatureTwo γ t • InnerProductGeometry.curveBinormal γ t =
      ((3 * w * u' - u * w') / (2 * w * ⟪W t, deriv (deriv (deriv γ)) t⟫)) • W t := by
    rw [focalCurvatureTwo_def, InnerProductGeometry.curveBinormal_eq_crossProduct_deriv,
      InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div hγ hreg hacc,
      hc1_deriv, hsqrt_u3_val, hsqrt_w_val, smul_smul]
    congr 1
    have hw_sq : ‖W t‖ ^ 2 = w := rfl
    change _ / (‖deriv γ t‖ * (⟪W t, deriv (deriv (deriv γ)) t⟫ / ‖W t‖ ^ 2)) * ‖W t‖⁻¹ = _
    rw [hw_sq]
    have hu3 : ‖deriv γ t‖ ^ 3 = u * ‖deriv γ t‖ := by
      dsimp only [u]; ring
    rw [hu3]
    field_simp [hnv, hnW, hw0]
    ring
  rw [focalCurve_def, hc1N, hc2B]
  module

/-! #### Explicit Derivatives and Trigonometric Identities for the Toroidal Helix -/

private lemma hasDerivAt_cos_mul (n t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (n * s)) (-Real.sin (n * t) * n) t :=
  (Real.hasDerivAt_cos (n * t)).comp t (by simpa using (hasDerivAt_id t).const_mul n)

private lemma hasDerivAt_sin_mul (n t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (n * s)) (Real.cos (n * t) * n) t :=
  (Real.hasDerivAt_sin (n * t)).comp t (by simpa using (hasDerivAt_id t).const_mul n)

private lemma hasDerivAt_toroidalRadius (a b n t : ℝ) :
    HasDerivAt (fun s ↦ a + b * Real.cos (n * s)) (-b * n * Real.sin (n * t)) t :=
  (((hasDerivAt_cos_mul n t).const_mul b).const_add a).congr_deriv (by ring)

private lemma hasDerivAt_toroidalHelix_first (a b n t : ℝ) :
    HasDerivAt (toroidalHelix a b n)
      (toLp 2
        ![-Real.sin t * (a + b * Real.cos (n * t)) - b * n * Real.cos t * Real.sin (n * t),
          Real.cos t * (a + b * Real.cos (n * t)) - b * n * Real.sin t * Real.sin (n * t),
          b * n * Real.cos (n * t)]) t := by
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [toroidalHelix, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact ((Real.hasDerivAt_cos t).mul (hasDerivAt_toroidalRadius a b n t)).congr_deriv (by ring)
  · dsimp only [toroidalHelix, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact ((Real.hasDerivAt_sin t).mul (hasDerivAt_toroidalRadius a b n t)).congr_deriv (by ring)
  · dsimp only [toroidalHelix, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact ((hasDerivAt_sin_mul n t).const_mul b).congr_deriv (by ring)

private lemma deriv_toroidalHelix_eq (a b n t : ℝ) :
    deriv (toroidalHelix a b n) t =
      toLp 2
        ![-Real.sin t * (a + b * Real.cos (n * t)) - b * n * Real.cos t * Real.sin (n * t),
          Real.cos t * (a + b * Real.cos (n * t)) - b * n * Real.sin t * Real.sin (n * t),
          b * n * Real.cos (n * t)] :=
  (hasDerivAt_toroidalHelix_first a b n t).deriv

private lemma hasDerivAt_toroidalHelix_second (a b n t : ℝ) :
    HasDerivAt (deriv (toroidalHelix a b n))
      (toLp 2
        ![-Real.cos t * (a + b * Real.cos (n * t)) + 2 * b * n * Real.sin t * Real.sin (n * t) -
            b * n ^ 2 * Real.cos t * Real.cos (n * t),
          -Real.sin t * (a + b * Real.cos (n * t)) - 2 * b * n * Real.cos t * Real.sin (n * t) -
            b * n ^ 2 * Real.sin t * Real.cos (n * t),
          -b * n ^ 2 * Real.sin (n * t)]) t := by
  have heq : deriv (toroidalHelix a b n) = fun s ↦
      toLp 2
        ![-Real.sin s * (a + b * Real.cos (n * s)) - b * n * Real.cos s * Real.sin (n * s),
          Real.cos s * (a + b * Real.cos (n * s)) - b * n * Real.sin s * Real.sin (n * s),
          b * n * Real.cos (n * s)] :=
    funext (deriv_toroidalHelix_eq a b n)
  rw [heq]
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have h1 := ((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_toroidalRadius a b n t)).sub
      (((Real.hasDerivAt_cos t).const_mul (b * n)).mul (hasDerivAt_sin_mul n t))
    refine h1.congr_deriv ?_
    dsimp only [Pi.neg_apply]
    ring
  · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := ((Real.hasDerivAt_cos t).mul (hasDerivAt_toroidalRadius a b n t)).sub
      (((Real.hasDerivAt_sin t).const_mul (b * n)).mul (hasDerivAt_sin_mul n t))
    exact h1.congr_deriv (by ring)
  · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact ((hasDerivAt_cos_mul n t).const_mul (b * n)).congr_deriv (by ring)

private lemma deriv_deriv_toroidalHelix_eq (a b n t : ℝ) :
    deriv (deriv (toroidalHelix a b n)) t =
      toLp 2
        ![-Real.cos t * (a + b * Real.cos (n * t)) + 2 * b * n * Real.sin t * Real.sin (n * t) -
            b * n ^ 2 * Real.cos t * Real.cos (n * t),
          -Real.sin t * (a + b * Real.cos (n * t)) - 2 * b * n * Real.cos t * Real.sin (n * t) -
            b * n ^ 2 * Real.sin t * Real.cos (n * t),
          -b * n ^ 2 * Real.sin (n * t)] :=
  (hasDerivAt_toroidalHelix_second a b n t).deriv

private lemma deriv_deriv_deriv_toroidalHelix_eq (a b n t : ℝ) :
    deriv (deriv (deriv (toroidalHelix a b n))) t =
      toLp 2
        ![Real.sin t * (a + b * Real.cos (n * t)) + 3 * b * n * Real.cos t * Real.sin (n * t) +
            3 * b * n ^ 2 * Real.sin t * Real.cos (n * t) +
            b * n ^ 3 * Real.cos t * Real.sin (n * t),
          -Real.cos t * (a + b * Real.cos (n * t)) + 3 * b * n * Real.sin t * Real.sin (n * t) -
            3 * b * n ^ 2 * Real.cos t * Real.cos (n * t) +
            b * n ^ 3 * Real.sin t * Real.sin (n * t),
          -b * n ^ 3 * Real.cos (n * t)] := by
  have heq : deriv (deriv (toroidalHelix a b n)) = fun s ↦
      toLp 2
        ![-Real.cos s * (a + b * Real.cos (n * s)) + 2 * b * n * Real.sin s * Real.sin (n * s) -
            b * n ^ 2 * Real.cos s * Real.cos (n * s),
          -Real.sin s * (a + b * Real.cos (n * s)) - 2 * b * n * Real.cos s * Real.sin (n * s) -
            b * n ^ 2 * Real.sin s * Real.cos (n * s),
          -b * n ^ 2 * Real.sin (n * s)] :=
    funext (deriv_deriv_toroidalHelix_eq a b n)
  rw [heq]
  refine (hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_).deriv
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have h1 := (((Real.hasDerivAt_cos t).neg.mul (hasDerivAt_toroidalRadius a b n t)).add
      (((Real.hasDerivAt_sin t).const_mul (2 * b * n)).mul (hasDerivAt_sin_mul n t))).sub
      (((Real.hasDerivAt_cos t).const_mul (b * n ^ 2)).mul (hasDerivAt_cos_mul n t))
    refine h1.congr_deriv ?_
    dsimp only [Pi.neg_apply]
    ring
  · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := (((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_toroidalRadius a b n t)).sub
      (((Real.hasDerivAt_cos t).const_mul (2 * b * n)).mul (hasDerivAt_sin_mul n t))).sub
      (((Real.hasDerivAt_sin t).const_mul (b * n ^ 2)).mul (hasDerivAt_cos_mul n t))
    refine h1.congr_deriv ?_
    dsimp only [Pi.neg_apply]
    ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact ((hasDerivAt_sin_mul n t).const_mul (-b * n ^ 2)).congr_deriv (by ring)

private lemma contDiffAt_toroidalHelix (a b n t : ℝ) :
    ContDiffAt ℝ 3 (toroidalHelix a b n) t := by
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  have hcos_t : ContDiffAt ℝ 3 Real.cos t := Real.contDiff_cos.contDiffAt
  have hsin_t : ContDiffAt ℝ 3 Real.sin t := Real.contDiff_sin.contDiffAt
  have hnt : ContDiffAt ℝ 3 (fun s ↦ n * s) t := contDiffAt_const.mul contDiffAt_id
  have hcos_nt : ContDiffAt ℝ 3 (fun s ↦ Real.cos (n * s)) t :=
    Real.contDiff_cos.contDiffAt.comp t hnt
  have hsin_nt : ContDiffAt ℝ 3 (fun s ↦ Real.sin (n * s)) t :=
    Real.contDiff_sin.contDiffAt.comp t hnt
  fin_cases i
  · dsimp only [toroidalHelix, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact hcos_t.mul (contDiffAt_const.add (contDiffAt_const.mul hcos_nt))
  · dsimp only [toroidalHelix, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hsin_t.mul (contDiffAt_const.add (contDiffAt_const.mul hcos_nt))
  · dsimp only [toroidalHelix, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact contDiffAt_const.mul hsin_nt

private lemma toroidalHelix_u_eq (a b n t : ℝ) :
    ‖deriv (toroidalHelix a b n) t‖ ^ 2 =
      (a + b * Real.cos (n * t)) ^ 2 + b ^ 2 * n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq, deriv_toroidalHelix_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    ((a + b * Real.cos (n * t)) ^ 2 + (b * n * Real.sin (n * t)) ^ 2) *
      Real.cos_sq_add_sin_sq t +
    (b ^ 2 * n ^ 2) * Real.cos_sq_add_sin_sq (n * t)

private lemma toroidalHelix_u_deriv_eq (a b n t : ℝ) :
    2 * ⟪deriv (deriv (toroidalHelix a b n)) t, deriv (toroidalHelix a b n) t⟫ =
      -2 * b * n * Real.sin (n * t) * (a + b * Real.cos (n * t)) := by
  rw [inner_fin3_eq, deriv_toroidalHelix_eq, deriv_deriv_toroidalHelix_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (-2 * b * n * Real.sin (n * t) * (a + b * Real.cos (n * t)) +
      2 * b ^ 2 * n ^ 3 * Real.sin (n * t) * Real.cos (n * t)) * Real.cos_sq_add_sin_sq t

private lemma toroidalHelix_cross_eq (a b n t : ℝ) :
    toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
        ofLp (deriv (deriv (toroidalHelix a b n)) t)) =
      toLp 2
        ![b * n * (Real.sin t * (Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) -
            Real.cos t * (n * Real.sin (n * t) * (a - b * Real.cos (n * t)))),
          b * n * (-Real.cos t * (Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) -
            Real.sin t * (n * Real.sin (n * t) * (a - b * Real.cos (n * t)))),
          (a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
            2 * b ^ 2 * n ^ 2 * Real.sin (n * t) ^ 2] := by
  rw [deriv_toroidalHelix_eq, deriv_deriv_toroidalHelix_eq]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (b ^ 2 * n ^ 3 * Real.sin t) * Real.cos_sq_add_sin_sq (n * t)
  · simp only [Fin.mk_one, Fin.isValue, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val]
    linear_combination (-b ^ 2 * n ^ 3 * Real.cos t) * Real.cos_sq_add_sin_sq (n * t)
  · simp only [Fin.reduceFinMk, Fin.isValue, cross_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination
      ((a + b * Real.cos (n * t)) ^ 2 +
        b * n ^ 2 * Real.cos (n * t) * (a + b * Real.cos (n * t)) +
        2 * b ^ 2 * n ^ 2 * Real.sin (n * t) ^ 2) * Real.cos_sq_add_sin_sq t

private noncomputable def toroidalHelixWsq (a b n t : ℝ) : ℝ :=
  b ^ 2 * n ^ 2 * ((Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) ^ 2 +
    n ^ 2 * (1 - Real.cos (n * t) ^ 2) * (a - b * Real.cos (n * t)) ^ 2) +
    ((a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
      2 * b ^ 2 * n ^ 2 * (1 - Real.cos (n * t) ^ 2)) ^ 2

private lemma toroidalHelixWsq_def (a b n t : ℝ) :
    toroidalHelixWsq a b n t =
      b ^ 2 * n ^ 2 * ((Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) ^ 2 +
        n ^ 2 * (1 - Real.cos (n * t) ^ 2) * (a - b * Real.cos (n * t)) ^ 2) +
        ((a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
          2 * b ^ 2 * n ^ 2 * (1 - Real.cos (n * t) ^ 2)) ^ 2 :=
  rfl

private lemma toroidalHelix_w_eq (a b n t : ℝ) :
    ‖toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
        ofLp (deriv (deriv (toroidalHelix a b n)) t))‖ ^ 2 =
      toroidalHelixWsq a b n t := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq, toroidalHelix_cross_eq, toroidalHelixWsq_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← sq]
  set p := Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2
  set q := n * Real.sin (n * t) * (a - b * Real.cos (n * t))
  have h1 :
      (b * n * (Real.sin t * p - Real.cos t * q)) ^ 2 +
        (b * n * (-Real.cos t * p - Real.sin t * q)) ^ 2 +
        ((a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
          2 * b ^ 2 * n ^ 2 * Real.sin (n * t) ^ 2) ^ 2 =
      b ^ 2 * n ^ 2 * (p ^ 2 + q ^ 2) +
        ((a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
          2 * b ^ 2 * n ^ 2 * Real.sin (n * t) ^ 2) ^ 2 := by
    linear_combination (b ^ 2 * n ^ 2 * (p ^ 2 + q ^ 2)) * Real.cos_sq_add_sin_sq t
  rw [h1]
  dsimp only [p, q]
  have hs2 : Real.sin (n * t) ^ 2 = 1 - Real.cos (n * t) ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq (n * t)
  calc
    b ^ 2 * n ^ 2 * ((Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) ^ 2 +
        (n * Real.sin (n * t) * (a - b * Real.cos (n * t))) ^ 2) +
        ((a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
          2 * b ^ 2 * n ^ 2 * Real.sin (n * t) ^ 2) ^ 2
      = b ^ 2 * n ^ 2 * ((Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) ^ 2 +
          n ^ 2 * Real.sin (n * t) ^ 2 * (a - b * Real.cos (n * t)) ^ 2) +
          ((a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
            2 * b ^ 2 * n ^ 2 * Real.sin (n * t) ^ 2) ^ 2 := by ring
    _ = _ := by rw [hs2]

private lemma toroidalHelixWsq_ne_zero {a b n t : ℝ}
    (hcross : toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
      ofLp (deriv (deriv (toroidalHelix a b n)) t)) ≠ 0) :
    toroidalHelixWsq a b n t ≠ 0 := by
  rw [← toroidalHelix_w_eq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hcross)

private lemma toroidalHelix_w_deriv_eq (a b n t : ℝ) :
    2 * ⟪toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
          ofLp (deriv (deriv (deriv (toroidalHelix a b n))) t)),
        toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
          ofLp (deriv (deriv (toroidalHelix a b n)) t))⟫ =
      -(a * b ^ 3 * n * Real.cos (n * t) ^ 2 * Real.sin (n * t) * 12) -
        a * b ^ 3 * n ^ 3 * Real.sin (n * t) * 8 -
        a * b ^ 3 * n ^ 5 * Real.sin (n * t) * 4 -
        a ^ 2 * b ^ 2 * n * Real.cos (n * t) * Real.sin (n * t) * 12 -
        a ^ 2 * b ^ 2 * n ^ 3 * Real.cos (n * t) * Real.sin (n * t) * 6 -
        a ^ 3 * b * n * Real.sin (n * t) * 4 -
        a ^ 3 * b * n ^ 3 * Real.sin (n * t) * 2 -
        b ^ 4 * n * Real.cos (n * t) ^ 3 * Real.sin (n * t) * 4 -
        b ^ 4 * n ^ 3 * Real.cos (n * t) * Real.sin (n * t) * 8 +
        b ^ 4 * n ^ 3 * Real.cos (n * t) ^ 3 * Real.sin (n * t) * 4 +
        b ^ 4 * n ^ 5 * Real.cos (n * t) * Real.sin (n * t) * 2 := by
  rw [inner_fin3_eq, toroidalHelix_cross_eq, deriv_toroidalHelix_eq,
    deriv_deriv_deriv_toroidalHelix_eq]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hct2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq t
  have hs3 : Real.sin (n * t) ^ 3 = Real.sin (n * t) * (1 - Real.cos (n * t) ^ 2) := by
    linear_combination Real.sin (n * t) * Real.cos_sq_add_sin_sq (n * t)
  ring_nf
  rw [hct2, hs3]
  ring

private lemma toroidalHelixFocalDenom_poly (a b n t : ℝ) :
    toroidalHelixFocalDenom a b n t =
      (4 * a ^ 2 * (n ^ 2 - 1) - b ^ 2 * (8 * n ^ 4 + 13 * n ^ 2 + 3)) * Real.cos (n * t) +
        b * (4 * a * (n ^ 4 - 1) - 4 * a * (2 * n ^ 2 + 1) * (2 * Real.cos (n * t) ^ 2 - 1) +
          b * (n ^ 2 - 1) * (4 * Real.cos (n * t) ^ 3 - 3 * Real.cos (n * t))) := by
  rw [toroidalHelixFocalDenom_def, mul_assoc 2 n t, mul_assoc 3 n t,
    Real.cos_two_mul, Real.cos_three_mul]

private lemma cos_two_mul_mul (n t : ℝ) :
    Real.cos (2 * n * t) = 2 * Real.cos (n * t) ^ 2 - 1 := by
  rw [mul_assoc 2 n t, Real.cos_two_mul]

private lemma toroidalHelix_inner_cross_third_eq (a b n t : ℝ) :
    ⟪toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
          ofLp (deriv (deriv (toroidalHelix a b n)) t)),
        deriv (deriv (deriv (toroidalHelix a b n))) t⟫ =
      -(b * n / 4) * toroidalHelixFocalDenom a b n t := by
  rw [inner_fin3_eq, toroidalHelix_cross_eq, deriv_deriv_deriv_toroidalHelix_eq,
    toroidalHelixFocalDenom_poly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hct2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq t
  have hs2 : Real.sin (n * t) ^ 2 = 1 - Real.cos (n * t) ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq (n * t)
  ring_nf
  rw [hct2, hs2]
  ring

private lemma toroidalHelix_cross_zero (a b n t : ℝ) :
    (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
        ofLp (deriv (deriv (toroidalHelix a b n)) t)) 0 =
      b * n * (Real.sin t * (Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) -
        Real.cos t * (n * Real.sin (n * t) * (a - b * Real.cos (n * t)))) :=
  congrArg (fun v ↦ v 0) (toroidalHelix_cross_eq a b n t)

/-- Closed-form $x$-coordinate $x_\beta(t)$ of the generalized focal curve $\beta(t)$ of the
planar projection $\alpha(t)$ of the toroidal helix (Section 5.2, Eq. for $x_\beta$). -/
theorem generalizedFocalCurve_toroidalHelixProj_zero {a b n t : ℝ}
    (_ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hcross : toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
      ofLp (deriv (deriv (toroidalHelix a b n)) t)) ≠ 0)
    (hdenom : toroidalHelixFocalDenom a b n t ≠ 0) :
    generalizedFocalCurve (toroidalHelixProj a b n) (fun s ↦ b * Real.sin (n * s)) t 0 =
      toroidalHelixGenFocalX a b n t := by
  rw [generalizedFocalCurve_def, ← toroidalHelix_eq_cylindricalCurve, projPlane_apply_zero,
    focalCurve_eq_rational (contDiffAt_toroidalHelix a b n t) hcross,
    toroidalHelixGenFocalX_def]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [toroidalHelix_u_eq, toroidalHelix_u_deriv_eq, toroidalHelix_w_eq, toroidalHelix_w_deriv_eq,
    toroidalHelix_inner_cross_third_eq, toroidalHelix_apply_zero, toroidalHelix_cross_zero,
    deriv_toroidalHelix_eq, deriv_deriv_toroidalHelix_eq]
  simp only [Matrix.cons_val_zero]
  have hWsq : toroidalHelixWsq a b n t ≠ 0 := toroidalHelixWsq_ne_zero hcross
  set D := toroidalHelixFocalDenom a b n t with hD_def
  set Wsq := toroidalHelixWsq a b n t with hWsq_def
  set P0 := Real.cos t * (a + b * Real.cos (n * t)) with hP0_def
  set V0 := -Real.sin t * (a + b * Real.cos (n * t)) -
    b * n * Real.cos t * Real.sin (n * t) with hV0_def
  set A0 := -Real.cos t * (a + b * Real.cos (n * t)) + 2 * b * n * Real.sin t * Real.sin (n * t) -
    b * n ^ 2 * Real.cos t * Real.cos (n * t) with hA0_def
  set W0 := b * n * (Real.sin t * (Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) -
    Real.cos t * (n * Real.sin (n * t) * (a - b * Real.cos (n * t)))) with hW0_def
  clear_value P0 V0 A0 W0 Wsq D
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : n ≠ 0 := hn.ne'
  field_simp [hWsq, hdenom, hb0, hn0]
  rw [hP0_def, hV0_def, hA0_def, hW0_def, hWsq_def, toroidalHelixWsq_def, hD_def,
    toroidalHelixFocalDenom_poly]
  have hsc : Real.cos (n * t) ^ 2 + Real.sin (n * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (n * t)
  generalize Real.cos (n * t) = c, Real.sin (n * t) = s, Real.cos t = ct, Real.sin t = st at *
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hsc
  ring_nf
  rw [hs2]
  ring

private lemma toroidalHelix_cross_one (a b n t : ℝ) :
    (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
        ofLp (deriv (deriv (toroidalHelix a b n)) t)) 1 =
      b * n * (-Real.cos t * (Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) -
        Real.sin t * (n * Real.sin (n * t) * (a - b * Real.cos (n * t)))) :=
  congrArg (fun v ↦ v 1) (toroidalHelix_cross_eq a b n t)

private lemma toroidalHelix_cross_two (a b n t : ℝ) :
    (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
        ofLp (deriv (deriv (toroidalHelix a b n)) t)) 2 =
      (a + b * Real.cos (n * t)) * (a + b * (n ^ 2 + 1) * Real.cos (n * t)) +
        2 * b ^ 2 * n ^ 2 * (1 - Real.cos (n * t) ^ 2) := by
  have h := congrArg (fun v ↦ v 2) (toroidalHelix_cross_eq a b n t)
  simp only [Matrix.cons_val] at h
  have hs2 : Real.sin (n * t) ^ 2 = 1 - Real.cos (n * t) ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq (n * t)
  rwa [hs2] at h

/-- Closed-form $y$-coordinate $y_\beta(t)$ of the generalized focal curve $\beta(t)$ of the
planar projection $\alpha(t)$ of the toroidal helix (Section 5.2, Eq. for $y_\beta$). -/
theorem generalizedFocalCurve_toroidalHelixProj_one {a b n t : ℝ}
    (_ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hcross : toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
      ofLp (deriv (deriv (toroidalHelix a b n)) t)) ≠ 0)
    (hdenom : toroidalHelixFocalDenom a b n t ≠ 0) :
    generalizedFocalCurve (toroidalHelixProj a b n) (fun s ↦ b * Real.sin (n * s)) t 1 =
      toroidalHelixGenFocalY a b n t := by
  rw [generalizedFocalCurve_def, ← toroidalHelix_eq_cylindricalCurve, projPlane_apply_one,
    focalCurve_eq_rational (contDiffAt_toroidalHelix a b n t) hcross,
    toroidalHelixGenFocalY_def]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [toroidalHelix_u_eq, toroidalHelix_u_deriv_eq, toroidalHelix_w_eq, toroidalHelix_w_deriv_eq,
    toroidalHelix_inner_cross_third_eq, toroidalHelix_apply_one, toroidalHelix_cross_one,
    deriv_toroidalHelix_eq, deriv_deriv_toroidalHelix_eq]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hWsq : toroidalHelixWsq a b n t ≠ 0 := toroidalHelixWsq_ne_zero hcross
  set D := toroidalHelixFocalDenom a b n t with hD_def
  set Wsq := toroidalHelixWsq a b n t with hWsq_def
  set P1 := Real.sin t * (a + b * Real.cos (n * t)) with hP1_def
  set V1 := Real.cos t * (a + b * Real.cos (n * t)) -
    b * n * Real.sin t * Real.sin (n * t) with hV1_def
  set A1 := -Real.sin t * (a + b * Real.cos (n * t)) - 2 * b * n * Real.cos t * Real.sin (n * t) -
    b * n ^ 2 * Real.sin t * Real.cos (n * t) with hA1_def
  set W1 := b * n * (-Real.cos t * (Real.cos (n * t) * (a + b * Real.cos (n * t)) + b * n ^ 2) -
    Real.sin t * (n * Real.sin (n * t) * (a - b * Real.cos (n * t)))) with hW1_def
  clear_value P1 V1 A1 W1 Wsq D
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : n ≠ 0 := hn.ne'
  field_simp [hWsq, hdenom, hb0, hn0]
  rw [hP1_def, hV1_def, hA1_def, hW1_def, hWsq_def, toroidalHelixWsq_def, hD_def,
    toroidalHelixFocalDenom_poly]
  have hsc : Real.cos (n * t) ^ 2 + Real.sin (n * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (n * t)
  generalize Real.cos (n * t) = c, Real.sin (n * t) = s, Real.cos t = ct, Real.sin t = st at *
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hsc
  ring_nf
  rw [hs2]
  ring

/-- Closed-form vertical coordinate $\tilde{f}(t)$ of the focal curve $C_\gamma(t) = \beta(t) +
\tilde{f}(t)\vec{e}_3$ of the toroidal helix (Section 5.2, Eq. for $\tilde{f}(t)$). -/
theorem focalElevation_toroidalHelixProj {a b n t : ℝ}
    (_ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hcross : toLp 2 (ofLp (deriv (toroidalHelix a b n) t) ⨯₃
      ofLp (deriv (deriv (toroidalHelix a b n)) t)) ≠ 0)
    (hdenom : toroidalHelixFocalDenom a b n t ≠ 0) :
    focalElevation (toroidalHelixProj a b n) (fun s ↦ b * Real.sin (n * s)) t =
      toroidalHelixFocalZ a b n t := by
  rw [focalElevation_def, ← toroidalHelix_eq_cylindricalCurve,
    focalCurve_eq_rational (contDiffAt_toroidalHelix a b n t) hcross,
    toroidalHelixFocalZ_def]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [toroidalHelix_u_eq, toroidalHelix_u_deriv_eq, toroidalHelix_w_eq, toroidalHelix_w_deriv_eq,
    toroidalHelix_inner_cross_third_eq, toroidalHelix_apply_two, toroidalHelix_cross_two,
    deriv_toroidalHelix_eq, deriv_deriv_toroidalHelix_eq, cos_two_mul_mul]
  simp only [Matrix.cons_val]
  have hWsq : toroidalHelixWsq a b n t ≠ 0 := toroidalHelixWsq_ne_zero hcross
  set D := toroidalHelixFocalDenom a b n t with hD_def
  set Wsq := toroidalHelixWsq a b n t with hWsq_def
  clear_value Wsq D
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : n ≠ 0 := hn.ne'
  field_simp [hWsq, hdenom, hb0, hn0]
  rw [hWsq_def, toroidalHelixWsq_def, hD_def, toroidalHelixFocalDenom_poly]
  generalize Real.cos (n * t) = c, Real.sin (n * t) = s at *
  ring

end Papers.arxiv_2410_13476
