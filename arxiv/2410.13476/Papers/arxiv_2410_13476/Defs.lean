module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Dinkova, R. P. Encheva, A. A. Ali,
   "Focal Curves of Closed Toroidal Curves", arXiv:2410.13476 (v2),
   https://arxiv.org/abs/2410.13476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.Euclidean.PlanarCurve

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Core Definitions and Cylindrical Calculus for Cylindrical and Focal Curves

This module defines the Euclidean plane embedding into $\mathbb{E}^3$, right generalized
cylindrical curves $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ over a planar curve $\alpha$, focal
curvatures $c_1(t), c_2(t)$, focal curves $C_\gamma(t)$, generalized focal curves $\beta(t)$,
and establishes the derivative and cross-product calculus identities used throughout the
formalization of Dinkova, Encheva, and Ali (`arXiv:2410.13476v2`).

## Main declarations

- `Papers.arxiv_2410_13476.embedPlane`, `Papers.arxiv_2410_13476.projPlane`,
  `Papers.arxiv_2410_13476.e3`: canonical horizontal embedding $\mathbb{E}^2 \hookrightarrow
  \mathbb{E}^3$, orthogonal projection $\mathbb{E}^3 \to \mathbb{E}^2$, and vertical unit basis
  vector $\vec{e}_3 = (0, 0, 1)$.
- `Papers.arxiv_2410_13476.cylindricalCurve`: cylindrical curve
  $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ over a plane curve $\alpha$ with height function $f$.
- `Papers.arxiv_2410_13476.focalCurvatureOne`, `Papers.arxiv_2410_13476.focalCurvatureTwo`,
  `Papers.arxiv_2410_13476.focalCurve`, `Papers.arxiv_2410_13476.generalizedFocalCurve`,
  `Papers.arxiv_2410_13476.focalElevation`: focal curvatures $c_1, c_2$, focal curve $C_\gamma$,
  generalized focal curve $\beta$, and vertical coordinate $\tilde{f}$.
- `Papers.arxiv_2410_13476.cross_cylindrical_deriv`,
  `Papers.arxiv_2410_13476.norm_sq_cross_cylindrical_deriv`,
  `Papers.arxiv_2410_13476.inner_cross_cylindrical_third_deriv`: cross-product and scalar
  triple-product identities for cylindrical curves.

## Source correspondence

- Section 2.1:
  `embedPlane`, `projPlane`, `e3`, `planarSignedCurvature_eq_inner_rot90`.
- Section 2.2:
  `focalCurvatureOne`, `focalCurvatureTwo`, `focalCurve`.
- Section 2.3:
  `cylindricalCurve`.
- Section 4:
  `generalizedFocalCurve`, `focalElevation`, `cross_cylindrical_deriv`,
  `norm_sq_cross_cylindrical_deriv`, `inner_cross_cylindrical_third_deriv`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 4.1 Eqs. (9)/(11) and
Theorem 4.2 Eq. (12)).
-/

public section

open Filter Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_13476

/-! ### Plane Embedding, Projection, and Vertical Unit Vector -/

/-- Canonical embedding of the Euclidean plane $\mathbb{E}^2$ into the $xy$-plane of
$\mathbb{E}^3$ given by $(x, y) \mapsto (x, y, 0)$. -/
noncomputable def embedPlane (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![p 0, p 1, 0]

/-- Definitional unfolding of `embedPlane`. -/
lemma embedPlane_def (p : EuclideanSpace ℝ (Fin 2)) :
    embedPlane p = toLp 2 ![p 0, p 1, 0] := by
  rfl

@[simp, grind =]
lemma embedPlane_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : embedPlane p 0 = p 0 := by
  simp [embedPlane_def]

@[simp, grind =]
lemma embedPlane_apply_one (p : EuclideanSpace ℝ (Fin 2)) : embedPlane p 1 = p 1 := by
  simp [embedPlane_def]

@[simp, grind =]
lemma embedPlane_apply_two (p : EuclideanSpace ℝ (Fin 2)) : embedPlane p 2 = 0 := by
  simp [embedPlane_def]

/-- Orthogonal projection of $\mathbb{E}^3$ onto the $xy$-plane $\mathbb{E}^2$ given by
$(x, y, z) \mapsto (x, y)$. -/
noncomputable def projPlane (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![v 0, v 1]

/-- Definitional unfolding of `projPlane`. -/
lemma projPlane_def (v : EuclideanSpace ℝ (Fin 3)) :
    projPlane v = toLp 2 ![v 0, v 1] := by
  rfl

@[simp, grind =]
lemma projPlane_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : projPlane v 0 = v 0 := by
  simp [projPlane_def]

@[simp, grind =]
lemma projPlane_apply_one (v : EuclideanSpace ℝ (Fin 3)) : projPlane v 1 = v 1 := by
  simp [projPlane_def]

/-- The third standard unit basis vector $\vec{e}_3 = (0, 0, 1) \in \mathbb{E}^3$. -/
noncomputable def e3 : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![0, 0, 1]

/-- Definitional unfolding of `e3`. -/
lemma e3_def : e3 = toLp 2 ![0, 0, 1] := by
  rfl

@[simp, grind =]
lemma e3_apply_zero : e3 0 = 0 := by
  simp [e3_def]

@[simp, grind =]
lemma e3_apply_one : e3 1 = 0 := by
  simp [e3_def]

@[simp, grind =]
lemma e3_apply_two : e3 2 = 1 := by
  simp [e3_def]

@[simp]
lemma embedPlane_zero : embedPlane 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma embedPlane_add (p q : EuclideanSpace ℝ (Fin 2)) :
    embedPlane (p + q) = embedPlane p + embedPlane q := by
  ext i; fin_cases i <;> simp

@[simp]
lemma embedPlane_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    embedPlane (p - q) = embedPlane p - embedPlane q := by
  ext i; fin_cases i <;> simp

@[simp]
lemma embedPlane_neg (p : EuclideanSpace ℝ (Fin 2)) :
    embedPlane (-p) = -embedPlane p := by
  ext i; fin_cases i <;> simp

@[simp]
lemma embedPlane_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    embedPlane (c • p) = c • embedPlane p := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_zero : projPlane 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_add (u v : EuclideanSpace ℝ (Fin 3)) :
    projPlane (u + v) = projPlane u + projPlane v := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    projPlane (u - v) = projPlane u - projPlane v := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_neg (u : EuclideanSpace ℝ (Fin 3)) :
    projPlane (-u) = -projPlane u := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    projPlane (c • u) = c • projPlane u := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_embedPlane (p : EuclideanSpace ℝ (Fin 2)) :
    projPlane (embedPlane p) = p := by
  ext i; fin_cases i <;> simp

@[simp]
lemma projPlane_e3 : projPlane e3 = 0 := by
  ext i; fin_cases i <;> simp

/-- Orthogonal decomposition of any vector in $\mathbb{E}^3$ into its planar projection and its
vertical component along $\vec{e}_3$. -/
lemma embedPlane_projPlane_add_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    embedPlane (projPlane v) + v 2 • e3 = v := by
  ext i; fin_cases i <;> simp

private lemma inner_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

@[simp]
lemma inner_embedPlane (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪embedPlane p, embedPlane q⟫ = ⟪p, q⟫ := by
  rw [inner_fin3, inner_fin2]; simp

@[simp]
lemma norm_embedPlane (p : EuclideanSpace ℝ (Fin 2)) :
    ‖embedPlane p‖ = ‖p‖ := by
  have hsq : ‖embedPlane p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_embedPlane]
  nlinarith [norm_nonneg (embedPlane p), norm_nonneg p]

@[simp]
lemma norm_e3 : ‖e3‖ = 1 := by
  have hsq : ‖e3‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin3]; simp
  nlinarith [norm_nonneg e3]

@[simp]
lemma inner_embedPlane_e3 (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪embedPlane p, e3⟫ = 0 := by
  rw [inner_fin3]; simp

@[simp]
lemma inner_e3_embedPlane (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪e3, embedPlane p⟫ = 0 := by
  rw [real_inner_comm, inner_embedPlane_e3]

/-! ### Cylindrical Curves and Focal Curves -/

/-- The cylindrical space curve $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ lying on the right
generalized cylinder over the plane curve $\alpha$ with vertical height function $f$. -/
noncomputable def cylindricalCurve (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  embedPlane (α t) + f t • e3

/-- Definitional unfolding of `cylindricalCurve`. -/
lemma cylindricalCurve_def (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    cylindricalCurve α f t = embedPlane (α t) + f t • e3 := by
  rfl

@[simp, grind =]
lemma cylindricalCurve_apply_zero (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    cylindricalCurve α f t 0 = α t 0 := by
  simp [cylindricalCurve_def]

@[simp, grind =]
lemma cylindricalCurve_apply_one (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    cylindricalCurve α f t 1 = α t 1 := by
  simp [cylindricalCurve_def]

@[simp, grind =]
lemma cylindricalCurve_apply_two (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    cylindricalCurve α f t 2 = f t := by
  simp [cylindricalCurve_def]

@[simp]
lemma projPlane_cylindricalCurve (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    projPlane (cylindricalCurve α f t) = α t := by
  simp [cylindricalCurve_def]

/-- The first focal curvature $c_1(t) = \varkappa_\gamma(t)^{-1}$ of a space curve $\gamma$. -/
noncomputable def focalCurvatureOne (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (InnerProductGeometry.frenetCurvature γ t)⁻¹

/-- Definitional unfolding of `focalCurvatureOne`. -/
lemma focalCurvatureOne_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    focalCurvatureOne γ t = (InnerProductGeometry.frenetCurvature γ t)⁻¹ := by
  rfl

/-- The second focal curvature
$c_2(t) = \frac{c_1'(t)}{\|\gamma'(t)\| \tau_\gamma(t)}$ of a space curve $\gamma$. -/
noncomputable def focalCurvatureTwo (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  deriv (focalCurvatureOne γ) t / (‖deriv γ t‖ * InnerProductGeometry.frenetTorsion γ t)

/-- Definitional unfolding of `focalCurvatureTwo`. -/
lemma focalCurvatureTwo_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    focalCurvatureTwo γ t =
      deriv (focalCurvatureOne γ) t / (‖deriv γ t‖ * InnerProductGeometry.frenetTorsion γ t) := by
  rfl

/-- The focal curve $C_\gamma(t) = \gamma(t) + c_1(t) N_\gamma(t) + c_2(t) B_\gamma(t)$ of a
space curve $\gamma$ (locus of centers of osculating spheres). -/
noncomputable def focalCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ t + focalCurvatureOne γ t • InnerProductGeometry.principalNormal γ t +
    focalCurvatureTwo γ t • InnerProductGeometry.curveBinormal γ t

/-- Definitional unfolding of `focalCurve`. -/
lemma focalCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    focalCurve γ t =
      γ t + focalCurvatureOne γ t • InnerProductGeometry.principalNormal γ t +
        focalCurvatureTwo γ t • InnerProductGeometry.curveBinormal γ t := by
  rfl

/-- The generalized focal curve $\beta(t)$ of a plane curve $\alpha$ associated with height function
$f$, defined as the orthogonal projection of $C_\gamma(t)$ onto the Euclidean plane
$\mathbb{E}^2$. -/
noncomputable def generalizedFocalCurve (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  projPlane (focalCurve (cylindricalCurve α f) t)

/-- Definitional unfolding of `generalizedFocalCurve`. -/
lemma generalizedFocalCurve_def (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    generalizedFocalCurve α f t = projPlane (focalCurve (cylindricalCurve α f) t) := by
  rfl

/-- The vertical coordinate $\tilde{f}(t)$ of the focal curve $C_\gamma(t)$ along $\vec{e}_3$,
so that $C_\gamma(t) = \beta(t) + \tilde{f}(t)\vec{e}_3$. -/
noncomputable def focalElevation (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  focalCurve (cylindricalCurve α f) t 2

/-- Definitional unfolding of `focalElevation`. -/
lemma focalElevation_def (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    focalElevation α f t = focalCurve (cylindricalCurve α f) t 2 := by
  rfl

/-- Decomposition $C_\gamma(t) = \beta(t) + \tilde{f}(t)\vec{e}_3$ of the focal curve of a
cylindrical curve into its generalized focal curve and vertical component. -/
theorem focalCurve_cylindricalCurve_eq (α : ℝ → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) (t : ℝ) :
    focalCurve (cylindricalCurve α f) t =
      embedPlane (generalizedFocalCurve α f t) + focalElevation α f t • e3 := by
  rw [generalizedFocalCurve_def, focalElevation_def, embedPlane_projPlane_add_e3]

/-! ### Derivative Calculus for `embedPlane` and `cylindricalCurve` -/

private lemma hasDerivAt_fin2_iff {g : ℝ → EuclideanSpace ℝ (Fin 2)} {g' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} :
    HasDerivAt g g' t ↔ ∀ i : Fin 2, HasDerivAt (fun s ↦ g s i) (g' i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ g' =
      ContinuousLinearMap.toSpanSingleton ℝ (g' i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_fin3_iff {g : ℝ → EuclideanSpace ℝ (Fin 3)} {g' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} :
    HasDerivAt g g' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ g s i) (g' i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ g' =
      ContinuousLinearMap.toSpanSingleton ℝ (g' i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- Derivative of `fun s ↦ embedPlane (α s)` at `t`. -/
lemma hasDerivAt_embedPlane_comp {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {α' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ embedPlane (α s)) (embedPlane α') t := by
  have hi := hasDerivAt_fin2_iff.mp hα
  refine hasDerivAt_fin3_iff.mpr fun i ↦ ?_
  fin_cases i
  · simpa using hi 0
  · simpa using hi 1
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- `deriv (fun s ↦ embedPlane (α s)) t = embedPlane (deriv α t)` when `α` is differentiable at
`t`. -/
lemma deriv_embedPlane_comp {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) :
    deriv (fun s ↦ embedPlane (α s)) t = embedPlane (deriv α t) :=
  (hasDerivAt_embedPlane_comp hα.hasDerivAt).deriv

/-- Derivative of `cylindricalCurve α f` at `t`. -/
lemma hasDerivAt_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {α' : EuclideanSpace ℝ (Fin 2)} {f' t : ℝ}
    (hα : HasDerivAt α α' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (cylindricalCurve α f) (embedPlane α' + f' • e3) t :=
  HasDerivAt.add (hasDerivAt_embedPlane_comp hα) (hf.smul_const e3)

/-- First derivative formula $\dot{\gamma}(t) = \dot{\alpha}(t) + \dot{f}(t)\vec{e}_3$. -/
theorem deriv_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hf : DifferentiableAt ℝ f t) :
    deriv (cylindricalCurve α f) t = embedPlane (deriv α t) + deriv f t • e3 :=
  (hasDerivAt_cylindricalCurve hα.hasDerivAt hf.hasDerivAt).deriv

/-- Second derivative formula $\ddot{\gamma}(t) = \ddot{\alpha}(t) + \ddot{f}(t)\vec{e}_3$. -/
theorem deriv_deriv_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) :
    deriv (deriv (cylindricalCurve α f)) t =
      embedPlane (deriv (deriv α) t) + deriv (deriv f) t • e3 := by
  have hev : deriv (cylindricalCurve α f) =ᶠ[nhds t]
      fun s ↦ embedPlane (deriv α s) + deriv f s • e3 := by
    filter_upwards [hα.eventually (by simp), hf.eventually (by simp)] with s hsα hsf
    exact deriv_cylindricalCurve (hsα.differentiableAt (by norm_num))
      (hsf.differentiableAt (by norm_num))
  have hdα : DifferentiableAt ℝ (deriv α) t :=
    (hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (deriv f) t :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((HasDerivAt.add (hasDerivAt_embedPlane_comp hdα.hasDerivAt)
    (hdf.hasDerivAt.smul_const e3)).congr_of_eventuallyEq hev).deriv

/-- Third derivative formula $\dddot{\gamma}(t) = \dddot{\alpha}(t) + \dddot{f}(t)\vec{e}_3$. -/
theorem deriv_deriv_deriv_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hf : ContDiffAt ℝ 3 f t) :
    deriv (deriv (deriv (cylindricalCurve α f))) t =
      embedPlane (deriv (deriv (deriv α)) t) + deriv (deriv (deriv f)) t • e3 := by
  have hev : deriv (deriv (cylindricalCurve α f)) =ᶠ[nhds t]
      fun s ↦ embedPlane (deriv (deriv α) s) + deriv (deriv f) s • e3 := by
    filter_upwards [hα.eventually (by simp), hf.eventually (by simp)] with s hsα hsf
    exact deriv_deriv_cylindricalCurve (hsα.of_le (by norm_num)) (hsf.of_le (by norm_num))
  have hd2α : DifferentiableAt ℝ (deriv (deriv α)) t :=
    (((hα.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  have hd2f : DifferentiableAt ℝ (deriv (deriv f)) t :=
    (((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  exact ((HasDerivAt.add (hasDerivAt_embedPlane_comp hd2α.hasDerivAt)
    (hd2f.hasDerivAt.smul_const e3)).congr_of_eventuallyEq hev).deriv

/-- Smoothness transfer: if $\alpha$ and $f$ are $C^n$ at $t$, then `cylindricalCurve α f` is $C^n$
at $t$. -/
lemma contDiffAt_cylindricalCurve {n : WithTop ℕ∞} {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {t : ℝ} (hα : ContDiffAt ℝ n α t) (hf : ContDiffAt ℝ n f t) :
    ContDiffAt ℝ n (cylindricalCurve α f) t := by
  have hαi := contDiffAt_euclidean.mp hα
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simpa using hαi 0
  · simpa using hαi 1
  · simpa using hf

/-! ### Cross-Product and Signed Curvature Identities -/

/-- Equivalence between `EuclideanGeometry.planarSignedCurvature α t` and the paper's inner-product
formula $\langle \ddot{\alpha}(t), J\dot{\alpha}(t) \rangle / \|\dot{\alpha}(t)\|^3$. -/
theorem planarSignedCurvature_eq_inner_rot90 (α : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature α t =
      ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ / ‖deriv α t‖ ^ 3 := by
  rw [EuclideanGeometry.planarSignedCurvature_def, EuclideanGeometry.planarCross_eq_inner_rot90,
    real_inner_comm]

/-- Key relation $\langle \ddot{\alpha}(t), J\dot{\alpha}(t) \rangle = \dot{s}(t)^3 K(t)$ where
$\dot{s}(t) = \|\dot{\alpha}(t)\|$ and $K(t)$ is the signed curvature of $\alpha$. -/
theorem inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hreg : deriv α t ≠ 0) :
    ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ =
      ‖deriv α t‖ ^ 3 * EuclideanGeometry.planarSignedCurvature α t := by
  have hs0 : ‖deriv α t‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg)
  rw [planarSignedCurvature_eq_inner_rot90]
  field_simp [hs0]

/-- Cross product of two horizontal vectors equals `planarCross u v • e3`. -/
lemma cross_embedPlane_embedPlane (u v : EuclideanSpace ℝ (Fin 2)) :
    toLp 2 (ofLp (embedPlane u) ⨯₃ ofLp (embedPlane v)) =
      EuclideanGeometry.planarCross u v • e3 := by
  ext i
  fin_cases i <;> simp [EuclideanGeometry.planarCross_def, cross_apply]

/-- Cross product of a horizontal vector with $\vec{e}_3$ equals `-embedPlane (rot90 u)`. -/
lemma cross_embedPlane_e3 (u : EuclideanSpace ℝ (Fin 2)) :
    toLp 2 (ofLp (embedPlane u) ⨯₃ ofLp e3) = -embedPlane (EuclideanGeometry.rot90 u) := by
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Cross product of $\vec{e}_3$ with a horizontal vector equals `embedPlane (rot90 u)`. -/
lemma cross_e3_embedPlane (u : EuclideanSpace ℝ (Fin 2)) :
    toLp 2 (ofLp e3 ⨯₃ ofLp (embedPlane u)) = embedPlane (EuclideanGeometry.rot90 u) := by
  rw [← cross_anticomm, toLp_neg, cross_embedPlane_e3, neg_neg]

/-- Squared speed of a cylindrical curve: $\|\dot{\gamma}(t)\|^2 = \|\dot{\alpha}(t)\|^2 +
\dot{f}(t)^2$. -/
theorem norm_sq_deriv_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hf : DifferentiableAt ℝ f t) :
    ‖deriv (cylindricalCurve α f) t‖ ^ 2 = ‖deriv α t‖ ^ 2 + deriv f t ^ 2 := by
  rw [deriv_cylindricalCurve hα hf, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_embedPlane_e3, inner_e3_embedPlane, real_inner_self_eq_norm_sq,
    norm_embedPlane, norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
  rw [sq_abs]
  ring

/-- Norm of the velocity of a cylindrical curve: $\|\dot{\gamma}(t)\| = \sqrt{\|\dot{\alpha}(t)\|^2
+ \dot{f}(t)^2}$. -/
theorem norm_deriv_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hf : DifferentiableAt ℝ f t) :
    ‖deriv (cylindricalCurve α f) t‖ = Real.sqrt (‖deriv α t‖ ^ 2 + deriv f t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_deriv_cylindricalCurve hα hf]

/-- Cross product $\dot{\gamma}(t) \times \ddot{\gamma}(t)$ for a cylindrical curve:
$\dot{\gamma} \times \ddot{\gamma} = \langle \ddot{\alpha}, J\dot{\alpha}\rangle \vec{e}_3 -
J(\ddot{f}\dot{\alpha} - \dot{f}\ddot{\alpha})$. -/
theorem cross_cylindrical_deriv {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) :
    toLp 2 (ofLp (deriv (cylindricalCurve α f) t) ⨯₃
        ofLp (deriv (deriv (cylindricalCurve α f)) t)) =
      ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ • e3 -
        embedPlane (EuclideanGeometry.rot90
          (deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t)) := by
  have hdα : DifferentiableAt ℝ α t := hα.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  rw [deriv_cylindricalCurve hdα hdf, deriv_deriv_cylindricalCurve hα hf]
  ext i
  fin_cases i <;>
    simp [cross_apply, inner_fin2, EuclideanGeometry.rot90_def, sub_eq_add_neg] <;>
    ring

/-- Squared norm of $\dot{\gamma}(t) \times \ddot{\gamma}(t)$:
$\|\dot{\gamma} \times \ddot{\gamma}\|^2 = \langle \ddot{\alpha}, J\dot{\alpha}\rangle^2 +
\|\ddot{f}\dot{\alpha} - \dot{f}\ddot{\alpha}\|^2$. -/
theorem norm_sq_cross_cylindrical_deriv {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) :
    ‖toLp 2 (ofLp (deriv (cylindricalCurve α f) t) ⨯₃
        ofLp (deriv (deriv (cylindricalCurve α f)) t))‖ ^ 2 =
      ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2 := by
  rw [cross_cylindrical_deriv hα hf, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_e3_embedPlane, inner_embedPlane_e3, real_inner_self_eq_norm_sq,
    norm_embedPlane, norm_smul, Real.norm_eq_abs, norm_e3, EuclideanGeometry.norm_rot90,
    mul_one]
  rw [sq_abs]
  ring

/-- Curvature-parameterized form of $\|\dot{\gamma}(t) \times \ddot{\gamma}(t)\|^2$:
$\|\dot{\gamma} \times \ddot{\gamma}\|^2 = \dot{s}^6 K^2 + \|\ddot{f}\dot{\alpha} -
\dot{f}\ddot{\alpha}\|^2$. -/
theorem norm_sq_cross_cylindrical_deriv_curvature {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {t : ℝ} (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0) :
    ‖toLp 2 (ofLp (deriv (cylindricalCurve α f) t) ⨯₃
        ofLp (deriv (deriv (cylindricalCurve α f)) t))‖ ^ 2 =
      ‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2 := by
  rw [norm_sq_cross_cylindrical_deriv hα hf,
    inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature hreg]
  ring

/-- Scalar triple product $\langle \dot{\gamma}(t) \times \ddot{\gamma}(t), \dddot{\gamma}(t)
\rangle$ for a cylindrical curve in terms of $\alpha, f$ and their derivatives. -/
theorem inner_cross_cylindrical_third_deriv {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hf : ContDiffAt ℝ 3 f t) :
    ⟪toLp 2 (ofLp (deriv (cylindricalCurve α f) t) ⨯₃
          ofLp (deriv (deriv (cylindricalCurve α f)) t)),
        deriv (deriv (deriv (cylindricalCurve α f))) t⟫ =
      deriv (deriv (deriv f)) t * ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ +
        deriv (deriv f) t * ⟪-EuclideanGeometry.rot90 (deriv α t), deriv (deriv (deriv α)) t⟫ +
        deriv f t * ⟪EuclideanGeometry.rot90 (deriv (deriv α) t), deriv (deriv (deriv α)) t⟫ := by
  rw [cross_cylindrical_deriv (hα.of_le (by norm_num)) (hf.of_le (by norm_num)),
    deriv_deriv_deriv_cylindricalCurve hα hf]
  simp only [EuclideanGeometry.rot90_sub, EuclideanGeometry.rot90_smul, embedPlane_sub,
    embedPlane_smul, inner_sub_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_e3_embedPlane, inner_embedPlane_e3, inner_embedPlane,
    real_inner_self_eq_norm_sq, norm_e3, inner_neg_left]
  ring

end Papers.arxiv_2410_13476
