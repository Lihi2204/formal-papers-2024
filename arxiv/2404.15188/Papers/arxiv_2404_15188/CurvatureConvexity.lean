module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Strictly Positive Curvature, Coercive Half-Squared Hessian, and $C^2$ Perturbation Stability

This module formalizes strictly positive curvature via the Minkowski gauge, Euler identities for
positively $1$-homogeneous $C^2$ gauges, the coercive half-squared gauge Hessian convexity
criterion, the Euclidean unit ball benchmark, canonical `ConvexBody` construction from a coercive
gauge, and quantitative/existential $C^2$ perturbation stability, all under standard Lean axioms.

## Main declarations

- **Definitions**: `Papers.arxiv_2404_15188.gaugeSecondFundamentalForm`,
  `Papers.arxiv_2404_15188.HasStrictlyPositiveCurvature`,
  `Papers.arxiv_2404_15188.HasCoerciveHalfSqHessian`.
- **Euler and Hessian identities**: `Papers.arxiv_2404_15188.fderiv_smul_pos_of_homog_one`,
  `Papers.arxiv_2404_15188.fderiv_fderiv_smul_pos_of_homog_one`,
  `Papers.arxiv_2404_15188.euler_fderiv_of_homog_one`,
  `Papers.arxiv_2404_15188.euler_fderiv_fderiv_left_of_homog_one`,
  `Papers.arxiv_2404_15188.euler_fderiv_fderiv_right_of_homog_one`,
  `Papers.arxiv_2404_15188.hasFDerivAt_halfSq`,
  `Papers.arxiv_2404_15188.fderiv_fderiv_halfSq_apply`,
  `Papers.arxiv_2404_15188.fderiv_fderiv_halfSq_diag`,
  `Papers.arxiv_2404_15188.fderiv_fderiv_halfSq_smul_pos`,
  `Papers.arxiv_2404_15188.HasCoerciveHalfSqHessian.le_fderiv_fderiv_ne_zero`.
- **Euclidean ball benchmark**: `Papers.arxiv_2404_15188.fderiv_fderiv_halfSq_norm`,
  `Papers.arxiv_2404_15188.fderiv_fderiv_halfSq_norm_diag`,
  `Papers.arxiv_2404_15188.hasCoerciveHalfSqHessian_norm`,
  `Papers.arxiv_2404_15188.gaugeSecondFundamentalForm_closedBall_one`,
  `Papers.arxiv_2404_15188.hasStrictlyPositiveCurvature_closedBall_one`.
- **Convexity and body construction**:
  `Papers.arxiv_2404_15188.convexOn_halfSq_of_coerciveHalfSqHessian`,
  `Papers.arxiv_2404_15188.gauge_sublevel_eq`,
  `Papers.arxiv_2404_15188.radialFun_sublevel_eq_inv`,
  `Papers.arxiv_2404_15188.zero_mem_interior_sublevel_of_homog_one`,
  `Papers.arxiv_2404_15188.convexBody_of_coerciveHalfSqHessian`,
  `Papers.arxiv_2404_15188.hasStrictlyPositiveCurvature_of_coerciveHalfSqHessian`.
- **$C^2$ perturbation stability**:
  `Papers.arxiv_2404_15188.coerciveHalfSqHessian_of_c2_close`,
  `Papers.arxiv_2404_15188.exists_coerciveHalfSqHessian_of_c2_close`.

## Source correspondence

- `main.tex`, Section 4 (`Main result`, lines 220–225 and 295–298):
  perturbation criterion for convexity and strictly positive curvature used for both the auxiliary
  body $M_a$ and the perturbed family $K_{\lambda, \varepsilon}$.
-/

namespace Papers.arxiv_2404_15188

open Set Metric Filter
open scoped RealInnerProductSpace Topology ContDiff

public section

/-! ### Strictly positive curvature and coercive half-squared gauge Hessian -/

section CurvatureDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second fundamental form `D²g(x)(v, v) / ‖Dg(x)‖` of `{g = 1}` for `g = gauge K`. -/
noncomputable def gaugeSecondFundamentalForm (K : Set E) (x v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (gauge K)) x v v / ‖fderiv ℝ (gauge K) x‖

/-- Definitional unfolding of `gaugeSecondFundamentalForm`. -/
theorem gaugeSecondFundamentalForm_def (K : Set E) (x v : E) :
    gaugeSecondFundamentalForm K x v =
      fderiv ℝ (fderiv ℝ (gauge K)) x v v / ‖fderiv ℝ (gauge K) x‖ := by rfl

/-- A set `K ⊆ E` has **strictly positive curvature** if `g = gauge K` is `C²` on `{0}ᶜ`,
`Dg(x) ≠ 0` on `frontier K`, and `gaugeSecondFundamentalForm K x v > 0` for all
`v ∈ ker(Dg(x)) \ {0}`. -/
def HasStrictlyPositiveCurvature (K : Set E) : Prop :=
  ContDiffOn ℝ 2 (gauge K) ({0}ᶜ : Set E) ∧
    ∀ x ∈ frontier K, fderiv ℝ (gauge K) x ≠ 0 ∧
      ∀ v : E, v ≠ 0 → fderiv ℝ (gauge K) x v = 0 → 0 < gaugeSecondFundamentalForm K x v

/-- Definitional unfolding of `HasStrictlyPositiveCurvature`. -/
theorem hasStrictlyPositiveCurvature_def (K : Set E) :
    HasStrictlyPositiveCurvature K ↔
      ContDiffOn ℝ 2 (gauge K) ({0}ᶜ : Set E) ∧
        ∀ x ∈ frontier K, fderiv ℝ (gauge K) x ≠ 0 ∧
          ∀ v : E, v ≠ 0 → fderiv ℝ (gauge K) x v = 0 →
            0 < gaugeSecondFundamentalForm K x v := by rfl

/-- A gauge function `g : E → ℝ` has a **coercive half-squared Hessian** with constant `c > 0`
if `g` is `C²` on `{0}ᶜ` and `c * ‖v‖² ≤ D²((1/2) g²)(x)(v, v)` for all `x ∈ S^{n-1}` and `v`. -/
def HasCoerciveHalfSqHessian (g : E → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ContDiffOn ℝ 2 g ({0}ᶜ : Set E) ∧
    ∀ x ∈ sphere (0 : E) 1, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v v

/-- Definitional unfolding of `HasCoerciveHalfSqHessian`. -/
theorem hasCoerciveHalfSqHessian_def (g : E → ℝ) (c : ℝ) :
    HasCoerciveHalfSqHessian g c ↔
      0 < c ∧ ContDiffOn ℝ 2 g ({0}ᶜ : Set E) ∧
        ∀ x ∈ sphere (0 : E) 1, ∀ v : E,
          c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v v := by rfl

end CurvatureDefs

/-! ### Homogeneity, Euler identities, and the half-squared Hessian identity -/

section EulerAndHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First derivative of a positive `1`-homogeneous function is `0`-homogeneous on `{0}ᶜ`. -/
theorem fderiv_smul_pos_of_homog_one {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y) {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ≠ 0) (hdiff : DifferentiableAt ℝ g (t • x))
    (hdiffx : DifferentiableAt ℝ g x) : fderiv ℝ g (t • x) = fderiv ℝ g x := by
  have h1 : HasFDerivAt (fun y ↦ g (t • y)) (t • fderiv ℝ g (t • x)) x :=
    (hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)).congr_fderiv (by ext v; simp)
  have heq : (fun y ↦ g (t • y)) =ᶠ[𝓝 x] (fun y ↦ t * g y) :=
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ hg_hom ht y hy
  exact smul_right_injective _ ht.ne'
    (h1.unique ((hdiffx.hasFDerivAt.const_mul t).congr_of_eventuallyEq heq))

/-- Second derivative of a positive `1`-homogeneous `C²` function is `(-1)`-homogeneous. -/
theorem fderiv_fderiv_smul_pos_of_homog_one {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y)
    (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ g) (t • x) = t⁻¹ • fderiv ℝ (fderiv ℝ g) x := by
  have hdiff_fd : ∀ y ≠ 0, DifferentiableAt ℝ (fderiv ℝ g) y := fun y hy ↦
    ((hg_c2.contDiffAt (isOpen_ne.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ g (t • y)) (t • fderiv ℝ (fderiv ℝ g) (t • x)) x :=
    ((hdiff_fd (t • x) (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)).congr_fderiv (by ext v w; simp)
  have heq : (fun y ↦ fderiv ℝ g (t • y)) =ᶠ[𝓝 x] fderiv ℝ g :=
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ fderiv_smul_pos_of_homog_one hg_hom ht hy
      ((hg_c2.contDiffAt (isOpen_ne.mem_nhds (smul_ne_zero ht.ne' hy))).differentiableAt
        (by norm_num))
      ((hg_c2.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt (by norm_num))
  rw [← inv_smul_smul₀ ht.ne' (fderiv ℝ (fderiv ℝ g) (t • x)),
    h1.unique ((hdiff_fd x hx).hasFDerivAt.congr_of_eventuallyEq heq)]

/-- First Euler identity for a differentiable positive `1`-homogeneous function:
`Dg(x)(x) = g(x)` for `x ≠ 0`. -/
theorem euler_fderiv_of_homog_one {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y)
    {x : E} (hx : x ≠ 0) (hdiff : DifferentiableAt ℝ g x) : fderiv ℝ g x x = g x := by
  have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hgx : HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) := by
    simpa only [one_smul] using hdiff.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ t * g x) (g x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (g x)
  exact (hgx.comp_hasDerivAt (1 : ℝ) hray).unique (h2.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1))
      fun t ht ↦ hg_hom ht x hx))

/-- Second Euler identity (left argument): `D²g(x)(x, v) = 0` for `x ≠ 0`. -/
theorem euler_fderiv_fderiv_left_of_homog_one {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y)
    (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fderiv ℝ g) x x v = 0 := by
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg_c2.contDiffAt (isOpen_ne.mem_nhds hx)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hfdx : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) ((1 : ℝ) • x) := by
    simpa only [one_smul] using hdiff_fd.hasFDerivAt
  have heq : (fun t : ℝ ↦ fderiv ℝ g (t • x)) =ᶠ[𝓝 (1 : ℝ)] (fun _ ↦ fderiv ℝ g x) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1)) fun t ht ↦
      fderiv_smul_pos_of_homog_one hg_hom ht hx
        ((hg_c2.contDiffAt (isOpen_ne.mem_nhds (smul_ne_zero ht.ne' hx))).differentiableAt
          (by norm_num))
        ((hg_c2.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by norm_num))
  have hzero := (hfdx.comp_hasDerivAt (1 : ℝ) hray).unique
    ((hasDerivAt_const (1 : ℝ) (fderiv ℝ g x)).congr_of_eventuallyEq heq)
  simp [hzero]

/-- Second Euler identity (right argument): `D²g(x)(v, x) = 0` for `x ≠ 0`. -/
theorem euler_fderiv_fderiv_right_of_homog_one {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y)
    (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fderiv ℝ g) x v x = 0 := by
  rw [((hg_c2.contDiffAt (isOpen_ne.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq v x]
  exact euler_fderiv_fderiv_left_of_homog_one hg_hom hg_c2 hx v

/-- First Fréchet derivative of `y ↦ (1 / 2) * g(y)²`. -/
theorem hasFDerivAt_halfSq {g : E → ℝ} {x : E} (hdiff : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * g y ^ 2) (g x • fderiv ℝ g x) x := by
  have hsq : HasFDerivAt (fun y ↦ g y ^ 2) ((2 * g x) • fderiv ℝ g x) x := by
    simpa [pow_one] using hdiff.hasFDerivAt.pow 2
  refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

/-- Bilinear Hessian identity for `y ↦ (1 / 2) * g(y)²` at a `C²` point `x`. -/
theorem fderiv_fderiv_halfSq_apply {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v w =
      g x * fderiv ℝ (fderiv ℝ g) x v w + fderiv ℝ g x v * fderiv ℝ g x w := by
  have hev : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2) =ᶠ[𝓝 x] (fun y ↦ g y • fderiv ℝ g y) :=
    (hg.eventually (by simp)).mono fun _ hy ↦
      (hasFDerivAt_halfSq (hy.differentiableAt (by norm_num))).fderiv
  have hsmul := (hg.differentiableAt (by norm_num)).hasFDerivAt.smul
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hsmul.congr_of_eventuallyEq hev).fderiv]; simp

/-- Diagonal Hessian identity for `y ↦ (1 / 2) * g(y)²` at a `C²` point `x`. -/
theorem fderiv_fderiv_halfSq_diag {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v v =
      g x * fderiv ℝ (fderiv ℝ g) x v v + (fderiv ℝ g x v) ^ 2 := by
  rw [fderiv_fderiv_halfSq_apply hg v v, sq]

/-- Positive `0`-homogeneity of the Hessian of `y ↦ (1 / 2) * g(y)²` for `1`-homogeneous `g`. -/
theorem fderiv_fderiv_halfSq_smul_pos {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y)
    (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ≠ 0) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) (t • x) v w =
      fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v w := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  rw [fderiv_fderiv_halfSq_apply (hg_c2.contDiffAt (isOpen_ne.mem_nhds htx)),
    fderiv_fderiv_halfSq_apply (hg_c2.contDiffAt (isOpen_ne.mem_nhds hx)), hg_hom ht x hx,
    fderiv_smul_pos_of_homog_one hg_hom ht hx
      ((hg_c2.contDiffAt (isOpen_ne.mem_nhds htx)).differentiableAt (by norm_num))
      ((hg_c2.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by norm_num)),
    fderiv_fderiv_smul_pos_of_homog_one hg_hom hg_c2 ht hx]
  simp only [smul_apply, smul_eq_mul]; field_simp [ht.ne']

/-- Coercivity of `D²((1/2) g²)` extends from `S^{n-1}` to every nonzero point `x ≠ 0`. -/
theorem HasCoerciveHalfSqHessian.le_fderiv_fderiv_ne_zero {g : E → ℝ} {c : ℝ}
    (hcoerc : HasCoerciveHalfSqHessian g c)
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y ≠ 0, g (t • y) = t * g y) {x : E} (hx : x ≠ 0) (v : E) :
    c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v v := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by simp [norm_smul, hxpos.ne']
  have hu_ne : ‖x‖⁻¹ • x ≠ 0 := fun h0 ↦ by rw [h0] at hu; simp at hu
  rw [← smul_inv_smul₀ hxpos.ne' x, fderiv_fderiv_halfSq_smul_pos hg_hom hcoerc.2.1 hxpos hu_ne]
  exact hcoerc.2.2 _ hu v

end EulerAndHessian

/-! ### Euclidean ball benchmark -/

section EuclideanBallBenchmark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessian of `y ↦ (1 / 2) * ‖y‖²` on a real inner product space is the inner product. -/
theorem fderiv_fderiv_halfSq_norm (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)) x v w = inner ℝ v w := by
  have h1 : fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = innerSL ℝ := by
    ext y u
    have hfd : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y := by
      refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext z; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hfd.fderiv]
  rw [h1, (innerSL ℝ (E := E)).hasFDerivAt.fderiv]; rfl

/-- On the diagonal, the Hessian of `y ↦ (1 / 2) * ‖y‖²` equals `‖v‖²`. -/
theorem fderiv_fderiv_halfSq_norm_diag (x v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)) x v v = ‖v‖ ^ 2 := by
  rw [fderiv_fderiv_halfSq_norm, real_inner_self_eq_norm_sq]

/-- The Euclidean norm has coercive half-squared Hessian with constant `1`. -/
theorem hasCoerciveHalfSqHessian_norm : HasCoerciveHalfSqHessian (norm : E → ℝ) 1 :=
  ⟨zero_lt_one, fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt,
    fun x _ v ↦ by rw [fderiv_fderiv_halfSq_norm_diag, one_mul]⟩

/-- The second fundamental form of the unit Euclidean ball equals `‖v‖²` on tangent vectors. -/
theorem gaugeSecondFundamentalForm_closedBall_one {x : E} (hx : x ∈ sphere (0 : E) 1)
    {v : E} (hv : fderiv ℝ (gauge (closedBall (0 : E) 1)) x v = 0) :
    gaugeSecondFundamentalForm (closedBall (0 : E) 1) x v = ‖v‖ ^ 2 := by
  have hgauge : gauge (closedBall (0 : E) 1) = (norm : E → ℝ) := by
    ext y; simp [gauge_closedBall zero_le_one]
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hfd_norm : fderiv ℝ (norm : E → ℝ) x = innerSL ℝ x := by
    simpa [hx1] using (TauCeti.hasFDerivAt_norm_of_ne hx_ne).fderiv
  have hdiag := fderiv_fderiv_halfSq_diag (contDiffAt_norm ℝ hx_ne) v
  rw [fderiv_fderiv_halfSq_norm_diag, hx1, one_mul] at hdiag
  rw [hgauge] at hv
  rw [gaugeSecondFundamentalForm_def, hgauge, hfd_norm, innerSL_apply_norm, hx1, div_one]
  rw [hv] at hdiag; linarith

/-- The unit closed Euclidean ball has strictly positive curvature. -/
theorem hasStrictlyPositiveCurvature_closedBall_one :
    HasStrictlyPositiveCurvature (closedBall (0 : E) 1) := by
  have hgauge : gauge (closedBall (0 : E) 1) = (norm : E → ℝ) := by
    ext y; simp [gauge_closedBall zero_le_one]
  refine ⟨hgauge ▸ fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt, fun x hx ↦ ?_⟩
  have hx_sphere : x ∈ sphere (0 : E) 1 := Metric.frontier_closedBall_subset_sphere hx
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sphere
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hfd_ne : fderiv ℝ (gauge (closedBall (0 : E) 1)) x ≠ 0 := by
    rw [hgauge, (TauCeti.hasFDerivAt_norm_of_ne hx_ne).fderiv]
    intro h0
    have := congrArg (fun L : E →L[ℝ] ℝ ↦ L x) h0
    simp [hx1] at this
  exact ⟨hfd_ne, fun v hv htan ↦ by
    rw [gaugeSecondFundamentalForm_closedBall_one hx_sphere htan]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)⟩

end EuclideanBallBenchmark

/-! ### Convexity and canonical `ConvexBody` from coercive half-squared Hessian -/

section ConvexityFromCoercive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is positive `1`-homogeneous on `{0}ᶜ` with `g 0 = 0` and has coercive
half-squared Hessian, then `y ↦ (1 / 2) * g(y)²` is convex on all of `E`. -/
theorem convexOn_halfSq_of_coerciveHalfSqHessian {g : E → ℝ} {c : ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x) (hg_zero : g 0 = 0)
    (hcoerc : HasCoerciveHalfSqHessian g c) :
    ConvexOn ℝ univ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2) := by
  set F : E → ℝ := fun y ↦ (1 / 2 : ℝ) * g y ^ 2
  have hF_nonneg : ∀ y : E, 0 ≤ F y := fun y ↦ by dsimp [F]; positivity
  have hF_zero : F 0 = 0 := by simp [F, hg_zero]
  have hF_smul : ∀ {s : ℝ}, 0 ≤ s → ∀ y : E, F (s • y) = s ^ 2 * F y := fun {s} hs y ↦ by
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp [hF_zero]
    · by_cases hy : y = 0
      · simp [hy, hF_zero]
      · dsimp [F]; rw [hg_hom hs_pos y hy]; ring
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq; simp only [smul_eq_mul]
  by_cases h0 : ∃ t₀ ∈ Icc (0 : ℝ) 1, (1 - t₀) • x + t₀ • y = 0
  · obtain ⟨t₀, ⟨ht₀_0, ht₀_1⟩, hcomb0⟩ := h0
    rcases le_total b t₀ with hbt | htb
    · rcases ht₀_0.eq_or_lt with rfl | ht₀_pos
      · have : b = 0 := le_antisymm hbt hb; subst this; simp
      · have hrepr : (1 - b) • x + b • y = ((t₀ - b) / t₀) • x := by
          have h1 : t₀ • ((1 - b) • x + b • y) = (t₀ - b) • x := by
            calc t₀ • ((1 - b) • x + b • y)
                = t₀ • ((1 - b) • x) + b • (t₀ • y) := by rw [smul_add, smul_comm t₀ b y]
              _ = t₀ • ((1 - b) • x) + b • (-((1 - t₀) • x)) := by
                  rw [eq_neg_of_add_eq_zero_right hcomb0]
              _ = (t₀ - b) • x := by module
          rw [← inv_smul_smul₀ ht₀_pos.ne' ((1 - b) • x + b • y), h1, smul_smul, div_eq_inv_mul]
        set s : ℝ := (t₀ - b) / t₀
        have hs_nn : 0 ≤ s := div_nonneg (by linarith) ht₀_pos.le
        have hs_le1 : s ≤ 1 := (div_le_one ht₀_pos).mpr (by linarith)
        have hs_le : s ≤ 1 - b := (div_le_iff₀ ht₀_pos).mpr (by nlinarith)
        rw [hrepr, hF_smul hs_nn x]
        linarith [mul_le_mul_of_nonneg_right (show s ^ 2 ≤ 1 - b by nlinarith) (hF_nonneg x),
          mul_nonneg hb (hF_nonneg y)]
    · rcases ht₀_1.eq_or_lt with rfl | ht₀_lt1
      · have : b = 1 := le_antisymm (by linarith) htb; subst this; simp
      · have h1mt₀ : 0 < 1 - t₀ := by linarith
        have hrepr : (1 - b) • x + b • y = ((b - t₀) / (1 - t₀)) • y := by
          have h1 : (1 - t₀) • ((1 - b) • x + b • y) = (b - t₀) • y := by
            calc (1 - t₀) • ((1 - b) • x + b • y)
                = (1 - b) • ((1 - t₀) • x) + (1 - t₀) • (b • y) := by
                  rw [smul_add, smul_comm (1 - t₀) (1 - b) x]
              _ = (1 - b) • (-(t₀ • y)) + (1 - t₀) • (b • y) := by
                  rw [eq_neg_of_add_eq_zero_left hcomb0]
              _ = (b - t₀) • y := by module
          rw [← inv_smul_smul₀ h1mt₀.ne' ((1 - b) • x + b • y), h1, smul_smul, div_eq_inv_mul]
        set s : ℝ := (b - t₀) / (1 - t₀)
        have hs_nn : 0 ≤ s := div_nonneg (by linarith) h1mt₀.le
        have hs_le1 : s ≤ 1 := (div_le_one h1mt₀).mpr (by linarith)
        have hs_le : s ≤ b := (div_le_iff₀ h1mt₀).mpr (by nlinarith)
        rw [hrepr, hF_smul hs_nn y]
        linarith [mul_le_mul_of_nonneg_right (show s ^ 2 ≤ b by nlinarith) (hF_nonneg y),
          mul_nonneg ha (hF_nonneg x)]
  · push Not at h0
    set γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
        (hasDerivAt_id t).smul_const y
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hF_c2 : ContDiffOn ℝ 2 F ({0}ᶜ : Set E) := contDiffOn_const.mul (hcoerc.2.1.pow 2)
    have hf_cont : ContinuousOn (F ∘ γ) (Icc (0 : ℝ) 1) := fun t ht ↦
      ContinuousAt.continuousWithinAt <|
        ContinuousAt.comp (g := F) (f := γ)
          (hF_c2.contDiffAt (isOpen_ne.mem_nhds (h0 t ht))).continuousAt
          (hγ_deriv t).continuousAt
    have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (y - x)) t :=
      fun t ht ↦ ((hF_c2.contDiffAt (isOpen_ne.mem_nhds (h0 t (Ioo_subset_Icc_self ht)))
        ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hf_deriv2 : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (deriv (F ∘ γ)) (fderiv ℝ (fderiv ℝ F) (γ t) (y - x) (y - x)) t :=
      fun t ht ↦ by
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) (γ t) :=
        ((hF_c2.contDiffAt (isOpen_ne.mem_nhds (h0 t (Ioo_subset_Icc_self ht)))).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact ((ContinuousLinearMap.apply ℝ ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
        (hfd_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hf_deriv s hs).deriv)
    have hconv_f : ConvexOn ℝ (Icc (0 : ℝ) 1) (F ∘ γ) := convexOn_of_deriv2_nonneg
      (convex_Icc 0 1) hf_cont
      (by
        rw [interior_Icc]
        exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]
        exact fun t ht ↦ (hf_deriv2 t ht).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]; intro t ht
        change 0 ≤ deriv (deriv (F ∘ γ)) t; rw [(hf_deriv2 t ht).deriv]
        exact (mul_nonneg hcoerc.1.le (sq_nonneg _)).trans
          (hcoerc.le_fderiv_fderiv_ne_zero hg_hom (h0 t (Ioo_subset_Icc_self ht)) (y - x)))
    simpa [γ, smul_eq_mul] using
      hconv_f.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb (by linarith)

/-- The Minkowski functional of `{x | g x ≤ 1}` equals `g` for positive `1`-homogeneous `g`. -/
theorem gauge_sublevel_eq {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) : gauge {x : E | g x ≤ 1} = g := by
  ext x
  by_cases hx : x = 0
  · subst hx; rw [gauge_zero, hg_zero]
  · rw [gauge_def']
    have hgx : 0 < g x := hg_pos x hx
    have hset : {r ∈ Ioi (0 : ℝ) | r⁻¹ • x ∈ {y : E | g y ≤ 1}} = Ici (g x) := by
      ext r; simp only [mem_ofPred_eq, mem_Ioi, mem_Ici]
      refine ⟨fun ⟨hr, hle⟩ ↦ ?_, fun hr ↦ ?_⟩
      · rwa [hg_hom (inv_pos.mpr hr) x hx, inv_mul_le_iff₀ hr, mul_one] at hle
      · have hr_pos : 0 < r := lt_of_lt_of_le hgx hr
        refine ⟨hr_pos, ?_⟩
        rwa [hg_hom (inv_pos.mpr hr_pos) x hx, inv_mul_le_iff₀ hr_pos, mul_one]
    rw [hset, csInf_Ici]

/-- The radial function of `{x | g x ≤ 1}` at any nonzero `x` equals `(g x)⁻¹`. -/
theorem radialFun_sublevel_eq_inv {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) {x : E} (hx : x ≠ 0) :
    Convex.radialFun {y : E | g y ≤ 1} x = (g x)⁻¹ := by
  rw [Convex.radialFun_def]
  have hgx : 0 < g x := hg_pos x hx
  have hset : {c : ℝ | 0 ≤ c ∧ c • x ∈ {y : E | g y ≤ 1}} = Icc 0 (g x)⁻¹ := by
    ext c; simp only [mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨hc, hle⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hle⟩ ↦ ⟨hc, ?_⟩⟩
    · rcases hc.eq_or_lt with rfl | hc_pos
      · exact inv_nonneg.mpr hgx.le
      · rw [hg_hom hc_pos x hx] at hle
        have h1 := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hgx.le)
        rwa [mul_inv_cancel_right₀ hgx.ne', one_mul] at h1
    · rcases hc.eq_or_lt with rfl | hc_pos
      · simp [hg_zero]
      · rw [hg_hom hc_pos x hx]
        have h1 := mul_le_mul_of_nonneg_right hle hgx.le
        rwa [inv_mul_cancel₀ hgx.ne'] at h1
  rw [hset, csSup_Icc (inv_nonneg.mpr hgx.le)]

private lemma exists_bounds_of_homog_one [ProperSpace E] {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hg_cont : ContinuousOn g ({0}ᶜ : Set E)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : E, m * ‖x‖ ≤ g x ∧ g x ≤ M * ‖x‖ := by
  by_cases hne : (sphere (0 : E) 1).Nonempty
  · have hcont_s : ContinuousOn g (sphere (0 : E) 1) :=
      hg_cont.mono fun u hu h0 ↦ by rw [mem_singleton_iff] at h0; subst h0; simp at hu
    obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont_s
    obtain ⟨u₂, hu₂, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne hcont_s
    refine ⟨g u₁, g u₂, hg_pos u₁ (fun h ↦ by subst h; simp at hu₁),
      hg_pos u₂ (fun h ↦ by subst h; simp at hu₂), fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, hg_zero]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by simp [norm_smul, hxpos.ne']
      have hu_ne : ‖x‖⁻¹ • x ≠ 0 := fun h0 ↦ by rw [h0] at hu; simp at hu
      have hgx : g x = g (‖x‖⁻¹ • x) * ‖x‖ := by
        have := hg_hom hxpos (‖x‖⁻¹ • x) hu_ne
        rw [smul_inv_smul₀ hxpos.ne' x] at this; linarith
      rw [hgx]
      exact ⟨mul_le_mul_of_nonneg_right (hmin hu) hxpos.le,
        mul_le_mul_of_nonneg_right (hmax hu) hxpos.le⟩
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, hg_zero]
    · exact (hne ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩).elim

private lemma continuous_of_homog_one [ProperSpace E] {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hg_cont : ContinuousOn g ({0}ᶜ : Set E)) :
    Continuous g := by
  obtain ⟨_, M, _, hM, hbd⟩ := exists_bounds_of_homog_one hg_hom hg_pos hg_zero hg_cont
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    have hgy_nn : 0 ≤ g y := by
      by_cases hy0 : y = 0
      · simp [hy0, hg_zero]
      · exact (hg_pos y hy0).le
    rw [hg_zero, Real.dist_eq, sub_zero, abs_of_nonneg hgy_nn]
    exact (hbd y).2.trans_lt ((mul_lt_mul_of_pos_left hy hM).trans_eq (mul_div_cancel₀ ε hM.ne'))
  · exact hg_cont.continuousAt (isOpen_ne.mem_nhds hx)

/-- The origin lies in the interior of `{x | g x ≤ 1}` when `g` is positive `1`-homogeneous,
continuous on `{0}ᶜ`, and satisfies `g 0 = 0`. -/
theorem zero_mem_interior_sublevel_of_homog_one [ProperSpace E] {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hg_cont : ContinuousOn g ({0}ᶜ : Set E)) :
    (0 : E) ∈ interior {x : E | g x ≤ 1} := by
  obtain ⟨_, M, _, hM, hbd⟩ := exists_bounds_of_homog_one hg_hom hg_pos hg_zero hg_cont
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨M⁻¹, inv_pos.mpr hM, fun y hy ↦ ?_⟩
  rw [mem_ball_zero_iff] at hy; change g y ≤ 1
  exact (hbd y).2.trans
    ((mul_le_mul_of_nonneg_left hy.le hM.le).trans_eq (mul_inv_cancel₀ hM.ne'))

/-- Constructs a canonical `ConvexBody E` with carrier `{x | g x ≤ 1}` from a positive
`1`-homogeneous `C²` gauge `g` with coercive half-squared Hessian. -/
noncomputable def convexBody_of_coerciveHalfSqHessian [ProperSpace E] {g : E → ℝ} {c : ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0)
    (hcoerc : HasCoerciveHalfSqHessian g c) : ConvexBody E where
  carrier := {x : E | g x ≤ 1}
  convex' := by
    have heq : {x : E | g x ≤ 1} = {x ∈ (univ : Set E) | (1 / 2 : ℝ) * g x ^ 2 ≤ 1 / 2} := by
      ext x; simp only [mem_ofPred_eq, mem_univ, true_and]
      have hgx : 0 ≤ g x := by
        by_cases hx : x = 0
        · simp [hx, hg_zero]
        · exact (hg_pos x hx).le
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [heq]
    exact (convexOn_halfSq_of_coerciveHalfSqHessian hg_hom hg_zero hcoerc).convex_le (1 / 2)
  isCompact' := by
    obtain ⟨m, _, hm, _, hbd⟩ := exists_bounds_of_homog_one hg_hom hg_pos hg_zero
      hcoerc.2.1.continuousOn
    have hclosed : IsClosed {x : E | g x ≤ 1} := isClosed_le
      (continuous_of_homog_one hg_hom hg_pos hg_zero hcoerc.2.1.continuousOn) continuous_const
    refine (isCompact_closedBall (0 : E) m⁻¹).of_isClosed_subset hclosed fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    have h2 := mul_le_mul_of_nonneg_left ((hbd x).1.trans hx) (inv_nonneg.mpr hm.le)
    rwa [inv_mul_cancel_left₀ hm.ne', mul_one] at h2
  nonempty' := ⟨0, by simp [hg_zero]⟩

/-- Definitional unfolding of the carrier of `convexBody_of_coerciveHalfSqHessian`. -/
theorem convexBody_of_coerciveHalfSqHessian_def [ProperSpace E] {g : E → ℝ} {c : ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hcoerc : HasCoerciveHalfSqHessian g c) :
    (convexBody_of_coerciveHalfSqHessian hg_hom hg_pos hg_zero hcoerc).carrier =
      {x : E | g x ≤ 1} := by rfl

/-- Coercion of `convexBody_of_coerciveHalfSqHessian` to a set is `{x | g x ≤ 1}`. -/
@[simp]
theorem coe_convexBody_of_coerciveHalfSqHessian [ProperSpace E] {g : E → ℝ} {c : ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hcoerc : HasCoerciveHalfSqHessian g c) :
    ((convexBody_of_coerciveHalfSqHessian hg_hom hg_pos hg_zero hcoerc : ConvexBody E) : Set E) =
      {x : E | g x ≤ 1} := by rfl

/-- Membership characterization for `convexBody_of_coerciveHalfSqHessian`. -/
@[simp]
theorem mem_convexBody_of_coerciveHalfSqHessian [ProperSpace E] {g : E → ℝ} {c : ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hcoerc : HasCoerciveHalfSqHessian g c)
    {x : E} :
    x ∈ convexBody_of_coerciveHalfSqHessian hg_hom hg_pos hg_zero hcoerc ↔ g x ≤ 1 := by rfl

/-- A positive `1`-homogeneous `C²` gauge with coercive half-squared Hessian defines a convex
body `{x | g x ≤ 1}` with strictly positive curvature. -/
theorem hasStrictlyPositiveCurvature_of_coerciveHalfSqHessian [ProperSpace E] {g : E → ℝ} {c : ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = t * g x)
    (hg_pos : ∀ x ≠ 0, 0 < g x) (hg_zero : g 0 = 0) (hcoerc : HasCoerciveHalfSqHessian g c) :
    HasStrictlyPositiveCurvature {x : E | g x ≤ 1} := by
  set K : Set E := {x : E | g x ≤ 1}
  have hgauge : gauge K = g := gauge_sublevel_eq hg_hom hg_pos hg_zero
  have hK_conv := (convexBody_of_coerciveHalfSqHessian hg_hom hg_pos hg_zero hcoerc).convex
  have hK_nhds := mem_interior_iff_mem_nhds.mp
    (zero_mem_interior_sublevel_of_homog_one hg_hom hg_pos hg_zero hcoerc.2.1.continuousOn)
  refine ⟨hgauge ▸ hcoerc.2.1, fun x hx ↦ ?_⟩
  have hgx1 : g x = 1 := hgauge ▸ (gauge_eq_one_iff_mem_frontier hK_conv hK_nhds).mpr hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, hg_zero] at hgx1; norm_num at hgx1
  have hc2_x : ContDiffAt ℝ 2 g x := hcoerc.2.1.contDiffAt (isOpen_ne.mem_nhds hx_ne)
  have hfd_ne : fderiv ℝ (gauge K) x ≠ 0 := by
    rw [hgauge]; intro h0
    have heul := euler_fderiv_of_homog_one hg_hom hx_ne (hc2_x.differentiableAt (by norm_num))
    rw [h0] at heul; simp [hgx1] at heul
  refine ⟨hfd_ne, fun v hv htan ↦ ?_⟩
  rw [hgauge] at htan; rw [gaugeSecondFundamentalForm_def, hgauge]
  have hdiag := fderiv_fderiv_halfSq_diag hc2_x v
  rw [hgx1, one_mul, htan, sq, mul_zero, add_zero] at hdiag
  have hhess_pos : 0 < fderiv ℝ (fderiv ℝ g) x v v := by
    have hco := hcoerc.le_fderiv_fderiv_ne_zero hg_hom hx_ne v
    have hpos : 0 < c * ‖v‖ ^ 2 := mul_pos hcoerc.1 (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith
  exact div_pos hhess_pos (norm_pos_iff.mpr (hgauge ▸ hfd_ne))

end ConvexityFromCoercive

/-! ### $C^2$ radial perturbation stability -/

section PerturbationStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative $C^2$ perturbation stability for `HasCoerciveHalfSqHessian`. -/
theorem coerciveHalfSqHessian_of_c2_close {g₀ g : E → ℝ} {c M δ : ℝ}
    (hg₀ : HasCoerciveHalfSqHessian g₀ c) (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) (hM : 0 ≤ M)
    (hbound₀ : ∀ x ∈ sphere (0 : E) 1,
      |g₀ x| ≤ M ∧ ‖fderiv ℝ g₀ x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g₀) x‖ ≤ M)
    (hδ_nonneg : 0 ≤ δ) (hδ_le_one : δ ≤ 1) (hδ_small : δ * (4 * M + 2) ≤ c / 2)
    (hclose : ∀ x ∈ sphere (0 : E) 1,
      |g x - g₀ x| ≤ δ ∧ ‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ≤ δ ∧
      ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g₀) x‖ ≤ δ) :
    HasCoerciveHalfSqHessian g (c / 2) := by
  refine ⟨half_pos hg₀.1, hg_c2, fun x hx v ↦ ?_⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ by subst h0; simp at hx
  have hc2_0 := hg₀.2.1.contDiffAt (isOpen_ne.mem_nhds hx_ne)
  have hc2_g := hg_c2.contDiffAt (isOpen_ne.mem_nhds hx_ne)
  obtain ⟨hb0, hb1, hb2⟩ := hbound₀ x hx
  obtain ⟨hc0, hc1, hc2⟩ := hclose x hx
  have hg_abs : |g x| ≤ M + 1 := by
    have := abs_add_le (g x - g₀ x) (g₀ x); ring_nf at this; linarith
  have hnorm_fdg : ‖fderiv ℝ g x‖ ≤ M + 1 := by
    have := norm_add_le (fderiv ℝ g x - fderiv ℝ g₀ x) (fderiv ℝ g₀ x)
    rw [sub_add_cancel] at this; linarith
  have hfd_diff_v : |fderiv ℝ g x v - fderiv ℝ g₀ x v| ≤ δ * ‖v‖ := by
    rw [← Real.norm_eq_abs, ← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hc1 (norm_nonneg v))
  have hfd0_v : |fderiv ℝ g₀ x v| ≤ M * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hb1 (norm_nonneg v))
  have hfdg_v : |fderiv ℝ g x v| ≤ (M + 1) * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm_fdg (norm_nonneg v))
  have hfd2_diff :
      |fderiv ℝ (fderiv ℝ g) x v v - fderiv ℝ (fderiv ℝ g₀) x v v| ≤ δ * ‖v‖ ^ 2 := by
    calc |fderiv ℝ (fderiv ℝ g) x v v - fderiv ℝ (fderiv ℝ g₀) x v v|
        = ‖(fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g₀) x) v v‖ := by
          rw [← Real.norm_eq_abs]; rfl
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g₀) x‖ * ‖v‖) * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v))
      _ ≤ (δ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc2 (norm_nonneg v)) (norm_nonneg v)
      _ = δ * ‖v‖ ^ 2 := by ring
  have hfd2_0 : |fderiv ℝ (fderiv ℝ g₀) x v v| ≤ M * ‖v‖ ^ 2 := by
    calc |fderiv ℝ (fderiv ℝ g₀) x v v|
        = ‖fderiv ℝ (fderiv ℝ g₀) x v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ (‖fderiv ℝ (fderiv ℝ g₀) x‖ * ‖v‖) * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v))
      _ ≤ (M * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hb2 (norm_nonneg v)) (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 := by ring
  have hterm1 : |g x * fderiv ℝ (fderiv ℝ g) x v v - g₀ x * fderiv ℝ (fderiv ℝ g₀) x v v| ≤
      δ * (2 * M + 1) * ‖v‖ ^ 2 := by
    rw [show g x * fderiv ℝ (fderiv ℝ g) x v v - g₀ x * fderiv ℝ (fderiv ℝ g₀) x v v =
        g x * (fderiv ℝ (fderiv ℝ g) x v v - fderiv ℝ (fderiv ℝ g₀) x v v) +
          (g x - g₀ x) * fderiv ℝ (fderiv ℝ g₀) x v v by ring]
    calc _ ≤ |g x| * |fderiv ℝ (fderiv ℝ g) x v v - fderiv ℝ (fderiv ℝ g₀) x v v| +
            |g x - g₀ x| * |fderiv ℝ (fderiv ℝ g₀) x v v| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (M + 1) * (δ * ‖v‖ ^ 2) + δ * (M * ‖v‖ ^ 2) :=
          add_le_add (mul_le_mul hg_abs hfd2_diff (abs_nonneg _) (by linarith))
            (mul_le_mul hc0 hfd2_0 (abs_nonneg _) hδ_nonneg)
      _ = δ * (2 * M + 1) * ‖v‖ ^ 2 := by ring
  have hterm2 : |(fderiv ℝ g x v) ^ 2 - (fderiv ℝ g₀ x v) ^ 2| ≤ δ * (2 * M + 1) * ‖v‖ ^ 2 := by
    calc |(fderiv ℝ g x v) ^ 2 - (fderiv ℝ g₀ x v) ^ 2|
        = |fderiv ℝ g x v - fderiv ℝ g₀ x v| * |fderiv ℝ g x v + fderiv ℝ g₀ x v| := by
          rw [← abs_mul]; ring_nf
      _ ≤ (δ * ‖v‖) * ((M + 1) * ‖v‖ + M * ‖v‖) :=
          mul_le_mul hfd_diff_v ((abs_add_le _ _).trans (add_le_add hfdg_v hfd0_v))
            (abs_nonneg _) (mul_nonneg hδ_nonneg (norm_nonneg v))
      _ = δ * (2 * M + 1) * ‖v‖ ^ 2 := by ring
  have htot : |fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g y ^ 2)) x v v -
      fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * g₀ y ^ 2)) x v v| ≤ (c / 2) * ‖v‖ ^ 2 := by
    rw [fderiv_fderiv_halfSq_diag hc2_g, fderiv_fderiv_halfSq_diag hc2_0,
      show (g x * fderiv ℝ (fderiv ℝ g) x v v + (fderiv ℝ g x v) ^ 2) -
        (g₀ x * fderiv ℝ (fderiv ℝ g₀) x v v + (fderiv ℝ g₀ x v) ^ 2) =
        (g x * fderiv ℝ (fderiv ℝ g) x v v - g₀ x * fderiv ℝ (fderiv ℝ g₀) x v v) +
          ((fderiv ℝ g x v) ^ 2 - (fderiv ℝ g₀ x v) ^ 2) by ring]
    calc _ ≤ δ * (2 * M + 1) * ‖v‖ ^ 2 + δ * (2 * M + 1) * ‖v‖ ^ 2 :=
          (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = (δ * (4 * M + 2)) * ‖v‖ ^ 2 := by ring
      _ ≤ (c / 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hδ_small (sq_nonneg _)
  linarith [(abs_le.mp htot).1, hg₀.2.2 x hx v]

/-- Existence form of $C^2$ perturbation stability on a proper normed space. -/
theorem exists_coerciveHalfSqHessian_of_c2_close [ProperSpace E] {g₀ : E → ℝ} {c : ℝ}
    (hg₀ : HasCoerciveHalfSqHessian g₀ c) :
    ∃ δ > 0, ∀ g : E → ℝ, ContDiffOn ℝ 2 g ({0}ᶜ : Set E) →
      (∀ x ∈ sphere (0 : E) 1,
        |g x - g₀ x| ≤ δ ∧ ‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ≤ δ ∧
        ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g₀) x‖ ≤ δ) →
      HasCoerciveHalfSqHessian g (c / 2) := by
  have hs_sub : sphere (0 : E) 1 ⊆ ({0}ᶜ : Set E) := fun x hx h0 ↦ by
    rw [mem_singleton_iff] at h0; subst h0; simp at hx
  have hcont_sum : ContinuousOn
      (fun x : E ↦ |g₀ x| + ‖fderiv ℝ g₀ x‖ + ‖fderiv ℝ (fderiv ℝ g₀) x‖) (sphere (0 : E) 1) := by
    intro x hx
    have hc2 := hg₀.2.1.contDiffAt (isOpen_ne.mem_nhds (hs_sub hx))
    exact ((hc2.continuousAt.abs.add (hc2.continuousAt_fderiv (by norm_num)).norm).add
      ((hc2.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
        one_ne_zero).norm).continuousWithinAt
  obtain ⟨M, hM_pos, hM_bd⟩ : ∃ M > 0, ∀ x ∈ sphere (0 : E) 1,
      |g₀ x| ≤ M ∧ ‖fderiv ℝ g₀ x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g₀) x‖ ≤ M := by
    by_cases hne : (sphere (0 : E) 1).Nonempty
    · obtain ⟨x₀, _, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne hcont_sum
      set M₀ := |g₀ x₀| + ‖fderiv ℝ g₀ x₀‖ + ‖fderiv ℝ (fderiv ℝ g₀) x₀‖ + 1
      refine ⟨M₀, by dsimp [M₀]; positivity, fun x hx ↦ ?_⟩
      have hle := isMaxOn_iff.mp hmax x hx
      have h1 := abs_nonneg (g₀ x); have h2 := norm_nonneg (fderiv ℝ g₀ x)
      have h3 := norm_nonneg (fderiv ℝ (fderiv ℝ g₀) x)
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  set δ : ℝ := min 1 ((c / 2) / (4 * M + 2))
  have hdenom : 0 < 4 * M + 2 := by linarith
  exact ⟨δ, lt_min zero_lt_one (div_pos (half_pos hg₀.1) hdenom), fun g hg_c2 hclose ↦
    coerciveHalfSqHessian_of_c2_close hg₀ hg_c2 hM_pos.le hM_bd
      (lt_min zero_lt_one (div_pos (half_pos hg₀.1) hdenom)).le (min_le_left _ _)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom.le).trans_eq
        (div_mul_cancel₀ (c / 2) hdenom.ne')) hclose⟩

end PerturbationStability

end

end Papers.arxiv_2404_15188
