module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Boris S. Mordukhovich,
   Wilkreffy M. S. Santos, João Carlos O. Souza, "An Inexact Boosted Difference of Convex
   Algorithm for Nondifferentiable Functions", arXiv:2412.05697,
   https://arxiv.org/abs/2412.05697. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05697.ConvexPrelims

import PaperLib.Optimization.FirstOrder.AffineSmoothness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

/-!
# DC Programming Problem, Criticality, and the Inexact Boosted DC Algorithm (InmBDCA)

Formalization of Sections 3 and 4 of *An Inexact Boosted
Difference of Convex Algorithm for Nondifferentiable Functions* (`arXiv:2412.05697`).

## Main declarations

- DC problem formulation, standing assumptions, criticality, and stationarity: `dcObj`,
  `dcDirDeriv`, `DCStandingAssumptions`, `DCStandingAssumptions.optVal`,
  `DCStandingAssumptions.regularize_convex`, `IsCritical`, `IsEpsCritical`,
  `symmetricLimitingSubdiff`, `isCritical_iff_gradient_mem_hilbertSubdiff`,
  `isCritical_of_zero_mem_clarkeGradSubdiff_dcObj`,
  `isCritical_iff_zero_mem_clarkeGradSubdiff_of_hasStrictFDerivAt`,
  `isCritical_of_zero_mem_innerLimitingSubdiff_dcObj`,
  `isCritical_of_zero_mem_symmetricLimitingSubdiff_dcObj`.
- Neighborhood descent for differentiable `g`: `exact_subproblem_grad_sub_lt`,
  `exists_ball_grad_sub_lt`, `dcDirDeriv_neg_of_inexact_grad`.
- Exact nmBDCA and inexact InmBDCA specifications (Algorithms 1 and 2): `NmBDCAIterates`,
  `isMinOn_subproblem_iff_mem_hilbertSubdiff`, `InmBDCAIterates`,
  `InmBDCAIterates.toNmBDCAIterates`, `NmBDCAIterates.toInmBDCAIterates`,
  `inmBDCA_subproblem_solvable`, `inexact_subproblem_g_bound`,
  `eventually_linesearch_ineq_of_continuous`, `hatTau_pos`, `linesearch_ineq_on_Ioc`,
  `exists_backtracking_step`, `exists_minimal_backtracking_step`,
  `InmBDCAIterates.isEpsCritical_of_dir_eq_zero`, `InmBDCAIterates.dcObj_y_le`,
  `InmBDCAIterates.dcObj_succ_le`, `InmBDCAIterates.step_sq_le_dcObj_sub`.

## Source correspondence

- `\label{dcproblem}`, `(H1)`, `(H2)`, and Section 3 quadratic regularization remark: `dcObj`,
  `DCStandingAssumptions`, `DCStandingAssumptions.optVal`,
  `DCStandingAssumptions.regularize_convex`.
- `\label{crit}` and `\label{stat}` (`\eqref{c-stat}`): `IsCritical`, `IsEpsCritical`,
  `symmetricLimitingSubdiff`, `isCritical_iff_gradient_mem_hilbertSubdiff`,
  `isCritical_of_zero_mem_clarkeGradSubdiff_dcObj`,
  `isCritical_iff_zero_mem_clarkeGradSubdiff_of_hasStrictFDerivAt`,
  `isCritical_of_zero_mem_innerLimitingSubdiff_dcObj`,
  `isCritical_of_zero_mem_symmetricLimitingSubdiff_dcObj`.
- Algorithm 1, and Section 4
  descent-direction proposition: `NmBDCAIterates`,
  `isMinOn_subproblem_iff_mem_hilbertSubdiff`, `exact_subproblem_grad_sub_lt`,
  `exists_ball_grad_sub_lt`, `dcDirDeriv_neg_of_inexact_grad`.
- Algorithm 2 (InmBDCA), `\eqref{2inexactnmBDCA}`, `\eqref{3inexactnmBDCA}`, Section 4 remark
  recovering nmBDCA when $\theta = 0, \varepsilon_k = 0$, and `\eqref{1inexactnmBDCA}`:
  `InmBDCAIterates`, `InmBDCAIterates.toNmBDCAIterates`, `NmBDCAIterates.toInmBDCAIterates`,
  `inmBDCA_subproblem_solvable`, `inexact_subproblem_g_bound`.
- `\label{descent}`: `InmBDCAIterates.isEpsCritical_of_dir_eq_zero`, `InmBDCAIterates.dcObj_y_le`.
- `\label{pr:wdef}`: `eventually_linesearch_ineq_of_continuous`, `hatTau_pos`,
  `linesearch_ineq_on_Ioc`, `exists_backtracking_step`, `exists_minimal_backtracking_step`.
- `\label{descent1}` (`\eqref{ineqdescent1}`): `InmBDCAIterates.dcObj_succ_le`,
  `InmBDCAIterates.step_sq_le_dcObj_sub`.

## Formalization notes

None in the theorem statements of Sections 3–4. Note that Algorithm 2 Step 3
(`Inexact_BDCA_arxiv.tex`, line 314) prints `\lambda_k := \xi \lambda_k` (copied from Algorithm 1)
instead of `\lambda_k := \beta \lambda_k` matching Step 1 (`\beta \in (0, 1)`) and the proof of
Theorem `\label{pr:wdef}` (line 466), and the prose proof of Proposition `\label{descent1}` (line
486) prints `\rho/2 - \theta` for `\sigma/2 - \theta` without affecting the statement.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2412_05697

section GeneralDC

/-- The Difference-of-Convex (DC) objective function $\phi(x) := g(x) - h(x)$
(`\eqref{dcproblem}`). -/
@[expose] def dcObj {E : Type*} (g h : E → ℝ) (x : E) : ℝ :=
  g x - h x

/-- Definitional unfolding of `dcObj`. -/
theorem dcObj_def {E : Type*} (g h : E → ℝ) (x : E) : dcObj g h x = g x - h x := rfl

/-- Evaluation lemma for `dcObj`. -/
@[simp, grind =]
theorem dcObj_apply {E : Type*} (g h : E → ℝ) (x : E) : dcObj g h x = g x - h x := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional derivative $\phi'(x; d) := g'(x; d) - h'(x; d)$ (`\eqref{eq:phi1}`) of a DC
decomposition $\phi = g - h$. -/
@[expose] noncomputable def dcDirDeriv (g h : E → ℝ) (x d : E) : ℝ :=
  TauCeti.rightDirDeriv g x d - TauCeti.rightDirDeriv h x d

/-- Definitional unfolding of `dcDirDeriv`. -/
theorem dcDirDeriv_def (g h : E → ℝ) (x d : E) :
    dcDirDeriv g h x d = TauCeti.rightDirDeriv g x d - TauCeti.rightDirDeriv h x d := rfl

/-- Evaluation lemma for `dcDirDeriv`. -/
@[simp, grind =]
theorem dcDirDeriv_apply (g h : E → ℝ) (x d : E) :
    dcDirDeriv g h x d = TauCeti.rightDirDeriv g x d - TauCeti.rightDirDeriv h x d := rfl

/-- Standing assumptions `(H1)` and `(H2)` on the DC decomposition $\phi = g - h$ with strong
convexity modulus $\sigma > 0$. -/
structure DCStandingAssumptions (g h : E → ℝ) (σ : ℝ) : Prop where
  /-- Positivity of the strong convexity modulus $\sigma > 0$. -/
  sigma_pos : 0 < σ
  /-- Strong convexity of $g$ on $\mathbb{R}^n$ with modulus $\sigma$ (`(H1)`). -/
  strongConvex_g : StrongConvexOn univ σ g
  /-- Strong convexity of $h$ on $\mathbb{R}^n$ with modulus $\sigma$ (`(H1)`). -/
  strongConvex_h : StrongConvexOn univ σ h
  /-- Boundedness from below of $\phi = g - h$ (`(H2)`). -/
  bddBelow_obj : BddBelow (range (dcObj g h))

/-- The optimal value $\bar{\phi} := \inf_{x \in \mathbb{R}^n} \phi(x)$ under `(H2)`. -/
@[expose] noncomputable def DCStandingAssumptions.optVal {g h : E → ℝ} {σ : ℝ}
    (_ : DCStandingAssumptions g h σ) : ℝ :=
  sInf (range (dcObj g h))

/-- Definitional unfolding of `DCStandingAssumptions.optVal`. -/
theorem DCStandingAssumptions.optVal_def {g h : E → ℝ} {σ : ℝ}
    (hAssump : DCStandingAssumptions g h σ) :
    hAssump.optVal = sInf (range (dcObj g h)) := rfl

/-- Every point evaluates at least to `optVal` under `(H2)`. -/
theorem DCStandingAssumptions.optVal_le {g h : E → ℝ} {σ : ℝ}
    (hAssump : DCStandingAssumptions g h σ) (x : E) :
    hAssump.optVal ≤ dcObj g h x :=
  csInf_le hAssump.bddBelow_obj ⟨x, rfl⟩

/-- **Quadratic regularization of a DC decomposition** (Section 3 remark): adding
$(\sigma / 2) \|x\|^2$ to two convex functions $f_1, f_2$ produces $\sigma$-strongly convex
functions $g, h$ with the exact same DC objective $g - h = f_1 - f_2$. -/
theorem DCStandingAssumptions.regularize_convex {f₁ f₂ : E → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
    (hbdd : BddBelow (range (dcObj f₁ f₂))) :
    let g : E → ℝ := fun x ↦ f₁ x + σ / 2 * ‖x‖ ^ 2
    let h : E → ℝ := fun x ↦ f₂ x + σ / 2 * ‖x‖ ^ 2
    dcObj g h = dcObj f₁ f₂ ∧ DCStandingAssumptions g h σ := by
  dsimp only
  have heq : dcObj (fun x ↦ f₁ x + σ / 2 * ‖x‖ ^ 2) (fun x ↦ f₂ x + σ / 2 * ‖x‖ ^ 2) =
      dcObj f₁ f₂ := by
    ext x; simp [dcObj_apply]
  have hsc₁ : StrongConvexOn univ σ (fun x ↦ f₁ x + σ / 2 * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    convert hf₁ using 1
    ext x; ring
  have hsc₂ : StrongConvexOn univ σ (fun x ↦ f₂ x + σ / 2 * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    convert hf₂ using 1
    ext x; ring
  refine ⟨heq, ⟨hσ, hsc₁, hsc₂, ?_⟩⟩
  rwa [heq]

/-- **DC criticality**: a point $\bar{x}$ is critical for $\phi = g - h$ when
$\partial g(\bar{x}) \cap \partial h(\bar{x}) \neq \varnothing$. -/
@[expose] def IsCritical (g h : E → ℝ) (x : E) : Prop :=
  (Optimization.hilbertSubdiff g x ∩ Optimization.hilbertSubdiff h x).Nonempty

/-- Definitional unfolding of `IsCritical`. -/
theorem isCritical_def (g h : E → ℝ) (x : E) :
    IsCritical g h x =
      (Optimization.hilbertSubdiff g x ∩ Optimization.hilbertSubdiff h x).Nonempty := rfl

/-- Characterization of `IsCritical`. -/
@[simp]
theorem isCritical_iff {g h : E → ℝ} {x : E} :
    IsCritical g h x ↔
      ∃ v : E, v ∈ Optimization.hilbertSubdiff g x ∧ v ∈ Optimization.hilbertSubdiff h x :=
  Iff.rfl

/-- **$\varepsilon$-criticality** (Proposition `\label{descent}`): a point $\bar{x}$ is
$\varepsilon$-critical for $\phi = g - h$ when
$\partial_\varepsilon g(\bar{x}) \cap \partial_\varepsilon h(\bar{x}) \neq \varnothing$. -/
@[expose] def IsEpsCritical (g h : E → ℝ) (ε : ℝ) (x : E) : Prop :=
  (TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (g z : EReal)) ε x ∩
    TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (h z : EReal)) ε x).Nonempty

/-- Definitional unfolding of `IsEpsCritical`. -/
theorem isEpsCritical_def (g h : E → ℝ) (ε : ℝ) (x : E) :
    IsEpsCritical g h ε x =
      (TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (g z : EReal)) ε x ∩
        TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (h z : EReal)) ε x).Nonempty := rfl

/-- Characterization of `IsEpsCritical`. -/
@[simp]
theorem isEpsCritical_iff {g h : E → ℝ} {ε : ℝ} {x : E} :
    IsEpsCritical g h ε x ↔
      ∃ v : E,
        v ∈ TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (g z : EReal)) ε x ∧
        v ∈ TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (h z : EReal)) ε x :=
  Iff.rfl

/-- At $\varepsilon = 0$, `0`-criticality coincides with exact DC criticality `IsCritical`. -/
theorem isCritical_iff_isEpsCritical_zero (g h : E → ℝ) (x : E) :
    IsEpsCritical g h 0 x ↔ IsCritical g h x := by
  simp only [isEpsCritical_iff, isCritical_iff, TauCeti.epsSubdifferential_zero,
    Optimization.hilbertSubdiff_def]

/-- When $g$ is convex and differentiable at $\bar{x}$, criticality reduces to
$\nabla g(\bar{x}) \in \partial h(\bar{x})$ (Section 3). -/
theorem isCritical_iff_gradient_mem_hilbertSubdiff [CompleteSpace E] {g h : E → ℝ}
    (hg : ConvexOn ℝ univ g) {xBar : E} (hdiff : DifferentiableAt ℝ g xBar) :
    IsCritical g h xBar ↔ gradient g xBar ∈ Optimization.hilbertSubdiff h xBar := by
  rw [isCritical_iff]
  constructor
  · rintro ⟨v, hvg, hvh⟩
    rw [hilbertSubdiff_eq_singleton_gradient hg hdiff, mem_singleton_iff] at hvg
    rwa [← hvg]
  · intro hgrad
    refine ⟨gradient g xBar, ?_, hgrad⟩
    rw [hilbertSubdiff_eq_singleton_gradient hg hdiff, mem_singleton_iff]

/-- **Mordukhovich symmetric subdifferential** (Remark `\label{stat}`):
$\partial_M^0 f(x) := \partial_M f(x) \cup (-\partial_M (-f)(x))$. -/
@[expose] noncomputable def symmetricLimitingSubdiff (f : E → ℝ) (x : E) : Set E :=
  VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ∪
    (-VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (-f z : EReal)) x)

/-- Definitional unfolding of `symmetricLimitingSubdiff`. -/
theorem symmetricLimitingSubdiff_def (f : E → ℝ) (x : E) :
    symmetricLimitingSubdiff f x =
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ∪
        (-VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (-f z : EReal)) x) := rfl

/-- Membership characterization of `symmetricLimitingSubdiff`. -/
@[simp]
theorem mem_symmetricLimitingSubdiff_iff {f : E → ℝ} {x v : E} :
    v ∈ symmetricLimitingSubdiff f x ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ∨
        -v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (-f z : EReal)) x :=
  Iff.rfl

/-- Equivalence between minimizing the linearized subproblem `z ↦ g z - ⟪w, z - x⟫_ℝ` on `univ`
and the subgradient inclusion `w ∈ Optimization.hilbertSubdiff g y` (Remark in Section 4). -/
theorem isMinOn_subproblem_iff_mem_hilbertSubdiff {g : E → ℝ} {x w y : E} :
    IsMinOn (fun z : E ↦ g z - ⟪w, z - x⟫_ℝ) univ y ↔
      w ∈ Optimization.hilbertSubdiff g y := by
  rw [isMinOn_iff, Optimization.mem_hilbertSubdiff_iff]
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun z ↦ ?_
  have hlin : ⟪w, z - x⟫_ℝ - ⟪w, y - x⟫_ℝ = ⟪w, z - y⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **Exact subproblem gradient inequality**: if $y$ minimizes the exact
subproblem `z ↦ g z - ⟪w, z - x⟫_ℝ` on `univ`, $g$ is convex and differentiable at $y$,
$y \neq x$, and $\sigma > 0$, then $\nabla g(y) = w$ and
$\|\nabla g(y) - w\| < \sigma \|y - x\|$. -/
theorem exact_subproblem_grad_sub_lt [CompleteSpace E] {g : E → ℝ}
    (hg : ConvexOn ℝ univ g) {x y w : E} {σ : ℝ} (hσ : 0 < σ)
    (hdiff : DifferentiableAt ℝ g y)
    (hmin : IsMinOn (fun z : E ↦ g z - ⟪w, z - x⟫_ℝ) univ y) (hyx : y ≠ x) :
    gradient g y = w ∧ ‖gradient g y - w‖ < σ * ‖y - x‖ := by
  have hw_mem : w ∈ Optimization.hilbertSubdiff g y :=
    isMinOn_subproblem_iff_mem_hilbertSubdiff.mp hmin
  rw [hilbertSubdiff_eq_singleton_gradient hg hdiff, mem_singleton_iff] at hw_mem
  have hgrad : gradient g y = w := hw_mem.symm
  refine ⟨hgrad, ?_⟩
  rw [hgrad, sub_self, norm_zero]
  have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  positivity

/-- **Open neighborhood preservation of the subproblem gradient bound**:
if $g$ is convex and differentiable on $E$ and $\|\nabla g(\hat{y}) - w\| < \sigma \|\hat{y} - x\|$,
then there exists $r > 0$ such that $\|\nabla g(y) - w\| < \sigma \|y - x\|$ for all
$y \in B(\hat{y}; r)$. -/
theorem exists_ball_grad_sub_lt [CompleteSpace E] {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    (hdiff : Differentiable ℝ g) {x w yHat : E} {σ : ℝ}
    (hlt : ‖gradient g yHat - w‖ < σ * ‖yHat - x‖) :
    ∃ r > 0, ∀ y ∈ Metric.ball yHat r, ‖gradient g y - w‖ < σ * ‖y - x‖ := by
  let Φ : E → ℝ := fun y ↦ σ * ‖y - x‖ - ‖gradient g y - w‖
  have hcont : Continuous Φ := by
    have hgrad := Optimization.continuous_gradient_of_convexOn hg hdiff
    fun_prop
  have hpos : 0 < Φ yHat := sub_pos.mpr hlt
  have hopen : IsOpen {y : E | 0 < Φ y} := isOpen_lt continuous_const hcont
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hopen yHat hpos
  exact ⟨r, hrpos, fun y hy ↦ sub_pos.mp (hrball hy)⟩

end GeneralDC

section FiniteDimAlg

variable {n : ℕ}

/-- In finite dimensions, `VariationalAnalysis.innerLimitingSubdiff` of a locally Lipschitz
function is contained in `VariationalAnalysis.clarkeGradSubdiff`. -/
theorem innerLimitingSubdiff_subset_clarkeGradSubdiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ⊆
      VariationalAnalysis.clarkeGradSubdiff f x := by
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf]
  exact subset_convexHull ℝ _

/-- In finite dimensions, `symmetricLimitingSubdiff` of a locally Lipschitz function is contained
in `VariationalAnalysis.clarkeGradSubdiff`. -/
theorem symmetricLimitingSubdiff_subset_clarkeGradSubdiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    symmetricLimitingSubdiff f x ⊆ VariationalAnalysis.clarkeGradSubdiff f x := by
  rintro v (hv | hv)
  · exact innerLimitingSubdiff_subset_clarkeGradSubdiff hf hv
  · have hneg := innerLimitingSubdiff_subset_clarkeGradSubdiff hf.neg hv
    rw [VariationalAnalysis.clarkeGradSubdiff_neg] at hneg
    simpa using neg_mem_neg.mpr hneg

/-- For a convex function `f : EuclideanSpace ℝ (Fin n) → ℝ`, `symmetricLimitingSubdiff`
coincides with `Optimization.hilbertSubdiff` (Remark `\label{stat}`). -/
theorem symmetricLimitingSubdiff_eq_hilbertSubdiff_of_convexOn
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ univ f)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmetricLimitingSubdiff f x = Optimization.hilbertSubdiff f x := by
  have hcont : Continuous f := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hf)
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hcont.continuousAt
  refine Subset.antisymm ?_ ?_
  · exact (symmetricLimitingSubdiff_subset_clarkeGradSubdiff hlip).trans_eq
      (clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn hf hcont.continuousAt)
  · intro v hv
    exact Or.inl (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x
      (hilbertSubdiff_subset_innerFrechetSubdiff f x hv))

/-- **Clarke generalized gradient inclusion for DC functions** (`\eqref{c-stat}`):
for convex $g, h : \mathbb{R}^n \to \mathbb{R}$,
$\partial_C \phi(\bar{x}) \subseteq \partial g(\bar{x}) - \partial h(\bar{x})$. -/
theorem clarkeGradSubdiff_dcObj_subset {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff (dcObj g h) xBar ⊆
      Optimization.hilbertSubdiff g xBar - Optimization.hilbertSubdiff h xBar := by
  have hgcont : Continuous g := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hg)
  have hhcont : Continuous h := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh)
  have hglip : VariationalAnalysis.IsLocallyLipschitzAt g xBar :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hgcont.continuousAt
  have hhlip : VariationalAnalysis.IsLocallyLipschitzAt h xBar :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hh hhcont.continuousAt
  have heq : dcObj g h = g + (-h) := by ext z; simp [dcObj_apply, sub_eq_add_neg]
  rw [heq]
  refine (VariationalAnalysis.clarkeGradSubdiff_add_subset hglip hhlip.neg).trans ?_
  rw [VariationalAnalysis.clarkeGradSubdiff_neg,
    clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn hg hgcont.continuousAt,
    clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn hh hhcont.continuousAt,
    sub_eq_add_neg]

/-- **$C$-stationarity implies DC criticality** (Remark `\label{stat}`, `\eqref{c-stat}`):
if $0 \in \partial_C \phi(\bar{x})$, then $\bar{x}$ is critical for $\phi = g - h$. -/
theorem isCritical_of_zero_mem_clarkeGradSubdiff_dcObj {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈
      VariationalAnalysis.clarkeGradSubdiff (dcObj g h) xBar) :
    IsCritical g h xBar := by
  obtain ⟨u, hu, v, hv, huv⟩ := clarkeGradSubdiff_dcObj_subset hg hh xBar hzero
  have huv_eq : u = v := sub_eq_zero.mp huv
  subst huv_eq
  exact ⟨u, hu, hv⟩

/-- When $g$ is $C^1$-smooth around $\bar{x}$
(`HasStrictFDerivAt g (innerSL ℝ (gradient g xBar)) xBar`),
$C$-stationarity $0 \in \partial_C \phi(\bar{x})$ is equivalent to criticality
(Remark `\label{stat}`). -/
theorem isCritical_iff_zero_mem_clarkeGradSubdiff_of_hasStrictFDerivAt
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hstrict : HasStrictFDerivAt g (innerSL ℝ (gradient g xBar)) xBar) :
    IsCritical g h xBar ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.clarkeGradSubdiff (dcObj g h) xBar := by
  have hhcont : Continuous h := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh)
  have heq : dcObj g h = (-h) + g := by ext z; simp [dcObj_apply]; ring
  rw [heq, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict,
    VariationalAnalysis.clarkeGradSubdiff_neg,
    clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn hh hhcont.continuousAt,
    isCritical_iff_gradient_mem_hilbertSubdiff hg hstrict.differentiableAt]
  simp only [Set.mem_add, Set.mem_neg, mem_singleton_iff]
  constructor
  · intro hgrad
    exact ⟨-gradient g xBar, by simpa using hgrad, gradient g xBar, rfl, neg_add_cancel _⟩
  · rintro ⟨u, hu, v, rfl, huv⟩
    have hu_eq : u = -gradient g xBar := eq_neg_of_add_eq_zero_left huv
    simpa [hu_eq] using hu

private lemma isLocallyLipschitzAt_dcObj {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsLocallyLipschitzAt (dcObj g h) x := by
  have hgcont : Continuous g := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hg)
  have hhcont : Continuous h := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh)
  obtain ⟨Kg, hKg0, Ug, hUg, hLg⟩ :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hgcont.continuousAt
  obtain ⟨Kh, hKh0, Uh, hUh, hLh⟩ :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hh hhcont.continuousAt
  refine ⟨Kg + Kh, by positivity, Ug ∩ Uh, inter_mem hUg hUh, fun y hy z hz ↦ ?_⟩
  have h1 := hLg y hy.1 z hz.1
  have h2 := hLh y hy.2 z hz.2
  have htri : |dcObj g h y - dcObj g h z| ≤ |g y - g z| + |h y - h z| := by
    simpa only [dcObj_apply, sub_sub_sub_comm, sub_zero, zero_sub, abs_neg] using
      abs_sub_le (g y - g z) 0 (h y - h z)
  linarith [show (Kg + Kh) * ‖y - z‖ = Kg * ‖y - z‖ + Kh * ‖y - z‖ by ring]

/-- **$M$-stationarity implies DC criticality** (Remark `\label{stat}`):
if $0 \in \partial_M \phi(\bar{x})$, then $\bar{x}$ is critical for $\phi = g - h$. -/
theorem isCritical_of_zero_mem_innerLimitingSubdiff_dcObj {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (dcObj g h z : EReal)) xBar) :
    IsCritical g h xBar :=
  isCritical_of_zero_mem_clarkeGradSubdiff_dcObj hg hh
    (innerLimitingSubdiff_subset_clarkeGradSubdiff (isLocallyLipschitzAt_dcObj hg hh xBar) hzero)

/-- **Symmetric $M$-stationarity implies DC criticality** (Remark `\label{stat}`):
if $0 \in \partial_M^0 \phi(\bar{x})$, then $\bar{x}$ is critical for $\phi = g - h$. -/
theorem isCritical_of_zero_mem_symmetricLimitingSubdiff_dcObj
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ symmetricLimitingSubdiff (dcObj g h) xBar) :
    IsCritical g h xBar :=
  isCritical_of_zero_mem_clarkeGradSubdiff_dcObj hg hh
    (symmetricLimitingSubdiff_subset_clarkeGradSubdiff
      (isLocallyLipschitzAt_dcObj hg hh xBar) hzero)

/-- Quadratic subgradient lower bound for a $\sigma$-strongly convex function (Item `(ii)` of
Proposition `\label{equistronglyconvex}`). -/
theorem strongConvexOn_quad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    (hf : ConvexOn ℝ univ f) (hsc : StrongConvexOn univ σ f)
    (x y v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Optimization.hilbertSubdiff f x) :
    f x + ⟪v, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h12 : StrongConvexOn univ σ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ∀ v ∈ Optimization.hilbertSubdiff f x,
        f x + ⟪v, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
    (strongConvexOn_tfae hf σ).out 1 2
  exact h12.mp hsc x y v hv

/-- Strong monotonicity of the subdifferential for a $\sigma$-strongly convex function
(Item `(iii)` of Proposition `\label{equistronglyconvex}`). -/
theorem strongConvexOn_subdiff_mono {f : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    (hf : ConvexOn ℝ univ f) (hsc : StrongConvexOn univ σ f)
    (x y w v : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ Optimization.hilbertSubdiff f x) (hv : v ∈ Optimization.hilbertSubdiff f y) :
    σ * ‖y - x‖ ^ 2 ≤ ⟪w - v, x - y⟫_ℝ := by
  have h13 : StrongConvexOn univ σ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin n),
        ∀ w ∈ Optimization.hilbertSubdiff f x, ∀ v ∈ Optimization.hilbertSubdiff f y,
        σ * ‖y - x‖ ^ 2 ≤ ⟪w - v, x - y⟫_ℝ :=
    (strongConvexOn_tfae hf σ).out 1 3
  exact h13.mp hsc x y w hw v hv

/-- **Convergence of directional difference quotients for DC functions** (`\eqref{eq:phi1}`). -/
theorem tendsto_slope_dcDirDeriv {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    (x d : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ (dcObj g h (x + t • d) - dcObj g h x) / t)
      (𝓝[>] 0) (𝓝 (dcDirDeriv g h x d)) := by
  have hlim := (tendsto_slope_rightDirDeriv hg x d).sub (tendsto_slope_rightDirDeriv hh x d)
  refine hlim.congr fun t ↦ ?_
  simp only [dcObj_apply]
  ring

/-- **Strict descent direction in a neighborhood of the subproblem solution when $g$ is
differentiable** (Section 4 unlabelled proposition): if $g, h$ are $\sigma$-strongly convex
with $\sigma > 0$, $g$ is differentiable, $w \in \partial h(x)$, $y \neq x$, and
$\|\nabla g(y) - w\| < \sigma \|y - x\|$, then $\phi'(y; y - x) < 0$. -/
theorem dcDirDeriv_neg_of_inexact_grad {g h : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hg : StrongConvexOn univ σ g) (hh : StrongConvexOn univ σ h)
    (hdiff : Differentiable ℝ g) {x w y : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Optimization.hilbertSubdiff h x) (hyx : y ≠ x)
    (hlt : ‖gradient g y - w‖ < σ * ‖y - x‖) :
    dcDirDeriv g h y (y - x) < 0 := by
  have hgconv : ConvexOn ℝ univ g := hg.convexOn (fun _ ↦ by positivity)
  have hhconv : ConvexOn ℝ univ h := hh.convexOn (fun _ ↦ by positivity)
  have hgdir : TauCeti.rightDirDeriv g y (y - x) = ⟪gradient g y, y - x⟫_ℝ := by
    obtain ⟨hsup, _⟩ := rightDirDeriv_eq_sSup_hilbertSubdiff hgconv y (y - x)
    rw [hsup, hilbertSubdiff_eq_singleton_gradient hgconv (hdiff y)]
    have hset : {r : ℝ | ∃ z ∈ ({gradient g y} : Set (EuclideanSpace ℝ (Fin n))),
        r = ⟪z, y - x⟫_ℝ} = {⟪gradient g y, y - x⟫_ℝ} := by
      ext r; simp
    rw [hset, csSup_singleton]
  obtain ⟨_, v, hv, hhdir⟩ := rightDirDeriv_eq_sSup_hilbertSubdiff hhconv y (y - x)
  have hmon := strongConvexOn_subdiff_mono hhconv hh y x v w hv hw
  have hwv : ⟪w - v, y - x⟫_ℝ ≤ -σ * ‖y - x‖ ^ 2 := by
    have hneg : ⟪w - v, y - x⟫_ℝ = -⟪v - w, y - x⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    have hnorm_sq : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
    nlinarith [hmon, hneg, hnorm_sq]
  have hcs : ⟪gradient g y - w, y - x⟫_ℝ ≤ ‖gradient g y - w‖ * ‖y - x‖ :=
    real_inner_le_norm _ _
  have hsplit : ⟪gradient g y, y - x⟫_ℝ - ⟪v, y - x⟫_ℝ =
      ⟪gradient g y - w, y - x⟫_ℝ + ⟪w - v, y - x⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left]; ring
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hstrict : ‖gradient g y - w‖ * ‖y - x‖ < σ * ‖y - x‖ ^ 2 := by
    nlinarith
  rw [dcDirDeriv_apply, hgdir, hhdir]
  linarith

/-- Specification of an iterate sequence $(x^k, y^k, w^k, \nu_k, \bar{\lambda}_k,
\lambda_k)_{k \in \mathbb{N}}$ generated by the exact **Non-monotone boosted DC Algorithm
(nmBDCA)** (Algorithm 1, `\eqref{subproblemnmBDCA}`). -/
structure NmBDCAIterates (g h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ ρ β : ℝ) (x y w : ℕ → EuclideanSpace ℝ (Fin n))
    (ν lamBar lam : ℕ → ℝ) : Prop where
  /-- Positivity of the strong convexity modulus $\sigma > 0$. -/
  sigma_pos : 0 < σ
  /-- Positivity of the Armijo descent coefficient $\rho > 0$. -/
  rho_pos : 0 < ρ
  /-- Positivity of the backtracking factor $\beta > 0$. -/
  beta_pos : 0 < β
  /-- Upper bound $\beta < 1$ on the backtracking factor. -/
  beta_lt_one : β < 1
  /-- Nonnegativity of the nonmonotonicity sequence $(\nu_k)$. -/
  nu_nonneg : ∀ k, 0 ≤ ν k
  /-- Nonnegativity of the initial trial stepsizes $(\bar{\lambda}_k)$. -/
  lamBar_nonneg : ∀ k, 0 ≤ lamBar k
  /-- Step 2 exact subgradient selection $w^k \in \partial h(x^k)$. -/
  w_mem : ∀ k, w k ∈ Optimization.hilbertSubdiff h (x k)
  /-- Step 2 exact convex subproblem optimality $y^k \in \arg\min_{z \in \mathbb{R}^n}
  \{g(z) - \langle w^k, z - x^k \rangle\}$ (`\eqref{subproblemnmBDCA}`). -/
  y_min : ∀ k, IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦ g z - ⟪w k, z - x k⟫_ℝ) univ (y k)
  /-- Step 3 backtracking exponent: $\lambda_k = \beta^j \bar{\lambda}_k$ for some
  $j \in \mathbb{N}$ whenever $d^k = y^k - x^k \neq 0$. -/
  backtrack : ∀ k, y k - x k ≠ 0 → ∃ j : ℕ, lam k = β ^ j * lamBar k
  /-- Step 3 nonmonotone Armijo acceptance inequality whenever $d^k \neq 0$. -/
  armijo : ∀ k, y k - x k ≠ 0 →
    dcObj g h (y k + lam k • (y k - x k)) ≤
      dcObj g h (y k) - ρ * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 + ν k
  /-- Step 4 iterate update $x^{k+1} = y^k + \lambda_k d^k$ whenever $d^k \neq 0$. -/
  step_succ : ∀ k, y k - x k ≠ 0 → x (k + 1) = y k + lam k • (y k - x k)

/-- Specification of an iterate sequence $(x^k, y^k, w^k, \xi^k, \varepsilon_k, \nu_k,
\bar{\lambda}_k, \lambda_k)_{k \in \mathbb{N}}$ generated by the Inexact nonmonotone Boosted
Difference of Convex Algorithm (**InmBDCA**, Algorithm 2). -/
structure InmBDCAIterates (g h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ ρ θ β : ℝ) (x y w ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (ε ν lamBar lam : ℕ → ℝ) : Prop where
  /-- Positivity of the strong convexity modulus $\sigma > 0$. -/
  sigma_pos : 0 < σ
  /-- Positivity of the Armijo descent coefficient $\rho > 0$. -/
  rho_pos : 0 < ρ
  /-- Nonnegativity of the relative inexactness parameter $\theta \geq 0$. -/
  theta_nonneg : 0 ≤ θ
  /-- Upper bound $\theta < \sigma / 2$ ensuring sufficient descent. -/
  theta_lt : θ < σ / 2
  /-- Positivity of the backtracking factor $\beta > 0$. -/
  beta_pos : 0 < β
  /-- Upper bound $\beta < 1$ on the backtracking factor. -/
  beta_lt_one : β < 1
  /-- Nonnegativity of the $\varepsilon$-subdifferential tolerances $(\varepsilon_k)$. -/
  eps_nonneg : ∀ k, 0 ≤ ε k
  /-- Nonnegativity of the nonmonotonicity sequence $(\nu_k)$. -/
  nu_nonneg : ∀ k, 0 ≤ ν k
  /-- Nonnegativity of the initial trial stepsizes $(\bar{\lambda}_k)$. -/
  lamBar_nonneg : ∀ k, 0 ≤ lamBar k
  /-- Step 2 approximate subgradient selection $w^k \in \partial_{\varepsilon_k} h(x^k)$. -/
  w_mem : ∀ k, w k ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (h z : EReal)) (ε k) (x k)
  /-- Step 2 subgradient inclusion $\xi^k \in \partial g(y^k)$ (`\eqref{2inexactnmBDCA}`). -/
  xi_mem : ∀ k, ξ k ∈ Optimization.hilbertSubdiff g (y k)
  /-- Step 2 relative error tolerance $\|w^k - \xi^k\| \leq \theta \|y^k - x^k\|$
  (`\eqref{3inexactnmBDCA}`). -/
  inexact_tol : ∀ k, ‖w k - ξ k‖ ≤ θ * ‖y k - x k‖
  /-- Step 3 backtracking exponent: $\lambda_k = \beta^j \bar{\lambda}_k$ for some
  $j \in \mathbb{N}$ whenever $d^k = y^k - x^k \neq 0$. -/
  backtrack : ∀ k, y k - x k ≠ 0 → ∃ j : ℕ, lam k = β ^ j * lamBar k
  /-- Step 3 nonmonotone Armijo acceptance inequality whenever $d^k \neq 0$. -/
  armijo : ∀ k, y k - x k ≠ 0 →
    dcObj g h (y k + lam k • (y k - x k)) ≤
      dcObj g h (y k) - ρ * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 + ν k
  /-- Step 4 iterate update $x^{k+1} = y^k + \lambda_k d^k$ whenever $d^k \neq 0$. -/
  step_succ : ∀ k, y k - x k ≠ 0 → x (k + 1) = y k + lam k • (y k - x k)

/-- **Exact recovery of Algorithm 1 (`nmBDCA`) from Algorithm 2 (`InmBDCA`)** (Section 4 remark):
when $\theta = 0$ and $\varepsilon_k = 0$ for all $k \in \mathbb{N}$, every `InmBDCAIterates`
sequence solves the exact subproblems `\eqref{subproblemnmBDCA}` of `NmBDCAIterates`. -/
theorem InmBDCAIterates.toNmBDCAIterates {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (halg : InmBDCAIterates g h σ ρ 0 β x y w ξ ε ν lamBar lam)
    (hε_zero : ∀ k, ε k = 0) :
    NmBDCAIterates g h σ ρ β x y w ν lamBar lam where
  sigma_pos := halg.sigma_pos
  rho_pos := halg.rho_pos
  beta_pos := halg.beta_pos
  beta_lt_one := halg.beta_lt_one
  nu_nonneg := halg.nu_nonneg
  lamBar_nonneg := halg.lamBar_nonneg
  w_mem k := by
    have hw := halg.w_mem k
    rw [hε_zero k, TauCeti.epsSubdifferential_zero] at hw
    simpa only [Optimization.hilbertSubdiff_def] using hw
  y_min k := by
    have htol := halg.inexact_tol k
    rw [zero_mul] at htol
    have hwx : w k = ξ k := sub_eq_zero.mp (norm_le_zero_iff.mp htol)
    exact isMinOn_subproblem_iff_mem_hilbertSubdiff.mpr (hwx ▸ halg.xi_mem k)
  backtrack := halg.backtrack
  armijo := halg.armijo
  step_succ := halg.step_succ

/-- Every exact `NmBDCAIterates` sequence is an `InmBDCAIterates` sequence with $\theta = 0$,
$\varepsilon_k = 0$, and $\xi^k = w^k$ (Section 4 remark). -/
theorem NmBDCAIterates.toInmBDCAIterates {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ β : ℝ} {x y w : ℕ → EuclideanSpace ℝ (Fin n)} {ν lamBar lam : ℕ → ℝ}
    (halg : NmBDCAIterates g h σ ρ β x y w ν lamBar lam) :
    InmBDCAIterates g h σ ρ 0 β x y w w (fun _ ↦ 0) ν lamBar lam where
  sigma_pos := halg.sigma_pos
  rho_pos := halg.rho_pos
  theta_nonneg := le_rfl
  theta_lt := by have := halg.sigma_pos; positivity
  beta_pos := halg.beta_pos
  beta_lt_one := halg.beta_lt_one
  eps_nonneg _ := le_rfl
  nu_nonneg := halg.nu_nonneg
  lamBar_nonneg := halg.lamBar_nonneg
  w_mem k := by
    rw [TauCeti.epsSubdifferential_zero]
    simpa only [Optimization.hilbertSubdiff_def] using halg.w_mem k
  xi_mem k := isMinOn_subproblem_iff_mem_hilbertSubdiff.mp (halg.y_min k)
  inexact_tol _ := by simp
  backtrack := halg.backtrack
  armijo := halg.armijo
  step_succ := halg.step_succ

/-- **Solvability of the InmBDCA subproblem** (Section 4): for any $\sigma$-strongly convex
(possibly nondifferentiable) function $g : \mathbb{R}^n \to \mathbb{R}$ with $\sigma > 0$,
$x, w \in \mathbb{R}^n$, and $\theta \geq 0$, the exact subproblem
$\min_{z \in \mathbb{R}^n} \{g(z) - \langle w, z - x \rangle\}$ admits a unique solution $y$
satisfying $w \in \partial g(y)$, so $(y, w)$ solves
`\eqref{2inexactnmBDCA}`–`\eqref{3inexactnmBDCA}`. -/
theorem inmBDCA_subproblem_solvable {g : EuclideanSpace ℝ (Fin n) → ℝ} {σ θ : ℝ}
    (hσ : 0 < σ) (hg : StrongConvexOn univ σ g) (hθ : 0 ≤ θ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    ∃ y ξ : EuclideanSpace ℝ (Fin n),
      ξ ∈ Optimization.hilbertSubdiff g y ∧ ‖w - ξ‖ ≤ θ * ‖y - x‖ := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ g z - ⟪w, z - x⟫_ℝ
  have hψsc : StrongConvexOn univ σ ψ := by
    rw [strongConvexOn_iff_convex]
    have hgeq := strongConvexOn_iff_convex.mp hg
    have haff : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin n) ↦ -⟪w, z - x⟫_ℝ) := by
      let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
        -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w).toLinearMap
      have hconvL : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin n) ↦ L z + ⟪w, x⟫_ℝ) :=
        (L.convexOn convex_univ).add (convexOn_const ⟪w, x⟫_ℝ convex_univ)
      convert hconvL using 1
      ext z
      simp only [L, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.toDual_apply_apply, inner_sub_right]
      ring
    convert hgeq.add haff using 1
    ext z
    dsimp only [ψ, Pi.add_apply]
    ring
  obtain ⟨y, ⟨_, hymin⟩, _⟩ :=
    existsUnique_minOn_of_strongConvexOn hσ hψsc univ_nonempty isClosed_univ convex_univ
  refine ⟨y, w, isMinOn_subproblem_iff_mem_hilbertSubdiff.mp hymin, ?_⟩
  rw [sub_self, norm_zero]
  positivity

/-- **Inexact subproblem value bound** (`\eqref{1inexactnmBDCA}`):
if $g$ is $\sigma$-strongly convex with $\sigma > 0$, $\theta < \sigma / 2$,
$\xi \in \partial g(y)$, and $\|w - \xi\| \leq \theta \|y - x\|$, then
$g(x) \geq g(y) - \langle w, y - x \rangle$. -/
theorem inexact_subproblem_g_bound {g : EuclideanSpace ℝ (Fin n) → ℝ} {σ θ : ℝ}
    (hσ : 0 < σ) (hθ_lt : θ < σ / 2) (hg : StrongConvexOn univ σ g)
    {x y w ξ : EuclideanSpace ℝ (Fin n)} (hxi : ξ ∈ Optimization.hilbertSubdiff g y)
    (htol : ‖w - ξ‖ ≤ θ * ‖y - x‖) :
    g y - ⟪w, y - x⟫_ℝ ≤ g x := by
  have hgconv : ConvexOn ℝ univ g := hg.convexOn (fun _ ↦ by positivity)
  have hquad := strongConvexOn_quad_le hgconv hg y x ξ hxi
  have hcs : ⟪ξ - w, y - x⟫_ℝ ≤ ‖ξ - w‖ * ‖y - x‖ := real_inner_le_norm _ _
  have htol' : ‖ξ - w‖ ≤ θ * ‖y - x‖ := by
    rw [norm_sub_rev]; exact htol
  have hneg : ⟪ξ, x - y⟫_ℝ = -⟪ξ, y - x⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hsplit : ⟪ξ - w, y - x⟫_ℝ = ⟪ξ, y - x⟫_ℝ - ⟪w, y - x⟫_ℝ := inner_sub_left _ _ _
  have hdiff_inner : ⟪ξ, y - x⟫_ℝ - ⟪w, y - x⟫_ℝ ≤ θ * ‖y - x‖ ^ 2 := by
    rw [← hsplit]
    nlinarith [hcs, htol', norm_nonneg (y - x)]
  have hnorm_sq : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
  have hθ_sq : θ * ‖y - x‖ ^ 2 ≤ σ / 2 * ‖y - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hθ_lt.le (sq_nonneg _)
  rw [hneg, hnorm_sq] at hquad
  linarith

/-- **Continuity-based small-step acceptance for the nonmonotone linesearch**
(Section 4): when $\phi = g - h$ is continuous and $\nu > 0$,
$\lim_{\lambda \to 0^+} (\phi(y + \lambda (y - x)) - \phi(y) + \rho \lambda^2 \|y - x\|^2 - \nu) =
-\nu < 0$, so the Armijo inequality holds for all sufficiently small $\lambda > 0$. -/
theorem eventually_linesearch_ineq_of_continuous {g h : EuclideanSpace ℝ (Fin n) → ℝ} {ρ ν : ℝ}
    (hgcont : Continuous g) (hhcont : Continuous h)
    (x y : EuclideanSpace ℝ (Fin n)) (hν : 0 < ν) :
    ∀ᶠ lamVal : ℝ in 𝓝[>] 0,
      dcObj g h (y + lamVal • (y - x)) ≤
        dcObj g h y - ρ * lamVal ^ 2 * ‖y - x‖ ^ 2 + ν := by
  have hcont_phi : Continuous (dcObj g h) := hgcont.sub hhcont
  let ψ : ℝ → ℝ := fun lamVal ↦
    dcObj g h (y + lamVal • (y - x)) - dcObj g h y +
      ρ * lamVal ^ 2 * ‖y - x‖ ^ 2 - ν
  have hψ_cont : Continuous ψ := by
    dsimp only [ψ]
    fun_prop
  have hψ0 : ψ 0 = -ν := by simp [ψ]
  have hlim : Tendsto ψ (𝓝[>] 0) (𝓝 (-ν)) := by
    rw [← hψ0]
    exact hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (gt_mem_nhds (neg_lt_zero.mpr hν))] with lamVal hlt
  dsimp only [ψ] at hlt
  linarith

/-- **Well-definedness of the linesearch — positivity of $\hat{\tau}$**
(Theorem `\label{pr:wdef}`): when $g$ is $\sigma$-strongly convex with $\sigma > 0$,
$\varepsilon \geq 0$, $\xi \in \partial g(y)$, $d = y - x \neq 0$, and $\nu > 0$,
$\hat{\tau} := \nu / (g(y + d) + g(x) - 2 g(y) + \varepsilon) > 0$. -/
theorem hatTau_pos {g : EuclideanSpace ℝ (Fin n) → ℝ} {σ ε ν : ℝ}
    (hσ : 0 < σ) (hg : StrongConvexOn univ σ g) (hε : 0 ≤ ε)
    {x y ξ : EuclideanSpace ℝ (Fin n)} (hxi : ξ ∈ Optimization.hilbertSubdiff g y)
    (hd : y - x ≠ 0) (hν : 0 < ν) :
    0 < ν / (g (y + (y - x)) + g x - 2 * g y + ε) := by
  have hgconv : ConvexOn ℝ univ g := hg.convexOn (fun _ ↦ by positivity)
  have h1 := strongConvexOn_quad_le hgconv hg y (y + (y - x)) ξ hxi
  have h2 := strongConvexOn_quad_le hgconv hg y x ξ hxi
  rw [add_sub_cancel_left] at h1
  have hneg : ⟪ξ, x - y⟫_ℝ = -⟪ξ, y - x⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hnorm_sq : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm_pos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hden_pos : 0 < g (y + (y - x)) + g x - 2 * g y + ε := by
    nlinarith
  exact div_pos hν hden_pos

/-- **Well-definedness of the linesearch — interval bound** (Theorem `\label{pr:wdef}`):
under the single-step Steps 1–2 hypotheses, for all $\lambda \in (0, \tau]$ with
$\tau = \min\{1, \hat{\tau}, \sigma / \rho\}$,
$\phi(y + \lambda d) \leq \phi(y) - \rho \lambda^2 \|d\|^2 + \nu$. -/
theorem linesearch_ineq_on_Ioc {g h : EuclideanSpace ℝ (Fin n) → ℝ} {σ ρ θ ε ν : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (hθ_lt : θ < σ / 2) (hε : 0 ≤ ε)
    (hg : StrongConvexOn univ σ g) (hh : StrongConvexOn univ σ h)
    {x y w ξ : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (h z : EReal)) ε x)
    (hxi : ξ ∈ Optimization.hilbertSubdiff g y) (htol : ‖w - ξ‖ ≤ θ * ‖y - x‖)
    (hd : y - x ≠ 0) (hν : 0 < ν) {lamVal : ℝ}
    (hlam : lamVal ∈ Ioc 0 (min 1 (min
      (ν / (g (y + (y - x)) + g x - 2 * g y + ε)) (σ / ρ)))) :
    dcObj g h (y + lamVal • (y - x)) ≤
      dcObj g h y - ρ * lamVal ^ 2 * ‖y - x‖ ^ 2 + ν := by
  set d := y - x
  have hlam_pos : 0 < lamVal := hlam.1
  have hlam_le_one : lamVal ≤ 1 := le_trans hlam.2 (min_le_left _ _)
  have hlam_le_hat : lamVal ≤ ν / (g (y + d) + g x - 2 * g y + ε) :=
    le_trans hlam.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hlam_le_sr : lamVal ≤ σ / ρ :=
    le_trans hlam.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hhconv : ConvexOn ℝ univ h := hh.convexOn (fun _ ↦ by positivity)
  obtain ⟨⟨v, hv⟩, _, _⟩ := hilbertSubdiff_nonempty_convex_compact hhconv y
  have hh_quad := strongConvexOn_quad_le hhconv hh y (y + lamVal • d) v hv
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hlam_pos, mul_pow] at hh_quad
  have hh_xk := strongConvexOn_quad_le hhconv hh y x v hv
  have hxk_vec : x - y = -d := by simp [d]
  rw [hxk_vec, inner_neg_right, norm_neg] at hh_xk
  have hh_w := mem_epsSubdifferential_inner_coe_iff.mp hw y
  have hvd : ⟪w, d⟫_ℝ + σ / 2 * ‖d‖ ^ 2 - ε ≤ ⟪v, d⟫_ℝ := by
    dsimp only [d] at hh_w ⊢
    linarith
  have hg_inexact := inexact_subproblem_g_bound hσ hθ_lt hg hxi htol
  have hh_est : -(h (y + lamVal • d) - h y) ≤
      lamVal * (g x - g y + ε) - σ / 2 * lamVal * (1 + lamVal) * ‖d‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvd hlam_pos.le
    dsimp only [d] at hg_inexact ⊢
    nlinarith [sq_nonneg ‖d‖]
  have hg_sc := hg.2 (mem_univ (y + d)) (mem_univ y)
    hlam_pos.le (sub_nonneg.mpr hlam_le_one) (add_sub_cancel lamVal 1)
  have hpt : lamVal • (y + d) + (1 - lamVal) • y = y + lamVal • d := by
    rw [smul_add, sub_smul, one_smul]; abel
  rw [hpt, smul_eq_mul, smul_eq_mul, add_sub_cancel_left] at hg_sc
  dsimp only at hg_sc
  have hg_est : g (y + lamVal • d) - g y ≤
      lamVal * (g (y + d) - g y) - σ / 2 * lamVal * (1 - lamVal) * ‖d‖ ^ 2 := by
    linarith
  have hphi_est : dcObj g h (y + lamVal • d) - dcObj g h y ≤
      lamVal * (g (y + d) + g x - 2 * g y + ε) - σ * lamVal * ‖d‖ ^ 2 := by
    simp only [dcObj_apply]
    linarith
  have hden_pos : 0 < g (y + d) + g x - 2 * g y + ε := by
    have hpos := hatTau_pos hσ hg hε hxi hd hν
    exact (div_pos_iff_of_pos_left hν).mp hpos
  have hterm1 : lamVal * (g (y + d) + g x - 2 * g y + ε) ≤ ν :=
    (le_div_iff₀ hden_pos).mp hlam_le_hat
  have hterm2 : -σ * lamVal * ‖d‖ ^ 2 ≤ -ρ * lamVal ^ 2 * ‖d‖ ^ 2 := by
    have h1 : lamVal * ρ ≤ σ := (le_div_iff₀ hρ).mp hlam_le_sr
    have hmul : lamVal * ρ * (lamVal * ‖d‖ ^ 2) ≤ σ * (lamVal * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [show ρ * lamVal ^ 2 * ‖d‖ ^ 2 = lamVal * ρ * (lamVal * ‖d‖ ^ 2) by ring,
      show σ * lamVal * ‖d‖ ^ 2 = σ * (lamVal * ‖d‖ ^ 2) by ring]
  linarith

/-- **Existence of an admissible backtracking step** (Theorem `\label{pr:wdef}`):
under the single-step Steps 1–2 hypotheses, for any $\bar{\lambda} \geq 0$, $\nu > 0$, and
$\beta \in (0, 1)$, there exists $j \in \mathbb{N}$ such that $\lambda = \beta^j \bar{\lambda}$
satisfies the nonmonotone Armijo condition. -/
theorem exists_backtracking_step {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β ε ν lamBar : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hθ_lt : θ < σ / 2)
    (hβ_pos : 0 < β) (hβ_lt : β < 1) (hε : 0 ≤ ε)
    (hg : StrongConvexOn univ σ g) (hh : StrongConvexOn univ σ h)
    {x y w ξ : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (h z : EReal)) ε x)
    (hxi : ξ ∈ Optimization.hilbertSubdiff g y) (htol : ‖w - ξ‖ ≤ θ * ‖y - x‖)
    (hd : y - x ≠ 0) (hν : 0 < ν) (hlamBar : 0 ≤ lamBar) :
    ∃ j : ℕ, dcObj g h (y + (β ^ j * lamBar) • (y - x)) ≤
      dcObj g h y - ρ * (β ^ j * lamBar) ^ 2 * ‖y - x‖ ^ 2 + ν := by
  rcases eq_or_lt_of_le hlamBar with hzero | hpos
  · refine ⟨0, ?_⟩
    rw [← hzero]
    simp only [mul_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    linarith
  · let τ : ℝ := min 1 (min
      (ν / (g (y + (y - x)) + g x - 2 * g y + ε)) (σ / ρ))
    have hhat := hatTau_pos hσ hg hε hxi hd hν
    have hsr : 0 < σ / ρ := div_pos hσ hρ
    have hτpos : 0 < τ := lt_min zero_lt_one (lt_min hhat hsr)
    have htend : Tendsto (fun j : ℕ ↦ β ^ j * lamBar) atTop (𝓝 0) := by
      have hpow : Tendsto (fun j : ℕ ↦ β ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt
      simpa using hpow.mul_const lamBar
    obtain ⟨j, hj⟩ := ((Metric.tendsto_nhds.mp htend) τ hτpos).exists
    have hstep_pos : 0 < β ^ j * lamBar := mul_pos (pow_pos hβ_pos j) hpos
    have hstep_le : β ^ j * lamBar ≤ τ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hstep_pos] at hj
      exact hj.le
    exact ⟨j, linesearch_ineq_on_Ioc hσ hρ hθ_lt hε hg hh hw hxi htol hd hν ⟨hstep_pos, hstep_le⟩⟩

/-- **Finite termination of the backtracking `While` loop at a minimal exponent**
(Theorem `\label{pr:wdef}`): under the single-step Steps 1–2 hypotheses, there exists a smallest
$j \in \mathbb{N}$ such that $\lambda = \beta^j \bar{\lambda}$ satisfies the nonmonotone Armijo
condition while every earlier trial $i < j$ violates it. -/
theorem exists_minimal_backtracking_step {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β ε ν lamBar : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hθ_lt : θ < σ / 2)
    (hβ_pos : 0 < β) (hβ_lt : β < 1) (hε : 0 ≤ ε)
    (hg : StrongConvexOn univ σ g) (hh : StrongConvexOn univ σ h)
    {x y w ξ : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (h z : EReal)) ε x)
    (hxi : ξ ∈ Optimization.hilbertSubdiff g y) (htol : ‖w - ξ‖ ≤ θ * ‖y - x‖)
    (hd : y - x ≠ 0) (hν : 0 < ν) (hlamBar : 0 ≤ lamBar) :
    ∃ j : ℕ,
      (∀ i < j, dcObj g h y - ρ * (β ^ i * lamBar) ^ 2 * ‖y - x‖ ^ 2 + ν <
        dcObj g h (y + (β ^ i * lamBar) • (y - x))) ∧
      dcObj g h (y + (β ^ j * lamBar) • (y - x)) ≤
        dcObj g h y - ρ * (β ^ j * lamBar) ^ 2 * ‖y - x‖ ^ 2 + ν := by
  classical
  have hex := exists_backtracking_step hσ hρ hθ_lt hβ_pos hβ_lt hε hg hh hw hxi htol hd hν hlamBar
  exact ⟨Nat.find hex, fun i hi ↦ not_le.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

namespace InmBDCAIterates

variable {g h : EuclideanSpace ℝ (Fin n) → ℝ} {σ ρ θ β : ℝ}
  {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}

/-- **Descent lemma — part 1** (Proposition `\label{descent}`): if $d^k = y^k - x^k = 0$, then
$x^k$ is an $\varepsilon_k$-critical point of $\phi = g - h$. -/
theorem isEpsCritical_of_dir_eq_zero (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    {k : ℕ} (hdk : y k - x k = 0) :
    IsEpsCritical g h (ε k) (x k) := by
  rcases halg with ⟨_, _, _, _, _, _, heps, _, _, hw, hxi, htol, _, _, _⟩
  have hyx : y k = x k := sub_eq_zero.mp hdk
  have hwx : w k = ξ k := by
    have hnorm := htol k
    rw [hdk, norm_zero, mul_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  refine ⟨w k, ?_, hw k⟩
  rw [hwx, ← hyx]
  exact TauCeti.subdifferential_subset_epsSubdifferential (innerₗ _) (heps k) (hxi k)

/-- **Descent lemma — part 2** (Proposition `\label{descent}`): for all $k \in \mathbb{N}$,
$\phi(y^k) \leq \phi(x^k) - (\sigma / 2 - \theta) \|d^k\|^2 + \varepsilon_k$. -/
theorem dcObj_y_le (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) (k : ℕ) :
    dcObj g h (y k) ≤ dcObj g h (x k) - (σ / 2 - θ) * ‖y k - x k‖ ^ 2 + ε k := by
  have hσ := halg.sigma_pos
  have hgconv : ConvexOn ℝ univ g := hg.convexOn (fun _ ↦ by positivity)
  have hquad := strongConvexOn_quad_le hgconv hg (y k) (x k) (ξ k) (halg.xi_mem k)
  have hhsub := mem_epsSubdifferential_inner_coe_iff.mp (halg.w_mem k) (y k)
  have hcs : ⟪ξ k - w k, y k - x k⟫_ℝ ≤ ‖ξ k - w k‖ * ‖y k - x k‖ :=
    real_inner_le_norm _ _
  have htol : ‖ξ k - w k‖ ≤ θ * ‖y k - x k‖ := by
    rw [norm_sub_rev]; exact halg.inexact_tol k
  have hneg : ⟪ξ k, x k - y k⟫_ℝ = -⟪ξ k, y k - x k⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hsplit : ⟪ξ k - w k, y k - x k⟫_ℝ =
      ⟪ξ k, y k - x k⟫_ℝ - ⟪w k, y k - x k⟫_ℝ := inner_sub_left _ _ _
  have hdiff_inner :
      ⟪ξ k, y k - x k⟫_ℝ - ⟪w k, y k - x k⟫_ℝ ≤ θ * ‖y k - x k‖ ^ 2 := by
    rw [← hsplit]
    nlinarith [hcs, htol, norm_nonneg (y k - x k)]
  have hnorm_sq : ‖x k - y k‖ ^ 2 = ‖y k - x k‖ ^ 2 := by rw [norm_sub_rev]
  rw [hneg, hnorm_sq] at hquad
  simp only [dcObj_apply]
  linarith

/-- **Main one-step descent estimate — part 1** (Proposition `\label{descent1}`):
when $d^k \neq 0$,
$\phi(x^{k+1}) \leq \phi(x^k) - (\sigma / 2 - \theta + \rho \lambda_k^2) \|d^k\|^2 +
\nu_k + \varepsilon_k$. -/
theorem dcObj_succ_le (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) {k : ℕ} (hdk : y k - x k ≠ 0) :
    dcObj g h (x (k + 1)) ≤
      dcObj g h (x k) - (σ / 2 - θ + ρ * (lam k) ^ 2) * ‖y k - x k‖ ^ 2 + ν k + ε k := by
  have hy := halg.dcObj_y_le hg k
  have harm := halg.armijo k hdk
  rw [← halg.step_succ k hdk] at harm
  linarith

/-- **Main one-step descent estimate — part 2** (Proposition `\label{descent1}`,
`\eqref{ineqdescent1}`): when $d^k \neq 0$,
$(\sigma / 2 - \theta) \|d^k\|^2 \leq \phi(x^k) - \phi(x^{k+1}) + \nu_k + \varepsilon_k$. -/
theorem step_sq_le_dcObj_sub (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) {k : ℕ} (hdk : y k - x k ≠ 0) :
    (σ / 2 - θ) * ‖y k - x k‖ ^ 2 ≤
      dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k := by
  have hsucc := halg.dcObj_succ_le hg hdk
  have hnonneg : 0 ≤ ρ * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 := by
    have hρ := halg.rho_pos.le
    positivity
  linarith

end InmBDCAIterates

end FiniteDimAlg

end Papers.arxiv_2412_05697
