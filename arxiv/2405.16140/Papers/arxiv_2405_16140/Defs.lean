module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin,
   Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh, "Higher Degree Inexact Model for
   Optimization problems", arXiv:2405.16140, https://arxiv.org/abs/2405.16140. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities

import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Higher-Degree Inexact Models and Oracles: Core Definitions and Reductions

Formalizes the foundational problem classes, higher-degree inexact $(\delta, L, q)$-models and
oracles, Young-inequality reductions to zero-degree $(\widehat{\delta}, \widehat{L})$-models, and
proximal model optimality lemmas for `arXiv:2405.16140v3` under standard Lean axioms.

## Main declarations

- **Smoothness and strong convexity (`IsSmoothOn`, `HasLipschitzGradOn`)**:
  domain-restricted quadratic upper smoothness, Lipschitz gradient continuity, and bridges to
  `TauCeti.HasLipschitzGrad`, `Optimization.HasHolderGradOn`, and `StrongConvexOn`.
- **Higher-degree inexact models for minimization (`IsInexactModelAt`, `IsInexactModelOn`,
  `IsConvexInexactModelAt`, `IsConvexInexactModelOn`, `IsInexactOracleAt`,
  `IsConvexInexactOracleOn`)**: non-convex and convex $(\delta, L, q)$-models of degree
  $q \in [0, 2)$, linear-oracle specialization, and zero-degree specialization.
- **Young-inequality parameter reduction (`reducedLip`, `reducedDelta`, `young_rpow_norm_le`,
  `IsInexactModelAt.to_zero_deg`, `IsConvexInexactModelAt.to_zero_deg`)**: sharp weighted AM-GM
  upper bound $\delta \|x - y\|^q \le \frac{q\rho}{2}\|x - y\|^2 + \widehat{\delta}$ reducing any
  $(\delta, L, q)$-model to a $(\widehat{\delta}, \widehat{L}, 0)$-model.
- **Proximal model subproblem API (`proxModelObj`, `strongConvexOn_proxModelObj`,
  `existsUnique_proxModel_min`, `proxModel_three_point_le`)**: existence, uniqueness, and
  three-point strong-convexity inequality for constrained proximal model minimization steps.

## Source correspondence

Formalizes Sections 2 and 3 (Definitions and Remarks) of
`main_arxiv.tex` (`arXiv:2405.16140v3`):

- `\label{sect_basics}`, `\label{smoothness_cond}`, `\label{smoothness_cond2}`,
  `\label{eq:str_cvx}`: `IsSmoothOn`, `HasLipschitzGradOn`, `IsSmoothOn.of_hasLipschitzGrad`,
  `IsSmoothOn.of_hasLipschitzGradOn`, `strongConvexOn_first_order_ge`.
- `\label{def_neq_inex_model_non_convex}`, `\label{ineq_inex_model_1}`: `IsInexactModelAt`,
  `IsInexactModelOn`.
- `\label{def_neq_inex_model_convex}`, `\label{ineq_inex_model_convex}`:
  `IsConvexInexactModelAt`, `IsConvexInexactModelOn`.
- `\label{remark_yassine_special}`: `IsInexactOracleAt`, `IsConvexInexactOracleOn`,
  `isInexactOracleAt_iff_isInexactModelAt`, `isConvexInexactOracleOn_iff_isConvexInexactModelOn`.
- `\label{rem_ordin_model}`, `\label{eq_1242}`, `\label{spesial_case_model}`,
  `\label{parameters_spec}`: `reducedLip`, `reducedDelta`, `young_rpow_norm_le`,
  `IsInexactModelAt.to_zero_deg`, `IsConvexInexactModelAt.to_zero_deg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16140

open Set Filter Topology BigOperators
open scoped InnerProductSpace

/-! ### 1. Section 2: Problem statement, smoothness, and strong convexity -/

section Fundamentals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted $L$-smoothness upper bound on $Q \subseteq E$ with gradient field $g$:
$L > 0$ and $f(x) \le f(y) + \langle g(y), x - y \rangle + \frac{L}{2}\|x - y\|^2$ for all
$x, y \in Q$. -/
def IsSmoothOn (Q : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 < L ∧ ∀ x ∈ Q, ∀ y ∈ Q, f x ≤ f y + ⟪g y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2

theorem isSmoothOn_def (Q : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) :
    IsSmoothOn Q L f g =
      (0 < L ∧ ∀ x ∈ Q, ∀ y ∈ Q, f x ≤ f y + ⟪g y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem isSmoothOn_iff {Q : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} :
    IsSmoothOn Q L f g ↔
      0 < L ∧ ∀ x ∈ Q, ∀ y ∈ Q, f x ≤ f y + ⟪g y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Domain-restricted $L$-Lipschitz gradient continuity on $Q \subseteq E$: $L > 0$, $f$ has
Fréchet derivative $\langle g(x), \cdot \rangle$ at every $x \in Q$, and
$\|g(x) - g(y)\| \le L \|x - y\|$ for all $x, y \in Q$. -/
def HasLipschitzGradOn (Q : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 < L ∧ (∀ x ∈ Q, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ L * ‖x - y‖

theorem hasLipschitzGradOn_def (Q : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) :
    HasLipschitzGradOn Q L f g =
      (0 < L ∧ (∀ x ∈ Q, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ L * ‖x - y‖) := by
  rfl

@[simp, grind =]
theorem hasLipschitzGradOn_iff {Q : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasLipschitzGradOn Q L f g ↔
      0 < L ∧ (∀ x ∈ Q, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  rfl

/-- Global `TauCeti.HasLipschitzGrad L f g` with $L > 0$ implies `HasLipschitzGradOn Q L f g` on
any subset $Q$. -/
theorem HasLipschitzGradOn.of_hasLipschitzGrad {Q : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (h : TauCeti.HasLipschitzGrad L f g) :
    HasLipschitzGradOn Q L f g :=
  ⟨hL, fun x _ ↦ h.hasFDerivAt x, fun x _ y _ ↦ h.lipschitz x y⟩

/-- Global `TauCeti.HasLipschitzGrad L f g` with $L > 0$ implies the quadratic upper bound
`IsSmoothOn Q L f g` on any subset $Q$. -/
theorem IsSmoothOn.of_hasLipschitzGrad {Q : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (h : TauCeti.HasLipschitzGrad L f g) :
    IsSmoothOn Q L f g :=
  ⟨hL, fun x _ y _ ↦ h.apply_le_add_inner_add_div_norm_sq y x⟩

/-- `HasLipschitzGradOn Q L f g` implies the `(ν = 1, L)`-Hölder gradient condition
`Optimization.HasHolderGradOn 1 L f g Q`. -/
theorem HasLipschitzGradOn.hasHolderGradOn {Q : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGradOn Q L f g) :
    Optimization.HasHolderGradOn 1 L f g Q := by
  rw [Optimization.hasHolderGradOn_iff]
  refine ⟨zero_le_one, le_rfl, h.1.le, h.2.1, fun x hx y hy ↦ ?_⟩
  have hxy := h.2.2 y hy x hx
  rwa [Real.rpow_one]

/-- On a convex set $Q$, $L$-Lipschitz gradient continuity implies the quadratic upper smoothness
inequality $f(x) \le f(y) + \langle g(y), x - y \rangle + \frac{L}{2}\|x - y\|^2$. -/
theorem IsSmoothOn.of_hasLipschitzGradOn {Q : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (hQ : Convex ℝ Q) (h : HasLipschitzGradOn Q L f g) :
    IsSmoothOn Q L f g := by
  refine ⟨h.1, fun x hx y hy ↦ ?_⟩
  have hcurv := (h.hasHolderGradOn.hasHolderCurvatureOn hQ).2.2.2.2 y hy x hx
  rw [norm_sub_rev] at hcurv
  have hexp : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast] at hcurv
  linarith

/-- First-order supporting inequality for a convex function with a Fréchet derivative within $Q$:
if $f$ is convex on $Q$ and has within-set Fréchet derivative $f'$ at $y \in Q$, then
$f(y) + f'(x - y) \le f(x)$ for all $x \in Q$. -/
theorem convexOn_apply_add_fderivWithin_le {Q : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {y x : E}
    (hf : ConvexOn ℝ Q f) (hy : y ∈ Q) (hx : x ∈ Q) (hd : HasFDerivWithinAt f f' Q y) :
    f y + f' (x - y) ≤ f x := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := ε / ‖x - y‖
  have hc : 0 < c := div_pos hε hnorm_pos
  have h_ev : ∀ᶠ z in 𝓝 y, z ∈ Q → ‖f z - f y - f' (z - y)‖ ≤ c * ‖z - y‖ :=
    Filter.eventually_inf_principal.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp hd) hc)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp h_ev
  set t : ℝ := min (1 / 2) (δ / (2 * ‖x - y‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_δ : t ≤ δ / (2 * ‖x - y‖) := min_le_right _ _
  have h1t_nn : 0 ≤ 1 - t := by linarith
  set z : E := (1 - t) • y + t • x
  have hz_mem : z ∈ Q := hf.1 hy hx h1t_nn ht_pos.le (by ring)
  have hz_sub : z - y = t • (x - y) := by dsimp only [z]; module
  have hdist : dist z y < δ := by
    rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul := mul_le_mul_of_nonneg_right ht_le_δ hnorm_pos.le
    have hsimp : δ / (2 * ‖x - y‖) * ‖x - y‖ = δ / 2 := by field_simp [hnorm_pos.ne']
    linarith
  have hlo := hδ (Metric.mem_ball.mpr hdist) hz_mem
  rw [hz_sub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs]
    at hlo
  have hce : c * (t * ‖x - y‖) = t * ε := by simp only [c]; field_simp [hnorm_pos.ne']
  rw [hce] at hlo
  have hlow : -(t * ε) ≤ f z - f y - t * f' (x - y) := (abs_le.mp hlo).1
  have hconv := hf.2 hy hx h1t_nn ht_pos.le (by ring)
  simp only [smul_eq_mul] at hconv
  change f z ≤ (1 - t) * f y + t * f x at hconv
  have hmul_le : t * (f y + f' (x - y)) ≤ t * (f x + ε) := by linarith
  exact le_of_mul_le_mul_left hmul_le ht_pos

/-- First-order characterization of $\mu$-strong convexity on a convex set $Q$: if `StrongConvexOn`
holds for $f$ on $Q$ and $f$ has derivative $\langle g(y), \cdot \rangle$ within $Q$ at $y \in Q$,
then $f(x) \ge f(y) + \langle g(y), x - y \rangle + \frac{\mu}{2}\|x - y\|^2$ for all $x \in Q$. -/
theorem strongConvexOn_first_order_ge {Q : Set E} {μ : ℝ} {f : E → ℝ} {y gy : E}
    (hf : StrongConvexOn Q μ f) (hy : y ∈ Q) (hd : HasFDerivWithinAt f (innerSL ℝ gy) Q y)
    {x : E} (hx : x ∈ Q) :
    f y + ⟪gy, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  have hconv : ConvexOn ℝ Q (fun z ↦ f z - μ / 2 * ‖z - y‖ ^ 2) := by
    rw [strongConvexOn_iff_convex] at hf
    refine ⟨hf.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hsc := hf.2 hu hv ha hb hab
    dsimp only at hsc ⊢
    have hnorm : ‖a • u + b • v - y‖ ^ 2 =
        ‖a • u + b • v‖ ^ 2 - 2 * ⟪a • u + b • v, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real _ _
    have hu_n : ‖u - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real _ _
    have hv_n : ‖v - y‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real _ _
    have hin : ⟪a • u + b • v, y⟫_ℝ = a * ⟪u, y⟫_ℝ + b * ⟪v, y⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
    have h1 : (a + b) * (μ / 2 * ‖y‖ ^ 2) = μ / 2 * ‖y‖ ^ 2 := by rw [hab, one_mul]
    simp only [smul_eq_mul] at hsc ⊢
    rw [hnorm, hu_n, hv_n, hin]
    linarith
  have hnorm_deriv : HasFDerivWithinAt (fun z ↦ μ / 2 * ‖z - y‖ ^ 2) (0 : E →L[ℝ] ℝ) Q y := by
    have h1 := (TauCeti.hasFDerivAt_norm_sq_sub y y).const_mul (μ / 2)
    simpa using h1.hasFDerivWithinAt
  have hsub := convexOn_apply_add_fderivWithin_le hconv hy hx (hd.sub hnorm_deriv)
  have happly : ((innerSL ℝ gy - 0 : E →L[ℝ] ℝ) (x - y)) = ⟪gy, x - y⟫_ℝ := by simp
  rw [happly] at hsub
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at hsub
  linarith

end Fundamentals

/-! ### 2. Section 3: Inexact $(\delta, L, q)$-models, oracles, and Young reduction -/

section InexactModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-convex $(\delta, L, q)$-model $(f_y, \psi_y)$ of $f$ at a point $y \in Q$:
$\delta \ge 0$, $L > 0$, $q \in [0, 2)$, $\psi_y$ is convex on $Q$ with $\psi_y(y) = 0$, and
$f(x) - (f_y + \psi_y(x)) \le \frac{L}{2}\|x - y\|^2 + \delta \|x - y\|^q$ for all $x \in Q$. -/
def IsInexactModelAt (Q : Set E) (δ L q : ℝ) (f : E → ℝ) (fy : ℝ) (ψy : E → ℝ) (y : E) : Prop :=
  0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ y ∈ Q ∧ ConvexOn ℝ Q ψy ∧ ψy y = 0 ∧
    ∀ x ∈ Q, f x - (fy + ψy x) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

theorem isInexactModelAt_def (Q : Set E) (δ L q : ℝ) (f : E → ℝ) (fy : ℝ) (ψy : E → ℝ) (y : E) :
    IsInexactModelAt Q δ L q f fy ψy y =
      (0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ y ∈ Q ∧ ConvexOn ℝ Q ψy ∧ ψy y = 0 ∧
        ∀ x ∈ Q, f x - (fy + ψy x) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := by
  rfl

@[simp, grind =]
theorem isInexactModelAt_iff {Q : Set E} {δ L q : ℝ} {f : E → ℝ} {fy : ℝ} {ψy : E → ℝ} {y : E} :
    IsInexactModelAt Q δ L q f fy ψy y ↔
      0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ y ∈ Q ∧ ConvexOn ℝ Q ψy ∧ ψy y = 0 ∧
        ∀ x ∈ Q, f x - (fy + ψy x) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := by
  rfl

/-- Global non-convex $(\delta, L, q)$-model $(f_{\mathrm{model}}, \psi)$ of $f$ across all points
$y \in Q$. -/
def IsInexactModelOn (Q : Set E) (δ L q : ℝ) (f fModel : E → ℝ) (ψ : E → E → ℝ) : Prop :=
  0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
    ∀ y ∈ Q, IsInexactModelAt Q δ L q f (fModel y) (fun x ↦ ψ x y) y

theorem isInexactModelOn_def (Q : Set E) (δ L q : ℝ) (f fModel : E → ℝ) (ψ : E → E → ℝ) :
    IsInexactModelOn Q δ L q f fModel ψ =
      (0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, IsInexactModelAt Q δ L q f (fModel y) (fun x ↦ ψ x y) y) := by
  rfl

@[simp, grind =]
theorem isInexactModelOn_iff {Q : Set E} {δ L q : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ} :
    IsInexactModelOn Q δ L q f fModel ψ ↔
      0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, IsInexactModelAt Q δ L q f (fModel y) (fun x ↦ ψ x y) y := by
  rfl

/-- Convex $(\delta, L, q)$-model $(f_y, \psi_y)$ of a convex function $f$ at $y \in Q$:
satisfies `IsInexactModelAt`, `ConvexOn ℝ Q f`, and the lower bound
$0 \le f(x) - (f_y + \psi_y(x))$ for all $x \in Q$. -/
def IsConvexInexactModelAt (Q : Set E) (δ L q : ℝ) (f : E → ℝ) (fy : ℝ) (ψy : E → ℝ) (y : E) :
    Prop :=
  ConvexOn ℝ Q f ∧ IsInexactModelAt Q δ L q f fy ψy y ∧ ∀ x ∈ Q, 0 ≤ f x - (fy + ψy x)

theorem isConvexInexactModelAt_def (Q : Set E) (δ L q : ℝ) (f : E → ℝ) (fy : ℝ) (ψy : E → ℝ)
    (y : E) :
    IsConvexInexactModelAt Q δ L q f fy ψy y =
      (ConvexOn ℝ Q f ∧ IsInexactModelAt Q δ L q f fy ψy y ∧
        ∀ x ∈ Q, 0 ≤ f x - (fy + ψy x)) := by
  rfl

@[simp, grind =]
theorem isConvexInexactModelAt_iff {Q : Set E} {δ L q : ℝ} {f : E → ℝ} {fy : ℝ} {ψy : E → ℝ}
    {y : E} :
    IsConvexInexactModelAt Q δ L q f fy ψy y ↔
      ConvexOn ℝ Q f ∧ IsInexactModelAt Q δ L q f fy ψy y ∧
        ∀ x ∈ Q, 0 ≤ f x - (fy + ψy x) := by
  rfl

/-- Global convex $(\delta, L, q)$-model $(f_{\mathrm{model}}, \psi)$ of a convex function $f$ on
$Q$. -/
def IsConvexInexactModelOn (Q : Set E) (δ L q : ℝ) (f fModel : E → ℝ) (ψ : E → E → ℝ) : Prop :=
  ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
    ∀ y ∈ Q, IsConvexInexactModelAt Q δ L q f (fModel y) (fun x ↦ ψ x y) y

theorem isConvexInexactModelOn_def (Q : Set E) (δ L q : ℝ) (f fModel : E → ℝ) (ψ : E → E → ℝ) :
    IsConvexInexactModelOn Q δ L q f fModel ψ =
      (ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, IsConvexInexactModelAt Q δ L q f (fModel y) (fun x ↦ ψ x y) y) := by
  rfl

@[simp, grind =]
theorem isConvexInexactModelOn_iff {Q : Set E} {δ L q : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ} :
    IsConvexInexactModelOn Q δ L q f fModel ψ ↔
      ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, IsConvexInexactModelAt Q δ L q f (fModel y) (fun x ↦ ψ x y) y := by
  rfl

/-- Every convex $(\delta, L, q)$-model on $Q$ is in particular a $(\delta, L, q)$-model on $Q$. -/
theorem IsConvexInexactModelOn.isInexactModelOn {Q : Set E} {δ L q : ℝ} {f fModel : E → ℝ}
    {ψ : E → E → ℝ} (h : IsConvexInexactModelOn Q δ L q f fModel ψ) :
    IsInexactModelOn Q δ L q f fModel ψ :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun y hy ↦ (h.2.2.2.2 y hy).2.1⟩

/-- For any convex $(\delta, L, q)$-model at $y \in Q$, $f_y \le f(y)$ always holds. -/
theorem IsConvexInexactModelAt.fy_le {Q : Set E} {δ L q : ℝ} {f : E → ℝ} {fy : ℝ} {ψy : E → ℝ}
    {y : E} (h : IsConvexInexactModelAt Q δ L q f fy ψy y) :
    fy ≤ f y := by
  rw [isConvexInexactModelAt_iff] at h
  rcases h with ⟨_, hmod, hlo⟩
  rw [isInexactModelAt_iff] at hmod
  have h1 := hlo y hmod.2.2.2.1
  rw [hmod.2.2.2.2.2.1, add_zero] at h1
  linarith

/-- When $q > 0$, a convex $(\delta, L, q)$-model at $y \in Q$ necessarily has exact base value
$f_y = f(y)$. -/
theorem IsConvexInexactModelAt.fy_eq_of_pos {Q : Set E} {δ L q : ℝ} {f : E → ℝ} {fy : ℝ}
    {ψy : E → ℝ} {y : E} (h : IsConvexInexactModelAt Q δ L q f fy ψy y) (hq : 0 < q) :
    fy = f y := by
  have hle := h.fy_le
  rw [isConvexInexactModelAt_iff] at h
  rcases h with ⟨_, hmod, _⟩
  rw [isInexactModelAt_iff] at hmod
  have hhi := hmod.2.2.2.2.2.2 y hmod.2.2.2.1
  rw [hmod.2.2.2.2.2.1, add_zero, sub_self, norm_zero, Real.zero_rpow hq.ne'] at hhi
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hhi
  linarith

/-- For every $q \in [0, 2)$ and $R \ge 0$, $f(y) - f_y \le \delta (\sqrt{2} R)^q$ holds at $y$:
for $q > 0$ the LHS is $0$, while for $q = 0$ the RHS is $\delta$. -/
theorem IsConvexInexactModelAt.sub_fy_le_rpow {Q : Set E} {δ L q : ℝ} {f : E → ℝ} {fy : ℝ}
    {ψy : E → ℝ} {y : E} (h : IsConvexInexactModelAt Q δ L q f fy ψy y) {R : ℝ} (hR : 0 ≤ R) :
    f y - fy ≤ δ * (Real.sqrt 2 * R) ^ q := by
  have hmod := (isConvexInexactModelAt_iff.mp h).2.1
  rw [isInexactModelAt_iff] at hmod
  rcases eq_or_lt_of_le hmod.2.2.1.1 with rfl | hq_pos
  · have hhi := hmod.2.2.2.2.2.2 y hmod.2.2.2.1
    rw [hmod.2.2.2.2.2.1] at hhi
    rw [add_zero, sub_self, norm_zero, Real.rpow_zero] at hhi
    rw [Real.rpow_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
      mul_one] at hhi ⊢
    exact hhi
  · rw [h.fy_eq_of_pos hq_pos, sub_self]
    have hδ : 0 ≤ δ := hmod.1
    positivity

/-- First-order $(\delta, L)$-oracle of degree $q \in [0, 2)$ at $y \in Q$ (non-convex):
$f(x) - (f_y + \langle g_y, x - y \rangle) \le \frac{L}{2}\|x - y\|^2 + \delta \|x - y\|^q$ for all
$x \in Q$. -/
def IsInexactOracleAt (Q : Set E) (δ L q : ℝ) (f : E → ℝ) (fy : ℝ) (gy y : E) : Prop :=
  0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ y ∈ Q ∧
    ∀ x ∈ Q, f x - (fy + ⟪gy, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

theorem isInexactOracleAt_def (Q : Set E) (δ L q : ℝ) (f : E → ℝ) (fy : ℝ) (gy y : E) :
    IsInexactOracleAt Q δ L q f fy gy y =
      (0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ y ∈ Q ∧
        ∀ x ∈ Q, f x - (fy + ⟪gy, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := by
  rfl

@[simp, grind =]
theorem isInexactOracleAt_iff {Q : Set E} {δ L q : ℝ} {f : E → ℝ} {fy : ℝ} {gy y : E} :
    IsInexactOracleAt Q δ L q f fy gy y ↔
      0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ y ∈ Q ∧
        ∀ x ∈ Q, f x - (fy + ⟪gy, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := by
  rfl

/-- Global convex first-order $(\delta, L)$-oracle $(f_{\mathrm{model}}, g)$ of degree $q$ on
$Q$. -/
def IsConvexInexactOracleOn (Q : Set E) (δ L q : ℝ) (f fModel : E → ℝ) (g : E → E) : Prop :=
  ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
    ∀ y ∈ Q, (∀ x ∈ Q, 0 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
      ∀ x ∈ Q, f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

theorem isConvexInexactOracleOn_def (Q : Set E) (δ L q : ℝ) (f fModel : E → ℝ) (g : E → E) :
    IsConvexInexactOracleOn Q δ L q f fModel g =
      (ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, (∀ x ∈ Q, 0 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
          ∀ x ∈ Q,
            f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := by
  rfl

@[simp, grind =]
theorem isConvexInexactOracleOn_iff {Q : Set E} {δ L q : ℝ} {f fModel : E → ℝ} {g : E → E} :
    IsConvexInexactOracleOn Q δ L q f fModel g ↔
      ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ q ∈ Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, (∀ x ∈ Q, 0 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
          ∀ x ∈ Q,
            f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := by
  rfl

/-- Affine inner-product map $x \mapsto \langle v, x - y \rangle$ is convex on any convex set
$Q$. -/
theorem convexOn_inner_sub {Q : Set E} (hQ : Convex ℝ Q) (v y : E) :
    ConvexOn ℝ Q (fun x ↦ ⟪v, x - y⟫_ℝ) := by
  refine ⟨hQ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
  have hy : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc a • x₁ + b • x₂ - y
        = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only
  rw [hy, inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]

/-- Linear-model specialization: on a convex set $Q$, $(f_y, g_y)$ is a first-order
$(\delta, L)$-oracle of degree $q$ at $y$ iff $(f_y, x \mapsto \langle g_y, x - y \rangle)$ is a
$(\delta, L, q)$-model at $y$. -/
theorem isInexactOracleAt_iff_isInexactModelAt {Q : Set E} (hQ : Convex ℝ Q) {δ L q : ℝ}
    {f : E → ℝ} {fy : ℝ} {gy y : E} :
    IsInexactOracleAt Q δ L q f fy gy y ↔
      IsInexactModelAt Q δ L q f fy (fun x ↦ ⟪gy, x - y⟫_ℝ) y := by
  simp only [isInexactOracleAt_iff, isInexactModelAt_iff, convexOn_inner_sub hQ gy y, sub_self,
    inner_zero_right, true_and]

/-- Global linear-model specialization for convex functions: $(f_{\mathrm{model}}, g)$ is a convex
first-order $(\delta, L)$-oracle of degree $q$ on $Q$ iff
$(f_{\mathrm{model}}, (x, y) \mapsto \langle g(y), x - y \rangle)$ is a convex $(\delta, L, q)$
model on $Q$. -/
theorem isConvexInexactOracleOn_iff_isConvexInexactModelOn {Q : Set E} {δ L q : ℝ}
    {f fModel : E → ℝ} {g : E → E} :
    IsConvexInexactOracleOn Q δ L q f fModel g ↔
      IsConvexInexactModelOn Q δ L q f fModel (fun x y ↦ ⟪g y, x - y⟫_ℝ) := by
  simp only [isConvexInexactOracleOn_iff, isConvexInexactModelOn_iff, isConvexInexactModelAt_iff,
    isInexactModelAt_iff]
  constructor
  · rintro ⟨hf, hδ, hL, hq, hor⟩
    refine ⟨hf, hδ, hL, hq, fun y hy ↦ ?_⟩
    exact ⟨hf, ⟨hδ, hL, hq, hy, convexOn_inner_sub hf.1 (g y) y, by simp, (hor y hy).2⟩,
      (hor y hy).1⟩
  · rintro ⟨hf, hδ, hL, hq, hm⟩
    exact ⟨hf, hδ, hL, hq, fun y hy ↦ ⟨(hm y hy).2.2, (hm y hy).2.1.2.2.2.2.2.2⟩⟩

end InexactModels

section YoungReduction

/-- Reduced Lipschitz parameter $\widehat{L} = L + q \rho$ from the Young-inequality reduction of a
$(\delta, L, q)$-model to a $(\widehat{\delta}, \widehat{L}, 0)$-model. -/
def reducedLip (L q ρ : ℝ) : ℝ := L + q * ρ

theorem reducedLip_def (L q ρ : ℝ) : reducedLip L q ρ = L + q * ρ := by rfl

@[simp, grind =]
theorem reducedLip_apply (L q ρ : ℝ) : reducedLip L q ρ = L + q * ρ := by rfl

/-- Reduced additive tolerance
$\widehat{\delta} = (2 - q) \delta^{2 / (2 - q)} / (2 \rho^{q / (2 - q)})$ from the Young
reduction of a $(\delta, L, q)$-model to a $(\widehat{\delta}, \widehat{L}, 0)$-model. -/
def reducedDelta (δ q ρ : ℝ) : ℝ :=
  (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))

theorem reducedDelta_def (δ q ρ : ℝ) :
    reducedDelta δ q ρ = (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  rfl

@[simp, grind =]
theorem reducedDelta_apply (δ q ρ : ℝ) :
    reducedDelta δ q ρ = (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  rfl

/-- Positivity of `reducedLip L q ρ` when $L > 0$, $q \ge 0$, and $\rho > 0$. -/
theorem reducedLip_pos {L q ρ : ℝ} (hL : 0 < L) (hq : 0 ≤ q) (hρ : 0 < ρ) :
    0 < reducedLip L q ρ := by
  rw [reducedLip_def]
  have : 0 ≤ q * ρ := mul_nonneg hq hρ.le
  linarith

/-- Nonnegativity of `reducedDelta δ q ρ` when $\delta \ge 0$, $q \in [0, 2)$, and $\rho > 0$. -/
theorem reducedDelta_nonneg {δ q ρ : ℝ} (hδ : 0 ≤ δ) (hq : q ∈ Ico (0 : ℝ) 2) (hρ : 0 < ρ) :
    0 ≤ reducedDelta δ q ρ := by
  rw [reducedDelta_def]
  have h2q : 0 < 2 - q := sub_pos.mpr hq.2
  positivity

/-- Scalar Young inequality
$\delta t^q \le \frac{q \rho t^2}{2} + \widehat{\delta}(\delta, q, \rho)$ for all $\delta \ge 0$,
$\rho > 0$, $q \in [0, 2)$, and $t \ge 0$. -/
theorem young_rpow_le {δ ρ q t : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hq : q ∈ Ico (0 : ℝ) 2)
    (ht : 0 ≤ t) :
    δ * t ^ q ≤ q * ρ * t ^ 2 / 2 + reducedDelta δ q ρ := by
  rw [reducedDelta_def]
  have h2q : 0 < 2 - q := sub_pos.mpr hq.2
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · simp only [Real.rpow_zero, mul_one, zero_mul, zero_div, zero_add, sub_zero, div_self
      (two_ne_zero' ℝ), Real.rpow_one]
    linarith
  · have hw1 : 0 ≤ q / 2 := by positivity
    have hw2 : 0 ≤ (2 - q) / 2 := by positivity
    have hwsum : q / 2 + (2 - q) / 2 = 1 := by ring
    set a : ℝ := ρ * t ^ 2
    set b : ℝ := δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q))
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hwsum
    have hprod : a ^ (q / 2) * b ^ ((2 - q) / 2) = δ * t ^ q := by
      have ht2 : (t ^ 2) ^ (q / 2) = t ^ q := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]
        congr 1; push_cast; ring
      have ha_pow : a ^ (q / 2) = ρ ^ (q / 2) * t ^ q := by
        rw [Real.mul_rpow hρ.le (sq_nonneg t), ht2]
      have hb_pow : b ^ ((2 - q) / 2) = δ / ρ ^ (q / 2) := by
        rw [Real.div_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hρ.le _),
          ← Real.rpow_mul hδ, ← Real.rpow_mul hρ.le]
        have he1 : 2 / (2 - q) * ((2 - q) / 2) = 1 := by field_simp [h2q.ne']
        have he2 : q / (2 - q) * ((2 - q) / 2) = q / 2 := by field_simp [h2q.ne']
        rw [he1, he2, Real.rpow_one]
      rw [ha_pow, hb_pow]
      have hρ_ne : ρ ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
      field_simp [hρ_ne]
    rw [hprod] at hgm
    have hrhs : q / 2 * a + (2 - q) / 2 * b =
        q * ρ * t ^ 2 / 2 + (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
      simp only [a, b]; ring
    linarith

/-- Norm form of the Young reduction inequality:
$\delta \|x - y\|^q \le \frac{q \rho \|x - y\|^2}{2} + \widehat{\delta}(\delta, q, \rho)$ for all
$x, y \in E$, $\delta \ge 0$, $\rho > 0$, and $q \in [0, 2)$. -/
theorem young_rpow_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {δ ρ q : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hq : q ∈ Ico (0 : ℝ) 2) (x y : E) :
    δ * ‖x - y‖ ^ q ≤ q * ρ * ‖x - y‖ ^ 2 / 2 + reducedDelta δ q ρ :=
  young_rpow_le hδ hρ hq (norm_nonneg (x - y))

/-- Every non-convex $(\delta, L, q)$-model at $y \in Q$ is a zero-degree
$(\widehat{\delta}, \widehat{L}, 0)$-model at $y$ for any $\rho > 0$. -/
theorem IsInexactModelAt.to_zero_deg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {δ L q ρ : ℝ} {f : E → ℝ} {fy : ℝ} {ψy : E → ℝ} {y : E}
    (h : IsInexactModelAt Q δ L q f fy ψy y) (hρ : 0 < ρ) :
    IsInexactModelAt Q (reducedDelta δ q ρ) (reducedLip L q ρ) 0 f fy ψy y := by
  rw [isInexactModelAt_iff] at h ⊢
  rcases h with ⟨hδ, hL, hq, hy, hconv, hself, hub⟩
  refine ⟨reducedDelta_nonneg hδ hq hρ, reducedLip_pos hL hq.1 hρ,
    ⟨le_rfl, zero_lt_two⟩, hy, hconv, hself, fun x hx ↦ ?_⟩
  have h1 := hub x hx
  have h2 := young_rpow_norm_le hδ hρ hq x y
  rw [Real.rpow_zero, mul_one, reducedLip_def]
  linarith

/-- Every convex $(\delta, L, q)$-model at $y \in Q$ is a zero-degree convex
$(\widehat{\delta}, \widehat{L}, 0)$-model at $y$ for any $\rho > 0$. -/
theorem IsConvexInexactModelAt.to_zero_deg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Q : Set E} {δ L q ρ : ℝ} {f : E → ℝ} {fy : ℝ} {ψy : E → ℝ} {y : E}
    (h : IsConvexInexactModelAt Q δ L q f fy ψy y) (hρ : 0 < ρ) :
    IsConvexInexactModelAt Q (reducedDelta δ q ρ) (reducedLip L q ρ) 0 f fy ψy y := by
  rw [isConvexInexactModelAt_iff] at h ⊢
  exact ⟨h.1, h.2.1.to_zero_deg hρ, h.2.2⟩

/-- Global convex $(\delta, L, q)$-model reduction to degree $0$ on $Q$. -/
theorem IsConvexInexactModelOn.to_zero_deg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Q : Set E} {δ L q ρ : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (h : IsConvexInexactModelOn Q δ L q f fModel ψ) (hρ : 0 < ρ) :
    IsConvexInexactModelOn Q (reducedDelta δ q ρ) (reducedLip L q ρ) 0 f fModel ψ := by
  rw [isConvexInexactModelOn_iff] at h ⊢
  exact ⟨h.1, reducedDelta_nonneg h.2.1 h.2.2.2.1 hρ, reducedLip_pos h.2.2.1 h.2.2.2.1.1 hρ,
    ⟨le_rfl, zero_lt_two⟩, fun y hy ↦ (h.2.2.2.2 y hy).to_zero_deg hρ⟩

end YoungReduction

/-! ### 3. Shared proximal model subproblem API -/

section ProxModelDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Regularized proximal model objective $\Phi(x) = \psi_y(x) + \frac{M}{2}\|x - z\|^2$ minimized
in each step of the adaptive gradient, fast gradient, and Mirror-Prox methods. -/
def proxModelObj (ψy : E → ℝ) (M : ℝ) (z x : E) : ℝ :=
  ψy x + M / 2 * ‖x - z‖ ^ 2

theorem proxModelObj_def (ψy : E → ℝ) (M : ℝ) (z x : E) :
    proxModelObj ψy M z x = ψy x + M / 2 * ‖x - z‖ ^ 2 := by rfl

@[simp, grind =]
theorem proxModelObj_apply (ψy : E → ℝ) (M : ℝ) (z x : E) :
    proxModelObj ψy M z x = ψy x + M / 2 * ‖x - z‖ ^ 2 := by rfl

end ProxModelDef

section ProxModelSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic growth lower bound at a minimizer of a strongly convex function on $Q$:
if $f$ is $m$-strongly convex on $Q$ and $x \in Q$ minimizes $f$ over $Q$, then
$f(x) + \frac{m}{2}\|y - x\|^2 \le f(y)$ for all $y \in Q$. -/
theorem add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn {Q : Set E} {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Q m f) {x : E} (hx : x ∈ Q) (hmin : IsMinOn f Q x)
    {y : E} (hy : y ∈ Q) :
    f x + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hconv := strongConvexOn_iff_convex.mp hf
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := m / 2 * ‖y - x‖ ^ 2
  set t : ℝ := min (1 / 2) (ε / (|c| + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_ε : t ≤ ε / (|c| + 1) := min_le_right _ _
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have hmem : (1 - t) • x + t • y ∈ Q := hconv.1 hx hy h1t_nn ht_pos.le (by ring)
  have hfx_le : f x ≤ f ((1 - t) • x + t • y) := hmin hmem
  have hc := hconv.2 hx hy h1t_nn ht_pos.le (by ring)
  dsimp only at hc
  simp only [smul_eq_mul] at hc
  have hnorm_id : ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖y - x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1t_nn,
      Real.norm_of_nonneg ht_pos.le, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, norm_sub_rev y x, norm_sub_sq_real x y]
    ring
  rw [hnorm_id] at hc
  have halg :
      (1 - t) * (f x - m / 2 * ‖x‖ ^ 2) + t * (f y - m / 2 * ‖y‖ ^ 2) +
        m / 2 * ((1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖y - x‖ ^ 2) =
      f x + t * (f y - f x) - t * ((1 - t) * c) := by dsimp only [c]; ring
  have hstep : t * ((1 - t) * c) ≤ t * (f y - f x) := by linarith
  have h1 : (1 - t) * c ≤ f y - f x := le_of_mul_le_mul_left hstep ht_pos
  have h2 : t * c ≤ ε := by
    have h3 : t * (|c| + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp ht_le_ε
    have h4 : c ≤ |c| + 1 := by linarith [le_abs_self c]
    have h5 : t * c ≤ t * (|c| + 1) := mul_le_mul_of_nonneg_left h4 ht_pos.le
    linarith
  have hsplit : (1 - t) * c + t * c = c := by ring
  linarith

/-- Uniqueness of the minimizer of a strictly ($m > 0$) strongly convex function on $Q$. -/
theorem eq_of_isMinOn_strongConvexOn {Q : Set E} {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Q m f) (hm : 0 < m)
    {x : E} (hx : x ∈ Q) (hxmin : IsMinOn f Q x)
    {y : E} (hy : y ∈ Q) (hymin : IsMinOn f Q y) :
    x = y := by
  have h1 := add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn hf hx hxmin hy
  have h2 : f y ≤ f x := hymin hx
  have hsq : ‖y - x‖ ^ 2 ≤ 0 := by nlinarith
  have h0 : ‖y - x‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Strong convexity of `proxModelObj ψy M z` with modulus $M \ge 0$ whenever $\psi_y$ is convex
on $Q$. -/
theorem strongConvexOn_proxModelObj {Q : Set E} {ψy : E → ℝ} {M : ℝ} (hψ : ConvexOn ℝ Q ψy)
    (hM : 0 ≤ M) (z : E) :
    StrongConvexOn Q M (proxModelObj ψy M z) := by
  have _ := hM
  rw [strongConvexOn_iff_convex]
  refine ⟨hψ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hψ.2 hx hy ha hb hab
  simp only [proxModelObj_def, smul_eq_mul] at h1 ⊢
  have hab_n : ‖a • x + b • y - z‖ ^ 2 =
      ‖a • x + b • y‖ ^ 2 - 2 * ⟪a • x + b • y, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real _ _
  have hx_n : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real _ _
  have hy_n : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real _ _
  have hin : ⟪a • x + b • y, z⟫_ℝ = a * ⟪x, z⟫_ℝ + b * ⟪y, z⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  rw [hab_n, hx_n, hy_n, hin]
  have halg :
      M / 2 * (‖a • x + b • y‖ ^ 2 - 2 * (a * ⟪x, z⟫_ℝ + b * ⟪y, z⟫_ℝ) + ‖z‖ ^ 2) -
        M / 2 * ‖a • x + b • y‖ ^ 2 =
      a * (M / 2 * (‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2) - M / 2 * ‖x‖ ^ 2) +
        b * (M / 2 * (‖y‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2) - M / 2 * ‖y‖ ^ 2) +
        (1 - (a + b)) * (M / 2 * ‖z‖ ^ 2) := by ring
  rw [hab, sub_self, zero_mul, add_zero] at halg
  linarith

/-- Three-point strong-convexity optimality inequality for constrained proximal model minimization:
if $x^+ \in Q$ minimizes $x \mapsto \psi_y(x) + \frac{M}{2}\|x - z\|^2$ over $Q$ with $\psi_y$
convex on $Q$ and $M \ge 0$, then for every $u \in Q$,
$\psi_y(x^+) + \frac{M}{2}\|x^+ - z\|^2 + \frac{M}{2}\|u - x^+\|^2
  \le \psi_y(u) + \frac{M}{2}\|u - z\|^2$. -/
theorem proxModel_three_point_le {Q : Set E} {ψy : E → ℝ} {M : ℝ} (hψ : ConvexOn ℝ Q ψy)
    (hM : 0 ≤ M) {z xNext : E} (hxNext : xNext ∈ Q)
    (hmin : IsMinOn (proxModelObj ψy M z) Q xNext) {u : E} (hu : u ∈ Q) :
    ψy xNext + M / 2 * ‖xNext - z‖ ^ 2 + M / 2 * ‖u - xNext‖ ^ 2 ≤
      ψy u + M / 2 * ‖u - z‖ ^ 2 := by
  have hsc := strongConvexOn_proxModelObj hψ hM z
  have h := add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn hsc hxNext hmin hu
  simp only [proxModelObj_def] at h
  linarith

/-- Existence and uniqueness of the constrained proximal model minimizer on any nonempty compact
convex set $Q \subseteq E$ when $\psi_y$ is continuous and convex on $Q$ and $M > 0$. -/
theorem existsUnique_proxModel_min {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {ψy : E → ℝ} (hψ_conv : ConvexOn ℝ Q ψy) (hψ_cont : ContinuousOn ψy Q)
    {M : ℝ} (hM : 0 < M) (z : E) :
    ∃! xNext, xNext ∈ Q ∧ IsMinOn (proxModelObj ψy M z) Q xNext := by
  have hcont : ContinuousOn (proxModelObj ψy M z) Q := by
    unfold proxModelObj
    refine hψ_cont.add ?_
    exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  obtain ⟨xNext, hxNext_mem, hxNext_min⟩ := hQ_comp.exists_isMinOn hQ_ne hcont
  refine ⟨xNext, ⟨hxNext_mem, hxNext_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_strongConvexOn
    (strongConvexOn_proxModelObj hψ_conv hM.le z) hM hy_mem hy_min hxNext_mem hxNext_min

end ProxModelSubproblem

end Papers.arxiv_2405_16140
