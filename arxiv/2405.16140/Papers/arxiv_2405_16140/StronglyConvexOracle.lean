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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2405_16140.Defs
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Inexact Gradient Method with Higher-Degree Strongly Convex Oracle

Formalizes higher-degree $(\delta, L, \mu, q)$-models and oracles, the non-adaptive proximal
gradient trajectory for strongly convex objectives, its one-step contraction and recursive
telescoping analysis, and linear-rate convergence bounds for `arXiv:2405.16140v3` under standard
Lean axioms.

## Main declarations

- **Strongly convex models and oracles**: `IsStronglyConvexInexactModelAt`,
  `IsStronglyConvexInexactModelOn`, `IsStronglyConvexInexactOracleOn`,
  `isStronglyConvexInexactOracleOn_iff_model`, `IsStronglyConvexInexactOracleOn.to_zero_deg`,
  `isStronglyConvexInexactOracleOn_zero_iff`, `mu_le_L_of_exact`.
- **Proximal gradient trajectory and optimality**: `IsStronglyConvexGMTraj`,
  `existsUnique_isStronglyConvexGMTraj`, `stronglyConvexGM_first_order_opt`,
  `stronglyConvexGM_inner_step_le`.
- **Contraction and linear convergence**: `stronglyConvexGM_one_step`,
  `stronglyConvexGM_unroll_dist`, `stronglyConvexGM_unroll`, `geom_sum_contraction`,
  `exists_bestIterate_Icc`, `rate_strongly_lin_sharp`, `rate_strongly_lin`.
- **Counterexamples and witness**: `counterexample_rate_strongly_lin_index_typo`,
  `counterexample_rate_strongly_lin_mu_gt_L`, `stronglyConvexOracle_nondegenerate_witness`.

## Source correspondence

Formalizes Section 6 of `main_arxiv.tex` (`arXiv:2405.16140v3`):
`\label{def:inex_model_stronglyconvex}`, `\label{def_q_oracle_strongly}`,
`\label{alg_GM_strongly_convex}`, `\label{prob_alg_3}`, `\label{rate_strongly_lin}`, and
`\label{eq_erty}`.

## Formalization notes

1. In Theorem 6.4 (Eq. (6.4)), the recursive telescoping in Eq. (6.5) averages
   $f(x_1), \dots, f(x_k)$, so after $k \ge 1$ steps the best-iterate index range is
   $1 \le i \le k$ (or $0 \le i \le k$) rather than $0 \le i \le k - 1$ as printed in the
   statement (`counterexample_rate_strongly_lin_index_typo`).
2. Unrolling the contraction with nonnegative weights $(1 - \mu / L)^i$ requires $\mu \le L$,
   which holds automatically when $\delta = 0$ on a nontrivial convex set $Q$
   (`mu_le_L_of_exact`) and is made explicit when $\delta > 0$
   (`counterexample_rate_strongly_lin_mu_gt_L`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16140

open Set Filter Topology BigOperators
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Strongly convex higher-degree models and oracles -/

/-- Strongly convex $(\delta, L, \mu, q)$-model $(f_y, \psi_y)$ of degree $q \in [0, 2)$ for a
convex function $f$ at $y \in Q$ with lower curvature $\mu > 0$ and upper parameters
$(\delta, L)$. -/
def IsStronglyConvexInexactModelAt (Q : Set E) (δ L μ q : ℝ) (f : E → ℝ) (fy : ℝ) (ψy : E → ℝ)
    (y : E) : Prop :=
  ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧ y ∈ Q ∧
    ConvexOn ℝ Q ψy ∧ ψy y = 0 ∧
    (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fy + ψy x)) ∧
    ∀ x ∈ Q, f x - (fy + ψy x) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

theorem isStronglyConvexInexactModelAt_def (Q : Set E) (δ L μ q : ℝ) (f : E → ℝ) (fy : ℝ)
    (ψy : E → ℝ) (y : E) :
    IsStronglyConvexInexactModelAt Q δ L μ q f fy ψy y =
      (ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧ y ∈ Q ∧
        ConvexOn ℝ Q ψy ∧ ψy y = 0 ∧
        (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fy + ψy x)) ∧
        ∀ x ∈ Q, f x - (fy + ψy x) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := by rfl

@[simp, grind =]
theorem isStronglyConvexInexactModelAt_iff {Q : Set E} {δ L μ q : ℝ} {f : E → ℝ} {fy : ℝ}
    {ψy : E → ℝ} {y : E} :
    IsStronglyConvexInexactModelAt Q δ L μ q f fy ψy y ↔
      ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧ y ∈ Q ∧
        ConvexOn ℝ Q ψy ∧ ψy y = 0 ∧
        (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fy + ψy x)) ∧
        ∀ x ∈ Q, f x - (fy + ψy x) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := by rfl

/-- Global $(\delta, L, \mu, q)$-model $(f_{\mathrm{model}}, \psi)$ of $f$ on $Q$. -/
def IsStronglyConvexInexactModelOn (Q : Set E) (δ L μ q : ℝ) (f fModel : E → ℝ)
    (ψ : E → E → ℝ) : Prop :=
  ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
    ∀ y ∈ Q, IsStronglyConvexInexactModelAt Q δ L μ q f (fModel y) (fun x ↦ ψ x y) y

theorem isStronglyConvexInexactModelOn_def (Q : Set E) (δ L μ q : ℝ) (f fModel : E → ℝ)
    (ψ : E → E → ℝ) :
    IsStronglyConvexInexactModelOn Q δ L μ q f fModel ψ =
      (ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, IsStronglyConvexInexactModelAt Q δ L μ q f (fModel y) (fun x ↦ ψ x y) y) := by
  rfl

@[simp, grind =]
theorem isStronglyConvexInexactModelOn_iff {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ}
    {ψ : E → E → ℝ} :
    IsStronglyConvexInexactModelOn Q δ L μ q f fModel ψ ↔
      ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q, IsStronglyConvexInexactModelAt Q δ L μ q f (fModel y) (fun x ↦ ψ x y) y := by
  rfl

/-- First-order $(\delta, L, \mu, q)$-oracle $(f_{\mathrm{model}}, g)$ of degree $q \in [0, 2)$
for a convex function $f$ on $Q$. -/
def IsStronglyConvexInexactOracleOn (Q : Set E) (δ L μ q : ℝ) (f fModel : E → ℝ)
    (g : E → E) : Prop :=
  ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
    ∀ y ∈ Q,
      (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
      ∀ x ∈ Q, f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

theorem isStronglyConvexInexactOracleOn_def (Q : Set E) (δ L μ q : ℝ) (f fModel : E → ℝ)
    (g : E → E) :
    IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g =
      (ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q,
          (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
          ∀ x ∈ Q,
            f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := by
  rfl

@[simp, grind =]
theorem isStronglyConvexInexactOracleOn_iff {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ}
    {g : E → E} :
    IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g ↔
      ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
        ∀ y ∈ Q,
          (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
          ∀ x ∈ Q,
            f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := by
  rfl

/-- Equivalence between a $(\delta, L, \mu, q)$-oracle $(f_{\mathrm{model}}, g)$ and a
$(\delta, L, \mu, q)$-model with linear model $\psi(x, y) = \langle g(y), x - y \rangle$. -/
theorem isStronglyConvexInexactOracleOn_iff_model {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ}
    {g : E → E} :
    IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g ↔
      IsStronglyConvexInexactModelOn Q δ L μ q f fModel (fun x y ↦ ⟪g y, x - y⟫_ℝ) := by
  simp only [isStronglyConvexInexactOracleOn_iff, isStronglyConvexInexactModelOn_iff,
    isStronglyConvexInexactModelAt_iff]
  constructor
  · rintro ⟨hf, hδ, hL, hμ, hq, hor⟩
    exact ⟨hf, hδ, hL, hμ, hq, fun y hy ↦ ⟨hf, hδ, hL, hμ, hq, hy,
      convexOn_inner_sub hf.1 (g y) y, by simp, (hor y hy).1, (hor y hy).2⟩⟩
  · rintro ⟨hf, hδ, hL, hμ, hq, hm⟩
    exact ⟨hf, hδ, hL, hμ, hq, fun y hy ↦
      ⟨(hm y hy).2.2.2.2.2.2.2.2.1, (hm y hy).2.2.2.2.2.2.2.2.2⟩⟩

/-- Every $(\delta, L, \mu, q)$-oracle on $Q$ is a convex $(\delta, L)$-oracle of degree $q$. -/
theorem IsStronglyConvexInexactOracleOn.isConvexInexactOracleOn {Q : Set E} {δ L μ q : ℝ}
    {f fModel : E → ℝ} {g : E → E}
    (h : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) :
    IsConvexInexactOracleOn Q δ L q f fModel g := by
  rcases isStronglyConvexInexactOracleOn_iff.mp h with ⟨hf, hδ, hL, hμ, hq, hor⟩
  exact isConvexInexactOracleOn_iff.mpr ⟨hf, hδ, hL, hq, fun y hy ↦
    ⟨fun x hx ↦ (mul_nonneg (by positivity) (sq_nonneg _)).trans ((hor y hy).1 x hx),
      (hor y hy).2⟩⟩

/-- Young-inequality reduction: for $\rho > 0$, every $(\delta, L, \mu, q)$-oracle on $Q$ is a
zero-degree $(\widehat{\delta}, \widehat{L}, \mu, 0)$-oracle with `reducedDelta δ q ρ` and
`reducedLip L q ρ`. -/
theorem IsStronglyConvexInexactOracleOn.to_zero_deg {Q : Set E} {δ L μ q ρ : ℝ}
    {f fModel : E → ℝ} {g : E → E}
    (h : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) (hρ : 0 < ρ) :
    IsStronglyConvexInexactOracleOn Q (reducedDelta δ q ρ) (reducedLip L q ρ) μ 0 f fModel g := by
  rw [isStronglyConvexInexactOracleOn_iff] at h ⊢
  rcases h with ⟨hf, hδ, hL, hμ, hq, hor⟩
  refine ⟨hf, reducedDelta_nonneg hδ hq hρ, reducedLip_pos hL hq.1 hρ, hμ, ⟨le_rfl, zero_lt_two⟩,
    fun y hy ↦ ⟨(hor y hy).1, fun x hx ↦ ?_⟩⟩
  have h1 := (hor y hy).2 x hx
  have h2 := young_rpow_norm_le hδ hρ hq x y
  rw [Real.rpow_zero, mul_one, reducedLip_def]; linarith

/-- Specialization at $q = 0$: a $(\delta, L, \mu, 0)$-oracle coincides with an additive
$(\delta, L, \mu)$-oracle whose upper bound is $\frac{L}{2}\|x - y\|^2 + \delta$. -/
theorem isStronglyConvexInexactOracleOn_zero_iff {Q : Set E} {δ L μ : ℝ} {f fModel : E → ℝ}
    {g : E → E} :
    IsStronglyConvexInexactOracleOn Q δ L μ 0 f fModel g ↔
      ConvexOn ℝ Q f ∧ 0 ≤ δ ∧ 0 < L ∧ 0 < μ ∧
        ∀ y ∈ Q,
          (∀ x ∈ Q, μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fModel y + ⟪g y, x - y⟫_ℝ)) ∧
          ∀ x ∈ Q, f x - (fModel y + ⟪g y, x - y⟫_ℝ) ≤ L / 2 * ‖x - y‖ ^ 2 + δ := by
  rw [isStronglyConvexInexactOracleOn_iff]
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 2 := ⟨le_rfl, zero_lt_two⟩
  simp only [h0, true_and, Real.rpow_zero, mul_one]

/-- When $\delta = 0$ and $Q$ contains at least two distinct points, any
$(\delta, L, \mu, q)$-oracle on $Q$ automatically satisfies $\mu \le L$. -/
theorem mu_le_L_of_exact {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ} {g : E → E}
    (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) (hδ0 : δ = 0)
    (hne : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b) :
    μ ≤ L := by
  rw [isStronglyConvexInexactOracleOn_iff] at hor
  rcases hne with ⟨a, ha, b, hb, hab⟩
  have hlo := (hor.2.2.2.2.2 a ha).1 b hb
  have hhi := (hor.2.2.2.2.2 a ha).2 b hb
  rw [hδ0, zero_mul, add_zero] at hhi
  have hpos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hab.symm)
  linarith [le_of_mul_le_mul_right (hlo.trans hhi) hpos]

/-! ### 2. Proximal gradient trajectory and step optimality -/

/-- Trajectory predicate for the non-adaptive inexact gradient method on $Q$: $L > 0$,
$x_0 \in Q$, and each $x_{k + 1} \in Q$ minimizes
$x \mapsto \langle g(x_k), x - x_k \rangle + \frac{L}{2}\|x - x_k\|^2$ over $Q$. -/
def IsStronglyConvexGMTraj (Q : Set E) (L : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  0 < L ∧ x 0 ∈ Q ∧
    ∀ k : ℕ, x (k + 1) ∈ Q ∧
      IsMinOn (proxModelObj (fun z ↦ ⟪g (x k), z - x k⟫_ℝ) L (x k)) Q (x (k + 1))

theorem isStronglyConvexGMTraj_def (Q : Set E) (L : ℝ) (g : E → E) (x : ℕ → E) :
    IsStronglyConvexGMTraj Q L g x =
      (0 < L ∧ x 0 ∈ Q ∧
        ∀ k : ℕ, x (k + 1) ∈ Q ∧
          IsMinOn (proxModelObj (fun z ↦ ⟪g (x k), z - x k⟫_ℝ) L (x k)) Q (x (k + 1))) := by rfl

@[simp, grind =]
theorem isStronglyConvexGMTraj_iff {Q : Set E} {L : ℝ} {g : E → E} {x : ℕ → E} :
    IsStronglyConvexGMTraj Q L g x ↔
      0 < L ∧ x 0 ∈ Q ∧
        ∀ k : ℕ, x (k + 1) ∈ Q ∧
          IsMinOn (proxModelObj (fun z ↦ ⟪g (x k), z - x k⟫_ℝ) L (x k)) Q (x (k + 1)) := by rfl

/-- Every iterate $x_k$ of `IsStronglyConvexGMTraj Q L g x` belongs to $Q$. -/
theorem IsStronglyConvexGMTraj.mem_Q {Q : Set E} {L : ℝ} {g : E → E} {x : ℕ → E}
    (htraj : IsStronglyConvexGMTraj Q L g x) (k : ℕ) :
    x k ∈ Q := by
  rcases isStronglyConvexGMTraj_iff.mp htraj with ⟨_, hx0, hstep⟩
  cases k with
  | zero => exact hx0
  | succ n => exact (hstep n).1

/-- On any nonempty compact convex set $Q \subseteq E$ with $L > 0$ and $x_0 \in Q$, there exists
a unique sequence $x : \mathbb{N} \to E$ with $x_0$ as initial iterate satisfying
`IsStronglyConvexGMTraj Q L g x`. -/
theorem existsUnique_isStronglyConvexGMTraj {Q : Set E} (hQ_conv : Convex ℝ Q)
    (hQ_comp : IsCompact Q) {L : ℝ} (hL : 0 < L) (g : E → E) {x0 : E} (hx0 : x0 ∈ Q) :
    ∃! x : ℕ → E, x 0 = x0 ∧ IsStronglyConvexGMTraj Q L g x := by
  have hstep : ∀ z : E,
      ∃! w, w ∈ Q ∧ IsMinOn (proxModelObj (fun w ↦ ⟪g z, w - z⟫_ℝ) L z) Q w := fun z ↦
    existsUnique_proxModel_min ⟨x0, hx0⟩ hQ_comp (convexOn_inner_sub hQ_conv (g z) z)
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn hL z
  let nextPt : E → E := fun z ↦ Classical.choose (hstep z).exists
  have hnext : ∀ z : E,
      nextPt z ∈ Q ∧ IsMinOn (proxModelObj (fun w ↦ ⟪g z, w - z⟫_ℝ) L z) Q (nextPt z) :=
    fun z ↦ Classical.choose_spec (hstep z).exists
  let x : ℕ → E := Nat.rec x0 (fun _ z ↦ nextPt z)
  refine ⟨x, ⟨rfl, isStronglyConvexGMTraj_iff.mpr ⟨hL, hx0, fun k ↦ hnext (x k)⟩⟩,
    fun y ⟨hy0, hytraj⟩ ↦ ?_⟩
  rw [isStronglyConvexGMTraj_iff] at hytraj
  funext k
  induction k with
  | zero => exact hy0
  | succ k ih =>
    have hyk := hytraj.2.2 k
    rw [ih] at hyk
    exact (hstep (x k)).unique hyk (hnext (x k))

/-- First-order variational optimality condition for each proximal gradient step on a convex set
$Q$: $\langle g(x_k) + L (x_{k + 1} - x_k), u - x_{k + 1} \rangle \ge 0$ for all $u \in Q$. -/
theorem stronglyConvexGM_first_order_opt {Q : Set E} (hQ : Convex ℝ Q) {L : ℝ} {g : E → E}
    {x : ℕ → E} (htraj : IsStronglyConvexGMTraj Q L g x) (k : ℕ) {u : E} (hu : u ∈ Q) :
    0 ≤ ⟪g (x k) + L • (x (k + 1) - x k), u - x (k + 1)⟫_ℝ := by
  rcases isStronglyConvexGMTraj_iff.mp htraj with ⟨hL, _, hstep⟩
  have h3 := proxModel_three_point_le (convexOn_inner_sub hQ (g (x k)) (x k)) hL.le
    (hstep k).1 (hstep k).2 hu
  have hnorm : ‖u - x k‖ ^ 2 =
      ‖u - x (k + 1)‖ ^ 2 + 2 * ⟪x (k + 1) - x k, u - x (k + 1)⟫_ℝ + ‖x (k + 1) - x k‖ ^ 2 := by
    rw [show u - x k = (u - x (k + 1)) + (x (k + 1) - x k) by abel, norm_add_sq_real,
      real_inner_comm]
  have hg : ⟪g (x k), u - x k⟫_ℝ - ⟪g (x k), x (k + 1) - x k⟫_ℝ = ⟪g (x k), u - x (k + 1)⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [hnorm] at h3; linarith

/-- Consequence of first-order optimality for the step inner product: for every $u \in Q$,
$\langle x_{k + 1} - x_k, x_{k + 1} - u \rangle \le
\frac{1}{L}\langle g(x_k), u - x_{k + 1} \rangle$. -/
theorem stronglyConvexGM_inner_step_le {Q : Set E} (hQ : Convex ℝ Q) {L : ℝ} {g : E → E}
    {x : ℕ → E} (htraj : IsStronglyConvexGMTraj Q L g x) (k : ℕ) {u : E} (hu : u ∈ Q) :
    ⟪x (k + 1) - x k, x (k + 1) - u⟫_ℝ ≤ 1 / L * ⟪g (x k), u - x (k + 1)⟫_ℝ := by
  have hL : 0 < L := (isStronglyConvexGMTraj_iff.mp htraj).1
  have hopt := stronglyConvexGM_first_order_opt hQ htraj k hu
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hopt
  have hneg : ⟪x (k + 1) - x k, u - x (k + 1)⟫_ℝ = -⟪x (k + 1) - x k, x (k + 1) - u⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hneg] at hopt
  have hmul : L * ⟪x (k + 1) - x k, x (k + 1) - u⟫_ℝ ≤ ⟪g (x k), u - x (k + 1)⟫_ℝ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / L)
  have hcancel : 1 / L * (L * ⟪x (k + 1) - x k, x (k + 1) - u⟫_ℝ) =
      ⟪x (k + 1) - x k, x (k + 1) - u⟫_ℝ := by field_simp [hL.ne']
  linarith

/-! ### 3. One-step contraction, recursive unrolling, and linear convergence -/

/-- One-step squared-distance contraction for the inexact gradient method with a
$(\delta, L, \mu, q)$-oracle and exact cancellation of $f_{\mathrm{model}}(x_k)$. -/
theorem stronglyConvexGM_one_step {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ} {g : E → E}
    {x : ℕ → E} (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g)
    (htraj : IsStronglyConvexGMTraj Q L g x) {xStar : E} (hxStar : xStar ∈ Q) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 - μ / L) * ‖x k - xStar‖ ^ 2 + 2 / L * (f xStar - f (x (k + 1))) +
        2 * δ / L * ‖x (k + 1) - x k‖ ^ q := by
  rcases isStronglyConvexInexactOracleOn_iff.mp hor with ⟨hf, _, hL, _, _, hbounds⟩
  have hstep_in := stronglyConvexGM_inner_step_le hf.1 htraj k hxStar
  have hrk : ‖x (k + 1) - xStar‖ ^ 2 =
      ‖x k - xStar‖ ^ 2 + 2 * ⟪x (k + 1) - x k, x (k + 1) - xStar⟫_ℝ - ‖x (k + 1) - x k‖ ^ 2 := by
    have hns := norm_sub_sq_real (x (k + 1) - xStar) (x (k + 1) - x k)
    have hsub : (x (k + 1) - xStar) - (x (k + 1) - x k) = x k - xStar := by abel
    rw [hsub, real_inner_comm] at hns; linarith
  have hgsplit : ⟪g (x k), xStar - x (k + 1)⟫_ℝ =
      ⟪g (x k), xStar - x k⟫_ℝ - ⟪g (x k), x (k + 1) - x k⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hlo := (hbounds (x k) (htraj.mem_Q k)).1 xStar hxStar
  rw [norm_sub_rev xStar (x k)] at hlo
  have hhi := (hbounds (x k) (htraj.mem_Q k)).2 (x (k + 1)) (htraj.mem_Q (k + 1))
  have h2L : 0 ≤ 2 / L := by positivity
  have hlo_mul := mul_le_mul_of_nonneg_left
    (show ⟪g (x k), xStar - x k⟫_ℝ ≤ f xStar - fModel (x k) - μ / 2 * ‖x k - xStar‖ ^ 2 by
      linarith) h2L
  have hhi_mul := mul_le_mul_of_nonneg_left
    (show f (x (k + 1)) - fModel (x k) - δ * ‖x (k + 1) - x k‖ ^ q ≤
        ⟪g (x k), x (k + 1) - x k⟫_ℝ + L / 2 * ‖x (k + 1) - x k‖ ^ 2 by linarith) h2L
  have hstep2 : 2 * ⟪x (k + 1) - x k, x (k + 1) - xStar⟫_ℝ ≤
      2 / L * (⟪g (x k), xStar - x k⟫_ℝ - ⟪g (x k), x (k + 1) - x k⟫_ℝ) := by
    have h := mul_le_mul_of_nonneg_left hstep_in (by norm_num : (0 : ℝ) ≤ 2)
    rw [hgsplit] at h
    linarith [show (2 : ℝ) * (1 / L * (⟪g (x k), xStar - x k⟫_ℝ - ⟪g (x k), x (k + 1) - x k⟫_ℝ)) =
      2 / L * (⟪g (x k), xStar - x k⟫_ℝ - ⟪g (x k), x (k + 1) - x k⟫_ℝ) by ring]
  have halg1 : 2 / L * (⟪g (x k), xStar - x k⟫_ℝ - ⟪g (x k), x (k + 1) - x k⟫_ℝ) -
      ‖x (k + 1) - x k‖ ^ 2 =
      2 / L * ⟪g (x k), xStar - x k⟫_ℝ -
        2 / L * (⟪g (x k), x (k + 1) - x k⟫_ℝ + L / 2 * ‖x (k + 1) - x k‖ ^ 2) := by
    field_simp [hL.ne']; ring
  linarith [show ‖x k - xStar‖ ^ 2 +
      2 / L * (f xStar - fModel (x k) - μ / 2 * ‖x k - xStar‖ ^ 2) -
      2 / L * (f (x (k + 1)) - fModel (x k) - δ * ‖x (k + 1) - x k‖ ^ q) =
      (1 - μ / L) * ‖x k - xStar‖ ^ 2 + 2 / L * (f xStar - f (x (k + 1))) +
        2 * δ / L * ‖x (k + 1) - x k‖ ^ q by ring]

/-- Recursive unrolling of the one-step squared-distance contraction when $\mu \le L$. -/
theorem stronglyConvexGM_unroll_dist {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ} {g : E → E}
    {x : ℕ → E} (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) (hμL : μ ≤ L)
    (htraj : IsStronglyConvexGMTraj Q L g x) {xStar : E} (hxStar : xStar ∈ Q) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 - μ / L) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2 +
        2 / L * ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * (f xStar - f (x (k + 1 - i))) +
        2 * δ / L *
          ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * ‖x (k + 1 - i) - x (k - i)‖ ^ q := by
  have hL : 0 < L := (isStronglyConvexInexactOracleOn_iff.mp hor).2.2.1
  have hα : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  induction k with
  | zero => simpa using stronglyConvexGM_one_step hor htraj hxStar 0
  | succ k ih =>
    have hstep := stronglyConvexGM_one_step hor htraj hxStar (k + 1)
    have hmul := mul_le_mul_of_nonneg_left ih hα
    rw [Finset.sum_range_succ' (fun i ↦ (1 - μ / L) ^ i * (f xStar - f (x (k + 2 - i)))),
      Finset.sum_range_succ' (fun i ↦ (1 - μ / L) ^ i * ‖x (k + 2 - i) - x (k + 1 - i)‖ ^ q)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hsum1 : (1 - μ / L) *
        ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * (f xStar - f (x (k + 1 - i))) =
        ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ (i + 1) * (f xStar - f (x (k + 1 - i))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    have hsum2 : (1 - μ / L) *
        ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * ‖x (k + 1 - i) - x (k - i)‖ ^ q =
        ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ (i + 1) * ‖x (k + 1 - i) - x (k - i)‖ ^ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    have hexpand : (1 - μ / L) *
        ((1 - μ / L) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2 +
          2 / L * ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * (f xStar - f (x (k + 1 - i))) +
          2 * δ / L *
            ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * ‖x (k + 1 - i) - x (k - i)‖ ^ q) =
        (1 - μ / L) ^ (k + 1 + 1) * ‖x 0 - xStar‖ ^ 2 +
          2 / L *
            ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ (i + 1) * (f xStar - f (x (k + 1 - i))) +
          2 * δ / L *
            ∑ i ∈ Finset.range (k + 1),
              (1 - μ / L) ^ (i + 1) * ‖x (k + 1 - i) - x (k - i)‖ ^ q := by
      rw [pow_succ' (1 - μ / L) (k + 1), ← hsum1, ← hsum2]; ring
    rw [hexpand] at hmul; linarith

/-- Contracted telescoping function-gap bound for $\mu \le L$ and all $k \in \mathbb{N}$. -/
theorem stronglyConvexGM_unroll {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ} {g : E → E}
    {x : ℕ → E} (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) (hμL : μ ≤ L)
    (htraj : IsStronglyConvexGMTraj Q L g x) {xStar : E} (hxStar : xStar ∈ Q) (k : ℕ) :
    2 / L * ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * (f (x (k + 1 - i)) - f xStar) ≤
      (1 - μ / L) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2 +
        2 * δ / L *
          ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * ‖x (k + 1 - i) - x (k - i)‖ ^ q := by
  have hdist := stronglyConvexGM_unroll_dist hor hμL htraj hxStar k
  have hneg_sum : ∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * (f (x (k + 1 - i)) - f xStar) =
      -(∑ i ∈ Finset.range (k + 1), (1 - μ / L) ^ i * (f xStar - f (x (k + 1 - i)))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg_sum]; linarith [sq_nonneg ‖x (k + 1) - xStar‖]

/-- Closed-form geometric sum of contraction weights $(1 - \mu / L)^i$ for $L > 0$, $\mu > 0$. -/
theorem geom_sum_contraction {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    2 / L * ∑ i ∈ Finset.range k, (1 - μ / L) ^ i = 2 / μ * (1 - (1 - μ / L) ^ k) := by
  have h : (μ / L) * ∑ i ∈ Finset.range k, (1 - μ / L) ^ i = 1 - (1 - μ / L) ^ k := by
    induction k with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  calc 2 / L * ∑ i ∈ Finset.range k, (1 - μ / L) ^ i
      = 2 / μ * ((μ / L) * ∑ i ∈ Finset.range k, (1 - μ / L) ^ i) := by
        field_simp [hL.ne', hμ.ne']
    _ = 2 / μ * (1 - (1 - μ / L) ^ k) := by rw [h]

/-- Existence of a best iterate $\widehat{x}_k \in \{x_1, \dots, x_k\} \subseteq Q$ minimizing $f$
over $\{1, \dots, k\}$ whenever $k \ge 1$. -/
theorem exists_bestIterate_Icc {Q : Set E} {L : ℝ} {g : E → E} {x : ℕ → E}
    (htraj : IsStronglyConvexGMTraj Q L g x) (f : E → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ xHat ∈ Q, (∃ j ∈ Finset.Icc 1 k, xHat = x j) ∧ ∀ j ∈ Finset.Icc 1 k, f xHat ≤ f (x j) := by
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 k) (fun j ↦ f (x j)) (Finset.nonempty_Icc.mpr hk)
  exact ⟨x j₀, htraj.mem_Q j₀, ⟨j₀, hj₀_mem, rfl⟩, hj₀_min⟩

/-- Sharp normalized linear-rate bound for the inexact gradient method with a
$(\delta, L, \mu, q)$-oracle under $\mu \le L$ and $k \ge 1$. -/
theorem rate_strongly_lin_sharp {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ} {g : E → E}
    {x : ℕ → E} (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) (hμL : μ ≤ L)
    (htraj : IsStronglyConvexGMTraj Q L g x) {xStar : E} (hxStar : xStar ∈ Q)
    {k : ℕ} (hk : 1 ≤ k) {xHat : E} (_hxHat : xHat ∈ Q)
    (hbest : ∀ j ∈ Finset.Icc 1 k, f xHat ≤ f (x j)) :
    f xHat - f xStar ≤
      L * ‖x 0 - xStar‖ ^ 2 / 2 * Real.exp (-(k : ℝ) * (μ / L)) +
        δ * (∑ i ∈ Finset.range k, (1 - μ / L) ^ i * ‖x (k - i) - x (k - 1 - i)‖ ^ q) /
          (∑ i ∈ Finset.range k, (1 - μ / L) ^ i) := by
  rcases isStronglyConvexInexactOracleOn_iff.mp hor with ⟨_, _, hL, _, _⟩
  have hα : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hunroll := stronglyConvexGM_unroll hor hμL htraj hxStar m
  set S : ℝ := ∑ i ∈ Finset.range (m + 1), (1 - μ / L) ^ i
  set E_sum : ℝ :=
    ∑ i ∈ Finset.range (m + 1), (1 - μ / L) ^ i * ‖x (m + 1 - i) - x (m + 1 - 1 - i)‖ ^ q
  have hS_ge_one : 1 ≤ S := by
    simpa only [pow_zero] using Finset.single_le_sum (fun i _ ↦ pow_nonneg hα i)
      (Finset.mem_range.mpr (Nat.succ_pos m))
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge_one
  have hbest_sum : S * (f xHat - f xStar) ≤
      ∑ i ∈ Finset.range (m + 1), (1 - μ / L) ^ i * (f (x (m + 1 - i)) - f xStar) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < m + 1 := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hbest _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) _) (pow_nonneg hα i)
  have h2L_pos : 0 < 2 / L := by positivity
  change _ ≤ (1 - μ / L) ^ (m + 1) * ‖x 0 - xStar‖ ^ 2 + 2 * δ / L * E_sum at hunroll
  have hcomb : (2 / L * S) * (f xHat - f xStar) ≤
      (1 - μ / L) ^ (m + 1) * ‖x 0 - xStar‖ ^ 2 + 2 * δ / L * E_sum :=
    (by ring : (2 / L * S) * (f xHat - f xStar) = 2 / L * (S * (f xHat - f xStar))).le.trans <|
      (mul_le_mul_of_nonneg_left hbest_sum h2L_pos.le).trans hunroll
  have hdiv : f xHat - f xStar ≤
      (L * ‖x 0 - xStar‖ ^ 2 / 2 * (1 - μ / L) ^ (m + 1)) / S + δ * E_sum / S := by
    rw [← le_div_iff₀' (mul_pos h2L_pos hS_pos)] at hcomb
    exact hcomb.trans_eq (by field_simp [hL.ne', hS_pos.ne'])
  have hdropS : (L * ‖x 0 - xStar‖ ^ 2 / 2 * (1 - μ / L) ^ (m + 1)) / S ≤
      L * ‖x 0 - xStar‖ ^ 2 / 2 * (1 - μ / L) ^ (m + 1) :=
    div_le_self (mul_nonneg (by positivity) (pow_nonneg hα _)) hS_ge_one
  have hexp_pow : (1 - μ / L) ^ (m + 1) ≤ Real.exp (-((m + 1 : ℕ) : ℝ) * (μ / L)) := by
    calc (1 - μ / L) ^ (m + 1)
        ≤ (Real.exp (-(μ / L))) ^ (m + 1) :=
          pow_le_pow_left₀ hα (by linarith [Real.add_one_le_exp (-(μ / L))]) _
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (-(μ / L))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((m + 1 : ℕ) : ℝ) * (μ / L)) := by ring_nf
  linarith [hdropS.trans (mul_le_mul_of_nonneg_left hexp_pow (by positivity))]

/-- Repaired linear-rate convergence bound for the inexact gradient method with a
$(\delta, L, \mu, q)$-oracle under $\mu \le L$ and $k \ge 1$. -/
theorem rate_strongly_lin {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ} {g : E → E}
    {x : ℕ → E} (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g) (hμL : μ ≤ L)
    (htraj : IsStronglyConvexGMTraj Q L g x) {xStar : E} (hxStar : xStar ∈ Q)
    {k : ℕ} (hk : 1 ≤ k) {xHat : E} (hxHat : xHat ∈ Q)
    (hbest : ∀ j ∈ Finset.Icc 1 k, f xHat ≤ f (x j)) :
    f xHat - f xStar ≤
      L * ‖x 0 - xStar‖ ^ 2 / 2 * Real.exp (-(k : ℝ) * (μ / L)) +
        δ * ∑ i ∈ Finset.range k, (1 - μ / L) ^ i * ‖x (k - i) - x (k - 1 - i)‖ ^ q := by
  have hsharp := rate_strongly_lin_sharp hor hμL htraj hxStar hk hxHat hbest
  rcases isStronglyConvexInexactOracleOn_iff.mp hor with ⟨_, hδ, hL, _⟩
  have hα : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  have hS_ge_one : 1 ≤ ∑ i ∈ Finset.range k, (1 - μ / L) ^ i := by
    simpa only [pow_zero] using Finset.single_le_sum (fun i _ ↦ pow_nonneg hα i)
      (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  have hE_nn : 0 ≤ ∑ i ∈ Finset.range k, (1 - μ / L) ^ i * ‖x (k - i) - x (k - 1 - i)‖ ^ q :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hα i) (Real.rpow_nonneg (norm_nonneg _) _)
  linarith [div_le_self (mul_nonneg hδ hE_nn) hS_ge_one]

/-- Specialization of `rate_strongly_lin` when $\widehat{x}_k \in Q$ minimizes $f(x_j)$ over
$0 \le j \le k$. -/
theorem rate_strongly_lin_of_bestIterate_Icc_zero {Q : Set E} {δ L μ q : ℝ} {f fModel : E → ℝ}
    {g : E → E} {x : ℕ → E} (hor : IsStronglyConvexInexactOracleOn Q δ L μ q f fModel g)
    (hμL : μ ≤ L) (htraj : IsStronglyConvexGMTraj Q L g x) {xStar : E} (hxStar : xStar ∈ Q)
    {k : ℕ} (hk : 1 ≤ k) {xHat : E} (hxHat : xHat ∈ Q)
    (hbest0 : ∀ j ∈ Finset.Icc 0 k, f xHat ≤ f (x j)) :
    f xHat - f xStar ≤
      L * ‖x 0 - xStar‖ ^ 2 / 2 * Real.exp (-(k : ℝ) * (μ / L)) +
        δ * ∑ i ∈ Finset.range k, (1 - μ / L) ^ i * ‖x (k - i) - x (k - 1 - i)‖ ^ q :=
  rate_strongly_lin hor hμL htraj hxStar hk hxHat fun j hj ↦
    hbest0 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩)

/-! ### 4. Counterexamples and non-degenerate intended-domain witness -/

private theorem quad_bregman_eq (c : ℝ) (x y : E) :
    c / 2 * ‖x‖ ^ 2 - (c / 2 * ‖y‖ ^ 2 + ⟪c • y, x - y⟫_ℝ) = c / 2 * ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real x y, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]; ring

private theorem convexOn_quad {Q : Set E} (hQ : Convex ℝ Q) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Q (fun x ↦ c / 2 * ‖x‖ ^ 2) := by
  have hsc := strongConvexOn_proxModelObj (convexOn_const (0 : ℝ) hQ) hc (0 : E)
  have heq : (fun x : E ↦ c / 2 * ‖x‖ ^ 2) = proxModelObj (fun _ ↦ (0 : ℝ)) c (0 : E) := by
    funext x; rw [proxModelObj_def, zero_add, sub_zero]
  rw [heq]; exact hsc.convexOn fun r ↦ by positivity

private theorem fin1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that at $k = 1$, taking the literal
range $0 \le i \le k - 1$ ($\widehat{x}_1 = x_0$) violates the printed bound since
$f(x_0) - f(0) = \frac{1}{2} > \frac{1}{2}e^{-1}$ while $x_1 = 0$. -/
theorem counterexample_rate_strongly_lin_index_typo :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 / 2 * (x 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then x0 else 0
    IsStronglyConvexInexactOracleOn Q 0 1 1 1 f f g ∧
      IsStronglyConvexGMTraj Q 1 g x ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q ∧
      1 / 2 * ‖x 0 - 0‖ ^ 2 * Real.exp (-(1 : ℝ) * (1 / 1)) +
          0 * ∑ i ∈ Finset.range 1, (1 - 1 / 1) ^ i * ‖x (1 - i) - x (1 - 1 - i)‖ ^ (1 : ℝ) <
        f (x 0) - f 0 := by
  intro Q f g x0 x
  have hQ_conv : Convex ℝ Q := fun u hu v hv a b ha hb hab ↦ convex_Icc (-1 : ℝ) 1 hu hv ha hb hab
  have hf_eq : f = fun v ↦ (1 : ℝ) / 2 * ‖v‖ ^ 2 :=
    funext fun v ↦ by change 1 / 2 * (v 0) ^ 2 = 1 / 2 * ‖v‖ ^ 2; rw [fin1_norm_sq]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q := by
    change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
  have hx0_mem : x0 ∈ Q := by change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
  refine ⟨?_, ?_, h0_mem, ?_⟩
  · rw [isStronglyConvexInexactOracleOn_iff, hf_eq]
    refine ⟨convexOn_quad hQ_conv (by norm_num), le_rfl, zero_lt_one, zero_lt_one, by norm_num,
      fun y _ ↦ ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩⟩
    · have h := quad_bregman_eq 1 z y; simp only [one_smul] at h
      change 1 / 2 * ‖z - y‖ ^ 2 ≤ 1 / 2 * ‖z‖ ^ 2 - (1 / 2 * ‖y‖ ^ 2 + ⟪y, z - y⟫_ℝ); linarith
    · have h := quad_bregman_eq 1 z y; simp only [one_smul] at h
      change 1 / 2 * ‖z‖ ^ 2 - (1 / 2 * ‖y‖ ^ 2 + ⟪y, z - y⟫_ℝ) ≤
        1 / 2 * ‖z - y‖ ^ 2 + 0 * ‖z - y‖ ^ (1 : ℝ); linarith
  · rw [isStronglyConvexGMTraj_iff]
    refine ⟨zero_lt_one, hx0_mem, fun k ↦ ?_⟩
    have hxk1 : x (k + 1) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)
    rw [hxk1]
    refine ⟨h0_mem, fun z _ ↦ ?_⟩
    change _ ≤ _
    simp only [proxModelObj_def, g, id_eq, zero_sub, norm_neg]
    have h := quad_bregman_eq 1 z (x k)
    have h0 := quad_bregman_eq 1 0 (x k)
    simp only [one_smul, norm_zero, zero_sub, norm_neg] at h h0
    nlinarith [sq_nonneg ‖z‖]
  · have hx0_norm : ‖x0 - 0‖ ^ 2 = 1 := by
      rw [sub_zero, fin1_norm_sq]; change (1 : ℝ) ^ 2 = 1; norm_num
    have hfx0 : f x0 - f 0 = 1 / 2 := by
      change 1 / 2 * (1 : ℝ) ^ 2 - 1 / 2 * (0 : ℝ) ^ 2 = 1 / 2; norm_num
    simp only [x, ↓reduceIte, zero_mul, add_zero]
    rw [hx0_norm, hfx0]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that when $\delta > 0$ and $\mu > L$ on
a nontrivial compact convex set $Q$, the unrolled bound becomes strictly negative at $k = 2$. -/
theorem counterexample_rate_strongly_lin_mu_gt_L :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2)}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 2 * (x 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (3 : ℝ) • x
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b) ∧
      IsStronglyConvexInexactOracleOn Q 2 1 3 0 f f g ∧
      IsStronglyConvexGMTraj Q 1 g x ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q ∧
      1 * ‖x 0 - 0‖ ^ 2 / 2 * Real.exp (-(2 : ℝ) * (3 / 1)) +
          2 * ∑ i ∈ Finset.range 2, (1 - 3 / 1) ^ i * ‖x (2 - i) - x (2 - 1 - i)‖ ^ (0 : ℝ) <
        f (x 2) - f 0 := by
  intro Q f g x
  have hQ_conv : Convex ℝ Q :=
    fun u hu v hv a b ha hb hab ↦ convex_Icc (0 : ℝ) (1 / 2) hu hv ha hb hab
  have hf_eq : f = fun v ↦ (3 : ℝ) / 2 * ‖v‖ ^ 2 :=
    funext fun v ↦ by change 3 / 2 * (v 0) ^ 2 = 3 / 2 * ‖v‖ ^ 2; rw [fin1_norm_sq]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2); norm_num
  let halfPt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hhalf_mem : halfPt ∈ Q := by change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2); norm_num
  have hne : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b := ⟨0, h0_mem, halfPt, hhalf_mem, fun heq ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    change (0 : ℝ) = 1 / 2 at hcoord; norm_num at hcoord⟩
  refine ⟨hne, ?_, ?_, h0_mem, ?_⟩
  · rw [isStronglyConvexInexactOracleOn_iff, hf_eq]
    refine ⟨convexOn_quad hQ_conv (by norm_num), by norm_num, zero_lt_one, by norm_num,
      ⟨le_rfl, zero_lt_two⟩, fun y hy ↦ ⟨fun z _ ↦ by linarith [quad_bregman_eq 3 z y],
        fun z hz ↦ ?_⟩⟩
    have hsq : ‖z - y‖ ^ 2 ≤ 1 / 4 := by
      rw [fin1_norm_sq]
      have hz0 : 0 ≤ z 0 ∧ z 0 ≤ 1 / 2 := hz
      have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 / 2 := hy
      have hsub : (z - y) 0 = z 0 - y 0 := rfl
      rw [hsub]; nlinarith
    rw [Real.rpow_zero, mul_one]; linarith [quad_bregman_eq 3 z y]
  · rw [isStronglyConvexGMTraj_iff]
    refine ⟨zero_lt_one, h0_mem, fun _ ↦ ⟨h0_mem, fun z _ ↦ ?_⟩⟩
    change _ ≤ _
    simp only [proxModelObj_def, x, g, smul_zero, inner_zero_left, zero_add, sub_zero, norm_zero]
    nlinarith [sq_nonneg ‖z‖]
  · simp only [x, f, sub_self, norm_zero, Real.rpow_zero, mul_one, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    change 1 * 0 ^ 2 / 2 * Real.exp (-(2 : ℝ) * (3 / 1)) +
        2 * (0 + (1 - 3 / 1) ^ 0 + (1 - 3 / 1) ^ 1) < 0
    norm_num

/-- Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with
$Q = \overline{B}(0, 2)$, $f(x) = \|x\|^2$, $(\delta, L, \mu, q) = (\frac{1}{2}, 2, 1, 1)$, and
nonzero initial point $x_0 = (1, 0) \ne 0$. -/
theorem stronglyConvexOracle_nondegenerate_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    x0 ≠ 0 ∧ x0 ∈ Q ∧
      IsStronglyConvexInexactOracleOn Q (1 / 2) 2 1 1 f f g ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = x0 ∧ IsStronglyConvexGMTraj Q 2 g x ∧
        ∀ k : ℕ, 1 ≤ k → ∃ xHat ∈ Q,
          f xHat - f 0 ≤
            2 * ‖x 0 - 0‖ ^ 2 / 2 * Real.exp (-(k : ℝ) * (1 / 2)) +
              (1 / 2) * ∑ i ∈ Finset.range k,
                (1 - 1 / 2) ^ i * ‖x (k - i) - x (k - 1 - i)‖ ^ (1 : ℝ) := by
  intro Q f g x0
  have hx0_ne : x0 ≠ 0 := fun heq ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    change (1 : ℝ) = 0 at hcoord; norm_num at hcoord
  have hx0_norm_sq : ‖x0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    change ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1; norm_num
  have hx0_mem : x0 ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x0]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := Metric.mem_closedBall_self (by norm_num)
  have hf_eq : f = fun v ↦ (2 : ℝ) / 2 * ‖v‖ ^ 2 :=
    funext fun v ↦ by change ‖v‖ ^ 2 = 2 / 2 * ‖v‖ ^ 2; ring
  have hor : IsStronglyConvexInexactOracleOn Q (1 / 2) 2 1 1 f f g := by
    rw [isStronglyConvexInexactOracleOn_iff, hf_eq]
    refine ⟨convexOn_quad (convex_closedBall 0 2) (by norm_num), by norm_num, by norm_num,
      zero_lt_one, by norm_num, fun y _ ↦ ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩⟩
    · linarith [quad_bregman_eq 2 z y, sq_nonneg ‖z - y‖]
    · linarith [quad_bregman_eq 2 z y,
        show 0 ≤ (1 / 2 : ℝ) * ‖z - y‖ ^ (1 : ℝ) by positivity]
  obtain ⟨x, ⟨hx0_eq, htraj⟩, _⟩ :=
    existsUnique_isStronglyConvexGMTraj (convex_closedBall 0 2) (isCompact_closedBall 0 2)
      (by norm_num : (0 : ℝ) < 2) g hx0_mem
  refine ⟨hx0_ne, hx0_mem, hor, x, hx0_eq, htraj, fun k hk ↦ ?_⟩
  obtain ⟨xHat, hxHat_mem, _, hbest⟩ := exists_bestIterate_Icc htraj f hk
  exact ⟨xHat, hxHat_mem, rate_strongly_lin hor (by norm_num) htraj h0_mem hk hxHat_mem hbest⟩

end Papers.arxiv_2405_16140
