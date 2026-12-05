/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-!
# Problem Setup, Standing Assumptions, and Preliminary Lemmas

Formalizes Sections 1-2 and Supplementary Document A of Tran-Dinh, Tran, and Nguyen,
*"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`,
NeurIPS 2024, CC BY 4.0) on finite-dimensional real Euclidean spaces
$W = \mathbb{R}^p$ (`EuclideanSpace ℝ (Fin p)`), $U = \mathbb{R}^q$, and $V = \mathbb{R}^m$.

## Main declarations

- **Minimax problem & bilevel reformulation**: `MinimaxProblem`, `MinimaxProblem.HAvg`,
  `MinimaxProblem.obj`, `MinimaxProblem.Phi0`, `MinimaxProblem.Psi0`,
  `MinimaxProblem.IsLowerArgmax`, `MinimaxProblem.psiLower`.
- **Stationary & KKT points**: `MinimaxProblem.IsKKTPoint`, `MinimaxProblem.IsEpsKKTPoint`,
  `MinimaxProblem.IsStationaryPoint`, `MinimaxProblem.gradMapping`,
  `MinimaxProblem.lowerGradMapping`, `MinimaxProblem.gradMapping_eq_zero_iff_isStationaryPoint`.
- **Standing assumptions**: `MinimaxProblem.AssumptionA0`, `MinimaxProblem.AssumptionA2`,
  `MinimaxProblem.AssumptionA3`, `MinimaxProblem.AssumptionA4`, `MinimaxProblem.AssumptionA5`.
- **Facts & examples**: `prox_contraction_of_strongConvexOn`,
  `sub_proximalOp_mem_smul_subdifferential`, `grad_lower_mem_subdifferential_of_isMaxOn`,
  `MinimaxProblem.assumptionA3_of_lipschitz`, `MinimaxProblem.assumptionA3_of_indicator_bounded`.

## Source correspondence

- `sections/SGM_main_paper_intro.tex`: `\eqref{eq:minimax_prob}`, settings `(NL)` and `(NC)`.
- `sections/SGM_main_paper_prelim.tex`: `\eqref{eq:lower_level_max}`,
  `\eqref{eq:upper_level_min}`, `Assumption~\ref{as:A0}`, `\eqref{eq:exact_grad_phi}`,
  `\eqref{eq:com_opt0}`, `Assumption~\ref{as:A2}`, `\eqref{eq:KKT_point}`,
  `\eqref{eq:app_KKT_point}`, `\eqref{eq:stationary_point}`,
  `\eqref{eq:upper_level_min_grad_mapping}`, `Assumption~\ref{as:A3}` and Examples (i)-(ii).
- `sections/SGM_main_paper_alg2.tex`: `Assumption~\ref{as:A4}`, `Assumption~\ref{as:A5}`.
- `suppdocs/SGM_supp_docs_part1.tex`: Facts `[F1]`-`[F3]`, examples of Assumption A.3.

## Formalization notes

See `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2410_22297/Counterexamples.lean`:
- Note 1 (`Assumption~\ref{as:A3}` Example 1): un-squared $M_f$ (and $\gamma$ vs $\eta$).
- Note 2 (`Assumption~\ref{as:A3}` Example 2): indicator of bounded $\mathcal{W}$ requires
  bounded gradient on $\mathcal{W}$.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

/-- Euclidean space $\mathbb{R}^d$ modeled canonically via `EuclideanSpace ℝ (Fin d)`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Helper: `HasFDerivAt f (innerSL ℝ g) x` gives `HasGradientAt f g x`. -/
theorem hasGradientAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E} {x : E}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : HasGradientAt f g x :=
  hasGradientAt_iff_hasFDerivAt.mpr hf

/-- Any differentiable function `f : H → ℝ` on a real Hilbert space has a Fréchet derivative
representable as `innerSL ℝ (gradient f x)`. -/
theorem hasFDerivAt_innerSL_of_differentiableAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  (hf.hasGradientAt).hasFDerivAt

/-- **Elementary Fact `[F₁]`**: if $h : H \to \overline{\mathbb{R}}$ belongs to $\Gamma_0(H)$ and is
$\mu_h$-strongly convex ($\mu_h \ge 0$), then for any $\eta > 0$ and any $u, v \in H$,
$$\|\mathrm{prox}_{\eta h}(u) - \mathrm{prox}_{\eta h}(v)\|^2
  \le \frac{1}{1 + 2\mu_h \eta} \|u - v\|^2.$$ -/
theorem prox_contraction_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → EReal} (hh : InGamma0 h)
    {μh : ℝ} (_hμ : 0 ≤ μh) (hstr : IsStronglyConvexWith μh h) {η : ℝ≥0} (hη : 0 < η)
    (u v : H) :
    ‖proximalOp h η u - proximalOp h η v‖ ^ 2 ≤
      (1 / (1 + 2 * μh * (η : ℝ))) * ‖u - v‖ ^ 2 := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hden_pos : 0 < 1 + 2 * μh * (η : ℝ) := by positivity
  set pu := proximalOp h η u
  set pv := proximalOp h η v
  have hsu : (η : ℝ)⁻¹ • (u - pu) ∈ TauCeti.subdifferential (innerₗ H) h pu :=
    smul_sub_proximalOp_mem_subdifferential hh.isProperPotential hh.convex_epigraph
      hh.lowerSemicontinuous hη u
  have hsv : (η : ℝ)⁻¹ • (v - pv) ∈ TauCeti.subdifferential (innerₗ H) h pv :=
    smul_sub_proximalOp_mem_subdifferential hh.isProperPotential hh.convex_epigraph
      hh.lowerSemicontinuous hη v
  have hmono := hstr.isSetStronglyMonotone_subdifferential hsv hsu
  have hcomm : ⟪pv - pu, (η : ℝ)⁻¹ • (v - pv) - (η : ℝ)⁻¹ • (u - pu)⟫ =
      (η : ℝ)⁻¹ * ⟪(u - v) - (pu - pv), pu - pv⟫ := by
    rw [real_inner_comm, show pv - pu = -(pu - pv) by abel, inner_neg_right,
      show (η : ℝ)⁻¹ • (v - pv) - (η : ℝ)⁻¹ • (u - pu) = -((η : ℝ)⁻¹ • ((u - pu) - (v - pv))) by
        module,
      inner_neg_left, neg_neg, real_inner_smul_left]
    congr 2
    abel
  rw [hcomm, norm_sub_rev pv pu] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hη_pos.le
  rw [← mul_assoc (η : ℝ) (η : ℝ)⁻¹, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul
  have hin : ⟪(u - v) - (pu - pv), pu - pv⟫ = ⟪u - v, pu - pv⟫ - ‖pu - pv‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hin] at hmul
  have hcs : ⟪u - v, pu - pv⟫ ≤ ‖u - v‖ * ‖pu - pv‖ := real_inner_le_norm (u - v) (pu - pv)
  have h2 : (1 + μh * (η : ℝ)) * ‖pu - pv‖ ^ 2 ≤ ‖u - v‖ * ‖pu - pv‖ := by
    nlinarith [sq_nonneg ‖pu - pv‖]
  have h3 : (1 + μh * (η : ℝ)) * ‖pu - pv‖ ≤ ‖u - v‖ := by
    by_cases hp : ‖pu - pv‖ = 0
    · simp [hp]
    · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h2)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))
  have hsq : (1 + μh * (η : ℝ)) ^ 2 * ‖pu - pv‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hnn : 0 ≤ (1 + μh * (η : ℝ)) * ‖pu - pv‖ := mul_nonneg (by positivity) (norm_nonneg _)
    calc (1 + μh * (η : ℝ)) ^ 2 * ‖pu - pv‖ ^ 2
        = ((1 + μh * (η : ℝ)) * ‖pu - pv‖) ^ 2 := by ring
      _ ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ hnn h3 2
  have hle_den : 1 + 2 * μh * (η : ℝ) ≤ (1 + μh * (η : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (μh * (η : ℝ))]
  have h4 : (1 + 2 * μh * (η : ℝ)) * ‖pu - pv‖ ^ 2 ≤ ‖u - v‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hle_den (sq_nonneg _)).trans hsq
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hden_pos]
  exact h4

/-- **Elementary Fact `[F₂]`**: for $h \in \Gamma_0(H)$ and $\eta > 0$,
$x - \mathrm{prox}_{\eta h}(x) \in \eta \, \partial h(\mathrm{prox}_{\eta h}(x))$. -/
theorem sub_proximalOp_mem_smul_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → EReal} (hh : InGamma0 h)
    {η : ℝ≥0} (hη : 0 < η) (x : H) :
    ∃ v ∈ TauCeti.subdifferential (innerₗ H) h (proximalOp h η x),
      x - proximalOp h η x = (η : ℝ) • v := by
  have hmem := smul_sub_proximalOp_mem_subdifferential hh.isProperPotential hh.convex_epigraph
    hh.lowerSemicontinuous hη x
  refine ⟨(η : ℝ)⁻¹ • (x - proximalOp h η x), hmem, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (NNReal.coe_pos.mpr hη).ne', one_smul]

/-- **Elementary Fact `[F₃]`**: first-order optimality condition for maximizing $g(u) - h(u)$ with
differentiable concave $g$ and $h \in \Gamma_0(H)$: if $u^\star$ maximizes $g - h$ over $H$ and $g$
has gradient $\nabla g(u^\star)$, then $\nabla g(u^\star) \in \partial h(u^\star)$. -/
theorem grad_lower_mem_subdifferential_of_isMaxOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → ℝ} {h : H → EReal} {uStar gradG : H}
    (hh_bot : ∀ u, h u ≠ ⊥) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (_hg_conc : ConcaveOn ℝ univ g) (hg_grad : HasFDerivAt g (innerSL ℝ gradG) uStar)
    (hu_top : h uStar ≠ ⊤)
    (hmax : ∀ u : H, (g u : EReal) - h u ≤ (g uStar : EReal) - h uStar) :
    gradG ∈ TauCeti.subdifferential (innerₗ H) h uStar := by
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hh_bot hu_top]
  intro u hu_top'
  have hseg : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (g (uStar + t • (u - uStar)) - g uStar) / t ≤ (h u).toReal - (h uStar).toReal := by
    intro t ht0 ht1
    set ut := (1 - t) • uStar + t • u
    have hut_eq : ut = uStar + t • (u - uStar) := by dsimp only [ut]; module
    have hcomb := hh_conv
      (x := (uStar, (h uStar).toReal)) (y := (u, (h u).toReal))
      (by simp [EReal.coe_toReal hu_top (hh_bot uStar)])
      (by simp [EReal.coe_toReal hu_top' (hh_bot u)])
      (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hcomb
    have hut_top : h ut ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    rw [← EReal.coe_toReal hut_top (hh_bot ut), EReal.coe_le_coe_iff] at hcomb
    have hm := hmax ut
    rw [← EReal.coe_toReal hu_top (hh_bot uStar), ← EReal.coe_toReal hut_top (hh_bot ut),
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hm
    rw [← hut_eq, div_le_iff₀ ht0]
    linarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ g (uStar + t • (u - uStar)))
      ⟪gradG, u - uStar⟫ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ uStar + t • (u - uStar)) (u - uStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - uStar)).const_add uStar
    have hg0 : HasFDerivAt g (innerSL ℝ gradG) (uStar + (0 : ℝ) • (u - uStar)) := by
      simpa using hg_grad
    have hc := hg0.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def, innerSL_apply_apply] using hc
  have htend : Tendsto (fun t : ℝ ↦ (g (uStar + t • (u - uStar)) - g uStar) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradG, u - uStar⟫) := by
    have h0 := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using h0
  have hle : ⟪gradG, u - uStar⟫ ≤ (h u).toReal - (h uStar).toReal :=
    le_of_tendsto htend
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ hseg t ht.1 ht.2)
  rw [innerₗ_apply_apply, real_inner_comm]
  linarith

/-- Structure packaging the composite minimax problem `\eqref{eq:minimax_prob}`:
$$\min_{w \in \mathbb{R}^p} \max_{u \in \mathbb{R}^q}
  \Bigl\{ \mathcal{L}(w, u) := f(w) + \frac{1}{n} \sum_{i = 1}^n \mathcal{H}_i(w, u) - h(u)
  \Bigr\}$$
with $n \ge 1$ component functions $\mathcal{H}_i : \mathbb{R}^p \times \mathbb{R}^q \to \mathbb{R}$
and proper convex lower-semicontinuous regularizers $f : \mathbb{R}^p \to \overline{\mathbb{R}}$,
$h : \mathbb{R}^q \to \overline{\mathbb{R}}$. -/
structure MinimaxProblem (p q n : ℕ) where
  /-- Component smoothness terms $\mathcal{H}_i(w, u)$, indexed by $i \in \mathrm{Fin}\,n$. -/
  HComp : Fin n → Euc p → Euc q → ℝ
  /-- Upper-level regularizer $f : \mathbb{R}^p \to \overline{\mathbb{R}}$. -/
  f : Euc p → EReal
  /-- Lower-level regularizer $h : \mathbb{R}^q \to \overline{\mathbb{R}}$. -/
  h : Euc q → EReal
  /-- Nonempty sample count $n \ge 1$. -/
  hn : 0 < n
  /-- Standing properness, convexity, and closedness (l.s.c.) of $f$. -/
  hf : InGamma0 f
  /-- Standing properness, convexity, and closedness (l.s.c.) of $h$. -/
  hh : InGamma0 h

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-- Finite-sum coupling $\mathcal{H}(w, u) := \frac{1}{n} \sum_{i=1}^n \mathcal{H}_i(w, u)$. -/
def HAvg (w : Euc p) (u : Euc q) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, P.HComp i w u

@[grind =]
theorem HAvg_apply (w : Euc p) (u : Euc q) :
    P.HAvg w u = ((n : ℝ)⁻¹) * ∑ i : Fin n, P.HComp i w u := by rfl

/-- Minimax objective $\mathcal{L}(w, u) := f(w) + \mathcal{H}(w, u) - h(u)$. -/
def obj (w : Euc p) (u : Euc q) : EReal :=
  P.f w + (P.HAvg w u : EReal) - P.h u

@[grind =]
theorem obj_apply (w : Euc p) (u : Euc q) :
    P.obj w u = P.f w + (P.HAvg w u : EReal) - P.h u := by rfl

/-- Lower-level minimized function $\psi(w, u) := -\mathcal{H}(w, u) + h(u)$
(`\eqref{eq:SGM3_psi_func}`). -/
def psiLower (w : Euc p) (u : Euc q) : EReal :=
  (-(P.HAvg w u) : EReal) + P.h u

@[grind =]
theorem psiLower_apply (w : Euc p) (u : Euc q) :
    P.psiLower w u = (-(P.HAvg w u) : EReal) + P.h u := by rfl

/-- Lower-level maximization value $\Phi_0(w) := \sup_u \{\mathcal{H}(w, u) - h(u)\}$
(`\eqref{eq:lower_level_max}`). -/
def Phi0 (w : Euc p) : EReal :=
  ⨆ u : Euc q, ((P.HAvg w u : EReal) - P.h u)

@[grind =]
theorem Phi0_apply (w : Euc p) :
    P.Phi0 w = ⨆ u : Euc q, ((P.HAvg w u : EReal) - P.h u) := by rfl

/-- Lower-level maximization value equals $-\inf_u \psi(w, u)$. -/
theorem Phi0_eq_neg_iInf_psiLower (w : Euc p) :
    P.Phi0 w = -⨅ u : Euc q, P.psiLower w u := by
  rw [Phi0_apply]
  have hneg : ∀ (g : Euc q → EReal), -(⨅ u : Euc q, g u) = ⨆ u : Euc q, (-g u) := fun g ↦ by
    refine le_antisymm ?_ ?_
    · exact EReal.neg_le_of_neg_le (le_iInf fun u ↦
        EReal.neg_le_of_neg_le (le_iSup (fun z ↦ -g z) u))
    · exact iSup_le fun u ↦ EReal.le_neg_of_le_neg (by simpa only [neg_neg] using iInf_le g u)
  rw [hneg]
  refine iSup_congr fun u ↦ ?_
  rw [psiLower_apply]
  induction h_u : P.h u with
  | bot => exact absurd h_u (P.hh.ne_bot u)
  | top =>
    have : (-(P.HAvg w u) : EReal) + ⊤ = ⊤ := EReal.coe_add_top _
    rw [this, EReal.neg_top, EReal.sub_top]
  | coe r =>
    simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

/-- Upper-level objective $\Psi_0(w) := \Phi_0(w) + f(w)$ (`\eqref{eq:upper_level_min}`). -/
def Psi0 (w : Euc p) : EReal := P.Phi0 w + P.f w

@[grind =]
theorem Psi0_apply (w : Euc p) : P.Psi0 w = P.Phi0 w + P.f w := by rfl

/-- Global optimal value $\Psi_0^\star := \inf_w \Psi_0(w)$. -/
@[expose] def Psi0Star : EReal := ⨅ w : Euc p, P.Psi0 w

/-- Lower-level argmax characterization: $u^\star \in \arg\max_u \{\mathcal{H}(w, u) - h(u)\}$. -/
@[expose] def IsLowerArgmax (w : Euc p) (uStar : Euc q) : Prop :=
  ∀ u : Euc q, (P.HAvg w u : EReal) - P.h u ≤ (P.HAvg w uStar : EReal) - P.h uStar

@[grind =]
theorem isLowerArgmax_iff {w : Euc p} {uStar : Euc q} :
    P.IsLowerArgmax w uStar ↔
      ∀ u : Euc q, (P.HAvg w u : EReal) - P.h u ≤ (P.HAvg w uStar : EReal) - P.h uStar :=
  Iff.rfl

/-- At a lower-level maximizer `uStar`, `Phi0 w = (HAvg w uStar : EReal) - h uStar`. -/
theorem Phi0_eq_of_isLowerArgmax {w : Euc p} {uStar : Euc q} (hu : P.IsLowerArgmax w uStar) :
    P.Phi0 w = (P.HAvg w uStar : EReal) - P.h uStar :=
  le_antisymm (iSup_le hu) (le_iSup (fun u ↦ (P.HAvg w u : EReal) - P.h u) uStar)

/-- Potential dominance: `obj w u ≤ Psi0 w`. -/
theorem obj_le_Psi0 (w : Euc p) (u : Euc q) : P.obj w u ≤ P.Psi0 w := by
  rw [obj_apply, Psi0_apply, add_comm (P.Phi0 w) (P.f w)]
  have hle : (P.HAvg w u : EReal) - P.h u ≤ P.Phi0 w :=
    le_iSup (fun z ↦ (P.HAvg w z : EReal) - P.h z) u
  have h1 : P.f w + ((P.HAvg w u : EReal) - P.h u) ≤ P.f w + P.Phi0 w :=
    add_le_add le_rfl hle
  have hassoc :
      P.f w + (P.HAvg w u : EReal) - P.h u = P.f w + ((P.HAvg w u : EReal) - P.h u) := by
    induction hfw : P.f w with
    | bot => exact absurd hfw (P.hf.ne_bot w)
    | top =>
      rw [EReal.top_add_coe]
      induction hhu : P.h u with
      | bot => exact absurd hhu (P.hh.ne_bot u)
      | top => simp
      | coe r =>
        rw [EReal.top_sub_coe, ← EReal.coe_sub, EReal.top_add_coe]
    | coe rf =>
      induction hhu : P.h u with
      | bot => exact absurd hhu (P.hh.ne_bot u)
      | top => simp
      | coe rh =>
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
        ring
  rw [hassoc]
  exact h1

/-- A KKT point of `\eqref{eq:minimax_prob}` (`\eqref{eq:KKT_point}`):
$0 \in \nabla_w \mathcal{H}(w^\star, u^\star) + \partial f(w^\star)$ and
$0 \in -\nabla_u \mathcal{H}(w^\star, u^\star) + \partial h(u^\star)$. -/
@[expose] def IsKKTPoint (gradW : Euc p → Euc q → Euc p) (gradU : Euc p → Euc q → Euc q)
    (wStar : Euc p) (uStar : Euc q) : Prop :=
  -(gradW wStar uStar) ∈ TauCeti.subdifferential (innerₗ (Euc p)) P.f wStar ∧
    gradU wStar uStar ∈ TauCeti.subdifferential (innerₗ (Euc q)) P.h uStar

/-- An $\epsilon$-approximate KKT point (`\eqref{eq:app_KKT_point}`):
$r_w \in \nabla_w \mathcal{H}(\widehat{w}, \widehat{u}) + \partial f(\widehat{w})$,
$r_u \in -\nabla_u \mathcal{H}(\widehat{w}, \widehat{u}) + \partial h(\widehat{u})$, and
$\|r_w\| \le \epsilon$, $\|r_u\| \le \epsilon$. -/
@[expose] def IsEpsKKTPoint (gradW : Euc p → Euc q → Euc p) (gradU : Euc p → Euc q → Euc q)
    (ε : ℝ) (wHat : Euc p) (uHat : Euc q) : Prop :=
  ∃ (rw : Euc p) (ru : Euc q),
    (rw - gradW wHat uHat) ∈ TauCeti.subdifferential (innerₗ (Euc p)) P.f wHat ∧
    (ru + gradU wHat uHat) ∈ TauCeti.subdifferential (innerₗ (Euc q)) P.h uHat ∧
    ‖rw‖ ≤ ε ∧ ‖ru‖ ≤ ε

/-- Gradient mapping `\eqref{eq:upper_level_min_grad_mapping}` for $\Psi_0 = \Phi_0 + f$ given
gradient field `gradPhi : Euc p → Euc p` and step size `η : ℝ≥0`:
$$\mathcal{G}_\eta(w) := \eta^{-1}\bigl(w - \mathrm{prox}_{\eta f}(w - \eta \nabla\Phi(w))\bigr).$$
-/
def gradMapping (gradPhi : Euc p → Euc p) (η : ℝ≥0) (w : Euc p) : Euc p :=
  (η : ℝ)⁻¹ • (w - proximalOp P.f η (w - (η : ℝ) • gradPhi w))

@[grind =]
theorem gradMapping_apply (gradPhi : Euc p → Euc p) (η : ℝ≥0) (w : Euc p) :
    P.gradMapping gradPhi η w =
      (η : ℝ)⁻¹ • (w - proximalOp P.f η (w - (η : ℝ) • gradPhi w)) := by rfl

/-- Lower-level gradient mapping `\eqref{eq:SGM3_gradient_mappings}` for
$\psi(w, \cdot) = -\mathcal{H}(w, \cdot) + h(\cdot)$:
$$\widehat{\mathcal{G}}_{\hat{\eta}}(w, u) :=
  \hat{\eta}^{-1}\bigl(u - \mathrm{prox}_{\hat{\eta} h}(u + \hat{\eta}\nabla_u\mathcal{H}(w, u))
  \bigr).$$ -/
def lowerGradMapping (gradU : Euc p → Euc q → Euc q) (ηHat : ℝ≥0) (w : Euc p) (u : Euc q) :
    Euc q :=
  (ηHat : ℝ)⁻¹ • (u - proximalOp P.h ηHat (u + (ηHat : ℝ) • gradU w u))

@[grind =]
theorem lowerGradMapping_apply (gradU : Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (u : Euc q) :
    P.lowerGradMapping gradU ηHat w u =
      (ηHat : ℝ)⁻¹ • (u - proximalOp P.h ηHat (u + (ηHat : ℝ) • gradU w u)) := by rfl

/-- Stationary point of `\eqref{eq:upper_level_min}` (`\eqref{eq:stationary_point}`):
$0 \in \nabla\Phi_0(w^\star) + \partial f(w^\star)$. -/
def IsStationaryPoint (gradPhi : Euc p → Euc p) (wStar : Euc p) : Prop :=
  -(gradPhi wStar) ∈ TauCeti.subdifferential (innerₗ (Euc p)) P.f wStar

@[grind =]
theorem isStationaryPoint_iff (gradPhi : Euc p → Euc p) (wStar : Euc p) :
    P.IsStationaryPoint gradPhi wStar ↔
      -(gradPhi wStar) ∈ TauCeti.subdifferential (innerₗ (Euc p)) P.f wStar := Iff.rfl

/-- Equivalence between `IsStationaryPoint` and vanishing gradient mapping `gradMapping = 0` for
`0 < η` (`\eqref{eq:upper_level_min_grad_mapping}`). -/
theorem gradMapping_eq_zero_iff_isStationaryPoint (gradPhi : Euc p → Euc p) {η : ℝ≥0}
    (hη : 0 < η) (w : Euc p) :
    P.gradMapping gradPhi η w = 0 ↔ P.IsStationaryPoint gradPhi w := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  rw [gradMapping_apply, smul_eq_zero, inv_eq_zero]
  simp only [hη_pos.ne', false_or, sub_eq_zero]
  rw [eq_proximalOp_iff_mem_subdifferential P.hf.isProperPotential
    P.hf.convex_epigraph P.hf.lowerSemicontinuous hη]
  have hid : (η : ℝ)⁻¹ • (w - (η : ℝ) • gradPhi w - w) = -(gradPhi w) := by
    rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
  rw [hid]
  rfl

/-- Standing **Assumption A.0** (`\ref{as:A0}`):
(a) $\Psi_0^\star > -\infty$, (b) each $\mathcal{H}_i$ is differentiable in $(w, u)$ and concave in
$u$, and (c) $f, h \in \Gamma_0$. -/
structure AssumptionA0 (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) : Prop where
  /-- Lower boundedness $\Psi_0^\star > -\infty$ via real lower bound $\Psi_{\mathrm{lb}}$. -/
  psi0_bddBelow : ∃ c : ℝ, ∀ w : Euc p, (c : EReal) ≤ P.Psi0 w
  /-- Partial Fréchet differentiability of each $\mathcal{H}_i(\cdot, u)$ with gradient
  `gradW i w u`. -/
  hasFDerivAt_w : ∀ i w u, HasFDerivAt (fun w' ↦ P.HComp i w' u)
    (innerSL ℝ (gradW i w u)) w
  /-- Partial Fréchet differentiability of each $\mathcal{H}_i(w, \cdot)$ with gradient
  `gradU i w u`. -/
  hasFDerivAt_u : ∀ i w u, HasFDerivAt (fun u' ↦ P.HComp i w u')
    (innerSL ℝ (gradU i w u)) u
  /-- Concavity of each $\mathcal{H}_i(w, \cdot)$ in $u$. -/
  concave_u : ∀ i w, ConcaveOn ℝ univ (fun u ↦ P.HComp i w u)

/-- Average $w$-gradient
$\nabla_w \mathcal{H}(w, u) := \frac{1}{n}\sum_{i=1}^n \nabla_w \mathcal{H}_i(w, u)$. -/
def gradWAvg (gradW : Fin n → Euc p → Euc q → Euc p) (w : Euc p) (u : Euc q) : Euc p :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, gradW i w u

@[grind =]
theorem gradWAvg_apply (gradW : Fin n → Euc p → Euc q → Euc p) (w : Euc p) (u : Euc q) :
    gradWAvg gradW w u = ((n : ℝ)⁻¹) • ∑ i : Fin n, gradW i w u := by rfl

/-- Average $u$-gradient
$\nabla_u \mathcal{H}(w, u) := \frac{1}{n}\sum_{i=1}^n \nabla_u \mathcal{H}_i(w, u)$. -/
def gradUAvg (gradU : Fin n → Euc p → Euc q → Euc q) (w : Euc p) (u : Euc q) : Euc q :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, gradU i w u

@[grind =]
theorem gradUAvg_apply (gradU : Fin n → Euc p → Euc q → Euc q) (w : Euc p) (u : Euc q) :
    gradUAvg gradU w u = ((n : ℝ)⁻¹) • ∑ i : Fin n, gradU i w u := by rfl

theorem AssumptionA0.hasFDerivAt_HAvg_w {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} (hA0 : P.AssumptionA0 gradW gradU)
    (w : Euc p) (u : Euc q) :
    HasFDerivAt (fun w' ↦ P.HAvg w' u) (innerSL ℝ (gradWAvg gradW w u)) w := by
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
    fun i _ ↦ hA0.hasFDerivAt_w i w u
  have hsmul := hsum.const_mul ((n : ℝ)⁻¹)
  refine hsmul.congr_fderiv ?_
  ext v
  simp only [gradWAvg, smul_apply, sum_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, sum_inner]

theorem AssumptionA0.hasFDerivAt_HAvg_u {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} (hA0 : P.AssumptionA0 gradW gradU)
    (w : Euc p) (u : Euc q) :
    HasFDerivAt (fun u' ↦ P.HAvg w u') (innerSL ℝ (gradUAvg gradU w u)) u := by
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
    fun i _ ↦ hA0.hasFDerivAt_u i w u
  have hsmul := hsum.const_mul ((n : ℝ)⁻¹)
  refine hsmul.congr_fderiv ?_
  ext v
  simp only [gradUAvg, smul_apply, sum_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, sum_inner]

theorem AssumptionA0.concave_HAvg_u {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} (hA0 : P.AssumptionA0 gradW gradU)
    (w : Euc p) : ConcaveOn ℝ univ (fun u ↦ P.HAvg w u) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [HAvg_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, (a * P.HComp i w u₁ + b * P.HComp i w u₂) ≤
      ∑ i : Fin n, P.HComp i w (a • u₁ + b • u₂) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [smul_eq_mul] using (hA0.concave_u i w).2 (mem_univ u₁) (mem_univ u₂) ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc a * ((n : ℝ)⁻¹ * ∑ i : Fin n, P.HComp i w u₁) +
        b * ((n : ℝ)⁻¹ * ∑ i : Fin n, P.HComp i w u₂)
      = (n : ℝ)⁻¹ * (a * ∑ i : Fin n, P.HComp i w u₁ + b * ∑ i : Fin n, P.HComp i w u₂) := by
          ring
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, P.HComp i w (a • u₁ + b • u₂) :=
          mul_le_mul_of_nonneg_left hsum hinv

/-- **Assumption A.2** (`\ref{as:A2}`): $h$ is $\mu_h$-strongly convex with $\mu_h \ge 0$, and its
effective domain is bounded by $M_h < +\infty$ (so $\|u\| \le M_h$ for all $u \in \mathrm{dom}(h)$).
-/
structure AssumptionA2 (μh Mh : ℝ) : Prop where
  mu_nonneg : 0 ≤ μh
  Mh_nonneg : 0 ≤ Mh
  strongConvex : IsStronglyConvexWith μh P.h
  dom_bounded : ∀ u : Euc q, P.h u ≠ ⊤ → ‖u‖ ≤ Mh

/-- **Assumption A.3** (`\ref{as:A3}`, `\eqref{eq:grad_mapp_bound}`): for a given $\Phi_\gamma$
gradient field `gradPhi : Euc p → Euc p` and step size $\eta > 0$, there exist
$\Lambda_0 \ge 1$ and $\Lambda_1 \ge 0$ such that
$$\|\nabla\Phi_\gamma(w)\|^2 \le \Lambda_0 \|\mathcal{G}_\eta(w)\|^2 + \Lambda_1$$
for all $w \in \mathrm{dom}(f)$. -/
structure AssumptionA3 (gradPhi : Euc p → Euc p) (η : ℝ≥0) (Λ₀ Λ₁ : ℝ) : Prop where
  lambda0_ge_one : 1 ≤ Λ₀
  lambda1_nonneg : 0 ≤ Λ₁
  bound : ∀ w : Euc p, P.f w ≠ ⊤ →
    ‖gradPhi w‖ ^ 2 ≤ Λ₀ * ‖P.gradMapping gradPhi η w‖ ^ 2 + Λ₁

/-- **Assumption A.3 Example 1** (`SGM_main_paper_prelim.tex` line 257 &
`SGM_supp_docs_part1.tex` lines 52-60, with the Note 1 squared-constant repair): if $f$ is
real-valued and $M_f$-Lipschitz continuous on $\mathbb{R}^p$ (with $M_f \ge 0$), then for any
$\nu > 0$ and any $\eta > 0$, Assumption A.3 holds with $\Lambda_0 = 1 + \nu$ and
$\Lambda_1 = \frac{1 + \nu}{\nu} M_f^2$. -/
theorem assumptionA3_of_lipschitz {fReal : Euc p → ℝ}
    (hf_eq : P.f = fun w ↦ (fReal w : EReal)) {Mf : ℝ} (_hMf : 0 ≤ Mf)
    (hf_lip : ∀ w₁ w₂ : Euc p, |fReal w₁ - fReal w₂| ≤ Mf * ‖w₁ - w₂‖)
    {ν : ℝ} (hν : 0 < ν) (gradPhi : Euc p → Euc p) {η : ℝ≥0} (hη : 0 < η) :
    P.AssumptionA3 gradPhi η (1 + ν) ((1 + ν) / ν * Mf ^ 2) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  refine ⟨by linarith, by positivity, fun w _ ↦ ?_⟩
  set y := w - (η : ℝ) • gradPhi w
  set pw := proximalOp P.f η y
  have hmem := smul_sub_proximalOp_mem_subdifferential P.hf.isProperPotential P.hf.convex_epigraph
    P.hf.lowerSemicontinuous hη y
  have hsub_le : ‖(η : ℝ)⁻¹ • (y - pw)‖ ≤ Mf := by
    set g := (η : ℝ)⁻¹ • (y - pw)
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc p)) hmem
      (by simp [hf_eq] : P.f (pw + g) ≠ ⊤)
    rw [hf_eq, EReal.toReal_coe, EReal.toReal_coe, innerₗ_apply_apply] at h1
    change fReal (proximalOp (fun w ↦ ↑(fReal w)) η y) +
        ⟪pw + g - proximalOp (fun w ↦ ↑(fReal w)) η y, g⟫ ≤ fReal (pw + g) at h1
    have hpw_eq : proximalOp (fun w ↦ (fReal w : EReal)) η y = pw := by
      simp [pw, hf_eq]
    rw [hpw_eq, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    have h2 : fReal (pw + g) - fReal pw ≤ Mf * ‖g‖ := by
      have hlip := hf_lip (pw + g) pw
      rw [add_sub_cancel_left] at hlip
      exact (le_abs_self _).trans hlip
    have hsq : ‖g‖ ^ 2 ≤ Mf * ‖g‖ := by linarith
    by_cases hg0 : ‖g‖ = 0
    · simpa [hg0] using _hMf
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))
  have hdiff : gradPhi w - P.gradMapping gradPhi η w = (η : ℝ)⁻¹ • (pw - y) := by
    rw [gradMapping_apply]
    change gradPhi w - (η : ℝ)⁻¹ • (w - pw) = (η : ℝ)⁻¹ • (pw - (w - (η : ℝ) • gradPhi w))
    rw [show (η : ℝ)⁻¹ • (pw - (w - (η : ℝ) • gradPhi w)) =
        (η : ℝ)⁻¹ • ((η : ℝ) • gradPhi w) - (η : ℝ)⁻¹ • (w - pw) by
        rw [← smul_sub]; congr 1; abel,
      smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
  have hdiff_norm : ‖gradPhi w - P.gradMapping gradPhi η w‖ ≤ Mf := by
    rw [hdiff, show pw - y = -(y - pw) by abel, smul_neg, norm_neg]
    exact hsub_le
  have hyoung : ∀ (a b : ℝ), (a + b) ^ 2 ≤ (1 + ν) * a ^ 2 + (1 + ν) / ν * b ^ 2 := fun a b ↦ by
    have hmul : 0 ≤ (ν * a - b) ^ 2 / ν := div_nonneg (sq_nonneg _) hν.le
    have hpoly : (1 + ν) * a ^ 2 + (1 + ν) / ν * b ^ 2 - (a + b) ^ 2 = (ν * a - b) ^ 2 / ν := by
      field_simp [hν.ne']
      ring
    linarith
  have htri : ‖gradPhi w‖ ≤ ‖P.gradMapping gradPhi η w‖ + Mf := by
    calc ‖gradPhi w‖
        = ‖P.gradMapping gradPhi η w + (gradPhi w - P.gradMapping gradPhi η w)‖ := by
            congr 1; abel
      _ ≤ ‖P.gradMapping gradPhi η w‖ + ‖gradPhi w - P.gradMapping gradPhi η w‖ :=
            norm_add_le _ _
      _ ≤ ‖P.gradMapping gradPhi η w‖ + Mf := add_le_add le_rfl hdiff_norm
  calc ‖gradPhi w‖ ^ 2
      ≤ (‖P.gradMapping gradPhi η w‖ + Mf) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (1 + ν) * ‖P.gradMapping gradPhi η w‖ ^ 2 + (1 + ν) / ν * Mf ^ 2 := hyoung _ _

/-- **Assumption A.3 Example 2** (`SGM_main_paper_prelim.tex` line 258 &
`SGM_supp_docs_part1.tex` lines 62-65, repaired with bounded gradient on $\mathcal{W}$):
if $f = \delta_{\mathcal{W}}$ is the indicator of a closed convex set $\mathcal{W}$ of diameter
$\le D_{\mathcal{W}}$ on which $\|\nabla\Phi_\gamma(w)\| \le M_\Phi$, then for any $\eta > 0$ and
any $\nu > 0$, Assumption A.3 holds with $\Lambda_0 = 1 + \nu$ and
$\Lambda_1 = \frac{1 + \nu}{\nu}(D_{\mathcal{W}}/\eta + M_\Phi)^2$. -/
theorem assumptionA3_of_indicator_bounded {W : Set (Euc p)} (hW : P.f = charIndicator W)
    {Dw Mphi : ℝ} (_hDw : 0 ≤ Dw) (_hMphi : 0 ≤ Mphi)
    (hW_diam : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ‖w₁ - w₂‖ ≤ Dw)
    (gradPhi : Euc p → Euc p) (hgrad_bd : ∀ w ∈ W, ‖gradPhi w‖ ≤ Mphi)
    {ν : ℝ} (hν : 0 < ν) {η : ℝ≥0} (hη : 0 < η) :
    P.AssumptionA3 gradPhi η (1 + ν) ((1 + ν) / ν * (Dw / (η : ℝ) + Mphi) ^ 2) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  refine ⟨by linarith, by positivity, fun w hfw ↦ ?_⟩
  have hw_mem : w ∈ W := by
    by_contra hnot
    exact hfw (by simp [hW, hnot])
  set y := w - (η : ℝ) • gradPhi w
  set pw := proximalOp P.f η y
  have hmem := smul_sub_proximalOp_mem_subdifferential P.hf.isProperPotential P.hf.convex_epigraph
    P.hf.lowerSemicontinuous hη y
  have hpw_top : P.f pw ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc p)) hmem
  have hpw_mem : pw ∈ W := by
    by_contra hnot
    exact hpw_top (by simp [hW, hnot])
  have hdiff : gradPhi w - P.gradMapping gradPhi η w = (η : ℝ)⁻¹ • (pw - w) + gradPhi w := by
    rw [gradMapping_apply]
    change gradPhi w - (η : ℝ)⁻¹ • (w - pw) = (η : ℝ)⁻¹ • (pw - w) + gradPhi w
    rw [show pw - w = -(w - pw) by abel, smul_neg]
    abel
  have hdiff_norm : ‖gradPhi w - P.gradMapping gradPhi η w‖ ≤ Dw / (η : ℝ) + Mphi := by
    rw [hdiff]
    calc ‖(η : ℝ)⁻¹ • (pw - w) + gradPhi w‖
        ≤ ‖(η : ℝ)⁻¹ • (pw - w)‖ + ‖gradPhi w‖ := norm_add_le _ _
      _ = (η : ℝ)⁻¹ * ‖pw - w‖ + ‖gradPhi w‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
      _ ≤ (η : ℝ)⁻¹ * Dw + Mphi :=
            add_le_add (mul_le_mul_of_nonneg_left (hW_diam pw hpw_mem w hw_mem)
              (inv_nonneg.mpr hη_pos.le)) (hgrad_bd w hw_mem)
      _ = Dw / (η : ℝ) + Mphi := by rw [inv_mul_eq_div]
  have hyoung : ∀ (a b : ℝ), (a + b) ^ 2 ≤ (1 + ν) * a ^ 2 + (1 + ν) / ν * b ^ 2 := fun a b ↦ by
    have hmul : 0 ≤ (ν * a - b) ^ 2 / ν := div_nonneg (sq_nonneg _) hν.le
    have hpoly : (1 + ν) * a ^ 2 + (1 + ν) / ν * b ^ 2 - (a + b) ^ 2 = (ν * a - b) ^ 2 / ν := by
      field_simp [hν.ne']
      ring
    linarith
  have htri : ‖gradPhi w‖ ≤ ‖P.gradMapping gradPhi η w‖ + (Dw / (η : ℝ) + Mphi) := by
    calc ‖gradPhi w‖
        = ‖P.gradMapping gradPhi η w + (gradPhi w - P.gradMapping gradPhi η w)‖ := by
            congr 1; abel
      _ ≤ ‖P.gradMapping gradPhi η w‖ + ‖gradPhi w - P.gradMapping gradPhi η w‖ :=
            norm_add_le _ _
      _ ≤ ‖P.gradMapping gradPhi η w‖ + (Dw / (η : ℝ) + Mphi) := add_le_add le_rfl hdiff_norm
  calc ‖gradPhi w‖ ^ 2
      ≤ (‖P.gradMapping gradPhi η w‖ + (Dw / (η : ℝ) + Mphi)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (1 + ν) * ‖P.gradMapping gradPhi η w‖ ^ 2 +
          (1 + ν) / ν * (Dw / (η : ℝ) + Mphi) ^ 2 := hyoung _ _

/-- **Assumption A.4** (`\ref{as:A4}`, `\eqref{eq:grad_mapp_bound2}`): for lower-level gradient
field `gradU : Euc p → Euc q → Euc q` and step size $\hat{\eta} > 0$, there exist
$\hat{\Lambda}_0 \ge 1$ and $\hat{\Lambda}_1 \ge 0$ such that
$$\|\nabla_u \mathcal{H}(w, u)\|^2 \le
  \hat{\Lambda}_0 \|\widehat{\mathcal{G}}_{\hat{\eta}}(w, u)\|^2 + \hat{\Lambda}_1$$
for all $(w, u) \in \mathrm{dom}(\mathcal{L}) = \mathrm{dom}(f) \times \mathrm{dom}(h)$. -/
structure AssumptionA4 (gradU : Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (ΛHat₀ ΛHat₁ : ℝ) : Prop where
  lambda0_ge_one : 1 ≤ ΛHat₀
  lambda1_nonneg : 0 ≤ ΛHat₁
  bound : ∀ (w : Euc p) (u : Euc q), P.f w ≠ ⊤ → P.h u ≠ ⊤ →
    ‖gradU w u‖ ^ 2 ≤ ΛHat₀ * ‖P.lowerGradMapping gradU ηHat w u‖ ^ 2 + ΛHat₁

/-- **Assumption A.5** (`\ref{as:A5}`, `\eqref{eq:SGM2_f_smoothness}`): $f$ satisfies a quadratic
upper bound along every subgradient $f'(x) \in \partial f(x)$ on $\mathrm{dom}(f)$:
$$f(y) \le f(x) + \langle f'(x), y - x\rangle + \frac{L_f}{2}\|y - x\|^2.$$ -/
structure AssumptionA5 (Lf : ℝ) : Prop where
  Lf_nonneg : 0 ≤ Lf
  smooth : ∀ x y : Euc p, ∀ gx : Euc p, P.f x ≠ ⊤ → P.f y ≠ ⊤ →
    gx ∈ TauCeti.subdifferential (innerₗ (Euc p)) P.f x →
    (P.f y).toReal ≤ (P.f x).toReal + ⟪gx, y - x⟫ + (Lf / 2) * ‖y - x‖ ^ 2

end MinimaxProblem

end Papers.arxiv_2410_22297
