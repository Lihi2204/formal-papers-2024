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

public import Papers.arxiv_2410_22297.Prelims
public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.Minimax.InexactDescent
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity

/-!
# Nonconvex-Linear (NL) Smoothed Envelopes

Formalizes the compositional / smoothed envelope properties (`(NL)`) of Tran-Dinh, Tran, and
Nguyen, *"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization"*
(`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0) on finite-dimensional Euclidean spaces
$W = \mathbb{R}^p$, $U = \mathbb{R}^q$, $V = \mathbb{R}^m$.

## Main declarations

- **NL compositional & smoothed setup**: `NLSetup`, `NLSetup.toMinimaxProblem`, `NLSetup.FAvg`,
  `NLSetup.phi0`, `NLSetup.phiGamma`, `NLSetup.PhiGamma`, `NLSetup.PsiGamma`,
  `NLSetup.AssumptionA1`.
- **Smoothed envelope properties**:
  `NLSetup.gradPhiGamma_norm_le`, `NLSetup.phiGammaReal_lipschitz`,
  `NLSetup.dom_h_bounded_of_phiGammaReal_lipschitz_of_id`,
  `NLSetup.phiGammaReal_lipschitz_iff_of_id`,
  `NLSetup.phiGammaReal_hasLipschitzGrad`, `NLSetup.phiGamma_le_phi0`,
  `NLSetup.phi0_le_phiGamma_add`, `NLSetup.phiGamma_antitone`,
  `NLSetup.phiGamma_le_add_diff_b`, `NLSetup.PhiGamma_hasLipschitzGrad`.

## Source correspondence

- `sections/SGM_main_paper_prelim.tex`: `\eqref{eq:com_opt0}`, `Assumption~\ref{as:A1}`,
  `\eqref{eq:MF_and_LF}`, `\eqref{eq:psi_func}`, `\eqref{eq:smoothed_phi0}`,
  `\eqref{eq:smoothed_com_opt_prob}`, `\eqref{eq:grad_phi_gamma}`.
- `suppdocs/SGM_supp_docs_part1.tex`: `Lemma~\ref{le:psi_eta_pro1}`,
  `Lemma~\ref{le:smoothness_of_phi}`.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

section NLSetupAndSmoothing

/-- Problem setup for the **nonconvex-linear `(NL)` setting**:
$\mathcal{H}_i(w, u) := \langle F_i(w), K u \rangle$ with $F_i : \mathbb{R}^p \to \mathbb{R}^m$,
linear map $K : \mathbb{R}^q \to_L \mathbb{R}^m$, proper closed convex $f, h$, and smoothing
function $b : \mathbb{R}^q \to \mathbb{R}$ ($1$-strongly convex and differentiable). -/
structure NLSetup (p q m n : ℕ) where
  /-- Component maps $F_i : \mathbb{R}^p \to \mathbb{R}^m$ for $i \in \mathrm{Fin}\,n$. -/
  FComp : Fin n → Euc p → Euc m
  /-- Linear coupling operator $K : \mathbb{R}^q \to_L \mathbb{R}^m$. -/
  K : Euc q →L[ℝ] Euc m
  /-- Upper-level regularizer $f : \mathbb{R}^p \to \overline{\mathbb{R}}$. -/
  f : Euc p → EReal
  /-- Lower-level regularizer $h : \mathbb{R}^q \to \overline{\mathbb{R}}$. -/
  h : Euc q → EReal
  /-- Sample count $n \ge 1$. -/
  hn : 0 < n
  /-- Standing $\Gamma_0$ condition on $f$. -/
  hf : InGamma0 f
  /-- Standing $\Gamma_0$ condition on $h$. -/
  hh : InGamma0 h
  /-- Smooth $1$-strongly convex lower-level regularizer $b : \mathbb{R}^q \to \mathbb{R}$. -/
  b : Euc q → ℝ
  /-- Gradient field $\nabla b : \mathbb{R}^q \to \mathbb{R}^q$. -/
  gradB : Euc q → Euc q
  /-- Differentiability of $b$ with gradient `gradB`. -/
  hb_deriv : ∀ u : Euc q, HasFDerivAt b (innerSL ℝ (gradB u)) u
  /-- $1$-strong convexity of $b$ on $\mathbb{R}^q$. -/
  hb_strong : StrongConvexOn univ 1 b

namespace NLSetup

variable {p q m n : ℕ} (S : NLSetup p q m n)

/-- Associated `MinimaxProblem` with $\mathcal{H}_i(w, u) := \langle F_i(w), K u \rangle$. -/
def toMinimaxProblem : MinimaxProblem p q n where
  HComp i w u := ⟪S.FComp i w, S.K u⟫
  f := S.f
  h := S.h
  hn := S.hn
  hf := S.hf
  hh := S.hh

@[simp, grind =]
theorem toMinimaxProblem_HComp (i : Fin n) (w : Euc p) (u : Euc q) :
    S.toMinimaxProblem.HComp i w u = ⟪S.FComp i w, S.K u⟫ := by rfl

@[simp, grind =]
theorem toMinimaxProblem_f : S.toMinimaxProblem.f = S.f := by rfl

@[simp, grind =]
theorem toMinimaxProblem_h : S.toMinimaxProblem.h = S.h := by rfl

/-- Finite-sum map $F(w) := \frac{1}{n} \sum_{i=1}^n F_i(w)$. -/
def FAvg (w : Euc p) : Euc m :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, S.FComp i w

@[grind =]
theorem FAvg_apply (w : Euc p) :
    S.FAvg w = ((n : ℝ)⁻¹) • ∑ i : Fin n, S.FComp i w := by rfl

theorem toMinimaxProblem_HAvg (w : Euc p) (u : Euc q) :
    S.toMinimaxProblem.HAvg w u = ⟪S.FAvg w, S.K u⟫ := by
  simp only [MinimaxProblem.HAvg_apply, toMinimaxProblem, FAvg_apply, real_inner_smul_left,
    sum_inner]

/-- Compositional outer function `\eqref{eq:psi_func}`:
$\phi_0(v) := \sup_{u \in \mathbb{R}^q} \{ \langle v, K u \rangle - h(u) \} = h^*(K^\top v)$. -/
def phi0 (v : Euc m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (Euc q)) S.h (S.K.adjoint v)

@[grind =]
theorem phi0_apply (v : Euc m) :
    S.phi0 v = TauCeti.fenchelConjugate (innerₗ (Euc q)) S.h (S.K.adjoint v) := by rfl

/-- `phi0 (FAvg w) = S.toMinimaxProblem.Phi0 w` (`\eqref{eq:com_opt0}`). -/
theorem phi0_FAvg_eq_Phi0 (w : Euc p) :
    S.phi0 (S.FAvg w) = S.toMinimaxProblem.Phi0 w := by
  rw [phi0_apply, TauCeti.fenchelConjugate_apply, MinimaxProblem.Phi0_apply]
  refine iSup_congr fun u ↦ ?_
  rw [toMinimaxProblem_HAvg, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm]
  rfl

/-- Smoothed penalty $h_\gamma(u) := h(u) + \gamma b(u)$ for $\gamma \ge 0$. -/
def hSmoothed (γ : ℝ) (u : Euc q) : EReal :=
  S.h u + ((γ * S.b u : ℝ) : EReal)

@[grind =]
theorem hSmoothed_apply (γ : ℝ) (u : Euc q) :
    S.hSmoothed γ u = S.h u + ((γ * S.b u : ℝ) : EReal) := by rfl

theorem hSmoothed_inGamma0 {γ : ℝ} (hγ : 0 ≤ γ) : InGamma0 (S.hSmoothed γ) := by
  have hb_cont : Continuous S.b :=
    continuous_iff_continuousAt.mpr fun u ↦ (S.hb_deriv u).continuousAt
  have hb_conv : ConvexOn ℝ univ S.b :=
    strongConvexOn_zero.mp (S.hb_strong.mono zero_le_one)
  have hgb_in : InGamma0 (fun u : Euc q ↦ ((γ * S.b u : ℝ) : EReal)) := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      EReal.continuous_coe_iff.mpr (continuous_const.mul hb_cont) |>.lowerSemicontinuous, ?_⟩
    convert (hb_conv.smul hγ).convex_epigraph using 1
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, smul_eq_mul, EReal.coe_le_coe_iff, Set.mem_univ, true_and]
  obtain ⟨u₀, hu₀⟩ := S.hh.exists_ne_top
  exact S.hh.add_of_exists_ne_top hgb_in ⟨u₀, hu₀, EReal.coe_ne_top _⟩

theorem hSmoothed_isStronglyConvexWith {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) : IsStronglyConvexWith (μh + γ) (S.hSmoothed γ) := by
  rw [isStronglyConvexWith_iff_strongConvexOn (fun u ↦ (S.hSmoothed_inGamma0 hγ).ne_bot u)]
  have hsc_h := (isStronglyConvexWith_iff_strongConvexOn S.hh.ne_bot).mp hμh
  have hdom : {u : Euc q | S.hSmoothed γ u ≠ ⊤} = {u : Euc q | S.h u ≠ ⊤} := by
    ext u
    simp only [Set.mem_ofPred_eq, hSmoothed_apply]
    exact EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  rw [hdom]
  refine ⟨hsc_h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : S.h x ≠ ⊤ := hx
  have hy' : S.h y ≠ ⊤ := hy
  have hm' : S.h (a • x + b • y) ≠ ⊤ := hsc_h.1 hx' hy' ha hb hab
  have htoReal : ∀ z, S.h z ≠ ⊤ → (S.hSmoothed γ z).toReal = (S.h z).toReal + γ * S.b z := by
    intro z hz
    simp only [hSmoothed_apply]
    rw [← EReal.coe_toReal hz (S.hh.ne_bot z), ← EReal.coe_add]
    exact EReal.toReal_coe _
  change (S.hSmoothed γ (a • x + b • y)).toReal ≤
    a • (S.hSmoothed γ x).toReal + b • (S.hSmoothed γ y).toReal -
      a * b * ((μh + γ) / 2 * ‖x - y‖ ^ 2)
  rw [htoReal _ hm', htoReal _ hx', htoReal _ hy']
  have h1 := hsc_h.2 hx' hy' ha hb hab
  have h2 := S.hb_strong.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]

/-- Smoothed outer function `\eqref{eq:smoothed_phi0}`:
$\phi_\gamma(v) := \sup_{u \in \mathbb{R}^q} \{ \langle v, K u \rangle - h(u) - \gamma b(u) \}
= (h + \gamma b)^*(K^\top v)$. -/
def phiGamma (γ : ℝ) (v : Euc m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) (S.K.adjoint v)

@[grind =]
theorem phiGamma_apply (γ : ℝ) (v : Euc m) :
    S.phiGamma γ v = TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) (S.K.adjoint v) :=
  by rfl

theorem phiGamma_zero (v : Euc m) : S.phiGamma 0 v = S.phi0 v := by
  simp only [phiGamma_apply, phi0_apply]
  congr 1
  ext u
  simp [hSmoothed_apply]

/-- When $\mu_h + \gamma > 0$, $(h + \gamma b)^*$ is everywhere finite with $(\mu_h + \gamma)^{-1}$-
Lipschitz gradient. -/
theorem hSmoothed_conjugate_gradient_spec {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) :
    let φ : Euc q → ℝ :=
      fun y ↦ (TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y).toReal
    (∀ y : Euc q, TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y ≠ ⊤) ∧
      (∀ y : Euc q, HasGradientAt φ (gradient φ y) y) ∧
      TauCeti.HasLipschitzGrad (μh + γ)⁻¹ φ (gradient φ) ∧
      (∀ y : Euc q,
        TauCeti.subdifferential (innerₗ (Euc q))
          (TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ)) y = {gradient φ y}) ∧
      IsCocoercive (μh + γ) (gradient φ) ∧
      LipschitzWith (Real.toNNReal (μh + γ)⁻¹) (gradient φ) :=
  let hsg := S.hSmoothed_inGamma0 hγ
  isStronglyConvexWith_fenchelConjugate_gradient_spec hsg.isProperPotential hsg.convex_epigraph
    hsg.lowerSemicontinuous hpos (S.hSmoothed_isStronglyConvexWith hμh hγ)

/-- Lower-level smoothed solution map `\eqref{eq:smoothed_phi0}`:
$u_\gamma^*(v) := \nabla (h + \gamma b)^*(K^\top v)
= \arg\max_u \{ \langle v, K u \rangle - h(u) - \gamma b(u) \}$. -/
@[expose] def uStarGamma (γ : ℝ) (v : Euc m) : Euc q :=
  gradient (fun y ↦ (TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y).toReal)
    (S.K.adjoint v)

theorem uStarGamma_isMax {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) (v : Euc m) :
    let uStar := S.uStarGamma γ v
    S.h uStar ≠ ⊤ ∧
      S.phiGamma γ v = ((⟪v, S.K uStar⟫ : ℝ) : EReal) - S.hSmoothed γ uStar ∧
      (∀ u : Euc q, ((⟪v, S.K u⟫ : ℝ) : EReal) - S.hSmoothed γ u ≤
        ((⟪v, S.K uStar⟫ : ℝ) : EReal) - S.hSmoothed γ uStar) ∧
      S.K.adjoint v ∈ TauCeti.subdifferential (innerₗ (Euc q)) (S.hSmoothed γ) uStar := by
  have hsg := S.hSmoothed_inGamma0 hγ
  have hspec := S.hSmoothed_conjugate_gradient_spec hμh hγ hpos
  set y := S.K.adjoint v
  set uStar := S.uStarGamma γ v
  have hsub_star : uStar ∈ TauCeti.subdifferential (innerₗ (Euc q))
      (TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ)) y := by
    rw [hspec.2.2.2.1 y]
    exact mem_singleton uStar
  have hop := opInv_subdifferential_fenchelConjugate hsg.isProperPotential hsg.convex_epigraph
    hsg.lowerSemicontinuous
  have hmem : y ∈ TauCeti.subdifferential (innerₗ (Euc q)) (S.hSmoothed γ) uStar := by
    have := Set.ext_iff.mp (congrFun hop uStar) y
    rw [← MonotoneOperator.mem_opInv_iff] at this
    exact this.mp hsub_star
  have hu_top : S.hSmoothed γ uStar ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc q)) hmem
  have hu_h_top : S.h uStar ≠ ⊤ := by
    intro ht
    apply hu_top
    simp only [hSmoothed_apply, ht]
    exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
  have hmax : ∀ u : Euc q, ((⟪v, S.K u⟫ : ℝ) : EReal) - S.hSmoothed γ u ≤
      ((⟪v, S.K uStar⟫ : ℝ) : EReal) - S.hSmoothed γ uStar := by
    intro u
    have hadd := TauCeti.add_le_of_mem_subdifferential (innerₗ (Euc q)) hmem u
    have h1 : S.hSmoothed γ uStar + (((⟪v, S.K u⟫ - ⟪v, S.K uStar⟫ : ℝ) : EReal)) ≤
        S.hSmoothed γ u := by
      have hid : ⟪v, S.K u⟫ - ⟪v, S.K uStar⟫ = innerₗ (Euc q) (u - uStar) y := by
        simp only [y, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm v]
        rw [← inner_sub_right, ← map_sub]
      simpa only [hid] using hadd
    rcases eq_or_ne (S.hSmoothed γ u) ⊤ with hut | hut
    · rw [hut, EReal.sub_top]; exact bot_le
    · have hbu : S.hSmoothed γ u ≠ ⊥ := hsg.ne_bot u
      have hbs : S.hSmoothed γ uStar ≠ ⊥ := hsg.ne_bot uStar
      rw [← EReal.coe_toReal hut hbu, ← EReal.coe_toReal hu_top hbs, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hut hbu, ← EReal.coe_toReal hu_top hbs, ← EReal.coe_sub,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have heq : S.phiGamma γ v = ((⟪v, S.K uStar⟫ : ℝ) : EReal) - S.hSmoothed γ uStar := by
    rw [phiGamma_apply]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ (Euc q)) fun u ↦ ?_) ?_
    · have hid : ((innerₗ (Euc q) u y : ℝ) : EReal) = ((⟪v, S.K u⟫ : ℝ) : EReal) := by
        simp only [y, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm]
      have hids : ((innerₗ (Euc q) uStar y : ℝ) : EReal) = ((⟪v, S.K uStar⟫ : ℝ) : EReal) := by
        simp only [y, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm]
      rw [hid]
      exact (hmax u).trans_eq (by rw [← hids])
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) uStar y
      have hids : ((innerₗ (Euc q) uStar y : ℝ) : EReal) = ((⟪v, S.K uStar⟫ : ℝ) : EReal) := by
        simp only [y, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm]
      rwa [hids] at hsub
  exact ⟨hu_h_top, heq, hmax, hmem⟩

/-- Real-valued smoothed outer objective $\phi_\gamma(v) \in \mathbb{R}$. -/
@[expose] def phiGammaReal (γ : ℝ) (v : Euc m) : ℝ :=
  (S.phiGamma γ v).toReal

/-- Exact gradient of $\phi_\gamma$: $\nabla \phi_\gamma(v) = K u_\gamma^*(v)$. -/
def gradPhiGamma (γ : ℝ) (v : Euc m) : Euc m :=
  S.K (S.uStarGamma γ v)

@[grind =]
theorem gradPhiGamma_apply (γ : ℝ) (v : Euc m) :
    S.gradPhiGamma γ v = S.K (S.uStarGamma γ v) := by rfl

theorem phiGammaReal_hasFDerivAt {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) (v : Euc m) :
    HasFDerivAt (S.phiGammaReal γ) (innerSL ℝ (S.gradPhiGamma γ v)) v := by
  have hspec := S.hSmoothed_conjugate_gradient_spec hμh hγ hpos
  set φ : Euc q → ℝ :=
    fun y ↦ (TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y).toReal
  have hd : HasFDerivAt φ (innerSL ℝ (gradient φ (S.K.adjoint v))) (S.K.adjoint v) :=
    (hspec.2.1 (S.K.adjoint v)).hasFDerivAt
  have hcomp := hd.comp v S.K.adjoint.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, gradPhiGamma, uStarGamma]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- **Lemma A.1 (`le:psi_eta_pro1`) (a)**: $\|\nabla \phi_\gamma(v)\| \le M_h \|K\|$ when
$\mathrm{dom}(h)$ is bounded by $M_h$. -/
theorem gradPhiGamma_norm_le {μh Mh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) (v : Euc m) :
    ‖S.gradPhiGamma γ v‖ ≤ Mh * ‖S.K‖ := by
  have hmax := S.uStarGamma_isMax hμh hγ hpos v
  calc ‖S.gradPhiGamma γ v‖
      = ‖S.K (S.uStarGamma γ v)‖ := rfl
    _ ≤ ‖S.K‖ * ‖S.uStarGamma γ v‖ := S.K.le_opNorm _
    _ ≤ ‖S.K‖ * Mh := mul_le_mul_of_nonneg_left (hMh _ hmax.1) (norm_nonneg S.K)
    _ = Mh * ‖S.K‖ := mul_comm _ _

/-- **Lemma A.1 (`le:psi_eta_pro1`) (a)**: $\phi_\gamma$ is $(M_h \|K\|)$-Lipschitz. -/
theorem phiGammaReal_lipschitz {μh Mh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (v₁ v₂ : Euc m) :
    |S.phiGammaReal γ v₁ - S.phiGammaReal γ v₂| ≤ (Mh * ‖S.K‖) * ‖v₁ - v₂‖ := by
  have hgrad_bd : ∀ z ∈ univ, ‖innerSL ℝ (S.gradPhiGamma γ z)‖ ≤ Mh * ‖S.K‖ := by
    intro z _
    calc ‖innerSL ℝ (S.gradPhiGamma γ z)‖
        ≤ ‖S.gradPhiGamma γ z‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
          simpa [innerSL_apply_apply] using abs_real_inner_le_norm (S.gradPhiGamma γ z) w
      _ ≤ Mh * ‖S.K‖ := S.gradPhiGamma_norm_le hμh hMh hγ hpos z
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (S.phiGammaReal_hasFDerivAt hμh hγ hpos z).hasFDerivWithinAt) hgrad_bd
    (mem_univ v₂) (mem_univ v₁)
  simpa only [Real.norm_eq_abs] using hmv

/-- **Lemma A.1 (`le:psi_eta_pro1`) (a), converse for $K = \mathrm{id}$**:
when $m = q$ and $K = \mathrm{id}_{\mathbb{R}^q}$, if $\phi_\gamma$ is $(M_h \|K\|)$-Lipschitz
with $M_h \ge 0$, then $\mathrm{dom}(h)$ is bounded by $M_h$ (via Fenchel–Moreau biconjugation on
$h_\gamma = h + \gamma b$). -/
theorem dom_h_bounded_of_phiGammaReal_lipschitz_of_id {p q n : ℕ} (S : NLSetup p q q n)
    (hK : S.K = ContinuousLinearMap.id ℝ (Euc q))
    {μh Mh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (hlip : ∀ v₁ v₂ : Euc q,
      |S.phiGammaReal γ v₁ - S.phiGammaReal γ v₂| ≤ (Mh * ‖S.K‖) * ‖v₁ - v₂‖) :
    ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh := by
  intro u hu
  by_cases hq : q = 0
  · subst hq
    have hu0 : u = 0 := by ext i; exact i.elim0
    rw [hu0, norm_zero]
    exact hMh0
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    let e0 : Euc q := EuclideanSpace.single ⟨0, hq_pos⟩ (1 : ℝ)
    let _ : Nontrivial (Euc q) := ⟨⟨e0, 0, fun h ↦ by
      have h0 := congrArg (fun v : Euc q ↦ v ⟨0, hq_pos⟩) h
      simp [e0, EuclideanSpace.single] at h0⟩⟩
    have hKnorm : ‖S.K‖ = 1 := by
      rw [hK, ContinuousLinearMap.norm_id]
    have hlip' : ∀ y : Euc q, S.phiGammaReal γ y ≤ S.phiGammaReal γ 0 + Mh * ‖y‖ := by
      intro y
      have h := hlip y 0
      rw [hKnorm, mul_one, sub_zero] at h
      linarith [(le_abs_self _).trans h]
    have hsg := S.hSmoothed_inGamma0 hγ
    have hspec := S.hSmoothed_conjugate_gradient_spec hμh hγ hpos
    have hKad : S.K.adjoint = ContinuousLinearMap.id ℝ (Euc q) := by
      rw [hK, ContinuousLinearMap.adjoint_id]
    have hphi_eq : ∀ y : Euc q,
        TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y =
          (S.phiGammaReal γ y : EReal) := by
      intro y
      have hne_top : TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y ≠ ⊤ :=
        hspec.1 y
      have hne_bot : TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y ≠ ⊥ :=
        hsg.fenchelConjugate.ne_bot y
      have hcoe := (EReal.coe_toReal hne_top hne_bot).symm
      have hpg : S.phiGamma γ y =
          TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y := by
        rw [phiGamma_apply, hKad, ContinuousLinearMap.id_apply]
      rw [phiGammaReal, hpg]
      exact hcoe
    have hbi := VariationalAnalysis.InGamma0.biconjugate_eq hsg
    have hbi_u := congrFun hbi u
    rw [TauCeti.fenchelConjugate_apply] at hbi_u
    have hsm_top : S.hSmoothed γ u ≠ ⊤ := by
      rw [hSmoothed_apply]
      exact (EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mpr hu
    have hsm_bot : S.hSmoothed γ u ≠ ⊥ := hsg.ne_bot u
    have hle_all : ∀ y : Euc q, ⟪u, y⟫ - S.phiGammaReal γ y ≤ (S.hSmoothed γ u).toReal := by
      intro y
      have hsup : ((innerₗ (Euc q) y u : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) y ≤ S.hSmoothed γ u := by
        rw [← hbi_u]
        exact le_iSup (fun z : Euc q ↦ ((innerₗ (Euc q) z u : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) z) y
      rw [hphi_eq y, innerₗ_apply_apply, real_inner_comm,
        ← EReal.coe_toReal hsm_top hsm_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsup
      exact hsup
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < ‖u‖ - Mh := sub_pos.mpr hlt
    have hu_pos : 0 < ‖u‖ := hMh0.trans_lt hlt
    have hden_pos : 0 < ‖u‖ * (‖u‖ - Mh) := mul_pos hu_pos hdiff_pos
    let t : ℝ :=
      max 0 (((S.hSmoothed γ u).toReal + S.phiGammaReal γ 0 + 1) / (‖u‖ * (‖u‖ - Mh)))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht_ge :
        ((S.hSmoothed γ u).toReal + S.phiGammaReal γ 0 + 1) / (‖u‖ * (‖u‖ - Mh)) ≤ t :=
      le_max_right _ _
    have hmul :
        (S.hSmoothed γ u).toReal + S.phiGammaReal γ 0 + 1 ≤ t * (‖u‖ * (‖u‖ - Mh)) := by
      rwa [div_le_iff₀ hden_pos] at ht_ge
    have hcontr := hle_all (t • u)
    have hnorm_y : ‖t • u‖ = t * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
    have hinn_y : ⟪u, t • u⟫ = t * ‖u‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hphi_y := hlip' (t • u)
    rw [hnorm_y] at hphi_y
    rw [hinn_y] at hcontr
    have hring : t * ‖u‖ ^ 2 - Mh * (t * ‖u‖) = t * (‖u‖ * (‖u‖ - Mh)) := by ring
    linarith

/-- **Lemma A.1 (`le:psi_eta_pro1`) (a), full equivalence for $K = \mathrm{id}$**:
when $m = q$ and $K = \mathrm{id}_{\mathbb{R}^q}$ (with $M_h \ge 0$, $\gamma \ge 0$, and
$\mu_h + \gamma > 0$), $\mathrm{dom}(h)$ is bounded by $M_h$ if and only if $\phi_\gamma$ is
$(M_h \|K\|)$-Lipschitz. -/
theorem phiGammaReal_lipschitz_iff_of_id {p q n : ℕ} (S : NLSetup p q q n)
    (hK : S.K = ContinuousLinearMap.id ℝ (Euc q))
    {μh Mh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) :
    (∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) ↔
      (∀ v₁ v₂ : Euc q,
        |S.phiGammaReal γ v₁ - S.phiGammaReal γ v₂| ≤ (Mh * ‖S.K‖) * ‖v₁ - v₂‖) :=
  ⟨fun hMh v₁ v₂ ↦ S.phiGammaReal_lipschitz hμh hMh hγ hpos v₁ v₂,
   fun hlip ↦ S.dom_h_bounded_of_phiGammaReal_lipschitz_of_id hK hμh hMh0 hγ hpos hlip⟩

/-- **Lemma A.1 (`le:psi_eta_pro1`) (b)**: $\phi_\gamma$ is $L_{\phi_\gamma}$-smooth with
$L_{\phi_\gamma} = \|K\|^2 / (\mu_h + \gamma)$. -/
theorem phiGammaReal_hasLipschitzGrad {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) :
    TauCeti.HasLipschitzGrad (‖S.K‖ ^ 2 / (μh + γ)) (S.phiGammaReal γ) (S.gradPhiGamma γ) := by
  have hspec := S.hSmoothed_conjugate_gradient_spec hμh hγ hpos
  refine ⟨by positivity, S.phiGammaReal_hasFDerivAt hμh hγ hpos, fun v₁ v₂ ↦ ?_⟩
  have hlip := hspec.2.2.1.lipschitz (S.K.adjoint v₁) (S.K.adjoint v₂)
  calc ‖S.gradPhiGamma γ v₁ - S.gradPhiGamma γ v₂‖
      = ‖S.K (S.uStarGamma γ v₁ - S.uStarGamma γ v₂)‖ := by
          simp only [gradPhiGamma, map_sub]
    _ ≤ ‖S.K‖ * ‖S.uStarGamma γ v₁ - S.uStarGamma γ v₂‖ := S.K.le_opNorm _
    _ ≤ ‖S.K‖ * ((μh + γ)⁻¹ * ‖S.K.adjoint v₁ - S.K.adjoint v₂‖) :=
          mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    _ = ‖S.K‖ * ((μh + γ)⁻¹ * ‖S.K.adjoint (v₁ - v₂)‖) := by rw [map_sub]
    _ ≤ ‖S.K‖ * ((μh + γ)⁻¹ * (‖S.K.adjoint‖ * ‖v₁ - v₂‖)) := by
          gcongr; exact S.K.adjoint.le_opNorm _
    _ = ‖S.K‖ ^ 2 / (μh + γ) * ‖v₁ - v₂‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- **Lemma A.1 (`le:psi_eta_pro1`) (c), lower bound**: $\phi_\gamma(v) \le \phi_0(v)$. -/
theorem phiGamma_le_phi0 {γ : ℝ} (hγ : 0 ≤ γ) (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u)
    (v : Euc m) : S.phiGamma γ v ≤ S.phi0 v := by
  rw [phiGamma_apply, phi0_apply, TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_le fun u ↦ le_iSup_of_le u ?_
  rcases eq_or_ne (S.h u) ⊤ with hu | hu
  · simp only [hSmoothed_apply, hu]
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
  · have hbu : 0 ≤ γ * S.b u := mul_nonneg hγ (hb_nonneg u hu)
    have hsm : S.h u ≤ S.hSmoothed γ u := by
      simp only [hSmoothed_apply]
      rw [← EReal.coe_toReal hu (S.hh.ne_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    exact EReal.sub_le_sub le_rfl hsm

/-- **Lemma A.1 (`le:psi_eta_pro1`) (c), upper bound**:
$\phi_0(v) \le \phi_\gamma(v) + \gamma B_{\phi_0}$. -/
theorem phi0_le_phiGamma_add {γ Bphi0 : ℝ} (hγ : 0 ≤ γ)
    (hb_bd : ∀ u : Euc q, S.h u ≠ ⊤ → S.b u ≤ Bphi0) (v : Euc m) :
    S.phi0 v ≤ S.phiGamma γ v + ((γ * Bphi0 : ℝ) : EReal) := by
  rw [phi0_apply, phiGamma_apply]
  refine TauCeti.fenchelConjugate_le (innerₗ (Euc q)) fun u ↦ ?_
  rcases eq_or_ne (S.h u) ⊤ with hu | hu
  · simp [hu]
  · have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γ) u (S.K.adjoint v)
    have hbu : γ * S.b u ≤ γ * Bphi0 := mul_le_mul_of_nonneg_left (hb_bd u hu) hγ
    have hle_rhs : ((innerₗ (Euc q) u (S.K.adjoint v) : ℝ) : EReal) - S.h u ≤
        ((innerₗ (Euc q) u (S.K.adjoint v) : ℝ) : EReal) - S.hSmoothed γ u +
          ((γ * Bphi0 : ℝ) : EReal) := by
      simp only [hSmoothed_apply]
      rw [← EReal.coe_toReal hu (S.hh.ne_bot u), ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    exact hle_rhs.trans (add_le_add_left h1 ((γ * Bphi0 : ℝ) : EReal))

theorem phiGamma_antitone {γ γHat : ℝ} (_hγ : 0 ≤ γ) (hγle : γ ≤ γHat)
    (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u) (v : Euc m) :
    S.phiGamma γHat v ≤ S.phiGamma γ v := by
  rw [phiGamma_apply, phiGamma_apply, TauCeti.fenchelConjugate_apply,
    TauCeti.fenchelConjugate_apply]
  refine iSup_le fun u ↦ le_iSup_of_le u ?_
  rcases eq_or_ne (S.h u) ⊤ with hu | hu
  · simp only [hSmoothed_apply, hu]
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
    exact bot_le
  · have hsm : S.hSmoothed γ u ≤ S.hSmoothed γHat u := by
      simp only [hSmoothed_apply]
      rw [← EReal.coe_toReal hu (S.hh.ne_bot u), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      nlinarith [hb_nonneg u hu]
    exact EReal.sub_le_sub le_rfl hsm

/-- **Lemma A.1 (`le:psi_eta_pro1`) (d)**: for $\hat{\gamma} \ge \gamma \ge 0$ with
$\mu_h + \gamma > 0$, Lean proves the sharper bound
$\phi_\gamma(v) \le \phi_{\hat{\gamma}}(v) + (\hat{\gamma} - \gamma) b(u_\gamma^*(v))$
(from which $\phi_\gamma(v) \le \phi_{\hat{\gamma}}(v) + (\hat{\gamma} - \gamma) B_{\phi_0}$
follows immediately when $\hat{\gamma} \ge \gamma$ via `(uStarGamma_isMax ...).1` since
$b(u) \le B_{\phi_0}$ on $\mathrm{dom}(h)$). -/
theorem phiGamma_le_add_diff_b {μh γ γHat : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) (v : Euc m) :
    S.phiGamma γ v ≤
      S.phiGamma γHat v + (((γHat - γ) * S.b (S.uStarGamma γ v) : ℝ) : EReal) := by
  have hmax := S.uStarGamma_isMax hμh hγ hpos v
  set uStar := S.uStarGamma γ v
  have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc q)) (S.hSmoothed γHat) uStar
    (S.K.adjoint v)
  rw [← phiGamma_apply] at h1
  rw [hmax.2.1]
  have heq : ((⟪v, S.K uStar⟫ : ℝ) : EReal) - S.hSmoothed γ uStar =
      (((innerₗ (Euc q) uStar (S.K.adjoint v) : ℝ) : EReal) - S.hSmoothed γHat uStar) +
        (((γHat - γ) * S.b uStar : ℝ) : EReal) := by
    simp only [hSmoothed_apply, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (S.K uStar) v, ← EReal.coe_toReal hmax.1 (S.hh.ne_bot uStar),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    ring
  rw [heq]
  exact add_le_add_left h1 (((γHat - γ) * S.b uStar : ℝ) : EReal)

/-- **Assumption A.1** (`\ref{as:A1}`): component maps $F_i$ have $L_{F_i}$-Lipschitz Fréchet
derivatives `JComp i : Euc p → (Euc p →L[ℝ] Euc m)`, $M_{F_i}$-bounded Jacobians (and hence
$M_{F_i}$-Lipschitz $F_i$), and finite-sum Jacobian variance bounded by $\sigma_J^2$. -/
structure AssumptionA1 (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m))
    (LFcomp MFcomp : Fin n → ℝ) (sigmaJ : ℝ) : Prop where
  LF_nonneg : ∀ i, 0 ≤ LFcomp i
  MF_nonneg : ∀ i, 0 ≤ MFcomp i
  sigmaJ_pos : 0 < sigmaJ
  hasFDerivAt : ∀ i w, HasFDerivAt (S.FComp i) (JComp i w) w
  J_lipschitz : ∀ i w₁ w₂, ‖JComp i w₁ - JComp i w₂‖ ≤ LFcomp i * ‖w₁ - w₂‖
  J_bounded : ∀ i w, ‖JComp i w‖ ≤ MFcomp i
  variance_bound : ∀ w : Euc p,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖JComp i w - ((n : ℝ)⁻¹) • ∑ j : Fin n, JComp j w‖ ^ 2 ≤
      sigmaJ ^ 2

namespace AssumptionA1

variable {S} {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
  {LFcomp MFcomp : Fin n → ℝ} {sigmaJ : ℝ}

/-- Average Jacobian $J_F(w) := \frac{1}{n} \sum_{i=1}^n J_i(w)$. -/
def JAvg (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (w : Euc p) : Euc p →L[ℝ] Euc m :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, JComp i w

@[grind =]
theorem JAvg_apply (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (w : Euc p) :
    JAvg JComp w = ((n : ℝ)⁻¹) • ∑ i : Fin n, JComp i w := by rfl

/-- Maximum Lipschitz modulus $M_F := \max_i M_{F_i}$ (`\eqref{eq:MF_and_LF}`). -/
@[expose] def MFMax (MFcomp : Fin n → ℝ) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ MFcomp

/-- Maximum Jacobian Lipschitz modulus $L_F := \max_i L_{F_i}$ (`\eqref{eq:MF_and_LF}`). -/
@[expose] def LFMax (LFcomp : Fin n → ℝ) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ LFcomp

theorem le_MFMax (hn : 0 < n) (i : Fin n) : MFcomp i ≤ MFMax MFcomp hn :=
  Finset.le_sup' MFcomp (Finset.mem_univ i)

theorem le_LFMax (hn : 0 < n) (i : Fin n) : LFcomp i ≤ LFMax LFcomp hn :=
  Finset.le_sup' LFcomp (Finset.mem_univ i)

theorem MFMax_nonneg (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) :
    0 ≤ MFMax MFcomp S.hn :=
  (hA1.MF_nonneg ⟨0, S.hn⟩).trans (le_MFMax S.hn ⟨0, S.hn⟩)

theorem LFMax_nonneg (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) :
    0 ≤ LFMax LFcomp S.hn :=
  (hA1.LF_nonneg ⟨0, S.hn⟩).trans (le_LFMax S.hn ⟨0, S.hn⟩)

theorem hasFDerivAt_FAvg (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) (w : Euc p) :
    HasFDerivAt S.FAvg (JAvg JComp w) w := by
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
    fun i _ ↦ hA1.hasFDerivAt i w
  exact hsum.const_smul ((n : ℝ)⁻¹)

theorem FComp_lipschitz (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) (i : Fin n)
    (w₁ w₂ : Euc p) : ‖S.FComp i w₁ - S.FComp i w₂‖ ≤ MFMax MFcomp S.hn * ‖w₁ - w₂‖ := by
  have hbd : ∀ z ∈ univ, ‖JComp i z‖ ≤ MFMax MFcomp S.hn := fun z _ ↦
    (hA1.J_bounded i z).trans (le_MFMax S.hn i)
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hA1.hasFDerivAt i z).hasFDerivWithinAt) hbd (mem_univ w₂) (mem_univ w₁)

theorem FAvg_lipschitz (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) (w₁ w₂ : Euc p) :
    ‖S.FAvg w₁ - S.FAvg w₂‖ ≤ MFMax MFcomp S.hn * ‖w₁ - w₂‖ := by
  have hbd : ∀ z ∈ univ, ‖JAvg JComp z‖ ≤ MFMax MFcomp S.hn := fun z _ ↦ by
    calc ‖((n : ℝ)⁻¹) • ∑ i : Fin n, JComp i z‖
        ≤ |(n : ℝ)⁻¹| * ∑ i : Fin n, ‖JComp i z‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, MFMax MFcomp S.hn := by
          rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact Finset.sum_le_sum fun i _ ↦ (hA1.J_bounded i z).trans (le_MFMax S.hn i)
      _ = MFMax MFcomp S.hn := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn.ne'
          field_simp [hn0]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hA1.hasFDerivAt_FAvg z).hasFDerivWithinAt) hbd (mem_univ w₂) (mem_univ w₁)

theorem JAvg_lipschitz (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) (w₁ w₂ : Euc p) :
    ‖JAvg JComp w₁ - JAvg JComp w₂‖ ≤ LFMax LFcomp S.hn * ‖w₁ - w₂‖ := by
  rw [JAvg, JAvg, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (JComp i w₁ - JComp i w₂)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖JComp i w₁ - JComp i w₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (LFMax LFcomp S.hn * ‖w₁ - w₂‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
        exact (hA1.J_lipschitz i w₁ w₂).trans
          (mul_le_mul_of_nonneg_right (le_LFMax S.hn i) (norm_nonneg _))
    _ = LFMax LFcomp S.hn * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn.ne'
        field_simp [hn0]

theorem JAvg_bounded (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ) (w : Euc p) :
    ‖JAvg JComp w‖ ≤ MFMax MFcomp S.hn := by
  rw [JAvg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, JComp i w‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖JComp i w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, MFMax MFcomp S.hn := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (hA1.J_bounded i w).trans (le_MFMax S.hn i)) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = MFMax MFcomp S.hn := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn.ne'
        field_simp [hn0]

end AssumptionA1

/-- Smoothed upper-level function $\Phi_\gamma(w) := \phi_\gamma(F(w))$
(`\eqref{eq:smoothed_com_opt_prob}`). -/
@[expose] def PhiGamma (γ : ℝ) (w : Euc p) : ℝ := S.phiGammaReal γ (S.FAvg w)

theorem PhiGamma_apply (γ : ℝ) (w : Euc p) :
    S.PhiGamma γ w = S.phiGammaReal γ (S.FAvg w) := by rfl

/-- Smoothed total objective $\Psi_\gamma(w) := \Phi_\gamma(w) + f(w)$
(`\eqref{eq:smoothed_com_opt_prob}`). -/
@[expose] def PsiGamma (γ : ℝ) (w : Euc p) : EReal := (S.PhiGamma γ w : EReal) + S.f w

/-- Hyper-gradient $\nabla\Phi_\gamma(w) := J_F(w)^\top \nabla\phi_\gamma(F(w))$
(`\eqref{eq:grad_phi_gamma}`). -/
def gradPhiGammaUpper (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (w : Euc p) :
    Euc p :=
  (AssumptionA1.JAvg JComp w).adjoint (S.gradPhiGamma γ (S.FAvg w))

@[grind =]
theorem gradPhiGammaUpper_apply (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ)
    (w : Euc p) :
    S.gradPhiGammaUpper JComp γ w =
      (AssumptionA1.JAvg JComp w).adjoint (S.gradPhiGamma γ (S.FAvg w)) := by rfl

/-- **Lemma A.2 (`le:smoothness_of_phi`)**: Smoothness of $\Phi_\gamma$ for $\gamma \ge 0$ with
$\mu_h + \gamma > 0$: $\Phi_\gamma$ has $L_{\Phi_\gamma}$-Lipschitz gradient `gradPhiGammaUpper`,
where $L_{\Phi_\gamma} := M_h \|K\| L_F + M_F^2 \|K\|^2 / (\mu_h + \gamma)$. -/
theorem PhiGamma_hasLipschitzGrad {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (_hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) :
    let LPhi : ℝ :=
      Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
        AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)
    TauCeti.HasLipschitzGrad LPhi (S.PhiGamma γ) (S.gradPhiGammaUpper JComp γ) := by
  intro LPhi
  have hMF0 := hA1.MFMax_nonneg
  have hLF0 := hA1.LFMax_nonneg
  have hLPhi0 : 0 ≤ LPhi := by positivity
  have hPhi_smooth := S.phiGammaReal_hasLipschitzGrad hμh hγ hpos
  refine ⟨hLPhi0, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hcomp := (hPhi_smooth.hasFDerivAt (S.FAvg w)).comp w (hA1.hasFDerivAt_FAvg w)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, gradPhiGammaUpper]
    exact (ContinuousLinearMap.adjoint_inner_left (AssumptionA1.JAvg JComp w) v
      (S.gradPhiGamma γ (S.FAvg w))).symm
  · set J1 := AssumptionA1.JAvg JComp w₁
    set J2 := AssumptionA1.JAvg JComp w₂
    set g1 := S.gradPhiGamma γ (S.FAvg w₁)
    set g2 := S.gradPhiGamma γ (S.FAvg w₂)
    have hsplit : J1.adjoint g1 - J2.adjoint g2 =
        (J1 - J2).adjoint g1 + J2.adjoint (g1 - g2) := by
      simp only [map_sub, sub_apply]
      abel
    have ht1 :
        ‖(J1 - J2).adjoint g1‖ ≤ Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn * ‖w₁ - w₂‖ := by
      calc ‖(J1 - J2).adjoint g1‖
          ≤ ‖(J1 - J2).adjoint‖ * ‖g1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖J1 - J2‖ * ‖g1‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (AssumptionA1.LFMax LFcomp S.hn * ‖w₁ - w₂‖) * (Mh * ‖S.K‖) :=
              mul_le_mul (hA1.JAvg_lipschitz w₁ w₂) (S.gradPhiGamma_norm_le hμh hMh hγ hpos _)
                (norm_nonneg _) (mul_nonneg hLF0 (norm_nonneg _))
        _ = Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn * ‖w₁ - w₂‖ := by ring
    have ht2 : ‖J2.adjoint (g1 - g2)‖ ≤
        AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) * ‖w₁ - w₂‖ := by
      calc ‖J2.adjoint (g1 - g2)‖
          ≤ ‖J2.adjoint‖ * ‖g1 - g2‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖J2‖ * ‖g1 - g2‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ AssumptionA1.MFMax MFcomp S.hn *
              (‖S.K‖ ^ 2 / (μh + γ) * ‖S.FAvg w₁ - S.FAvg w₂‖) :=
              mul_le_mul (hA1.JAvg_bounded w₂) (hPhi_smooth.lipschitz _ _) (norm_nonneg _) hMF0
        _ ≤ AssumptionA1.MFMax MFcomp S.hn *
              (‖S.K‖ ^ 2 / (μh + γ) * (AssumptionA1.MFMax MFcomp S.hn * ‖w₁ - w₂‖)) := by
              gcongr; exact hA1.FAvg_lipschitz w₁ w₂
        _ = AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) * ‖w₁ - w₂‖ := by ring
    calc ‖S.gradPhiGammaUpper JComp γ w₁ - S.gradPhiGammaUpper JComp γ w₂‖
        = ‖(J1 - J2).adjoint g1 + J2.adjoint (g1 - g2)‖ := by rw [← hsplit]; rfl
      _ ≤ ‖(J1 - J2).adjoint g1‖ + ‖J2.adjoint (g1 - g2)‖ := norm_add_le _ _
      _ ≤ LPhi * ‖w₁ - w₂‖ := by dsimp only [LPhi]; linarith

end NLSetup

end NLSetupAndSmoothing

end Papers.arxiv_2410_22297
