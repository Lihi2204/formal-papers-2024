module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.CompositeConditionalGradient
public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.CuttingPlane
public import Papers.arxiv_2412_00585.PrimalDualProxBundle
public import Papers.arxiv_2412_00585.ProxConjugate

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Duality Between Primal-Dual Cutting-Plane and Conditional Gradient Methods

Formalizes Sections 3–3.2 and Appendix A Lemma A.1 of `arXiv:2412.00585` under standard Lean
axioms: Beck's composite conditional-gradient descent inequality, the dual proximal problem and
Wolfe gap, Algorithm 4 (CG), one-cut PDCP–CG duality, the Wolfe gap primal-dual identity, the
fundamental CG descent inequality, and convergence of CG with standard, adaptive, and exact
line-search step sizes. Section 3.3 two-cuts and multi-cuts CG variants are formalized in
`Papers/arxiv_2412_00585/ConditionalGradientVariants.lean`.

## Main declarations

* `Papers.arxiv_2412_00585.beck_fw_basic_le`: Beck's composite conditional-gradient descent
  inequality.
* `Papers.arxiv_2412_00585.dualSmoothPart`, `Papers.arxiv_2412_00585.dualObjective`,
  `Papers.arxiv_2412_00585.dualGradNeg`, `Papers.arxiv_2412_00585.dualWolfeGap`,
  `Papers.arxiv_2412_00585.IsCgRun`: dual objective `\psi`, Wolfe gap `S`, and Algorithm 4.
* `Papers.arxiv_2412_00585.oneCutModel`,
  `Papers.arxiv_2412_00585.f_subgrad_isMin_cgSubproblem`,
  `Papers.arxiv_2412_00585.pdcp_oneCut_cg_duality`: one-cut bundle scheme and Theorem 3.1
  PDCP–CG duality.
* `Papers.arxiv_2412_00585.dualWolfeGap_eq_proxObjective_add_dualObjective`,
  `Papers.arxiv_2412_00585.toReal_dualWolfeGap_eq_proxObjective_add_dualObjective`: Wolfe gap
  equals the primal-dual gap.
* `Papers.arxiv_2412_00585.cg_fundamental_le`,
  `Papers.arxiv_2412_00585.cg_fundamental_step_le`: fundamental CG descent inequality.
* `Papers.arxiv_2412_00585.cgPrimalAux`, `Papers.arxiv_2412_00585.cg_converge_rate`,
  `Papers.arxiv_2412_00585.cg_converge_rate_of_oracle`: auxiliary primal sequence `u_j` and
  primal-dual CG convergence.
* `Papers.arxiv_2412_00585.cgAdaptiveStep`,
  `Papers.arxiv_2412_00585.IsCgExactLineSearchStep`,
  `Papers.arxiv_2412_00585.cg_adaptive_or_lineSearch_dominates`,
  `Papers.arxiv_2412_00585.cg_adaptive_or_lineSearch_converge`,
  `Papers.arxiv_2412_00585.cg_adaptive_or_lineSearch_converge_of_oracle`: adaptive and exact
  line-search step-size dominance and convergence.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`): Sections 3–3.2 and Appendix A Lemma A.1.

## Formalization Notes

* In `\label{thm:duality}`, when `f` is nonsmooth
  the minimizer set `\mathrm{Argmin}_z \{-\langle x_j, z \rangle + f^*(z)\} = \partial f(x_j)` can
  contain multiple points, so `f'(x_j) \in \mathrm{Argmin}` holds unconditionally (and every
  minimizer lies in `\partial f(x_j)`), while `f'(x_j) = \bar z_j` and the subgradient bound
  `\|\bar z_j\| \le M` needed in `\label{thm:CG-converge}` and `\label{subsec:new GBM}` require
  either `\|\bar z_j\| \le M` directly or the oracle selection `\bar z_j = f'(x_j)` (discharged
  automatically in `cg_converge_rate_of_oracle` and `cg_adaptive_or_lineSearch_converge_of_oracle`).
  See `README.md#formalization-notes` (Erratum 5) and `Errata.lean`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace TauCeti

/-- Compatibility alias for `PaperLib.Optimization.IsLipschitzGradOn`. -/
abbrev IsLipschitzGradOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) (C : Set E) : Prop :=
  PaperLib.Optimization.IsLipschitzGradOn L f g C

end TauCeti

namespace Papers.arxiv_2412_00585

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma coe_max_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

section HilbertBase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma innerSL_toLinearMap_eq_innerₗ (v : H) : (innerSL ℝ v).toLinearMap = innerₗ H v := by
  ext w; simp

private lemma isClosedConvex_affine (c : ℝ) (s : H) :
    IsClosedConvex (fun u : H ↦ ((c + ⟪s, u⟫ : ℝ) : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hp ha; have h2 := mul_le_mul_of_nonneg_left hq hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  · exact (EReal.continuous_coe_iff.mpr
      (continuous_const.add (innerSL ℝ s).continuous)).lowerSemicontinuous

private lemma mem_subdifferential_affine_iff (c : ℝ) (s u v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun w : H ↦ ((c + ⟪s, w⟫ : ℝ) : EReal)) u ↔
      v = s := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 : ∀ w : H, ⟪w, v - s⟫ ≤ 0 := fun w ↦ by
      have hw := h (u + w); simp only [innerₗ_apply_apply, add_sub_cancel_left] at hw
      rw [inner_add_right] at hw; rw [inner_sub_right, real_inner_comm s w]; linarith
    have hnorm : ‖v - s‖ ^ 2 ≤ 0 := by
      have := h0 (v - s); rwa [real_inner_self_eq_norm_sq] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - s)]))
  · rintro rfl w; simp only [innerₗ_apply_apply]
    have hw : w = u + (w - u) := by abel
    conv_rhs => rw [hw]
    rw [inner_add_right, real_inner_comm (w - u) v]; linarith

private lemma isMin_pdcpModelVal_of_subdiff {Γ h : H → EReal} {lam : ℝ} {x₀ x_j z_j : H}
    (hs : z_j ∈ TauCeti.subdifferential (innerₗ H) Γ x_j)
    (hns : -z_j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x_j) (u : H) :
    pdcpModelVal Γ h lam x₀ x_j ≤ pdcpModelVal Γ h lam x₀ u := by
  rw [pdcpModelVal_def, pdcpModelVal_def]
  have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hs u
  have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hns u
  have h1b := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hs
  have h1t := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs
  have h2b := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hns
  have h2t := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hns
  have hΓub := ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨h1b, EReal.coe_ne_bot _⟩) h1
  have hpub := ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨h2b, EReal.coe_ne_bot _⟩) h2
  rcases eq_or_ne (Γ u) ⊤ with hΓu | hΓu
  · rw [hΓu, EReal.top_add_of_ne_bot hpub]; exact le_top
  · rcases eq_or_ne (proxRegularizer h lam x₀ u) ⊤ with hpu | hpu
    · rw [hpu, EReal.add_top_of_ne_bot hΓub]; exact le_top
    · rw [← EReal.coe_toReal h1t h1b, ← EReal.coe_toReal hΓu hΓub, ← EReal.coe_add,
        EReal.coe_le_coe_iff, innerₗ_apply_apply] at h1
      rw [← EReal.coe_toReal h2t h2b, ← EReal.coe_toReal hpu hpub, ← EReal.coe_add,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_neg_right] at h2
      rw [← EReal.coe_toReal h1t h1b, ← EReal.coe_toReal h2t h2b, ← EReal.coe_toReal hΓu hΓub,
        ← EReal.coe_toReal hpu hpub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-! ### Appendix A Lemma A.1: Beck's composite conditional-gradient inequality (`lem:Beck-FW`) -/

/-- Beck's fundamental composite conditional-gradient descent inequality (`lem:Beck-FW`,
eqs. `eq:Beck` and `ineq:Beck-basic`). -/
theorem beck_fw_basic_le {f g : H → EReal} {grad : H → H} {L_f t : ℝ} {x p : H}
    (hf : IsClosedConvex f) (hg : IsClosedConvex g)
    (hdom : {u : H | g u ≠ ⊤} ⊆ {u : H | f u ≠ ⊤})
    (hsmooth : TauCeti.IsLipschitzGradOn L_f (fun u ↦ (f u).toReal) grad {u : H | f u ≠ ⊤})
    (hx : g x ≠ ⊤) (hp : g p ≠ ⊤)
    (hmin : ∀ u : H, ((⟪p, grad x⟫ : ℝ) : EReal) + g p ≤ ((⟪u, grad x⟫ : ℝ) : EReal) + g u)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (f (x + t • (p - x)) + g (x + t • (p - x))).toReal ≤
      (f x + g x).toReal -
        t * (Optimization.compositeWolfeGap
          (fun w ↦ (innerSL ℝ (grad w)).toLinearMap) g x).toReal +
        t ^ 2 * L_f / 2 * ‖p - x‖ ^ 2 := by
  have horacle : ∀ u : H, ((⟪grad x, p⟫ : ℝ) : EReal) + g p ≤
      ((⟪grad x, u⟫ : ℝ) : EReal) + g u := fun u ↦ by simpa only [real_inner_comm] using hmin u
  have hdesc := Optimization.compositeObj_add_smul_sub_le_of_isLipschitzGradOn hg.ne_bot
    hg.convex_epigraph (hsmooth.subset hdom) hx hp horacle ht
  have hw := Optimization.apply_add_smul_sub_ne_top hg.convex_epigraph hx hp ht
  have hlin : (fun w ↦ (innerSL ℝ (grad w)).toLinearMap) = fun w ↦ innerₗ H (grad w) :=
    funext fun w ↦ innerSL_toLinearMap_eq_innerₗ (grad w)
  rw [hlin, EReal.toReal_add (hdom hw) (hf.ne_bot _) hw (hg.ne_bot _),
    EReal.toReal_add (hdom hx) (hf.ne_bot _) hx (hg.ne_bot _)]
  simpa only [TauCeti.compositeObj_def] using hdesc

/-! ### Dual proximal objective, Wolfe gap, and bundle/CG definitions -/

/-- Real-valued smooth dual component `z ↦ ((h^\lambda)^*(-z)).toReal` (`eq:dual`). -/
def dualSmoothPart (h : H → EReal) (lam : ℝ) (x₀ z : H) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-z)).toReal

/-- Defining formula for `dualSmoothPart`. -/
theorem dualSmoothPart_def (h : H → EReal) (lam : ℝ) (x₀ z : H) :
    dualSmoothPart h lam x₀ z =
      (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-z)).toReal := by rfl

/-- Dual proximal objective `\psi(z) = (h^\lambda)^*(-z) + f^*(z)` (`eq:dual`). -/
def dualObjective (f h : H → EReal) (lam : ℝ) (x₀ z : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-z) +
    TauCeti.fenchelConjugate (innerₗ H) f z

/-- Defining formula for `dualObjective`. -/
theorem dualObjective_def (f h : H → EReal) (lam : ℝ) (x₀ z : H) :
    dualObjective f h lam x₀ z =
      TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-z) +
        TauCeti.fenchelConjugate (innerₗ H) f z := by rfl

/-- Proximal vector `\nabla (h^\lambda)^*(-z) = \mathrm{prox}_{\lambda h}(x_0 - \lambda z)`.
The Fréchet gradient of `z ↦ (h^\lambda)^*(-z)` is `-dualGradNeg h lam x₀ z`. -/
def dualGradNeg (h : H → EReal) (lam : ℝ) (x₀ z : H) : H :=
  VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z)

/-- Defining formula for `dualGradNeg`. -/
theorem dualGradNeg_def (h : H → EReal) (lam : ℝ) (x₀ z : H) :
    dualGradNeg h lam x₀ z = VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z) := by
  rfl

/-- Dual Wolfe gap `S(w)` for the dual proximal problem (`eq:Wolfe`). -/
def dualWolfeGap (f h : H → EReal) (lam : ℝ) (x₀ w : H) : EReal :=
  Optimization.compositeWolfeGap
    (fun z ↦ (innerSL ℝ (-dualGradNeg h lam x₀ z)).toLinearMap)
    (TauCeti.fenchelConjugate (innerₗ H) f) w

/-- Defining formula for `dualWolfeGap`. -/
theorem dualWolfeGap_def (f h : H → EReal) (lam : ℝ) (x₀ w : H) :
    dualWolfeGap f h lam x₀ w =
      Optimization.compositeWolfeGap
        (fun z ↦ (innerSL ℝ (-dualGradNeg h lam x₀ z)).toLinearMap)
        (TauCeti.fenchelConjugate (innerₗ H) f) w := by rfl

/-- Explicit supremum representation of `dualWolfeGap` matching `eq:Wolfe`. -/
theorem dualWolfeGap_eq_iSup (f h : H → EReal) (lam : ℝ) (x₀ w : H) :
    dualWolfeGap f h lam x₀ w =
      TauCeti.fenchelConjugate (innerₗ H) f w +
        ⨆ z : H, (((-⟪dualGradNeg h lam x₀ w, w - z⟫ : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) f z) := by
  rw [dualWolfeGap_def, Optimization.compositeWolfeGap_def]
  congr 1; refine iSup_congr fun z ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_neg_left]

/-- Execution trace of Algorithm 4 (`alg:CG`, eqs. `eq:bar-zj` and `eq:z+`). -/
def IsCgRun (f h : H → EReal) (lam : ℝ) (x₀ z₁ : H) (tau : ℕ → ℝ) (z zbar : ℕ → H) : Prop :=
  0 < lam ∧ TauCeti.fenchelConjugate (innerₗ H) f z₁ ≠ ⊤ ∧ z 1 = z₁ ∧
    ∀ j ≥ 1, tau j ∈ Icc (0 : ℝ) 1 ∧
      TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≠ ⊤ ∧
      (∀ w : H, ((-⟪dualGradNeg h lam x₀ (z j), zbar j⟫ : ℝ) : EReal) +
          TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
        ((-⟪dualGradNeg h lam x₀ (z j), w⟫ : ℝ) : EReal) +
          TauCeti.fenchelConjugate (innerₗ H) f w) ∧
      z (j + 1) = tau j • z j + (1 - tau j) • zbar j

/-- Defining formula for `IsCgRun`. -/
theorem isCgRun_def (f h : H → EReal) (lam : ℝ) (x₀ z₁ : H) (tau : ℕ → ℝ) (z zbar : ℕ → H) :
    IsCgRun f h lam x₀ z₁ tau z zbar =
      (0 < lam ∧ TauCeti.fenchelConjugate (innerₗ H) f z₁ ≠ ⊤ ∧ z 1 = z₁ ∧
        ∀ j ≥ 1, tau j ∈ Icc (0 : ℝ) 1 ∧
          TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≠ ⊤ ∧
          (∀ w : H, ((-⟪dualGradNeg h lam x₀ (z j), zbar j⟫ : ℝ) : EReal) +
              TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
            ((-⟪dualGradNeg h lam x₀ (z j), w⟫ : ℝ) : EReal) +
              TauCeti.fenchelConjugate (innerₗ H) f w) ∧
          z (j + 1) = tau j • z j + (1 - tau j) • zbar j) := by rfl

@[simp] theorem isCgRun_iff {f h : H → EReal} {lam : ℝ} {x₀ z₁ : H} {tau : ℕ → ℝ}
    {z zbar : ℕ → H} :
    IsCgRun f h lam x₀ z₁ tau z zbar ↔
      0 < lam ∧ TauCeti.fenchelConjugate (innerₗ H) f z₁ ≠ ⊤ ∧ z 1 = z₁ ∧
        ∀ j ≥ 1, tau j ∈ Icc (0 : ℝ) 1 ∧
          TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≠ ⊤ ∧
          (∀ w : H, ((-⟪dualGradNeg h lam x₀ (z j), zbar j⟫ : ℝ) : EReal) +
              TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
            ((-⟪dualGradNeg h lam x₀ (z j), w⟫ : ℝ) : EReal) +
              TauCeti.fenchelConjugate (innerₗ H) f w) ∧
          z (j + 1) = tau j • z j + (1 - tau j) • zbar j := by rw [isCgRun_def]

section CgProjections
variable {f h : H → EReal} {lam : ℝ} {x₀ z₁ : H} {tau : ℕ → ℝ} {z zbar : ℕ → H}

theorem IsCgRun.lam_pos (hr : IsCgRun f h lam x₀ z₁ tau z zbar) : 0 < lam :=
  (isCgRun_iff.mp hr).1
theorem IsCgRun.fstar_z₁_ne_top (hr : IsCgRun f h lam x₀ z₁ tau z zbar) :
    TauCeti.fenchelConjugate (innerₗ H) f z₁ ≠ ⊤ := (isCgRun_iff.mp hr).2.1
theorem IsCgRun.z_one (hr : IsCgRun f h lam x₀ z₁ tau z zbar) : z 1 = z₁ :=
  (isCgRun_iff.mp hr).2.2.1
theorem IsCgRun.tau_mem_Icc (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) :
    tau j ∈ Icc (0 : ℝ) 1 := ((isCgRun_iff.mp hr).2.2.2 j hj).1
theorem IsCgRun.fstar_zbar_ne_top (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) :
    TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≠ ⊤ := ((isCgRun_iff.mp hr).2.2.2 j hj).2.1
theorem IsCgRun.isMin_zbar (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) (w : H) :
    ((-⟪dualGradNeg h lam x₀ (z j), zbar j⟫ : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
      ((-⟪dualGradNeg h lam x₀ (z j), w⟫ : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ H) f w := ((isCgRun_iff.mp hr).2.2.2 j hj).2.2.1 w
theorem IsCgRun.z_succ (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) :
    z (j + 1) = tau j • z j + (1 - tau j) • zbar j := ((isCgRun_iff.mp hr).2.2.2 j hj).2.2.2

/-- Every iterate `z_j` of a CG run remains in `\mathrm{dom}\,f^*`. -/
theorem IsCgRun.fstar_z_ne_top (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) :
    TauCeti.fenchelConjugate (innerₗ H) f (z j) ≠ ⊤ := by
  induction j, hj using Nat.le_induction with
  | base => rw [hr.z_one]; exact hr.fstar_z₁_ne_top
  | succ k hk ih =>
    rw [hr.z_succ hk]
    exact Optimization.apply_smul_add_one_sub_smul_ne_top
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f) ih (hr.fstar_zbar_ne_top hk)
      (hr.tau_mem_Icc hk)

/-- Norm invariance along a CG run: if `‖z_1‖ ≤ M` and `∀ j ≥ 1, ‖\bar z_j‖ ≤ M`, then
`‖z_j‖ ≤ M` for all `j ≥ 1`. -/
theorem IsCgRun.norm_z_le {M : ℝ} (hr : IsCgRun f h lam x₀ z₁ tau z zbar) (hz₁ : ‖z₁‖ ≤ M)
    (hzbar : ∀ j ≥ 1, ‖zbar j‖ ≤ M) {j : ℕ} (hj : 1 ≤ j) : ‖z j‖ ≤ M := by
  induction j, hj using Nat.le_induction with
  | base => rw [hr.z_one]; exact hz₁
  | succ k hk ih =>
    rw [hr.z_succ hk]; have hτ := hr.tau_mem_Icc hk
    calc ‖tau k • z k + (1 - tau k) • zbar k‖
        ≤ ‖tau k • z k‖ + ‖(1 - tau k) • zbar k‖ := norm_add_le _ _
      _ = tau k * ‖z k‖ + (1 - tau k) * ‖zbar k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1,
            Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
      _ ≤ tau k * M + (1 - tau k) * M := add_le_add (mul_le_mul_of_nonneg_left ih hτ.1)
          (mul_le_mul_of_nonneg_left (hzbar k hk) (sub_nonneg.mpr hτ.2))
      _ = M := by ring

end CgProjections

/-- One-cut bundle model sequence (`eq:one-cut`): `\Gamma_1 = \ell_f(\cdot; x_0)` and
`\Gamma_{j+1} = \tau_j \Gamma_j + (1 - \tau_j) \ell_f(\cdot; x_j)` for `j ≥ 1`. -/
def oneCutModel (f : H → EReal) (f' : H → H) (x₀ : H) (tau : ℕ → ℝ) (x : ℕ → H) :
    ℕ → H → EReal
  | 0 => erealLinearization f f' x₀
  | 1 => erealLinearization f f' x₀
  | j + 2 => fun u ↦
      ((tau (j + 1) * (oneCutModel f f' x₀ tau x (j + 1) u).toReal +
        (1 - tau (j + 1)) * linearization f f' (x (j + 1)) u : ℝ) : EReal)

theorem oneCutModel_one (f : H → EReal) (f' : H → H) (x₀ : H) (tau : ℕ → ℝ) (x : ℕ → H) :
    oneCutModel f f' x₀ tau x 1 = erealLinearization f f' x₀ := by rfl

theorem oneCutModel_succ (f : H → EReal) (f' : H → H) (x₀ : H) (tau : ℕ → ℝ) (x : ℕ → H)
    {j : ℕ} (hj : 1 ≤ j) (u : H) :
    oneCutModel f f' x₀ tau x (j + 1) u =
      ((tau j * (oneCutModel f f' x₀ tau x j u).toReal +
        (1 - tau j) * linearization f f' (x j) u : ℝ) : EReal) := by
  cases j with | zero => omega | succ _ => rfl

/-- Auxiliary primal sequence `u_j` (`def:uj`): `u_1 = x_1` and
`u_{j+1} = \tau_j u_j + (1 - \tau_j) x_j` for `j ≥ 1`. -/
def cgPrimalAux (tau : ℕ → ℝ) (x : ℕ → H) : ℕ → H
  | 0 => x 1
  | 1 => x 1
  | j + 2 => tau (j + 1) • cgPrimalAux tau x (j + 1) + (1 - tau (j + 1)) • x (j + 1)

theorem cgPrimalAux_one (tau : ℕ → ℝ) (x : ℕ → H) : cgPrimalAux tau x 1 = x 1 := by rfl

theorem cgPrimalAux_succ (tau : ℕ → ℝ) (x : ℕ → H) {j : ℕ} (hj : 1 ≤ j) :
    cgPrimalAux tau x (j + 1) = tau j • cgPrimalAux tau x j + (1 - tau j) • x j := by
  cases j with | zero => omega | succ _ => rfl

/-- Adaptive CG weight `\alpha_j = \max\{0, 1 - S(z_j) / (\lambda \|z_j - \bar z_j\|^2)\}`
(`eq:alphaj`). -/
def cgAdaptiveStep (f h : H → EReal) (lam : ℝ) (x₀ z zbar : H) : ℝ :=
  Optimization.adaptiveCgWeight lam (dualWolfeGap f h lam x₀ z).toReal (‖z - zbar‖ ^ 2)

/-- Defining formula for `cgAdaptiveStep`. -/
theorem cgAdaptiveStep_def (f h : H → EReal) (lam : ℝ) (x₀ z zbar : H) :
    cgAdaptiveStep f h lam x₀ z zbar =
      Optimization.adaptiveCgWeight lam (dualWolfeGap f h lam x₀ z).toReal (‖z - zbar‖ ^ 2) := by
  rfl

/-- Exact line-search step-size condition (`eq:betaj`):
`\beta \in \mathrm{Argmin}\{\psi(\beta z + (1 - \beta)\bar z) : \beta \in [0, 1]\}`. -/
def IsCgExactLineSearchStep (f h : H → EReal) (lam : ℝ) (x₀ z zbar : H) (β : ℝ) : Prop :=
  β ∈ Icc (0 : ℝ) 1 ∧
    ∀ τ ∈ Icc (0 : ℝ) 1,
      dualObjective f h lam x₀ (β • z + (1 - β) • zbar) ≤
        dualObjective f h lam x₀ (τ • z + (1 - τ) • zbar)

/-- Defining formula for `IsCgExactLineSearchStep`. -/
theorem isCgExactLineSearchStep_def (f h : H → EReal) (lam : ℝ) (x₀ z zbar : H) (β : ℝ) :
    IsCgExactLineSearchStep f h lam x₀ z zbar β =
      (β ∈ Icc (0 : ℝ) 1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          dualObjective f h lam x₀ (β • z + (1 - β) • zbar) ≤
            dualObjective f h lam x₀ (τ • z + (1 - τ) • zbar)) := by rfl

@[simp] theorem isCgExactLineSearchStep_iff {f h : H → EReal} {lam : ℝ} {x₀ z zbar : H} {β : ℝ} :
    IsCgExactLineSearchStep f h lam x₀ z zbar β ↔
      β ∈ Icc (0 : ℝ) 1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          dualObjective f h lam x₀ (β • z + (1 - β) • zbar) ≤
            dualObjective f h lam x₀ (τ • z + (1 - τ) • zbar) := by
  rw [isCgExactLineSearchStep_def]

/-- Two-cuts bundle model `\max\{\bar\Gamma(\cdot), \ell_f(\cdot; x_{\mathrm{prev}})\}`
(`eq:tc`). -/
def twoCutModel (Γbar f : H → EReal) (f' : H → H) (x_prev u : H) : EReal :=
  max (Γbar u) (erealLinearization f f' x_prev u)

/-- Defining formula for `twoCutModel`. -/
theorem twoCutModel_def (Γbar f : H → EReal) (f' : H → H) (x_prev u : H) :
    twoCutModel Γbar f f' x_prev u = max (Γbar u) (erealLinearization f f' x_prev u) := by rfl

/-- Multi-cuts bundle model `\max\{\ell_f(\cdot; x_i) : i \in I\}` (`eq:mc`). -/
def multiCutModel (f : H → EReal) (f' : H → H) (I : Finset ℕ) (x : ℕ → H) (u : H) : EReal :=
  ⨆ i ∈ I, erealLinearization f f' (x i) u

/-- Defining formula for `multiCutModel`. -/
theorem multiCutModel_def (f : H → EReal) (f' : H → H) (I : Finset ℕ) (x : ℕ → H) (u : H) :
    multiCutModel f f' I x u = ⨆ i ∈ I, erealLinearization f f' (x i) u := by rfl

theorem multiCutModel_eq_coe_sup' (f : H → EReal) (f' : H → H) {I : Finset ℕ} (hI : I.Nonempty)
    (x : ℕ → H) (u : H) :
    multiCutModel f f' I x u =
      ((I.sup' hI (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal) := by
  rw [multiCutModel_def]
  apply le_antisymm
  · exact iSup₂_le fun i hi ↦ by
      rw [erealLinearization_def, EReal.coe_le_coe_iff]
      exact Finset.le_sup' (fun k ↦ linearization f f' (x k) u) hi
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hI (fun k ↦ linearization f f' (x k) u)
    rw [heq, ← erealLinearization_def]
    exact le_biSup (fun k ↦ erealLinearization f f' (x k) u) hi

end HilbertBase

/-! ### Complete Hilbert-space duality, Wolfe gap, and convergence theorems -/

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem h_dualGradNeg_ne_top {h : H → EReal} (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam)
    (x₀ z : H) : h (dualGradNeg h lam x₀ z) ≠ ⊤ := by
  rw [dualGradNeg_def]
  exact VariationalAnalysis.apply_proximalOp_ne_top hh.proper hh.convex_epigraph
    hh.lowerSemicontinuous (Real.toNNReal_pos.mpr hlam) (x₀ - lam • z)

theorem dualObjective_ne_bot {f h : H → EReal} (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ z : H) : dualObjective f h lam x₀ z ≠ ⊥ := by
  obtain ⟨u₀, hu₀⟩ := hf.exists_ne_top
  rw [dualObjective_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨fenchelConjugate_proxRegularizer_ne_bot hh hlam x₀ (-z),
      TauCeti.fenchelConjugate_ne_bot (innerₗ H) hu₀ z⟩

theorem dualObjective_ne_top_iff {f h : H → EReal} (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ z : H) :
    dualObjective f h lam x₀ z ≠ ⊤ ↔ TauCeti.fenchelConjugate (innerₗ H) f z ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hf.exists_ne_top
  rw [dualObjective_def, ereal_add_ne_top_iff
    (fenchelConjugate_proxRegularizer_ne_bot hh hlam x₀ (-z))
    (TauCeti.fenchelConjugate_ne_bot (innerₗ H) hu₀ z)]
  simp [fenchelConjugate_proxRegularizer_ne_top hh hlam x₀ (-z)]

theorem toReal_dualObjective {f h : H → EReal} (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ z : H) (hz : TauCeti.fenchelConjugate (innerₗ H) f z ≠ ⊤) :
    (dualObjective f h lam x₀ z).toReal =
      dualSmoothPart h lam x₀ z + (TauCeti.fenchelConjugate (innerₗ H) f z).toReal := by
  obtain ⟨u₀, hu₀⟩ := hf.exists_ne_top
  rw [dualObjective_def, dualSmoothPart_def,
    EReal.toReal_add (fenchelConjugate_proxRegularizer_ne_top hh hlam x₀ (-z))
      (fenchelConjugate_proxRegularizer_ne_bot hh hlam x₀ (-z))
      hz (TauCeti.fenchelConjugate_ne_bot (innerₗ H) hu₀ z)]

/-! ### Theorem 3.1: One-cut PDCP–CG duality (`thm:duality`, `eq:correspond`) -/

/-- Exact Fenchel–Moreau characterization of the CG linear minimization oracle (`eq:bar-zj`):
for `f \in \overline{\mathrm{Conv}}(H)`, `v ∈ \partial f(x)` iff `v` minimizes
`w ↦ -\langle x, w \rangle + f^*(w)`. -/
theorem mem_subdifferential_iff_isMin_cgSubproblem {f : H → EReal} (hf : IsClosedConvex f)
    (x v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) f x ↔
      TauCeti.fenchelConjugate (innerₗ H) f v ≠ ⊤ ∧
        ∀ w : H, ((-⟪x, v⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f v ≤
          ((-⟪x, w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f w := by
  obtain ⟨u₀, hu₀⟩ := hf.exists_ne_top
  have hflip : (innerₗ H).flip = innerₗ H := by ext a b; simp [innerₗ_apply_apply]
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ H).flip (TauCeti.fenchelConjugate (innerₗ H) f) x =
        f x := by
    rw [hflip]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph
      hf.lowerSemicontinuous hf.ne_bot) x
  have hbot : ∀ w, TauCeti.fenchelConjugate (innerₗ H) f w ≠ ⊥ :=
    fun w ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) hu₀ w
  rw [← (TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (y := v) hbiconj),
    hflip, TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨hv_bot, hv_top, hle⟩
    refine ⟨hv_top, fun w ↦ ?_⟩
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H) f w) ⊤ with hw_top | hw_top
    · rw [hw_top, EReal.coe_add_top]; exact le_top
    · have hw := hle w; simp only [innerₗ_apply_apply, inner_sub_left] at hw
      rw [← EReal.coe_toReal hv_top hv_bot, ← EReal.coe_toReal hw_top (hbot w), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hw
      rw [← EReal.coe_toReal hv_top hv_bot, ← EReal.coe_toReal hw_top (hbot w), ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm v x, real_inner_comm w x]; linarith
  · rintro ⟨hv_top, hmin⟩
    refine ⟨hbot v, hv_top, fun w ↦ ?_⟩
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H) f w) ⊤ with hw_top | hw_top
    · rw [hw_top]; exact le_top
    · have hw := hmin w; simp only [innerₗ_apply_apply, inner_sub_left]
      rw [← EReal.coe_toReal hv_top (hbot v), ← EReal.coe_toReal hw_top (hbot w), ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm v x, real_inner_comm w x] at hw
      rw [← EReal.coe_toReal hv_top (hbot v), ← EReal.coe_toReal hw_top (hbot w), ← EReal.coe_add,
        EReal.coe_le_coe_iff]; linarith

/-- Theorem 3.1(a) (`thm:duality`, `eq:bar-zj`, accounting for set-valued `\mathrm{Argmin}` when
`f` is nonsmooth): at `x_j = \nabla (h^\lambda)^*(-z_j)`, `f'(x_j)` always minimizes
`w ↦ -\langle x_j, w \rangle + f^*(w)`, and every minimizer `\bar z_j` lies in `\partial f(x_j)`.
-/
theorem f_subgrad_isMin_cgSubproblem {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ z_j : H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) :
    let x_j := dualGradNeg h lam x₀ z_j
    (TauCeti.fenchelConjugate (innerₗ H) f (f' x_j) ≠ ⊤ ∧
      ∀ w : H, ((-⟪x_j, f' x_j⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f (f' x_j) ≤
        ((-⟪x_j, w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f w) ∧
    ∀ zbar_j : H, TauCeti.fenchelConjugate (innerₗ H) f zbar_j ≠ ⊤ →
      (∀ w : H, ((-⟪x_j, zbar_j⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f zbar_j ≤
        ((-⟪x_j, w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f w) →
      zbar_j ∈ TauCeti.subdifferential (innerₗ H) f x_j := by
  intro x_j
  refine ⟨(mem_subdifferential_iff_isMin_cgSubproblem ho.closedConvex_f x_j (f' x_j)).mp
      (ho.subgrad (h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ z_j)),
    fun zbar_j htop hmin ↦
      (mem_subdifferential_iff_isMin_cgSubproblem ho.closedConvex_f x_j zbar_j).mpr ⟨htop, hmin⟩⟩

private lemma eq_dualGradNeg_of_affine_min {h : H → EReal} {lam c : ℝ} {x₀ z_k x_k : H}
    {Γ : H → EReal} (hh : IsClosedConvex h) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤)
    (haff : ∀ u : H, Γ u = ((c + ⟪z_k, u⟫ : ℝ) : EReal))
    (hmin : ∀ u : H, pdcpModelVal Γ h lam x₀ x_k ≤ pdcpModelVal Γ h lam x₀ u) :
    x_k = dualGradNeg h lam x₀ z_k := by
  have hx_h : h x_k ≠ ⊤ := by
    have hm := hmin x₀; rw [pdcpModelVal_def, pdcpModelVal_def, haff x_k, haff x₀] at hm
    have hrhs_top : ((c + ⟪z_k, x₀⟫ : ℝ) : EReal) + proxRegularizer h lam x₀ x₀ ≠ ⊤ :=
      (ereal_add_ne_top_iff (EReal.coe_ne_bot _) (proxRegularizer_ne_bot (hh.ne_bot x₀) _ _)).mpr
        ⟨EReal.coe_ne_top _, (proxRegularizer_ne_top_iff (hh.ne_bot x₀) lam x₀).mpr hx₀⟩
    exact (proxRegularizer_ne_top_iff (hh.ne_bot x_k) lam x₀).mp
      ((ereal_add_ne_top_iff (EReal.coe_ne_bot _)
        (proxRegularizer_ne_bot (hh.ne_bot x_k) lam x₀)).mp (ne_top_of_le_ne_top hrhs_top hm)).2
  rw [dualGradNeg_def, eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer hh hlam x₀ z_k x_k]
  refine ⟨hx_h, fun u ↦ ?_⟩
  rcases eq_or_ne (h u) ⊤ with hut | hut
  · rw [proxRegularizer_def h lam x₀ u, hut, EReal.top_add_coe, EReal.coe_add_top]; exact le_top
  · have hm := hmin u; rw [pdcpModelVal_def, pdcpModelVal_def, haff x_k, haff u] at hm
    have hpxb := proxRegularizer_ne_bot (hh.ne_bot x_k) lam x₀
    have hpxt := (proxRegularizer_ne_top_iff (hh.ne_bot x_k) lam x₀).mpr hx_h
    have hpub := proxRegularizer_ne_bot (hh.ne_bot u) lam x₀
    have hput := (proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mpr hut
    rw [← EReal.coe_toReal hpxt hpxb, ← EReal.coe_toReal hput hpub, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
    rw [← EReal.coe_toReal hpxt hpxb, ← EReal.coe_toReal hput hpub, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private lemma oneCutModel_eq_affine_and_step {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {tau : ℕ → ℝ} {x s z zbar : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤)
    (htau : ∀ j ≥ 1, tau j ∈ Icc (0 : ℝ) 1) (hz₁ : z 1 = f' x₀)
    (hzbar : ∀ j ≥ 1, zbar j = f' (dualGradNeg h lam x₀ (z j)))
    (hz_succ : ∀ j ≥ 1, z (j + 1) = tau j • z j + (1 - tau j) • zbar j)
    (hx_min : ∀ j ≥ 1, ∀ u : H,
      pdcpModelVal (oneCutModel f f' x₀ tau x j) h lam x₀ (x j) ≤
        pdcpModelVal (oneCutModel f f' x₀ tau x j) h lam x₀ u)
    (hs_sub : ∀ j ≥ 1,
      s j ∈ TauCeti.subdifferential (innerₗ H) (oneCutModel f f' x₀ tau x j) (x j))
    {j : ℕ} (hj : 1 ≤ j) :
    (∃ c : ℝ, ∀ u : H, oneCutModel f f' x₀ tau x j u = ((c + ⟪z j, u⟫ : ℝ) : EReal)) ∧
      (∀ u : H, oneCutModel f f' x₀ tau x j u ≤ f u) ∧
      s j = z j ∧ x j = dualGradNeg h lam x₀ (z j) ∧ f' (x j) = zbar j := by
  have hstep : ∀ k ≥ 1,
      (∃ c : ℝ, ∀ u : H, oneCutModel f f' x₀ tau x k u = ((c + ⟪z k, u⟫ : ℝ) : EReal)) →
      s k = z k ∧ x k = dualGradNeg h lam x₀ (z k) ∧ f' (x k) = zbar k := by
    intro k hk ⟨c, haff⟩
    have hs_eq : s k = z k := by
      have hs := hs_sub k hk; rw [funext haff, mem_subdifferential_affine_iff] at hs; exact hs
    have hx_eq := eq_dualGradNeg_of_affine_min ho.closedConvex_h hlam hx₀ haff (hx_min k hk)
    exact ⟨hs_eq, hx_eq, by rw [hx_eq, ← hzbar k hk]⟩
  induction j, hj using Nat.le_induction with
  | base =>
    have haff : ∃ c : ℝ, ∀ u : H,
        oneCutModel f f' x₀ tau x 1 u = ((c + ⟪z 1, u⟫ : ℝ) : EReal) :=
      ⟨(f x₀).toReal - ⟪f' x₀, x₀⟫, fun u ↦ by
        rw [oneCutModel_one, erealLinearization_def, linearization_def, hz₁, inner_sub_right]
        congr 1; ring⟩
    refine ⟨haff, fun u ↦ ?_, hstep 1 le_rfl haff⟩
    rw [oneCutModel_one]; exact erealLinearization_le (ho.subgrad hx₀) u
  | succ k hk ih =>
    obtain ⟨⟨c, haff_k⟩, hle_k, _, hx_k, hzbar_k⟩ := ih
    have haff_next : ∃ c' : ℝ, ∀ u : H,
        oneCutModel f f' x₀ tau x (k + 1) u = ((c' + ⟪z (k + 1), u⟫ : ℝ) : EReal) :=
      ⟨tau k * c + (1 - tau k) * ((f (x k)).toReal - ⟪f' (x k), x k⟫), fun u ↦ by
        rw [oneCutModel_succ f f' x₀ tau x hk u, haff_k u, EReal.toReal_coe, linearization_def,
          hz_succ k hk, ← hzbar_k, inner_add_left, inner_smul_left, inner_smul_left,
          inner_sub_right]; simp only [conj_trivial]; congr 1; ring⟩
    have hle_next : ∀ u : H, oneCutModel f f' x₀ tau x (k + 1) u ≤ f u := fun u ↦ by
      rcases eq_or_ne (f u) ⊤ with hfu | hfu
      · rw [hfu]; exact le_top
      · have hτ := htau k hk
        have h1 : (oneCutModel f f' x₀ tau x k u).toReal ≤ (f u).toReal := by
          have hk_le := hle_k u
          rw [haff_k u, ← EReal.coe_toReal hfu (ho.closedConvex_f.ne_bot u),
            EReal.coe_le_coe_iff] at hk_le
          rwa [haff_k u, EReal.toReal_coe]
        have hx_h : h (x k) ≠ ⊤ := by
          rw [hx_k]; exact h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z k)
        have h2 := linearization_le_toReal (ho.subgrad hx_h) hfu
        rw [oneCutModel_succ f f' x₀ tau x hk u,
          ← EReal.coe_toReal hfu (ho.closedConvex_f.ne_bot u), EReal.coe_le_coe_iff]
        nlinarith [hτ.1, sub_nonneg.mpr hτ.2]
    exact ⟨haff_next, hle_next, hstep (k + 1) (Nat.succ_pos k) haff_next⟩

/-- Theorem 3.1(b) (`thm:duality`, `eq:correspond`): duality between PDCP with the one-cut scheme
(`eq:one-cut`) and CG (Algorithm 4) when CG selects `\bar z_j = f'(\nabla (h^\lambda)^*(-z_j))`
from `\partial f(x_j)`. -/
theorem pdcp_oneCut_cg_duality {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {tau : ℕ → ℝ} {x tx s z zbar : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤)
    (htau : ∀ j ≥ 1, tau j ∈ Icc (0 : ℝ) 1) (hz₁ : z 1 = f' x₀)
    (hzbar : ∀ j ≥ 1, zbar j = f' (dualGradNeg h lam x₀ (z j)))
    (hz_succ : ∀ j ≥ 1, z (j + 1) = tau j • z j + (1 - tau j) • zbar j)
    (hx_min : ∀ j ≥ 1, ∀ u : H,
      pdcpModelVal (oneCutModel f f' x₀ tau x j) h lam x₀ (x j) ≤
        pdcpModelVal (oneCutModel f f' x₀ tau x j) h lam x₀ u)
    (hs_sub : ∀ j ≥ 1,
      s j ∈ TauCeti.subdifferential (innerₗ H) (oneCutModel f f' x₀ tau x j) (x j))
    (htx₁ : tx 1 = x 1)
    (htx_succ : ∀ j ≥ 1, tx (j + 1) = tau j • tx j + (1 - tau j) • x (j + 1)) :
    IsCgRun f h lam x₀ (f' x₀) tau z zbar ∧
      IsPdcpRun f h f' lam x₀ tau (oneCutModel f f' x₀ tau x) x tx s ∧
      ∀ j ≥ 1, s j = z j ∧ x j = dualGradNeg h lam x₀ (z j) ∧ f' (x j) = zbar j := by
  have hall := fun j (hj : 1 ≤ j) ↦
    oneCutModel_eq_affine_and_step ho hlam hx₀ htau hz₁ hzbar hz_succ hx_min hs_sub hj
  have hx_h : ∀ j ≥ 1, h (x j) ≠ ⊤ := fun j hj ↦ by
    rw [(hall j hj).2.2.2.1]; exact h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z j)
  have htx_h : ∀ j ≥ 1, h (tx j) ≠ ⊤ := fun j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => rw [htx₁]; exact hx_h 1 le_rfl
    | succ k hk ih =>
      rw [htx_succ k hk]
      exact (tx_convexComb_satisfies_ineq ho hlam x₀ (htau k hk) ih
        (hx_h (k + 1) (Nat.succ_pos k))).1
  have hcg : IsCgRun f h lam x₀ (f' x₀) tau z zbar := by
    rw [isCgRun_iff]
    refine ⟨hlam,
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (ho.subgrad hx₀),
      hz₁, fun j hj ↦ ?_⟩
    obtain ⟨htop, hmin⟩ := (f_subgrad_isMin_cgSubproblem ho hlam (x₀ := x₀) (z_j := z j)).1
    exact ⟨htau j hj, by rw [hzbar j hj]; exact htop,
      fun w ↦ by rw [hzbar j hj]; exact hmin w, hz_succ j hj⟩
  have hpdcp : IsPdcpRun f h f' lam x₀ tau (oneCutModel f f' x₀ tau x) x tx s := by
    rw [isPdcpRun_def]
    refine ⟨hlam, hx₀, oneCutModel_one f f' x₀ tau x, htx₁, fun j hj ↦ ?_⟩
    obtain ⟨⟨c_j, haff_j⟩, hle_j, hs_j, hx_j, _⟩ := hall j hj
    obtain ⟨⟨c_n, haff_n⟩, hle_n, _, _, _⟩ := hall (j + 1) (Nat.succ_pos j)
    have hcc_j : IsClosedConvex (oneCutModel f f' x₀ tau x j) := by
      rw [funext haff_j]; exact isClosedConvex_affine c_j (z j)
    have hcc_n : IsClosedConvex (oneCutModel f f' x₀ tau x (j + 1)) := by
      rw [funext haff_n]; exact isClosedConvex_affine c_n (z (j + 1))
    have hneg_s : -s j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) (x j) := by
      rw [hs_j, ← eq_proximalOp_iff_mem_subdifferential_proxRegularizer ho.closedConvex_h hlam x₀]
      exact hx_j
    have hgbm : IsGbmStep f h f' lam (tau j) x₀ (x j) (oneCutModel f f' x₀ tau x j)
        (oneCutModel f f' x₀ tau x (j + 1)) := by
      rw [isGbmStep_def]
      refine ⟨hlam, htau j hj, hcc_j, hle_j, hcc_n, hle_n, oneCutModel f f' x₀ tau x j, hcc_j,
        hle_j, rfl, fun u ↦ by simpa only [pdcpModelVal_def] using hx_min j hj u, fun u ↦ ?_⟩
      rw [oneCutModel_succ f f' x₀ tau x hj u, haff_j u, EReal.toReal_coe, erealLinearization_def,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    have htx_step := (tx_convexComb_satisfies_ineq ho hlam x₀ (htau j hj) (htx_h j hj)
      (hx_h (j + 1) (Nat.succ_pos j))).2
    rw [← htx_succ j hj] at htx_step
    exact ⟨hcc_j, hle_j, hx_h j hj, htx_h j hj, hx_min j hj, hs_sub j hj, hneg_s, hgbm, htx_step⟩
  exact ⟨hcg, hpdcp, fun j hj ↦ (hall j hj).2.2⟩

/-! ### Lemma 3.2: Wolfe gap equals primal-dual gap (`lem:Wolfe-dual`, `eq:S-dual`) -/

/-- Lemma 3.2 (`lem:Wolfe-dual`, `eq:S-dual`, `EReal` form): at
`x_j = \nabla (h^\lambda)^*(-z_j)`, `S(z_j) = \phi^\lambda(x_j) + \psi(z_j)`. -/
theorem dualWolfeGap_eq_proxObjective_add_dualObjective {f h : H → EReal} {f' : H → H} {M lam : ℝ}
    {x₀ z_j : H} (ho : IsCncoOracle f h f' M) (hlam : 0 < lam)
    (hz : TauCeti.fenchelConjugate (innerₗ H) f z_j ≠ ⊤) :
    dualWolfeGap f h lam x₀ z_j =
      proxObjective f h lam x₀ (dualGradNeg h lam x₀ z_j) + dualObjective f h lam x₀ z_j := by
  set x_j := dualGradNeg h lam x₀ z_j
  have hx_h := h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ z_j
  have hx_f := ho.dom_subset hx_h
  have hf_bot := ho.closedConvex_f.ne_bot x_j; have hh_bot := ho.closedConvex_h.ne_bot x_j
  have hpr_top := (proxRegularizer_ne_top_iff hh_bot lam x₀).mpr hx_h
  have hpr_bot := proxRegularizer_ne_bot hh_bot lam x₀
  have hct := fenchelConjugate_proxRegularizer_ne_top ho.closedConvex_h hlam x₀ (-z_j)
  have hcb := fenchelConjugate_proxRegularizer_ne_bot ho.closedConvex_h hlam x₀ (-z_j)
  have hfs_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx_f z_j
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) x_j =
      f x_j := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    ho.closedConvex_f.convex_epigraph ho.closedConvex_f.lowerSemicontinuous
    ho.closedConvex_f.ne_bot) x_j
  have hfy := toReal_fenchelConjugate_proxRegularizer_neg_add ho.closedConvex_h hlam x₀ z_j
  rw [dualWolfeGap_def, Optimization.compositeWolfeGap_innerSL_eq_add_fenchelConjugate, neg_neg,
    hbiconj, inner_neg_left, proxObjective_def, dualObjective_def, ← EReal.coe_toReal hx_f hf_bot,
    ← EReal.coe_toReal hpr_top hpr_bot, ← EReal.coe_toReal hct hcb, ← EReal.coe_toReal hz hfs_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff]
  dsimp only [x_j, dualGradNeg] at hfy ⊢; linarith

/-- Real-valued form of Lemma 3.2 (`lem:Wolfe-dual`, `eq:S-dual`). -/
theorem toReal_dualWolfeGap_eq_proxObjective_add_dualObjective {f h : H → EReal} {f' : H → H}
    {M lam : ℝ} {x₀ z_j : H} (ho : IsCncoOracle f h f' M) (hlam : 0 < lam)
    (hz : TauCeti.fenchelConjugate (innerₗ H) f z_j ≠ ⊤) :
    (dualWolfeGap f h lam x₀ z_j).toReal =
      (proxObjective f h lam x₀ (dualGradNeg h lam x₀ z_j)).toReal +
        (dualObjective f h lam x₀ z_j).toReal := by
  set x_j := dualGradNeg h lam x₀ z_j
  have hx_h := h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ z_j
  have hpo_bot : proxObjective f h lam x₀ x_j ≠ ⊥ :=
    proxObjective_ne_bot (ho.closedConvex_f.ne_bot x_j) (ho.closedConvex_h.ne_bot x_j) lam x₀
  have hpo_top : proxObjective f h lam x₀ x_j ≠ ⊤ := by
    rw [proxObjective_def, ereal_add_ne_top_iff (ho.closedConvex_f.ne_bot x_j)
      (proxRegularizer_ne_bot (ho.closedConvex_h.ne_bot x_j) lam x₀)]
    exact ⟨ho.dom_subset hx_h,
      (proxRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot x_j) lam x₀).mpr hx_h⟩
  rw [dualWolfeGap_eq_proxObjective_add_dualObjective ho hlam hz,
    EReal.toReal_add hpo_top hpo_bot
      ((dualObjective_ne_top_iff ho.closedConvex_f ho.closedConvex_h hlam x₀ z_j).mpr hz)
      (dualObjective_ne_bot ho.closedConvex_f ho.closedConvex_h hlam x₀ z_j)]

/-! ### Lemma 3.3: Fundamental CG descent inequality (`lem:FW-basic`, `ineq:CG-fundamental`) -/

/-- Lemma 3.3 (`lem:FW-basic`, `ineq:CG-fundamental`), parametric in `\tau ∈ [0, 1]`. -/
theorem cg_fundamental_le {f h : H → EReal} {f' : H → H} {M lam τ : ℝ} {x₀ z₁ : H}
    {tau : ℕ → ℝ} {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M)
    (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (dualObjective f h lam x₀ (τ • z j + (1 - τ) • zbar j)).toReal ≤
      (dualObjective f h lam x₀ (z j)).toReal -
        (1 - τ) * (dualWolfeGap f h lam x₀ (z j)).toReal +
        (1 - τ) ^ 2 * lam / 2 * ‖zbar j - z j‖ ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := ho.closedConvex_f.exists_ne_top
  have hbot : ∀ w, TauCeti.fenchelConjugate (innerₗ H) f w ≠ ⊥ :=
    fun w ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) hu₀ w
  have hsmooth : TauCeti.HasLipschitzGrad lam (dualSmoothPart h lam x₀)
      (fun w ↦ -dualGradNeg h lam x₀ w) :=
    hasLipschitzGrad_toReal_fenchelConjugate_proxRegularizer_neg ho.closedConvex_h hr.lam_pos x₀
  have horacle : ∀ w : H,
      ((⟪-dualGradNeg h lam x₀ (z j), zbar j⟫ : ℝ) : EReal) +
          TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
        ((⟪-dualGradNeg h lam x₀ (z j), w⟫ : ℝ) : EReal) +
          TauCeti.fenchelConjugate (innerₗ H) f w := fun w ↦ by
    simpa only [inner_neg_left] using hr.isMin_zbar hj w
  have ht : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩
  have hpt : τ • z j + (1 - τ) • zbar j = z j + (1 - τ) • (zbar j - z j) := by module
  have hcomb_top := Optimization.apply_smul_add_one_sub_smul_ne_top
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f) (hr.fstar_z_ne_top hj)
    (hr.fstar_zbar_ne_top hj) hτ
  have hdesc := Optimization.compositeObj_add_smul_sub_le_of_hasLipschitzGrad hbot
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f) hsmooth (hr.fstar_z_ne_top hj)
    (hr.fstar_zbar_ne_top hj) horacle ht
  have hlin : (fun w ↦ (innerSL ℝ (-dualGradNeg h lam x₀ w)).toLinearMap) =
      fun w ↦ innerₗ H (-dualGradNeg h lam x₀ w) :=
    funext fun w ↦ innerSL_toLinearMap_eq_innerₗ (-dualGradNeg h lam x₀ w)
  rw [toReal_dualObjective ho.closedConvex_f ho.closedConvex_h hr.lam_pos x₀ _ hcomb_top,
    toReal_dualObjective ho.closedConvex_f ho.closedConvex_h hr.lam_pos x₀ _
      (hr.fstar_z_ne_top hj),
    dualWolfeGap_def, hlin, hpt]
  simpa only [TauCeti.compositeObj_def] using hdesc

/-- Stepwise specialization of Lemma 3.3 (`ineq:CG-fundamental`) at `z_{j+1}`. -/
theorem cg_fundamental_step_le {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ z₁ : H}
    {tau : ℕ → ℝ} {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M)
    (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j) :
    (dualObjective f h lam x₀ (z (j + 1))).toReal ≤
      (dualObjective f h lam x₀ (z j)).toReal -
        (1 - tau j) * (dualWolfeGap f h lam x₀ (z j)).toReal +
        (1 - tau j) ^ 2 * lam / 2 * ‖zbar j - z j‖ ^ 2 := by
  rw [hr.z_succ hj]; exact cg_fundamental_le ho hr hj (hr.tau_mem_Icc hj)

/-! ### Theorem 3.4 and Section 3.2 adaptive/line-search CG convergence -/

private lemma cg_initial_gap_eq_pdcpGap {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) :
    let x₁ := dualGradNeg h lam x₀ (f' x₀)
    (proxObjective f h lam x₀ x₁).toReal + (dualObjective f h lam x₀ (f' x₀)).toReal =
      pdcpGap f h lam x₀ (erealLinearization f f' x₀) x₁ x₁ := by
  intro x₁
  have hx₁_h := h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (f' x₀)
  have hfs_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (ho.subgrad hx₀)
  have hfy_f := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
    (ho.subgrad hx₀)
  have hfy_h := toReal_fenchelConjugate_proxRegularizer_neg_add ho.closedConvex_h hlam x₀ (f' x₀)
  rw [pdcpGap_def, toReal_pdcpModelVal (erealLinearization_ne_bot _ _ _ _)
      (erealLinearization_ne_top _ _ _ _) (ho.closedConvex_h.ne_bot _) hx₁_h,
    toReal_erealLinearization, linearization_def,
    toReal_dualObjective ho.closedConvex_f ho.closedConvex_h hlam x₀ (f' x₀) hfs_top,
    dualSmoothPart_def, inner_sub_right]
  rw [innerₗ_apply_apply, real_inner_comm (f' x₀) x₀] at hfy_f
  dsimp only [x₁, dualGradNeg] at hfy_h ⊢
  rw [real_inner_comm (f' x₀) (VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • f' x₀))]
    at hfy_h
  linarith

private lemma cg_converge_rate_of_step_dominance {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ xStar : H} {tau : ℕ → ℝ} {z zbar : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hx₀ : h x₀ ≠ ⊤)
    (hr : IsCgRun f h lam x₀ (f' x₀) tau z zbar) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀) (hzbar_norm : ∀ j ≥ 1, ‖zbar j‖ ≤ M)
    (hstep_dom : ∀ j ≥ 1,
      (dualObjective f h lam x₀ (z (j + 1))).toReal ≤
        (dualObjective f h lam x₀ (z j)).toReal -
          (1 - pdcpWeight j) * (dualWolfeGap f h lam x₀ (z j)).toReal +
          (1 - pdcpWeight j) ^ 2 * lam / 2 * ‖zbar j - z j‖ ^ 2)
    {j : ℕ} (hj : 1 ≤ j) :
    let x : ℕ → H := fun i ↦ dualGradNeg h lam x₀ (z i)
    let u : ℕ → H := cgPrimalAux pdcpWeight x
    (proxObjective f h lam x₀ (u j)).toReal + (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        8 * lam * M ^ 2 / ((j : ℝ) + 1) := by
  intro x u
  have hlam := hr.lam_pos; have hM := ho.M_pos
  have hu_h : ∀ k ≥ 1, h (u k) ≠ ⊤ := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp only [u]; rw [cgPrimalAux_one]; exact h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ _
    | succ m hm ih =>
      dsimp only [u] at ih ⊢; rw [cgPrimalAux_succ pdcpWeight x hm]
      exact (tx_convexComb_satisfies_ineq ho hlam x₀ (pdcpWeight_mem_Icc m) ih
        (h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z m))).1
  set G : ℕ → ℝ := fun k ↦
    (proxObjective f h lam x₀ (u k)).toReal + (dualObjective f h lam x₀ (z k)).toReal
  have htri_step :
      ∀ k ≥ 1, triWeight (k + 1) * G (k + 1) ≤ triWeight k * G k + 4 * lam * M ^ 2 := by
    intro k hk
    have hconv_u := (tx_convexComb_satisfies_ineq ho hlam x₀ (pdcpWeight_mem_Icc k) (hu_h k hk)
      (h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z k))).2
    rw [← cgPrimalAux_succ pdcpWeight x hk] at hconv_u
    have hS := toReal_dualWolfeGap_eq_proxObjective_add_dualObjective (x₀ := x₀) ho hlam
      (hr.fstar_z_ne_top hk)
    have hdom_k := hstep_dom k hk
    have hdiff_le : ‖zbar k - z k‖ ≤ 2 * M := by
      have hz_k := hr.norm_z_le (ho.norm_subgrad_le hx₀) hzbar_norm hk
      calc ‖zbar k - z k‖ ≤ ‖zbar k‖ + ‖z k‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hzbar_norm k hk) hz_k
        _ = 2 * M := by ring
    have hquad_le : (1 - pdcpWeight k) ^ 2 * lam / 2 * ‖zbar k - z k‖ ^ 2 ≤
        2 * (1 - pdcpWeight k) ^ 2 * lam * M ^ 2 := by
      have hsq : ‖zbar k - z k‖ ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [norm_nonneg (zbar k - z k)]
      have hfac : 0 ≤ (1 - pdcpWeight k) ^ 2 * lam / 2 := by positivity
      nlinarith
    have hG_step : G (k + 1) ≤ pdcpWeight k * G k + 2 * (1 - pdcpWeight k) ^ 2 * lam * M ^ 2 := by
      dsimp only [G]; rw [hS] at hdom_k; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hG_step (le_of_lt (triWeight_pos (Nat.succ_pos k)))
    have hAw : triWeight (k + 1) * (1 - pdcpWeight k) ^ 2 ≤ 2 := by
      rw [triWeight_def, one_sub_pdcpWeight]; push_cast
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [show ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) / 2 * (2 / ((k : ℝ) + 2)) ^ 2 =
          2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) by field_simp [ne_of_gt hk2]; ring,
        div_le_iff₀ hk2]; linarith
    have hAk : triWeight (k + 1) * (pdcpWeight k * G k) = triWeight k * G k := by
      rw [← mul_assoc, triWeight_succ_mul_pdcpWeight]
    have h4 :
        triWeight (k + 1) * (2 * (1 - pdcpWeight k) ^ 2 * lam * M ^ 2) ≤ 4 * lam * M ^ 2 := by
      rw [show triWeight (k + 1) * (2 * (1 - pdcpWeight k) ^ 2 * lam * M ^ 2) =
          (triWeight (k + 1) * (1 - pdcpWeight k) ^ 2) * (2 * lam * M ^ 2) by ring]
      nlinarith [mul_nonneg (le_of_lt hlam) (sq_nonneg M)]
    linarith
  have hsum : triWeight j * G j ≤ G 1 + 4 * lam * M ^ 2 * ((j : ℝ) - 1) := by
    induction j, hj using Nat.le_induction with
    | base => simp [triWeight_one]
    | succ k hk ih => push_cast; linarith [htri_step k hk]
  have hG1 : G 1 ≤ 4 * M * (3 * d₀ + lam * M) := by
    dsimp only [G, u]; rw [cgPrimalAux_one]
    rw [show x 1 = dualGradNeg h lam x₀ (f' x₀) by dsimp only [x]; rw [hr.z_one], hr.z_one,
      cg_initial_gap_eq_pdcpGap ho hlam hx₀]
    set x₁ := dualGradNeg h lam x₀ (f' x₀)
    have hx₁_h := h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (f' x₀)
    have hx₁_min : ∀ w : H, pdcpModelVal (erealLinearization f f' x₀) h lam x₀ x₁ ≤
        pdcpModelVal (erealLinearization f f' x₀) h lam x₀ w :=
      isMin_pdcpModelVal_of_subdiff
        ((mem_subdifferential_erealLinearization_iff f f' x₀ x₁ (f' x₀)).mpr rfl)
        ((eq_proximalOp_iff_mem_subdifferential_proxRegularizer ho.closedConvex_h hlam x₀
          (f' x₀) x₁).mp rfl)
    exact (pdcp_first_gap_le_of_dist_le ho hlam hx₀ hxStar_dom hxStar_opt hdist hx₁_h hx₁_min).2
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hle : triWeight j * G j ≤ 4 * M * (3 * d₀ + lam * M) + 4 * lam * M ^ 2 * (j : ℝ) := by
    have : 0 ≤ 4 * lam * M ^ 2 := by positivity
    nlinarith
  have hdiv := (le_div_iff₀' (triWeight_pos hj)).mpr hle
  have hrhs : (4 * M * (3 * d₀ + lam * M) + 4 * lam * M ^ 2 * (j : ℝ)) / triWeight j =
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        8 * lam * M ^ 2 / ((j : ℝ) + 1) := by
    rw [triWeight_def]; field_simp [ne_of_gt hj_pos, ne_of_gt hj1_pos]; ring
  linarith

/-- Theorem 3.4 (`thm:CG-converge`, `ineq:CG-convergence`): primal-dual convergence rate of
Algorithm 4 (CG) with `\tau_j = j / (j + 2)` under `‖x_0 - x_0^*‖ ≤ 3 d_0`. -/
theorem cg_converge_rate {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ} {x₀ xStar : H}
    {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M) (hx₀ : h x₀ ≠ ⊤)
    (hr : IsCgRun f h lam x₀ (f' x₀) pdcpWeight z zbar) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀) (hzbar_norm : ∀ j ≥ 1, ‖zbar j‖ ≤ M) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀
        (cgPrimalAux pdcpWeight (fun i ↦ dualGradNeg h lam x₀ (z i)) j)).toReal +
        (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        8 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  cg_converge_rate_of_step_dominance ho hx₀ hr hxStar_dom hxStar_opt hdist hzbar_norm
    (fun _ hk ↦ cg_fundamental_step_le ho hr hk) hj

/-- Canonical-oracle corollary of Theorem 3.4 (`thm:CG-converge`): when CG breaks ties using the
CNCO oracle `\bar z_j = f'(x_j)` (as in `thm:duality`), the bound `‖\bar z_j‖ ≤ M` is discharged
automatically from `IsCncoOracle`. -/
theorem cg_converge_rate_of_oracle {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ} {x₀ xStar : H}
    {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M) (hx₀ : h x₀ ≠ ⊤)
    (hr : IsCgRun f h lam x₀ (f' x₀) pdcpWeight z zbar) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀)
    (hzbar : ∀ j ≥ 1, zbar j = f' (dualGradNeg h lam x₀ (z j))) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀
        (cgPrimalAux pdcpWeight (fun i ↦ dualGradNeg h lam x₀ (z i)) j)).toReal +
        (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        8 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  cg_converge_rate ho hx₀ hr hxStar_dom hxStar_opt hdist
    (fun k hk ↦ by
      rw [hzbar k hk]
      exact ho.norm_subgrad_le (h_dualGradNeg_ne_top ho.closedConvex_h hr.lam_pos x₀ (z k))) hj

/-- Universal `[0, 1]` dominance claim (`ineq:claim`) for both adaptive (`eq:alphaj`) and exact
line-search (`eq:betaj`) CG updates. -/
theorem cg_adaptive_or_lineSearch_dominates {f h : H → EReal} {f' : H → H} {M lam τ : ℝ}
    {x₀ z₁ : H} {tau : ℕ → ℝ} {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M)
    (hr : IsCgRun f h lam x₀ z₁ tau z zbar) {j : ℕ} (hj : 1 ≤ j)
    (htau_choice : tau j = cgAdaptiveStep f h lam x₀ (z j) (zbar j) ∨
      IsCgExactLineSearchStep f h lam x₀ (z j) (zbar j) (tau j))
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (dualObjective f h lam x₀ (z (j + 1))).toReal ≤
      (dualObjective f h lam x₀ (z j)).toReal -
        (1 - τ) * (dualWolfeGap f h lam x₀ (z j)).toReal +
        (1 - τ) ^ 2 * lam / 2 * ‖zbar j - z j‖ ^ 2 := by
  rcases htau_choice with hα | hβ
  · have hstep := cg_fundamental_step_le ho hr hj
    rw [hα, cgAdaptiveStep_def, norm_sub_rev (z j) (zbar j)] at hstep
    obtain ⟨u₀, hu₀⟩ := ho.closedConvex_f.exists_ne_top
    have hbot : ∀ w, TauCeti.fenchelConjugate (innerₗ H) f w ≠ ⊥ :=
      fun w ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) hu₀ w
    have hdS : ‖zbar j - z j‖ = 0 → (dualWolfeGap f h lam x₀ (z j)).toReal = 0 := fun hd0 ↦ by
      have heq : zbar j = z j := sub_eq_zero.mp (norm_eq_zero.mp hd0)
      rw [dualWolfeGap_def]
      refine Optimization.toReal_compositeWolfeGap_eq_zero_of_forall_add_le_self hbot
        (hr.fstar_z_ne_top hj) fun w ↦ ?_
      simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_neg_left, ← heq] using
        hr.isMin_zbar hj w
    linarith [Optimization.adaptiveCgWeight_quad_le hr.lam_pos hdS hτ]
  · have hcomb_top := Optimization.apply_smul_add_one_sub_smul_ne_top
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f) (hr.fstar_z_ne_top hj)
      (hr.fstar_zbar_ne_top hj) hτ
    have hle : (dualObjective f h lam x₀ (z (j + 1))).toReal ≤
        (dualObjective f h lam x₀ (τ • z j + (1 - τ) • zbar j)).toReal := by
      rw [hr.z_succ hj]
      exact EReal.toReal_le_toReal ((isCgExactLineSearchStep_iff.mp hβ).2 τ hτ)
        (dualObjective_ne_bot ho.closedConvex_f ho.closedConvex_h hr.lam_pos x₀ _)
        ((dualObjective_ne_top_iff ho.closedConvex_f ho.closedConvex_h hr.lam_pos x₀ _).mpr
          hcomb_top)
    exact hle.trans (cg_fundamental_le ho hr hj hτ)

/-- Section 3.2 Theorem (`subsec:new GBM`): primal-dual convergence rate (`ineq:CG-convergence`)
of Algorithm 4 (CG) when `\tau_j` is chosen by either the adaptive rule (`eq:alphaj`) or exact
line search (`eq:betaj`), with `u_j` formed using `\tau_j = j / (j + 2)`. -/
theorem cg_adaptive_or_lineSearch_converge {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ xStar : H} {tau : ℕ → ℝ} {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M) (hx₀ : h x₀ ≠ ⊤)
    (hr : IsCgRun f h lam x₀ (f' x₀) tau z zbar) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀) (hzbar_norm : ∀ j ≥ 1, ‖zbar j‖ ≤ M)
    (htau_choice : ∀ j ≥ 1, tau j = cgAdaptiveStep f h lam x₀ (z j) (zbar j) ∨
      IsCgExactLineSearchStep f h lam x₀ (z j) (zbar j) (tau j))
    {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀
        (cgPrimalAux pdcpWeight (fun i ↦ dualGradNeg h lam x₀ (z i)) j)).toReal +
        (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        8 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  cg_converge_rate_of_step_dominance ho hx₀ hr hxStar_dom hxStar_opt hdist hzbar_norm
    (fun k hk ↦ cg_adaptive_or_lineSearch_dominates ho hr hk (htau_choice k hk)
      (pdcpWeight_mem_Icc k)) hj

/-- Canonical-oracle corollary of Section 3.2 Theorem (`subsec:new GBM`): when CG selects
`\bar z_j = f'(x_j)` from `\partial f(x_j)`, `‖\bar z_j‖ ≤ M` follows from `IsCncoOracle`. -/
theorem cg_adaptive_or_lineSearch_converge_of_oracle {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ xStar : H} {tau : ℕ → ℝ} {z zbar : ℕ → H} (ho : IsCncoOracle f h f' M) (hx₀ : h x₀ ≠ ⊤)
    (hr : IsCgRun f h lam x₀ (f' x₀) tau z zbar) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀)
    (hzbar : ∀ j ≥ 1, zbar j = f' (dualGradNeg h lam x₀ (z j)))
    (htau_choice : ∀ j ≥ 1, tau j = cgAdaptiveStep f h lam x₀ (z j) (zbar j) ∨
      IsCgExactLineSearchStep f h lam x₀ (z j) (zbar j) (tau j))
    {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀
        (cgPrimalAux pdcpWeight (fun i ↦ dualGradNeg h lam x₀ (z i)) j)).toReal +
        (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        8 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  cg_adaptive_or_lineSearch_converge ho hx₀ hr hxStar_dom hxStar_opt hdist
    (fun k hk ↦ by
      rw [hzbar k hk]
      exact ho.norm_subgrad_le (h_dualGradNeg_ne_top ho.closedConvex_h hr.lam_pos x₀ (z k)))
    htau_choice hj

end CompleteHilbert

end Papers.arxiv_2412_00585
