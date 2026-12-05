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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.CuttingPlane
public import Papers.arxiv_2412_00585.PrimalDualSubgradient

import Mathlib.Algebra.Order.Floor.Semiring
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Primal-Dual Proximal Bundle Method for `arxiv-2412.00585`

Formalizes the primal-dual proximal bundle (PDPB) method for composite nonsmooth convex
optimization (CNCO), its ergodic primal-dual gap rate, iterate boundedness in
`B(\hat x_0, 6 d_0)`, outer cycle complexity, universal first-step cutting-plane gap bound, and
total inner-iteration complexity under standard Lean axioms
(`main.tex`).

## Main declarations

* `Papers.arxiv_2412_00585.ballConstrainedObjective_eq_min_on_ball`,
  `Papers.arxiv_2412_00585.IsPdpbRun`, `Papers.arxiv_2412_00585.IsPdpbRun.of_pdcpCycles`:
  ball-constrained reformulation and Algorithm PDPB.
* `Papers.arxiv_2412_00585.pdpb_model_le_and_conjugate_ge`,
  `Papers.arxiv_2412_00585.pdpb_subdiff_dual`,
  `Papers.arxiv_2412_00585.pdpb_proxObjective_tx_le`: bundle, dual subgradient, and proximal
  objective bounds.
* `Papers.arxiv_2412_00585.pdpb_model_fenchel_sum_eq`,
  `Papers.arxiv_2412_00585.pdpb_avg_gap_le`,
  `Papers.arxiv_2412_00585.toReal_pdpb_primalDualGap_le`,
  `Papers.arxiv_2412_00585.pdpb_primalDualGap_le`: ergodic primal-dual gap rate.
* `Papers.arxiv_2412_00585.pdpb_modelVal_quad_growth`,
  `Papers.arxiv_2412_00585.pdpb_dist_sq_le`,
  `Papers.arxiv_2412_00585.pdpb_xhat_dist_star_le`,
  `Papers.arxiv_2412_00585.pdpb_tx_dist_xhat_le`,
  `Papers.arxiv_2412_00585.pdpb_iterates_mem_closedBall`: iterate distance and ball containment
  bounds.
* `Papers.arxiv_2412_00585.pdpb_constrained_gap_le`,
  `Papers.arxiv_2412_00585.pdpb_outer_complexity_exact`,
  `Papers.arxiv_2412_00585.pdpb_outer_complexity_floor`: outer cycle complexity.
* `Papers.arxiv_2412_00585.pdcp_first_gap_le_of_dist_le`,
  `Papers.arxiv_2412_00585.IsPdcpRun.first_gap_le_of_dist_le`,
  `Papers.arxiv_2412_00585.pdpb_first_gap_le`: universal initial cutting-plane gap bound.
* `Papers.arxiv_2412_00585.pdpb_inner_complexity_bound`,
  `Papers.arxiv_2412_00585.exists_pdpb_cycles`,
  `Papers.arxiv_2412_00585.pdpb_total_complexity`: inner-cycle and total
  `\mathcal{O}(M^2 d_0^2 / \bar\varepsilon^2 + 1)` complexity.

## Formalization Notes

* In `\label{prop:pd-key}`, infimal-convolution conjugacy is invoked on `-\hat\eta_k`, which is
  non-convex on `Q = B(\hat x_0, 6 d_0)` when `d_0 > 0`. Inequality `\label{ineq:conjugate}` holds
  unaltered and is proved directly via Fenchel–Young and completion of squares on `Q`.
* In `\label{prop:pdpb}`, `10 \bar\varepsilon` holds when `2 d_0^2 / (\lambda \bar\varepsilon) \in
  \mathbb{N}` (`pdpb_outer_complexity_exact`); for arbitrary `\lambda \le 2 d_0^2 /
  \bar\varepsilon`, `k = \lfloor 2 d_0^2 / (\lambda \bar\varepsilon) \rfloor \ge 1` yields the
  unconditional bound `19 \bar\varepsilon` (`pdpb_outer_complexity_floor`).
-/

public section

noncomputable section

open Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma sum_Icc_sub_pred {α : Type*} [AddCommGroup α] (v : ℕ → α) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (v (i - 1) - v i) = v 0 - v k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convex_epigraph_add {f g : H → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ | f p.1 + g p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  obtain ⟨hfp, hgp⟩ := (ereal_add_ne_top_iff (hf_bot p.1) (hg_bot p.1)).mp
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp)
  obtain ⟨hfq, hgq⟩ := (ereal_add_ne_top_iff (hf_bot q.1) (hg_bot q.1)).mp
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) hq)
  have h1 := TauCeti.le_coe_of_convex_epigraph hf_conv hfp hfq ha hb hab
  have h2 := TauCeti.le_coe_of_convex_epigraph hg_conv hgp hgq ha hb hab
  rw [← EReal.coe_toReal hfp (hf_bot _), ← EReal.coe_toReal hgp (hg_bot _), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hp
  rw [← EReal.coe_toReal hfq (hf_bot _), ← EReal.coe_toReal hgq (hg_bot _), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hq
  exact (add_le_add h1 h2).trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith)

/-! ### Ball-constrained reformulation and Algorithm PDPB (`eq:new`, `alg:PDPB`) -/

omit [InnerProductSpace ℝ H] in
/-- Any global minimizer `xStar ∈ B(\hat x_0, r)` of `f + h` also minimizes
`\hat\phi = f + \hat h` with identical optimal value. -/
theorem ballConstrainedObjective_eq_min_on_ball {f h : H → EReal} {xhat₀ xStar : H} {r : ℝ}
    (hh_bot : ∀ u, h u ≠ ⊥) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_mem : xStar ∈ Metric.closedBall xhat₀ r)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal) :
    ballConstrainedRegularizer h xhat₀ r xStar ≠ ⊤ ∧
      ballConstrainedObjective f h xhat₀ r xStar = f xStar + h xStar ∧
      ∀ u, ballConstrainedRegularizer h xhat₀ r u ≠ ⊤ →
        (ballConstrainedObjective f h xhat₀ r xStar).toReal ≤
          (ballConstrainedObjective f h xhat₀ r u).toReal := by
  refine ⟨(ballConstrainedRegularizer_ne_top_iff (hh_bot xStar) xhat₀ r).mpr
      ⟨hxStar_dom, hxStar_mem⟩,
    ballConstrainedObjective_of_mem f h xhat₀ r hxStar_mem, fun u hu ↦ ?_⟩
  obtain ⟨hu_h, hu_mem⟩ := (ballConstrainedRegularizer_ne_top_iff (hh_bot u) xhat₀ r).mp hu
  rw [ballConstrainedObjective_of_mem f h xhat₀ r hxStar_mem,
    ballConstrainedObjective_of_mem f h xhat₀ r hu_mem]
  exact hxStar_opt u hu_h

/-- Execution trace of the Primal-Dual Proximal Bundle method (`\label{alg:PDPB}`, eqs.
`\label{eq:bxk}`, and `\label{eq:xk}`). -/
def IsPdpbRun (f h : H → EReal) (lam εbar : ℝ) (xhat₀ : H)
    (Γ : ℕ → H → EReal) (xhat tx s : ℕ → H) : Prop :=
  0 < lam ∧ 0 < εbar ∧ h xhat₀ ≠ ⊤ ∧ xhat 0 = xhat₀ ∧
    ∀ k ≥ 1, IsClosedConvex (Γ k) ∧ (∀ u, Γ k u ≤ f u) ∧ h (xhat k) ≠ ⊤ ∧ h (tx k) ≠ ⊤ ∧
      (∀ u, pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k) ≤
        pdcpModelVal (Γ k) h lam (xhat (k - 1)) u) ∧
      s k ∈ TauCeti.subdifferential (innerₗ H) (Γ k) (xhat k) ∧
      -s k ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam (xhat (k - 1))) (xhat k) ∧
      pdcpGap f h lam (xhat (k - 1)) (Γ k) (xhat k) (tx k) ≤ εbar

/-- Defining formula for `IsPdpbRun`. -/
theorem isPdpbRun_def (f h : H → EReal) (lam εbar : ℝ) (xhat₀ : H)
    (Γ : ℕ → H → EReal) (xhat tx s : ℕ → H) :
    IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s =
      (0 < lam ∧ 0 < εbar ∧ h xhat₀ ≠ ⊤ ∧ xhat 0 = xhat₀ ∧
        ∀ k ≥ 1, IsClosedConvex (Γ k) ∧ (∀ u, Γ k u ≤ f u) ∧ h (xhat k) ≠ ⊤ ∧ h (tx k) ≠ ⊤ ∧
          (∀ u, pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k) ≤
            pdcpModelVal (Γ k) h lam (xhat (k - 1)) u) ∧
          s k ∈ TauCeti.subdifferential (innerₗ H) (Γ k) (xhat k) ∧
          -s k ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam (xhat (k - 1)))
            (xhat k) ∧
          pdcpGap f h lam (xhat (k - 1)) (Γ k) (xhat k) (tx k) ≤ εbar) := by rfl

@[simp] theorem isPdpbRun_iff {f h : H → EReal} {lam εbar : ℝ} {xhat₀ : H}
    {Γ : ℕ → H → EReal} {xhat tx s : ℕ → H} :
    IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s ↔
      0 < lam ∧ 0 < εbar ∧ h xhat₀ ≠ ⊤ ∧ xhat 0 = xhat₀ ∧
        ∀ k ≥ 1, IsClosedConvex (Γ k) ∧ (∀ u, Γ k u ≤ f u) ∧ h (xhat k) ≠ ⊤ ∧ h (tx k) ≠ ⊤ ∧
          (∀ u, pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k) ≤
            pdcpModelVal (Γ k) h lam (xhat (k - 1)) u) ∧
          s k ∈ TauCeti.subdifferential (innerₗ H) (Γ k) (xhat k) ∧
          -s k ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam (xhat (k - 1)))
            (xhat k) ∧
          pdcpGap f h lam (xhat (k - 1)) (Γ k) (xhat k) (tx k) ≤ εbar := by rw [isPdpbRun_def]

section PdpbAnalysis

variable {f h : H → EReal} {lam εbar d₀ : ℝ} {xhat₀ xStar : H}
variable {Γ : ℕ → H → EReal} {xhat tx s : ℕ → H}

theorem IsPdpbRun.lam_pos (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) : 0 < lam :=
  (isPdpbRun_iff.mp hr).1
theorem IsPdpbRun.εbar_pos (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) : 0 < εbar :=
  (isPdpbRun_iff.mp hr).2.1
theorem IsPdpbRun.h_xhat₀_ne_top (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) :
    h xhat₀ ≠ ⊤ := (isPdpbRun_iff.mp hr).2.2.1
theorem IsPdpbRun.xhat_zero (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) :
    xhat 0 = xhat₀ := (isPdpbRun_iff.mp hr).2.2.2.1
theorem IsPdpbRun.closedConvex_Γ (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ}
    (hk : 1 ≤ k) : IsClosedConvex (Γ k) := ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).1
theorem IsPdpbRun.Γ_le_f (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ} (hk : 1 ≤ k)
    (u : H) : Γ k u ≤ f u := ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.1 u
theorem IsPdpbRun.h_xhat_ne_top (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ}
    (hk : 1 ≤ k) : h (xhat k) ≠ ⊤ := ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.2.1
theorem IsPdpbRun.h_tx_ne_top (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ}
    (hk : 1 ≤ k) : h (tx k) ≠ ⊤ := ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.2.2.1
theorem IsPdpbRun.isMin_xhat (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ}
    (hk : 1 ≤ k) (u : H) :
    pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k) ≤
      pdcpModelVal (Γ k) h lam (xhat (k - 1)) u :=
  ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.2.2.2.1 u
theorem IsPdpbRun.s_mem_subdiff_Γ (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ}
    (hk : 1 ≤ k) : s k ∈ TauCeti.subdifferential (innerₗ H) (Γ k) (xhat k) :=
  ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.2.2.2.2.1
theorem IsPdpbRun.neg_s_mem_subdiff_proxReg (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    {k : ℕ} (hk : 1 ≤ k) :
    -s k ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam (xhat (k - 1))) (xhat k) :=
  ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.2.2.2.2.2.1
theorem IsPdpbRun.pdcpGap_le (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ}
    (hk : 1 ≤ k) : pdcpGap f h lam (xhat (k - 1)) (Γ k) (xhat k) (tx k) ≤ εbar :=
  ((isPdpbRun_iff.mp hr).2.2.2.2 k hk).2.2.2.2.2.2.2

theorem IsPdpbRun.h_xhat_ne_top_all (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) (k : ℕ) :
    h (xhat k) ≠ ⊤ := by
  cases k with
  | zero => rw [hr.xhat_zero]; exact hr.h_xhat₀_ne_top
  | succ n => exact hr.h_xhat_ne_top (Nat.succ_pos n)

/-- Constructing an outer `IsPdpbRun` trace from inner `IsPdcpRun` cycles. -/
theorem IsPdpbRun.of_pdcpCycles {f' : H → H} {tau : ℕ → ℕ → ℝ}
    {Γ_in : ℕ → ℕ → H → EReal} {x_in tx_in s_in : ℕ → ℕ → H} {l : ℕ → ℕ}
    (hlam : 0 < lam) (hε : 0 < εbar) (hxhat₀ : h xhat₀ ≠ ⊤) (hxhat_zero : xhat 0 = xhat₀)
    (hcycles : ∀ k ≥ 1, 1 ≤ l k ∧
      IsPdcpRun f h f' lam (xhat (k - 1)) (tau k) (Γ_in k) (x_in k) (tx_in k) (s_in k) ∧
      pdcpGap f h lam (xhat (k - 1)) (Γ_in k (l k)) (x_in k (l k)) (tx_in k (l k)) ≤ εbar ∧
      Γ k = Γ_in k (l k) ∧ xhat k = x_in k (l k) ∧ tx k = tx_in k (l k) ∧ s k = s_in k (l k)) :
    IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s := by
  rw [isPdpbRun_iff]
  refine ⟨hlam, hε, hxhat₀, hxhat_zero, fun k hk ↦ ?_⟩
  obtain ⟨hl, hrun, hgap, hΓ, hx, htx, hs⟩ := hcycles k hk
  rw [hΓ, hx, htx, hs]
  exact ⟨hrun.closedConvex_Γ hl, hrun.Γ_le_f hl, hrun.h_x_ne_top hl, hrun.h_tx_ne_top hl,
    hrun.isMin_x hl, hrun.s_mem_subdiff_Γ hl, hrun.neg_s_mem_subdiff_proxReg hl, hgap⟩

/-! ### Basic properties of PDPB (`ser-lemma1`) -/

/-- Model minorization `\Gamma_k ≤ f` and conjugate dominance `f^* ≤ \Gamma_k^*`
(`\label{ser-lemma1}`(a)). -/
theorem pdpb_model_le_and_conjugate_ge (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ u, Γ k u ≤ f u) ∧ ∀ y, TauCeti.fenchelConjugate (innerₗ H) f y ≤
      TauCeti.fenchelConjugate (innerₗ H) (Γ k) y :=
  ⟨hr.Γ_le_f hk, TauCeti.fenchelConjugate_antitone (innerₗ H) (hr.Γ_le_f hk)⟩

/-- Subgradient inclusions `s_k ∈ \partial \Gamma_k(\hat x_k)` and
`-s_k + \lambda^{-1}(\hat x_{k-1} - \hat x_k) ∈ \partial h(\hat x_k)`
(`\label{ser-lemma1}`(b)). -/
theorem pdpb_subdiff_dual (hh : IsClosedConvex h)
    (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ} (hk : 1 ≤ k) :
    s k ∈ TauCeti.subdifferential (innerₗ H) (Γ k) (xhat k) ∧
      -s k + lam⁻¹ • (xhat (k - 1) - xhat k) ∈
        TauCeti.subdifferential (innerₗ H) h (xhat k) :=
  ⟨hr.s_mem_subdiff_Γ hk,
    (mem_subdifferential_proxRegularizer_iff hh hr.lam_pos (xhat (k - 1)) (xhat k) (-s k)).mp
      (hr.neg_s_mem_subdiff_proxReg hk)⟩

/-- Proximal objective bound `\phi^\lambda(\tilde x_k) ≤ \bar\varepsilon + m_k` and explicit
expansion of `m_k` at `\hat x_k` (`\label{ser-lemma1}`(c)). -/
theorem pdpb_proxObjective_tx_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    {k : ℕ} (hk : 1 ≤ k) :
    proxObjective f h lam (xhat (k - 1)) (tx k) ≠ ⊥ ∧
      proxObjective f h lam (xhat (k - 1)) (tx k) ≠ ⊤ ∧
      (proxObjective f h lam (xhat (k - 1)) (tx k)).toReal ≤
        εbar + (pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k)).toReal ∧
      (pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k)).toReal =
        (Γ k (xhat k)).toReal + (h (xhat k)).toReal +
          ‖xhat k - xhat (k - 1)‖ ^ 2 / (2 * lam) := by
  have htx_h := hr.h_tx_ne_top hk; have hx_h := hr.h_xhat_ne_top hk
  have hΓ_top := ne_top_of_le_ne_top (hdom (xhat k) hx_h) (hr.Γ_le_f hk _)
  have hobj_top : proxObjective f h lam (xhat (k - 1)) (tx k) ≠ ⊤ := by
    rw [proxObjective_def,
      ereal_add_ne_top_iff (hf.ne_bot _) (proxRegularizer_ne_bot (hh.ne_bot _) _ _)]
    exact ⟨hdom _ htx_h, (proxRegularizer_ne_top_iff (hh.ne_bot _) _ _).mpr htx_h⟩
  have hgap := hr.pdcpGap_le hk; rw [pdcpGap_def] at hgap
  refine ⟨proxObjective_ne_bot (hf.ne_bot _) (hh.ne_bot _) lam _, hobj_top, by linarith, ?_⟩
  rw [toReal_pdcpModelVal ((hr.closedConvex_Γ hk).ne_bot _) hΓ_top (hh.ne_bot _) hx_h,
    toReal_proxRegularizer (hh.ne_bot _) hx_h, add_assoc]

/-! ### Key ergodic primal-dual gap rate (`prop:pd-key`) -/

/-- Summed Fenchel–Young identity at `\hat x_k`. -/
theorem pdpb_model_fenchel_sum_eq (hh : IsClosedConvex h)
    (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s) {k : ℕ} (hk : 1 ≤ k) :
    (Γ k (xhat k)).toReal + (h (xhat k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (Γ k) (s k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) h
          (-s k + lam⁻¹ • (xhat (k - 1) - xhat k))).toReal =
      lam⁻¹ * ⟪xhat k, xhat (k - 1) - xhat k⟫ := by
  obtain ⟨hs, hg⟩ := pdpb_subdiff_dual hh hr hk
  have h1 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hs
  have h2 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hg
  rw [innerₗ_apply_apply] at h1 h2
  have hsum_inner : ⟪xhat k, s k⟫ + ⟪xhat k, -s k + lam⁻¹ • (xhat (k - 1) - xhat k)⟫ =
      lam⁻¹ * ⟪xhat k, xhat (k - 1) - xhat k⟫ := by
    rw [← inner_add_right, add_neg_cancel_left, inner_smul_right]
  linarith

/-- Averaged primal-dual inequality with `\bar g_k`. -/
theorem pdpb_avg_gap_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    {k : ℕ} (hk : 1 ≤ k) :
    let g : ℕ → H := fun i ↦ -s i + lam⁻¹ • (xhat (i - 1) - xhat i)
    avgIcc g k + avgIcc s k = (lam * (k : ℝ))⁻¹ • (xhat 0 - xhat k) ∧
      f (avgIcc tx k) + h (avgIcc tx k) ≠ ⊥ ∧ f (avgIcc tx k) + h (avgIcc tx k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) h (avgIcc g k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) h (avgIcc g k) ≠ ⊤ ∧
      (f (avgIcc tx k) + h (avgIcc tx k)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) h (avgIcc g k)).toReal ≤
        εbar + (‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2) / (2 * lam * (k : ℝ)) := by
  intro g
  have hlam := hr.lam_pos; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have htelesc : avgIcc g k + avgIcc s k = (lam * (k : ℝ))⁻¹ • (xhat 0 - xhat k) := by
    rw [avgIcc_def, avgIcc_def, ← smul_add, ← Finset.sum_add_distrib]
    have hterm : ∀ i, g i + s i = lam⁻¹ • (xhat (i - 1) - xhat i) := fun _ ↦ by dsimp [g]; abel
    simp only [hterm, ← Finset.smul_sum, sum_Icc_sub_pred, smul_smul, mul_inv_rev, mul_comm]
  set phi : H → EReal := fun z ↦ f z + h z
  have hphi_bot : ∀ z, phi z ≠ ⊥ := fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot z, hh.ne_bot z⟩
  have hfstar_bot : ∀ y, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊥ :=
    fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) (hdom _ hr.h_xhat₀_ne_top) y
  have hhstar_bot : ∀ y, TauCeti.fenchelConjugate (innerₗ H) h y ≠ ⊥ :=
    fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) hr.h_xhat₀_ne_top y
  have hconv_phi := convex_epigraph_add hf.ne_bot hh.ne_bot hf.convex_epigraph hh.convex_epigraph
  have havg_phi := toReal_avgIcc_le hphi_bot hconv_phi hk fun i hi ↦ by
    have hi_h := hr.h_tx_ne_top (Finset.mem_Icc.mp hi).1
    exact (ereal_add_ne_top_iff (hf.ne_bot _) (hh.ne_bot _)).mpr ⟨hdom _ hi_h, hi_h⟩
  have havg_fs := toReal_avgIcc_le hfstar_bot
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f) hk fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      exact ne_top_of_le_ne_top
        (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H)
          (hr.s_mem_subdiff_Γ hi1))
        (TauCeti.fenchelConjugate_antitone (innerₗ H) (hr.Γ_le_f hi1) (s i))
  have havg_hg := toReal_avgIcc_le hhstar_bot
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) h) hk fun i hi ↦
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H)
        (pdpb_subdiff_dual hh hr (Finset.mem_Icc.mp hi).1).2
  have hstep : ∀ i ∈ Finset.Icc 1 k,
      (phi (tx i)).toReal + (TauCeti.fenchelConjugate (innerₗ H) f (s i)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) h (g i)).toReal ≤
        εbar + (‖xhat (i - 1)‖ ^ 2 / (2 * lam) - ‖xhat i‖ ^ 2 / (2 * lam)) := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1; have htx_h := hr.h_tx_ne_top hi1
    have hphi_le_prox : (phi (tx i)).toReal ≤
        (proxObjective f h lam (xhat (i - 1)) (tx i)).toReal := by
      rw [EReal.toReal_add (hdom _ htx_h) (hf.ne_bot _) htx_h (hh.ne_bot _),
        toReal_proxObjective (hf.ne_bot _) (hdom _ htx_h) (hh.ne_bot _) htx_h]
      linarith [(by positivity : 0 ≤ ‖tx i - xhat (i - 1)‖ ^ 2 / (2 * lam))]
    have hconj_le := EReal.toReal_le_toReal ((pdpb_model_le_and_conjugate_ge hr hi1).2 (s i))
      (hfstar_bot (s i))
      (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (hr.s_mem_subdiff_Γ hi1))
    obtain ⟨_, _, hc1, hc2⟩ := pdpb_proxObjective_tx_le hf hh hdom hr hi1
    have hfy := pdpb_model_fenchel_sum_eq hh hr hi1
    have hquad : ‖xhat i - xhat (i - 1)‖ ^ 2 / (2 * lam) +
        lam⁻¹ * ⟪xhat i, xhat (i - 1) - xhat i⟫ =
        ‖xhat (i - 1)‖ ^ 2 / (2 * lam) - ‖xhat i‖ ^ 2 / (2 * lam) := by
      have hmul := congrArg (fun t ↦ lam⁻¹ * t)
        (half_norm_sub_sq_add_inner_eq (xhat i) (xhat (i - 1)))
      field_simp [ne_of_gt hlam] at hmul ⊢; linarith
    dsimp only [g]; linarith
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, sum_Icc_sub_pred (fun j ↦ ‖xhat j‖ ^ 2 / (2 * lam)) k] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hk_pos))
  have hrhs_eq : (k : ℝ)⁻¹ * ((k : ℝ) * εbar +
      (‖xhat 0‖ ^ 2 / (2 * lam) - ‖xhat k‖ ^ 2 / (2 * lam))) =
      εbar + (‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2) / (2 * lam * (k : ℝ)) := by
    field_simp [ne_of_gt hlam, ne_of_gt hk_pos]
  rw [mul_add, mul_add, hrhs_eq] at hmul
  exact ⟨htelesc, hphi_bot (avgIcc tx k), havg_phi.1, hfstar_bot (avgIcc s k), havg_fs.1,
    hhstar_bot (avgIcc g k), havg_hg.1, by linarith [havg_phi.2, havg_fs.2, havg_hg.2]⟩

/-- Real-valued primal-dual gap bound with ball-constrained conjugate `\hat h^*(-\bar s_k)`,
proved directly via Fenchel–Young and completion of squares on `B(\hat x_0, 6 d_0)`. -/
theorem toReal_pdpb_primalDualGap_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hd₀ : 0 ≤ d₀) {k : ℕ} (hk : 1 ≤ k) :
    f (avgIcc tx k) + h (avgIcc tx k) ≠ ⊥ ∧ f (avgIcc tx k) + h (avgIcc tx k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
        (-avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
        (-avgIcc s k) ≠ ⊤ ∧
      (f (avgIcc tx k) + h (avgIcc tx k)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
            (-avgIcc s k)).toReal ≤ εbar + 18 * d₀ ^ 2 / (lam * (k : ℝ)) := by
  have hlam := hr.lam_pos; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨htelesc, hphi_bot, hphi_top, hfs_bot, hfs_top, hhg_bot, hhg_top, havg⟩ :=
    pdpb_avg_gap_le hf hh hdom hr hk
  set g : ℕ → H := fun i ↦ -s i + lam⁻¹ • (xhat (i - 1) - xhat i)
  set hhat := ballConstrainedRegularizer h xhat₀ (6 * d₀)
  have hhat_x0 : hhat xhat₀ ≠ ⊤ :=
    (ballConstrainedRegularizer_ne_top_iff (hh.ne_bot xhat₀) xhat₀ (6 * d₀)).mpr
      ⟨hr.h_xhat₀_ne_top, Metric.mem_closedBall_self (by linarith)⟩
  have hhhat_bot : ∀ u, hhat u ≠ ⊥ := fun u ↦
    ballConstrainedRegularizer_ne_bot (hh.ne_bot u) xhat₀ (6 * d₀)
  set C : ℝ := εbar + 18 * d₀ ^ 2 / (lam * (k : ℝ)) -
    (f (avgIcc tx k) + h (avgIcc tx k)).toReal -
    (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal
  have hu_bound : ∀ u, hhat u ≠ ⊤ → ⟪u, -avgIcc s k⟫ - (hhat u).toReal ≤ C := by
    intro u hu
    obtain ⟨hu_h, hu_mem⟩ :=
      (ballConstrainedRegularizer_ne_top_iff (hh.ne_bot u) xhat₀ (6 * d₀)).mp hu
    have hhhat_u : hhat u = h u := ballConstrainedRegularizer_of_mem h xhat₀ (6 * d₀) hu_mem
    rw [hhhat_u]
    have hnorm_u : ‖u - xhat₀‖ ≤ 6 * d₀ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hu_mem
    have hneg_s : -avgIcc s k = avgIcc g k + (lam * (k : ℝ))⁻¹ • (xhat k - xhat 0) := by
      rw [show -avgIcc s k = avgIcc g k - (avgIcc g k + avgIcc s k) by abel, htelesc,
        sub_eq_add_neg, ← smul_neg, neg_sub]
    have hfy_e := TauCeti.sub_le_fenchelConjugate (B := innerₗ H) h u (avgIcc g k)
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hu_h (hh.ne_bot u), ← EReal.coe_sub,
      ← EReal.coe_toReal hhg_top hhg_bot, EReal.coe_le_coe_iff] at hfy_e
    have hsq_le : 2 * ⟪u, xhat k - xhat 0⟫ + ‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2 ≤ 36 * d₀ ^ 2 := by
      have hsq_id : 2 * ⟪u, xhat k - xhat 0⟫ + ‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2 =
          ‖u - xhat 0‖ ^ 2 - ‖u - xhat k‖ ^ 2 := by
        rw [norm_sub_sq_real u (xhat 0), norm_sub_sq_real u (xhat k), inner_sub_right]; ring
      rw [hsq_id, hr.xhat_zero]; nlinarith [norm_nonneg (u - xhat₀), sq_nonneg ‖u - xhat k‖]
    have hdiv_le : (lam * (k : ℝ))⁻¹ * ⟪u, xhat k - xhat 0⟫ +
        (‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2) / (2 * lam * (k : ℝ)) ≤ 18 * d₀ ^ 2 / (lam * (k : ℝ)) := by
      have hrew : (lam * (k : ℝ))⁻¹ * ⟪u, xhat k - xhat 0⟫ +
          (‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2) / (2 * lam * (k : ℝ)) =
          (2 * ⟪u, xhat k - xhat 0⟫ + ‖xhat 0‖ ^ 2 - ‖xhat k‖ ^ 2) / (2 * lam * (k : ℝ)) := by
        field_simp [ne_of_gt hlam, ne_of_gt hk_pos]; ring
      rw [hrew]; exact (div_le_div_of_nonneg_right hsq_le (by positivity)).trans_eq (by ring)
    rw [hneg_s, inner_add_right, inner_smul_right]; dsimp only [C]; linarith
  have hhhat_conj_le : TauCeti.fenchelConjugate (innerₗ H) hhat (-avgIcc s k) ≤ (C : EReal) :=
    TauCeti.fenchelConjugate_le (innerₗ H) fun u ↦ by
      rw [innerₗ_apply_apply]
      by_cases hu : hhat u = ⊤
      · rw [hu]; simp
      · rw [← EReal.coe_toReal hu (hhhat_bot u), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hu_bound u hu
  have hhhat_conj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hhat_x0 (-avgIcc s k)
  have hhhat_conj_top := ne_top_of_le_ne_top (EReal.coe_ne_top C) hhhat_conj_le
  have hhhat_real : (TauCeti.fenchelConjugate (innerₗ H) hhat (-avgIcc s k)).toReal ≤ C := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hhhat_conj_top hhhat_conj_bot]
  exact ⟨hphi_bot, hphi_top, hfs_bot, hfs_top, hhhat_conj_bot, hhhat_conj_top, by
    dsimp only [C] at hhhat_real; linarith⟩

/-- Extended-real primal-dual gap bound for PDPB. -/
theorem pdpb_primalDualGap_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hd₀ : 0 ≤ d₀) {k : ℕ} (hk : 1 ≤ k) :
    f (avgIcc tx k) + h (avgIcc tx k) + TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
        TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
          (-avgIcc s k) ≤ ((εbar + 18 * d₀ ^ 2 / (lam * (k : ℝ)) : ℝ) : EReal) := by
  obtain ⟨hphi_bot, hphi_top, hfs_bot, hfs_top, hh_bot, hh_top, hle⟩ :=
    toReal_pdpb_primalDualGap_le hf hh hdom hr hd₀ hk
  rw [← EReal.coe_toReal hphi_top hphi_bot, ← EReal.coe_toReal hfs_top hfs_bot,
    ← EReal.coe_toReal hh_top hh_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hle

/-! ### Iterate boundedness in `B(\hat x_0, 6 d_0)` (`lem:bound`) -/

/-- Strong-convexity quadratic growth at `\hat x_k`. -/
theorem pdpb_modelVal_quad_growth (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    {k : ℕ} (hk : 1 ≤ k) {u : H} (hu : h u ≠ ⊤) :
    (pdcpModelVal (Γ k) h lam (xhat (k - 1)) (xhat k)).toReal + ‖u - xhat k‖ ^ 2 / (2 * lam) ≤
      (proxObjective f h lam (xhat (k - 1)) u).toReal := by
  have hx_h := hr.h_xhat_ne_top hk
  have hΓ_x := ne_top_of_le_ne_top (hdom _ hx_h) (hr.Γ_le_f hk _)
  have hΓ_u := ne_top_of_le_ne_top (hdom _ hu) (hr.Γ_le_f hk _)
  have hmin : ∀ z, Γ k (xhat k) + proxRegularizer h lam (xhat (k - 1)) (xhat k) ≤
      Γ k z + proxRegularizer h lam (xhat (k - 1)) z := fun z ↦ by
    simpa only [pdcpModelVal_def] using hr.isMin_xhat hk z
  have hq := toReal_add_proxRegularizer_quad_growth (hr.closedConvex_Γ hk).ne_bot hh.ne_bot
    (hr.closedConvex_Γ hk).convex_epigraph hh.convex_epigraph hr.lam_pos hΓ_x hx_h hmin hΓ_u hu
  have hΓ_le_f := EReal.toReal_le_toReal (hr.Γ_le_f hk u) ((hr.closedConvex_Γ hk).ne_bot u)
    (hdom u hu)
  rw [toReal_proxRegularizer (hh.ne_bot u) hu] at hq
  rw [toReal_pdcpModelVal ((hr.closedConvex_Γ hk).ne_bot _) hΓ_x (hh.ne_bot _) hx_h,
    toReal_proxObjective (hf.ne_bot u) (hdom u hu) (hh.ne_bot u) hu]; linarith

/-- Squared distance bound `‖\hat x_k - x_0^*‖^2 ≤ d_0^2 + 2 k \lambda \bar\varepsilon` along
PDPB. -/
theorem pdpb_dist_sq_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) (k : ℕ) :
    ‖xhat k - xStar‖ ^ 2 ≤ d₀ ^ 2 + 2 * (k : ℝ) * lam * εbar := by
  have hlam := hr.lam_pos
  induction k with
  | zero =>
    rw [hr.xhat_zero, norm_sub_rev, Nat.cast_zero]; nlinarith [norm_nonneg (xStar - xhat₀)]
  | succ i ih =>
    have hi1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hq := pdpb_modelVal_quad_growth hf hh hdom hr hi1 hxStar_dom
    obtain ⟨_, _, htx_bound, _⟩ := pdpb_proxObjective_tx_le hf hh hdom hr hi1
    rw [Nat.add_sub_cancel] at hq htx_bound
    have htx_h := hr.h_tx_ne_top hi1
    have hphi_tx : (f (tx (i + 1)) + h (tx (i + 1))).toReal ≤
        (proxObjective f h lam (xhat i) (tx (i + 1))).toReal := by
      rw [EReal.toReal_add (hdom _ htx_h) (hf.ne_bot _) htx_h (hh.ne_bot _),
        toReal_proxObjective (hf.ne_bot _) (hdom _ htx_h) (hh.ne_bot _) htx_h]
      linarith [(by positivity : 0 ≤ ‖tx (i + 1) - xhat i‖ ^ 2 / (2 * lam))]
    have hprox_star : (proxObjective f h lam (xhat i) xStar).toReal =
        (f xStar + h xStar).toReal + ‖xStar - xhat i‖ ^ 2 / (2 * lam) := by
      rw [EReal.toReal_add (hdom _ hxStar_dom) (hf.ne_bot _) hxStar_dom (hh.ne_bot _),
        toReal_proxObjective (hf.ne_bot _) (hdom _ hxStar_dom) (hh.ne_bot _) hxStar_dom]
    have hopt := hxStar_opt (tx (i + 1)) htx_h
    rw [hprox_star, norm_sub_rev xStar (xhat (i + 1)), norm_sub_rev xStar (xhat i)] at hq
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : ‖xhat (i + 1) - xStar‖ ^ 2 / (2 * lam) ≤
        εbar + ‖xhat i - xStar‖ ^ 2 / (2 * lam)) (by positivity : (0 : ℝ) ≤ 2 * lam)
    have hsimp_l : (2 * lam) * (‖xhat (i + 1) - xStar‖ ^ 2 / (2 * lam)) =
        ‖xhat (i + 1) - xStar‖ ^ 2 := by field_simp [ne_of_gt hlam]
    have hsimp_r : (2 * lam) * (εbar + ‖xhat i - xStar‖ ^ 2 / (2 * lam)) =
        2 * lam * εbar + ‖xhat i - xStar‖ ^ 2 := by field_simp [ne_of_gt hlam]
    rw [hsimp_l, hsimp_r] at hmul; push_cast; linarith

/-- Distance bound `‖\hat x_k - x_0^*‖ ≤ 3 d_0` for `k ≤ 2 d_0^2 / (\lambda \bar\varepsilon)`. -/
theorem pdpb_xhat_dist_star_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) {k : ℕ} (hk : (k : ℝ) ≤ 2 * d₀ ^ 2 / (lam * εbar)) :
    ‖xhat k - xStar‖ ≤ 3 * d₀ := by
  have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hkle : (k : ℝ) * (lam * εbar) ≤ 2 * d₀ ^ 2 :=
    (le_div_iff₀ (mul_pos hr.lam_pos hr.εbar_pos)).mp hk
  have hlam := hr.lam_pos; have hε := hr.εbar_pos
  calc ‖xhat k - xStar‖
      = Real.sqrt (‖xhat k - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (d₀ ^ 2 + 2 * (k : ℝ) * lam * εbar) :=
        Real.sqrt_le_sqrt (pdpb_dist_sq_le hf hh hdom hr hxStar_dom hxStar_opt hd₀ k)
    _ ≤ Real.sqrt (d₀ ^ 2) + Real.sqrt (2 * (k : ℝ) * lam * εbar) :=
        sqrt_add_le_sqrt_add_sqrt (sq_nonneg d₀) (by positivity)
    _ ≤ d₀ + Real.sqrt ((2 * d₀) ^ 2) := by
        rw [Real.sqrt_sq hd₀_nonneg]; exact add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith))
    _ = 3 * d₀ := by rw [Real.sqrt_sq (by positivity)]; ring

/-- Distance bound `‖\tilde x_k - \hat x_k‖^2 ≤ 2 \lambda \bar\varepsilon` and its square-root
form at cycle `k ≥ 1`. -/
theorem pdpb_tx_dist_xhat_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖tx k - xhat k‖ ^ 2 ≤ 2 * lam * εbar ∧ ‖tx k - xhat k‖ ≤ Real.sqrt (2 * lam * εbar) := by
  have hlam := hr.lam_pos
  have hq := pdpb_modelVal_quad_growth hf hh hdom hr hk (hr.h_tx_ne_top hk)
  have hgap := hr.pdcpGap_le hk; rw [pdcpGap_def] at hgap
  have hsq : ‖tx k - xhat k‖ ^ 2 ≤ 2 * lam * εbar := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : ‖tx k - xhat k‖ ^ 2 / (2 * lam) ≤ εbar) (by positivity : (0 : ℝ) ≤ 2 * lam)
    have hsimp : (2 * lam) * (‖tx k - xhat k‖ ^ 2 / (2 * lam)) = ‖tx k - xhat k‖ ^ 2 := by
      field_simp [ne_of_gt hlam]
    linarith
  exact ⟨hsq, (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)⟩

/-- Containment of `\hat x_k` and `\tilde x_k` in `B(\hat x_0, 6 d_0)`. -/
theorem pdpb_iterates_mem_closedBall (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) (hlam_le : lam ≤ 2 * d₀ ^ 2 / εbar)
    {k : ℕ} (hk_le : (k : ℝ) ≤ 2 * d₀ ^ 2 / (lam * εbar)) :
    ‖xhat k - xhat₀‖ ≤ 4 * d₀ ∧ xhat k ∈ Metric.closedBall xhat₀ (6 * d₀) ∧
      (1 ≤ k → tx k ∈ Metric.closedBall xhat₀ (6 * d₀)) := by
  have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hxhat_star := pdpb_xhat_dist_star_le hf hh hdom hr hxStar_dom hxStar_opt hd₀ hk_le
  have hxhat_4d : ‖xhat k - xhat₀‖ ≤ 4 * d₀ := by
    have htri : ‖xhat k - xhat₀‖ ≤ ‖xhat k - xStar‖ + ‖xStar - xhat₀‖ := by
      rw [show xhat k - xhat₀ = (xhat k - xStar) + (xStar - xhat₀) by abel]; exact norm_add_le _ _
    linarith
  refine ⟨hxhat_4d, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, fun hk1 ↦ ?_⟩
  have htx_dist := (pdpb_tx_dist_xhat_le hf hh hdom hr hk1).2
  have hlam_mul : lam * εbar ≤ 2 * d₀ ^ 2 := (le_div_iff₀ hr.εbar_pos).mp hlam_le
  have hsqrt_le : Real.sqrt (2 * lam * εbar) ≤ 2 * d₀ :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
  rw [Metric.mem_closedBall, dist_eq_norm]
  have htri : ‖tx k - xhat₀‖ ≤ ‖xhat k - xhat₀‖ + ‖tx k - xhat k‖ := by
    rw [show tx k - xhat₀ = (xhat k - xhat₀) + (tx k - xhat k) by abel]; exact norm_add_le _ _
  linarith

/-! ### Outer cycle complexity of PDPB (`prop:pdpb`) -/

/-- Ball-constrained primal-dual gap rate
`\hat\phi(\bar x_k) + f^*(\bar s_k) + \hat h^*(-\bar s_k) ≤ \bar\varepsilon + 18 d_0^2 /
(\lambda k)`. -/
theorem pdpb_constrained_gap_le (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) (hlam_le : lam ≤ 2 * d₀ ^ 2 / εbar)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ 2 * d₀ ^ 2 / (lam * εbar)) :
    avgIcc tx k ∈ Metric.closedBall xhat₀ (6 * d₀) ∧
      ballConstrainedObjective f h xhat₀ (6 * d₀) (avgIcc tx k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
            (-avgIcc s k) ≤ ((εbar + 18 * d₀ ^ 2 / (lam * (k : ℝ)) : ℝ) : EReal) := by
  have havg_mem : avgIcc tx k ∈ Metric.closedBall xhat₀ (6 * d₀) :=
    avgIcc_mem_of_convex (convex_closedBall xhat₀ (6 * d₀)) hk1 fun i hi ↦ by
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      exact (pdpb_iterates_mem_closedBall hf hh hdom hr hxStar_dom hxStar_opt hd₀ hlam_le
        ((Nat.cast_le.mpr hik).trans hk_le)).2.2 hi1
  refine ⟨havg_mem, ?_⟩
  rw [ballConstrainedObjective_of_mem f h xhat₀ (6 * d₀) havg_mem]
  exact pdpb_primalDualGap_le hf hh hdom hr ((norm_nonneg _).trans hd₀) hk1

/-- Exact `10 \bar\varepsilon` outer complexity bound when `2 d_0^2 / (\lambda \bar\varepsilon)`
is attained at a positive integer `k`. -/
theorem pdpb_outer_complexity_exact (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_eq : (k : ℝ) = 2 * d₀ ^ 2 / (lam * εbar)) :
    avgIcc tx k ∈ Metric.closedBall xhat₀ (6 * d₀) ∧
      ballConstrainedObjective f h xhat₀ (6 * d₀) (avgIcc tx k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
            (-avgIcc s k) ≤ ((10 * εbar : ℝ) : EReal) := by
  have hlam := hr.lam_pos; have hε := hr.εbar_pos
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hprod : lam * εbar * (k : ℝ) = 2 * d₀ ^ 2 := by
    rw [hk_eq]; field_simp [ne_of_gt hlam, ne_of_gt hε]
  have hlam_le : lam ≤ 2 * d₀ ^ 2 / εbar := (le_div_iff₀ hε).mpr (by nlinarith [mul_pos hlam hε])
  obtain ⟨hmem, hgap⟩ := pdpb_constrained_gap_le hf hh hdom hr hxStar_dom hxStar_opt hd₀ hlam_le
    hk1 (le_of_eq hk_eq)
  refine ⟨hmem, hgap.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have hdiv : 18 * d₀ ^ 2 / (lam * (k : ℝ)) = 9 * εbar := by
    rw [div_eq_iff (ne_of_gt (by positivity : 0 < lam * (k : ℝ)))]; nlinarith
  linarith

/-- Unconditional outer cycle complexity for all `\lambda ≤ 2 d_0^2 / \bar\varepsilon` at
`k = \lfloor 2 d_0^2 / (\lambda \bar\varepsilon) \rfloor`. -/
theorem pdpb_outer_complexity_floor (hf : IsClosedConvex f) (hh : IsClosedConvex h)
    (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) (hlam_le : lam ≤ 2 * d₀ ^ 2 / εbar) :
    let k := ⌊2 * d₀ ^ 2 / (lam * εbar)⌋₊
    1 ≤ k ∧ (k : ℝ) ≤ 2 * d₀ ^ 2 / (lam * εbar) ∧
      avgIcc tx k ∈ Metric.closedBall xhat₀ (6 * d₀) ∧
      ballConstrainedObjective f h xhat₀ (6 * d₀) (avgIcc tx k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
            (-avgIcc s k) ≤ ((19 * εbar : ℝ) : EReal) ∧
      (2 * d₀ ^ 2 / (lam * εbar) = (k : ℝ) →
        ballConstrainedObjective f h xhat₀ (6 * d₀) (avgIcc tx k) +
            TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
            TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
              (-avgIcc s k) ≤ ((10 * εbar : ℝ) : EReal)) := by
  intro k
  have hlam := hr.lam_pos; have hε := hr.εbar_pos
  set R : ℝ := 2 * d₀ ^ 2 / (lam * εbar)
  have hR1 : 1 ≤ R := (one_le_div (mul_pos hlam hε)).mpr ((le_div_iff₀ hε).mp hlam_le)
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hR1)
  have hkR : (k : ℝ) ≤ R := Nat.floor_le (by linarith)
  obtain ⟨hmem, hgap⟩ := pdpb_constrained_gap_le hf hh hdom hr hxStar_dom hxStar_opt hd₀ hlam_le
    hk1 hkR
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlt2k : R < 2 * (k : ℝ) := by linarith [Nat.lt_floor_add_one R]
  have hdiv_le : 18 * d₀ ^ 2 / (lam * (k : ℝ)) ≤ 18 * εbar := by
    rw [div_le_iff₀ (by positivity)]
    have hR_def : 2 * d₀ ^ 2 = R * (lam * εbar) := by
      dsimp only [R]; field_simp [ne_of_gt hlam, ne_of_gt hε]
    nlinarith
  refine ⟨hk1, hkR, hmem, hgap.trans (EReal.coe_le_coe_iff.mpr (by linarith)), fun heq ↦ ?_⟩
  exact (pdpb_outer_complexity_exact hf hh hdom hr hxStar_dom hxStar_opt hd₀ hk1 heq.symm).2

end PdpbAnalysis

/-! ### Universal bound on the first cutting-plane gap (`lem:t1`) -/

section Complexity

variable {f h : H → EReal} {f' : H → H} {M lam εbar d₀ : ℝ} {xhat₀ xStar : H}

/-- Universal bound on the first-step iterate displacement and cutting-plane gap from any prox
center `x_prev ∈ \mathrm{dom}\,h` satisfying `‖x_prev - x_0^*‖ ≤ 3 d_0`. -/
theorem pdcp_first_gap_le_of_dist_le {x_prev x₁ : H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx_prev : h x_prev ≠ ⊤)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x_prev - xStar‖ ≤ 3 * d₀) (hx₁_dom : h x₁ ≠ ⊤)
    (hx₁_min : ∀ u, pdcpModelVal (erealLinearization f f' x_prev) h lam x_prev x₁ ≤
      pdcpModelVal (erealLinearization f f' x_prev) h lam x_prev u) :
    ‖x₁ - x_prev‖ ≤ 2 * (3 * d₀ + lam * M) ∧
      pdcpGap f h lam x_prev (erealLinearization f f' x_prev) x₁ x₁ ≤
        4 * M * (3 * d₀ + lam * M) := by
  have hM : 0 < M := ho.M_pos
  have hpds : IsPdsStep f h f' lam x_prev x₁ (f' x_prev) :=
    isPdsStep_iff.mpr ⟨rfl, hx₁_dom, fun u ↦ by simpa only [pdcpModelVal_def] using hx₁_min u⟩
  have hstep := pds_step_le ho hlam hx_prev hpds hxStar_dom
  have hlin := linearization_le_toReal (ho.subgrad hx_prev) (ho.dom_subset hxStar_dom)
  have hstar_sum := EReal.toReal_add (ho.dom_subset hxStar_dom) (ho.closedConvex_f.ne_bot _)
    hxStar_dom (ho.closedConvex_h.ne_bot _)
  have hopt := hxStar_opt x₁ hx₁_dom
  have hsq : ‖xStar - x₁‖ ^ 2 ≤ ‖xStar - x_prev‖ ^ 2 + (2 * lam * M) ^ 2 := by
    have hmul := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam)
      (by linarith : 0 ≤ 2 * lam * M ^ 2 + ‖xStar - x_prev‖ ^ 2 / (2 * lam) -
        ‖xStar - x₁‖ ^ 2 / (2 * lam))
    have hsimp : (2 * lam) * (2 * lam * M ^ 2 + ‖xStar - x_prev‖ ^ 2 / (2 * lam) -
        ‖xStar - x₁‖ ^ 2 / (2 * lam)) =
        (2 * lam * M) ^ 2 + ‖xStar - x_prev‖ ^ 2 - ‖xStar - x₁‖ ^ 2 := by
      field_simp [ne_of_gt hlam]
    linarith
  have hnorm_x₁_star : ‖x₁ - xStar‖ ≤ ‖x_prev - xStar‖ + 2 * lam * M := by
    rw [norm_sub_rev x₁ xStar, ← Real.sqrt_sq (norm_nonneg (xStar - x₁))]
    exact (Real.sqrt_le_sqrt hsq).trans ((sqrt_add_le_sqrt_add_sqrt (sq_nonneg _)
      (sq_nonneg _)).trans_eq (by
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity), norm_sub_rev xStar]))
  have hdisp : ‖x₁ - x_prev‖ ≤ 2 * (3 * d₀ + lam * M) := by
    have htri : ‖x₁ - x_prev‖ ≤ ‖x₁ - xStar‖ + ‖x_prev - xStar‖ := by
      rw [show x₁ - x_prev = (x₁ - xStar) + (xStar - x_prev) by abel, norm_sub_rev x_prev xStar]
      exact norm_add_le _ _
    linarith
  refine ⟨hdisp, ?_⟩
  rw [pdcpGap_def,
    toReal_proxObjective (ho.closedConvex_f.ne_bot _) (ho.dom_subset hx₁_dom)
      (ho.closedConvex_h.ne_bot _) hx₁_dom,
    toReal_pdcpModelVal (erealLinearization_ne_bot _ _ _ _) (erealLinearization_ne_top _ _ _ _)
      (ho.closedConvex_h.ne_bot _) hx₁_dom,
    toReal_erealLinearization, toReal_proxRegularizer (ho.closedConvex_h.ne_bot _) hx₁_dom]
  nlinarith [toReal_sub_linearization_le ho hx₁_dom hx_prev]

/-- First-step cutting-plane gap bound directly along an `IsPdcpRun` initialized at `x_prev` with
`‖x_prev - x_0^*‖ ≤ 3 d_0`. -/
theorem IsPdcpRun.first_gap_le_of_dist_le {x_prev : H} {tau : ℕ → ℝ}
    {Γ_in : ℕ → H → EReal} {x_in tx_in s_in : ℕ → H} (ho : IsCncoOracle f h f' M)
    (hr_in : IsPdcpRun f h f' lam x_prev tau Γ_in x_in tx_in s_in) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x_prev - xStar‖ ≤ 3 * d₀) :
    ‖x_in 1 - x_prev‖ ≤ 2 * (3 * d₀ + lam * M) ∧
      pdcpGap f h lam x_prev (Γ_in 1) (x_in 1) (tx_in 1) ≤ 4 * M * (3 * d₀ + lam * M) := by
  have hmin : ∀ u, pdcpModelVal (erealLinearization f f' x_prev) h lam x_prev (x_in 1) ≤
      pdcpModelVal (erealLinearization f f' x_prev) h lam x_prev u := by
    rw [← hr_in.Γ_one]; exact hr_in.isMin_x le_rfl
  rw [hr_in.Γ_one, hr_in.tx_one]
  exact pdcp_first_gap_le_of_dist_le ho hr_in.lam_pos hr_in.h_x₀_ne_top hxStar_dom hxStar_opt
    hdist (hr_in.h_x_ne_top le_rfl) hmin

/-- Universal bound `t_{i_k} ≤ 4 M (3 d_0 + \lambda M)` on the first cutting-plane gap of cycle
`k` in PDPB. -/
theorem pdpb_first_gap_le {x₁ : H} {Γ : ℕ → H → EReal} {xhat tx s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_prev : (k : ℝ) - 1 ≤ 2 * d₀ ^ 2 / (lam * εbar)) (hx₁_dom : h x₁ ≠ ⊤)
    (hx₁_min : ∀ u,
      pdcpModelVal (erealLinearization f f' (xhat (k - 1))) h lam (xhat (k - 1)) x₁ ≤
        pdcpModelVal (erealLinearization f f' (xhat (k - 1))) h lam (xhat (k - 1)) u) :
    ‖x₁ - xhat (k - 1)‖ ≤ 2 * (3 * d₀ + lam * M) ∧
      pdcpGap f h lam (xhat (k - 1)) (erealLinearization f f' (xhat (k - 1))) x₁ x₁ ≤
        4 * M * (3 * d₀ + lam * M) := by
  have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ 2 * d₀ ^ 2 / (lam * εbar) := by
    rwa [Nat.cast_sub hk1, Nat.cast_one]
  exact pdcp_first_gap_le_of_dist_le ho hr.lam_pos (hr.h_xhat_ne_top_all (k - 1)) hxStar_dom
    hxStar_opt (pdpb_xhat_dist_star_le ho.closedConvex_f ho.closedConvex_h
      (fun u hu ↦ ho.dom_subset hu) hr hxStar_dom hxStar_opt hd₀ hk_sub) hx₁_dom hx₁_min

/-! ### Total iteration complexity of PDPB (`cmplx:PDPB`) -/

private lemma eps_mul_d0_le_lam_sq_mul_M_cube
    (hM : 0 < M) (hd₀ : 0 ≤ d₀) (hε : 0 < εbar)
    (hlam_lo : Real.sqrt (εbar * d₀) / M ^ (3 / 2 : ℝ) ≤ lam) :
    εbar * d₀ ≤ lam ^ 2 * M ^ 3 := by
  have hmul : Real.sqrt (εbar * d₀) ≤ lam * M ^ (3 / 2 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hM _)).mp hlam_lo
  have hsq : Real.sqrt (εbar * d₀) ^ 2 ≤ (lam * M ^ (3 / 2 : ℝ)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (εbar * d₀)]
  rw [Real.sq_sqrt (by positivity), mul_pow, ← Real.rpow_natCast (M ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (le_of_lt hM)] at hsq
  norm_num at hsq; exact hsq

/-- Inner-cycle iteration bound under `\sqrt{\bar\varepsilon d_0} / M^{3/2} ≤ \lambda`. -/
theorem pdpb_inner_complexity_bound {t₁ : ℝ}
    (hM : 0 < M) (hd₀ : 0 ≤ d₀) (hε : 0 < εbar)
    (hlam_lo : Real.sqrt (εbar * d₀) / M ^ (3 / 2 : ℝ) ≤ lam)
    (ht₁_nonneg : 0 ≤ t₁) (ht₁_le : t₁ ≤ 4 * M * (3 * d₀ + lam * M)) :
    Real.sqrt (4 * t₁ / εbar) + 32 * lam * M ^ 2 / εbar + 1 ≤
      43 * (lam * M ^ 2 / εbar) + 5 := by
  have hlam_nonneg : 0 ≤ lam := le_trans (div_nonneg (Real.sqrt_nonneg _)
    (le_of_lt (Real.rpow_pos_of_pos hM _))) hlam_lo
  set X : ℝ := lam * M ^ 2 / εbar
  have hX_nonneg : 0 ≤ X := by positivity
  have hbase := eps_mul_d0_le_lam_sq_mul_M_cube hM hd₀ hε hlam_lo
  have hMd_le_X2 : M * d₀ / εbar ≤ X ^ 2 := by
    have hX2 : X ^ 2 = lam ^ 2 * M ^ 4 / εbar ^ 2 := by dsimp only [X]; ring
    rw [hX2, div_le_div_iff₀ hε (sq_pos_of_pos hε)]
    nlinarith [mul_le_mul_of_nonneg_right hbase (le_of_lt hM)]
  have harg_nn : 0 ≤ 4 * t₁ / εbar :=
    div_nonneg (mul_nonneg (by norm_num) ht₁_nonneg) (le_of_lt hε)
  have h4t1 : Real.sqrt (4 * t₁ / εbar) ^ 2 ≤ (11 * X + 4) ^ 2 := by
    rw [Real.sq_sqrt harg_nn]
    have hrew : 48 * (M * d₀ / εbar) + 16 * X = 4 * (4 * M * (3 * d₀ + lam * M)) / εbar := by
      dsimp only [X]; ring
    have hle : 4 * t₁ / εbar ≤ 48 * (M * d₀ / εbar) + 16 * X := by
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
    nlinarith [sq_nonneg X]
  have hsqrt_le : Real.sqrt (4 * t₁ / εbar) ≤ 11 * X + 4 :=
    (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt h4t1).trans_eq (Real.sqrt_sq (by positivity)))
  have hX_def : 32 * lam * M ^ 2 / εbar = 32 * X := by dsimp only [X]; ring
  linarith

/-- Any PDCP solver family parameterized by `z ∈ \mathrm{dom}\,h` with weights `pdcpWeight`
induces a coupled sequence of terminating PDCP cycles. -/
theorem exists_pdpb_cycles {Γ_of : H → ℕ → H → EReal} {x_of tx_of s_of : H → ℕ → H}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hxhat₀ : h xhat₀ ≠ ⊤)
    (hsolver : ∀ z, h z ≠ ⊤ →
      IsPdcpRun f h f' lam z pdcpWeight (Γ_of z) (x_of z) (tx_of z) (s_of z)) :
    ∃ (l : ℕ → ℕ) (Γ : ℕ → H → EReal) (xhat tx s : ℕ → H), xhat 0 = xhat₀ ∧
      ∀ i ≥ 1, 1 ≤ l i ∧
        IsPdcpRun f h f' lam (xhat (i - 1)) pdcpWeight (Γ_of (xhat (i - 1))) (x_of (xhat (i - 1)))
          (tx_of (xhat (i - 1))) (s_of (xhat (i - 1))) ∧
        pdcpGap f h lam (xhat (i - 1)) (Γ_of (xhat (i - 1)) (l i)) (x_of (xhat (i - 1)) (l i))
          (tx_of (xhat (i - 1)) (l i)) ≤ εbar ∧
        (∀ j, 1 ≤ j → j < l i →
          εbar < pdcpGap f h lam (xhat (i - 1)) (Γ_of (xhat (i - 1)) j) (x_of (xhat (i - 1)) j)
            (tx_of (xhat (i - 1)) j)) ∧
        Γ i = Γ_of (xhat (i - 1)) (l i) ∧ xhat i = x_of (xhat (i - 1)) (l i) ∧
        tx i = tx_of (xhat (i - 1)) (l i) ∧ s i = s_of (xhat (i - 1)) (l i) := by
  classical
  have hstop_ex : ∀ z : {u : H // h u ≠ ⊤}, ∃ j : ℕ, 1 ≤ j ∧
      pdcpGap f h lam z.1 (Γ_of z.1 j) (x_of z.1 j) (tx_of z.1 j) ≤ εbar := fun z ↦ by
    obtain ⟨j, hj1, _, hj_gap⟩ := exists_pdcp_iteration_complexity ho (hsolver z.1 z.2) hε
    exact ⟨j, hj1, hj_gap⟩
  let stopIdx (z : {u : H // h u ≠ ⊤}) : ℕ := Nat.find (hstop_ex z)
  have hstop_spec : ∀ z : {u : H // h u ≠ ⊤}, 1 ≤ stopIdx z ∧
      pdcpGap f h lam z.1 (Γ_of z.1 (stopIdx z)) (x_of z.1 (stopIdx z))
        (tx_of z.1 (stopIdx z)) ≤ εbar ∧
      ∀ j, 1 ≤ j → j < stopIdx z →
        εbar < pdcpGap f h lam z.1 (Γ_of z.1 j) (x_of z.1 j) (tx_of z.1 j) := fun z ↦ by
    obtain ⟨h1, h2⟩ := Nat.find_spec (hstop_ex z)
    refine ⟨h1, h2, fun j hj1 hjlt ↦ ?_⟩
    have hnot := Nat.find_min (hstop_ex z) hjlt; push Not at hnot; exact hnot hj1
  let xhatSub : ℕ → {u : H // h u ≠ ⊤} := Nat.rec ⟨xhat₀, hxhat₀⟩ fun _ prev ↦
    ⟨x_of prev.1 (stopIdx prev), (hsolver prev.1 prev.2).h_x_ne_top (hstop_spec prev).1⟩
  let xhat : ℕ → H := fun k ↦ (xhatSub k).1
  let l : ℕ → ℕ := fun k ↦ if k = 0 then 0 else stopIdx (xhatSub (k - 1))
  refine ⟨l, fun k ↦ if k = 0 then Γ_of xhat₀ 1 else Γ_of (xhat (k - 1)) (l k), xhat,
    fun k ↦ if k = 0 then xhat₀ else tx_of (xhat (k - 1)) (l k),
    fun k ↦ if k = 0 then f' xhat₀ else s_of (xhat (k - 1)) (l k), rfl, fun i hi ↦ ?_⟩
  cases i with
  | zero => omega
  | succ n =>
    have hl_eq : l (n + 1) = stopIdx (xhatSub n) := by simp [l]
    obtain ⟨h1, h2, h3⟩ := hstop_spec (xhatSub n)
    refine ⟨by rw [hl_eq]; exact h1, hsolver (xhat n) (xhatSub n).2,
      by simpa only [Nat.add_sub_cancel, hl_eq] using h2,
      fun j hj1 hjlt ↦ by rw [Nat.add_sub_cancel]; rw [hl_eq] at hjlt; exact h3 j hj1 hjlt,
      by simp, by change x_of (xhatSub n).1 (stopIdx (xhatSub n)) = _; simp [xhat, hl_eq],
      by simp, by simp⟩

/-- Total inner-iteration complexity of PDPB when each proximal subproblem is solved by PDCP with
weights `\tau_j = j / (j + 2)` terminating as soon as `t_j ≤ \bar\varepsilon`. -/
theorem pdpb_total_complexity {Γ_in : ℕ → ℕ → H → EReal} {x_in tx_in s_in : ℕ → ℕ → H}
    {l : ℕ → ℕ} {Γ : ℕ → H → EReal} {xhat tx s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hε : 0 < εbar)
    (hxhat₀ : h xhat₀ ≠ ⊤) (hxhat_zero : xhat 0 = xhat₀) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - xhat₀‖ ≤ d₀)
    (hlam_lo : Real.sqrt (εbar * d₀) / M ^ (3 / 2 : ℝ) ≤ lam)
    (hlam_hi : lam ≤ 2 * d₀ ^ 2 / εbar)
    (hcycles : ∀ i ≥ 1, 1 ≤ l i ∧
      IsPdcpRun f h f' lam (xhat (i - 1)) pdcpWeight (Γ_in i) (x_in i) (tx_in i) (s_in i) ∧
      pdcpGap f h lam (xhat (i - 1)) (Γ_in i (l i)) (x_in i (l i)) (tx_in i (l i)) ≤ εbar ∧
      (∀ j, 1 ≤ j → j < l i →
        εbar < pdcpGap f h lam (xhat (i - 1)) (Γ_in i j) (x_in i j) (tx_in i j)) ∧
      Γ i = Γ_in i (l i) ∧ xhat i = x_in i (l i) ∧ tx i = tx_in i (l i) ∧ s i = s_in i (l i)) :
    let K := ⌊2 * d₀ ^ 2 / (lam * εbar)⌋₊
    1 ≤ K ∧ (K : ℝ) ≤ 2 * d₀ ^ 2 / (lam * εbar) ∧
      IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s ∧
      avgIcc tx K ∈ Metric.closedBall xhat₀ (6 * d₀) ∧
      ballConstrainedObjective f h xhat₀ (6 * d₀) (avgIcc tx K) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s K) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
            (-avgIcc s K) ≤ ((19 * εbar : ℝ) : EReal) ∧
      (2 * d₀ ^ 2 / (lam * εbar) = (K : ℝ) →
        ballConstrainedObjective f h xhat₀ (6 * d₀) (avgIcc tx K) +
            TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s K) +
            TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h xhat₀ (6 * d₀))
              (-avgIcc s K) ≤ ((10 * εbar : ℝ) : EReal)) ∧
      (∀ i ∈ Finset.Icc 1 K, (l i : ℝ) ≤ 43 * (lam * M ^ 2 / εbar) + 5) ∧
      ((∑ i ∈ Finset.Icc 1 K, l i : ℕ) : ℝ) ≤ 98 * (M ^ 2 * d₀ ^ 2 / εbar ^ 2) + 12 := by
  intro K
  have hM := ho.M_pos; have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hr : IsPdpbRun f h lam εbar xhat₀ Γ xhat tx s :=
    IsPdpbRun.of_pdcpCycles hlam hε hxhat₀ hxhat_zero fun i hi ↦ by
      obtain ⟨hl, hrun, hgap, _, hΓ, hx, htx, hs⟩ := hcycles i hi
      exact ⟨hl, hrun, hgap, hΓ, hx, htx, hs⟩
  obtain ⟨hK1, hKR, hmem, hgap19, hgap10⟩ := pdpb_outer_complexity_floor ho.closedConvex_f
    ho.closedConvex_h (fun u hu ↦ ho.dom_subset hu) hr hxStar_dom hxStar_opt hd₀ hlam_hi
  have hl_bound : ∀ i ∈ Finset.Icc 1 K, (l i : ℝ) ≤ 43 * (lam * M ^ 2 / εbar) + 5 := by
    intro i hi
    obtain ⟨hi1, hiK⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, hrun, _, hmin_stop, _⟩ := hcycles i hi1
    have hdist := pdpb_xhat_dist_star_le ho.closedConvex_f ho.closedConvex_h
      (fun u hu ↦ ho.dom_subset hu) hr hxStar_dom hxStar_opt hd₀
      ((Nat.cast_le.mpr ((Nat.sub_le i 1).trans hiK)).trans hKR)
    have ht1_le := (hrun.first_gap_le_of_dist_le ho hxStar_dom hxStar_opt hdist).2
    set R_in := Real.sqrt (4 * pdcpGap f h lam (xhat (i - 1)) (Γ_in i 1) (x_in i 1) (tx_in i 1) /
      εbar) + 32 * lam * M ^ 2 / εbar
    have hR_in_pos : 0 < R_in := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    have hN1 : 1 ≤ ⌈R_in⌉₊ := Nat.ceil_pos.mpr hR_in_pos
    have hN_gap := pdcp_iteration_complexity ho hrun hε hN1 (Nat.le_ceil R_in)
    have hl_le_ceil : l i ≤ ⌈R_in⌉₊ := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hN_gap (hmin_stop ⌈R_in⌉₊ hN1 hgt)
    exact (Nat.cast_le.mpr hl_le_ceil).trans ((le_of_lt (Nat.ceil_lt_add_one
      (le_of_lt hR_in_pos))).trans (pdpb_inner_complexity_bound hM hd₀_nonneg hε hlam_lo
        (hrun.pdcpGap_nonneg ho le_rfl) ht1_le))
  refine ⟨hK1, hKR, hr, hmem, hgap19, hgap10, hl_bound, ?_⟩
  have hsum_le : ((∑ i ∈ Finset.Icc 1 K, l i : ℕ) : ℝ) ≤
      (K : ℝ) * (43 * (lam * M ^ 2 / εbar) + 5) := by
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum hl_bound).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel])
  have hprod_le : (K : ℝ) * (43 * (lam * M ^ 2 / εbar) + 5) ≤
      86 * (M ^ 2 * d₀ ^ 2 / εbar ^ 2) + 10 * (d₀ ^ 2 / (lam * εbar)) := by
    have h1 := mul_le_mul_of_nonneg_right hKR (by positivity : 0 ≤ 43 * (lam * M ^ 2 / εbar) + 5)
    have hrew : (2 * d₀ ^ 2 / (lam * εbar)) * (43 * (lam * M ^ 2 / εbar) + 5) =
        86 * (M ^ 2 * d₀ ^ 2 / εbar ^ 2) + 10 * (d₀ ^ 2 / (lam * εbar)) := by
      field_simp [ne_of_gt hlam, ne_of_gt hε]; ring
    linarith
  set A : ℝ := d₀ ^ 2 / (lam * εbar); set Y : ℝ := M * d₀ / εbar
  have hA_nonneg : 0 ≤ A := by positivity
  have hY_nonneg : 0 ≤ Y := by positivity
  have hA2_le_Y3 : A ^ 2 ≤ Y ^ 3 := by
    have hA2 : A ^ 2 = d₀ ^ 4 / (lam ^ 2 * εbar ^ 2) := by dsimp only [A]; ring
    have hY3 : Y ^ 3 = M ^ 3 * d₀ ^ 3 / εbar ^ 3 := by dsimp only [Y]; ring
    rw [hA2, hY3, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (eps_mul_d0_le_lam_sq_mul_M_cube hM hd₀_nonneg hε
      hlam_lo) (by positivity : 0 ≤ d₀ ^ 3 * εbar ^ 2)]
  have hA_le_Y2_add_1 : A ≤ Y ^ 2 + 1 := by
    by_cases hY1 : Y ≤ 1
    · have hY3_le1 : Y ^ 3 ≤ 1 := by nlinarith [sq_nonneg Y]
      nlinarith [sq_nonneg (A - 1), sq_nonneg Y]
    · push Not at hY1
      have hA2 : A ^ 2 ≤ (Y ^ 2) ^ 2 := hA2_le_Y3.trans (by nlinarith [pow_nonneg hY_nonneg 3])
      nlinarith [sq_nonneg Y, mul_nonneg hA_nonneg (sq_nonneg Y)]
  have hY2_eq : Y ^ 2 = M ^ 2 * d₀ ^ 2 / εbar ^ 2 := by dsimp only [Y]; ring
  nlinarith [sq_nonneg Y]

end Complexity

end Papers.arxiv_2412_00585
