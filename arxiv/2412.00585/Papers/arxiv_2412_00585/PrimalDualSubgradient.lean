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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2412_00585.Basic

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Primal-Dual Subgradient Method for CNCO (`arxiv-2412.00585`)

Formalization of the primal-dual subgradient method `PDS` and its conceptual ball-constrained
counterpart `MPDS` for composite nonsmooth convex optimization (CNCO) on a real inner-product
space, following Section 2 and Appendix B of
`arXiv:2412.00585`.

## Main declarations and source correspondence

Read against `main.tex` (`arXiv:2412.00585`):

* Ball-constrained regularizer properties: `isClosedConvex_ballConstrainedRegularizer`,
  `isCncoOracle_ballConstrained`.
* Section 2, Appendix B: `IsPdsStep`, `IsPdsSequence`.
* Appendix B, `\label{ineq:hat-phi-recur}`: `pds_step_le`, `mpds_step_le`.
* Appendix B, `\label{pds-lemma3-0}`:
  `mpds_primalDualGap_finite`, `mpds_primalDualGap_toReal_le`, `mpds_primalDualGap_le`.
* Appendix B, `\label{pds-theorem1}`: `mpds_complexity`, `mpds_complexity_exists`,
  `mpds_complexity_exists_ceil`.
* Appendix B, `\label{ineq:dk}`: `pds_dist_sq_le`,
  `pds_norm_sub_init_le`, `pds_mem_closedBall`.
* Appendix B, `\label{thm:pds}`: `isPdsStep_ballConstrained_of_mem`,
  `pds_primalDualGap_le_of_mem_closedBall`, `pds_complexity_exact`, `pds_complexity_general`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00585

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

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
  have hp_r : (f p.1).toReal + (g p.1).toReal ≤ p.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfp (hf_bot _),
      EReal.coe_toReal hgp (hg_bot _)]
    exact hp
  have hq_r : (f q.1).toReal + (g q.1).toReal ≤ q.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfq (hf_bot _),
      EReal.coe_toReal hgq (hg_bot _)]
    exact hq
  calc f (a • p.1 + b • q.1) + g (a • p.1 + b • q.1)
      ≤ (((a * (f p.1).toReal + b * (f q.1).toReal) +
          (a * (g p.1).toReal + b * (g q.1).toReal) : ℝ) : EReal) := by
        rw [EReal.coe_add]; exact add_le_add h1 h2
    _ ≤ ((a * p.2 + b * q.2 : ℝ) : EReal) := by rw [EReal.coe_le_coe_iff]; nlinarith

private lemma sum_Icc_sub_pred (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (g (i - 1) - g i) = g 0 - g k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

/-! ### Ball-constrained regularizer properties -/

/-- Adding the indicator of a closed ball centered at a domain point preserves closed convexity. -/
theorem isClosedConvex_ballConstrainedRegularizer {h : H → EReal} (hh : IsClosedConvex h)
    {x₀ : H} (hx₀ : h x₀ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    IsClosedConvex (ballConstrainedRegularizer h x₀ r) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun u ↦ ballConstrainedRegularizer_ne_bot (hh.ne_bot u) x₀ r,
      ⟨x₀, (ballConstrainedRegularizer_ne_top_iff (hh.ne_bot x₀) x₀ r).mpr
        ⟨hx₀, Metric.mem_closedBall_self hr⟩⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have hp_mem := ((ballConstrainedRegularizer_ne_top_iff (hh.ne_bot p.1) x₀ r).mp
      (ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp)).2
    have hq_mem := ((ballConstrainedRegularizer_ne_top_iff (hh.ne_bot q.1) x₀ r).mp
      (ne_top_of_le_ne_top (EReal.coe_ne_top q.2) hq)).2
    rw [ballConstrainedRegularizer_of_mem h x₀ r hp_mem] at hp
    rw [ballConstrainedRegularizer_of_mem h x₀ r hq_mem] at hq
    rw [ballConstrainedRegularizer_of_mem h x₀ r ((convex_closedBall x₀ r) hp_mem hq_mem ha hb hab)]
    simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
      hh.convex_epigraph hp hq ha hb hab
  · intro x y hy
    by_cases hx : x ∈ Metric.closedBall x₀ r
    · rw [ballConstrainedRegularizer_of_mem h x₀ r hx] at hy
      filter_upwards [hh.lowerSemicontinuous x y hy] with u hu
      have hle : h u ≤ ballConstrainedRegularizer h x₀ r u := by
        rw [ballConstrainedRegularizer_def]
        exact (add_zero _).symm.trans_le
          (add_le_add le_rfl (VariationalAnalysis.charIndicator_nonneg _ _))
      exact lt_of_lt_of_le hu hle
    · rw [ballConstrainedRegularizer_of_notMem (hh.ne_bot x) x₀ r hx] at hy
      filter_upwards [(Metric.isClosed_closedBall (x := x₀) (ε := r)).isOpen_compl.mem_nhds hx]
        with u hu
      rwa [ballConstrainedRegularizer_of_notMem (hh.ne_bot u) x₀ r hu]

/-- Restricting `h` to a closed ball around a domain point preserves the CNCO oracle assumptions. -/
theorem isCncoOracle_ballConstrained {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) {x₀ : H} (hx₀ : h x₀ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    IsCncoOracle f (ballConstrainedRegularizer h x₀ r) f' M := by
  have hdom : ∀ x, ballConstrainedRegularizer h x₀ r x ≠ ⊤ → h x ≠ ⊤ := fun x hx ↦
    ((ballConstrainedRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot x) x₀ r).mp hx).1
  rw [isCncoOracle_iff]
  exact ⟨ho.closedConvex_f, isClosedConvex_ballConstrainedRegularizer ho.closedConvex_h hx₀ hr,
    fun x hx ↦ ho.dom_subset (hdom x hx), ho.M_pos,
    fun x hx ↦ ho.subgrad (hdom x hx), fun x hx ↦ ho.norm_subgrad_le (hdom x hx)⟩

/-! ### Primal-dual subgradient (PDS) and modified PDS (MPDS) definitions -/

/-- Single primal-dual subgradient step: `s_curr = f'(x_prev)` and `x_curr` minimizes
`u ↦ \ell_f(u; x_prev) + h(u) + ‖u - x_prev‖^2 / (2 \lambda)` with `x_curr ∈ \mathrm{dom}\,h`. -/
def IsPdsStep (f h : H → EReal) (f' : H → H) (lam : ℝ)
    (x_prev x_curr s_curr : H) : Prop :=
  s_curr = f' x_prev ∧ h x_curr ≠ ⊤ ∧
    ∀ u : H,
      erealLinearization f f' x_prev x_curr + proxRegularizer h lam x_prev x_curr ≤
        erealLinearization f f' x_prev u + proxRegularizer h lam x_prev u

/-- Defining formula for `IsPdsStep`. -/
theorem isPdsStep_def (f h : H → EReal) (f' : H → H) (lam : ℝ)
    (x_prev x_curr s_curr : H) :
    IsPdsStep f h f' lam x_prev x_curr s_curr =
      (s_curr = f' x_prev ∧ h x_curr ≠ ⊤ ∧
        ∀ u : H,
          erealLinearization f f' x_prev x_curr + proxRegularizer h lam x_prev x_curr ≤
            erealLinearization f f' x_prev u + proxRegularizer h lam x_prev u) := by rfl

@[simp] theorem isPdsStep_iff {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x_prev x_curr s_curr : H} :
    IsPdsStep f h f' lam x_prev x_curr s_curr ↔
      s_curr = f' x_prev ∧ h x_curr ≠ ⊤ ∧
        ∀ u : H,
          erealLinearization f f' x_prev x_curr + proxRegularizer h lam x_prev x_curr ≤
            erealLinearization f f' x_prev u + proxRegularizer h lam x_prev u := by
  rw [isPdsStep_def]

theorem IsPdsStep.dual_eq {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x_prev x_curr s_curr : H} (hs : IsPdsStep f h f' lam x_prev x_curr s_curr) :
    s_curr = f' x_prev := (isPdsStep_iff.mp hs).1

theorem IsPdsStep.dom_h {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x_prev x_curr s_curr : H} (hs : IsPdsStep f h f' lam x_prev x_curr s_curr) :
    h x_curr ≠ ⊤ := (isPdsStep_iff.mp hs).2.1

theorem IsPdsStep.isMin {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x_prev x_curr s_curr : H} (hs : IsPdsStep f h f' lam x_prev x_curr s_curr) (u : H) :
    erealLinearization f f' x_prev x_curr + proxRegularizer h lam x_prev x_curr ≤
      erealLinearization f f' x_prev u + proxRegularizer h lam x_prev u :=
  (isPdsStep_iff.mp hs).2.2 u

/-- Primal-dual subgradient iterate sequence `(x, s)` initialized at `x_0` with prox stepsize
`\lambda`. Replacing `h` by `ballConstrainedRegularizer h x₀ (4 * d₀)` yields `MPDS`. -/
def IsPdsSequence (f h : H → EReal) (f' : H → H) (lam : ℝ)
    (x₀ : H) (x s : ℕ → H) : Prop :=
  x 0 = x₀ ∧ ∀ k ≥ 1, IsPdsStep f h f' lam (x (k - 1)) (x k) (s k)

/-- Defining formula for `IsPdsSequence`. -/
theorem isPdsSequence_def (f h : H → EReal) (f' : H → H) (lam : ℝ)
    (x₀ : H) (x s : ℕ → H) :
    IsPdsSequence f h f' lam x₀ x s =
      (x 0 = x₀ ∧ ∀ k ≥ 1, IsPdsStep f h f' lam (x (k - 1)) (x k) (s k)) := by rfl

@[simp] theorem isPdsSequence_iff {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x₀ : H} {x s : ℕ → H} :
    IsPdsSequence f h f' lam x₀ x s ↔
      x 0 = x₀ ∧ ∀ k ≥ 1, IsPdsStep f h f' lam (x (k - 1)) (x k) (s k) := by
  rw [isPdsSequence_def]

theorem IsPdsSequence.init {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x₀ : H} {x s : ℕ → H} (hseq : IsPdsSequence f h f' lam x₀ x s) :
    x 0 = x₀ := (isPdsSequence_iff.mp hseq).1

theorem IsPdsSequence.step {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x₀ : H} {x s : ℕ → H} (hseq : IsPdsSequence f h f' lam x₀ x s) {k : ℕ} (hk : 1 ≤ k) :
    IsPdsStep f h f' lam (x (k - 1)) (x k) (s k) :=
  (isPdsSequence_iff.mp hseq).2 k hk

theorem IsPdsSequence.dom_h {f h : H → EReal} {f' : H → H} {lam : ℝ}
    {x₀ : H} {x s : ℕ → H} (hseq : IsPdsSequence f h f' lam x₀ x s)
    (hx₀ : h x₀ ≠ ⊤) (k : ℕ) : h (x k) ≠ ⊤ := by
  cases k with
  | zero => rw [hseq.init]; exact hx₀
  | succ n => exact (hseq.step (Nat.succ_pos n)).dom_h

/-! ### Single-step progress bounds -/

/-- General single-step inequality for one PDS update under CNCO assumptions. -/
theorem pds_step_le {f h : H → EReal} {f' : H → H} {M lam : ℝ}
    {x_prev x_curr s_curr : H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hprev : h x_prev ≠ ⊤)
    (hstep : IsPdsStep f h f' lam x_prev x_curr s_curr) {u : H} (hu : h u ≠ ⊤) :
    (f x_curr + h x_curr).toReal - linearization f f' x_prev u - (h u).toReal ≤
      2 * lam * M ^ 2 + ‖u - x_prev‖ ^ 2 / (2 * lam) - ‖u - x_curr‖ ^ 2 / (2 * lam) := by
  have hcurr : h x_curr ≠ ⊤ := hstep.dom_h
  have hsum_real : (f x_curr + h x_curr).toReal = (f x_curr).toReal + (h x_curr).toReal :=
    EReal.toReal_add (ho.dom_subset hcurr) (ho.closedConvex_f.ne_bot x_curr) hcurr
      (ho.closedConvex_h.ne_bot x_curr)
  have hgrowth := toReal_add_proxRegularizer_quad_growth
    (erealLinearization_ne_bot f f' x_prev) ho.closedConvex_h.ne_bot
    (isClosedConvex_erealLinearization f f' x_prev).convex_epigraph
    ho.closedConvex_h.convex_epigraph hlam
    (erealLinearization_ne_top f f' x_prev x_curr) hcurr hstep.isMin
    (erealLinearization_ne_top f f' x_prev u) hu
  rw [toReal_erealLinearization, toReal_erealLinearization,
    toReal_proxRegularizer (ho.closedConvex_h.ne_bot x_curr) hcurr,
    toReal_proxRegularizer (ho.closedConvex_h.ne_bot u) hu] at hgrowth
  linarith [toReal_sub_linearization_le ho hcurr hprev,
    two_mul_sub_sq_div_le hlam M ‖x_curr - x_prev‖]

/-- Single-step progress inequality for `MPDS` on the ball-constrained objective `\hat \phi`. -/
theorem mpds_step_le {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 ≤ d₀)
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s)
    {k : ℕ} (hk : 1 ≤ k) {u : H}
    (hu : ballConstrainedRegularizer h x₀ (4 * d₀) u ≠ ⊤) :
    (ballConstrainedObjective f h x₀ (4 * d₀) (x k)).toReal -
        linearization f f' (x (k - 1)) u -
        (ballConstrainedRegularizer h x₀ (4 * d₀) u).toReal ≤
      2 * lam * M ^ 2 + ‖u - x (k - 1)‖ ^ 2 / (2 * lam) - ‖u - x k‖ ^ 2 / (2 * lam) := by
  have hr : 0 ≤ 4 * d₀ := by linarith
  have hhat_x0 : ballConstrainedRegularizer h x₀ (4 * d₀) x₀ ≠ ⊤ :=
    (ballConstrainedRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot x₀) x₀ (4 * d₀)).mpr
      ⟨hx₀, Metric.mem_closedBall_self hr⟩
  rw [ballConstrainedObjective_def]
  exact pds_step_le (isCncoOracle_ballConstrained ho hx₀ hr) hlam (hseq.dom_h hhat_x0 (k - 1))
    (hseq.step hk) hu

/-! ### Ergodic primal-dual gap rate for ball-constrained steps and `MPDS` -/

private theorem ballConstrained_pds_gap_core {f h : H → EReal} {f' : H → H} {M lam r : ℝ}
    {x₀ : H} {x s : ℕ → H} {k : ℕ}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) (hr : 0 ≤ r) (hk : 1 ≤ k)
    (hx0 : x 0 = x₀)
    (hsteps : ∀ i ∈ Finset.Icc 1 k,
      IsPdsStep f (ballConstrainedRegularizer h x₀ r) f' lam (x (i - 1)) (x i) (s i)) :
    ballConstrainedObjective f h x₀ r (avgIcc x k) ≠ ⊥ ∧
      ballConstrainedObjective f h x₀ r (avgIcc x k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ r) (-avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ r) (-avgIcc s k) ≠ ⊤ ∧
      (ballConstrainedObjective f h x₀ r (avgIcc x k)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ r)
            (-avgIcc s k)).toReal ≤
        2 * lam * M ^ 2 + r ^ 2 / (2 * lam * (k : ℝ)) := by
  set hhat := ballConstrainedRegularizer h x₀ r
  set phihat := ballConstrainedObjective f h x₀ r
  have hphihat_eq : phihat = fun z ↦ f z + hhat z :=
    funext fun z ↦ ballConstrainedObjective_def f h x₀ r z
  have ho_hat : IsCncoOracle f hhat f' M := isCncoOracle_ballConstrained ho hx₀ hr
  have hhat_x0 : hhat x₀ ≠ ⊤ :=
    (ballConstrainedRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot x₀) x₀ r).mpr
      ⟨hx₀, Metric.mem_closedBall_self hr⟩
  have hhat_dom : ∀ i ≤ k, hhat (x i) ≠ ⊤ := fun i hi ↦ by
    cases i with
    | zero => rw [hx0]; exact hhat_x0
    | succ n => exact (hsteps (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hi⟩)).dom_h
  have hphihat_bot : ∀ z, phihat z ≠ ⊥ := fun z ↦ by
    rw [hphihat_eq]
    exact EReal.add_ne_bot_iff.mpr ⟨ho_hat.closedConvex_f.ne_bot z, ho_hat.closedConvex_h.ne_bot z⟩
  have hphihat_conv : Convex ℝ {p : H × ℝ | phihat p.1 ≤ (p.2 : EReal)} := by
    rw [hphihat_eq]
    exact convex_epigraph_add ho_hat.closedConvex_f.ne_bot ho_hat.closedConvex_h.ne_bot
      ho_hat.closedConvex_f.convex_epigraph ho_hat.closedConvex_h.convex_epigraph
  have hphihat_dom : ∀ i ∈ Finset.Icc 1 k, phihat (x i) ≠ ⊤ := fun i hi ↦ by
    have hi_h := hhat_dom i (Finset.mem_Icc.mp hi).2
    rw [hphihat_eq]
    exact (ereal_add_ne_top_iff (ho_hat.closedConvex_f.ne_bot _)
      (ho_hat.closedConvex_h.ne_bot _)).mpr ⟨ho_hat.dom_subset hi_h, hi_h⟩
  have hfstar_bot : ∀ y, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊥ :=
    fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) (ho.dom_subset hx₀) y
  have hfstar_dom : ∀ i ∈ Finset.Icc 1 k,
      TauCeti.fenchelConjugate (innerₗ H) f (s i) ≠ ⊤ := fun i hi ↦ by
    have hprev := hhat_dom (i - 1) ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)
    rw [(hsteps i hi).dual_eq]
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (ho_hat.subgrad hprev)
  have havg_phi := toReal_avgIcc_le hphihat_bot hphihat_conv hk hphihat_dom
  have havg_fstar := toReal_avgIcc_le hfstar_bot
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f) hk hfstar_dom
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hstep_gap : ∀ u, hhat u ≠ ⊤ → ∀ i ∈ Finset.Icc 1 k,
      (phihat (x i)).toReal + (TauCeti.fenchelConjugate (innerₗ H) f (s i)).toReal -
          ⟪s i, u⟫ - (hhat u).toReal ≤
        2 * lam * M ^ 2 + ‖u - x (i - 1)‖ ^ 2 / (2 * lam) - ‖u - x i‖ ^ 2 / (2 * lam) := by
    intro u hu i hi
    have hprev := hhat_dom (i - 1) ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)
    have hstep := pds_step_le ho_hat hlam hprev (hsteps i hi) hu
    have hsub_lin := (mem_subdifferential_erealLinearization_iff f f' (x (i - 1)) u (s i)).mpr
      (hsteps i hi).dual_eq
    have hlin_eq :=
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub_lin
    rw [toReal_erealLinearization, innerₗ_apply_apply, real_inner_comm] at hlin_eq
    have hconj_real := EReal.toReal_le_toReal
      (TauCeti.fenchelConjugate_antitone (innerₗ H)
        (erealLinearization_le (ho_hat.subgrad hprev)) (s i))
      (hfstar_bot (s i))
      (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hsub_lin)
    rw [hphihat_eq]; linarith
  have hu_bound : ∀ u, hhat u ≠ ⊤ →
      ⟪u, -avgIcc s k⟫ - (hhat u).toReal ≤
        (2 * lam * M ^ 2 + r ^ 2 / (2 * lam * (k : ℝ))) - (phihat (avgIcc x k)).toReal -
          (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal := by
    intro u hu
    have hsum := Finset.sum_le_sum (s := Finset.Icc 1 k) (fun i hi ↦ hstep_gap u hu i hi)
    have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hlhs : ∑ i ∈ Finset.Icc 1 k,
        ((phihat (x i)).toReal + (TauCeti.fenchelConjugate (innerₗ H) f (s i)).toReal -
          ⟪s i, u⟫ - (hhat u).toReal) =
        (∑ i ∈ Finset.Icc 1 k, (phihat (x i)).toReal) +
          (∑ i ∈ Finset.Icc 1 k, (TauCeti.fenchelConjugate (innerₗ H) f (s i)).toReal) -
          ⟪∑ i ∈ Finset.Icc 1 k, s i, u⟫ - (k : ℝ) * (hhat u).toReal := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_inner, Finset.sum_const,
        nsmul_eq_mul, hcard]
    have hrhs : ∑ i ∈ Finset.Icc 1 k,
        (2 * lam * M ^ 2 + ‖u - x (i - 1)‖ ^ 2 / (2 * lam) - ‖u - x i‖ ^ 2 / (2 * lam)) =
        (k : ℝ) * (2 * lam * M ^ 2) +
          (‖u - x 0‖ ^ 2 / (2 * lam) - ‖u - x k‖ ^ 2 / (2 * lam)) := by
      have hrew : ∀ i, 2 * lam * M ^ 2 + ‖u - x (i - 1)‖ ^ 2 / (2 * lam) -
            ‖u - x i‖ ^ 2 / (2 * lam) =
          2 * lam * M ^ 2 + (‖u - x (i - 1)‖ ^ 2 / (2 * lam) - ‖u - x i‖ ^ 2 / (2 * lam)) :=
        fun _ ↦ by ring
      simp only [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [sum_Icc_sub_pred (fun j ↦ ‖u - x j‖ ^ 2 / (2 * lam)) k]
    rw [hlhs, hrhs, hx0] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hk_pos))
    have hinner : (k : ℝ)⁻¹ * ⟪∑ i ∈ Finset.Icc 1 k, s i, u⟫ = ⟪avgIcc s k, u⟫ := by
      rw [avgIcc_def, inner_smul_left]; simp
    have hnorm_u : ‖u - x₀‖ ≤ r := by
      have hmem := ((ballConstrainedRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot u) x₀ r).mp
        hu).2
      rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hdiv_r : (k : ℝ)⁻¹ * (‖u - x₀‖ ^ 2 / (2 * lam) - ‖u - x k‖ ^ 2 / (2 * lam)) ≤
        r ^ 2 / (2 * lam * (k : ℝ)) := by
      have hsq_u : ‖u - x₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (u - x₀)]
      have h1 : ‖u - x₀‖ ^ 2 / (2 * lam) - ‖u - x k‖ ^ 2 / (2 * lam) ≤ r ^ 2 / (2 * lam) := by
        linarith [div_le_div_of_nonneg_right hsq_u (by positivity : (0 : ℝ) ≤ 2 * lam),
          (by positivity : 0 ≤ ‖u - x k‖ ^ 2 / (2 * lam))]
      calc (k : ℝ)⁻¹ * (‖u - x₀‖ ^ 2 / (2 * lam) - ‖u - x k‖ ^ 2 / (2 * lam))
          ≤ (k : ℝ)⁻¹ * (r ^ 2 / (2 * lam)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hk_pos))
        _ = r ^ 2 / (2 * lam * (k : ℝ)) := by field_simp [ne_of_gt hlam, ne_of_gt hk_pos]
    have hsimp_l : (k : ℝ)⁻¹ * ((∑ i ∈ Finset.Icc 1 k, (phihat (x i)).toReal) +
          (∑ i ∈ Finset.Icc 1 k, (TauCeti.fenchelConjugate (innerₗ H) f (s i)).toReal) -
          ⟪∑ i ∈ Finset.Icc 1 k, s i, u⟫ - (k : ℝ) * (hhat u).toReal) =
        (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, (phihat (x i)).toReal) +
          (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, (TauCeti.fenchelConjugate (innerₗ H) f (s i)).toReal) -
          ⟪avgIcc s k, u⟫ - (hhat u).toReal := by
      rw [← hinner]; field_simp [ne_of_gt hk_pos]
    rw [hsimp_l, mul_add, inv_mul_cancel_left₀ (ne_of_gt hk_pos)] at hmul
    have hneg_inner : ⟪u, -avgIcc s k⟫ = -⟪avgIcc s k, u⟫ := by
      rw [inner_neg_right, real_inner_comm]
    linarith [havg_phi.2, havg_fstar.2]
  set C : ℝ := (2 * lam * M ^ 2 + r ^ 2 / (2 * lam * (k : ℝ))) - (phihat (avgIcc x k)).toReal -
    (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal
  have hhstar_le : TauCeti.fenchelConjugate (innerₗ H) hhat (-avgIcc s k) ≤ (C : EReal) :=
    TauCeti.fenchelConjugate_le (innerₗ H) fun u ↦ by
      rw [innerₗ_apply_apply]
      by_cases hu : hhat u = ⊤
      · rw [hu]; simp
      · rw [← EReal.coe_toReal hu (ho_hat.closedConvex_h.ne_bot u), ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        exact hu_bound u hu
  have hhstar_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hhat_x0 (-avgIcc s k)
  have hhstar_top := ne_top_of_le_ne_top (EReal.coe_ne_top C) hhstar_le
  have hhstar_real : (TauCeti.fenchelConjugate (innerₗ H) hhat (-avgIcc s k)).toReal ≤ C := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hhstar_top hhstar_bot]
  exact ⟨hphihat_bot (avgIcc x k), havg_phi.1, hfstar_bot (avgIcc s k), havg_fstar.1,
    hhstar_bot, hhstar_top, by linarith⟩

/-- Finiteness of each primal-dual gap term for `MPDS` at every iteration `k ≥ 1`. -/
theorem mpds_primalDualGap_finite {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H} {k : ℕ}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 ≤ d₀) (hk : 1 ≤ k)
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s) :
    ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) ≠ ⊥ ∧
      ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
        (-avgIcc s k) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
        (-avgIcc s k) ≠ ⊤ := by
  have hcore := ballConstrained_pds_gap_core ho hlam hx₀ (by linarith : 0 ≤ 4 * d₀) hk
    hseq.init (fun i hi ↦ hseq.step (Finset.mem_Icc.mp hi).1)
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1⟩

/-- Real-valued ergodic primal-dual gap rate for `MPDS`. -/
theorem mpds_primalDualGap_toReal_le {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H} {k : ℕ}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 ≤ d₀) (hk : 1 ≤ k)
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s) :
    (ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
          (-avgIcc s k)).toReal ≤
      2 * lam * M ^ 2 + 8 * d₀ ^ 2 / (lam * (k : ℝ)) := by
  have hcore := ballConstrained_pds_gap_core ho hlam hx₀ (by linarith : 0 ≤ 4 * d₀) hk
    hseq.init (fun i hi ↦ hseq.step (Finset.mem_Icc.mp hi).1)
  have heq : (4 * d₀) ^ 2 / (2 * lam * (k : ℝ)) = 8 * d₀ ^ 2 / (lam * (k : ℝ)) := by ring
  linarith [hcore.2.2.2.2.2.2]

/-- Extended-real ergodic primal-dual gap rate for `MPDS`. -/
theorem mpds_primalDualGap_le {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H} {k : ℕ}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 ≤ d₀) (hk : 1 ≤ k)
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s) :
    ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) +
        TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
        TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
          (-avgIcc s k) ≤
      ((2 * lam * M ^ 2 + 8 * d₀ ^ 2 / (lam * (k : ℝ)) : ℝ) : EReal) := by
  have hfin := mpds_primalDualGap_finite ho hlam hx₀ hd₀ hk hseq
  rw [← EReal.coe_toReal hfin.2.1 hfin.1, ← EReal.coe_toReal hfin.2.2.2.1 hfin.2.2.1,
    ← EReal.coe_toReal hfin.2.2.2.2.2 hfin.2.2.2.2.1, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact mpds_primalDualGap_toReal_le ho hlam hx₀ hd₀ hk hseq

/-! ### Iteration complexity of `MPDS` -/

/-- Iteration complexity of `MPDS` with prox stepsize `\lambda = \bar \varepsilon / (16 M^2)`. -/
theorem mpds_complexity {f h : H → EReal} {f' : H → H} {M εbar lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H} {k : ℕ}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hlam_eq : lam = εbar / (16 * M ^ 2))
    (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 ≤ d₀) (hk1 : 1 ≤ k)
    (hk : 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2 ≤ (k : ℝ))
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s) :
    ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) +
        TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
        TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
          (-avgIcc s k) ≤ (εbar : EReal) := by
  have hM : 0 < M := ho.M_pos
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  refine (mpds_primalDualGap_le ho hlam hx₀ hd₀ hk1 hseq).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h1 : 2 * lam * M ^ 2 = εbar / 8 := by rw [hlam_eq]; field_simp [ne_of_gt hM]; ring
  have h2 : 8 * d₀ ^ 2 / (lam * (k : ℝ)) ≤ εbar / 2 := by
    rw [hlam_eq, div_le_iff₀ (by positivity)]
    have hmul : 256 * M ^ 2 * d₀ ^ 2 ≤ (k : ℝ) * εbar ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at hk
    have hrew : εbar / 2 * (εbar / (16 * M ^ 2) * (k : ℝ)) =
        (k : ℝ) * εbar ^ 2 / (32 * M ^ 2) := by ring
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Existential iteration-complexity bound for `MPDS` valid for all `d_0 ≥ 0`. -/
theorem mpds_complexity_exists {f h : H → EReal} {f' : H → H} {M εbar lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hlam_eq : lam = εbar / (16 * M ^ 2))
    (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 ≤ d₀)
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ max 1 (256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2 + 1) ∧
      ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
            (-avgIcc s k) ≤ (εbar : EReal) := by
  set R : ℝ := 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2
  refine ⟨max 1 ⌈R⌉₊, le_max_left _ _, ?_,
    mpds_complexity ho hε hlam_eq hx₀ hd₀ (le_max_left _ _)
      ((Nat.le_ceil R).trans (Nat.cast_le.mpr (le_max_right 1 ⌈R⌉₊))) hseq⟩
  by_cases hceil : ⌈R⌉₊ ≤ 1
  · rw [max_eq_left hceil]; norm_num
  · push Not at hceil
    rw [max_eq_right (le_of_lt hceil)]
    exact (le_of_lt (Nat.ceil_lt_add_one (by positivity))).trans (le_max_right _ _)

/-- Ceiling iteration-complexity bound for `MPDS` when `0 < d_0`. -/
theorem mpds_complexity_exists_ceil {f h : H → EReal} {f' : H → H} {M εbar lam d₀ : ℝ}
    {x₀ : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hlam_eq : lam = εbar / (16 * M ^ 2))
    (hx₀ : h x₀ ≠ ⊤) (hd₀ : 0 < d₀)
    (hseq : IsPdsSequence f (ballConstrainedRegularizer h x₀ (4 * d₀)) f' lam x₀ x s) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ⌈256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2⌉₊ ∧
      ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
            (-avgIcc s k) ≤ (εbar : EReal) := by
  have hM : 0 < M := ho.M_pos
  have hk1 : 1 ≤ ⌈256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  exact ⟨⌈256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2⌉₊, hk1, le_rfl,
    mpds_complexity ho hε hlam_eq hx₀ (le_of_lt hd₀) hk1 (Nat.le_ceil _) hseq⟩

/-! ### Iterate boundedness for `PDS` -/

/-- Squared distance recurrence for `PDS` relative to an optimal solution `xStar`. -/
theorem pds_dist_sq_le {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ xStar : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤)
    (hseq : IsPdsSequence f h f' lam x₀ x s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - x₀‖ ≤ d₀) (k : ℕ) :
    ‖x k - xStar‖ ^ 2 ≤ d₀ ^ 2 + 4 * lam ^ 2 * M ^ 2 * (k : ℝ) := by
  induction k with
  | zero =>
    rw [hseq.init, norm_sub_rev, Nat.cast_zero, mul_zero, add_zero]
    nlinarith [norm_nonneg (xStar - x₀)]
  | succ n ih =>
    have hprev : h (x n) ≠ ⊤ := hseq.dom_h hx₀ n
    have hstep := pds_step_le ho hlam hprev (hseq.step (Nat.succ_pos n)) hxStar_dom
    have hlin : linearization f f' (x n) xStar ≤ (f xStar).toReal :=
      linearization_le_toReal (ho.subgrad hprev) (ho.dom_subset hxStar_dom)
    have hstar_sum : (f xStar + h xStar).toReal = (f xStar).toReal + (h xStar).toReal :=
      EReal.toReal_add (ho.dom_subset hxStar_dom) (ho.closedConvex_f.ne_bot xStar)
        hxStar_dom (ho.closedConvex_h.ne_bot xStar)
    have hopt := hxStar_opt (x (n + 1)) (hseq.dom_h hx₀ (n + 1))
    have hmul : 0 ≤ (2 * lam) * (2 * lam * M ^ 2 + ‖xStar - x n‖ ^ 2 / (2 * lam) -
        ‖xStar - x (n + 1)‖ ^ 2 / (2 * lam)) :=
      mul_nonneg (by positivity) (by linarith)
    have hsimp : (2 * lam) * (2 * lam * M ^ 2 + ‖xStar - x n‖ ^ 2 / (2 * lam) -
        ‖xStar - x (n + 1)‖ ^ 2 / (2 * lam)) =
        4 * lam ^ 2 * M ^ 2 + ‖xStar - x n‖ ^ 2 - ‖xStar - x (n + 1)‖ ^ 2 := by
      field_simp [ne_of_gt hlam]; ring
    rw [hsimp, norm_sub_rev xStar (x n), norm_sub_rev xStar (x (n + 1))] at hmul
    push_cast
    linarith

/-- Distance from the initial point `x_0` for every iterate of `PDS`. -/
theorem pds_norm_sub_init_le {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ}
    {x₀ xStar : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤)
    (hseq : IsPdsSequence f h f' lam x₀ x s) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - x₀‖ ≤ d₀) (k : ℕ) :
    ‖x k - x₀‖ ≤ 2 * d₀ + 2 * lam * M * Real.sqrt (k : ℝ) := by
  have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hM : 0 < M := ho.M_pos
  have htri : ‖x k - x₀‖ ≤ ‖x k - xStar‖ + ‖xStar - x₀‖ := by
    have hsub : x k - x₀ = (x k - xStar) + (xStar - x₀) := by abel
    rw [hsub]; exact norm_add_le _ _
  have hdist : ‖x k - xStar‖ ≤ d₀ + 2 * lam * M * Real.sqrt (k : ℝ) := by
    calc ‖x k - xStar‖
        = Real.sqrt (‖x k - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (d₀ ^ 2 + 4 * lam ^ 2 * M ^ 2 * (k : ℝ)) :=
          Real.sqrt_le_sqrt (pds_dist_sq_le ho hlam hx₀ hseq hxStar_dom hxStar_opt hd₀ k)
      _ ≤ Real.sqrt (d₀ ^ 2) + Real.sqrt (4 * lam ^ 2 * M ^ 2 * (k : ℝ)) :=
          sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ = d₀ + 2 * lam * M * Real.sqrt (k : ℝ) := by
          have hfac : 4 * lam ^ 2 * M ^ 2 * (k : ℝ) = (2 * lam * M) ^ 2 * (k : ℝ) := by ring
          rw [Real.sqrt_sq hd₀_nonneg, hfac, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
  linarith

/-- Ball containment `x_k ∈ B(x_0, 4 d_0)` for `PDS` iterates up to
`256 M^2 d_0^2 / \bar \varepsilon^2`. -/
theorem pds_mem_closedBall {f h : H → EReal} {f' : H → H} {M εbar lam d₀ : ℝ}
    {x₀ xStar : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hlam_eq : lam = εbar / (16 * M ^ 2))
    (hx₀ : h x₀ ≠ ⊤) (hseq : IsPdsSequence f h f' lam x₀ x s) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - x₀‖ ≤ d₀) {k : ℕ} (hk : (k : ℝ) ≤ 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2) :
    x k ∈ Metric.closedBall x₀ (4 * d₀) := by
  have hM : 0 < M := ho.M_pos
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hsqrt : Real.sqrt (k : ℝ) ≤ 16 * M * d₀ / εbar := by
    have h1 := Real.sqrt_le_sqrt hk
    have hfac : 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2 = (16 * M * d₀ / εbar) ^ 2 := by ring
    rwa [hfac, Real.sqrt_sq (by positivity)] at h1
  have hterm : 2 * lam * M * Real.sqrt (k : ℝ) ≤ 2 * d₀ :=
    (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq
      (by rw [hlam_eq]; field_simp [ne_of_gt hM, ne_of_gt hε])
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith [pds_norm_sub_init_le ho hlam hx₀ hseq hxStar_dom hxStar_opt hd₀ k]

/-! ### Equivalence of `PDS` and `MPDS` and complexity of `PDS` -/

/-- A `PDS` step whose iterate lies in `B(x_0, r)` is automatically a ball-constrained step. -/
theorem isPdsStep_ballConstrained_of_mem {f h : H → EReal} {f' : H → H} {lam r : ℝ}
    {x₀ x_prev x_curr s_curr : H}
    (hstep : IsPdsStep f h f' lam x_prev x_curr s_curr)
    (hmem : x_curr ∈ Metric.closedBall x₀ r) :
    IsPdsStep f (ballConstrainedRegularizer h x₀ r) f' lam x_prev x_curr s_curr := by
  rw [isPdsStep_iff]
  refine ⟨hstep.dual_eq, by rw [ballConstrainedRegularizer_of_mem h x₀ r hmem]; exact hstep.dom_h,
    fun u ↦ ?_⟩
  have hcurr : proxRegularizer (ballConstrainedRegularizer h x₀ r) lam x_prev x_curr =
      proxRegularizer h lam x_prev x_curr := by
    rw [proxRegularizer_def, proxRegularizer_def, ballConstrainedRegularizer_of_mem h x₀ r hmem]
  have hu_le : proxRegularizer h lam x_prev u ≤
      proxRegularizer (ballConstrainedRegularizer h x₀ r) lam x_prev u := by
    rw [proxRegularizer_def, proxRegularizer_def, ballConstrainedRegularizer_def]
    exact add_le_add ((add_zero _).symm.trans_le
      (add_le_add le_rfl (VariationalAnalysis.charIndicator_nonneg _ _))) le_rfl
  rw [hcurr]
  exact (hstep.isMin u).trans (add_le_add le_rfl hu_le)

/-- Ergodic primal-dual gap rate for `PDS` on any ball `B(x_0, r)` containing the first `k`
iterates. -/
theorem pds_primalDualGap_le_of_mem_closedBall {f h : H → EReal} {f' : H → H} {M lam r : ℝ}
    {x₀ : H} {x s : ℕ → H} {k : ℕ}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (hx₀ : h x₀ ≠ ⊤) (hr : 0 ≤ r) (hk : 1 ≤ k)
    (hseq : IsPdsSequence f h f' lam x₀ x s)
    (hball : ∀ i ≤ k, x i ∈ Metric.closedBall x₀ r) :
    ballConstrainedObjective f h x₀ r (avgIcc x k) +
        TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
        TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ r) (-avgIcc s k) ≤
      ((2 * lam * M ^ 2 + r ^ 2 / (2 * lam * (k : ℝ)) : ℝ) : EReal) := by
  have hcore := ballConstrained_pds_gap_core ho hlam hx₀ hr hk hseq.init (fun i hi ↦
    isPdsStep_ballConstrained_of_mem (hseq.step (Finset.mem_Icc.mp hi).1)
      (hball i (Finset.mem_Icc.mp hi).2))
  rw [← EReal.coe_toReal hcore.2.1 hcore.1,
    ← EReal.coe_toReal hcore.2.2.2.1 hcore.2.2.1,
    ← EReal.coe_toReal hcore.2.2.2.2.2.1 hcore.2.2.2.2.1,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hcore.2.2.2.2.2.2

/-- Exact primal-dual iteration complexity of `PDS` on `B(x_0, 4 d_0)` with at most
`256 M^2 d_0^2 / \bar\varepsilon^2` iterations when `1 ≤ 256 M^2 d_0^2 / \bar\varepsilon^2`. -/
theorem pds_complexity_exact {f h : H → EReal} {f' : H → H} {M εbar lam d₀ : ℝ}
    {x₀ xStar : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hlam_eq : lam = εbar / (16 * M ^ 2))
    (hx₀ : h x₀ ≠ ⊤) (hseq : IsPdsSequence f h f' lam x₀ x s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - x₀‖ ≤ d₀)
    (hR : 1 ≤ 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2 ∧
      (∀ i ≤ k, x i ∈ Metric.closedBall x₀ (4 * d₀)) ∧
      ballConstrainedObjective f h x₀ (4 * d₀) (avgIcc x k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀))
            (-avgIcc s k) ≤ (εbar : EReal) := by
  have hM : 0 < M := ho.M_pos
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  set R : ℝ := 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2
  by_cases hR2 : 2 ≤ R
  · have h2 : 2 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
    set k : ℕ := ⌊R⌋₊
    have hk1 : 1 ≤ k := by omega
    have hkR : (k : ℝ) ≤ R := Nat.floor_le (by linarith)
    have h47 : (4 / 7 : ℝ) * R ≤ (k : ℝ) := by
      by_cases hR3 : R < 3
      · have h2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
        linarith
      · push Not at hR3
        linarith [Nat.lt_floor_add_one R]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hball : ∀ i ≤ k, x i ∈ Metric.closedBall x₀ (4 * d₀) := fun i hi ↦
      pds_mem_closedBall ho hε hlam_eq hx₀ hseq hxStar_dom hxStar_opt hd₀
        ((Nat.cast_le.mpr hi).trans hkR)
    refine ⟨k, hk1, hkR, hball,
      (pds_primalDualGap_le_of_mem_closedBall ho hlam hx₀ (by linarith : 0 ≤ 4 * d₀) hk1 hseq
        hball).trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    have h1 : 2 * lam * M ^ 2 = εbar / 8 := by rw [hlam_eq]; field_simp [ne_of_gt hM]; ring
    have h2' : (4 * d₀) ^ 2 / (2 * lam * (k : ℝ)) = R * εbar / (2 * (k : ℝ)) := by
      rw [hlam_eq]; dsimp only [R]; field_simp [ne_of_gt hM, ne_of_gt hε, ne_of_gt hk_pos]; ring
    have h3 : R * εbar / (2 * (k : ℝ)) ≤ 7 / 8 * εbar := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · push Not at hR2
    have hkR : ((1 : ℕ) : ℝ) ≤ R := by simpa using hR
    have hball : ∀ i ≤ 1, x i ∈ Metric.closedBall x₀ (4 * d₀) := fun i hi ↦
      pds_mem_closedBall ho hε hlam_eq hx₀ hseq hxStar_dom hxStar_opt hd₀
        ((Nat.cast_le.mpr hi).trans hkR)
    refine ⟨1, le_rfl, hkR, hball, ?_⟩
    have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := rfl
    have havg_x : avgIcc x 1 = x 1 := by
      rw [avgIcc_def, hIcc1, Finset.sum_singleton]; simp
    have havg_s : avgIcc s 1 = s 1 := by
      rw [avgIcc_def, hIcc1, Finset.sum_singleton]; simp
    rw [havg_x, havg_s]
    have hstep1 : IsPdsStep f h f' lam x₀ (x 1) (s 1) := by
      have hs := hseq.step (k := 1) le_rfl
      rwa [Nat.sub_self, hseq.init] at hs
    have hs1 : s 1 = f' x₀ := hstep1.dual_eq
    have hx1_dom : h (x 1) ≠ ⊤ := hstep1.dom_h
    have hx1_ball : x 1 ∈ Metric.closedBall x₀ (4 * d₀) := hball 1 le_rfl
    have hobj_eq : ballConstrainedObjective f h x₀ (4 * d₀) (x 1) = f (x 1) + h (x 1) :=
      ballConstrainedObjective_of_mem f h x₀ (4 * d₀) hx1_ball
    have hobj_bot : f (x 1) + h (x 1) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨ho.closedConvex_f.ne_bot _, ho.closedConvex_h.ne_bot _⟩
    have hobj_top : f (x 1) + h (x 1) ≠ ⊤ :=
      (ereal_add_ne_top_iff (ho.closedConvex_f.ne_bot _) (ho.closedConvex_h.ne_bot _)).mpr
        ⟨ho.dom_subset hx1_dom, hx1_dom⟩
    have hfstar_eq : TauCeti.fenchelConjugate (innerₗ H) f (s 1) =
        ((⟪s 1, x₀⟫ - (f x₀).toReal : ℝ) : EReal) := by
      have hsub : s 1 ∈ TauCeti.subdifferential (innerₗ H) f x₀ := by
        rw [hs1]; exact ho.subgrad hx₀
      have hbot : TauCeti.fenchelConjugate (innerₗ H) f (s 1) ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ H) (ho.dom_subset hx₀) (s 1)
      have htop : TauCeti.fenchelConjugate (innerₗ H) f (s 1) ≠ ⊤ :=
        TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hsub
      have hreal := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
        (innerₗ H) hsub
      rw [innerₗ_apply_apply, real_inner_comm] at hreal
      rw [← EReal.coe_toReal htop hbot, EReal.coe_eq_coe_iff]
      linarith
    have hhstar_le :
        TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ (4 * d₀)) (-s 1) ≤
          ((-(⟪s 1, x₀⟫) + (f x₀).toReal - (f xStar + h xStar).toReal +
            8 * M * d₀ : ℝ) : EReal) := by
      rw [TauCeti.fenchelConjugate_apply, iSup_le_iff]
      intro u
      by_cases hu_top : ballConstrainedRegularizer h x₀ (4 * d₀) u = ⊤
      · rw [hu_top]; simp
      · obtain ⟨hu_h, hu_ball⟩ :=
          (ballConstrainedRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot u) x₀ (4 * d₀)).mp hu_top
        rw [ballConstrainedRegularizer_of_mem h x₀ (4 * d₀) hu_ball,
          ← EReal.coe_toReal hu_h (ho.closedConvex_h.ne_bot u), ← EReal.coe_sub,
          EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_neg_right, real_inner_comm]
        have hu_dist : ‖u - x₀‖ ≤ 4 * d₀ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
        have hlin_u : (f u).toReal - ((f x₀).toReal + ⟪f' x₀, u - x₀⟫) ≤ 2 * M * ‖u - x₀‖ := by
          simpa only [linearization_def] using toReal_sub_linearization_le ho hu_h hx₀
        have hopt_u : (f xStar + h xStar).toReal ≤ (f u).toReal + (h u).toReal := by
          have h := hxStar_opt u hu_h
          rwa [EReal.toReal_add (ho.dom_subset hu_h) (ho.closedConvex_f.ne_bot u) hu_h
            (ho.closedConvex_h.ne_bot u)] at h
        have hinner_split : -(⟪s 1, u⟫) = -(⟪s 1, x₀⟫) - ⟪f' x₀, u - x₀⟫ := by
          rw [hs1, inner_sub_right]; ring
        have hMd : 2 * M * ‖u - x₀‖ ≤ 8 * M * d₀ := by nlinarith [hM, hu_dist]
        linarith
    have hstep_star : (f (x 1) + h (x 1)).toReal - (f xStar + h xStar).toReal ≤
        2 * lam * M ^ 2 + d₀ ^ 2 / (2 * lam) := by
      have hp := pds_step_le ho hlam hx₀ hstep1 hxStar_dom
      have hlin_le : linearization f f' x₀ xStar ≤ (f xStar).toReal :=
        linearization_le_toReal (ho.subgrad hx₀) (ho.dom_subset hxStar_dom)
      have hstar_add : (f xStar + h xStar).toReal = (f xStar).toReal + (h xStar).toReal :=
        EReal.toReal_add (ho.dom_subset hxStar_dom) (ho.closedConvex_f.ne_bot xStar) hxStar_dom
          (ho.closedConvex_h.ne_bot xStar)
      have hd_sq : ‖xStar - x₀‖ ^ 2 / (2 * lam) ≤ d₀ ^ 2 / (2 * lam) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd₀ 2) (by positivity)
      have hnonneg : 0 ≤ ‖xStar - x 1‖ ^ 2 / (2 * lam) := by positivity
      linarith
    rw [hobj_eq, hfstar_eq, ← EReal.coe_toReal hobj_top hobj_bot]
    refine (add_le_add le_rfl hhstar_le).trans ?_
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hterm1 : 2 * lam * M ^ 2 = εbar / 8 := by
      rw [hlam_eq]; field_simp [ne_of_gt hM]; ring
    have hterm2 : d₀ ^ 2 / (2 * lam) = R * εbar / 32 := by
      rw [hlam_eq]; dsimp only [R]; field_simp [ne_of_gt hM, ne_of_gt hε]; ring
    have hMd_sq : (8 * M * d₀) ^ 2 = R * εbar ^ 2 / 4 := by
      dsimp only [R]; field_simp [ne_of_gt hε]; ring
    have hMd_bound : 8 * M * d₀ ≤ (3 / 4 : ℝ) * εbar := by
      have hsq_le : (8 * M * d₀) ^ 2 ≤ ((3 / 4 : ℝ) * εbar) ^ 2 := by
        rw [hMd_sq]; nlinarith [sq_nonneg εbar]
      nlinarith [sq_nonneg (8 * M * d₀ - (3 / 4 : ℝ) * εbar), mul_nonneg (le_of_lt hM) hd₀_nonneg]
    have hR_term : R * εbar / 32 ≤ εbar / 16 := by nlinarith
    linarith

/-- Unconditional primal-dual complexity bound for `PDS` valid for all `d_0 ≥ 0` and
`\bar \varepsilon > 0`. -/
theorem pds_complexity_general {f h : H → EReal} {f' : H → H} {M εbar lam d₀ : ℝ}
    {x₀ xStar : H} {x s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hε : 0 < εbar) (hlam_eq : lam = εbar / (16 * M ^ 2))
    (hx₀ : h x₀ ≠ ⊤) (hseq : IsPdsSequence f h f' lam x₀ x s)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hd₀ : ‖xStar - x₀‖ ≤ d₀) :
    let k := max 1 ⌈256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2⌉₊
    let r := 2 * d₀ + 2 * lam * M * Real.sqrt (k : ℝ)
    (∀ i ≤ k, x i ∈ Metric.closedBall x₀ r) ∧
      ballConstrainedObjective f h x₀ r (avgIcc x k) +
          TauCeti.fenchelConjugate (innerₗ H) f (avgIcc s k) +
          TauCeti.fenchelConjugate (innerₗ H) (ballConstrainedRegularizer h x₀ r) (-avgIcc s k) ≤
        ((εbar / 8 + r ^ 2 / (2 * lam * (k : ℝ)) : ℝ) : EReal) ∧
      εbar / 8 + r ^ 2 / (2 * lam * (k : ℝ)) ≤ εbar := by
  intro k r
  have hM : 0 < M := ho.M_pos
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hd₀_nonneg : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hball : ∀ i ≤ k, x i ∈ Metric.closedBall x₀ r := fun i hi ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [pds_norm_sub_init_le ho hlam hx₀ hseq hxStar_dom hxStar_opt hd₀ i,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hi))
        (by positivity : (0 : ℝ) ≤ 2 * lam * M)]
  have h1 : 2 * lam * M ^ 2 = εbar / 8 := by rw [hlam_eq]; field_simp [ne_of_gt hM]; ring
  have hgap := pds_primalDualGap_le_of_mem_closedBall ho hlam hx₀ (by positivity) hk1 hseq hball
  rw [h1] at hgap
  refine ⟨hball, hgap, ?_⟩
  have hkR : 256 * M ^ 2 * d₀ ^ 2 / εbar ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hr_sq : r ^ 2 ≤ 8 * d₀ ^ 2 + 8 * lam ^ 2 * M ^ 2 * (k : ℝ) := by
    have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (2 * d₀ - 2 * lam * M * Real.sqrt (k : ℝ))]
  have hdiv : r ^ 2 / (2 * lam * (k : ℝ)) ≤ εbar / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 256 * M ^ 2 * d₀ ^ 2 ≤ (k : ℝ) * εbar ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at hkR
    have hterm1 : 8 * d₀ ^ 2 ≤ εbar / 4 * (2 * lam * (k : ℝ)) := by
      rw [hlam_eq]
      have hrew : εbar / 4 * (2 * (εbar / (16 * M ^ 2)) * (k : ℝ)) =
          (k : ℝ) * εbar ^ 2 / (32 * M ^ 2) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]; linarith
    have hterm2 : 8 * lam ^ 2 * M ^ 2 * (k : ℝ) = εbar / 4 * (2 * lam * (k : ℝ)) := by
      rw [hlam_eq]; field_simp [ne_of_gt hM]; ring
    linarith
  linarith

end Papers.arxiv_2412_00585
