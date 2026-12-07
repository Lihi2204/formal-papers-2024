module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.ApproximationBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Open-Loop Policy Stability and Simplified Approximation Bounds

Open-loop policy stability (`AssmOpenloop`), preservation of stability under greedy selection
(`lem:assm_5_4`), maximal Bellman mismatch functional (`bellmanMaxMismatch`), mismatch comparisons
(`lem:mismatch`, `eq:mismatch-reln`), and simplified approximation bounds (`thm:openloop bound`).

## Main declarations

* `Papers.arxiv_2402_08813.AssmOpenloop`,
  `Papers.arxiv_2402_08813.isPolicyStable_of_greedy_of_openLoop`,
  `Papers.arxiv_2402_08813.assmOpenloop_implies_assmN1`,
  `Papers.arxiv_2402_08813.assmOpenloop_implies_assmN2`: open-loop stability assumption and
  one-step lookahead stability (`assm:openloop`, `lem:assm_5_4`).
* `Papers.arxiv_2402_08813.bellmanMaxMismatch`,
  `Papers.arxiv_2402_08813.ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch`,
  `Papers.arxiv_2402_08813.iSup_bellmanMismatchPolicy_eq_bellmanMaxMismatch`,
  `Papers.arxiv_2402_08813.bellmanOptMismatchEReal_le_bellmanMaxMismatch`: maximal Bellman
  mismatch functional (`def:openloop`) and mismatch bounds (`lem:mismatch`, `eq:mismatch-reln`).
* `Papers.arxiv_2402_08813.thm_openloop_bound_hat`,
  `Papers.arxiv_2402_08813.thm_openloop_bound_hat_of_ne_top`,
  `Papers.arxiv_2402_08813.thm_openloop_bound_orig`,
  `Papers.arxiv_2402_08813.thm_openloop_bound_orig_of_ne_top`: open-loop model approximation
  bounds (`thm:openloop bound`).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`, Section 3.4):
* `Assumption 5` (`main.tex:508-511`): `AssmOpenloop`.
* `Lemma 4` (`main.tex:515-517`, Appendix E):
  `isPolicyStable_of_greedy_of_openLoop`, `assmOpenloop_implies_assmN1`,
  `assmOpenloop_implies_assmN2`.
* `Definition 8` (`main.tex:520-527`): `bellmanMaxMismatch`.
* `Lemma 5` (`main.tex:530-537`, Appendix F):
  `iSup_bellmanMismatchPolicy_eq_bellmanMaxMismatch`,
  `bellmanOptMismatchEReal_le_bellmanMaxMismatch`.
* `Theorem 2` (`main.tex:540-557`): `thm_openloop_bound_hat`,
  `thm_openloop_bound_hat_of_ne_top`, `thm_openloop_bound_orig`,
  `thm_openloop_bound_orig_of_ne_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08813

section OpenLoopBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- `Assumption 5` (`main.tex:508-511`): for the stability tuple `(κ, w)` with
`0 < κ` and `γ * κ < 1`, every deterministic open-loop policy `openLoopPolicy a` belongs to
`Π_S(κ, w) ∩ \hat Π_S(κ, w)`, and both `G(\hat V^\star)` and `\hat G(V^\star)` are nonempty. -/
structure AssmOpenloop (M Mhat : MDP S A) (κ : ℝ) (w : S → ℝ)
    (hDP : AssmDPSolvable M Mhat w) : Prop where
  /-- Positivity of `κ`. -/
  κ_pos : 0 < κ
  /-- Strict contraction condition `γ * κ < 1`. -/
  γ_mul_κ_lt_one : M.γ * κ < 1
  /-- Every deterministic open-loop policy is `(κ, w)`-stable in `M`. -/
  openLoop_orig : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a)
  /-- Every deterministic open-loop policy is `(κ, w)`-stable in `Mhat`. -/
  openLoop_hat : ∀ a : A, IsPolicyStable Mhat κ w (openLoopPolicy a)
  /-- `G(\hat V^\star)` is nonempty. -/
  greedy_hatOptVal_nonempty : (greedySet M hDP.hatOptVal).Nonempty
  /-- `\hat G(V^\star)` is nonempty. -/
  greedy_origOptVal_nonempty : (greedySet Mhat hDP.origOptVal).Nonempty

/-- Equational characterization of `AssmOpenloop`. -/
theorem assmOpenloop_iff {M Mhat : MDP S A} {κ : ℝ} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) :
    AssmOpenloop M Mhat κ w hDP ↔
      0 < κ ∧ M.γ * κ < 1 ∧
      (∀ a : A, IsPolicyStable M κ w (openLoopPolicy a)) ∧
      (∀ a : A, IsPolicyStable Mhat κ w (openLoopPolicy a)) ∧
      (greedySet M hDP.hatOptVal).Nonempty ∧
      (greedySet Mhat hDP.origOptVal).Nonempty :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

private lemma coe_pos_mul_ne_bot {c : ℝ} (hc : 0 < c) {y : EReal} (hy : y ≠ ⊥) :
    (c : EReal) * y ≠ ⊥ := by
  induction y with
  | bot => exact absurd rfl hy
  | coe r =>
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    exact top_ne_bot

/-- Core step of `Lemma 4` (`app:assm_5_4`): if every deterministic open-loop
policy `openLoopPolicy a` is `(κ, w)`-stable in `M` (with `0 < κ`, `γ * κ < 1`, and `w ≥ 1`
measurable), then any one-step greedy policy `π ∈ greedySet M v` with respect to a measurable
`v : WeightedSupFun S w` bounded below by `b` is `(κ, w)`-stable in `M`. -/
theorem isPolicyStable_of_greedy_of_openLoop {M : MDP S A} {κ : ℝ} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hw_m : Measurable w) (hκ : 0 < κ) (hγκ : M.γ * κ < 1)
    (hopen : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    {v : WeightedSupFun S w} (hv_m : Measurable v) {b : ℝ} (hv_lb : ∀ s, b ≤ v s)
    {π : Kernel S A} (hπ_gr : π ∈ greedySet M v) :
    π ∈ policyStableSet M κ w := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  obtain ⟨hπ_mk, hπ_eq⟩ := mem_greedySet_iff.mp hπ_gr
  refine mem_policyStableSet_iff.mpr ⟨hπ_mk, ?_⟩
  have hw_nn : ∀ s', 0 ≤ w s' := fun s' ↦ zero_le_one.trans (hw s')
  have hw_ofReal : Measurable fun s' ↦ ENNReal.ofReal (w s') :=
    ENNReal.measurable_ofReal.comp hw_m
  have hact_drift : ∀ s a,
      ∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a)) ≤ ENNReal.ofReal (κ * w s) := by
    intro s a
    have ha := hopen a
    have hint_a : Integrable w (M.kernel (s, a)) := by
      simpa only [policyNextKernel_openLoopPolicy] using ha.integrable_weight s
    have hdrift_a : ∫ s', w s' ∂(M.kernel (s, a)) ≤ κ * w s := by
      simpa only [policyNextKernel_openLoopPolicy] using ha.drift s
    rw [← ofReal_integral_eq_lintegral_ofReal hint_a (ae_of_all _ hw_nn)]
    exact ENNReal.ofReal_le_ofReal hdrift_a
  have hlint : ∀ s, ∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π s) ≤
      ENNReal.ofReal (κ * w s) := fun s ↦ by
    rw [lintegral_policyNextKernel M π hw_ofReal s]
    calc ∫⁻ a, ∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a)) ∂(π s)
        ≤ ∫⁻ _, ENNReal.ofReal (κ * w s) ∂(π s) := lintegral_mono (hact_drift s)
      _ = ENNReal.ofReal (κ * w s) := by simp
  have hw_int : ∀ s, Integrable w (policyNextKernel M π s) := fun s ↦ by
    refine ⟨hw_m.aestronglyMeasurable, ?_⟩
    have heq : (fun s' ↦ ‖w s'‖ₑ) = fun s' ↦ ENNReal.ofReal (w s') :=
      funext fun s' ↦ Real.eNorm_eq_ofReal (hw_nn s')
    rw [HasFiniteIntegral, heq]
    exact lt_of_le_of_lt (hlint s) ENNReal.ofReal_lt_top
  have hdrift : ∀ s, ∫ s', w s' ∂(policyNextKernel M π s) ≤ κ * w s := fun s ↦ by
    have hint_eq := (ofReal_integral_eq_lintegral_ofReal (hw_int s) (ae_of_all _ hw_nn)).symm
    have h1 := hlint s
    rw [hint_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (hw_nn s))).mp h1
  rcases isEmpty_or_nonempty S with hS_empty | hS_ne
  · refine ⟨hκ, hγκ, fun s ↦ hS_empty.elim s,
      ⟨0, le_rfl, fun s ↦ hS_empty.elim s⟩, hw_int, hdrift⟩
  obtain ⟨s₀⟩ := hS_ne
  have hA_ne : Nonempty A := by
    by_contra hA
    have hAe : IsEmpty A := not_nonempty_iff.mp hA
    have hu : (univ : Set A) = ∅ := univ_eq_empty_iff.mpr hAe
    have h1 : (π s₀) univ = 1 := measure_univ
    rw [hu, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨a₀⟩ := hA_ne
  have ha₀ := hopen a₀
  obtain ⟨C₀, hC₀, hcost₀⟩ := ha₀.cost_bdd
  have hact_bd_a₀ : ∀ s, |bellmanOpReal M (openLoopPolicy a₀) v s| ≤
      (C₀ + M.γ * ‖v‖ * κ) * w s := fun s ↦ by
    have hint_a := integrable_of_measurable_weightedSupFun (ha₀.integrable_weight s) hv_m
    have h1 : |∫ s', v s' ∂(policyNextKernel M (openLoopPolicy a₀) s)| ≤ ‖v‖ * (κ * w s) := by
      calc |∫ s', v s' ∂(policyNextKernel M (openLoopPolicy a₀) s)|
          ≤ ∫ s', |v s'| ∂(policyNextKernel M (openLoopPolicy a₀) s) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s', ‖v‖ * w s' ∂(policyNextKernel M (openLoopPolicy a₀) s) :=
            integral_mono hint_a.abs ((ha₀.integrable_weight s).const_mul ‖v‖)
              (WeightedSupFun.abs_apply_le_norm_mul v)
        _ = ‖v‖ * ∫ s', w s' ∂(policyNextKernel M (openLoopPolicy a₀) s) :=
            integral_const_mul _ _
        _ ≤ ‖v‖ * (κ * w s) := mul_le_mul_of_nonneg_left (ha₀.drift s) (norm_nonneg v)
    rw [bellmanOpReal_def]
    calc |policyCost M (openLoopPolicy a₀) s +
            M.γ * ∫ s', v s' ∂(policyNextKernel M (openLoopPolicy a₀) s)|
        ≤ |policyCost M (openLoopPolicy a₀) s| +
            M.γ * |∫ s', v s' ∂(policyNextKernel M (openLoopPolicy a₀) s)| := by
          simpa only [abs_mul, abs_of_nonneg M.γ_nonneg] using abs_add_le
            (policyCost M (openLoopPolicy a₀) s)
            (M.γ * ∫ s', v s' ∂(policyNextKernel M (openLoopPolicy a₀) s))
      _ ≤ C₀ * w s + M.γ * (‖v‖ * (κ * w s)) :=
          add_le_add (hcost₀ s) (mul_le_mul_of_nonneg_left h1 M.γ_nonneg)
      _ = (C₀ + M.γ * ‖v‖ * κ) * w s := by ring
  have hact_eq_a₀ : ∀ s, bellmanActionEReal M v s a₀ =
      (bellmanOpReal M (openLoopPolicy a₀) v s : EReal) := fun s ↦ by
    have hmem_v : Integrable v (M.kernel (s, a₀)) := by
      simpa only [policyNextKernel_openLoopPolicy] using
        integrable_of_measurable_weightedSupFun (ha₀.integrable_weight s) hv_m
    rw [bellmanActionEReal_def, bellmanOpReal_def, policyCost_openLoopPolicy,
      policyNextKernel_openLoopPolicy, extIntegral_eq_coe_integral hmem_v,
      ← EReal.coe_mul, ← EReal.coe_add]
  have hopt_le_bd : ∀ s, bellmanOptOpEReal M v s ≤ ((C₀ + M.γ * ‖v‖ * κ) * w s : EReal) :=
    fun s ↦ by
      have hle1 : bellmanOptOpEReal M v s ≤ bellmanActionEReal M v s a₀ := by
        rw [bellmanOptOpEReal_def]; exact iInf_le _ a₀
      rw [hact_eq_a₀ s] at hle1
      exact hle1.trans (EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans (hact_bd_a₀ s)))
  have hopt_ne_top : ∀ s, bellmanOptOpEReal M v s ≠ ⊤ := fun s ↦
    ((hopt_le_bd s).trans_lt (EReal.coe_lt_top _)).ne
  have hpair_int : ∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s) ∧
      Integrable v (policyNextKernel M π s) := fun s ↦ by
    have hP_mk : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
    have heq : extIntegral (fun a ↦ M.cost (s, a)) (π s) +
        (M.γ : EReal) * extIntegral v (policyNextKernel M π s) =
        (bellmanOptOpReal M v s : EReal) := by
      rw [← bellmanOpEReal_def, hπ_eq s,
        coe_bellmanOptOpReal_eq_of_ne_top M hv_lb (hopt_ne_top s)]
    have hx_bot : extIntegral (fun a ↦ M.cost (s, a)) (π s) ≠ ⊥ :=
      extIntegral_ne_bot_of_bddBelow (fun a ↦ M.cMin_le (s, a)) (π s)
    have hy_bot : extIntegral v (policyNextKernel M π s) ≠ ⊥ :=
      extIntegral_ne_bot_of_bddBelow hv_lb (policyNextKernel M π s)
    have hx_top : extIntegral (fun a ↦ M.cost (s, a)) (π s) ≠ ⊤ := by
      intro hxt
      rw [hxt, EReal.top_add_of_ne_bot (coe_pos_mul_ne_bot M.γ_pos hy_bot)] at heq
      exact EReal.top_ne_coe _ heq
    have hy_top : extIntegral v (policyNextKernel M π s) ≠ ⊤ := by
      intro hyt
      rw [hyt, EReal.mul_top_of_pos (EReal.coe_pos.mpr M.γ_pos),
        EReal.add_top_of_ne_bot hx_bot] at heq
      exact EReal.top_ne_coe _ heq
    exact ⟨(extIntegral_ne_top_iff_integrable (M.measurable_cost.comp measurable_prodMk_left)
        (fun a ↦ M.cMin_le (s, a))).mp hx_top,
      (extIntegral_ne_top_iff_integrable hv_m hv_lb).mp hy_top⟩
  have hcost_int : ∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s) := fun s ↦ (hpair_int s).1
  have hv_int : ∀ s, Integrable v (policyNextKernel M π s) := fun s ↦ (hpair_int s).2
  have hc_bdd : ∀ s, |policyCost M π s| ≤
      max ((C₀ + M.γ * ‖v‖ * κ) + M.γ * |b|) |M.cMin| * w s := fun s ↦ by
    have hP_mk : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
    have heq_real : bellmanOpReal M π v s = bellmanOptOpReal M v s := by
      have h1 := (hπ_eq s).trans (coe_bellmanOptOpReal_eq_of_ne_top M hv_lb (hopt_ne_top s)).symm
      rw [bellmanOpEReal_eq_coe_real M π (hcost_int s) (hv_int s), EReal.coe_eq_coe_iff] at h1
      exact h1
    have hopt_le : bellmanOptOpReal M v s ≤ (C₀ + M.γ * ‖v‖ * κ) * w s := by
      rw [← EReal.coe_le_coe_iff, coe_bellmanOptOpReal_eq_of_ne_top M hv_lb (hopt_ne_top s)]
      exact hopt_le_bd s
    have hint_lb : b ≤ ∫ s', v s' ∂(policyNextKernel M π s) := by
      calc b = ∫ _, b ∂(policyNextKernel M π s) := by simp [integral_const, probReal_univ]
        _ ≤ ∫ s', v s' ∂(policyNextKernel M π s) :=
            integral_mono (integrable_const _) (hv_int s) hv_lb
    have hc_lower : M.cMin ≤ policyCost M π s := by
      rw [policyCost_def]
      calc M.cMin = ∫ _, M.cMin ∂(π s) := by simp [integral_const, probReal_univ]
        _ ≤ ∫ a, M.cost (s, a) ∂(π s) :=
            integral_mono (integrable_const _) (hcost_int s) fun a ↦ M.cMin_le (s, a)
    have hc_upper : policyCost M π s ≤ (C₀ + M.γ * ‖v‖ * κ + M.γ * |b|) * w s := by
      have hdef : policyCost M π s = bellmanOpReal M π v s -
          M.γ * ∫ s', v s' ∂(policyNextKernel M π s) := by
        rw [bellmanOpReal_def]; ring
      have hnb : -b ≤ |b| := neg_le_abs b
      have hnbw : |b| ≤ |b| * w s := le_mul_of_one_le_right (abs_nonneg b) (hw s)
      rw [hdef, heq_real]
      nlinarith [M.γ_nonneg, hopt_le, hint_lb, hnb, hnbw]
    have hws : 0 ≤ w s := hw_nn s
    rw [abs_le]
    constructor
    · have hc1 : -|M.cMin| ≤ M.cMin := neg_abs_le M.cMin
      have hc2 : -(|M.cMin| * w s) ≤ -|M.cMin| := by
        linarith [le_mul_of_one_le_right (abs_nonneg M.cMin) (hw s)]
      have hm1 : |M.cMin| ≤ max (C₀ + M.γ * ‖v‖ * κ + M.γ * |b|) |M.cMin| := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hm1 hws]
    · have hm2 : C₀ + M.γ * ‖v‖ * κ + M.γ * |b| ≤
          max (C₀ + M.γ * ‖v‖ * κ + M.γ * |b|) |M.cMin| := le_max_left _ _
      exact hc_upper.trans (mul_le_mul_of_nonneg_right hm2 hws)
  exact ⟨hκ, hγκ, hcost_int, ⟨_, le_max_of_le_right (abs_nonneg _), hc_bdd⟩, hw_int, hdrift⟩

/-- `Lemma 4` (part 1): `AssmDPSolvable` and `AssmOpenloop` imply `AssmN1`. -/
theorem assmOpenloop_implies_assmN1 {M Mhat : MDP S A} {κ : ℝ} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hw_m : Measurable w) (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) :
    AssmN1 M Mhat κ w hDP := by
  obtain ⟨π, hπ⟩ := hopen.greedy_hatOptVal_nonempty
  have hst := isPolicyStable_of_greedy_of_openLoop hw hw_m hopen.κ_pos hopen.γ_mul_κ_lt_one
    hopen.openLoop_orig (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
    (mem_valueSet_iff.mp hDP.hatOptVal_mem).2 hπ
  exact (assmN1_iff hDP).mpr ⟨π, hπ, hst⟩

/-- `Lemma 4` (part 2): `AssmDPSolvable` and `AssmOpenloop` imply `AssmN2`. -/
theorem assmOpenloop_implies_assmN2 {M Mhat : MDP S A} {κ : ℝ} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hw_m : Measurable w) (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) :
    AssmN2 M Mhat κ w hDP := by
  obtain ⟨πhat, hπhat⟩ := hopen.greedy_origOptVal_nonempty
  have hγκ : Mhat.γ * κ < 1 := by rw [hDP.γ_eq]; exact hopen.γ_mul_κ_lt_one
  have hst := isPolicyStable_of_greedy_of_openLoop hw hw_m hopen.κ_pos hγκ
    hopen.openLoop_hat (mem_valueSet_iff.mp hDP.origOptVal_mem).1
    (mem_valueSet_iff.mp hDP.origOptVal_mem).2 hπhat
  exact (assmN2_iff hDP).mpr ⟨πhat, hπhat, hst⟩

/-- `Definition 8` (`main.tex:520-527`): Bellman maximum mismatch functional
`D_w^{max} v = sup_{a ∈ A} ‖B^{π_a} v - \hat B^{π_a} v‖_w` in `ℝ≥0∞`, guarded against `⊤`, `⊥`,
and nonpositive weights. -/
def bellmanMaxMismatch (M Mhat : MDP S A) (w : S → ℝ) (v : S → ℝ) : ℝ≥0∞ :=
  ⨆ (a : A) (s : S),
    if bellmanOpEReal M (openLoopPolicy a) v s = ⊤ ∨
        bellmanOpEReal M (openLoopPolicy a) v s = ⊥ ∨
        bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊤ ∨
        bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊥ ∨ w s ≤ 0
    then ⊤
    else ENNReal.ofReal
      (|bellmanOpReal M (openLoopPolicy a) v s - bellmanOpReal Mhat (openLoopPolicy a) v s| / w s)

/-- Definitional expansion of `bellmanMaxMismatch`. -/
theorem bellmanMaxMismatch_def (M Mhat : MDP S A) (w : S → ℝ) (v : S → ℝ) :
    bellmanMaxMismatch M Mhat w v =
      ⨆ (a : A) (s : S),
        if bellmanOpEReal M (openLoopPolicy a) v s = ⊤ ∨
            bellmanOpEReal M (openLoopPolicy a) v s = ⊥ ∨
            bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊤ ∨
            bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊥ ∨ w s ≤ 0
        then ⊤
        else ENNReal.ofReal
          (|bellmanOpReal M (openLoopPolicy a) v s -
            bellmanOpReal Mhat (openLoopPolicy a) v s| / w s) :=
  (rfl)

omit [MeasurableSpace S] in
private lemma ofReal_norm_eq_iSup_div {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (f : WeightedSupFun S w) :
    ENNReal.ofReal ‖f‖ = ⨆ s : S, ENNReal.ofReal (|f s| / w s) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  apply le_antisymm
  · rw [ENNReal.ofReal_le_iff_le_toReal]
    · by_cases hne : (⨆ s : S, ENNReal.ofReal (|f s| / w s)) = ⊤
      · exfalso
        have hbd : (⨆ s : S, ENNReal.ofReal (|f s| / w s)) ≤ ENNReal.ofReal ‖f‖ :=
          iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (WeightedSupFun.abs_div_weight_le_norm f s)
        exact ENNReal.ofReal_ne_top (top_unique (hne ▸ hbd))
      · refine (WeightedSupFun.norm_le_iff ENNReal.toReal_nonneg).mpr fun s ↦ ?_
        have hws : 0 < w s := zero_lt_one.trans_le (hw s)
        refine (div_le_iff₀ hws).mp ?_
        rw [← ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hws.le)]
        exact ENNReal.toReal_mono hne (le_iSup (fun s' ↦ ENNReal.ofReal (|f s'| / w s')) s)
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (WeightedSupFun.abs_div_weight_le_norm f s))
  · exact iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (WeightedSupFun.abs_div_weight_le_norm f s)

/-- Identification `bellmanMaxMismatch M Mhat w v = ⨆ a : A, ENNReal.ofReal (D^{π_a} v)` when
all open-loop policies are stable in `M` and `Mhat`. -/
theorem bellmanMaxMismatch_eq_iSup_openLoop {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κhat w (openLoopPolicy a))
    {v : WeightedSupFun S w} (hv : Measurable v) :
    bellmanMaxMismatch M Mhat w v =
      ⨆ a : A, ENNReal.ofReal (bellmanMismatchPolicy M Mhat hw (h1 a) (h2 a) v hv) := by
  rw [bellmanMaxMismatch_def]
  refine iSup_congr fun a ↦ ?_
  rw [bellmanMismatchPolicy_def, ofReal_norm_eq_iSup_div hw]
  refine iSup_congr fun s ↦ ?_
  have hint1 := integrable_of_measurable_weightedSupFun ((h1 a).integrable_weight s) hv
  have hint2 := integrable_of_measurable_weightedSupFun ((h2 a).integrable_weight s) hv
  have heq1 := bellmanOpEReal_eq_coe_real M (openLoopPolicy a) ((h1 a).integrable_cost s) hint1
  have heq2 := bellmanOpEReal_eq_coe_real Mhat (openLoopPolicy a) ((h2 a).integrable_cost s) hint2
  have h5 : ¬ w s ≤ 0 := not_le.mpr (zero_lt_one.trans_le (hw s))
  simp [heq1, heq2, h5, WeightedSupFun.coe_sub]

/-- Single-policy Bellman mismatch is bounded by `bellmanMaxMismatch` whenever all open-loop
policies are stable in `M` and `Mhat`. -/
theorem ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ1 : IsPolicyStable M κ w π) (hπ2 : IsPolicyStable Mhat κhat w π)
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κhat w (openLoopPolicy a))
    {v : WeightedSupFun S w} (hv : Measurable v) :
    ENNReal.ofReal (bellmanMismatchPolicy M Mhat hw hπ1 hπ2 v hv) ≤
      bellmanMaxMismatch M Mhat w v := by
  rw [bellmanMismatchPolicy_def, ofReal_norm_eq_iSup_div hw,
    bellmanMaxMismatch_eq_iSup_openLoop hw h1 h2 hv]
  refine iSup_le fun s ↦ ?_
  have hws : 0 < w s := zero_lt_one.trans_le (hw s)
  have hint1 := integrable_of_measurable_weightedSupFun (hπ1.integrable_weight s) hv
  have hint2 := integrable_of_measurable_weightedSupFun (hπ2.integrable_weight s) hv
  have heq_ξ : ∀ a : A,
      bellmanOpReal M (openLoopPolicy a) v s - bellmanOpReal Mhat (openLoopPolicy a) v s =
        (M.cost (s, a) - Mhat.cost (s, a)) +
          (M.γ * ∫ s', v s' ∂(M.kernel (s, a)) -
            Mhat.γ * ∫ s', v s' ∂(Mhat.kernel (s, a))) := fun a ↦ by
    rw [bellmanOpReal_def, bellmanOpReal_def, policyCost_openLoopPolicy,
      policyCost_openLoopPolicy, policyNextKernel_openLoopPolicy, policyNextKernel_openLoopPolicy]
    ring
  have hxi_bdd : ∀ a : A,
      ENNReal.ofReal (|bellmanOpReal M (openLoopPolicy a) v s -
          bellmanOpReal Mhat (openLoopPolicy a) v s| / w s) ≤
        ⨆ a' : A, ENNReal.ofReal (bellmanMismatchPolicy M Mhat hw (h1 a') (h2 a') v hv) :=
    fun a ↦ by
      refine le_iSup_of_le a ?_
      rw [bellmanMismatchPolicy_def, ofReal_norm_eq_iSup_div hw]
      refine le_iSup_of_le s ?_
      simp [WeightedSupFun.coe_sub]
  set R : ℝ≥0∞ := ⨆ a' : A, ENNReal.ofReal (bellmanMismatchPolicy M Mhat hw (h1 a') (h2 a') v hv)
  by_cases hR : R = ⊤
  · rw [hR]; exact le_top
  have hxi_real : ∀ a : A,
      |bellmanOpReal M (openLoopPolicy a) v s - bellmanOpReal Mhat (openLoopPolicy a) v s| ≤
        R.toReal * w s := fun a ↦ by
    have h1a := (ENNReal.ofReal_le_iff_le_toReal hR).mp (hxi_bdd a)
    exact (div_le_iff₀ hws).mp h1a
  have hm_cost : Measurable (fun a ↦ M.cost (s, a)) :=
    M.measurable_cost.comp measurable_prodMk_left
  have hm_chat : Measurable (fun a ↦ Mhat.cost (s, a)) :=
    Mhat.measurable_cost.comp measurable_prodMk_left
  have : IsMarkovKernel M.kernel := M.isMarkovKernel_kernel
  have : IsMarkovKernel Mhat.kernel := Mhat.isMarkovKernel_kernel
  have hm_int1 : Measurable fun a ↦ ∫ s', v s' ∂(M.kernel (s, a)) :=
    ((hv.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable.comp
      measurable_prodMk_left
  have hm_int2 : Measurable fun a ↦ ∫ s', v s' ∂(Mhat.kernel (s, a)) :=
    ((hv.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable.comp
      measurable_prodMk_left
  set ξ : A → ℝ := fun a ↦
    bellmanOpReal M (openLoopPolicy a) v s - bellmanOpReal Mhat (openLoopPolicy a) v s
  have hξ_eq : ξ = fun a ↦ (M.cost (s, a) + M.γ * ∫ s', v s' ∂(M.kernel (s, a))) -
      (Mhat.cost (s, a) + Mhat.γ * ∫ s', v s' ∂(Mhat.kernel (s, a))) :=
    funext fun a ↦ by dsimp only [ξ]; rw [heq_ξ a]; ring
  have hm_ξ : Measurable ξ := by
    rw [hξ_eq]
    exact (hm_cost.add (measurable_const.mul hm_int1)).sub
      (hm_chat.add (measurable_const.mul hm_int2))
  have hint_ξ : Integrable ξ (π s) := by
    refine ⟨hm_ξ.aestronglyMeasurable, ?_⟩
    exact ((integrable_const (R.toReal * w s)).mono' hm_ξ.aestronglyMeasurable
      (ae_of_all _ fun a ↦ by simpa only [Real.norm_eq_abs] using hxi_real a)).2
  have hP_mk : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hPhat_mk : IsMarkovKernel (policyNextKernel Mhat π) :=
    isMarkovKernel_policyNextKernel Mhat π
  have hint_int_fn : ∀ (M' : MDP S A) {κ' : ℝ},
      IsPolicyStable M' κ' w π → Integrable v (policyNextKernel M' π s) →
      Integrable (fun a ↦ ∫ s', v s' ∂(M'.kernel (s, a))) (π s) ∧
        ∫ s', v s' ∂(policyNextKernel M' π s) =
          ∫ a, ∫ s', v s' ∂(M'.kernel (s, a)) ∂(π s) := by
    intro M' κ' _ hintM
    have : IsMarkovKernel M'.kernel := M'.isMarkovKernel_kernel
    have hprod : (Kernel.id ×ₖ π) s = (π s).map (Prod.mk s) := by
      rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    have hcomp : Integrable v ((M'.kernel ∘ₖ (Kernel.id ×ₖ π)) s) := by
      simpa only [← policyNextKernel_def] using hintM
    have hcomp_norm :
        Integrable (fun p : S × A ↦ ∫ s', ‖v s'‖ ∂(M'.kernel p)) ((Kernel.id ×ₖ π) s) :=
      ((ProbabilityTheory.integrable_comp_iff hv.aestronglyMeasurable).mp hcomp).2
    have hm_p : Measurable fun p : S × A ↦ ∫ s', v s' ∂(M'.kernel p) :=
      (hv.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'.measurable
    have hint_p : Integrable (fun p : S × A ↦ ∫ s', v s' ∂(M'.kernel p)) ((Kernel.id ×ₖ π) s) := by
      refine hcomp_norm.mono' hm_p.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |∫ s', v s' ∂(M'.kernel p)|
          ≤ ∫ s', |v s'| ∂(M'.kernel p) := abs_integral_le_integral_abs
        _ = ∫ s', ‖v s'‖ ∂(M'.kernel p) := by simp only [Real.norm_eq_abs]
    have hint_a : Integrable (fun a ↦ ∫ s', v s' ∂(M'.kernel (s, a))) (π s) :=
      (integrable_map_measure hm_p.aestronglyMeasurable
        measurable_prodMk_left.aemeasurable).mp (hprod ▸ hint_p)
    have heq : ∫ s', v s' ∂(policyNextKernel M' π s) =
        ∫ a, ∫ s', v s' ∂(M'.kernel (s, a)) ∂(π s) := by
      calc ∫ s', v s' ∂(policyNextKernel M' π s)
          = ∫ p : S × A, (∫ s', v s' ∂(M'.kernel p)) ∂((Kernel.id ×ₖ π) s) := by
            rw [policyNextKernel_def]
            exact ProbabilityTheory.Kernel.integral_comp hcomp
        _ = ∫ p : S × A, (∫ s', v s' ∂(M'.kernel p)) ∂((π s).map (Prod.mk s)) := by rw [hprod]
        _ = ∫ a, ∫ s', v s' ∂(M'.kernel (s, a)) ∂(π s) :=
            integral_map measurable_prodMk_left.aemeasurable hm_p.aestronglyMeasurable
    exact ⟨hint_a, heq⟩
  obtain ⟨hint_v1, heq_v1⟩ := hint_int_fn M hπ1 hint1
  obtain ⟨hint_v2, heq_v2⟩ := hint_int_fn Mhat hπ2 hint2
  have hint_m1 : Integrable (fun a ↦ M.cost (s, a) + M.γ * ∫ s', v s' ∂(M.kernel (s, a))) (π s) :=
    (hπ1.integrable_cost s).add (hint_v1.const_mul M.γ)
  have hint_m2 :
      Integrable (fun a ↦ Mhat.cost (s, a) + Mhat.γ * ∫ s', v s' ∂(Mhat.kernel (s, a))) (π s) :=
    (hπ2.integrable_cost s).add (hint_v2.const_mul Mhat.γ)
  have hdiff_eq : bellmanOpReal M π v s - bellmanOpReal Mhat π v s = ∫ a, ξ a ∂(π s) := by
    have h1eq : bellmanOpReal M π v s =
        ∫ a, (M.cost (s, a) + M.γ * ∫ s', v s' ∂(M.kernel (s, a))) ∂(π s) := by
      rw [bellmanOpReal_def, policyCost_def, heq_v1,
        ← integral_const_mul M.γ (fun a ↦ ∫ s', v s' ∂(M.kernel (s, a))),
        ← integral_add (hπ1.integrable_cost s) (hint_v1.const_mul M.γ)]
    have h2eq : bellmanOpReal Mhat π v s =
        ∫ a, (Mhat.cost (s, a) + Mhat.γ * ∫ s', v s' ∂(Mhat.kernel (s, a))) ∂(π s) := by
      rw [bellmanOpReal_def, policyCost_def, heq_v2,
        ← integral_const_mul Mhat.γ (fun a ↦ ∫ s', v s' ∂(Mhat.kernel (s, a))),
        ← integral_add (hπ2.integrable_cost s) (hint_v2.const_mul Mhat.γ)]
    rw [h1eq, h2eq, ← integral_sub hint_m1 hint_m2]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only [ξ]
    rw [heq_ξ a]
    ring
  have hpi_abs : |bellmanOpReal M π v s - bellmanOpReal Mhat π v s| ≤ R.toReal * w s := by
    rw [hdiff_eq]
    calc |∫ a, ξ a ∂(π s)|
        ≤ ∫ a, |ξ a| ∂(π s) := abs_integral_le_integral_abs
      _ ≤ ∫ _, R.toReal * w s ∂(π s) :=
          integral_mono hint_ξ.abs (integrable_const _) (fun a ↦ hxi_real a)
      _ = R.toReal * w s := by simp [integral_const, probReal_univ]
  have hdiv : ENNReal.ofReal
      (|((bellmanOpSub M hw hπ1 ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
            WeightedSupFun S w) -
          (bellmanOpSub Mhat hw hπ2 ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
            WeightedSupFun S w)) s| / w s) ≤ R := by
    rw [WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpSub_apply]
    exact (ENNReal.ofReal_le_iff_le_toReal hR).mpr ((div_le_iff₀ hws).mpr hpi_abs)
  exact hdiv

/-- `Lemma 5`, part 1 (`eq:mismatch-reln`): under `AssmOpenloop`, the supremum of
`D^π v` over jointly `(κ, w)`-stable policies equals `D^{max} v`. -/
theorem iSup_bellmanMismatchPolicy_eq_bellmanMaxMismatch {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) {v : WeightedSupFun S w} (hv : Measurable v) :
    ⨆ (π : Kernel S A) (_ : IsMarkovKernel π) (hπ1 : IsPolicyStable M κ w π)
        (hπ2 : IsPolicyStable Mhat κ w π),
      ENNReal.ofReal (bellmanMismatchPolicy M Mhat hw hπ1 hπ2 v hv) =
      bellmanMaxMismatch M Mhat w v := by
  let _ := hDP.origDP
  refine le_antisymm ?_ ?_
  · refine iSup_le fun π ↦ iSup_le fun _ ↦ iSup_le fun hπ1 ↦ iSup_le fun hπ2 ↦ ?_
    exact ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch M Mhat hw hπ1 hπ2
      hopen.openLoop_orig hopen.openLoop_hat hv
  · rw [bellmanMaxMismatch_eq_iSup_openLoop hw hopen.openLoop_orig hopen.openLoop_hat hv]
    refine iSup_le fun a ↦ ?_
    exact le_iSup₂_of_le (openLoopPolicy a) (inferInstance : IsMarkovKernel (openLoopPolicy a))
      (le_iSup₂_of_le (hopen.openLoop_orig a) (hopen.openLoop_hat a) le_rfl)

/-- Helper for `Lemma 5`, part 2: `D^\star v ≤ D^{max} v` whenever `A` is
nonempty (or `S` is empty), every open-loop policy is stable in `M` and `Mhat`, and `v` is
bounded below. -/
theorem bellmanOptMismatchEReal_le_bellmanMaxMismatch_of_openLoop {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κhat w (openLoopPolicy a))
    (hA : S → Nonempty A) {v : WeightedSupFun S w} (hv : Measurable v) {b : ℝ}
    (hb : ∀ s', b ≤ v s') :
    bellmanOptMismatchEReal M Mhat w v ≤ bellmanMaxMismatch M Mhat w v := by
  rw [bellmanMaxMismatch_eq_iSup_openLoop hw h1 h2 hv, bellmanOptMismatchEReal_def]
  set R : ℝ≥0∞ := ⨆ a : A, ENNReal.ofReal (bellmanMismatchPolicy M Mhat hw (h1 a) (h2 a) v hv)
  by_cases hR : R = ⊤
  · rw [hR]; exact le_top
  refine iSup_le fun s ↦ ?_
  have ⟨a₀⟩ := hA s
  have hws : 0 < w s := zero_lt_one.trans_le (hw s)
  have hact1 : ∀ a : A, bellmanActionEReal M v s a =
      (bellmanOpReal M (openLoopPolicy a) v s : EReal) := fun a ↦ by
    have hint_a := integrable_of_measurable_weightedSupFun
      (by simpa only [policyNextKernel_openLoopPolicy] using (h1 a).integrable_weight s) hv
    rw [bellmanActionEReal_def, bellmanOpReal_def, policyCost_openLoopPolicy,
      policyNextKernel_openLoopPolicy, extIntegral_eq_coe_integral hint_a,
      ← EReal.coe_mul, ← EReal.coe_add]
  have hact2 : ∀ a : A, bellmanActionEReal Mhat v s a =
      (bellmanOpReal Mhat (openLoopPolicy a) v s : EReal) := fun a ↦ by
    have hint_a := integrable_of_measurable_weightedSupFun
      (by simpa only [policyNextKernel_openLoopPolicy] using (h2 a).integrable_weight s) hv
    rw [bellmanActionEReal_def, bellmanOpReal_def, policyCost_openLoopPolicy,
      policyNextKernel_openLoopPolicy, extIntegral_eq_coe_integral hint_a,
      ← EReal.coe_mul, ← EReal.coe_add]
  have h1_top : bellmanOptOpEReal M v s ≠ ⊤ := by
    have hle : bellmanOptOpEReal M v s ≤ bellmanActionEReal M v s a₀ := by
      rw [bellmanOptOpEReal_def]; exact iInf_le _ a₀
    rw [hact1 a₀] at hle
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  have h2_top : bellmanOptOpEReal Mhat v s ≠ ⊤ := by
    have hle : bellmanOptOpEReal Mhat v s ≤ bellmanActionEReal Mhat v s a₀ := by
      rw [bellmanOptOpEReal_def]; exact iInf_le _ a₀
    rw [hact2 a₀] at hle
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  have h1_bot : bellmanOptOpEReal M v s ≠ ⊥ := bellmanOptOpEReal_ne_bot_of_bddBelow M hb s
  have h2_bot : bellmanOptOpEReal Mhat v s ≠ ⊥ := bellmanOptOpEReal_ne_bot_of_bddBelow Mhat hb s
  have h5 : ¬ w s ≤ 0 := not_le.mpr hws
  simp only [h1_top, h1_bot, h2_top, h2_bot, h5, or_self, ↓reduceIte]
  have hxi_real : ∀ a : A,
      |bellmanOpReal M (openLoopPolicy a) v s - bellmanOpReal Mhat (openLoopPolicy a) v s| ≤
        R.toReal * w s := fun a ↦ by
    have hle_R : ENNReal.ofReal
        (|bellmanOpReal M (openLoopPolicy a) v s - bellmanOpReal Mhat (openLoopPolicy a) v s| /
          w s) ≤ R := by
      refine le_iSup_of_le a ?_
      rw [bellmanMismatchPolicy_def, ofReal_norm_eq_iSup_div hw]
      refine le_iSup_of_le s ?_
      simp [WeightedSupFun.coe_sub]
    exact (div_le_iff₀ hws).mp ((ENNReal.ofReal_le_iff_le_toReal hR).mp hle_R)
  have h1_coe : (bellmanOptOpReal M v s : EReal) = bellmanOptOpEReal M v s :=
    coe_bellmanOptOpReal_eq_of_ne_top M hb h1_top
  have h2_coe : (bellmanOptOpReal Mhat v s : EReal) = bellmanOptOpEReal Mhat v s :=
    coe_bellmanOptOpReal_eq_of_ne_top Mhat hb h2_top
  have hle1 : ∀ a : A, bellmanOptOpReal M v s ≤ bellmanOpReal M (openLoopPolicy a) v s := fun a ↦ by
    rw [← EReal.coe_le_coe_iff, h1_coe, ← hact1 a, bellmanOptOpEReal_def]
    exact iInf_le _ a
  have hle2 :
      ∀ a : A, bellmanOptOpReal Mhat v s ≤ bellmanOpReal Mhat (openLoopPolicy a) v s :=
    fun a ↦ by
    rw [← EReal.coe_le_coe_iff, h2_coe, ← hact2 a, bellmanOptOpEReal_def]
    exact iInf_le _ a
  have hdir1 : bellmanOptOpReal M v s - R.toReal * w s ≤ bellmanOptOpReal Mhat v s := by
    rw [← EReal.coe_le_coe_iff, h2_coe, bellmanOptOpEReal_def]
    refine le_iInf fun a ↦ ?_
    rw [hact2 a, EReal.coe_le_coe_iff]
    have ha := (abs_le.mp (hxi_real a)).2
    linarith [hle1 a]
  have hdir2 : bellmanOptOpReal Mhat v s - R.toReal * w s ≤ bellmanOptOpReal M v s := by
    rw [← EReal.coe_le_coe_iff, h1_coe, bellmanOptOpEReal_def]
    refine le_iInf fun a ↦ ?_
    rw [hact1 a, EReal.coe_le_coe_iff]
    have ha := (abs_le.mp (hxi_real a)).1
    linarith [hle2 a]
  have habs : |bellmanOptOpReal M v s - bellmanOptOpReal Mhat v s| ≤ R.toReal * w s :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hR).mpr ((div_le_iff₀ hws).mpr habs)

/-- `Lemma 5`, part 2 (`eq:mismatch-reln`): under `AssmDPSolvable` and
`AssmOpenloop`, `bellmanOptMismatchEReal M Mhat w v ≤ bellmanMaxMismatch M Mhat w v` for any
measurable `v : WeightedSupFun S w` bounded below by `b`. -/
theorem bellmanOptMismatchEReal_le_bellmanMaxMismatch {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) {v : WeightedSupFun S w} (hv : Measurable v)
    {b : ℝ} (hb : ∀ s', b ≤ v s') :
    bellmanOptMismatchEReal M Mhat w v ≤ bellmanMaxMismatch M Mhat w v := by
  have hA : S → Nonempty A := fun s ↦ by
    obtain ⟨π, hπ⟩ := hopen.greedy_hatOptVal_nonempty
    have : IsMarkovKernel π := (mem_greedySet_iff.mp hπ).1
    by_contra hno
    have hAe : IsEmpty A := not_nonempty_iff.mp hno
    have hu : (univ : Set A) = ∅ := univ_eq_empty_iff.mpr hAe
    have h1 : (π s) univ = 1 := measure_univ
    rw [hu, measure_empty] at h1
    exact zero_ne_one h1
  exact bellmanOptMismatchEReal_le_bellmanMaxMismatch_of_openLoop hw
    hopen.openLoop_orig hopen.openLoop_hat hA hv hb

private lemma nonempty_action_of_markovKernel {π : Kernel S A} [IsMarkovKernel π] (s : S) :
    Nonempty A := by
  by_contra hno
  have hAe : IsEmpty A := not_nonempty_iff.mp hno
  have hu : (univ : Set A) = ∅ := univ_eq_empty_iff.mpr hAe
  have h1 : (π s) univ = 1 := measure_univ
  rw [hu, measure_empty] at h1
  exact zero_ne_one h1

private lemma openLoop_eps_action {M : MDP S A} {w : S → ℝ} {κ : ℝ}
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    {v : WeightedSupFun S w} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s')
    (s : S) (htop : bellmanOptOpEReal M v s ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, bellmanOpReal M (openLoopPolicy a) v s < bellmanOptOpReal M v s + ε := by
  set r : ℝ := bellmanOptOpReal M v s
  have hbot : bellmanOptOpEReal M v s ≠ ⊥ := bellmanOptOpEReal_ne_bot_of_bddBelow M hb s
  have hcoe : (r : EReal) = bellmanOptOpEReal M v s := coe_bellmanOptOpReal_eq_of_ne_top M hb htop
  have hlt : bellmanOptOpEReal M v s < ((r + ε : ℝ) : EReal) := by
    rw [← hcoe, EReal.coe_lt_coe_iff]
    linarith
  rw [bellmanOptOpEReal_def] at hlt
  have hex : ∃ a : A, bellmanActionEReal M v s a < ((r + ε : ℝ) : EReal) := by
    by_contra hno
    push Not at hno
    exact (not_le_of_gt hlt) (le_iInf hno)
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  have hint : Integrable v (M.kernel (s, a)) := by
    simpa only [policyNextKernel_openLoopPolicy] using
      integrable_of_measurable_weightedSupFun ((h1 a).integrable_weight s) hv
  have hact : bellmanActionEReal M v s a = (bellmanOpReal M (openLoopPolicy a) v s : EReal) := by
    rw [bellmanActionEReal_def, bellmanOpReal_def, policyCost_openLoopPolicy,
      policyNextKernel_openLoopPolicy, extIntegral_eq_coe_integral hint,
      ← EReal.coe_mul, ← EReal.coe_add]
  rw [hact, EReal.coe_lt_coe_iff] at ha
  exact ha

/-- Direct `ε`-greedy open-loop bound on `‖V^\star - \hat V^\star‖_w` in terms of
`bellmanMaxMismatch M Mhat w \hat V^\star` without assuming `Measurable w`. -/
theorem norm_optVal_sub_hatOptVal_le_maxMismatch_hat_of_openLoop {M Mhat : MDP S A}
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP)
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κ w (openLoopPolicy a))
    (hfin : bellmanMaxMismatch M Mhat w hDP.hatOptVal ≠ ⊤) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal := by
  obtain ⟨πstar, hπstar_gr, hπstar_st_mem⟩ := hStab.orig_nonempty
  obtain ⟨hπstar_mk, hπstar_st⟩ := mem_policyStableSet_iff.mp hπstar_st_mem
  obtain ⟨πhatstar, ⟨hπhat_gr, _⟩, hπhat_st_mem⟩ := hStab.hat_nonempty
  obtain ⟨hπhat_mk, hπhat_st⟩ := mem_policyStableSet_iff.mp hπhat_st_mem
  have hA : S → Nonempty A := fun s ↦ nonempty_action_of_markovKernel (π := πhatstar) s
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVstar_mem := hDP.origOptVal_mem
  have hVhat_mem := hDP.hatOptVal_mem
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hVstar_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hVhat_mem).1
  have hVhat_lb : ∀ s', Mhat.cMinDiv ≤ Vhat s' := (mem_valueSet_iff.mp hVhat_mem).2
  have hm_le := bellmanOptMismatchEReal_le_bellmanMaxMismatch_of_openLoop hw h1 h2 hA
    hVhat_m hVhat_lb
  have hm_fin : bellmanOptMismatchEReal M Mhat w Vhat ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hm_le
  set d : ℝ := (bellmanMaxMismatch M Mhat w Vhat).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hm_real : (bellmanOptMismatchEReal M Mhat w Vhat).toReal ≤ d :=
    ENNReal.toReal_mono hfin hm_le
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le
  have hbound : ‖Vstar - Vhat‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπstar_st.γ_mul_κ_lt_one hd_nn fun ε hε s ↦ ?_
    have hVstar_eq : Vstar s = bellmanOptOpReal M Vstar s := by
      change hDP.origOptVal s = bellmanOptOpReal M hDP.origOptVal s
      rw [hDP.origOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.origDP s).symm
    have hVhat_eq : Vhat s = bellmanOptOpReal Mhat Vhat s := by
      change hDP.hatOptVal s = bellmanOptOpReal Mhat hDP.hatOptVal s
      rw [hDP.hatOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.hatDP s).symm
    have hopt_nt : bellmanOptOpEReal M Vhat s ≠ ⊤ := by
      have hle_s := le_iSup (fun s' ↦
        if bellmanOptOpEReal M Vhat s' = ⊤ ∨ bellmanOptOpEReal M Vhat s' = ⊥ ∨
            bellmanOptOpEReal Mhat Vhat s' = ⊤ ∨ bellmanOptOpEReal Mhat Vhat s' = ⊥ ∨ w s' ≤ 0
        then ⊤
        else ENNReal.ofReal (|bellmanOptOpReal M Vhat s' - bellmanOptOpReal Mhat Vhat s'| / w s'))
        s
      rw [← bellmanOptMismatchEReal_def] at hle_s
      intro htop
      simp only [htop, true_or, ↓reduceIte] at hle_s
      exact hm_fin (top_unique hle_s)
    obtain ⟨a, ha⟩ := openLoop_eps_action h1 hVhat_m hVhat_lb s hopt_nt hε
    have ha_le_opt : Vstar s ≤ bellmanOpReal M (openLoopPolicy a) Vstar s := by
      rw [hVstar_eq]
      exact bellmanOptOpReal_le_bellmanOpReal M (openLoopPolicy a) hVstar_m
        (mem_valueSet_iff.mp hVstar_mem).2 ((h1 a).integrable_cost s)
        (integrable_of_measurable_weightedSupFun ((h1 a).integrable_weight s) hVstar_m)
    have hopt_le_π : bellmanOptOpReal M Vhat s ≤ bellmanOpReal M πstar Vhat s :=
      bellmanOptOpReal_le_bellmanOpReal M πstar hVhat_m hVhat_lb (hπstar_st.integrable_cost s)
        (integrable_of_measurable_weightedSupFun (hπstar_st.integrable_weight s) hVhat_m)
    have hπ_eq : Vstar s = bellmanOpReal M πstar Vstar s := by
      have hint := integrable_of_measurable_weightedSupFun (hπstar_st.integrable_weight s) hVstar_m
      have hg := (mem_greedySet_iff.mp hπstar_gr).2 s
      rw [bellmanOpEReal_eq_coe_real M πstar (hπstar_st.integrable_cost s) hint] at hg
      rw [hVstar_eq, bellmanOptOpReal_def, ← hg, EReal.toReal_coe]
    have hcontr_a :
        |bellmanOpReal M (openLoopPolicy a) Vstar s - bellmanOpReal M (openLoopPolicy a) Vhat s| ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s :=
      abs_bellmanOpReal_sub_le M hw (h1 a) hVstar_m hVhat_m s
    have hcontr_π : |bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      have : IsPosWeight w := isPosWeight_of_one_le hw
      simpa only [norm_sub_rev Vhat Vstar] using
        abs_bellmanOpReal_sub_le M hw hπstar_st hVhat_m hVstar_m s
    have hmis0 := abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul M Mhat hw hm_fin s
    have hmis : |bellmanOptOpReal M Vhat s - bellmanOptOpReal Mhat Vhat s| ≤ d * w s :=
      hmis0.trans (mul_le_mul_of_nonneg_right hm_real (zero_le_one.trans (hw s)))
    have hpos_dir : Vstar s - Vhat s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : Vstar s - bellmanOptOpReal M Vhat s ≤
          bellmanOpReal M (openLoopPolicy a) Vstar s -
            bellmanOpReal M (openLoopPolicy a) Vhat s + ε := by linarith
      have h2' : bellmanOpReal M (openLoopPolicy a) Vstar s -
          bellmanOpReal M (openLoopPolicy a) Vhat s ≤ M.γ * κ * ‖Vstar - Vhat‖ * w s :=
        (le_abs_self _).trans hcontr_a
      have h3' : bellmanOptOpReal M Vhat s - Vhat s ≤ d * w s := by
        rw [hVhat_eq]; exact (le_abs_self _).trans hmis
      linarith
    have hneg_dir : Vhat s - Vstar s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : bellmanOptOpReal M Vhat s - Vstar s ≤
          bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s := by linarith
      have h2' : bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_π
      have h3' : Vhat s - bellmanOptOpReal M Vhat s ≤ d * w s := by
        rw [hVhat_eq]; exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hmis)
      linarith
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- Direct `ε`-greedy open-loop bound on `‖V^\star - \hat V^\star‖_w` in terms of
`bellmanMaxMismatch M Mhat w V^\star` without assuming `Measurable w`. -/
theorem norm_optVal_sub_hatOptVal_le_maxMismatch_orig_of_openLoop {M Mhat : MDP S A}
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP)
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κ w (openLoopPolicy a))
    (hfin : bellmanMaxMismatch M Mhat w hDP.origOptVal ≠ ⊤) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
  obtain ⟨πstar, hπstar_gr, hπstar_st_mem⟩ := hStab.orig_nonempty
  obtain ⟨hπstar_mk, hπstar_st⟩ := mem_policyStableSet_iff.mp hπstar_st_mem
  obtain ⟨πhatstar, ⟨hπhat_gr, _⟩, hπhat_st_mem⟩ := hStab.hat_nonempty
  obtain ⟨hπhat_mk, hπhat_st⟩ := mem_policyStableSet_iff.mp hπhat_st_mem
  have hA : S → Nonempty A := fun s ↦ nonempty_action_of_markovKernel (π := πstar) s
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVstar_mem := hDP.origOptVal_mem
  have hVhat_mem := hDP.hatOptVal_mem
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hVstar_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hVhat_mem).1
  have hVstar_lb : ∀ s', M.cMinDiv ≤ Vstar s' := (mem_valueSet_iff.mp hVstar_mem).2
  have hm_le := bellmanOptMismatchEReal_le_bellmanMaxMismatch_of_openLoop hw h1 h2 hA
    hVstar_m hVstar_lb
  have hm_fin : bellmanOptMismatchEReal M Mhat w Vstar ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hm_le
  set d : ℝ := (bellmanMaxMismatch M Mhat w Vstar).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hm_real : (bellmanOptMismatchEReal M Mhat w Vstar).toReal ≤ d :=
    ENNReal.toReal_mono hfin hm_le
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le
  have hbound : ‖Vstar - Vhat‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπstar_st.γ_mul_κ_lt_one hd_nn fun ε hε s ↦ ?_
    have hVstar_eq : Vstar s = bellmanOptOpReal M Vstar s := by
      change hDP.origOptVal s = bellmanOptOpReal M hDP.origOptVal s
      rw [hDP.origOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.origDP s).symm
    have hVhat_eq : Vhat s = bellmanOptOpReal Mhat Vhat s := by
      change hDP.hatOptVal s = bellmanOptOpReal Mhat hDP.hatOptVal s
      rw [hDP.hatOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.hatDP s).symm
    have hopt_nt : bellmanOptOpEReal Mhat Vstar s ≠ ⊤ := by
      have hle_s := le_iSup (fun s' ↦
        if bellmanOptOpEReal M Vstar s' = ⊤ ∨ bellmanOptOpEReal M Vstar s' = ⊥ ∨
            bellmanOptOpEReal Mhat Vstar s' = ⊤ ∨ bellmanOptOpEReal Mhat Vstar s' = ⊥ ∨ w s' ≤ 0
        then ⊤
        else ENNReal.ofReal
          (|bellmanOptOpReal M Vstar s' - bellmanOptOpReal Mhat Vstar s'| / w s'))
        s
      rw [← bellmanOptMismatchEReal_def] at hle_s
      intro htop
      simp only [htop, true_or, or_true, ↓reduceIte] at hle_s
      exact hm_fin (top_unique hle_s)
    obtain ⟨a, ha⟩ := openLoop_eps_action h2 hVstar_m hVstar_lb s hopt_nt hε
    have ha_le_opt : Vhat s ≤ bellmanOpReal Mhat (openLoopPolicy a) Vhat s := by
      rw [hVhat_eq]
      exact bellmanOptOpReal_le_bellmanOpReal Mhat (openLoopPolicy a) hVhat_m
        (mem_valueSet_iff.mp hVhat_mem).2 ((h2 a).integrable_cost s)
        (integrable_of_measurable_weightedSupFun ((h2 a).integrable_weight s) hVhat_m)
    have hopt_le_πhat :
        bellmanOptOpReal Mhat Vstar s ≤ bellmanOpReal Mhat πhatstar Vstar s :=
      bellmanOptOpReal_le_bellmanOpReal Mhat πhatstar hVstar_m hVstar_lb
        (hπhat_st.integrable_cost s)
        (integrable_of_measurable_weightedSupFun (hπhat_st.integrable_weight s) hVstar_m)
    have hπhat_eq : Vhat s = bellmanOpReal Mhat πhatstar Vhat s := by
      have hint := integrable_of_measurable_weightedSupFun (hπhat_st.integrable_weight s) hVhat_m
      have hg := (mem_greedySet_iff.mp hπhat_gr).2 s
      rw [bellmanOpEReal_eq_coe_real Mhat πhatstar (hπhat_st.integrable_cost s) hint] at hg
      rw [hVhat_eq, bellmanOptOpReal_def, ← hg, EReal.toReal_coe]
    have hcontr_πhat : |bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      simpa only [hDP.γ_eq] using abs_bellmanOpReal_sub_le Mhat hw hπhat_st hVstar_m hVhat_m s
    have hcontr_a :
        |bellmanOpReal Mhat (openLoopPolicy a) Vhat s -
            bellmanOpReal Mhat (openLoopPolicy a) Vstar s| ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      have : IsPosWeight w := isPosWeight_of_one_le hw
      simpa only [hDP.γ_eq, norm_sub_rev Vhat Vstar] using
        abs_bellmanOpReal_sub_le Mhat hw (h2 a) hVhat_m hVstar_m s
    have hmis0 := abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul M Mhat hw hm_fin s
    have hmis : |bellmanOptOpReal M Vstar s - bellmanOptOpReal Mhat Vstar s| ≤ d * w s :=
      hmis0.trans (mul_le_mul_of_nonneg_right hm_real (zero_le_one.trans (hw s)))
    have hpos_dir : Vstar s - Vhat s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : Vstar s - bellmanOptOpReal Mhat Vstar s ≤ d * w s := by
        rw [hVstar_eq]; exact (le_abs_self _).trans hmis
      have h2' : bellmanOptOpReal Mhat Vstar s - Vhat s ≤
          bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s := by linarith
      have h3' : bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_πhat
      linarith
    have hneg_dir : Vhat s - Vstar s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : Vhat s - bellmanOptOpReal Mhat Vstar s ≤
          bellmanOpReal Mhat (openLoopPolicy a) Vhat s -
            bellmanOpReal Mhat (openLoopPolicy a) Vstar s + ε := by linarith
      have h2' : bellmanOpReal Mhat (openLoopPolicy a) Vhat s -
          bellmanOpReal Mhat (openLoopPolicy a) Vstar s ≤ M.γ * κ * ‖Vstar - Vhat‖ * w s :=
        (le_abs_self _).trans hcontr_a
      have h3' : bellmanOptOpReal Mhat Vstar s - Vstar s ≤ d * w s := by
        rw [hVstar_eq]; exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hmis)
      linarith
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- `Theorem 2`, part 1 (in `ℝ≥0∞`, valid even if `D^{max} \hat V^\star`
is infinite): under `AssmDPSolvable`, `AssmStability`, and `AssmOpenloop`,
`‖V^{\hat π^\star} - V^\star‖_w ≤ (2 / (1 - γ κ)) D^{max} \hat V^\star`. -/
theorem thm_openloop_bound_hat {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (1 - M.γ * κ)) * bellmanMaxMismatch M Mhat w hDP.hatOptVal := by
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have h2_pos : 0 < 2 / (1 - M.γ * κ) := div_pos two_pos h1γ_pos
  set c : ℝ := 1 / (1 - M.γ * κ)
  have hc_pos : 0 < c := div_pos zero_lt_one h1γ_pos
  by_cases hmax : bellmanMaxMismatch M Mhat w hDP.hatOptVal = ⊤
  · rw [hmax, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h2_pos).ne']
    exact le_top
  · have : IsPosWeight w := isPosWeight_of_one_le hw
    have hVhat_m : Measurable hDP.hatOptVal := (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
    have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP.hatDP) := by
      simpa only [← hDP.hatOptVal_def] using hπhat_gr
    have hVhat_eq : policyValueFun Mhat hw hπhat_stH = hDP.hatOptVal := by
      rw [hDP.hatOptVal_def]
      exact policyValueFun_eq_optValueFun_of_greedy hw hDP.hatDP hπhat_gr' hπhat_stH
    have hpol := norm_policyValueFun_sub_le_right M Mhat hw hπhat_stM hπhat_stH
    have hpol_pair : bellmanMismatchPair M Mhat hw hπhat_stM hπhat_stH
        (policyValueFun Mhat hw hπhat_stH) (measurable_policyValueFun Mhat hw hπhat_stH) =
        bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal hVhat_m := by
      have hcongr : ∀ {v₁ v₂ : WeightedSupFun S w} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂),
          v₁ = v₂ → bellmanMismatchPair M Mhat hw hπhat_stM hπhat_stH v₁ hv₁ =
            bellmanMismatchPair M Mhat hw hπhat_stM hπhat_stH v₂ hv₂ := by
        rintro v₁ v₂ hv₁ hv₂ rfl; rfl
      rw [hcongr _ hVhat_m hVhat_eq, ← bellmanMismatchPolicy_eq_pair]
    have hpol_max := ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch M Mhat hw hπhat_stM
      hπhat_stH hopen.openLoop_orig hopen.openLoop_hat hVhat_m
    have hpol_r : bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal hVhat_m ≤
        (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hmax).mp hpol_max
    have hpol_le : ‖policyValueFun M hw hπhat_stM - hDP.hatOptVal‖ ≤
        c * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal := by
      rw [hpol_pair] at hpol
      have hpol' : ‖policyValueFun M hw hπhat_stM - hDP.hatOptVal‖ ≤
          c * bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal hVhat_m := by
        simpa only [hVhat_eq] using hpol
      exact hpol'.trans (mul_le_mul_of_nonneg_left hpol_r hc_pos.le)
    have hval := norm_optVal_sub_hatOptVal_le_maxMismatch_hat_of_openLoop hw hDP hStab
      hopen.openLoop_orig hopen.openLoop_hat hmax
    have htri : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
        ‖policyValueFun M hw hπhat_stM - hDP.hatOptVal‖ + ‖hDP.origOptVal - hDP.hatOptVal‖ := by
      rw [norm_sub_rev hDP.origOptVal hDP.hatOptVal]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsum : c * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal +
        c * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal =
        (2 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal := by
      dsimp only [c]; ring
    have hreal : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
        (2 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal := by
      linarith
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmax),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h2_pos.le]
    exact hreal

/-- `Theorem 2`, part 1 in `ℝ` when `bellmanMaxMismatch ≠ ⊤`. -/
theorem thm_openloop_bound_hat_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hfin : bellmanMaxMismatch M Mhat w hDP.hatOptVal ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal := by
  have h := thm_openloop_bound_hat hw hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have h2_nn : 0 ≤ 2 / (1 - M.γ * κ) := div_nonneg zero_le_two h1γ_pos.le
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h2_nn] at h
  exact h

/-- `Theorem 2`, part 2 (in `ℝ≥0∞`, valid even if `D^{max} V^\star` is
infinite): under `AssmDPSolvable`, `AssmStability`, and `AssmOpenloop`,
`‖V^{\hat π^\star} - V^\star‖_w ≤ (2 / (1 - γ κ)^2) D^{max} V^\star`. -/
theorem thm_openloop_bound_orig {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (1 - M.γ * κ) ^ 2) * bellmanMaxMismatch M Mhat w hDP.origOptVal := by
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have h1γ_ne : 1 - M.γ * κ ≠ 0 := h1γ_pos.ne'
  have hc1_nn : 0 ≤ 1 / (1 - M.γ * κ) := (div_pos zero_lt_one h1γ_pos).le
  have hmul_c : 0 ≤ (1 + M.γ * κ) / (1 - M.γ * κ) :=
    div_nonneg (by linarith [mul_nonneg M.γ_nonneg hπhat_stM.κ_pos.le]) h1γ_pos.le
  have h2sq_pos : 0 < 2 / (1 - M.γ * κ) ^ 2 := div_pos two_pos (sq_pos_of_pos h1γ_pos)
  by_cases hmax : bellmanMaxMismatch M Mhat w hDP.origOptVal = ⊤
  · rw [hmax, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h2sq_pos).ne']
    exact le_top
  · have : IsPosWeight w := isPosWeight_of_one_le hw
    have hV_m : Measurable hDP.origOptVal := (mem_valueSet_iff.mp hDP.origOptVal_mem).1
    have h1 := norm_policySub_optVal_le_add_norm_optVal_sub hw hDP hπhat_gr hπhat_stM hπhat_stH
    have h2 := norm_optVal_sub_hatOptVal_le_maxMismatch_orig_of_openLoop hw hDP hStab
      hopen.openLoop_orig hopen.openLoop_hat hmax
    rw [norm_sub_rev hDP.origOptVal hDP.hatOptVal] at h2
    have hpol := ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch M Mhat hw hπhat_stM hπhat_stH
      hopen.openLoop_orig hopen.openLoop_hat hV_m
    have hpol_r : bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal hV_m ≤
        (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hmax).mp hpol
    have hmul2 : (1 + M.γ * κ) / (1 - M.γ * κ) * ‖hDP.hatOptVal - hDP.origOptVal‖ ≤
        ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
          (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
      have ha := mul_le_mul_of_nonneg_left h2 hmul_c
      have halg : (1 + M.γ * κ) / (1 - M.γ * κ) *
            (1 / (1 - M.γ * κ) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal) =
          ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
            (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
        field_simp [h1γ_ne]
      rwa [halg] at ha
    have halg1 : 1 / (1 - M.γ * κ) *
          (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal hV_m +
            (1 + M.γ * κ) * ‖hDP.hatOptVal - hDP.origOptVal‖) =
        1 / (1 - M.γ * κ) *
            bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.origOptVal hV_m +
          (1 + M.γ * κ) / (1 - M.γ * κ) * ‖hDP.hatOptVal - hDP.origOptVal‖ := by ring
    have ha1 := mul_le_mul_of_nonneg_left hpol_r hc1_nn
    have halg2 : 1 / (1 - M.γ * κ) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal +
        ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
          (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal =
        (2 / (1 - M.γ * κ) ^ 2) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
      field_simp [h1γ_ne]; ring
    have hreal : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
        (2 / (1 - M.γ * κ) ^ 2) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
      linarith
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmax),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_two (sq_nonneg _))]
    exact hreal

/-- `Theorem 2`, part 2 in `ℝ` when `bellmanMaxMismatch ≠ ⊤`. -/
theorem thm_openloop_bound_orig_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hfin : bellmanMaxMismatch M Mhat w hDP.origOptVal ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (1 - M.γ * κ) ^ 2) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
  have h := thm_openloop_bound_orig hw hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_two (sq_nonneg _))] at h
  exact h

end OpenLoopBounds

end Papers.arxiv_2402_08813

end
