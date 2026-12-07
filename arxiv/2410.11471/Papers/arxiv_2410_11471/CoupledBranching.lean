module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PureJumpProcess.LyapunovMoment
public import PaperLib.Probability.PureJumpProcess.SplitCoupling
public import PaperLib.Probability.PureJumpProcess.StoppedChain
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2410_11471.MomentBounds

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Unbounded Two-Way Split Coupling for Stochastic Reaction Networks

Two-way split-coupled path measure `ReactionNetwork.srnSplitCouplingLaw` for unbounded state
spaces, additive product Lyapunov bounds (`pairPopLyapunov`), almost-sure non-explosion, diagonal
coalescence (`ae_srnSplitCoupling_diag_eq`), marginal consistency (`integral_srnSplitCoupling_fst`,
`integral_srnSplitCoupling_snd`, `integral_srnSplitCoupling_sub`,
`integral_srnSplitCoupling_sub_stoich`), and uniform exponential difference moment bounds
(`abs_integral_srnSplitCoupling_sub_le`) for `arXiv:2410.11471v1`
(`main.tex`, Section 3.1.2) under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Unbounded Two-Way Split Coupling for `ReactionNetwork` -/

section SplitCouplingSRN

variable {N M d : ℕ}

/-- Two-way split coupling path measure for a `ReactionNetwork` starting from `(x₁, x₂)` at
parameter `θ`. -/
def ReactionNetwork.srnSplitCouplingLaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₁ x₂ : Fin N → ℕ) : Measure (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) :=
  splitCouplingLaw net.srnJumpMap net.srnJumpMap (net.srnRate θ) (net.srnRate θ) x₁ x₂

theorem srnSplitCouplingLaw_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₁ x₂ : Fin N → ℕ) :
    net.srnSplitCouplingLaw θ x₁ x₂ =
      splitCouplingLaw net.srnJumpMap net.srnJumpMap (net.srnRate θ) (net.srnRate θ) x₁ x₂ :=
  by rfl

instance instIsProbabilityMeasureSrnSplitCouplingLaw (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    IsProbabilityMeasure (net.srnSplitCouplingLaw θ x₁ x₂) := by
  rw [srnSplitCouplingLaw_def]
  infer_instance

/-- Additive polynomial Lyapunov function `V_m(p₁, p₂) = V_m(p₁) + V_m(p₂)` on product state
space. -/
def pairPopLyapunov {N : ℕ} (m : ℕ) (p : (Fin N → ℕ) × (Fin N → ℕ)) : ℝ :=
  popLyapunov m p.1 + popLyapunov m p.2

theorem pairPopLyapunov_def {N : ℕ} (m : ℕ) :
    pairPopLyapunov (N := N) m = fun p ↦ popLyapunov m p.1 + popLyapunov m p.2 := by
  rfl

@[simp, grind =]
theorem pairPopLyapunov_apply {N : ℕ} (m : ℕ) (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    pairPopLyapunov m p = popLyapunov m p.1 + popLyapunov m p.2 := by
  rfl

theorem pairPopLyapunov_ge_two {N : ℕ} (m : ℕ) (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    2 ≤ pairPopLyapunov m p := by
  rw [pairPopLyapunov_apply]
  linarith [popLyapunov_ge_one m p.1, popLyapunov_ge_one m p.2]

theorem pairPopLyapunov_nonneg {N : ℕ} (m : ℕ) (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    0 ≤ pairPopLyapunov m p := by
  linarith [pairPopLyapunov_ge_two m p]

theorem pairPopLyapunov_mono_degree {N : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    pairPopLyapunov m₁ p ≤ pairPopLyapunov m₂ p :=
  add_le_add (popLyapunov_mono_degree h p.1) (popLyapunov_mono_degree h p.2)

theorem finite_sublevel_pairPopLyapunov {N m : ℕ} (hm : 1 ≤ m) (B : ℝ) :
    {p : (Fin N → ℕ) × (Fin N → ℕ) | pairPopLyapunov m p ≤ B}.Finite := by
  refine ((finite_sublevel_popLyapunov (N := N) hm B).prod
    (finite_sublevel_popLyapunov (N := N) hm B)).subset fun p hp ↦ ?_
  refine ⟨?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq] at hp ⊢
  · linarith [popLyapunov_nonneg m p.2, pairPopLyapunov_apply m p]
  · linarith [popLyapunov_nonneg m p.1, pairPopLyapunov_apply m p]

private lemma jumpOp_add {E ι : Type*} [Fintype ι] (Δ : ι → E → E) (Φ : ι → E → ℝ)
    (f₁ f₂ : E → ℝ) (x : E) :
    jumpOp Δ Φ (fun y ↦ f₁ y + f₂ y) x = jumpOp Δ Φ f₁ x + jumpOp Δ Φ f₂ x := by
  simp only [jumpOp_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem splitCouplingRate_srnRate_nonneg {net : ReactionNetwork N M d} {ξ : Fin d → ℝ}
    (hnn : ∀ k x, 0 ≤ net.propensity k x ξ) (c : Fin M × Fin 3)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    0 ≤ splitCouplingRate (net.srnRate ξ) (net.srnRate ξ) c p :=
  splitCouplingRate_nonneg (by rw [ReactionNetwork.srnRate_apply]; exact hnn c.1 p.1)
    (by rw [ReactionNetwork.srnRate_apply]; exact hnn c.1 p.2)

theorem jumpOp_srnSplitCoupling_pairPopLyapunov_le {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ ξ ∈ U, ∀ p : (Fin N → ℕ) × (Fin N → ℕ),
      jumpOp (splitCouplingJumpMap net.srnJumpMap net.srnJumpMap)
        (splitCouplingRate (net.srnRate ξ) (net.srnRate ξ)) (pairPopLyapunov m) p ≤
          c * pairPopLyapunov m p := by
  obtain ⟨c, hc, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn m
  simp_rw [ReactionNetwork.srnGenerator_def] at hdrift
  refine ⟨c, hc, fun ξ hξ p ↦ ?_⟩
  rw [pairPopLyapunov_def, jumpOp_add, jumpOp_splitCoupling_fst, jumpOp_splitCoupling_snd]
  dsimp only
  linarith [hdrift ξ hξ p.1, hdrift ξ hξ p.2]

theorem ae_jumpCountAt_lt_top_srnSplitCoupling {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) (x₁ x₂ : Fin N → ℕ) :
    ∀ᵐ ω ∂net.srnSplitCouplingLaw ξ x₁ x₂, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ := by
  obtain ⟨hnn, _, _⟩ := (ReactionNetwork.satisfiesPropensityDynkinOn_def net U).mp hdyn
  obtain ⟨_, _, hdrift⟩ := jumpOp_srnSplitCoupling_pairPopLyapunov_le hdyn 1
  rw [srnSplitCouplingLaw_def, splitCouplingLaw_def]
  exact ae_jumpCountAt_lt_top_of_lyapunov _ (splitCouplingRate_srnRate_nonneg
    fun k x ↦ hnn k x ξ hξ) (pairPopLyapunov_nonneg 1)
    (finite_sublevel_pairPopLyapunov le_rfl) (hdrift ξ hξ) (x₁, x₂)

theorem integrable_pairPopLyapunov_srnSplitCoupling {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) (m : ℕ) (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ) :
    Integrable (fun ω ↦ pairPopLyapunov m (jumpProcess ω t))
      (net.srnSplitCouplingLaw ξ x₁ x₂) := by
  obtain ⟨hnn, _, _⟩ := (ReactionNetwork.satisfiesPropensityDynkinOn_def net U).mp hdyn
  obtain ⟨_, _, hdrift⟩ := jumpOp_srnSplitCoupling_pairPopLyapunov_le hdyn (max m 1)
  have hint := integrable_lyapunov_jumpProcess
    (splitCouplingJumpMap net.srnJumpMap net.srnJumpMap)
    (splitCouplingRate_srnRate_nonneg fun k x ↦ hnn k x ξ hξ) (pairPopLyapunov_nonneg _)
    (finite_sublevel_pairPopLyapunov (le_max_right m 1)) (hdrift ξ hξ) t (x₁, x₂)
  rw [srnSplitCouplingLaw_def, splitCouplingLaw_def]
  exact hint.mono' (Measurable.aestronglyMeasurable
    ((measurable_of_countable (f := fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ pairPopLyapunov m p)).comp
      (measurable_jumpProcess t)))
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pairPopLyapunov_nonneg m _)]
      exact pairPopLyapunov_mono_degree (le_max_left m 1) _)

theorem integral_pairPopLyapunov_srnSplitCoupling_le {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ ξ ∈ U, ∀ (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ),
      ∫ ω, pairPopLyapunov m (jumpProcess ω t) ∂net.srnSplitCouplingLaw ξ x₁ x₂ ≤
        Real.exp (c * (t : ℝ)) * pairPopLyapunov m (x₁, x₂) := by
  obtain ⟨hnn, _, _⟩ := (ReactionNetwork.satisfiesPropensityDynkinOn_def net U).mp hdyn
  obtain ⟨c, hc, hdrift⟩ := jumpOp_srnSplitCoupling_pairPopLyapunov_le hdyn (max m 1)
  refine ⟨c, hc, fun ξ hξ t x₁ x₂ ↦ ?_⟩
  rw [srnSplitCouplingLaw_def, splitCouplingLaw_def]
  have h1 := integral_jumpProcess_le_of_lyapunov
    (splitCouplingJumpMap net.srnJumpMap net.srnJumpMap)
    (splitCouplingRate_srnRate_nonneg fun k x ↦ hnn k x ξ hξ) (pairPopLyapunov_nonneg _)
    (finite_sublevel_pairPopLyapunov (le_max_right m 1)) hc (hdrift ξ hξ) t (x₁, x₂)
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : (fun ω : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ ↦
        pairPopLyapunov 0 (jumpProcess ω t)) = fun _ ↦ (2 : ℝ) := by
      ext ω; simp [pairPopLyapunov_apply]; norm_num
    rw [hzero, integral_const, smul_eq_mul]
    have hprob : ((jumpChainLaw (splitCouplingJumpMap net.srnJumpMap net.srnJumpMap)
        (splitCouplingRate (net.srnRate ξ) (net.srnRate ξ)) (x₁, x₂)).real Set.univ) = 1 :=
      by simp
    rw [hprob, one_mul, pairPopLyapunov_apply, popLyapunov_zero, popLyapunov_zero]
    linarith [Real.one_le_exp (mul_nonneg hc t.coe_nonneg)]
  · have hmax : max m 1 = m := max_eq_left (Nat.one_le_iff_ne_zero.mpr hm0)
    rwa [hmax] at h1

private lemma integrable_srnSplitCoupling_coord_of_polyGrowth {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (fstSide : Bool)
    (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ) :
    Integrable (fun ω ↦ if fstSide then f (jumpProcess ω t).1 else f (jumpProcess ω t).2)
      (net.srnSplitCouplingLaw ξ x₁ x₂) := by
  obtain ⟨K, hK0, m, hK⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  refine ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hξ m t x₁ x₂).const_mul K).mono'
    (Measurable.aestronglyMeasurable
      ((measurable_of_countable (f := fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦
        if fstSide then f p.1 else f p.2)).comp (measurable_jumpProcess t)))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  cases fstSide
  · exact (hK _).trans (mul_le_mul_of_nonneg_left (by
      linarith [popLyapunov_nonneg m (jumpProcess ω t).1,
        pairPopLyapunov_apply m (jumpProcess ω t)]) hK0)
  · exact (hK _).trans (mul_le_mul_of_nonneg_left (by
      linarith [popLyapunov_nonneg m (jumpProcess ω t).2,
        pairPopLyapunov_apply m (jumpProcess ω t)]) hK0)

theorem integrable_srnSplitCoupling_fst_of_polyGrowth {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (t : ℝ≥0)
    (x₁ x₂ : Fin N → ℕ) :
    Integrable (fun ω ↦ f (jumpProcess ω t).1) (net.srnSplitCouplingLaw ξ x₁ x₂) := by
  simpa using integrable_srnSplitCoupling_coord_of_polyGrowth hdyn hξ hf true t x₁ x₂

theorem integrable_srnSplitCoupling_snd_of_polyGrowth {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (t : ℝ≥0)
    (x₁ x₂ : Fin N → ℕ) :
    Integrable (fun ω ↦ f (jumpProcess ω t).2) (net.srnSplitCouplingLaw ξ x₁ x₂) := by
  simpa using integrable_srnSplitCoupling_coord_of_polyGrowth hdyn hξ hf false t x₁ x₂

theorem ae_srnSplitCoupling_diag_eq (net : ReactionNetwork N M d) {ξ : Fin d → ℝ}
    (hnn : ∀ k x, 0 ≤ net.propensity k x ξ) (x : Fin N → ℕ) :
    ∀ᵐ ω ∂net.srnSplitCouplingLaw ξ x x, ∀ t : ℝ≥0, (jumpProcess ω t).1 = (jumpProcess ω t).2 := by
  rw [srnSplitCouplingLaw_def]
  exact ae_splitCouplingLaw_diag_jumpProcess_eq net.srnJumpMap
    (fun k y ↦ by rw [ReactionNetwork.srnRate_apply]; exact hnn k y) x

private def liftPairPath (net : ReactionNetwork N M d) (B : ℝ)
    (ω : ℕ → (↥(net.stoppedDomainPlus B) × ↥(net.stoppedDomainPlus B)) × ℝ≥0∞) :
    ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ :=
  fun n ↦ (((ω n).1.1.1, (ω n).1.2.1), (ω n).2)

private lemma measurable_liftPairPath (net : ReactionNetwork N M d) (B : ℝ) :
    Measurable (liftPairPath net B) :=
  measurable_pi_iff.mpr fun n ↦
    ((measurable_subtype_coe.comp (measurable_fst.comp (measurable_fst.comp
      (measurable_pi_apply n)))).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp (measurable_fst.comp
        (measurable_pi_apply n))))).prodMk
      (measurable_snd.comp (measurable_pi_apply n))

private lemma map_liftPairPath_splitCouplingLaw (net : ReactionNetwork N M d) (B : ℝ)
    {ξ : Fin d → ℝ} (hnn : ∀ k x, 0 ≤ net.propensity k x ξ) {x₁ x₂ : Fin N → ℕ}
    (hx₁ : x₁ ∈ net.stoppedDomainPlus B) (hx₂ : x₂ ∈ net.stoppedDomainPlus B) :
    (splitCouplingLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnJumpMapSub B)
        (net.stoppedSrnRateSub B ξ) (net.stoppedSrnRateSub B ξ)
        ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).map (liftPairPath net B) =
      splitCouplingLaw (stoppedJumpMap (stoppedDomain B) net.srnJumpMap)
        (stoppedJumpMap (stoppedDomain B) net.srnJumpMap)
        (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ))
        (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₁ x₂ := by
  let D := stoppedDomain (N := N) B
  let Dplus := net.stoppedDomainPlus B
  let Δsub := net.stoppedSrnJumpMapSub B
  let Φsub := net.stoppedSrnRateSub B ξ
  let Δstop := stoppedJumpMap D net.srnJumpMap
  let Φstop := stoppedJumpRate D (net.srnRate ξ)
  let π : ↥Dplus × ↥Dplus → (Fin N → ℕ) × (Fin N → ℕ) := fun p ↦ (p.1.1, p.2.1)
  let f : (↥Dplus × ↥Dplus) × ℝ≥0∞ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ :=
    Prod.map π id
  have hπ : Measurable π :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  have hf : Measurable f := hπ.prodMap measurable_id
  have hrate_pt : ∀ (k : Fin M) (z : ↥Dplus), Φsub k z = Φstop k z.1 := fun k z ↦ by
    simp [Φsub, Φstop, D]
  have hΔ_sub_eq : ∀ c : Fin M × Fin 3, ∀ s : ↥Dplus × ↥Dplus,
      splitCouplingRate Φsub Φsub c s ≠ 0 →
        π (splitCouplingJumpMap Δsub Δsub c s) = splitCouplingJumpMap Δstop Δstop c (π s) := by
    intro ⟨k, m⟩ s hne
    have hnn_sub := net.stoppedSrnRateSub_nonneg B hnn k
    by_cases hm0 : m = 0
    · subst hm0
      rw [splitCouplingRate_zero] at hne
      have h1 : s.1.1 ∈ D := by
        by_contra hnot
        have hz : Φsub k s.1 = 0 := net.stoppedSrnRateSub_of_notMem ξ k hnot
        exact hne (by rw [hz, min_eq_left (hnn_sub s.2)])
      have h2 : s.2.1 ∈ D := by
        by_contra hnot
        have hz : Φsub k s.2 = 0 := net.stoppedSrnRateSub_of_notMem ξ k hnot
        exact hne (by rw [hz, min_eq_right (hnn_sub s.1)])
      simp [π, Δsub, Δstop, net.stoppedSrnJumpMapSub_of_mem k h1,
        net.stoppedSrnJumpMapSub_of_mem k h2, stoppedJumpMap_of_mem _ k h1,
        stoppedJumpMap_of_mem _ k h2]
    · by_cases hm1 : m = 1
      · subst hm1
        rw [splitCouplingRate_one] at hne
        have h1 : s.1.1 ∈ D := by
          by_contra hnot
          have hz : Φsub k s.1 = 0 := net.stoppedSrnRateSub_of_notMem ξ k hnot
          exact hne (by rw [hz, min_eq_left (hnn_sub s.2), sub_zero])
        simp [π, Δsub, Δstop, net.stoppedSrnJumpMapSub_of_mem k h1, stoppedJumpMap_of_mem _ k h1]
      · have hm2 : m = 2 := by omega
        subst hm2
        rw [splitCouplingRate_two] at hne
        have h2 : s.2.1 ∈ D := by
          by_contra hnot
          have hz : Φsub k s.2 = 0 := net.stoppedSrnRateSub_of_notMem ξ k hnot
          exact hne (by rw [hz, min_eq_right (hnn_sub s.1), sub_zero])
        simp [π, Δsub, Δstop, net.stoppedSrnJumpMapSub_of_mem k h2, stoppedJumpMap_of_mem _ k h2]
  have hrate_c : ∀ c (s : ↥Dplus × ↥Dplus),
      splitCouplingRate Φsub Φsub c s = splitCouplingRate Φstop Φstop c (π s) := fun c s ↦ by
    simp only [splitCouplingRate_apply, hrate_pt, π]
  have htot_eq : ∀ s : ↥Dplus × ↥Dplus,
      totalJumpRate (splitCouplingRate Φsub Φsub) s =
        totalJumpRate (splitCouplingRate Φstop Φstop) (π s) := fun s ↦ by
    simp only [totalJumpRate_apply, hrate_c]
  have hstep : ∀ s : (↥Dplus × ↥Dplus) × ℝ≥0∞,
      (jumpChainKernel (splitCouplingJumpMap Δsub Δsub) (splitCouplingRate Φsub Φsub) s).map f =
        jumpChainKernel (splitCouplingJumpMap Δstop Δstop) (splitCouplingRate Φstop Φstop) (f s)
          := by
    intro s
    rw [jumpChainKernel_apply, jumpChainKernel_apply]
    have : IsProbabilityMeasure
        ((jumpStepKernel (splitCouplingJumpMap Δsub Δsub)
          (splitCouplingRate Φsub Φsub) s.1).map π) :=
      isProbabilityMeasure_iff.mpr (by
        rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ])
    have hprod : ((jumpStepKernel (splitCouplingJumpMap Δsub Δsub)
          (splitCouplingRate Φsub Φsub) s.1).prod
        (waitingKernel (splitCouplingRate Φsub Φsub) s.1)).map f =
        ((jumpStepKernel (splitCouplingJumpMap Δsub Δsub)
          (splitCouplingRate Φsub Φsub) s.1).map π).prod
          (waitingKernel (splitCouplingRate Φsub Φsub) s.1) := by
      refine (Measure.prod_eq fun A C hA hC ↦ ?_).symm
      rw [Measure.map_apply hf (hA.prod hC),
        show f ⁻¹' (A ×ˢ C) = (π ⁻¹' A) ×ˢ C from rfl,
        Measure.prod_prod, Measure.map_apply hπ hA]
    dsimp only [f] at hprod ⊢
    rw [hprod]
    dsimp only [Prod.map_fst, Prod.map_snd, id_eq]
    have hwait : waitingKernel (splitCouplingRate Φsub Φsub) s.1 =
        waitingKernel (splitCouplingRate Φstop Φstop) (π s.1) := by
      rw [waitingKernel_def, waitingKernel_def, htot_eq s.1]
    rw [hwait]
    congr 1
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply hπ (measurableSet_singleton y)]
    have h0_sub : ∀ c, 0 ≤ splitCouplingRate Φsub Φsub c s.1 := fun c ↦
      splitCouplingRate_nonneg (net.stoppedSrnRateSub_nonneg B hnn _ _)
        (net.stoppedSrnRateSub_nonneg B hnn _ _)
    have h0_stop : ∀ c, 0 ≤ splitCouplingRate Φstop Φstop c (π s.1) := fun c ↦
      splitCouplingRate_nonneg
        (stoppedJumpRate_nonneg (Φ := net.srnRate ξ)
          (fun k x ↦ by rw [ReactionNetwork.srnRate_apply]; exact hnn k x) _ _)
        (stoppedJumpRate_nonneg (Φ := net.srnRate ξ)
          (fun k x ↦ by rw [ReactionNetwork.srnRate_apply]; exact hnn k x) _ _)
    by_cases hy : y.1 ∈ Dplus ∧ y.2 ∈ Dplus
    · let y' : ↥Dplus × ↥Dplus := (⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩)
      have hpre : π ⁻¹' ({y} : Set ((Fin N → ℕ) × (Fin N →
        ℕ))) = ({y'} : Set (↥Dplus × ↥Dplus)) := by
        ext z; simp [π, y', Prod.ext_iff, Subtype.ext_iff]
      rw [hpre, jumpStepKernel_apply_singleton h0_sub y',
        jumpStepKernel_apply_singleton h0_stop y, htot_eq s.1]
      by_cases hpos : 0 < totalJumpRate (splitCouplingRate Φstop Φstop) (π s.1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc0 : splitCouplingRate Φsub Φsub c s.1 = 0
        · rw [hc0, (hrate_c c s.1).symm.trans hc0]
          simp
        · have hΔ_eq : (splitCouplingJumpMap Δsub Δsub c s.1 = y') ↔
              (splitCouplingJumpMap Δstop Δstop c (π s.1) = y) := by
            rw [← hΔ_sub_eq c s.1 hc0]
            simp [π, y', Prod.ext_iff, Subtype.ext_iff]
          by_cases h1 : splitCouplingJumpMap Δsub Δsub c s.1 = y'
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (hΔ_eq.mp h1) h), hrate_c c s.1]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd (hΔ_eq.mpr h) h1)]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, y', π, Prod.ext_iff,
          Subtype.ext_iff]
    · have hpre : π ⁻¹' ({y} : Set ((Fin N → ℕ) × (Fin N → ℕ))) = (∅ : Set (↥Dplus × ↥Dplus)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hzy
        exact hy ⟨hzy ▸ z.1.2, hzy ▸ z.2.2⟩
      rw [hpre, measure_empty, jumpStepKernel_apply_singleton h0_stop y]
      split_ifs with hpos
      · symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc0 : splitCouplingRate Φsub Φsub c s.1 = 0
        · rw [(hrate_c c s.1).symm.trans hc0]
          simp
        · refine ite_eq_right_iff.mpr fun hcy ↦ absurd ?_ hy
          rw [← hcy, ← hΔ_sub_eq c s.1 hc0]
          exact ⟨(splitCouplingJumpMap Δsub Δsub c s.1).1.2,
            (splitCouplingJumpMap Δsub Δsub c s.1).2.2⟩
      · rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
        have hne : y ≠ π s.1 := fun h ↦ hy (h ▸ ⟨s.1.1.2, s.1.2.2⟩)
        simp [hne]
  rw [splitCouplingLaw_def, splitCouplingLaw_def, jumpChainLaw_def, jumpChainLaw_def]
  have hcomp := Measure.markovChainLaw_map_comp
    (Measure.dirac ((⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), (0 : ℝ≥0∞)))
    (jumpChainKernel (splitCouplingJumpMap Δsub Δsub) (splitCouplingRate Φsub Φsub))
    (jumpChainKernel (splitCouplingJumpMap Δstop Δstop) (splitCouplingRate Φstop Φstop)) hf hstep
  rwa [Measure.map_dirac' hf] at hcomp

private lemma jumpProcess_liftPairPath (net : ReactionNetwork N M d) (B : ℝ)
    (ω : ℕ → (↥(net.stoppedDomainPlus B) × ↥(net.stoppedDomainPlus B)) × ℝ≥0∞) (t : ℝ≥0) :
    jumpProcess (liftPairPath net B ω) t =
      ((jumpProcess ω t).1.1, (jumpProcess ω t).2.1) := by
  have hjt : ∀ l, jumpTime (liftPairPath net B ω) l = jumpTime ω l := fun l ↦ by
    simp [jumpTime_def, liftPairPath]
  have hjc : jumpCountAt (liftPairPath net B ω) t = jumpCountAt ω t := by
    simp [jumpCountAt_def, hjt]
  simp [jumpProcess_def, hjc, liftPairPath]

private lemma jumpOp_stoppedSrnPair_pairPopLyapunov_le {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ B : ℝ, ∀ ξ ∈ U, ∀ p : (Fin N → ℕ) × (Fin N → ℕ),
      jumpOp (splitCouplingJumpMap (stoppedJumpMap (stoppedDomain B) net.srnJumpMap)
          (stoppedJumpMap (stoppedDomain B) net.srnJumpMap))
        (splitCouplingRate (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ))
          (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)))
        (pairPopLyapunov m) p ≤ c * pairPopLyapunov m p := by
  obtain ⟨c, hc, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn m
  refine ⟨c, hc, fun B ξ hξ p ↦ ?_⟩
  rw [pairPopLyapunov_def, jumpOp_add, jumpOp_splitCoupling_fst, jumpOp_splitCoupling_snd]
  have hsub : ∀ x : Fin N → ℕ,
      jumpOp (stoppedJumpMap (stoppedDomain B) net.srnJumpMap)
        (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) (popLyapunov m) x ≤
        c * popLyapunov m x := by
    intro x
    by_cases hx : x ∈ stoppedDomain (N := N) B
    · rw [jumpOp_stoppedJumpRate_of_mem (fun k _ hmem ↦ stoppedJumpMap_of_mem _ k hmem) _ _ hx,
        ← ReactionNetwork.srnGenerator_def]
      exact hdrift ξ hξ x
    · rw [jumpOp_stoppedJumpRate_of_notMem _ _ _ hx]
      exact mul_nonneg hc (popLyapunov_nonneg m x)
  dsimp only
  linarith [hsub p.1, hsub p.2]

private lemma abs_integral_srnSplitCoupling_coord_sub_stopped_le
    {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ} (hξ : ξ ∈ U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (fstSide : Bool)
    (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ B : ℝ, pairPopLyapunov 1 (x₁, x₂) ≤ B →
      |∫ ω, (if fstSide then f (jumpProcess ω t).1 else f (jumpProcess ω t).2)
          ∂net.srnSplitCouplingLaw ξ x₁ x₂ -
        net.stoppedExpectedOutput B ξ (if fstSide then x₁ else x₂) f t| ≤
        C / Real.sqrt B := by
  obtain ⟨hnn, _, _⟩ := (ReactionNetwork.satisfiesPropensityDynkinOn_def net U).mp hdyn
  obtain ⟨K, hK, m, hf_le⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c₁, hc₁, hdrift₁⟩ := jumpOp_srnSplitCoupling_pairPopLyapunov_le hdyn 1
  obtain ⟨c₂, hc₂, hdrift₂⟩ := jumpOp_srnSplitCoupling_pairPopLyapunov_le hdyn (max (2 * m) 1)
  obtain ⟨cs1, hcs1_nn, hds1⟩ := jumpOp_stoppedSrnPair_pairPopLyapunov_le hdyn 1
  obtain ⟨cs2, hcs2_nn, hds2⟩ := jumpOp_stoppedSrnPair_pairPopLyapunov_le hdyn (max (2 * m) 1)
  have h1_nonneg : ∀ p : (Fin N → ℕ) × (Fin N → ℕ), 0 ≤ pairPopLyapunov 1 p :=
    pairPopLyapunov_nonneg (N := N) 1
  have h2_nonneg : ∀ p : (Fin N → ℕ) × (Fin N → ℕ), 0 ≤ pairPopLyapunov (max (2 * m) 1) p :=
    pairPopLyapunov_nonneg (N := N) _
  have hrate_nn : ∀ c p, 0 ≤ splitCouplingRate (net.srnRate ξ) (net.srnRate ξ) c p :=
    splitCouplingRate_srnRate_nonneg fun k x ↦ hnn k x ξ hξ
  let d₁ : ℝ := max c₁ cs1
  let d₂ : ℝ := max c₂ cs2
  let M₀ : ℝ := Real.exp (d₁ * (t : ℝ)) * pairPopLyapunov 1 (x₁, x₂) +
    K ^ 2 * Real.exp (d₂ * (t : ℝ)) * pairPopLyapunov (max (2 * m) 1) (x₁, x₂)
  refine ⟨M₀, add_nonneg (mul_nonneg (Real.exp_pos _).le (h1_nonneg _))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (h2_nonneg _)), fun B hB_le ↦ ?_⟩
  have hB : 0 < B := lt_of_lt_of_le (by linarith [pairPopLyapunov_ge_two 1 (x₁, x₂)]) hB_le
  have hx₁ : x₁ ∈ net.stoppedDomainPlus B :=
    net.stoppedDomain_subset_stoppedDomainPlus B (by
      simp only [mem_stoppedDomain_iff]
      linarith [popLyapunov_nonneg 1 x₂, pairPopLyapunov_apply 1 (x₁, x₂)])
  have hx₂ : x₂ ∈ net.stoppedDomainPlus B :=
    net.stoppedDomain_subset_stoppedDomainPlus B (by
      simp only [mem_stoppedDomain_iff]
      linarith [popLyapunov_nonneg 1 x₁, pairPopLyapunov_apply 1 (x₁, x₂)])
  let D₀ := stoppedDomain (N := N) B
  let Dpair := {p : (Fin N → ℕ) × (Fin N → ℕ) | pairPopLyapunov 1 p ≤ B}
  let Δ := splitCouplingJumpMap net.srnJumpMap net.srnJumpMap
  let Φ := splitCouplingRate (net.srnRate ξ) (net.srnRate ξ)
  let Δs := splitCouplingJumpMap (stoppedJumpMap D₀ net.srnJumpMap)
    (stoppedJumpMap D₀ net.srnJumpMap)
  let Φs := splitCouplingRate (stoppedJumpRate D₀ (net.srnRate ξ))
    (stoppedJumpRate D₀ (net.srnRate ξ))
  let P := jumpChainLaw Δ Φ (x₁, x₂)
  let Ps := jumpChainLaw Δs Φs (x₁, x₂)
  let g : (Fin N → ℕ) × (Fin N → ℕ) → ℝ := fun p ↦ if fstSide then f p.1 else f p.2
  have hstop_eq : ∫ ω, g (jumpProcess ω t) ∂Ps =
      net.stoppedExpectedOutput B ξ (if fstSide then x₁ else x₂) f t := by
    have hmap := map_liftPairPath_splitCouplingLaw net B (fun k x ↦ hnn k x ξ hξ) hx₁ hx₂
    have hPs : Ps = (splitCouplingLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnJumpMapSub B)
        (net.stoppedSrnRateSub B ξ) (net.stoppedSrnRateSub B ξ) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).map
        (liftPairPath net B) := by
      simpa [Ps, Δs, Φs, D₀, splitCouplingLaw_def] using hmap.symm
    have hg_meas : AEStronglyMeasurable (fun ω ↦ g (jumpProcess ω t))
        ((splitCouplingLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnJumpMapSub B)
          (net.stoppedSrnRateSub B ξ) (net.stoppedSrnRateSub B ξ) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).map
          (liftPairPath net B)) :=
      ((measurable_of_countable (f := g)).comp (measurable_jumpProcess t)).aestronglyMeasurable
    rw [hPs, integral_map (measurable_liftPairPath net B).aemeasurable hg_meas]
    simp_rw [jumpProcess_liftPairPath]
    have hsub_nn : ∀ k z, 0 ≤ net.stoppedSrnRateSub B ξ k z :=
      net.stoppedSrnRateSub_nonneg B (fun k x ↦ hnn k x ξ hξ)
    cases fstSide
    · simp only [Bool.false_eq_true, ↓reduceIte, g]
      change (∫ ω, (f ∘ Subtype.val) (jumpProcess ω t).2
          ∂splitCouplingLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnJumpMapSub B)
            (net.stoppedSrnRateSub B ξ) (net.stoppedSrnRateSub B ξ) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩) =
        net.stoppedExpectedOutput B ξ x₂ f t
      rw [integral_splitCouplingLaw_snd _ _ hsub_nn hsub_nn (f ∘ Subtype.val) t ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩,
        integral_jumpProcess_eq_exp_smul_mulVec _ hsub_nn (f ∘ Subtype.val) t ⟨x₂, hx₂⟩,
        ← net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x ξ hξ) hx₂ f t]
    · simp only [↓reduceIte, g]
      change (∫ ω, (f ∘ Subtype.val) (jumpProcess ω t).1
          ∂splitCouplingLaw (net.stoppedSrnJumpMapSub B) (net.stoppedSrnJumpMapSub B)
            (net.stoppedSrnRateSub B ξ) (net.stoppedSrnRateSub B ξ) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩) =
        net.stoppedExpectedOutput B ξ x₁ f t
      rw [integral_splitCouplingLaw_fst _ _ hsub_nn hsub_nn (f ∘ Subtype.val) t ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩,
        integral_jumpProcess_eq_exp_smul_mulVec _ hsub_nn (f ∘ Subtype.val) t ⟨x₁, hx₁⟩,
        ← net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x ξ hξ) hx₁ f t]
  rw [srnSplitCouplingLaw_def, splitCouplingLaw_def]
  change |∫ ω, g (jumpProcess ω t) ∂P -
      net.stoppedExpectedOutput B ξ (if fstSide then x₁ else x₂) f t| ≤ M₀ / Real.sqrt B
  rw [← hstop_eq]
  have hmem_D₀ : ∀ p ∈ Dpair, p.1 ∈ D₀ ∧ p.2 ∈ D₀ := fun p hp ↦ by
    simp only [Dpair, Set.mem_ofPred_eq, pairPopLyapunov_apply] at hp
    exact ⟨by simp only [D₀, mem_stoppedDomain_iff]; linarith [popLyapunov_nonneg 1 p.2],
      by simp only [D₀, mem_stoppedDomain_iff]; linarith [popLyapunov_nonneg 1 p.1]⟩
  have hΔ_eq : ∀ c, ∀ p ∈ Dpair, Δ c p = Δs c p := fun c p hp ↦ by
    obtain ⟨h1, h2⟩ := hmem_D₀ p hp
    rcases c with ⟨k, j⟩
    fin_cases j <;> simp [Δ, Δs, splitCouplingJumpMap_apply, stoppedJumpMap_of_mem _ k h1,
      stoppedJumpMap_of_mem _ k h2]
  have hΦ_eq : ∀ c, ∀ p ∈ Dpair, Φ c p = Φs c p := fun c p hp ↦ by
    obtain ⟨h1, h2⟩ := hmem_D₀ p hp
    rcases c with ⟨k, j⟩
    fin_cases j <;> simp [Φ, Φs, splitCouplingRate_apply, stoppedJumpRate_of_mem _ k h1,
      stoppedJumpRate_of_mem _ k h2]
  let E : Set (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) := {ω | JumpChainStaysBefore Dpair t ω}
  have hE_meas : MeasurableSet E := measurableSet_jumpChainStaysBefore Dpair t
  have hE_eq : ∫ ω in E, g (jumpProcess ω t) ∂P = ∫ ω in E, g (jumpProcess ω t) ∂Ps :=
    setIntegral_jumpChainStaysBefore_jumpProcess_congr hΔ_eq hΦ_eq (x₁, x₂) le_rfl
      fun _ _ ↦ rfl
  have hrate_s_nn : ∀ c p, 0 ≤ Φs c p := fun c p ↦
    splitCouplingRate_nonneg
      (stoppedJumpRate_nonneg
        (fun k x ↦ by rw [ReactionNetwork.srnRate_apply]; exact hnn k x ξ hξ) _ _)
      (stoppedJumpRate_nonneg
        (fun k x ↦ by rw [ReactionNetwork.srnRate_apply]; exact hnn k x ξ hξ) _ _)
  have hg_bound : ∀ p, |g p| ≤ K * pairPopLyapunov (max (2 * m) 1) p := fun p ↦ by
    cases fstSide <;> simp only [Bool.false_eq_true, ↓reduceIte, g]
    · exact (hf_le p.2).trans (mul_le_mul_of_nonneg_left
        ((popLyapunov_mono_degree (le_trans (by omega) (le_max_left (2 * m) 1)) p.2).trans
          (by linarith [popLyapunov_nonneg (max (2 * m) 1) p.1,
            pairPopLyapunov_apply (max (2 * m) 1) p])) hK)
    · exact (hf_le p.1).trans (mul_le_mul_of_nonneg_left
        ((popLyapunov_mono_degree (le_trans (by omega) (le_max_left (2 * m) 1)) p.1).trans
          (by linarith [popLyapunov_nonneg (max (2 * m) 1) p.2,
            pairPopLyapunov_apply (max (2 * m) 1) p])) hK)
  have hg_sq : ∀ p, g p ^ 2 ≤ K ^ 2 * pairPopLyapunov (max (2 * m) 1) p := fun p ↦ by
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    cases fstSide <;> simp only [Bool.false_eq_true, ↓reduceIte, g]
    · exact (sq_le_mul_popLyapunov hf_le p.2).trans (mul_le_mul_of_nonneg_left
        ((popLyapunov_mono_degree (le_max_left (2 * m) 1) p.2).trans
          (by linarith [popLyapunov_nonneg (max (2 * m) 1) p.1,
            pairPopLyapunov_apply (max (2 * m) 1) p])) hK2)
    · exact (sq_le_mul_popLyapunov hf_le p.1).trans (mul_le_mul_of_nonneg_left
        ((popLyapunov_mono_degree (le_max_left (2 * m) 1) p.1).trans
          (by linarith [popLyapunov_nonneg (max (2 * m) 1) p.2,
            pairPopLyapunov_apply (max (2 * m) 1) p])) hK2)
  have hint_P : Integrable (fun ω ↦ g (jumpProcess ω t)) P :=
    integrable_jumpProcess_of_lyapunov Δ hrate_nn h2_nonneg
      (finite_sublevel_pairPopLyapunov (le_max_right (2 * m) 1)) (hdrift₂ ξ hξ) hg_bound t (x₁, x₂)
  have hint_Ps : Integrable (fun ω ↦ g (jumpProcess ω t)) Ps :=
    integrable_jumpProcess_of_lyapunov Δs hrate_s_nn h2_nonneg
      (finite_sublevel_pairPopLyapunov (le_max_right (2 * m) 1)) (hds2 B ξ hξ) hg_bound t (x₁, x₂)
  rw [← integral_add_compl hE_meas hint_P, ← integral_add_compl hE_meas hint_Ps, hE_eq]
  have hsub_eq : (∫ ω in E, g (jumpProcess ω t) ∂Ps + ∫ ω in Eᶜ, g (jumpProcess ω t) ∂P) -
      (∫ ω in E, g (jumpProcess ω t) ∂Ps + ∫ ω in Eᶜ, g (jumpProcess ω t) ∂Ps) =
      ∫ ω in Eᶜ, g (jumpProcess ω t) ∂P - ∫ ω in Eᶜ, g (jumpProcess ω t) ∂Ps := by ring
  rw [hsub_eq]
  have htail : ∀ {Q : Measure (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞)}
      {a₁ a₂ : ℝ} (ha₁ : a₁ ≤ d₁) (ha₂ : a₂ ≤ d₂)
      (hP_not : Q.real Eᶜ ≤ Real.exp (a₁ * (t : ℝ)) * pairPopLyapunov 1 (x₁, x₂) / B)
      (hP_V : ∫ ω, pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) ∂Q ≤
        Real.exp (a₂ * (t : ℝ)) * pairPopLyapunov (max (2 * m) 1) (x₁, x₂))
      (hQ_int : Integrable (fun ω ↦ g (jumpProcess ω t)) Q)
      (hQ_V : Integrable (fun ω ↦ pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t)) Q),
      IsProbabilityMeasure Q →
      |∫ ω in Eᶜ, g (jumpProcess ω t) ∂Q| ≤ M₀ / (2 * Real.sqrt B) := by
    intro Q a₁ a₂ ha₁ ha₂ hP_not hP_V hQ_int hQ_V hprob
    have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
    have hpw : ∀ ω, |g (jumpProcess ω t)| ≤
        K ^ 2 / (2 * Real.sqrt B) * pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) +
          Real.sqrt B / 2 := fun ω ↦ by
      have h1 := sq_nonneg (|g (jumpProcess ω t)| - Real.sqrt B)
      have h2 := Real.mul_self_sqrt hB.le
      have h3 : g (jumpProcess ω t) ^ 2 ≤
          K ^ 2 * pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) := hg_sq _
      have h4 : 2 * Real.sqrt B * |g (jumpProcess ω t)| ≤
          K ^ 2 * pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) + B := by
        nlinarith [sq_abs (g (jumpProcess ω t))]
      have h5 : K ^ 2 / (2 * Real.sqrt B) * pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) +
          Real.sqrt B / 2 =
          (K ^ 2 * pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) + B) / (2 * Real.sqrt B) := by
        field_simp [hsqB.ne']
        rw [Real.sq_sqrt hB.le]
      rw [h5, le_div_iff₀ (by positivity)]
      linarith [h4]
    have hrhs_int : IntegrableOn (fun ω ↦ K ^ 2 / (2 * Real.sqrt B) *
          pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) + Real.sqrt B / 2) Eᶜ Q :=
      ((hQ_V.const_mul _).add (integrable_const _)).integrableOn
    have hexp1 : Real.exp (a₁ * (t : ℝ)) ≤ Real.exp (d₁ * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha₁ t.coe_nonneg)
    have hexp2 : Real.exp (a₂ * (t : ℝ)) ≤ Real.exp (d₂ * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha₂ t.coe_nonneg)
    calc |∫ ω in Eᶜ, g (jumpProcess ω t) ∂Q|
        ≤ ∫ ω in Eᶜ, |g (jumpProcess ω t)| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ ω in Eᶜ, (K ^ 2 / (2 * Real.sqrt B) *
            pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) + Real.sqrt B / 2) ∂Q :=
          setIntegral_mono_on hQ_int.abs.integrableOn hrhs_int hE_meas.compl fun ω _ ↦ hpw ω
      _ = K ^ 2 / (2 * Real.sqrt B) *
            (∫ ω in Eᶜ, pairPopLyapunov (max (2 * m) 1) (jumpProcess ω t) ∂Q) +
            (Real.sqrt B / 2) * Q.real Eᶜ := by
          rw [integral_add ((hQ_V.const_mul _).integrableOn) ((integrable_const _).integrableOn),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (Q.real Eᶜ)]
      _ ≤ K ^ 2 / (2 * Real.sqrt B) *
            (Real.exp (d₂ * (t : ℝ)) * pairPopLyapunov (max (2 * m) 1) (x₁, x₂)) +
            (Real.sqrt B / 2) * (Real.exp (d₁ * (t : ℝ)) * pairPopLyapunov 1 (x₁, x₂) / B) := by
          gcongr
          · exact (setIntegral_le_integral hQ_V (ae_of_all _ fun ω ↦ h2_nonneg _)).trans
              (hP_V.trans (mul_le_mul_of_nonneg_right hexp2 (h2_nonneg _)))
          · exact hP_not.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp1 (h1_nonneg _)) hB.le)
      _ = M₀ / (2 * Real.sqrt B) := by
          have hsqB_ne : Real.sqrt B ≠ 0 := hsqB.ne'
          dsimp only [M₀]
          field_simp [hsqB_ne, hB.ne']
          rw [Real.sq_sqrt hB.le]
          ring
  have hEc : Eᶜ = {ω | ¬ JumpChainStaysBefore Dpair t ω} := rfl
  have hP_not : P.real Eᶜ ≤ Real.exp (c₁ * (t : ℝ)) * pairPopLyapunov 1 (x₁, x₂) / B := by
    rw [hEc]
    exact jumpChainLaw_not_staysBefore_le_of_lyapunov Δ hrate_nn h1_nonneg
      (finite_sublevel_pairPopLyapunov le_rfl) hc₁ (hdrift₁ ξ hξ) hB t (x₁, x₂)
  have hPs_not : Ps.real Eᶜ ≤ Real.exp (cs1 * (t : ℝ)) * pairPopLyapunov 1 (x₁, x₂) / B := by
    rw [hEc]
    exact jumpChainLaw_not_staysBefore_le_of_lyapunov Δs hrate_s_nn h1_nonneg
      (finite_sublevel_pairPopLyapunov le_rfl) hcs1_nn (hds1 B ξ hξ) hB t (x₁, x₂)
  have hP_V := integral_jumpProcess_le_of_lyapunov Δ hrate_nn h2_nonneg
    (finite_sublevel_pairPopLyapunov (le_max_right (2 * m) 1)) hc₂ (hdrift₂ ξ hξ) t (x₁, x₂)
  have hPs_V := integral_jumpProcess_le_of_lyapunov Δs hrate_s_nn h2_nonneg
    (finite_sublevel_pairPopLyapunov (le_max_right (2 * m) 1)) hcs2_nn (hds2 B ξ hξ) t (x₁, x₂)
  have hP_intV := integrable_lyapunov_jumpProcess Δ hrate_nn h2_nonneg
    (finite_sublevel_pairPopLyapunov (le_max_right (2 * m) 1)) (hdrift₂ ξ hξ) t (x₁, x₂)
  have hPs_intV := integrable_lyapunov_jumpProcess Δs hrate_s_nn h2_nonneg
    (finite_sublevel_pairPopLyapunov (le_max_right (2 * m) 1)) (hds2 B ξ hξ) t (x₁, x₂)
  have ht1 := htail (le_max_left c₁ cs1) (le_max_left c₂ cs2) hP_not hP_V hint_P hP_intV
    inferInstance
  have ht2 := htail (le_max_right c₁ cs1) (le_max_right c₂ cs2) hPs_not hPs_V hint_Ps hPs_intV
    inferInstance
  calc |∫ ω in Eᶜ, g (jumpProcess ω t) ∂P - ∫ ω in Eᶜ, g (jumpProcess ω t) ∂Ps|
      ≤ |∫ ω in Eᶜ, g (jumpProcess ω t) ∂P| + |∫ ω in Eᶜ, g (jumpProcess ω t) ∂Ps| :=
        abs_sub _ _
    _ ≤ M₀ / (2 * Real.sqrt B) + M₀ / (2 * Real.sqrt B) := add_le_add ht1 ht2
    _ = M₀ / Real.sqrt B := by ring

private lemma integral_srnSplitCoupling_coord {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (fstSide : Bool)
    (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ) :
    ∫ ω, (if fstSide then f (jumpProcess ω t).1 else f (jumpProcess ω t).2)
        ∂net.srnSplitCouplingLaw ξ x₁ x₂ =
      net.expectedOutput ξ (if fstSide then x₁ else x₂) f t := by
  obtain ⟨C₁, _, hsub₁⟩ := abs_integral_srnSplitCoupling_coord_sub_stopped_le
    hdyn hξ hf fstSide t x₁ x₂
  obtain ⟨C₂, _, c, _, m, _, hsub₂⟩ := net.abs_expectedOutput_sub_stopped_le hdyn hf
  let xTarget : Fin N → ℕ := if fstSide then x₁ else x₂
  let B₀ : ℝ := pairPopLyapunov 1 (x₁, x₂) + 1
  have hB₀ : 0 < B₀ := by linarith [pairPopLyapunov_ge_two 1 (x₁, x₂)]
  have hlim : Tendsto (fun n : ℕ ↦ (C₁ + C₂ * Real.exp (c * (t : ℝ)) * popLyapunov m xTarget) /
      Real.sqrt ((n : ℝ) + B₀)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + B₀)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil (max M 0 ^ 2), fun n hn ↦ by
        have hM : max M 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        refine le_trans (le_max_left M 0) ?_
        rw [← Real.sqrt_sq (le_max_right M 0)]
        exact Real.sqrt_le_sqrt (by linarith)⟩
    simpa using tendsto_const_nhds.div_atTop hsq
  have hbd : ∀ n : ℕ,
      |∫ ω, (if fstSide then f (jumpProcess ω t).1 else f (jumpProcess ω t).2)
          ∂net.srnSplitCouplingLaw ξ x₁ x₂ -
        net.expectedOutput ξ xTarget f t| ≤
      (C₁ + C₂ * Real.exp (c * (t : ℝ)) * popLyapunov m xTarget) /
        Real.sqrt ((n : ℝ) + B₀) := fun n ↦ by
    let B : ℝ := (n : ℝ) + B₀
    have hB_ge : pairPopLyapunov 1 (x₁, x₂) ≤ B := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp only [B, B₀]; linarith
    have hB_pos : 0 < B := lt_of_lt_of_le (by linarith [pairPopLyapunov_ge_two 1 (x₁, x₂)]) hB_ge
    have h1 := hsub₁ B hB_ge
    have h2 := hsub₂ ξ hξ (B := B) hB_pos t xTarget
    have htri := abs_sub_le
      (∫ ω, (if fstSide then f (jumpProcess ω t).1 else f (jumpProcess ω t).2)
        ∂net.srnSplitCouplingLaw ξ x₁ x₂)
      (net.stoppedExpectedOutput B ξ xTarget f t) (net.expectedOutput ξ xTarget f t)
    rw [abs_sub_comm (net.stoppedExpectedOutput B ξ xTarget f t)] at htri
    linarith [show (C₁ + C₂ * Real.exp (c * (t : ℝ)) * popLyapunov m xTarget) / Real.sqrt B =
      C₁ / Real.sqrt B + C₂ * Real.exp (c * (t : ℝ)) * popLyapunov m xTarget / Real.sqrt B by
      ring]
  have hle0 : |∫ ω, (if fstSide then f (jumpProcess ω t).1 else f (jumpProcess ω t).2)
        ∂net.srnSplitCouplingLaw ξ x₁ x₂ -
      net.expectedOutput ξ xTarget f t| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbd)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

theorem integral_srnSplitCoupling_fst {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (t : ℝ≥0)
    (x₁ x₂ : Fin N → ℕ) :
    ∫ ω, f (jumpProcess ω t).1 ∂net.srnSplitCouplingLaw ξ x₁ x₂ =
      net.expectedOutput ξ x₁ f t := by
  simpa using integral_srnSplitCoupling_coord hdyn hξ hf true t x₁ x₂

theorem integral_srnSplitCoupling_snd {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (t : ℝ≥0)
    (x₁ x₂ : Fin N → ℕ) :
    ∫ ω, f (jumpProcess ω t).2 ∂net.srnSplitCouplingLaw ξ x₁ x₂ =
      net.expectedOutput ξ x₂ f t := by
  simpa using integral_srnSplitCoupling_coord hdyn hξ hf false t x₁ x₂

theorem integral_srnSplitCoupling_sub {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (t : ℝ≥0)
    (x₁ x₂ : Fin N → ℕ) :
    ∫ ω, (f (jumpProcess ω t).2 - f (jumpProcess ω t).1)
        ∂net.srnSplitCouplingLaw ξ x₁ x₂ =
      net.expectedOutput ξ x₂ f t - net.expectedOutput ξ x₁ f t := by
  rw [integral_sub (integrable_srnSplitCoupling_snd_of_polyGrowth hdyn hξ hf t x₁ x₂)
    (integrable_srnSplitCoupling_fst_of_polyGrowth hdyn hξ hf t x₁ x₂),
    integral_srnSplitCoupling_snd hdyn hξ hf t x₁ x₂,
    integral_srnSplitCoupling_fst hdyn hξ hf t x₁ x₂]

theorem integral_srnSplitCoupling_sub_stoich {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (k : Fin M)
    (t : ℝ≥0) (x : Fin N → ℕ) :
    ∫ ω, (f (jumpProcess ω t).2 - f (jumpProcess ω t).1)
        ∂net.srnSplitCouplingLaw ξ x (displaceState (net.stoich k) x) =
      stateDiff (net.stoich k) (fun y ↦ net.expectedOutput ξ y f t) x := by
  rw [integral_srnSplitCoupling_sub hdyn hξ hf t x (displaceState (net.stoich k) x),
    stateDiff_apply]

theorem abs_integral_srnSplitCoupling_sub_le {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ m : ℕ, ∀ ξ ∈ U, ∀ (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ),
      ∫ ω, |f (jumpProcess ω t).2 - f (jumpProcess ω t).1|
          ∂net.srnSplitCouplingLaw ξ x₁ x₂ ≤
        K * Real.exp (c * (t : ℝ)) * pairPopLyapunov m (x₁, x₂) := by
  obtain ⟨K₀, hK₀, m, hK⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c, hc, hV⟩ := integral_pairPopLyapunov_srnSplitCoupling_le hdyn m
  refine ⟨K₀, hK₀, c, hc, m, fun ξ hξ t x₁ x₂ ↦ ?_⟩
  have hint_sub : Integrable (fun ω ↦ |f (jumpProcess ω t).2 - f (jumpProcess ω t).1|)
      (net.srnSplitCouplingLaw ξ x₁ x₂) :=
    ((integrable_srnSplitCoupling_snd_of_polyGrowth hdyn hξ hf t x₁ x₂).sub
      (integrable_srnSplitCoupling_fst_of_polyGrowth hdyn hξ hf t x₁ x₂)).abs
  have hint_V : Integrable (fun ω ↦ K₀ * pairPopLyapunov m (jumpProcess ω t))
      (net.srnSplitCouplingLaw ξ x₁ x₂) :=
    (integrable_pairPopLyapunov_srnSplitCoupling hdyn hξ m t x₁ x₂).const_mul K₀
  have hmono : ∫ ω, |f (jumpProcess ω t).2 - f (jumpProcess ω t).1|
        ∂net.srnSplitCouplingLaw ξ x₁ x₂ ≤
      ∫ ω, K₀ * pairPopLyapunov m (jumpProcess ω t)
        ∂net.srnSplitCouplingLaw ξ x₁ x₂ :=
    integral_mono hint_sub hint_V fun ω ↦ by
      calc |f (jumpProcess ω t).2 - f (jumpProcess ω t).1|
          ≤ |f (jumpProcess ω t).2| + |f (jumpProcess ω t).1| := abs_sub _ _
        _ ≤ K₀ * popLyapunov m (jumpProcess ω t).2 + K₀ * popLyapunov m (jumpProcess ω t).1 :=
            add_le_add (hK _) (hK _)
        _ = K₀ * pairPopLyapunov m (jumpProcess ω t) := by
            rw [pairPopLyapunov_apply]; ring
  rw [integral_const_mul] at hmono
  calc ∫ ω, |f (jumpProcess ω t).2 - f (jumpProcess ω t).1|
        ∂net.srnSplitCouplingLaw ξ x₁ x₂
      ≤ K₀ * ∫ ω, pairPopLyapunov m (jumpProcess ω t) ∂net.srnSplitCouplingLaw ξ x₁ x₂ := hmono
    _ ≤ K₀ * (Real.exp (c * (t : ℝ)) * pairPopLyapunov m (x₁, x₂)) :=
        mul_le_mul_of_nonneg_left (hV ξ hξ t x₁ x₂) hK₀
    _ = K₀ * Real.exp (c * (t : ℝ)) * pairPopLyapunov m (x₁, x₂) := by ring

end SplitCouplingSRN

end Papers.arxiv_2410_11471
