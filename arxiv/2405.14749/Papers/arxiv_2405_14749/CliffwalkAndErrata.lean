module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.MDPSetup
public import Papers.arxiv_2405_14749.RiskExamples
public import Papers.arxiv_2405_14749.CategoricalApprox

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cliffwalk, Policy Divergence, and MDP Witnesses (`arXiv:2405.14749v3`)

Formalization of the trajectory policy divergence metric, exact stochastic Cliffwalk verification,
categorical grid parameter sanity check, and standalone `FiniteMDP`-level witnesses from Yu,
Xiao, and Ying (`arXiv:2405.14749v3`, Sections 3, 4.2, 4.3, and 5 and Appendix B), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Trajectory policy divergence (`sec:setup`, `sec:benchmark`,
   `figure:CliffWalking_CDPG_SPG(d)`)**: `policyTrajDivergence`, with nonnegativity,
   self-vanishing, symmetry, and triangle inequality via `EuclideanSpace ℝ (Fin (T + 1) × A)`.
2. **Stochastic `3 × 3` Cliffwalk MDP (`section:Numerical`, `sec:setup`, `fig:cliffwalk`,
   `sec:risk-comparison`, `figure:Cliffwalking_CDPG`)**: state-cost `cliffwalkMDP` (Cliff `7`
   cost `30` resetting to Start `6`, absorbing Goal `8`), direct-reset `cliffwalkBellmanMDP`,
   `cliffwalkSafePolicy` and `cliffwalkShortestPolicy`, Bellman values (`74758 / 1639` and
   `519920 / 11047` vs `84770595 / 1600000`), Dirac law and CVaR `∈ (52.98, 52.99)` for
   `cliffwalkSafePolicy`, 2-step unrolling yielding `upperTailCVaR ... (1 / 10) > 74.14` for
   `cliffwalkShortestPolicy`, and `policyTrajDivergence ... = √2`.
3. **Categorical grid parameter sanity check**: `cartpoleGridParams_valid`.
4. **Standalone `FiniteMDP`-level witnesses**:
   - `theorem:DistPolicyGrad` reversed affine pushforward order on `distOrderMDP`;
   - `remark:Categorical-other` (`root.tex:490`) missing `1 / 2` factor on `bernoulliMeanSemiMDP`;
   - `assumption:AlphaQuantile` (`root.tex:559-564`) necessity of `(1 - α)`-quantile separation
     on `alphaQuantileCounterMDP` at `α = 1 / 4`.

## Main declarations

- `Papers.«arxiv-2405.14749».policyTrajDivergence`,
  `Papers.«arxiv-2405.14749».policyTrajDivergence_nonneg`,
  `Papers.«arxiv-2405.14749».policyTrajDivergence_self`,
  `Papers.«arxiv-2405.14749».policyTrajDivergence_symm`,
  `Papers.«arxiv-2405.14749».policyTrajDivergence_triangle`.
- `Papers.«arxiv-2405.14749».cliffwalkSlipPMF`, `Papers.«arxiv-2405.14749».cliffwalkTrans`,
  `Papers.«arxiv-2405.14749».cliffwalkMDP`, `Papers.«arxiv-2405.14749».cliffwalkBellmanMDP`,
  `Papers.«arxiv-2405.14749».cliffwalkSafePolicy`,
  `Papers.«arxiv-2405.14749».cliffwalkShortestPolicy`,
  `Papers.«arxiv-2405.14749».stateReturnMeasure_cliffwalk_safe_six`,
  `Papers.«arxiv-2405.14749».upperTailCVaR_cliffwalk_safe_six`,
  `Papers.«arxiv-2405.14749».upperTailCVaR_cliffwalk_safe_six_mem_Ioo`,
  `Papers.«arxiv-2405.14749».randPolicyValue_cliffwalkBellman_shortest_eqns`,
  `Papers.«arxiv-2405.14749».randPolicyValue_cliffwalkBellman_shortest_six`,
  `Papers.«arxiv-2405.14749».stateReturnMeasure_cliffwalk_shortest_twoStep_bounds`,
  `Papers.«arxiv-2405.14749».upperTailCVaR_cliffwalk_shortest_six_ge`,
  `Papers.«arxiv-2405.14749».policyTrajDivergence_cliffwalk_safe_shortest`,
  `Papers.«arxiv-2405.14749».cartpoleGridParams_valid`,
  `Papers.«arxiv-2405.14749».distOrderMDP_reversed_order_disproof`,
  `Papers.«arxiv-2405.14749».bernoulliMeanSemideviationMDP_disproof`,
  `Papers.«arxiv-2405.14749».alphaQuantile_not_sufficient_for_upperTailCVaR_smooth`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Sections 3,
4.2, 4.3, and 5 and Appendix B.2–B.3 (`theorem:DistPolicyGrad`, `remark:Categorical-other`,
`assumption:AlphaQuantile`, `lemma:CVaRSmooth`, `section:Numerical`, `sec:setup`,
`fig:cliffwalk`, `sec:risk-comparison`, `figure:Cliffwalking_CDPG`, `sec:benchmark`,
`figure:CliffWalking_CDPG_SPG`, `corollary:AlphaQuantileCorollary`, `lemma:CVaR_Grad_Error`).

## Formalization notes

1. `theorem:DistPolicyGrad` (`root.tex:327, 794, 809-813`): reversed affine pushforward order
   `(b_{c_1 + γ c_0, γ^2})_#` fails on `distOrderMDP` (`c₀ = 0, c₁ = 1, γ = 1 / 2`).
2. `remark:Categorical-other` (`root.tex:482-492`, `L490`): un-halved `∇_θ log p^θ` numerator
   evaluates to `3 / 8` instead of the true derivative `15 / 64` on `bernoulliMeanSemiMDP` at
   `θ₀ = -Real.log 3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

universe u

/-! ### 1. Policy Divergence Metric (`sec:setup`, `sec:benchmark`) -/

section PolicyDivergence

/-- Policy trajectory divergence along a state sequence `s : Fin (T + 1) → S`:
`D(π₁, π₂) = √(∑_{t=0}^T ∑_{a ∈ A} |π₁(a ∣ s_t) - π₂(a ∣ s_t)|^2)`
(`sec:setup`, `sec:benchmark`, `figure:CliffWalking_CDPG_SPG(d)`, `root.tex:608, 631`). -/
def policyTrajDivergence {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ : S → PMF A) : ℝ :=
  Real.sqrt (∑ t : Fin (T + 1), ∑ a : A, |(π₁ (s t) a).toReal - (π₂ (s t) a).toReal| ^ 2)

lemma policyTrajDivergence_def {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ : S → PMF A) :
    policyTrajDivergence T s π₁ π₂ =
      Real.sqrt
        (∑ t : Fin (T + 1), ∑ a : A, |(π₁ (s t) a).toReal - (π₂ (s t) a).toReal| ^ 2) := by rfl

@[simp, grind =]
lemma policyTrajDivergence_apply {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ : S → PMF A) :
    policyTrajDivergence T s π₁ π₂ =
      Real.sqrt
        (∑ t : Fin (T + 1), ∑ a : A, |(π₁ (s t) a).toReal - (π₂ (s t) a).toReal| ^ 2) := by rfl

theorem policyTrajDivergence_nonneg {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ : S → PMF A) : 0 ≤ policyTrajDivergence T s π₁ π₂ := Real.sqrt_nonneg _

theorem policyTrajDivergence_self {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π : S → PMF A) : policyTrajDivergence T s π π = 0 := by simp [policyTrajDivergence_apply]

theorem policyTrajDivergence_symm {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ : S → PMF A) :
    policyTrajDivergence T s π₁ π₂ = policyTrajDivergence T s π₂ π₁ := by
  simp only [policyTrajDivergence_apply]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_; rw [abs_sub_comm]

private def policyTrajVec {S A : Type*} (T : ℕ) (s : Fin (T + 1) → S)
    (π : S → PMF A) : EuclideanSpace ℝ (Fin (T + 1) × A) :=
  WithLp.toLp 2 (fun p : Fin (T + 1) × A ↦ (π (s p.1) p.2).toReal)

private lemma norm_policyTrajVec_sub {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ : S → PMF A) :
    ‖policyTrajVec T s π₁ - policyTrajVec T s π₂‖ = policyTrajDivergence T s π₁ π₂ := by
  rw [EuclideanSpace.norm_eq, policyTrajDivergence_apply]; congr 1; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp [policyTrajVec, Real.norm_eq_abs]

theorem policyTrajDivergence_triangle {S A : Type*} [Fintype A] (T : ℕ) (s : Fin (T + 1) → S)
    (π₁ π₂ π₃ : S → PMF A) :
    policyTrajDivergence T s π₁ π₃ ≤
      policyTrajDivergence T s π₁ π₂ + policyTrajDivergence T s π₂ π₃ := by
  rw [← norm_policyTrajVec_sub, ← norm_policyTrajVec_sub, ← norm_policyTrajVec_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end PolicyDivergence

/-! ### 2. Stochastic 3 × 3 Cliffwalk MDP (`section:Numerical`, `sec:setup`) -/

section CliffwalkVerification

section LocalReturnHelpers

private lemma stateReturnMeasure_eq_sum {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    stateReturnMeasure M π s = ∑ a : A, π s a • actionReturnMeasure M π s a := by
  rw [stateReturnMeasure_eq_distStateLaw, distStateLaw_apply]

private lemma actionReturnMeasure_bellman_state {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π : S → PMF A) (s : S) (a : A) :
    actionReturnMeasure M π s a =
      ∑ s' : S, M.trans s a s' •
        affinePushforward (M.cost s a) M.gamma (stateReturnMeasure M π s') := by
  rw [actionReturnMeasure_eq_distReturnLaw M π s a]
  rw [← distBellmanOp_distReturnLaw M.trans M.cost M.gamma_nonneg M.gamma_lt_one π]
  rw [distBellmanOp_eq_sum_map_distStateLaw]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (M.trans s a s' • ·) ?_
  have hfn : (fun sa : S × A ↦ actionReturnMeasure M π sa.1 sa.2) =
      distReturnLaw M.trans M.cost M.gamma π := by
    funext sa; exact actionReturnMeasure_eq_distReturnLaw M π sa.1 sa.2
  rw [← hfn, ← stateReturnMeasure_eq_distStateLaw M π s', affinePushforward_def]
  exact congrArg (Measure.map · _) (funext fun z ↦ (affineBootstrap_apply _ _ z).symm)

private lemma stateReturnMeasure_dirac_of_absorbing {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π : S → PMF A) {sAbs : S}
    (hc : ∀ a : A, M.cost sAbs a = 0) (htr : ∀ a : A, M.trans sAbs a = PMF.pure sAbs) :
    stateReturnMeasure M π sAbs = Measure.dirac 0 := by
  classical
  have hfix : stateReturnMeasure M π sAbs =
      (stateReturnMeasure M π sAbs).map (fun z : ℝ ↦ (0 : ℝ) + M.gamma * z) := by
    have hact : ∀ a : A, actionReturnMeasure M π sAbs a =
        affinePushforward 0 M.gamma (stateReturnMeasure M π sAbs) := fun a ↦ by
      rw [actionReturnMeasure_bellman_state, htr a]
      simp [PMF.pure_apply, hc a]
    have hact_sum : stateReturnMeasure M π sAbs =
        (∑ a : A, π sAbs a) • affinePushforward 0 M.gamma (stateReturnMeasure M π sAbs) := by
      conv_lhs => rw [stateReturnMeasure_eq_sum]
      simp_rw [hact, ← Finset.sum_smul]
    have hsum1 : ∑ a : A, π sAbs a = 1 := (tsum_fintype _).symm.trans (π sAbs).tsum_coe
    conv_lhs => rw [hact_sum, hsum1, one_smul, affinePushforward_def]
    exact congrArg (Measure.map · _) (funext fun z ↦ affineBootstrap_apply _ _ z)
  have hd_le : TauCeti.wassersteinEDist 1 (stateReturnMeasure M π sAbs) (Measure.dirac 0) ≤
      ENNReal.ofReal M.gamma *
        TauCeti.wassersteinEDist 1 (stateReturnMeasure M π sAbs) (Measure.dirac 0) := by
    have hdirac : (Measure.dirac (0 : ℝ)).map (fun z : ℝ ↦ (0 : ℝ) + M.gamma * z) =
        Measure.dirac 0 := by
      rw [Measure.map_dirac' (by fun_prop)]; simp
    conv_lhs => rw [hfix, ← hdirac]
    exact wassersteinEDist_map_affine_le (stateReturnMeasure M π sAbs) (Measure.dirac 0) 0
      M.gamma_nonneg
  have hmom_s : TauCeti.HasFiniteMoment 1 (stateReturnMeasure M π sAbs) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ)
      (Metric.isBounded_Icc M.zMin M.zMax) (stateReturnMeasure_ae_mem_Icc M π sAbs)
  have hmom_0 : TauCeti.HasFiniteMoment 1 (Measure.dirac (0 : ℝ)) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ)
      (Metric.isBounded_Icc 0 0) (by rw [ae_iff]; simp)
  have hfin : TauCeti.wassersteinEDist 1 (stateReturnMeasure M π sAbs) (Measure.dirac 0) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hmom_s).1 hmom_0
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hd_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal M.gamma_nonneg] at hr
  have h0 : (TauCeti.wassersteinEDist 1
      (stateReturnMeasure M π sAbs) (Measure.dirac 0)).toReal = 0 := by
    nlinarith [M.gamma_lt_one, ENNReal.toReal_nonneg
      (a := TauCeti.wassersteinEDist 1 (stateReturnMeasure M π sAbs) (Measure.dirac 0))]
  exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _).1
    (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right hfin)

private lemma stateReturnMeasure_pure_step {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π : S → PMF A) {s s' : S} {a : A}
    (hπ : π s = PMF.pure a) (htr : M.trans s a = PMF.pure s') :
    stateReturnMeasure M π s =
      affinePushforward (M.cost s a) M.gamma (stateReturnMeasure M π s') := by
  classical
  rw [stateReturnMeasure_eq_sum, hπ]
  simp [PMF.pure_apply, actionReturnMeasure_bellman_state, htr]

private lemma affinePushforward_add (c γ : ℝ) (μ ν : Measure ℝ) :
    affinePushforward c γ (μ + ν) = affinePushforward c γ μ + affinePushforward c γ ν := by
  rw [affinePushforward_def, affinePushforward_def, affinePushforward_def]
  exact Measure.map_add _ _ (measurable_affineBootstrap c γ)

private lemma affinePushforward_smul (c γ : ℝ) (r : ℝ≥0∞) (μ : Measure ℝ) :
    affinePushforward c γ (r • μ) = r • affinePushforward c γ μ := by
  rw [affinePushforward_def, affinePushforward_def]
  exact Measure.map_smul r (measurable_affineBootstrap c γ).aemeasurable

private lemma affinePushforward_zero_gamma (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    affinePushforward c 0 μ = Measure.dirac c := by
  rw [affinePushforward_def]
  have hfn : affineBootstrap c 0 = fun _ ↦ c := funext fun z ↦ by simp [affineBootstrap_apply]
  rw [hfn, Measure.map_const, measure_univ, one_smul]

private lemma randPolicyValue_pure_act_eq {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → PMF A) {s : S} {a : A} {c γ : ℝ}
    (hπ : π s = PMF.pure a) (hc : M.cost s a = c) (hg : M.gamma = γ) :
    randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π s =
      c + γ * ∑ s' : S, (M.trans s a s').toReal *
        randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π s' := by
  classical
  have hfix := congrFun (randPolicyBellmanOp_randPolicyValue M.trans M.cost
    M.gamma_nonneg M.gamma_lt_one π).symm s
  rw [randPolicyBellmanOp_apply, hπ] at hfix
  rw [← hc, ← hg]
  simpa [PMF.pure_apply, apply_ite ENNReal.toReal, bellmanActionVal_def] using hfix

private lemma randPolicyValue_pure_step_eq {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → PMF A) {s s' : S} {a : A} {c γ : ℝ}
    (hπ : π s = PMF.pure a) (htr : M.trans s a = PMF.pure s')
    (hc : M.cost s a = c) (hg : M.gamma = γ) :
    randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π s =
      c + γ * randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π s' := by
  classical
  rw [randPolicyValue_pure_act_eq M π hπ hc hg, htr]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma upperTailCVaR_dirac (c : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    upperTailCVaR (Measure.dirac c) α = c := by
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hint : Integrable (fun x : ℝ ↦ x) (Measure.dirac c) := integrable_dirac (by simp)
  have hlo : c ≤ upperTailCVaR (Measure.dirac c) α := by
    have hm := integral_le_expectedShortfall hint ⟨hβ.1.le, hβ.2⟩
    simpa [upperTailCVaR_apply, integral_dirac] using hm
  have hhi : upperTailCVaR (Measure.dirac c) α ≤ c := by
    have hru := expectedShortfall_le_rockafellarUryasevObj hint hβ c
    rw [rockafellarUryasevObj_apply, integral_dirac] at hru
    simpa [upperTailCVaR_apply] using hru
  exact le_antisymm hhi hlo

end LocalReturnHelpers

private def binaryStatePMF {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF α :=
  PMF.ofFintype
    (fun x ↦ if x = a then ENNReal.ofReal p else if x = b then ENNReal.ofReal (1 - p) else 0)
    (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
      have hz : ∑ x ∈ (Finset.univ.erase a).erase b,
          (if x = a then ENNReal.ofReal p else if x = b then ENNReal.ofReal (1 - p) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          simp [(Finset.mem_erase.1 hx).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1]
      rw [hz, add_zero, ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl,
        ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

private lemma sum_binaryStatePMF_smul_measure {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : α → Measure ℝ) :
    ∑ x : α, binaryStatePMF a b hab p hp0 hp1 x • f x =
      ENNReal.ofReal p • f a + ENNReal.ofReal (1 - p) • f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  have hz : ∑ x ∈ (Finset.univ.erase a).erase b,
      binaryStatePMF a b hab p hp0 hp1 x • f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp [binaryStatePMF, (Finset.mem_erase.1 hx).1,
        (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1]
  rw [hz, add_zero]
  simp [binaryStatePMF, hab.symm]

private lemma sum_binaryStatePMF_toReal_mul {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : α → ℝ) :
    ∑ x : α, (binaryStatePMF a b hab p hp0 hp1 x).toReal * f x = p * f a + (1 - p) * f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  have hz : ∑ x ∈ (Finset.univ.erase a).erase b,
      (binaryStatePMF a b hab p hp0 hp1 x).toReal * f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp [binaryStatePMF, (Finset.mem_erase.1 hx).1,
        (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1]
  rw [hz, add_zero]
  simp [binaryStatePMF, hab.symm, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Binary slip distribution `(1 / 5) δ_7 + (4 / 5) δ_4` on `Fin 9`. -/
def cliffwalkSlipPMF : PMF (Fin 9) :=
  binaryStatePMF 7 4 (by decide) (1 / 5) (by norm_num) (by norm_num)

@[simp, grind =]
lemma cliffwalkSlipPMF_apply (s' : Fin 9) :
    cliffwalkSlipPMF s' =
      if s' = 7 then ENNReal.ofReal (1 / 5)
      else if s' = 4 then ENNReal.ofReal (4 / 5) else 0 := by
  change binaryStatePMF 7 4 (by decide) (1 / 5) (by norm_num) (by norm_num) s' = _
  simp only [binaryStatePMF, PMF.ofFintype_apply]
  rw [show (1 - 1 / 5 : ℝ) = 4 / 5 by norm_num]

/-- Transition kernel of the stochastic `3 × 3` Cliffwalk MDP (`Fin 9` row-major,
actions `0 = Up, 1 = Right, 2 = Down, 3 = Left`), with slip probability `1 / 5` into Cliff state
`7` (`trans 7 _ = PMF.pure 6`) and absorbing Goal `8`. -/
@[expose] def cliffwalkTrans (s : Fin 9) (a : Fin 4) : PMF (Fin 9) :=
  match s.1, a.1 with
  | 0, 1 => PMF.pure 1
  | 0, 2 => PMF.pure 3
  | 0, _ => PMF.pure 0
  | 1, 1 => PMF.pure 2
  | 1, 2 => cliffwalkSlipPMF
  | 1, 3 => PMF.pure 0
  | 1, _ => PMF.pure 1
  | 2, 2 => PMF.pure 5
  | 2, 3 => PMF.pure 1
  | 2, _ => PMF.pure 2
  | 3, 0 => PMF.pure 0
  | 3, 1 => cliffwalkSlipPMF
  | 3, 2 => PMF.pure 6
  | 3, _ => PMF.pure 3
  | 4, 0 => PMF.pure 1
  | 4, 1 => PMF.pure 5
  | 4, 2 => PMF.pure 7
  | 4, _ => PMF.pure 3
  | 5, 0 => PMF.pure 2
  | 5, 2 => PMF.pure 8
  | 5, 3 => cliffwalkSlipPMF
  | 5, _ => PMF.pure 5
  | 6, 0 => PMF.pure 3
  | 6, 1 => PMF.pure 7
  | 6, _ => PMF.pure 6
  | 7, _ => PMF.pure 6
  | _, _ => PMF.pure 8

/-- Stochastic `3 × 3` Cliffwalk MDP (`section:Numerical`, `sec:setup`, `fig:cliffwalk`,
`root.tex:591-599`) encoded as a `FiniteMDP (Fin 9) (Fin 4)` with `γ = 19 / 20`,
`cMin = 0`, `cMax = 30`, state `7` (Cliff) incurring cost `30` and resetting to `6` (Start),
state `8` (Goal) absorbing with cost `0`, and all non-cliff non-goal states incurring cost `10`. -/
@[expose] def cliffwalkMDP : FiniteMDP (Fin 9) (Fin 4) where
  trans := cliffwalkTrans
  cost s _ := if s = 8 then 0 else if s = 7 then 30 else 10
  gamma := 19 / 20; cMin := 0; cMax := 30
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cost_mem_Icc s _ := by fin_cases s <;> constructor <;> norm_num

lemma cliffwalkMDP_trans (s : Fin 9) (a : Fin 4) :
    cliffwalkMDP.trans s a = cliffwalkTrans s a := rfl
lemma cliffwalkMDP_cost (s : Fin 9) (a : Fin 4) :
    cliffwalkMDP.cost s a = if s = 8 then 0 else if s = 7 then 30 else 10 := rfl
lemma cliffwalkMDP_gamma : cliffwalkMDP.gamma = 19 / 20 := rfl
lemma cliffwalkMDP_cMin : cliffwalkMDP.cMin = 0 := rfl
lemma cliffwalkMDP_cMax : cliffwalkMDP.cMax = 30 := rfl
lemma cliffwalkMDP_zMin : cliffwalkMDP.zMin = 0 := by rw [FiniteMDP.zMin_def]; simp [cliffwalkMDP]
lemma cliffwalkMDP_zMax : cliffwalkMDP.zMax = 600 := by
  rw [FiniteMDP.zMax_def]; simp [cliffwalkMDP]; norm_num

lemma cliffwalkMDP_absorbing_eight (a : Fin 4) :
    cliffwalkMDP.cost 8 a = 0 ∧ cliffwalkMDP.trans 8 a = PMF.pure 8 :=
  ⟨by simp [cliffwalkMDP], by fin_cases a <;> rfl⟩

lemma cliffwalkMDP_trans_seven (a : Fin 4) : cliffwalkMDP.trans 7 a = PMF.pure 6 := by
  fin_cases a <;> rfl

/-- Safe path deterministic policy (`6 → 3 → 0 → 1 → 2 → 5 → 8`, blue trajectory in
`fig:cliffwalk`, `root.tex:591-599`). -/
@[expose] def cliffwalkSafePolicy : Fin 9 → PMF (Fin 4)
  | 0 => PMF.pure 1
  | 1 => PMF.pure 1
  | 2 => PMF.pure 2
  | 3 => PMF.pure 0
  | 4 => PMF.pure 1
  | 5 => PMF.pure 2
  | 6 => PMF.pure 0
  | 7 => PMF.pure 0
  | 8 => PMF.pure 0

lemma cliffwalkSafePolicy_values :
    cliffwalkSafePolicy 0 = PMF.pure 1 ∧ cliffwalkSafePolicy 1 = PMF.pure 1 ∧
    cliffwalkSafePolicy 2 = PMF.pure 2 ∧ cliffwalkSafePolicy 3 = PMF.pure 0 ∧
    cliffwalkSafePolicy 4 = PMF.pure 1 ∧ cliffwalkSafePolicy 5 = PMF.pure 2 ∧
    cliffwalkSafePolicy 6 = PMF.pure 0 ∧ cliffwalkSafePolicy 7 = PMF.pure 0 ∧
    cliffwalkSafePolicy 8 = PMF.pure 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shortest path deterministic policy (`6 → 3 → 4 → 5 → 8`, red trajectory in
`fig:cliffwalk`, `root.tex:591-599`), differing from `cliffwalkSafePolicy` solely at state `3`
(`Right` vs `Up`). -/
@[expose] def cliffwalkShortestPolicy : Fin 9 → PMF (Fin 4)
  | 3 => PMF.pure 1
  | s => cliffwalkSafePolicy s

lemma cliffwalkShortestPolicy_three : cliffwalkShortestPolicy 3 = PMF.pure 1 := rfl

lemma cliffwalkShortestPolicy_ne_three {s : Fin 9} (hs : s ≠ 3) :
    cliffwalkShortestPolicy s = cliffwalkSafePolicy s := by
  fin_cases s <;> simp_all [cliffwalkShortestPolicy, cliffwalkSafePolicy]

/-- Direct-reset `FiniteMDP` collapsing the Cliff `7` reset into `(3, Right)` (`root.tex:591-599`),
where slipping at `(3, Right)` resets directly to `6` with expected stage cost
`(1 / 5) * 30 + (4 / 5) * 10 = 14`. -/
def cliffwalkBellmanMDP : FiniteMDP (Fin 9) (Fin 4) where
  trans s a :=
    if s = 3 ∧ a = 1 then
      binaryStatePMF 6 4 (by decide) (1 / 5) (by norm_num) (by norm_num)
    else cliffwalkMDP.trans s a
  cost s a :=
    if s = 3 ∧ a = 1 then 14 else cliffwalkMDP.cost s a
  gamma := 19 / 20; cMin := 0; cMax := 30
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cost_mem_Icc s a := by
    by_cases h : s = 3 ∧ a = 1
    · simp only [h, and_self, ↓reduceIte]; constructor <;> norm_num
    · simp only [h, ↓reduceIte]; exact cliffwalkMDP.cost_mem_Icc s a

lemma cliffwalkBellmanMDP_cost (s : Fin 9) (a : Fin 4) :
    cliffwalkBellmanMDP.cost s a = if s = 3 ∧ a = 1 then 14 else cliffwalkMDP.cost s a := by
  rfl
lemma cliffwalkBellmanMDP_gamma : cliffwalkBellmanMDP.gamma = 19 / 20 := by rfl
lemma cliffwalkBellmanMDP_trans_ne {s : Fin 9} {a : Fin 4} (h : ¬(s = 3 ∧ a = 1)) :
    cliffwalkBellmanMDP.trans s a = cliffwalkMDP.trans s a := by
  simp only [cliffwalkBellmanMDP, h, ↓reduceIte]

/-- Exact Dirac return distribution `δ_{84770595 / 1600000}` (`= 52.981621875`) along the safe
path from Start state `6`. -/
theorem stateReturnMeasure_cliffwalk_safe_six :
    stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 6 =
      Measure.dirac (84770595 / 1600000) := by
  have h8 : stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 8 = Measure.dirac 0 :=
    stateReturnMeasure_dirac_of_absorbing cliffwalkMDP cliffwalkSafePolicy
      (fun a ↦ by simp [cliffwalkMDP]) (fun a ↦ by fin_cases a <;> rfl)
  have h5 : stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 5 = Measure.dirac 10 := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkSafePolicy (s := 5) (s' := 8) (a := 2)
      rfl rfl, h8, affinePushforward_dirac]; simp [cliffwalkMDP, affineBootstrap_apply]
  have h2 : stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 2 =
      Measure.dirac (10 + (19 / 20 : ℝ) * 10) := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkSafePolicy (s := 2) (s' := 5) (a := 2)
      rfl rfl, h5, affinePushforward_dirac]; simp [cliffwalkMDP, affineBootstrap_apply]
  have h1 : stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 1 =
      Measure.dirac (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * 10)) := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkSafePolicy (s := 1) (s' := 2) (a := 1)
      rfl rfl, h2, affinePushforward_dirac]; simp [cliffwalkMDP, affineBootstrap_apply]
  have h0 : stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 0 =
      Measure.dirac (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * 10))) := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkSafePolicy (s := 0) (s' := 1) (a := 1)
      rfl rfl, h1, affinePushforward_dirac]; simp [cliffwalkMDP, affineBootstrap_apply]
  have h3 : stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 3 =
      Measure.dirac (10 + (19 / 20 : ℝ) *
        (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * 10)))) := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkSafePolicy (s := 3) (s' := 0) (a := 0)
      rfl rfl, h0, affinePushforward_dirac]; simp [cliffwalkMDP, affineBootstrap_apply]
  rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkSafePolicy (s := 6) (s' := 3) (a := 0)
    rfl rfl, h3, affinePushforward_dirac]
  simp only [cliffwalkMDP, affineBootstrap_apply]; norm_num

/-- Exact expected cost `84770595 / 1600000` (`= 52.981621875`) of `cliffwalkSafePolicy` at
Start state `6`. -/
theorem randPolicyValue_cliffwalk_safe_six :
    randPolicyValue cliffwalkMDP.trans cliffwalkMDP.cost cliffwalkMDP.gamma_nonneg
      cliffwalkMDP.gamma_lt_one cliffwalkSafePolicy 6 = 84770595 / 1600000 := by
  rw [← integral_stateReturnRV_eq_randPolicyValue, stateReturnMeasure_cliffwalk_safe_six,
    integral_dirac]

/-- Exact expected cost `84770595 / 1600000` of `cliffwalkSafePolicy` on `cliffwalkBellmanMDP`. -/
theorem randPolicyValue_cliffwalkBellman_safe_six :
    randPolicyValue cliffwalkBellmanMDP.trans cliffwalkBellmanMDP.cost
      cliffwalkBellmanMDP.gamma_nonneg cliffwalkBellmanMDP.gamma_lt_one
      cliffwalkSafePolicy 6 = 84770595 / 1600000 := by
  have h8 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 8) (s' := 8)
    (a := 0) (c := 0) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have h5 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 5) (s' := 8)
    (a := 2) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have h2 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 2) (s' := 5)
    (a := 2) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have h1 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 1) (s' := 2)
    (a := 1) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have h0 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 0) (s' := 1)
    (a := 1) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have h3 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 3) (s' := 0)
    (a := 0) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have h6 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkSafePolicy (s := 6) (s' := 3)
    (a := 0) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  linarith

/-- Exact CVaR at `α = 1 / 10` for `cliffwalkSafePolicy` from Start state `6` on `cliffwalkMDP`
equals `84770595 / 1600000` (`= 52.981621875`, `root.tex:591-592`, `fig:cliffwalk`). -/
theorem upperTailCVaR_cliffwalk_safe_six :
    upperTailCVaR (stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 6) (1 / 10) =
      84770595 / 1600000 := by
  rw [stateReturnMeasure_cliffwalk_safe_six]; exact upperTailCVaR_dirac _ ⟨by norm_num, by norm_num⟩

/-- Two-decimal enclosure verifying `upperTailCVaR` of the Safe policy at `α = 1 / 10` on
`cliffwalkMDP` lies in `(52.98, 52.99)` (`root.tex:591-592`, `fig:cliffwalk`). -/
theorem upperTailCVaR_cliffwalk_safe_six_mem_Ioo :
    upperTailCVaR (stateReturnMeasure cliffwalkMDP cliffwalkSafePolicy 6) (1 / 10) ∈
      Set.Ioo (52.98 : ℝ) 52.99 := by
  rw [upperTailCVaR_cliffwalk_safe_six]; constructor <;> norm_num

/-- Exact direct-reset Bellman equations for `cliffwalkShortestPolicy` on `cliffwalkBellmanMDP`
(`root.tex:591-599`, `fig:cliffwalk`). -/
theorem randPolicyValue_cliffwalkBellman_shortest_eqns :
    let v := randPolicyValue cliffwalkBellmanMDP.trans cliffwalkBellmanMDP.cost
      cliffwalkBellmanMDP.gamma_nonneg cliffwalkBellmanMDP.gamma_lt_one cliffwalkShortestPolicy
    v 6 = 10 + (19 / 20 : ℝ) * v 3 ∧
      v 3 = (1 / 5 : ℝ) * (30 + (19 / 20 : ℝ) * v 6) +
        (4 / 5 : ℝ) * (10 + (19 / 20 : ℝ) * v 4) ∧
      v 4 = 10 + (19 / 20 : ℝ) * v 5 ∧
      v 5 = 10 + (19 / 20 : ℝ) * v 8 ∧
      v 8 = 0 := by
  intro v
  have hv6 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkShortestPolicy
    (s := 6) (s' := 3) (a := 0) (c := 10) (γ := 19 / 20) rfl rfl
    (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have hv4 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkShortestPolicy
    (s := 4) (s' := 5) (a := 1) (c := 10) (γ := 19 / 20) rfl rfl
    (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have hv5 := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkShortestPolicy
    (s := 5) (s' := 8) (a := 2) (c := 10) (γ := 19 / 20) rfl rfl
    (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have hv8_step := randPolicyValue_pure_step_eq cliffwalkBellmanMDP cliffwalkShortestPolicy
    (s := 8) (s' := 8) (a := 0) (c := 0) (γ := 19 / 20) rfl rfl
    (by simp [cliffwalkBellmanMDP, cliffwalkMDP]) rfl
  have hv8 : v 8 = 0 := by dsimp [v] at hv8_step ⊢; linarith
  have hv3 : v 3 = (1 / 5 : ℝ) * (30 + (19 / 20 : ℝ) * v 6) +
      (4 / 5 : ℝ) * (10 + (19 / 20 : ℝ) * v 4) := by
    have h3 := randPolicyValue_pure_act_eq cliffwalkBellmanMDP cliffwalkShortestPolicy
      (s := 3) (a := 1) (c := 14) (γ := 19 / 20) rfl
      (by simp [cliffwalkBellmanMDP]) rfl
    have htr31 : cliffwalkBellmanMDP.trans 3 1 =
        binaryStatePMF 6 4 (by decide) (1 / 5) (by norm_num) (by norm_num) := by
      simp [cliffwalkBellmanMDP]
    conv_rhs at h3 => rw [htr31, sum_binaryStatePMF_toReal_mul]
    change v 3 = 14 + 19 / 20 * (1 / 5 * v 6 + (1 - 1 / 5) * v 4) at h3
    linarith
  exact ⟨hv6, hv3, hv4, hv5, hv8⟩

/-- Explicit solution `v 6 = 74758 / 1639` (`≈ 45.6119585`) of the `cliffwalkBellmanMDP`
Bellman equations (`root.tex:591-599`, `fig:cliffwalk`), strictly below the safe policy expected
cost `84770595 / 1600000`. -/
theorem randPolicyValue_cliffwalkBellman_shortest_six :
    randPolicyValue cliffwalkBellmanMDP.trans cliffwalkBellmanMDP.cost
      cliffwalkBellmanMDP.gamma_nonneg cliffwalkBellmanMDP.gamma_lt_one
      cliffwalkShortestPolicy 6 = 74758 / 1639 := by
  obtain ⟨h6, h3, h4, h5, h8⟩ := randPolicyValue_cliffwalkBellman_shortest_eqns; linarith

theorem randPolicyValue_cliffwalkBellman_shortest_lt_safe :
    randPolicyValue cliffwalkBellmanMDP.trans cliffwalkBellmanMDP.cost
      cliffwalkBellmanMDP.gamma_nonneg cliffwalkBellmanMDP.gamma_lt_one
      cliffwalkShortestPolicy 6 <
      randPolicyValue cliffwalkBellmanMDP.trans cliffwalkBellmanMDP.cost
        cliffwalkBellmanMDP.gamma_nonneg cliffwalkBellmanMDP.gamma_lt_one
        cliffwalkSafePolicy 6 := by
  rw [randPolicyValue_cliffwalkBellman_shortest_six, randPolicyValue_cliffwalkBellman_safe_six]
  norm_num

/-- Explicit expected cost `519920 / 11047` (`≈ 47.06436`) on the state-cost `cliffwalkMDP`
(where slipping passes through Cliff state `7` before returning to `6`), also strictly below the
safe policy expected cost `84770595 / 1600000`. -/
theorem randPolicyValue_cliffwalk_shortest_six :
    randPolicyValue cliffwalkMDP.trans cliffwalkMDP.cost cliffwalkMDP.gamma_nonneg
      cliffwalkMDP.gamma_lt_one cliffwalkShortestPolicy 6 = 519920 / 11047 := by
  have hv8 := randPolicyValue_pure_step_eq cliffwalkMDP cliffwalkShortestPolicy
    (s := 8) (s' := 8) (a := 0) (c := 0) (γ := 19 / 20) rfl rfl (by simp [cliffwalkMDP]) rfl
  have hv5 := randPolicyValue_pure_step_eq cliffwalkMDP cliffwalkShortestPolicy
    (s := 5) (s' := 8) (a := 2) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkMDP]) rfl
  have hv4 := randPolicyValue_pure_step_eq cliffwalkMDP cliffwalkShortestPolicy
    (s := 4) (s' := 5) (a := 1) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkMDP]) rfl
  have hv7 := randPolicyValue_pure_step_eq cliffwalkMDP cliffwalkShortestPolicy
    (s := 7) (s' := 6) (a := 0) (c := 30) (γ := 19 / 20) rfl rfl (by simp [cliffwalkMDP]) rfl
  have hv6 := randPolicyValue_pure_step_eq cliffwalkMDP cliffwalkShortestPolicy
    (s := 6) (s' := 3) (a := 0) (c := 10) (γ := 19 / 20) rfl rfl (by simp [cliffwalkMDP]) rfl
  have hv3 := randPolicyValue_pure_act_eq cliffwalkMDP cliffwalkShortestPolicy
    (s := 3) (a := 1) (c := 10) (γ := 19 / 20) rfl (by simp [cliffwalkMDP]) rfl
  have htr31 : cliffwalkMDP.trans 3 1 =
      binaryStatePMF 7 4 (by decide) (1 / 5) (by norm_num) (by norm_num) := rfl
  conv_rhs at hv3 => rw [htr31, sum_binaryStatePMF_toReal_mul]
  linarith

theorem randPolicyValue_cliffwalk_shortest_lt_safe :
    randPolicyValue cliffwalkMDP.trans cliffwalkMDP.cost cliffwalkMDP.gamma_nonneg
      cliffwalkMDP.gamma_lt_one cliffwalkShortestPolicy 6 <
      randPolicyValue cliffwalkMDP.trans cliffwalkMDP.cost cliffwalkMDP.gamma_nonneg
        cliffwalkMDP.gamma_lt_one cliffwalkSafePolicy 6 := by
  rw [randPolicyValue_cliffwalk_shortest_six, randPolicyValue_cliffwalk_safe_six]; norm_num

private def cliffwalkSlipMap (z : ℝ) : ℝ :=
  10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * (30 + (19 / 20 : ℝ) * z))

private lemma measurable_cliffwalkSlipMap : Measurable cliffwalkSlipMap := by
  change Measurable fun z : ℝ ↦
    10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * (30 + (19 / 20 : ℝ) * z))
  fun_prop

private lemma cliffwalkSlipMap_mono : Monotone cliffwalkSlipMap := fun x y hxy ↦ by
  dsimp only [cliffwalkSlipMap]; linarith

/-- Exact one-step renewal equation satisfied by `stateReturnMeasure cliffwalkMDP
cliffwalkShortestPolicy 6`. -/
theorem stateReturnMeasure_cliffwalk_shortest_renewal :
    stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6 =
      ENNReal.ofReal (4 / 5) • Measure.dirac (59358 / 1600) +
        ENNReal.ofReal (1 / 5) •
          (stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6).map
            (fun z : ℝ ↦
              10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * (30 + (19 / 20 : ℝ) * z))) := by
  let μ := stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6
  change μ = ENNReal.ofReal (4 / 5) • Measure.dirac (59358 / 1600) +
    ENNReal.ofReal (1 / 5) • μ.map cliffwalkSlipMap
  have h8 : stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 8 = Measure.dirac 0 :=
    stateReturnMeasure_dirac_of_absorbing cliffwalkMDP cliffwalkShortestPolicy
      (fun a ↦ by simp [cliffwalkMDP]) (fun a ↦ by fin_cases a <;> rfl)
  have h5 : stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 5 = Measure.dirac 10 := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkShortestPolicy
      (s := 5) (s' := 8) (a := 2) rfl rfl, h8, affinePushforward_dirac]
    simp [cliffwalkMDP, affineBootstrap_apply]
  have h4 : stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 4 =
      Measure.dirac (10 + (19 / 20 : ℝ) * 10) := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkShortestPolicy
      (s := 4) (s' := 5) (a := 1) rfl rfl, h5, affinePushforward_dirac]
    simp [cliffwalkMDP, affineBootstrap_apply]
  have h7 : stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 7 =
      affinePushforward 30 (19 / 20) μ := by
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkShortestPolicy (s := 7) (s' := 6)
      (a := 0) rfl rfl]; simp [cliffwalkMDP, μ]
  have h3 : stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 3 =
      ENNReal.ofReal (1 / 5) • affinePushforward 10 (19 / 20)
        (affinePushforward 30 (19 / 20) μ) +
      ENNReal.ofReal (4 / 5) • Measure.dirac (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * 10)) := by
    rw [stateReturnMeasure_eq_sum]
    have hπ3 : cliffwalkShortestPolicy 3 = PMF.pure 1 := rfl
    rw [hπ3]
    simp only [PMF.pure_apply, Fin.sum_univ_four, Fin.isValue, zero_ne_one, ↓reduceIte, zero_smul,
      zero_add, one_smul, Fin.reduceEq, add_zero]
    rw [actionReturnMeasure_bellman_state]
    have htr31 : cliffwalkMDP.trans 3 1 =
        binaryStatePMF 7 4 (by decide) (1 / 5) (by norm_num) (by norm_num) := rfl
    rw [htr31, sum_binaryStatePMF_smul_measure, h7, h4, affinePushforward_dirac]
    simp only [cliffwalkMDP, affineBootstrap_apply, Fin.reduceEq, ↓reduceIte]
    rw [show (1 - 1 / 5 : ℝ) = 4 / 5 by norm_num]
  have h6 : μ = affinePushforward 10 (19 / 20)
      (stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 3) := by
    dsimp only [μ]
    rw [stateReturnMeasure_pure_step cliffwalkMDP cliffwalkShortestPolicy (s := 6) (s' := 3)
      (a := 0) rfl rfl]; simp [cliffwalkMDP]
  conv_lhs =>
    rw [h6, h3, affinePushforward_add, affinePushforward_smul, affinePushforward_smul,
      affinePushforward_dirac]
  have hr0 : affineBootstrap 10 (19 / 20) (10 + (19 / 20 : ℝ) * (10 + (19 / 20 : ℝ) * 10)) =
      (59358 / 1600 : ℝ) := by rw [affineBootstrap_apply]; norm_num
  have hcomp : affinePushforward 10 (19 / 20)
      (affinePushforward 10 (19 / 20) (affinePushforward 30 (19 / 20) μ)) =
      μ.map cliffwalkSlipMap := by
    rw [affinePushforward_def, affinePushforward_def, affinePushforward_def,
      Measure.map_map (measurable_affineBootstrap _ _) (measurable_affineBootstrap _ _),
      Measure.map_map ((measurable_affineBootstrap _ _).comp (measurable_affineBootstrap _ _))
        (measurable_affineBootstrap _ _)]
    congr 1; ext z; simp [cliffwalkSlipMap, affineBootstrap_apply]
  rw [hr0, hcomp, add_comm]

private lemma cliffwalk_shortest_unroll :
    stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6 =
      ENNReal.ofReal (4 / 5) • Measure.dirac (59358 / 1600 : ℝ) +
        (ENNReal.ofReal (4 / 25) • Measure.dirac (cliffwalkSlipMap (59358 / 1600)) +
          ENNReal.ofReal (1 / 25) •
            (stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6).map
              (cliffwalkSlipMap ∘ cliffwalkSlipMap)) := by
  have hren : stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6 =
      ENNReal.ofReal (4 / 5) • Measure.dirac (59358 / 1600 : ℝ) +
        ENNReal.ofReal (1 / 5) •
          (stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6).map cliffwalkSlipMap :=
    stateReturnMeasure_cliffwalk_shortest_renewal
  conv_lhs => rw [hren]
  conv_lhs =>
    arg 2; arg 2; arg 2
    rw [hren]
  rw [Measure.map_add _ _ measurable_cliffwalkSlipMap,
    Measure.map_smul _ measurable_cliffwalkSlipMap.aemeasurable,
    Measure.map_smul _ measurable_cliffwalkSlipMap.aemeasurable,
    Measure.map_dirac' measurable_cliffwalkSlipMap,
    Measure.map_map measurable_cliffwalkSlipMap measurable_cliffwalkSlipMap,
    smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Two-step unrolling tail-event bounds for `stateReturnMeasure cliffwalkMDP
cliffwalkShortestPolicy 6` (`r₀ = 59358 / 1600` a.s., `r₁ = 23034119 / 320000` on measure `1 / 5`,
`r₂ = 385 / 10 + (19 / 20)^2 * r₁` on measure `1 / 25`). -/
theorem stateReturnMeasure_cliffwalk_shortest_twoStep_bounds :
    let μ := stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6
    let r₀ : ℝ := 59358 / 1600
    let r₁ : ℝ := 23034119 / 320000
    let r₂ : ℝ := 385 / 10 + (19 / 20) ^ 2 * r₁
    (∀ᵐ z ∂μ, r₀ ≤ z) ∧
      μ {z | r₁ ≤ z} = ENNReal.ofReal (1 / 5) ∧
      μ {z | r₂ ≤ z} = ENNReal.ofReal (1 / 25) := by
  intro μ r₀ r₁ r₂
  have hren : μ = ENNReal.ofReal (4 / 5) • Measure.dirac r₀ +
      ENNReal.ofReal (1 / 5) • μ.map cliffwalkSlipMap :=
    stateReturnMeasure_cliffwalk_shortest_renewal
  have hsupp : ∀ᵐ z ∂μ, 0 ≤ z :=
    (stateReturnMeasure_ae_mem_Icc cliffwalkMDP cliffwalkShortestPolicy 6).mono fun z hz ↦ by
      rw [cliffwalkMDP_zMin] at hz; exact hz.1
  have hae_r0 : ∀ᵐ z ∂μ, r₀ ≤ z := by
    rw [ae_iff]
    have hlt_eq : {z : ℝ | ¬ r₀ ≤ z} = {z : ℝ | z < r₀} := Set.ext fun _ ↦ not_le
    have hS : MeasurableSet {z : ℝ | z < r₀} := measurableSet_lt measurable_id measurable_const
    rw [hlt_eq]
    have hm : μ {z | z < r₀} =
        ENNReal.ofReal (4 / 5) * Measure.dirac r₀ {z | z < r₀} +
        ENNReal.ofReal (1 / 5) * (μ.map cliffwalkSlipMap) {z | z < r₀} := by
      conv_lhs => rw [hren]
      simp [smul_eq_mul]
    have hdir : Measure.dirac r₀ {z | z < r₀} = 0 := by
      rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem (by simp)]
    have hmap : (μ.map cliffwalkSlipMap) {z | z < r₀} = 0 := by
      rw [Measure.map_apply measurable_cliffwalkSlipMap hS, ← hlt_eq]
      change μ {z | ¬ r₀ ≤ cliffwalkSlipMap z} = 0
      rw [← ae_iff]
      filter_upwards [hsupp] with z hz
      simp only [cliffwalkSlipMap, r₀]; linarith
    rw [hm, hdir, hmap, mul_zero, mul_zero, add_zero]
  have hunroll : μ = ENNReal.ofReal (4 / 5) • Measure.dirac r₀ +
      (ENNReal.ofReal (4 / 25) • Measure.dirac (cliffwalkSlipMap r₀) +
        ENNReal.ofReal (1 / 25) • μ.map (cliffwalkSlipMap ∘ cliffwalkSlipMap)) :=
    cliffwalk_shortest_unroll
  have hT_ge_r1 : r₁ ≤ cliffwalkSlipMap r₀ := by dsimp only [cliffwalkSlipMap, r₀, r₁]; norm_num
  have hTT_ge_r2 : r₂ ≤ cliffwalkSlipMap (cliffwalkSlipMap r₀) := by
    dsimp only [cliffwalkSlipMap, r₀, r₁, r₂]; norm_num
  have htail_one : ∀ (c : ℝ), (r₁ ≤ c ∧ c ≤ r₂) →
      (μ.map (cliffwalkSlipMap ∘ cliffwalkSlipMap)) {z | c ≤ z} = 1 := by
    intro c ⟨_, hcr2⟩
    have hS : MeasurableSet {z : ℝ | c ≤ z} := measurableSet_le measurable_const measurable_id
    rw [Measure.map_apply (measurable_cliffwalkSlipMap.comp measurable_cliffwalkSlipMap) hS,
      ← measure_univ (μ := μ)]
    refine measure_congr (Filter.Eventually.mono hae_r0 fun z hz ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
    exact hcr2.trans (hTT_ge_r2.trans (cliffwalkSlipMap_mono (cliffwalkSlipMap_mono hz)))
  have hr1_eq : μ {z | r₁ ≤ z} = ENNReal.ofReal (1 / 5) := by
    have hS : MeasurableSet {z : ℝ | r₁ ≤ z} := measurableSet_le measurable_const measurable_id
    conv_lhs => rw [hunroll]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    have h0 : ¬ r₁ ≤ r₀ := by dsimp only [r₀, r₁]; norm_num
    have hm1 := htail_one r₁ ⟨le_rfl, by dsimp only [r₁, r₂]; norm_num⟩
    rw [Set.indicator_of_notMem h0, Set.indicator_of_mem hT_ge_r1, hm1]
    simp only [Pi.one_apply, mul_zero, zero_add, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hr2_eq : μ {z | r₂ ≤ z} = ENNReal.ofReal (1 / 25) := by
    have hS : MeasurableSet {z : ℝ | r₂ ≤ z} := measurableSet_le measurable_const measurable_id
    conv_lhs => rw [hunroll]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    have h0 : ¬ r₂ ≤ r₀ := by dsimp only [r₀, r₂, r₁]; norm_num
    have h1 : ¬ r₂ ≤ cliffwalkSlipMap r₀ := by
      dsimp only [cliffwalkSlipMap, r₀, r₁, r₂]; norm_num
    have hm2 := htail_one r₂ ⟨by dsimp only [r₁, r₂]; norm_num, le_rfl⟩
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, hm2]; simp
  exact ⟨hae_r0, hr1_eq, hr2_eq⟩

/-- Lower bound `upperTailCVaR (stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6)
(1 / 10) ≥ 676594505 / 8000000 > 74.14` via Rockafellar–Uryasev (`root.tex:591-599, 611-626`,
`fig:cliffwalk`, `figure:Cliffwalking_CDPG`). -/
theorem upperTailCVaR_cliffwalk_shortest_six_ge :
    upperTailCVaR (stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6) (1 / 10) ≥
        676594505 / 8000000 ∧
      (676594505 / 8000000 : ℝ) > 74.14 := by
  let μ := stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6
  let r₀ : ℝ := 59358 / 1600
  let r₁ : ℝ := 23034119 / 320000
  let r₂ : ℝ := 385 / 10 + (19 / 20) ^ 2 * r₁
  have hae_r0 : ∀ᵐ z ∂μ, r₀ ≤ z := stateReturnMeasure_cliffwalk_shortest_twoStep_bounds.1
  have hunroll : μ = ENNReal.ofReal (4 / 5) • Measure.dirac r₀ +
      (ENNReal.ofReal (4 / 25) • Measure.dirac (cliffwalkSlipMap r₀) +
        ENNReal.ofReal (1 / 25) • μ.map (cliffwalkSlipMap ∘ cliffwalkSlipMap)) :=
    cliffwalk_shortest_unroll
  have hT_ge_r1 : r₁ ≤ cliffwalkSlipMap r₀ := by dsimp only [cliffwalkSlipMap, r₀, r₁]; norm_num
  have hTT_ge_r2 : r₂ ≤ cliffwalkSlipMap (cliffwalkSlipMap r₀) := by
    dsimp only [cliffwalkSlipMap, r₀, r₁, r₂]; norm_num
  have hru : upperTailCVaR μ (1 / 10) =
      sInf (Set.range fun t : ℝ ↦ t + (1 / 10 : ℝ)⁻¹ * ∫ z, max (z - t) 0 ∂μ) :=
    upperTailCVaR_eq_sInf_rockafellarUryasev
      (integrable_id_stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6)
      ⟨by norm_num, by norm_num⟩
  have hlb : (676594505 / 8000000 : ℝ) ≤ upperTailCVaR μ (1 / 10) := by
    rw [hru]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have hμ_int : Integrable (fun z : ℝ ↦ max (z - t) 0) μ :=
      ((integrable_id_stateReturnMeasure cliffwalkMDP cliffwalkShortestPolicy 6).sub
        (integrable_const t)).pos_part
    have hdir0_int : Integrable (fun z : ℝ ↦ max (z - t) 0)
        (ENNReal.ofReal (4 / 5) • Measure.dirac r₀) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hdir1_int : Integrable (fun z : ℝ ↦ max (z - t) 0)
        (ENNReal.ofReal (4 / 25) • Measure.dirac (cliffwalkSlipMap r₀)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hmap2_int : Integrable (fun z : ℝ ↦ max (z - t) 0)
        (μ.map (cliffwalkSlipMap ∘ cliffwalkSlipMap)) := by
      have hint2 : Integrable (fun z : ℝ ↦ max (z - t) 0) (ENNReal.ofReal (1 / 25) •
          μ.map (cliffwalkSlipMap ∘ cliffwalkSlipMap)) := by
        have hsum_int : Integrable (fun z : ℝ ↦ max (z - t) 0)
            (ENNReal.ofReal (4 / 5) • Measure.dirac r₀ +
              (ENNReal.ofReal (4 / 25) • Measure.dirac (cliffwalkSlipMap r₀) +
                ENNReal.ofReal (1 / 25) • μ.map (cliffwalkSlipMap ∘ cliffwalkSlipMap))) :=
          hunroll ▸ hμ_int
        exact ((integrable_add_measure.mp ((integrable_add_measure.mp hsum_int).2)).2)
      exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp hint2
    have hsplit : ∫ z, max (z - t) 0 ∂μ =
        (4 / 5 : ℝ) * max (r₀ - t) 0 + (4 / 25 : ℝ) * max (cliffwalkSlipMap r₀ - t) 0 +
          (1 / 25 : ℝ) * ∫ z, max (cliffwalkSlipMap (cliffwalkSlipMap z) - t) 0 ∂μ := by
      conv_lhs => rw [hunroll]
      rw [integral_add_measure hdir0_int (hdir1_int.add_measure
        (hmap2_int.smul_measure ENNReal.ofReal_ne_top)),
        integral_add_measure hdir1_int (hmap2_int.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac,
        integral_map (measurable_cliffwalkSlipMap.comp measurable_cliffwalkSlipMap).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 5),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 25),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 25), Function.comp_apply]
      ring
    have hmap2_ge : max (r₂ - t) 0 ≤
        ∫ z, max (cliffwalkSlipMap (cliffwalkSlipMap z) - t) 0 ∂μ := by
      have hint_comp : Integrable (fun z : ℝ ↦ max (cliffwalkSlipMap (cliffwalkSlipMap z) - t) 0)
          μ :=
        (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
          (measurable_cliffwalkSlipMap.comp measurable_cliffwalkSlipMap).aemeasurable).mp
          hmap2_int
      have hm := integral_mono_ae (integrable_const (max (r₂ - t) 0)) hint_comp ?_
      · simpa using hm
      · filter_upwards [hae_r0] with z hz
        exact max_le_max_right 0 (sub_le_sub_right (hTT_ge_r2.trans
          (cliffwalkSlipMap_mono (cliffwalkSlipMap_mono hz))) t)
    have hterm1 : max (r₁ - t) 0 ≤ max (cliffwalkSlipMap r₀ - t) 0 :=
      max_le_max_right 0 (sub_le_sub_right hT_ge_r1 t)
    have hint_ge : (4 / 25 : ℝ) * max (r₁ - t) 0 + (1 / 25 : ℝ) * max (r₂ - t) 0 ≤
        ∫ z, max (z - t) 0 ∂μ := by
      rw [hsplit]
      have h0 : 0 ≤ (4 / 5 : ℝ) * max (r₀ - t) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
      linarith [mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 4 / 25),
        mul_le_mul_of_nonneg_left hmap2_ge (by norm_num : (0 : ℝ) ≤ 1 / 25)]
    have hval_ge : (676594505 / 8000000 : ℝ) ≤
        t + (1 / 10 : ℝ)⁻¹ * ((4 / 25 : ℝ) * max (r₁ - t) 0 + (1 / 25 : ℝ) * max (r₂ - t) 0) := by
      dsimp only [r₁, r₂]
      rcases le_total t r₁ with h1 | h1
      · have h2 : t ≤ r₂ := h1.trans (by dsimp only [r₁, r₂]; norm_num)
        rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2)]
        dsimp only [r₁] at h1; linarith
      · rw [max_eq_right (sub_nonpos.mpr h1)]
        rcases le_total t r₂ with h2 | h2
        · rw [max_eq_left (sub_nonneg.mpr h2)]
          dsimp only [r₁] at h1; linarith
        · rw [max_eq_right (sub_nonpos.mpr h2)]
          dsimp only [r₁, r₂] at h2; linarith
    linarith [mul_le_mul_of_nonneg_left hint_ge (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ)⁻¹)]
  exact ⟨hlb, by norm_num⟩

/-- Exact trajectory divergence `√2` between `cliffwalkSafePolicy` and `cliffwalkShortestPolicy`
along the safe trajectory `![6, 3, 0, 1, 2, 5, 8]` (`sec:setup`, `sec:benchmark`,
`figure:CliffWalking_CDPG_SPG(d)`, `root.tex:608, 631`). -/
theorem policyTrajDivergence_cliffwalk_safe_shortest :
    policyTrajDivergence 6 ![6, 3, 0, 1, 2, 5, 8] cliffwalkSafePolicy cliffwalkShortestPolicy =
      Real.sqrt 2 := by
  rw [policyTrajDivergence_apply]
  congr 1
  rw [Fin.sum_univ_seven]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hzero : ∀ s : Fin 9, s ≠ 3 →
      ∑ a : Fin 4,
        |(cliffwalkSafePolicy s a).toReal - (cliffwalkShortestPolicy s a).toReal| ^ 2 = 0 := by
    intro s hs
    have heq : cliffwalkShortestPolicy s = cliffwalkSafePolicy s := by
      fin_cases s <;> simp_all [cliffwalkShortestPolicy, cliffwalkSafePolicy]
    simp [heq]
  rw [hzero 6 (by decide), hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide),
    hzero 5 (by decide), hzero 8 (by decide)]
  simp only [Fin.sum_univ_four, cliffwalkSafePolicy, cliffwalkShortestPolicy, PMF.pure_apply,
    Fin.isValue, apply_ite ENNReal.toReal]
  norm_num

end CliffwalkVerification

/-! ### 3. Categorical Grid Hyperparameter Sanity Check -/

section CartPoleVerification

/-- Verification of standard categorical grid hyperparameters (`zMin = -300`, `zMax = 0`,
`N = 31`, `γ = 99 / 100`, `α = 95 / 100`): grid spacing `10`, `2 ≤ N`, `γ ∈ [0, 1)`, `α ∈ (0, 1)`,
and `√γ < 1`. -/
theorem cartpoleGridParams_valid :
    2 ≤ (31 : ℕ) ∧ (-300 : ℝ) < 0 ∧ gridSpacing (-300 : ℝ) 0 31 = 10 ∧
      (0 ≤ (99 / 100 : ℝ) ∧ (99 / 100 : ℝ) < 1) ∧
      (95 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.sqrt (99 / 100 : ℝ) < 1 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [gridSpacing_def]; norm_num
  · exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

end CartPoleVerification

/-! ### 4. Standalone `FiniteMDP`-Level Counterexamples and Sharpness Witness -/

section FormulaDisproofs

private lemma hasDerivAt_sigmoid_scalar (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp).const_add 1
  convert h1.inv (by positivity : 1 + Real.exp (-θ) ≠ 0) using 1; ring

private lemma hasDerivAt_sigmoid_sub (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - (1 + Real.exp (-t))⁻¹)
      (-(Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2)) θ := by
  simpa using (hasDerivAt_sigmoid_scalar θ).const_sub 1

/-! #### 4(a). Reversed Pushforward Order in `theorem:DistPolicyGrad` -/

/-- Four-state `FiniteMDP` with 2-step deterministic prefix `0 → 1 → 2` (`c₀ = 0, c₁ = 1`),
action-dependent terminal choice at `2` (`cost 2 true = 1`, `cost 2 false = 0`), absorbing `3`,
and `γ = 1 / 2`. -/
def distOrderMDP : FiniteMDP (Fin 4) Bool where
  trans s _ :=
    if s = 0 then PMF.pure 1
    else if s = 1 then PMF.pure 2
    else PMF.pure 3
  cost s a :=
    if s = 0 then 0
    else if s = 1 then 1
    else if s = 2 then (if a then 1 else 0)
    else 0
  gamma := 1 / 2; cMin := 0; cMax := 1
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cost_mem_Icc s a := by fin_cases s <;> cases a <;> constructor <;> norm_num

/-- Softmax policy on `distOrderMDP` parameterized at state `2` with `p(θ) = (1 + exp(-θ))⁻¹`. -/
def distOrderPolicy : ParamPolicy ℝ (Fin 4) Bool :=
  softmaxPolicy 1 fun θ s a ↦ if s = 2 ∧ a then θ else 0

private lemma distOrderPolicy_prob_two (θ : ℝ) :
    distOrderPolicy.prob θ 2 true = (1 + Real.exp (-θ))⁻¹ ∧
      distOrderPolicy.prob θ 2 false = 1 - (1 + Real.exp (-θ))⁻¹ := by
  have hp : distOrderPolicy.prob θ 2 true = (1 + Real.exp (-θ))⁻¹ := by
    rw [distOrderPolicy, softmaxPolicy_prob, gibbsWeight_def, Fintype.sum_bool]
    simp only [div_one, ↓reduceIte, Bool.false_eq_true, and_false, and_true, Real.exp_zero]
    have hpos : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
    rw [Real.exp_neg]; field_simp [hpos]
  refine ⟨hp, ?_⟩
  have hsum := distOrderPolicy.sum_prob_eq_one θ 2
  rw [Fintype.sum_bool, hp] at hsum; linarith

private lemma stateReturnMeasure_distOrderMDP_zero (θ : ℝ) :
    stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 0 =
      ENNReal.ofReal (1 - (1 + Real.exp (-θ))⁻¹) • Measure.dirac (1 / 2 : ℝ) +
        ENNReal.ofReal ((1 + Real.exp (-θ))⁻¹) • Measure.dirac (3 / 4 : ℝ) := by
  have h3 : stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 3 = Measure.dirac 0 :=
    stateReturnMeasure_dirac_of_absorbing distOrderMDP (distOrderPolicy.policy θ)
      (fun a ↦ by simp [distOrderMDP]) (fun a ↦ by simp [distOrderMDP])
  have hact2 : ∀ a : Bool, actionReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 2 a =
      Measure.dirac (if a then (1 : ℝ) else 0) := fun a ↦ by
    rw [actionReturnMeasure_bellman_state]
    have htr : distOrderMDP.trans 2 a = PMF.pure 3 := by simp [distOrderMDP]
    rw [htr, Fin.sum_univ_four]
    simp only [PMF.pure_apply, Fin.isValue]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left trivial, zero_smul, zero_add, one_smul, h3, affinePushforward_dirac]
    simp [distOrderMDP, affineBootstrap_apply]
  have h2 : stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 2 =
      ENNReal.ofReal (1 - (1 + Real.exp (-θ))⁻¹) • Measure.dirac 0 +
        ENNReal.ofReal ((1 + Real.exp (-θ))⁻¹) • Measure.dirac 1 := by
    rw [stateReturnMeasure_eq_sum]
    have hpmf : (∑ a : Bool, distOrderPolicy.policy θ 2 a •
        actionReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 2 a) =
        ∑ a : Bool, ENNReal.ofReal (distOrderPolicy.prob θ 2 a) •
          Measure.dirac (if a then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [ParamPolicy.prob_apply,
          ENNReal.ofReal_toReal ((distOrderPolicy.policy θ 2).apply_ne_top a), hact2 a]
    have hp := distOrderPolicy_prob_two θ
    rw [hpmf, Fintype.sum_bool, hp.1, hp.2, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      add_comm]
  have h1 : stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 1 =
      affinePushforward 1 (1 / 2)
        (stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 2) := by
    rw [stateReturnMeasure_eq_sum]
    have hact1 : ∀ a : Bool, actionReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 1 a =
        affinePushforward 1 (1 / 2)
          (stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 2) := fun a ↦ by
      rw [actionReturnMeasure_bellman_state]
      have htr : distOrderMDP.trans 1 a = PMF.pure 2 := by simp [distOrderMDP]
      rw [htr]
      classical
      simp [PMF.pure_apply, distOrderMDP]
    simp_rw [hact1, ← Finset.sum_smul]
    have hsum1 : ∑ a : Bool, distOrderPolicy.policy θ 1 a = 1 :=
      (tsum_fintype _).symm.trans (distOrderPolicy.policy θ 1).tsum_coe
    rw [hsum1, one_smul]
  have h0 : stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 0 =
      affinePushforward 0 (1 / 2)
        (stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 1) := by
    rw [stateReturnMeasure_eq_sum]
    have hact0 : ∀ a : Bool, actionReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 0 a =
        affinePushforward 0 (1 / 2)
          (stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 1) := fun a ↦ by
      rw [actionReturnMeasure_bellman_state]
      have htr : distOrderMDP.trans 0 a = PMF.pure 1 := by simp [distOrderMDP]
      rw [htr]
      classical
      simp [PMF.pure_apply, distOrderMDP]
    simp_rw [hact0, ← Finset.sum_smul]
    have hsum1 : ∑ a : Bool, distOrderPolicy.policy θ 0 a = 1 :=
      (tsum_fintype _).symm.trans (distOrderPolicy.policy θ 0).tsum_coe
    rw [hsum1, one_smul]
  rw [h0, h1, h2, affinePushforward_add, affinePushforward_add, affinePushforward_smul,
    affinePushforward_smul, affinePushforward_smul, affinePushforward_smul,
    affinePushforward_dirac, affinePushforward_dirac, affinePushforward_dirac,
    affinePushforward_dirac]
  simp only [affineBootstrap_apply]; norm_num

/-- **MDP-level disproof of the reversed pushforward order in `theorem:DistPolicyGrad`**
(`root.tex:327, 794, 809-813`): on `distOrderMDP` (`c₀ = 0, c₁ = 1, γ = 1 / 2`), the exact
measure derivative `dη₀` at `θ = 0` equals `(b_{0 + (1/2)⋅1, (1/2)²})_# g(2)` and strictly
differs from the paper's reversed operator `(b_{1 + (1/2)⋅0, (1/2)²})_# g(2)`. -/
theorem distOrderMDP_reversed_order_disproof :
    let g₂ : SignedMeasure ℝ :=
      (1 / 4 : ℝ) • (Measure.dirac (1 : ℝ)).toSignedMeasure +
        (-1 / 4 : ℝ) • (Measure.dirac (0 : ℝ)).toSignedMeasure
    let dη₀ : SignedMeasure ℝ :=
      signedAffinePushforward 0 (1 / 2) (signedAffinePushforward 1 (1 / 2) g₂)
    HasMeasureDeriv (fun θ ↦ stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 0) dη₀ 0 ∧
      dη₀ = signedAffinePushforward (0 + (1 / 2) * 1) ((1 / 2) ^ 2) g₂ ∧
      dη₀ ≠ signedAffinePushforward (1 + (1 / 2) * 0) ((1 / 2) ^ 2) g₂ := by
  intro g₂ dη₀
  have hreal_fun : (fun θ ↦ (stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 0)) =
      fun θ ↦ finiteProbMeasure ![1 / 2, 3 / 4]
        (fun i : Fin 2 ↦ if i = 0 then 1 - (1 + Real.exp (-θ))⁻¹ else (1 + Real.exp (-θ))⁻¹) := by
    ext θ E _hE
    rw [stateReturnMeasure_distOrderMDP_zero, finiteProbMeasure_def, Fin.sum_univ_two]; simp
  have hdp : HasMeasureDeriv
      (fun θ ↦ stateReturnMeasure distOrderMDP (distOrderPolicy.policy θ) 0)
      (realDiscreteSignedMeasure ![1 / 2, 3 / 4] ![-(1 / 4), 1 / 4]) 0 := by
    rw [hreal_fun]
    refine hasMeasureDeriv_finiteProbMeasure ![1 / 2, 3 / 4] (fun θ i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> dsimp
      · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-θ)]))
      · positivity
    · fin_cases i <;> dsimp
      · convert hasDerivAt_sigmoid_sub 0 using 1; norm_num
      · convert hasDerivAt_sigmoid_scalar 0 using 1; norm_num
  have hdη₀_eq : dη₀ = realDiscreteSignedMeasure ![1 / 2, 3 / 4] ![-(1 / 4), 1 / 4] := by
    ext E hE
    simp only [dη₀, g₂, signedAffinePushforward_add, signedAffinePushforward_smul,
      signedAffinePushforward_toSignedMeasure, affinePushforward_dirac,
      add_apply, smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hE, realDiscreteSignedMeasure_apply _ _ hE,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      affineBootstrap_apply, measureReal_def, Measure.dirac_apply' _ hE]
    by_cases h12 : (1 / 2 : ℝ) ∈ E <;> by_cases h34 : (3 / 4 : ℝ) ∈ E <;>
      norm_num [h12, h34]
  have hrep_eq : dη₀ = signedAffinePushforward (0 + (1 / 2) * 1) ((1 / 2) ^ 2) g₂ := by
    ext E hE
    simp only [dη₀, g₂, signedAffinePushforward_add, signedAffinePushforward_smul,
      signedAffinePushforward_toSignedMeasure, affinePushforward_dirac,
      add_apply, smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hE]
    norm_num [affineBootstrap_apply]
  have hne : dη₀ ≠ signedAffinePushforward (1 + (1 / 2) * 0) ((1 / 2) ^ 2) g₂ := by
    intro h
    have hL : dη₀ {3 / 4} = 1 / 4 := by
      rw [hdη₀_eq, realDiscreteSignedMeasure_apply _ _ (measurableSet_singleton _),
        Fin.sum_univ_two]
      norm_num [Set.indicator_apply]
    have hR : (signedAffinePushforward (1 + (1 / 2) * 0) ((1 / 2) ^ 2) g₂) {3 / 4} = 0 := by
      simp only [g₂, signedAffinePushforward_add, signedAffinePushforward_smul,
        signedAffinePushforward_toSignedMeasure, affinePushforward_dirac, add_apply, smul_apply,
        smul_eq_mul, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
        affineBootstrap_apply, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      norm_num [Set.indicator_apply]
    rw [h] at hL; linarith
  exact ⟨hdη₀_eq ▸ hdp, hrep_eq, hne⟩

/-! #### 4(b). Missing `1 / 2` Factor in `remark:Categorical-other` -/

/-- One-state, two-action Bernoulli `FiniteMDP` (`γ = 0`, `cost () true = 1`, `cost () false = 0`).
-/
def bernoulliMeanSemiMDP : FiniteMDP Unit Bool where
  trans _ _ := PMF.pure ()
  cost _ a := if a then 1 else 0
  gamma := 0; cMin := 0; cMax := 1
  gamma_nonneg := le_rfl
  gamma_lt_one := zero_lt_one
  cost_mem_Icc _ a := by cases a <;> constructor <;> norm_num

/-- Softmax policy on `bernoulliMeanSemiMDP` with `prob θ () true = (1 + exp(-θ))⁻¹`. -/
def bernoulliMeanSemiPolicy : ParamPolicy ℝ Unit Bool :=
  softmaxPolicy 1 fun θ _ a ↦ if a then θ else 0

private lemma bernoulliMeanSemiPolicy_prob (θ : ℝ) :
    bernoulliMeanSemiPolicy.prob θ () true = (1 + Real.exp (-θ))⁻¹ ∧
      bernoulliMeanSemiPolicy.prob θ () false = 1 - (1 + Real.exp (-θ))⁻¹ := by
  have hp : bernoulliMeanSemiPolicy.prob θ () true = (1 + Real.exp (-θ))⁻¹ := by
    rw [bernoulliMeanSemiPolicy, softmaxPolicy_prob, gibbsWeight_def, Fintype.sum_bool]
    simp only [div_one, ↓reduceIte, Bool.false_eq_true, Real.exp_zero]
    have hpos : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
    rw [Real.exp_neg]; field_simp [hpos]
  refine ⟨hp, ?_⟩
  have hsum := bernoulliMeanSemiPolicy.sum_prob_eq_one θ ()
  rw [Fintype.sum_bool, hp] at hsum; linarith

private lemma stateReturnMeasure_bernoulliMeanSemiMDP (θ : ℝ) :
    stateReturnMeasure bernoulliMeanSemiMDP (bernoulliMeanSemiPolicy.policy θ) () =
      ENNReal.ofReal (1 - (1 + Real.exp (-θ))⁻¹) • Measure.dirac 0 +
        ENNReal.ofReal ((1 + Real.exp (-θ))⁻¹) • Measure.dirac 1 := by
  have hact : ∀ a : Bool, actionReturnMeasure bernoulliMeanSemiMDP
      (bernoulliMeanSemiPolicy.policy θ) () a = Measure.dirac (if a then 1 else 0) :=
    fun a ↦ by
      rw [actionReturnMeasure_bellman_state]
      have htr : bernoulliMeanSemiMDP.trans () a = PMF.pure () := rfl
      have hg : bernoulliMeanSemiMDP.gamma = 0 := rfl
      rw [htr, Fintype.sum_unique, PMF.pure_apply, ite_eq_left rfl, one_smul, hg,
        affinePushforward_zero_gamma]; rfl
  rw [stateReturnMeasure_eq_sum]
  have hpmf : (∑ a : Bool, bernoulliMeanSemiPolicy.policy θ () a •
      actionReturnMeasure bernoulliMeanSemiMDP (bernoulliMeanSemiPolicy.policy θ) () a) =
      ∑ a : Bool, ENNReal.ofReal (bernoulliMeanSemiPolicy.prob θ () a) •
        Measure.dirac (if a then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [ParamPolicy.prob_apply,
        ENNReal.ofReal_toReal ((bernoulliMeanSemiPolicy.policy θ ()).apply_ne_top a), hact a]
  have hp := bernoulliMeanSemiPolicy_prob θ
  rw [hpmf, Fintype.sum_bool, hp.1, hp.2, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
    add_comm]

private lemma meanSemideviation_bernoulli_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    meanSemideviation (ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1) 1 = p + Real.sqrt p * (1 - p) := by
  have hi : ∀ g : ℝ → ℝ, ∫ x, g x ∂(ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal p • Measure.dirac 1) = (1 - p) * g 0 + p * g 1 := fun g ↦ by
    rw [integral_add_measure
      ((integrable_dirac (by simp : ‖g 0‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp : ‖g 1‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
      smul_eq_mul, smul_eq_mul]
  have hmean : ∫ x, x ∂(ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal p • Measure.dirac 1) = p := by
    rw [hi (fun x ↦ x)]; ring
  rw [meanSemideviation_apply, hmean, hi (fun x ↦ max (x - p) 0 ^ 2),
    max_eq_right (sub_nonpos.mpr hp0), max_eq_left (sub_nonneg.mpr hp1), one_mul]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  rw [Real.sqrt_mul hp0, Real.sqrt_sq (sub_nonneg.mpr hp1)]

/-- **MDP-level disproof of the missing `1 / 2` factor in `remark:Categorical-other`**
(`root.tex:482-492`, `L490`): on `bernoulliMeanSemiMDP` at `θ₀ = -Real.log 3`, the exact derivative
of `θ ↦ ρ_MSD(Z_θ; 1)` is `15 / 64`, matching the repaired `1 / 2`-factor score formula, whereas
the un-halved formula at `root.tex:490` evaluates to `24 / 64 = 3 / 8 ≠ 15 / 64`. -/
theorem bernoulliMeanSemideviationMDP_disproof :
    let θ₀ : ℝ := -Real.log 3
    let μ := fun θ ↦ stateReturnMeasure bernoulliMeanSemiMDP (bernoulliMeanSemiPolicy.policy θ) ()
    let p : Bool → ℝ := fun a ↦ bernoulliMeanSemiPolicy.prob θ₀ () a
    let dp : Bool → ℝ := fun a ↦ if a then 3 / 16 else -(3 / 16)
    let c : Bool → ℝ := bernoulliMeanSemiMDP.cost ()
    let mean₀ : ℝ := ∑ a : Bool, p a * c a
    let dmean : ℝ := ∑ a : Bool, dp a * c a
    let sd₀ : ℝ := Real.sqrt (∑ a : Bool, p a * (max (c a - mean₀) 0) ^ 2)
    let repaired := dmean + (1 / sd₀) *
      ∑ a : Bool, p a * max (c a - mean₀) 0 * ((1 / 2 : ℝ) * (dp a / p a) * (c a - mean₀) - dmean)
    let unhalved := dmean + (1 / sd₀) *
      ∑ a : Bool, p a * max (c a - mean₀) 0 * ((dp a / p a) * (c a - mean₀) - dmean)
    HasDerivAt (fun θ ↦ meanSemideviation (μ θ) 1) (15 / 64 : ℝ) θ₀ ∧
      repaired = 15 / 64 ∧ unhalved = 24 / 64 ∧ (24 / 64 : ℝ) ≠ 15 / 64 := by
  intro θ₀ μ p dp c mean₀ dmean sd₀ repaired unhalved
  have hexp : Real.exp (-θ₀) = 3 := by
    simp only [θ₀, neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hσ_val : (1 + Real.exp (-θ₀))⁻¹ = (1 / 4 : ℝ) := by rw [hexp]; norm_num
  have hσ_deriv : HasDerivAt (fun θ : ℝ ↦ (1 + Real.exp (-θ))⁻¹) (3 / 16 : ℝ) θ₀ := by
    convert hasDerivAt_sigmoid_scalar θ₀ using 1; rw [hexp]; norm_num
  have hmsd_closed : (fun t : ℝ ↦ meanSemideviation
      (ENNReal.ofReal (1 - t) • Measure.dirac 0 + ENNReal.ofReal t • Measure.dirac 1) 1) =ᶠ[
        𝓝 (1 / 4 : ℝ)] fun t : ℝ ↦ t + Real.sqrt t * (1 - t) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)] with t ht
    exact meanSemideviation_bernoulli_eq ht.1.le ht.2.le
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt : HasDerivAt Real.sqrt (1 : ℝ) (1 / 4 : ℝ) := by
    have h := Real.hasDerivAt_sqrt (by norm_num : (1 / 4 : ℝ) ≠ 0)
    rwa [hsq, show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num] at h
  have hmsd_deriv : HasDerivAt (fun t : ℝ ↦ meanSemideviation
      (ENNReal.ofReal (1 - t) • Measure.dirac 0 + ENNReal.ofReal t • Measure.dirac 1) 1)
      (5 / 4 : ℝ) (1 / 4 : ℝ) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) (1 / 4 : ℝ) := by
      simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_sub 1
    have hmul := hrt.mul hlin; rw [hsq] at hmul
    have hd : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt t * (1 - t)) (5 / 4 : ℝ) (1 / 4 : ℝ) := by
      convert (hasDerivAt_id (1 / 4 : ℝ)).add hmul using 1
      · ext t; simp
      · norm_num
    exact hd.congr_of_eventuallyEq hmsd_closed
  have hder : HasDerivAt (fun θ ↦ meanSemideviation (μ θ) 1) (15 / 64 : ℝ) θ₀ := by
    convert (hσ_val ▸ hmsd_deriv).comp θ₀ hσ_deriv using 1
    · ext θ; exact congrArg (meanSemideviation · 1) (stateReturnMeasure_bernoulliMeanSemiMDP θ)
    · norm_num
  have hp_val : p true = 1 / 4 ∧ p false = 3 / 4 := by
    have hp := bernoulliMeanSemiPolicy_prob θ₀
    exact ⟨by dsimp [p]; rw [hp.1, hσ_val], by dsimp [p]; rw [hp.2, hσ_val]; norm_num⟩
  have hmean0 : mean₀ = 1 / 4 := by
    dsimp only [mean₀]; rw [Fintype.sum_bool, hp_val.1, hp_val.2]
    dsimp [c, bernoulliMeanSemiMDP]; norm_num
  have hdmean : dmean = 3 / 16 := by
    dsimp only [dmean]; rw [Fintype.sum_bool]
    dsimp [dp, c, bernoulliMeanSemiMDP]; norm_num
  have hsd0 : sd₀ = 3 / 8 := by
    dsimp only [sd₀]; rw [Fintype.sum_bool, hp_val.1, hp_val.2, hmean0]
    dsimp [c, bernoulliMeanSemiMDP]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hrep : repaired = 15 / 64 := by
    dsimp only [repaired]; rw [Fintype.sum_bool, hp_val.1, hp_val.2, hmean0, hdmean, hsd0]
    dsimp [dp, c, bernoulliMeanSemiMDP]; norm_num
  have hunh : unhalved = 24 / 64 := by
    dsimp only [unhalved]; rw [Fintype.sum_bool, hp_val.1, hp_val.2, hmean0, hdmean, hsd0]
    dsimp [dp, c, bernoulliMeanSemiMDP]; norm_num
  exact ⟨hder, hrep, hunh, by norm_num⟩

/-! #### 4(c). Necessity of `(1 - α)`-Quantile Separation (`assumption:AlphaQuantile`) -/

/-- One-state, three-action `FiniteMDP` (`γ = 0`, `cost () a = a.1` on `Fin 3`). -/
def alphaQuantileCounterMDP : FiniteMDP Unit (Fin 3) where
  trans _ _ := PMF.pure ()
  cost _ a := (a.1 : ℝ)
  gamma := 0; cMin := 0; cMax := 2
  gamma_nonneg := le_rfl
  gamma_lt_one := zero_lt_one
  cost_mem_Icc _ a := by fin_cases a <;> constructor <;> norm_num

/-- Softmax policy on `alphaQuantileCounterMDP` giving `(3/8, 3/8, 1/4)` at `θ = 0` with
`p₂(θ) = exp θ / (3 + exp θ)`. -/
def alphaQuantileCounterPolicy : ParamPolicy ℝ Unit (Fin 3) :=
  softmaxPolicy 1 fun θ _ a ↦ if a = 2 then Real.log 2 + θ else Real.log 3

private lemma alphaQuantileCounterPolicy_probs (θ : ℝ) :
    let e := Real.exp θ
    alphaQuantileCounterPolicy.prob θ () 0 = 3 / (6 + 2 * e) ∧
      alphaQuantileCounterPolicy.prob θ () 1 = 3 / (6 + 2 * e) ∧
      alphaQuantileCounterPolicy.prob θ () 2 = 2 * e / (6 + 2 * e) := by
  intro e
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hexp2 : Real.exp (Real.log 2 + θ) = 2 * e := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hsum : ∑ b : Fin 3,
      Real.exp ((if b = 2 then Real.log 2 + θ else Real.log 3) / 1) = 6 + 2 * e := by
    rw [Fin.sum_univ_three]
    simp only [div_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, hexp3, hexp2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [alphaQuantileCounterPolicy, softmaxPolicy_prob, gibbsWeight_def, hsum]; simp [hexp3]
  · rw [alphaQuantileCounterPolicy, softmaxPolicy_prob, gibbsWeight_def, hsum]; simp [hexp3]
  · rw [alphaQuantileCounterPolicy, softmaxPolicy_prob, gibbsWeight_def, hsum]; simp [hexp2]

private lemma stateReturnMeasure_alphaQuantileCounterMDP (θ : ℝ) :
    stateReturnMeasure alphaQuantileCounterMDP (alphaQuantileCounterPolicy.policy θ) () =
      (alphaQuantileCounterPolicy.isProbDist_prob θ ()).toPMF.toMeasure.map
        (alphaQuantileCounterMDP.cost ()) := by
  have hact : ∀ a : Fin 3, actionReturnMeasure alphaQuantileCounterMDP
      (alphaQuantileCounterPolicy.policy θ) () a =
        Measure.dirac (alphaQuantileCounterMDP.cost () a) := fun a ↦ by
    rw [actionReturnMeasure_bellman_state]
    have htr : alphaQuantileCounterMDP.trans () a = PMF.pure () := rfl
    have hg : alphaQuantileCounterMDP.gamma = 0 := rfl
    rw [htr, Fintype.sum_unique, PMF.pure_apply, ite_eq_left rfl, one_smul, hg,
      affinePushforward_zero_gamma]
  rw [stateReturnMeasure_eq_sum, Fin.sum_univ_three]
  ext E hE
  rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, hact 0, hact 1, hact 2,
    Measure.map_apply (measurable_of_countable _) hE, PMF.toMeasure_apply_fintype,
    Fin.sum_univ_three]
  have h1 : ∀ a : Fin 3, alphaQuantileCounterPolicy.policy θ () a =
      ENNReal.ofReal (alphaQuantileCounterPolicy.prob θ () a) := fun a ↦ by
    rw [ParamPolicy.prob_apply,
      ENNReal.ofReal_toReal ((alphaQuantileCounterPolicy.policy θ ()).apply_ne_top a)]
  classical
  simp only [Measure.dirac_apply' _ hE, smul_eq_mul, h1, Set.indicator_apply, Set.mem_preimage,
    IsProbDist.toPMF_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]

private lemma finUpperTailCVaR_alphaQuantileCounterMDP (θ : ℝ) :
    finUpperTailCVaR (alphaQuantileCounterPolicy.prob θ ()) (1 / 4)
        (alphaQuantileCounterMDP.cost ()) =
      if θ ≤ 0 then 1 + 4 * (Real.exp θ / (3 + Real.exp θ)) else 2 := by
  have hp := alphaQuantileCounterPolicy_probs θ
  have hp1 : alphaQuantileCounterPolicy.prob θ () 1 = 3 / (6 + 2 * Real.exp θ) := hp.2.1
  have hp2 : alphaQuantileCounterPolicy.prob θ () 2 = 2 * Real.exp θ / (6 + 2 * Real.exp θ) :=
    hp.2.2
  have hexp_pos : 0 < Real.exp θ := Real.exp_pos θ
  have hden_pos : 0 < 6 + 2 * Real.exp θ := by positivity
  have hden3_pos : 0 < 3 + Real.exp θ := by positivity
  have hp2_eq : 2 * Real.exp θ / (6 + 2 * Real.exp θ) = Real.exp θ / (3 + Real.exp θ) := by
    field_simp [hden_pos.ne', hden3_pos.ne']; ring
  have hru := finUpperTailCVaR_eq_sInf_rockafellarUryasev
    (alphaQuantileCounterPolicy.isProbDist_prob θ ()) (α := 1 / 4) ⟨by norm_num, by norm_num⟩
    (alphaQuantileCounterMDP.cost ())
  rw [hru]
  have hobj : ∀ t : ℝ,
      t + (1 / 4 : ℝ)⁻¹ * ∑ a : Fin 3,
          alphaQuantileCounterPolicy.prob θ () a * max ((alphaQuantileCounterMDP.cost () a) - t) 0 =
        t + 4 * (alphaQuantileCounterPolicy.prob θ () 0 * max (0 - t) 0 +
          alphaQuantileCounterPolicy.prob θ () 1 * max (1 - t) 0 +
          alphaQuantileCounterPolicy.prob θ () 2 * max (2 - t) 0) := fun t ↦ by
    rw [Fin.sum_univ_three]; simp [alphaQuantileCounterMDP]
  have hp12_ge : 1 / 2 ≤ alphaQuantileCounterPolicy.prob θ () 1 +
      alphaQuantileCounterPolicy.prob θ () 2 := by
    rw [hp1, hp2, ← add_div, le_div_iff₀ hden_pos]; linarith
  have hnn0 := alphaQuantileCounterPolicy.prob_nonneg θ () 0
  have hp1_nn := alphaQuantileCounterPolicy.prob_nonneg θ () 1
  have hp2_nn := alphaQuantileCounterPolicy.prob_nonneg θ () 2
  split_ifs with hθ
  · have hexp_le : Real.exp θ ≤ 1 := Real.exp_le_one_iff.mpr hθ
    have hp2_le : alphaQuantileCounterPolicy.prob θ () 2 ≤ 1 / 4 := by
      rw [hp2, hp2_eq, div_le_iff₀ hden3_pos]; linarith
    have h_lb : ∀ t : ℝ, 1 + 4 * (Real.exp θ / (3 + Real.exp θ)) ≤
        t + (1 / 4 : ℝ)⁻¹ * ∑ ω : Fin 3,
          alphaQuantileCounterPolicy.prob θ () ω *
            max ((alphaQuantileCounterMDP.cost () ω) - t) 0 :=
      fun t ↦ by
        rw [hobj t, ← hp2_eq, ← hp2]
        rcases le_or_gt t 1 with ht1 | ht1
        · nlinarith [le_max_right (0 - t) 0, le_max_left (1 - t) 0, le_max_left (2 - t) 0]
        · rcases le_or_gt t 2 with _ht2 | _ht2
          · nlinarith [le_max_right (0 - t) 0, le_max_right (1 - t) 0, le_max_left (2 - t) 0]
          · nlinarith [le_max_right (0 - t) 0, le_max_right (1 - t) 0, le_max_right (2 - t) 0]
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h_lb t))
    refine csInf_le ⟨1 + 4 * (Real.exp θ / (3 + Real.exp θ)),
      by rintro _ ⟨t, rfl⟩; exact h_lb t⟩ ⟨1, ?_⟩
    dsimp only; rw [hobj 1, hp2, hp2_eq]; norm_num
  · have hexp_gt : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr (not_le.mp hθ)
    have hp2_ge : 1 / 4 ≤ alphaQuantileCounterPolicy.prob θ () 2 := by
      rw [hp2, hp2_eq, le_div_iff₀ hden3_pos]; linarith
    have h_lb : ∀ t : ℝ, 2 ≤
        t + (1 / 4 : ℝ)⁻¹ * ∑ ω : Fin 3,
          alphaQuantileCounterPolicy.prob θ () ω *
            max ((alphaQuantileCounterMDP.cost () ω) - t) 0 :=
      fun t ↦ by
        rw [hobj t]
        rcases le_or_gt t 1 with _ht1 | _ht1
        · nlinarith [le_max_right (0 - t) 0, le_max_left (1 - t) 0, le_max_left (2 - t) 0]
        · rcases le_or_gt t 2 with ht2 | ht2
          · nlinarith [le_max_right (0 - t) 0, le_max_right (1 - t) 0, le_max_left (2 - t) 0]
          · nlinarith [le_max_right (0 - t) 0, le_max_right (1 - t) 0, le_max_right (2 - t) 0]
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h_lb t))
    refine csInf_le ⟨2, by rintro _ ⟨t, rfl⟩; exact h_lb t⟩ ⟨2, ?_⟩
    dsimp only; rw [hobj 2]; norm_num

/-- **Sharpness / necessity witness for `(1 - α)`-quantile separation in
`assumption:AlphaQuantile`** (`root.tex:559-564`, `lemma:CVaRSmooth` `root.tex:1043`,
`corollary:AlphaQuantileCorollary` `root.tex:1204-1211`, `lemma:CVaR_Grad_Error`
`root.tex:1238-1250`): on `alphaQuantileCounterMDP` at `α = 1 / 4` and `θ₀ = 0`, strict
`α`-quantile separation holds at `j = 0` with margin `1 / 8`, yet
`θ ↦ upperTailCVaR (stateReturnMeasure alphaQuantileCounterMDP ... ()) (1 / 4)` has left
derivative `3 / 4`, right derivative `0`, and is not differentiable at `0` — confirming why
`assumption:AlphaQuantile` requires strict separation at the `(1 - α)`-quantile rather than only
the `α`-quantile. -/
theorem alphaQuantile_not_sufficient_for_upperTailCVaR_smooth :
    let p : Fin 3 → ℝ := alphaQuantileCounterPolicy.prob 0 ()
    let f : ℝ → ℝ := fun θ ↦
      upperTailCVaR
        (stateReturnMeasure alphaQuantileCounterMDP (alphaQuantileCounterPolicy.policy θ) ())
        (1 / 4)
    (p 0 = 3 / 8 ∧ p 1 = 3 / 8 ∧ p 2 = 1 / 4) ∧
      (∃ j : Fin 3,
        (∑ i : Fin 3, if i < j then p i else 0) < (1 / 4 : ℝ) ∧
        (1 / 4 : ℝ) < (∑ i : Fin 3, if i ≤ j then p i else 0) ∧
        min ((∑ i : Fin 3, if i ≤ j then p i else 0) - 1 / 4)
          (1 / 4 - ∑ i : Fin 3, if i < j then p i else 0) = 1 / 8) ∧
      HasDerivWithinAt f (3 / 4 : ℝ) (Set.Iic 0) 0 ∧
      HasDerivWithinAt f 0 (Set.Ici 0) 0 ∧
      ¬ DifferentiableAt ℝ f 0 := by
  intro p f
  have hp0_probs := alphaQuantileCounterPolicy_probs 0; simp only [Real.exp_zero] at hp0_probs
  have hp_vals : p 0 = 3 / 8 ∧ p 1 = 3 / 8 ∧ p 2 = 1 / 4 := by
    dsimp only [p]
    refine ⟨by rw [hp0_probs.1]; norm_num, by rw [hp0_probs.2.1]; norm_num,
      by rw [hp0_probs.2.2]; norm_num⟩
  have halpha : ∃ j : Fin 3,
      (∑ i : Fin 3, if i < j then p i else 0) < (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) < (∑ i : Fin 3, if i ≤ j then p i else 0) ∧
      min ((∑ i : Fin 3, if i ≤ j then p i else 0) - 1 / 4)
        (1 / 4 - ∑ i : Fin 3, if i < j then p i else 0) = 1 / 8 := by
    refine ⟨0, ?_, ?_, ?_⟩
    · simp
    · simp only [Fin.sum_univ_three, Fin.isValue, le_refl, ↓reduceIte,
        show ¬ (1 : Fin 3) ≤ 0 by decide, show ¬ (2 : Fin 3) ≤ 0 by decide]
      rw [hp_vals.1]; norm_num
    · simp only [Fin.sum_univ_three, Fin.isValue, le_refl, ↓reduceIte,
        show ¬ (1 : Fin 3) ≤ 0 by decide, show ¬ (2 : Fin 3) ≤ 0 by decide, lt_self_iff_false,
        show ¬ (1 : Fin 3) < 0 by decide, show ¬ (2 : Fin 3) < 0 by decide]
      rw [hp_vals.1]; norm_num
  have hf_eq : ∀ θ : ℝ, f θ = if θ ≤ 0 then 1 + 4 * (Real.exp θ / (3 + Real.exp θ)) else 2 := by
    intro θ
    dsimp only [f]
    rw [stateReturnMeasure_alphaQuantileCounterMDP,
      ← finUpperTailCVaR_eq_upperTailCVaR (alphaQuantileCounterPolicy.isProbDist_prob θ ())
        (α := 1 / 4) ⟨by norm_num, by norm_num⟩]
    exact finUpperTailCVaR_alphaQuantileCounterMDP θ
  have hleft : HasDerivWithinAt f (3 / 4 : ℝ) (Set.Iic 0) 0 := by
    have hdiv : HasDerivAt (fun θ ↦ Real.exp θ / (3 + Real.exp θ)) (3 / 16 : ℝ) 0 := by
      convert (Real.hasDerivAt_exp 0).div ((Real.hasDerivAt_exp 0).const_add 3)
        (by positivity) using 1; simp; norm_num
    have hg : HasDerivAt (fun θ ↦ 1 + 4 * (Real.exp θ / (3 + Real.exp θ))) (3 / 4 : ℝ) 0 := by
      convert (hdiv.const_mul 4).const_add 1 using 1; norm_num
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [hf_eq]; simp only [le_refl, ↓reduceIte])
    filter_upwards [eventually_nhdsWithin_of_forall fun θ (hθ : θ ≤ 0) ↦ hθ] with θ hθ
    rw [hf_eq θ, ite_eq_left hθ]
  have hright : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
    have h0_val : f 0 = 2 := by
      rw [hf_eq 0, ite_eq_left le_rfl, Real.exp_zero]; norm_num
    refine (hasDerivAt_const 0 (2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ h0_val
    filter_upwards [eventually_nhdsWithin_of_forall fun θ (hθ : 0 ≤ θ) ↦ hθ] with θ hθ
    rcases hθ.eq_or_lt with rfl | hpos
    · exact h0_val
    · rw [hf_eq θ, ite_eq_right (not_le.mpr hpos)]
  have hnd : ¬ DifferentiableAt ℝ f 0 := by
    intro hdiff
    have hl := (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)
    have hr := (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    linarith [hleft.derivWithin (uniqueDiffWithinAt_Iic 0),
      hright.derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact ⟨hp_vals, halpha, hleft, hright, hnd⟩

end FormulaDisproofs

end Papers.arxiv_2405_14749

end
