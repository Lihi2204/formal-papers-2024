module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813, https://arxiv.org/abs/2402.08813. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.WeightedSupSpace
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Markov Decision Processes, Weighted Norms, and Stability Definitions

Core definitions and basic structural properties for discounted infinite-horizon Markov decision
processes with unbounded per-step cost bounded from below.

## Main declarations

* `Papers.arxiv_2402_08813.MDP`: infinite-horizon discounted MDP tuple
  `⟨S, A, P, c, γ⟩` backed by `ProbabilityTheory.Kernel` and measurable cost bounded below by
  `cMin`.
* `Papers.arxiv_2402_08813.measurableWeightedSubmodule` and `Papers.arxiv_2402_08813.valueSet`:
  measurable weighted supremum Banach space `B_w(S)` (inside `ProbabilityTheory.WeightedSupFun`)
  and the closed value-function subset `V_w`.
* `Papers.arxiv_2402_08813.extIntegral`: extended-real integral guarding non-integrable
  positive tails against Bochner totalization.
* `Papers.arxiv_2402_08813.policyCost`, `Papers.arxiv_2402_08813.policyNextKernel`,
  `Papers.arxiv_2402_08813.stepKernel`, `Papers.arxiv_2402_08813.pathMeasure`,
  `Papers.arxiv_2402_08813.valueFn`, `Papers.arxiv_2402_08813.IsOptimalPolicy`:
  policy stage cost, state transition kernel, canonical Ionescu–Tulcea path law
  (`TauCeti.Probability.markovChainLaw`), discounted value function, and policy optimality.
* `Papers.arxiv_2402_08813.bellmanActionEReal`, `Papers.arxiv_2402_08813.bellmanOpEReal`,
  `Papers.arxiv_2402_08813.bellmanOptOpEReal`, `Papers.arxiv_2402_08813.bellmanOpReal`,
  `Papers.arxiv_2402_08813.bellmanOptOpReal`, `Papers.arxiv_2402_08813.greedySet`,
  `Papers.arxiv_2402_08813.IsDPSolvable`, `Papers.arxiv_2402_08813.optValueFun`,
  `Papers.arxiv_2402_08813.IsPolicyStable`, `Papers.arxiv_2402_08813.IsModelStable`:
  Bellman operators, one-step greedy policies, dynamic programming solvability, `(κ, w)`-policy
  stability, and `(κ̄, w̄)`-model stability.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813`, Section 2):
* `eq:value`, `eq:opt` (`main.tex:166-179`): `valueFn`, `IsOptimalPolicy`.
* `Definition (Weighted norm)` (`main.tex:189-198`) and `Remark \ref{rem:sup-norm}`
  (`main.tex:201-203`): `measurableWeightedSubmodule`, `valueSet`, `probWeightedSet`,
  `supNorm`, `norm_const_one_eq_supNorm`, `probWeightedSet_const_one`.
* `Definition (Bellman operators)` (`main.tex:205-227`): `policyCost`, `policyNextKernel`,
  `bellmanOpEReal`, `bellmanOptOpEReal`, `bellmanOpReal`, `bellmanOptOpReal`.
* `Definition (One-step greedy policy)` (`main.tex:228-230`): `greedySet`.
* `Definition (Dynamic programming solvability)` (`main.tex:232-249`): `IsDPSolvable`,
  `optValueFun`.
* `Definition \ref{def:stability}` (`main.tex:254-269`) and `Remark` (`main.tex:272-274`):
  `IsPolicyStable`, `policyStableSet`, `isPolicyStable_const_one_iff`.
* `Definition \ref{def:model-stability}` (`main.tex:277-291`) and `Remark \ref{rem:pi-better}`
  (`main.tex:293-304`): `IsModelStable`, `IsModelStable.isPolicyStable`,
  `minPolicyKappa`, `minModelKappa`, `minPolicyKappa_le_minModelKappa`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08813

/-! ### 1. Markov Decision Process Tuple -/

/-- A discrete-time infinite-horizon discounted cost Markov decision process
`⟨S, A, P, c, γ⟩` on measurable spaces `S` and `A`, where `P` is a Markov kernel on `(S × A) → S`,
`c` is a measurable per-step cost bounded below by `cMin`, and `γ ∈ (0, 1)`. -/
@[ext]
structure MDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Controlled stochastic transition kernel `P(ds' | s, a)`. -/
  kernel : Kernel (S × A) S
  /-- Markov property of the transition kernel. -/
  isMarkovKernel_kernel : IsMarkovKernel kernel
  /-- Measurable per-step cost function `c(s, a)`. -/
  cost : S × A → ℝ
  /-- Measurability of `cost`. -/
  measurable_cost : Measurable cost
  /-- Finite lower bound `c_min` on the per-step cost. -/
  cMin : ℝ
  /-- Pointwise lower bound `cMin ≤ c(s, a)`. -/
  cMin_le : ∀ sa, cMin ≤ cost sa
  /-- Discount factor `γ ∈ (0, 1)`. -/
  γ : ℝ
  /-- Positivity of the discount factor. -/
  γ_pos : 0 < γ
  /-- Strict upper bound `γ < 1` on the discount factor. -/
  γ_lt_one : γ < 1

attribute [scoped instance] MDP.isMarkovKernel_kernel

section MDPHelpers

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (M : MDP S A)

/-- Nonnegativity of the discount factor `M.γ`. -/
theorem MDP.γ_nonneg : 0 ≤ M.γ := M.γ_pos.le

/-- Positivity of `1 - M.γ`. -/
theorem MDP.one_sub_γ_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one

/-- Lower bound `c_min / (1 - γ)` for discounted value functions of `M`. -/
def MDP.cMinDiv : ℝ := M.cMin / (1 - M.γ)

/-- Definitional expansion of `MDP.cMinDiv`. -/
theorem MDP.cMinDiv_def : M.cMinDiv = M.cMin / (1 - M.γ) := (rfl)

end MDPHelpers

/-! ### 2. Measurable Weighted Space `B_w(S)`, Value Cone `V_w`, and `P_w` -/

section WeightedFunsNoMeas

variable {S : Type*}

/-- A real weight `w : S → ℝ` satisfying `w(s) ≥ 1` pointwise is strictly positive everywhere. -/
theorem isPosWeight_of_one_le {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) : IsPosWeight w :=
  ⟨fun s ↦ zero_lt_one.trans_le (hw s)⟩

/-- Helper converting a function `f : S → ℝ` with weighted growth bound into
`WeightedSupFun S w`. -/
def weightedSupFunOf {w : S → ℝ} (f : S → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s, |f s| ≤ C * w s) : WeightedSupFun S w :=
  WeightedSupFun.ofFun f hC hb

@[simp]
theorem weightedSupFunOf_apply {w : S → ℝ} (f : S → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s, |f s| ≤ C * w s) (s : S) :
    weightedSupFunOf f hC hb s = f s :=
  (rfl)

/-- Constant functions lie in `WeightedSupFun S w` whenever `1 ≤ w` pointwise. -/
def constWeightedSupFun {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (c : ℝ) : WeightedSupFun S w :=
  WeightedSupFun.ofFun (fun _ ↦ c) (abs_nonneg c) fun s ↦ by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (hw s) (abs_nonneg c)

@[simp]
theorem constWeightedSupFun_apply {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (c : ℝ) (s : S) :
    constWeightedSupFun hw c s = c :=
  (rfl)

/-- Supremum norm `‖f‖_∞ = sup_{s ∈ S} |f(s)|`. -/
def supNorm (f : S → ℝ) : ℝ :=
  sSup (Set.range fun s ↦ |f s|)

/-- Definitional expansion of `supNorm`. -/
theorem supNorm_def (f : S → ℝ) : supNorm f = sSup (Set.range fun s ↦ |f s|) := (rfl)

/-- Remark (`rem:sup-norm`): when `w ≡ 1`, the weighted norm equals `supNorm`. -/
theorem norm_const_one_eq_supNorm (f : WeightedSupFun S (fun _ ↦ 1)) :
    ‖f‖ = supNorm f := by
  simp [WeightedSupFun.norm_def, supNorm_def]

end WeightedFunsNoMeas

section WeightedSpaces

/-- Measurable functions in `WeightedSupFun S w`, forming the Banach space `B_w(S)`. -/
def measurableWeightedSubmodule (S : Type*) [MeasurableSpace S] (w : S → ℝ) :
    Submodule ℝ (WeightedSupFun S w) where
  carrier := {f | Measurable f}
  zero_mem' := measurable_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- Probability measures with finite `w`-moment: `P_w = { p ∈ Δ(S) : ∫ w dp < ∞ }`. -/
def probWeightedSet (S : Type*) [MeasurableSpace S] (w : S → ℝ) : Set (Measure S) :=
  {p | IsProbabilityMeasure p ∧ Integrable w p}

variable {S : Type*} [MeasurableSpace S]

@[simp]
theorem mem_measurableWeightedSubmodule_iff {w : S → ℝ} {f : WeightedSupFun S w} :
    f ∈ measurableWeightedSubmodule S w ↔ Measurable f :=
  Iff.rfl

/-- `B_w(S)` is closed in `WeightedSupFun S w` for any positive weight `w`. -/
theorem isClosed_measurableWeightedSubmodule (w : S → ℝ) [IsPosWeight w] :
    IsClosed (measurableWeightedSubmodule S w : Set (WeightedSupFun S w)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  exact measurable_of_tendsto_metrizable (fun n ↦ hu n)
    (tendsto_pi_nhds.mpr fun s ↦ WeightedSupFun.tendsto_apply_of_tendsto hlim s)

/-- Completeness of the measurable weighted supremum space `B_w(S)`. -/
theorem completeSpace_measurableWeightedSubmodule (w : S → ℝ) [IsPosWeight w] :
    CompleteSpace (measurableWeightedSubmodule S w) :=
  (isClosed_measurableWeightedSubmodule w).completeSpace_coe

/-- The closed subset `V_w` of measurable weighted-bounded functions bounded below by
`cMin / (1 - γ)`. -/
def valueSet {A : Type*} [MeasurableSpace A] (M : MDP S A) (w : S → ℝ) :
    Set (WeightedSupFun S w) :=
  {f | Measurable f ∧ ∀ s, M.cMinDiv ≤ f s}

@[simp]
theorem mem_valueSet_iff {A : Type*} [MeasurableSpace A] {M : MDP S A} {w : S → ℝ}
    {f : WeightedSupFun S w} :
    f ∈ valueSet M w ↔ Measurable f ∧ ∀ s, M.cMinDiv ≤ f s :=
  Iff.rfl

/-- The constant function `cMin / (1 - γ)` belongs to `valueSet M w`. -/
theorem const_cMinDiv_mem_valueSet {A : Type*} [MeasurableSpace A] (M : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) :
    constWeightedSupFun hw M.cMinDiv ∈ valueSet M w :=
  ⟨measurable_const, fun _ ↦ le_rfl⟩

/-- `valueSet M w` is nonempty whenever `1 ≤ w` pointwise. -/
theorem valueSet_nonempty {A : Type*} [MeasurableSpace A] (M : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) : (valueSet M w).Nonempty :=
  ⟨constWeightedSupFun hw M.cMinDiv, const_cMinDiv_mem_valueSet M hw⟩

/-- `valueSet M w` is closed in `WeightedSupFun S w`. -/
theorem isClosed_valueSet {A : Type*} [MeasurableSpace A] (M : MDP S A) {w : S → ℝ}
    [IsPosWeight w] : IsClosed (valueSet M w) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  refine ⟨measurable_of_tendsto_metrizable (fun n ↦ (hu n).1)
      (tendsto_pi_nhds.mpr fun s ↦ WeightedSupFun.tendsto_apply_of_tendsto hlim s),
    fun s ↦ ge_of_tendsto (WeightedSupFun.tendsto_apply_of_tendsto hlim s)
      (Eventually.of_forall fun n ↦ (hu n).2 s)⟩

/-- `valueSet M w` is closed under nonnegative shifts by `c • w` when `w` is measurable. -/
theorem add_smul_weightFun_mem_valueSet {A : Type*} [MeasurableSpace A] (M : MDP S A) {w : S → ℝ}
    (hw_ge : ∀ s, 1 ≤ w s) (hw_m : Measurable w) {J : WeightedSupFun S w}
    (hJ : J ∈ valueSet M w) {c : ℝ} (hc : 0 ≤ c) :
    J + c • WeightedSupFun.weightFun (fun s ↦ zero_le_one.trans (hw_ge s)) ∈ valueSet M w := by
  refine ⟨hJ.1.add (hw_m.const_smul c), fun s ↦ ?_⟩
  rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, WeightedSupFun.weightFun_apply]
  linarith [hJ.2 s, mul_nonneg hc (zero_le_one.trans (hw_ge s))]

@[simp]
theorem mem_probWeightedSet_iff {w : S → ℝ} {p : Measure S} :
    p ∈ probWeightedSet S w ↔ IsProbabilityMeasure p ∧ Integrable w p :=
  Iff.rfl

/-- Remark (`rem:sup-norm`): when `w ≡ 1`, `P_w` coincides with all probability measures. -/
theorem probWeightedSet_const_one (p : Measure S) :
    p ∈ probWeightedSet S (fun _ ↦ 1) ↔ IsProbabilityMeasure p :=
  ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, integrable_const 1⟩⟩

/-- Any measurable function `f : WeightedSupFun S w` is integrable under any `p ∈ P_w`. -/
theorem integrable_of_mem_probWeightedSet {w : S → ℝ} {p : Measure S}
    (hp : p ∈ probWeightedSet S w) {f : WeightedSupFun S w} (hf : Measurable f) :
    Integrable f p := by
  obtain ⟨C, _, hC⟩ := f.bdd
  exact (hp.2.const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

end WeightedSpaces

/-! ### 3. Guarded Extended-Real Integrals -/

section ExtendedIntegral

variable {X : Type*} [MeasurableSpace X]

/-- Extended-real integral `∫⁺ v⁺ dμ - ∫⁺ v⁻ dμ` in `EReal`, guarding non-integrable tails
against Bochner `0`-totalization while agreeing with `(∫ v dμ : EReal)` when `v` is integrable. -/
def extIntegral (v : X → ℝ) (μ : Measure X) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (v x) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-v x) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional expansion of `extIntegral`. -/
theorem extIntegral_def (v : X → ℝ) (μ : Measure X) :
    extIntegral v μ =
      ((∫⁻ x, ENNReal.ofReal (v x) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, ENNReal.ofReal (-v x) ∂μ : ℝ≥0∞) : EReal) :=
  (rfl)

private theorem lintegral_neg_ne_top_of_bddBelow {v : X → ℝ} {b : ℝ} (hb : ∀ x, b ≤ v x)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∫⁻ x, ENNReal.ofReal (-v x) ∂μ ≠ ∞ := by
  have hle : ∀ x, ENNReal.ofReal (-v x) ≤ ENNReal.ofReal (max (-b) 0) := fun x ↦
    ENNReal.ofReal_le_ofReal (le_trans (neg_le_neg (hb x)) (le_max_left (-b) 0))
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
    ((lintegral_mono hle).trans_eq (MeasureTheory.lintegral_const _))

/-- If `v` is bounded below on `X` and `μ` is finite, then `extIntegral v μ ≠ ⊥`. -/
theorem extIntegral_ne_bot_of_bddBelow {v : X → ℝ} {b : ℝ} (hb : ∀ x, b ≤ v x)
    (μ : Measure X) [IsFiniteMeasure μ] :
    extIntegral v μ ≠ ⊥ := by
  rw [extIntegral_def]
  have hneg := lintegral_neg_ne_top_of_bddBelow hb μ
  by_cases hpos : ∫⁻ x, ENNReal.ofReal (v x) ∂μ = ∞
  · have hlt : ((∫⁻ x, ENNReal.ofReal (-v x) ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ := by
      simp [hneg]
    rw [hpos, EReal.coe_ennreal_top, EReal.top_sub hlt]
    exact top_ne_bot
  · rw [← EReal.coe_ennreal_toReal hpos, ← EReal.coe_ennreal_toReal hneg, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

private theorem coe_ofReal_sub_coe_ofReal_neg (t : ℝ) :
    ((ENNReal.ofReal t : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (-t) : ℝ≥0∞) : EReal) = (t : EReal) := by
  rcases le_total 0 t with ht | ht
  · have hneg : ENNReal.ofReal (-t) = 0 := ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ht)
    rw [hneg, EReal.coe_ennreal_zero, sub_zero, EReal.coe_ennreal_ofReal, max_eq_left ht]
  · have hpos : ENNReal.ofReal t = 0 := ENNReal.ofReal_of_nonpos ht
    have hnn : 0 ≤ -t := neg_nonneg.mpr ht
    rw [hpos, EReal.coe_ennreal_zero, zero_sub, EReal.coe_ennreal_ofReal, max_eq_left hnn,
      ← EReal.coe_neg, neg_neg]

/-- Constant functions integrate to themselves under a probability measure. -/
@[simp]
theorem extIntegral_const (c : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    extIntegral (fun _ ↦ c) μ = (c : EReal) := by
  rw [extIntegral_def, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  exact coe_ofReal_sub_coe_ofReal_neg c

/-- Monotonicity of `extIntegral` in the integrand. -/
theorem extIntegral_mono {v₁ v₂ : X → ℝ} (hle : ∀ x, v₁ x ≤ v₂ x) (μ : Measure X) :
    extIntegral v₁ μ ≤ extIntegral v₂ μ := by
  rw [extIntegral_def, extIntegral_def]
  have hp : ∫⁻ x, ENNReal.ofReal (v₁ x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (v₂ x) ∂μ :=
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x)
  have hn : ∫⁻ x, ENNReal.ofReal (-v₂ x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (-v₁ x) ∂μ :=
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hle x))
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hp)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn)

/-- A uniform lower bound `b ≤ v` lifts to `(b : EReal) ≤ extIntegral v μ` under a probability
measure. -/
theorem coe_le_extIntegral {v : X → ℝ} {b : ℝ} (hb : ∀ x, b ≤ v x) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    (b : EReal) ≤ extIntegral v μ := by
  simpa only [extIntegral_const] using extIntegral_mono hb μ

/-- On any integrable function, `extIntegral` agrees with the Bochner integral. -/
theorem extIntegral_eq_coe_integral {v : X → ℝ} {μ : Measure X} (hv : Integrable v μ) :
    extIntegral v μ = ((∫ x, v x ∂μ : ℝ) : EReal) := by
  have hp : ∫⁻ x, ENNReal.ofReal (v x) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hv.2.ne (lintegral_mono fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hn : ∫⁻ x, ENNReal.ofReal (-v x) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hv.2.ne (lintegral_mono fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [extIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hv]
  have hp_eq : ((∫⁻ x, ENNReal.ofReal (v x) ∂μ : ℝ≥0∞) : EReal) =
      (((∫⁻ x, ENNReal.ofReal (v x) ∂μ).toReal : ℝ) : EReal) :=
    (EReal.coe_ennreal_toReal hp).symm
  have hn_eq : ((∫⁻ x, ENNReal.ofReal (-v x) ∂μ : ℝ≥0∞) : EReal) =
      (((∫⁻ x, ENNReal.ofReal (-v x) ∂μ).toReal : ℝ) : EReal) :=
    (EReal.coe_ennreal_toReal hn).symm
  rw [hp_eq, hn_eq, ← EReal.coe_sub]

/-- Shift identity: for a measurable function `v` bounded below by `b` under a probability measure,
`extIntegral v μ = (b : EReal) + ((∫⁻ x, ENNReal.ofReal (v x - b) ∂μ : ℝ≥0∞) : EReal)`. -/
theorem extIntegral_eq_coe_add_lintegral_sub {v : X → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ x, b ≤ v x) (μ : Measure X) [IsProbabilityMeasure μ] :
    extIntegral v μ =
      (b : EReal) + ((∫⁻ x, ENNReal.ofReal (v x - b) ∂μ : ℝ≥0∞) : EReal) := by
  have heq : ∀ x, ENNReal.ofReal (v x - b) + ENNReal.ofReal (-v x) + ENNReal.ofReal b =
      ENNReal.ofReal (v x) + ENNReal.ofReal (-b) := fun x ↦ by
    have hvb : 0 ≤ v x - b := sub_nonneg.mpr (hb x)
    rcases le_total 0 b with hb0 | hb0
    · have hv0 : 0 ≤ v x := hb0.trans (hb x)
      rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hv0),
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hb0), add_zero, add_zero,
        ← ENNReal.ofReal_add hvb hb0, sub_add_cancel]
    · have hnb : 0 ≤ -b := neg_nonneg.mpr hb0
      rw [ENNReal.ofReal_of_nonpos hb0, add_zero]
      rcases le_total 0 (v x) with hv0 | hv0
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hv0), add_zero,
          ← ENNReal.ofReal_add hv0 hnb, sub_eq_add_neg]
      · have hnv : 0 ≤ -v x := neg_nonneg.mpr hv0
        rw [ENNReal.ofReal_of_nonpos hv0, zero_add, ← ENNReal.ofReal_add hvb hnv]
        congr 1
        ring
  have hm1 : Measurable fun x ↦ ENNReal.ofReal (v x - b) :=
    ENNReal.measurable_ofReal.comp (hv.sub measurable_const)
  have hm2 : Measurable fun x ↦ ENNReal.ofReal (-v x) :=
    ENNReal.measurable_ofReal.comp hv.neg
  have hm12 : Measurable fun x ↦ ENNReal.ofReal (v x - b) + ENNReal.ofReal (-v x) := hm1.add hm2
  have hm3 : Measurable fun x ↦ ENNReal.ofReal (v x) :=
    ENNReal.measurable_ofReal.comp hv
  have h1 : (∫⁻ x, ENNReal.ofReal (v x - b) ∂μ) + (∫⁻ x, ENNReal.ofReal (-v x) ∂μ) +
      ENNReal.ofReal b = (∫⁻ x, ENNReal.ofReal (v x) ∂μ) + ENNReal.ofReal (-b) := by
    have h1a : (∫⁻ x, ENNReal.ofReal (v x - b) ∂μ) + (∫⁻ x, ENNReal.ofReal (-v x) ∂μ) +
        (∫⁻ _, ENNReal.ofReal b ∂μ) =
        (∫⁻ x, ENNReal.ofReal (v x) ∂μ) + (∫⁻ _, ENNReal.ofReal (-b) ∂μ) := by
      rw [← lintegral_add_left hm1, ← lintegral_add_left hm12, ← lintegral_add_left hm3]
      exact lintegral_congr heq
    simpa [lintegral_const, measure_univ] using h1a
  have hneg_fin : ∫⁻ x, ENNReal.ofReal (-v x) ∂μ ≠ ∞ := lintegral_neg_ne_top_of_bddBelow hb μ
  by_cases hpos_top : ∫⁻ x, ENNReal.ofReal (v x) ∂μ = ∞
  · have hleft_top : ∫⁻ x, ENNReal.ofReal (v x - b) ∂μ = ∞ := by
      have h1' := h1
      rw [hpos_top, top_add] at h1'
      have hs1 := (ENNReal.add_eq_top.mp h1').resolve_right ENNReal.ofReal_ne_top
      exact (ENNReal.add_eq_top.mp hs1).resolve_right hneg_fin
    rw [extIntegral_def, hpos_top, hleft_top, EReal.coe_ennreal_top,
      EReal.top_sub (by simp [hneg_fin]), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · have hleft_fin : ∫⁻ x, ENNReal.ofReal (v x - b) ∂μ ≠ ∞ := by
      intro ht
      rw [ht, top_add, top_add] at h1
      exact ENNReal.add_ne_top.mpr ⟨hpos_top, ENNReal.ofReal_ne_top⟩ h1.symm
    have htoReal := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hleft_fin, hneg_fin⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hleft_fin hneg_fin,
      ENNReal.toReal_add hpos_top ENNReal.ofReal_ne_top] at htoReal
    rw [extIntegral_def, ← EReal.coe_ennreal_toReal hpos_top, ← EReal.coe_ennreal_toReal hneg_fin,
      ← EReal.coe_ennreal_toReal hleft_fin, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    rcases le_total 0 b with hb0 | hb0
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hb0), ENNReal.toReal_zero, add_zero,
        ENNReal.toReal_ofReal hb0] at htoReal
      linarith
    · rw [ENNReal.ofReal_of_nonpos hb0, ENNReal.toReal_zero, add_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hb0)] at htoReal
      linarith

/-- If a measurable function bounded below is not integrable under a finite measure, its
`extIntegral` is `⊤`. -/
theorem extIntegral_eq_top_of_not_integrable {v : X → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ x, b ≤ v x) {μ : Measure X} [IsFiniteMeasure μ] (hnot : ¬ Integrable v μ) :
    extIntegral v μ = ⊤ := by
  have hneg_fin : ∫⁻ x, ENNReal.ofReal (-v x) ∂μ ≠ ∞ := lintegral_neg_ne_top_of_bddBelow hb μ
  have hpos_top : ∫⁻ x, ENNReal.ofReal (v x) ∂μ = ∞ := by
    by_contra hpos_fin
    apply hnot
    refine ⟨hv.aestronglyMeasurable, ?_⟩
    have hsplit : (fun x ↦ ‖v x‖ₑ) = fun x ↦ ENNReal.ofReal (v x) + ENNReal.ofReal (-v x) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (v x) with h | h
      · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
      · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
    have hm : Measurable fun x ↦ ENNReal.ofReal (v x) := ENNReal.measurable_ofReal.comp hv
    rw [HasFiniteIntegral, hsplit, lintegral_add_left hm]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hpos_fin, lt_top_iff_ne_top.mpr hneg_fin⟩
  rw [extIntegral_def, hpos_top, EReal.coe_ennreal_top]
  exact EReal.top_sub (by simp [hneg_fin])

/-- Characterization of `extIntegral v μ ≠ ⊤` as integrability when `v` is measurable and
bounded below under a finite measure. -/
theorem extIntegral_ne_top_iff_integrable {v : X → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ x, b ≤ v x) {μ : Measure X} [IsFiniteMeasure μ] :
    extIntegral v μ ≠ ⊤ ↔ Integrable v μ := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (extIntegral_eq_top_of_not_integrable hv hb hnot)
  · intro hint
    rw [extIntegral_eq_coe_integral hint]
    exact EReal.coe_ne_top _

end ExtendedIntegral

/-! ### 4. Policy Kernels, Path Measure, Value Function, and Bellman Operators -/

section PoliciesAndBellman

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Deterministic policy `s ↦ δ_{d(s)}` associated to a measurable selector `d : S → A`. -/
def detPolicy (d : S → A) (hd : Measurable d) : Kernel S A :=
  Kernel.deterministic d hd

/-- Definitional expansion of `detPolicy`. -/
theorem detPolicy_def (d : S → A) (hd : Measurable d) :
    detPolicy d hd = Kernel.deterministic d hd :=
  (rfl)

/-- Evaluation of `detPolicy d hd s`. -/
@[simp]
theorem detPolicy_apply (d : S → A) (hd : Measurable d) (s : S) :
    detPolicy d hd s = Measure.dirac (d s) :=
  (rfl)

/-- `detPolicy d hd` is a Markov kernel. -/
scoped instance instIsMarkovKernelDetPolicy (d : S → A) (hd : Measurable d) :
    IsMarkovKernel (detPolicy d hd) := by
  rw [detPolicy_def]
  infer_instance

/-- Open-loop deterministic policy `s ↦ δ_a` selecting fixed action `a : A` in every state. -/
def openLoopPolicy (a : A) : Kernel S A :=
  Kernel.const S (Measure.dirac a)

/-- Evaluation of `openLoopPolicy a` at any state `s` is `Measure.dirac a`. -/
@[simp]
theorem openLoopPolicy_apply (a : A) (s : S) :
    openLoopPolicy a s = Measure.dirac a := by
  rw [openLoopPolicy, Kernel.const_apply]

/-- `openLoopPolicy a` is a Markov kernel. -/
scoped instance instIsMarkovKernelOpenLoopPolicy (a : A) :
    IsMarkovKernel (openLoopPolicy (S := S) a) := by
  rw [openLoopPolicy]
  infer_instance

/-- Per-step policy cost `c_π(s) = ∫ a, c(s, a) π(da | s)`. -/
def policyCost (M : MDP S A) (π : Kernel S A) (s : S) : ℝ :=
  ∫ a, M.cost (s, a) ∂(π s)

/-- Definitional expansion of `policyCost`. -/
theorem policyCost_def (M : MDP S A) (π : Kernel S A) (s : S) :
    policyCost M π s = ∫ a, M.cost (s, a) ∂(π s) :=
  (rfl)

/-- `policyCost M π` is measurable for any s-finite (in particular Markov) policy kernel `π`. -/
theorem measurable_policyCost (M : MDP S A) (π : Kernel S A) [IsSFiniteKernel π] :
    Measurable (policyCost M π) :=
  (M.measurable_cost.stronglyMeasurable.integral_kernel_prod_right').measurable

/-- `policyCost` under `detPolicy d hd` equals `s ↦ M.cost (s, d s)`. -/
@[simp]
theorem policyCost_detPolicy (M : MDP S A) (d : S → A) (hd : Measurable d) (s : S) :
    policyCost M (detPolicy d hd) s = M.cost (s, d s) := by
  rw [policyCost_def, detPolicy_apply]
  exact integral_dirac' (fun a ↦ M.cost (s, a)) (d s)
    (M.measurable_cost.comp measurable_prodMk_left).stronglyMeasurable

/-- `policyCost` under `openLoopPolicy a` equals `s ↦ M.cost (s, a)`. -/
@[simp]
theorem policyCost_openLoopPolicy (M : MDP S A) (a : A) (s : S) :
    policyCost M (openLoopPolicy a) s = M.cost (s, a) := by
  rw [policyCost_def, openLoopPolicy_apply]
  exact integral_dirac' (fun b ↦ M.cost (s, b)) a
    (M.measurable_cost.comp measurable_prodMk_left).stronglyMeasurable

/-- Policy-induced state transition kernel `P_π(ds' | s) = ∫_A π(da | s) P(ds' | s, a)`. -/
def policyNextKernel (M : MDP S A) (π : Kernel S A) : Kernel S S :=
  M.kernel ∘ₖ (Kernel.id ×ₖ π)

/-- Definitional expansion of `policyNextKernel`. -/
theorem policyNextKernel_def (M : MDP S A) (π : Kernel S A) :
    policyNextKernel M π = M.kernel ∘ₖ (Kernel.id ×ₖ π) :=
  (rfl)

/-- `policyNextKernel M π` is a Markov kernel whenever `π` is a Markov kernel. -/
theorem isMarkovKernel_policyNextKernel (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    IsMarkovKernel (policyNextKernel M π) := by
  rw [policyNextKernel_def]
  infer_instance

/-- For any measurable `f : S → ℝ≥0∞`,
`∫⁻ s', f s' ∂(policyNextKernel M π s) = ∫⁻ a, ∫⁻ s', f s' ∂(M.kernel (s, a)) ∂(π s)`. -/
theorem lintegral_policyNextKernel (M : MDP S A) (π : Kernel S A) [IsSFiniteKernel π]
    {f : S → ℝ≥0∞} (hf : Measurable f) (s : S) :
    ∫⁻ s', f s' ∂(policyNextKernel M π s) =
      ∫⁻ a, ∫⁻ s', f s' ∂(M.kernel (s, a)) ∂(π s) := by
  rw [policyNextKernel_def, Kernel.comp_apply,
    Measure.lintegral_bind (M.kernel.measurable.aemeasurable) hf.aemeasurable]
  exact Kernel.lintegral_id_prod (hf.lintegral_kernel) π s

/-- Evaluation of `policyNextKernel M (openLoopPolicy a) s` equals `M.kernel (s, a)`. -/
@[simp]
theorem policyNextKernel_openLoopPolicy (M : MDP S A) (a : A) (s : S) :
    policyNextKernel M (openLoopPolicy a) s = M.kernel (s, a) := by
  ext U hU
  rw [policyNextKernel_def, Kernel.comp_apply,
    Measure.bind_apply hU (M.kernel.measurable.aemeasurable),
    Kernel.lintegral_id_prod (M.kernel.measurable_coe hU) (openLoopPolicy a) s,
    openLoopPolicy_apply]
  exact lintegral_dirac' a ((M.kernel.measurable_coe hU).comp measurable_prodMk_left)

/-- Evaluation of `policyNextKernel M (detPolicy d hd) s` equals `M.kernel (s, d s)`. -/
@[simp]
theorem policyNextKernel_detPolicy (M : MDP S A) (d : S → A) (hd : Measurable d) (s : S) :
    policyNextKernel M (detPolicy d hd) s = M.kernel (s, d s) := by
  ext U hU
  rw [policyNextKernel_def, Kernel.comp_apply,
    Measure.bind_apply hU (M.kernel.measurable.aemeasurable),
    Kernel.lintegral_id_prod (M.kernel.measurable_coe hU) (detPolicy d hd) s,
    detPolicy_apply]
  exact lintegral_dirac' (d s) ((M.kernel.measurable_coe hU).comp measurable_prodMk_left)

/-- State-action transition kernel `(S_t, A_t) ↦ (S_{t+1}, A_{t+1})` under policy `π`. -/
def stepKernel (M : MDP S A) (π : Kernel S A) : Kernel (S × A) (S × A) :=
  (Kernel.id ×ₖ π) ∘ₖ M.kernel

/-- Definitional expansion of `stepKernel`. -/
theorem stepKernel_def (M : MDP S A) (π : Kernel S A) :
    stepKernel M π = (Kernel.id ×ₖ π) ∘ₖ M.kernel :=
  (rfl)

/-- `stepKernel M π` is a Markov kernel whenever `π` is a Markov kernel. -/
theorem isMarkovKernel_stepKernel (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    IsMarkovKernel (stepKernel M π) := by
  rw [stepKernel_def]
  infer_instance

/-- Canonical Ionescu–Tulcea path measure on `(ℕ → S × A)` induced by policy `π` started from state
`s`, constructed via `TauCeti.Probability.markovChainLaw`. -/
def pathMeasure (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    Measure (ℕ → S × A) :=
  @markovChainLaw (S × A) _ ((Kernel.id ×ₖ π) s) (stepKernel M π)
    (isMarkovKernel_stepKernel M π)

/-- Definitional expansion of `pathMeasure`. -/
theorem pathMeasure_def (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    pathMeasure M π s =
      @markovChainLaw (S × A) _ ((Kernel.id ×ₖ π) s) (stepKernel M π)
        (isMarkovKernel_stepKernel M π) :=
  (rfl)

/-- `pathMeasure M π s` is a probability measure. -/
theorem isProbabilityMeasure_pathMeasure (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    IsProbabilityMeasure (pathMeasure M π s) := by
  rw [pathMeasure_def]
  infer_instance

/-- Infinite-horizon discounted value function `V^π(s)` in `EReal` (`eq:value`), shifted by
`cMin / (1 - γ)` so that every summand `γ^t * (c(S_t, A_t) - cMin)` is nonnegative and
well-defined for every policy `π ∈ Π`. -/
def valueFn (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) : EReal :=
  ((M.cMinDiv : ℝ) : EReal) +
    ((∑' t : ℕ, ENNReal.ofReal (M.γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal (M.cost (ω t) - M.cMin) ∂(pathMeasure M π s) : ℝ≥0∞) : EReal)

/-- Definitional expansion of `valueFn`. -/
theorem valueFn_def (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    valueFn M π s = ((M.cMinDiv : ℝ) : EReal) +
      ((∑' t : ℕ, ENNReal.ofReal (M.γ ^ t) *
        ∫⁻ ω, ENNReal.ofReal (M.cost (ω t) - M.cMin) ∂(pathMeasure M π s) : ℝ≥0∞) : EReal) :=
  (rfl)

/-- Every policy value function is bounded below by `cMin / (1 - γ)`. -/
theorem cMinDiv_le_valueFn (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    (M.cMinDiv : EReal) ≤ valueFn M π s := by
  rw [valueFn_def]
  exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)

/-- Optimality of a policy `π` (`eq:opt`): `V^π(s) ≤ V^{π'}(s)` for all states `s` and all
policies `π'`. -/
def IsOptimalPolicy (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] : Prop :=
  ∀ (π' : Kernel S A) [IsMarkovKernel π'] (s : S), valueFn M π s ≤ valueFn M π' s

/-- Equational characterization of `IsOptimalPolicy`. -/
theorem isOptimalPolicy_iff (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    IsOptimalPolicy M π ↔
      ∀ (π' : Kernel S A) [IsMarkovKernel π'] (s : S), valueFn M π s ≤ valueFn M π' s :=
  Iff.rfl

/-- Extended-real state-action Bellman evaluation `c(s, a) + γ * extIntegral v (P(· | s, a))`. -/
def bellmanActionEReal (M : MDP S A) (v : S → ℝ) (s : S) (a : A) : EReal :=
  (M.cost (s, a) : EReal) + (M.γ : EReal) * extIntegral v (M.kernel (s, a))

/-- Definitional expansion of `bellmanActionEReal`. -/
theorem bellmanActionEReal_def (M : MDP S A) (v : S → ℝ) (s : S) (a : A) :
    bellmanActionEReal M v s a =
      (M.cost (s, a) : EReal) + (M.γ : EReal) * extIntegral v (M.kernel (s, a)) :=
  (rfl)

/-- Extended-real policy Bellman operator
`[B^π v](s) = ∫_A c(s, a) π(da | s) + γ * ∫_S v(s') P_π(ds' | s)`. -/
def bellmanOpEReal (M : MDP S A) (π : Kernel S A) (v : S → ℝ) (s : S) : EReal :=
  extIntegral (fun a ↦ M.cost (s, a)) (π s) +
    (M.γ : EReal) * extIntegral v (policyNextKernel M π s)

/-- Definitional expansion of `bellmanOpEReal`. -/
theorem bellmanOpEReal_def (M : MDP S A) (π : Kernel S A) (v : S → ℝ) (s : S) :
    bellmanOpEReal M π v s =
      extIntegral (fun a ↦ M.cost (s, a)) (π s) +
        (M.γ : EReal) * extIntegral v (policyNextKernel M π s) :=
  (rfl)

/-- Extended-real Bellman optimality operator
`[B^\star v](s) = \inf_{a ∈ A} (c(s, a) + γ * ∫ v(s') P(ds' | s, a))`. -/
def bellmanOptOpEReal (M : MDP S A) (v : S → ℝ) (s : S) : EReal :=
  ⨅ a : A, bellmanActionEReal M v s a

/-- Definitional expansion of `bellmanOptOpEReal`. -/
theorem bellmanOptOpEReal_def (M : MDP S A) (v : S → ℝ) (s : S) :
    bellmanOptOpEReal M v s = ⨅ a : A, bellmanActionEReal M v s a :=
  (rfl)

/-- Real-valued policy Bellman operator `[B^π v](s) = c_π(s) + γ ∫ v(s') P_π(ds' | s)`. -/
def bellmanOpReal (M : MDP S A) (π : Kernel S A) (v : S → ℝ) (s : S) : ℝ :=
  policyCost M π s + M.γ * ∫ s', v s' ∂(policyNextKernel M π s)

/-- Definitional expansion of `bellmanOpReal`. -/
theorem bellmanOpReal_def (M : MDP S A) (π : Kernel S A) (v : S → ℝ) (s : S) :
    bellmanOpReal M π v s = policyCost M π s + M.γ * ∫ s', v s' ∂(policyNextKernel M π s) :=
  (rfl)

/-- Real-valued Bellman optimality operator obtained by `.toReal` from `bellmanOptOpEReal`. -/
def bellmanOptOpReal (M : MDP S A) (v : S → ℝ) (s : S) : ℝ :=
  (bellmanOptOpEReal M v s).toReal

/-- Definitional expansion of `bellmanOptOpReal`. -/
theorem bellmanOptOpReal_def (M : MDP S A) (v : S → ℝ) (s : S) :
    bellmanOptOpReal M v s = (bellmanOptOpEReal M v s).toReal :=
  (rfl)

/-- One-step greedy policy set `G(v) = { π ∈ Π : B^π v = B^\star v }`. -/
def greedySet (M : MDP S A) (v : S → ℝ) : Set (Kernel S A) :=
  {π | IsMarkovKernel π ∧ ∀ s, bellmanOpEReal M π v s = bellmanOptOpEReal M v s}

@[simp]
theorem mem_greedySet_iff {M : MDP S A} {v : S → ℝ} {π : Kernel S A} :
    π ∈ greedySet M v ↔ IsMarkovKernel π ∧ ∀ s, bellmanOpEReal M π v s = bellmanOptOpEReal M v s :=
  Iff.rfl

/-- Whenever `c(s, ·)` is `π(s)`-integrable and `v` is `P_π(·|s)`-integrable, `bellmanOpEReal`
equals `((bellmanOpReal M π v s : ℝ) : EReal)`. -/
theorem bellmanOpEReal_eq_coe_real (M : MDP S A) (π : Kernel S A) {v : S → ℝ} {s : S}
    (hc : Integrable (fun a ↦ M.cost (s, a)) (π s))
    (hv : Integrable v (policyNextKernel M π s)) :
    bellmanOpEReal M π v s = (bellmanOpReal M π v s : EReal) := by
  rw [bellmanOpEReal_def, bellmanOpReal_def, extIntegral_eq_coe_integral hc,
    extIntegral_eq_coe_integral hv, policyCost_def]
  simp [EReal.coe_add, EReal.coe_mul]

/-- Lower bound for `bellmanActionEReal` when `b ≤ v`. -/
theorem coe_le_bellmanActionEReal (M : MDP S A) {v : S → ℝ} {b : ℝ} (hb : ∀ s', b ≤ v s')
    (s : S) (a : A) :
    ((M.cMin + M.γ * b : ℝ) : EReal) ≤ bellmanActionEReal M v s a := by
  rw [bellmanActionEReal_def, EReal.coe_add, EReal.coe_mul]
  exact add_le_add (EReal.coe_le_coe_iff.mpr (M.cMin_le (s, a)))
    (mul_le_mul_of_nonneg_left (coe_le_extIntegral hb (M.kernel (s, a)))
      (EReal.coe_nonneg.mpr M.γ_nonneg))

/-- Lower bound for `bellmanOptOpEReal` when `b ≤ v`. -/
theorem coe_le_bellmanOptOpEReal (M : MDP S A) {v : S → ℝ} {b : ℝ} (hb : ∀ s', b ≤ v s')
    (s : S) :
    ((M.cMin + M.γ * b : ℝ) : EReal) ≤ bellmanOptOpEReal M v s :=
  le_iInf fun a ↦ coe_le_bellmanActionEReal M hb s a

/-- `bellmanOptOpEReal M v s ≠ ⊥` whenever `v` is bounded below. -/
theorem bellmanOptOpEReal_ne_bot_of_bddBelow (M : MDP S A) {v : S → ℝ} {b : ℝ}
    (hb : ∀ s', b ≤ v s') (s : S) :
    bellmanOptOpEReal M v s ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (coe_le_bellmanOptOpEReal M hb s))

/-- When `bellmanOptOpEReal M v s ≠ ⊤` and `v` is bounded below, `bellmanOptOpReal` recovers
`bellmanOptOpEReal`. -/
theorem coe_bellmanOptOpReal_eq_of_ne_top (M : MDP S A) {v : S → ℝ} {b : ℝ} (hb : ∀ s', b ≤ v s')
    {s : S} (htop : bellmanOptOpEReal M v s ≠ ⊤) :
    (bellmanOptOpReal M v s : EReal) = bellmanOptOpEReal M v s :=
  EReal.coe_toReal htop (bellmanOptOpEReal_ne_bot_of_bddBelow M hb s)

/-- Dynamic programming solvability of an MDP `M` with respect to weight `w`. -/
structure IsDPSolvable (M : MDP S A) (w : S → ℝ) : Prop where
  /-- `B^\star v` is finite everywhere for every `v ∈ V_w`. -/
  opt_ne_top : ∀ v ∈ valueSet M w, ∀ s, bellmanOptOpEReal M v s ≠ ⊤
  /-- `B^\star` maps `V_w` into `V_w`. -/
  opt_mapsTo : ∀ v ∈ valueSet M w, ∃ v' ∈ valueSet M w, ∀ s, v' s = bellmanOptOpReal M v s
  /-- Existence of an optimal value function `V^\star ∈ V_w` achieved by some policy. -/
  exists_optVal : ∃ Vstar ∈ valueSet M w,
    (∀ (π : Kernel S A) [IsMarkovKernel π] (s : S), (Vstar s : EReal) ≤ valueFn M π s) ∧
    (∃ (π : Kernel S A) (_ : IsMarkovKernel π), ∀ s, valueFn M π s = (Vstar s : EReal)) ∧
    (∀ s, bellmanOptOpEReal M Vstar s = (Vstar s : EReal))

/-- Any two functions in `V_w` satisfying the DP optimality condition coincide. -/
theorem optVal_unique_of_isDPSolvable {M : MDP S A} {w : S → ℝ} {V₁ V₂ : WeightedSupFun S w}
    (h1_le : ∀ (π : Kernel S A) [IsMarkovKernel π] (s : S), (V₁ s : EReal) ≤ valueFn M π s)
    (h1_att : ∃ (π : Kernel S A) (_ : IsMarkovKernel π), ∀ s, valueFn M π s = (V₁ s : EReal))
    (h2_le : ∀ (π : Kernel S A) [IsMarkovKernel π] (s : S), (V₂ s : EReal) ≤ valueFn M π s)
    (h2_att : ∃ (π : Kernel S A) (_ : IsMarkovKernel π), ∀ s, valueFn M π s = (V₂ s : EReal)) :
    V₁ = V₂ := by
  ext s
  obtain ⟨π₁, hπ₁, hV₁⟩ := h1_att
  obtain ⟨π₂, hπ₂, hV₂⟩ := h2_att
  have h12 : (V₁ s : EReal) ≤ (V₂ s : EReal) := (h1_le π₂ s).trans_eq (hV₂ s)
  have h21 : (V₂ s : EReal) ≤ (V₁ s : EReal) := (h2_le π₁ s).trans_eq (hV₁ s)
  exact EReal.coe_le_coe_iff.mp h12 |>.antisymm (EReal.coe_le_coe_iff.mp h21)

/-- The canonical unique optimal value function `V^\star ∈ V_w` of a DP-solvable MDP. -/
def optValueFun {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w) : WeightedSupFun S w :=
  Classical.choose hDP.exists_optVal

/-- `optValueFun hDP` belongs to `valueSet M w`. -/
theorem optValueFun_mem {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w) :
    optValueFun hDP ∈ valueSet M w :=
  (Classical.choose_spec hDP.exists_optVal).1

/-- `optValueFun hDP` is a pointwise lower bound on `valueFn M π` for every Markov policy `π`. -/
theorem optValueFun_le_valueFn {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    (optValueFun hDP s : EReal) ≤ valueFn M π s :=
  (Classical.choose_spec hDP.exists_optVal).2.1 π s

/-- Existence of a policy attaining `optValueFun hDP`. -/
theorem exists_policy_valueFn_eq_optValueFun {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w) :
    ∃ (π : Kernel S A) (_ : IsMarkovKernel π), ∀ s, valueFn M π s = (optValueFun hDP s : EReal) :=
  (Classical.choose_spec hDP.exists_optVal).2.2.1

/-- `optValueFun hDP` solves the Bellman optimality equation `B^\star V^\star = V^\star`. -/
theorem bellmanOptOpEReal_optValueFun {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w) (s : S) :
    bellmanOptOpEReal M (optValueFun hDP) s = (optValueFun hDP s : EReal) :=
  (Classical.choose_spec hDP.exists_optVal).2.2.2 s

/-- Real-valued Bellman optimality equation for `optValueFun hDP`. -/
theorem bellmanOptOpReal_optValueFun {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w) (s : S) :
    bellmanOptOpReal M (optValueFun hDP) s = optValueFun hDP s := by
  rw [bellmanOptOpReal_def, bellmanOptOpEReal_optValueFun]
  exact EReal.toReal_coe _

/-- Uniqueness characterization of `optValueFun hDP`. -/
theorem eq_optValueFun {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w) {V : WeightedSupFun S w}
    (h_le : ∀ (π : Kernel S A) [IsMarkovKernel π] (s : S), (V s : EReal) ≤ valueFn M π s)
    (h_att : ∃ (π : Kernel S A) (_ : IsMarkovKernel π), ∀ s, valueFn M π s = (V s : EReal)) :
    V = optValueFun hDP :=
  optVal_unique_of_isDPSolvable h_le h_att (optValueFun_le_valueFn hDP)
    (exists_policy_valueFn_eq_optValueFun hDP)

/-- Real-valued operator `B^\star : V_w → V_w` bundled inside `WeightedSupFun S w`. -/
def bellmanOptFun {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w)
    (v : WeightedSupFun S w) (hv : v ∈ valueSet M w) : WeightedSupFun S w :=
  Classical.choose (hDP.opt_mapsTo v hv)

/-- `bellmanOptFun` lies in `valueSet M w`. -/
theorem bellmanOptFun_mem {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w)
    {v : WeightedSupFun S w} (hv : v ∈ valueSet M w) :
    bellmanOptFun hDP v hv ∈ valueSet M w :=
  (Classical.choose_spec (hDP.opt_mapsTo v hv)).1

/-- Pointwise evaluation of `bellmanOptFun` equals `bellmanOptOpReal`. -/
@[simp]
theorem bellmanOptFun_apply {M : MDP S A} {w : S → ℝ} (hDP : IsDPSolvable M w)
    {v : WeightedSupFun S w} (hv : v ∈ valueSet M w) (s : S) :
    bellmanOptFun hDP v hv s = bellmanOptOpReal M v s :=
  (Classical.choose_spec (hDP.opt_mapsTo v hv)).2 s

end PoliciesAndBellman

/-! ### 5. `(κ, w)`-Policy Stability and `(κ̄, w̄)`-Model Stability -/

section Stability

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- `(κ, w)`-stability of a policy `π` (`def:stability`): `0 < κ`, `γ * κ < 1`,
`c(s, ·)` is `π(s)`-integrable with `‖c_π‖_w < ∞`, and `w` is `P_π(·|s)`-integrable with
`∫ w(s') P_π(ds'|s) ≤ κ * w(s)`. -/
structure IsPolicyStable (M : MDP S A) (κ : ℝ) (w : S → ℝ) (π : Kernel S A) : Prop where
  /-- Positivity of `κ`. -/
  κ_pos : 0 < κ
  /-- Strict contraction condition `γ * κ < 1`. -/
  γ_mul_κ_lt_one : M.γ * κ < 1
  /-- Integrability of stage cost under `π(·|s)`. -/
  integrable_cost : ∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s)
  /-- Finite weighted norm `‖c_π‖_w < ∞`. -/
  cost_bdd : ∃ C ≥ 0, ∀ s, |policyCost M π s| ≤ C * w s
  /-- Integrability of the weight under `P_π(·|s)`. -/
  integrable_weight : ∀ s, Integrable w (policyNextKernel M π s)
  /-- Weighted Lyapunov drift inequality `∫ w(s') P_π(ds'|s) ≤ κ * w(s)`. -/
  drift : ∀ s, ∫ s', w s' ∂(policyNextKernel M π s) ≤ κ * w s

/-- Equational characterization of `IsPolicyStable`. -/
theorem isPolicyStable_iff {M : MDP S A} {κ : ℝ} {w : S → ℝ} {π : Kernel S A} :
    IsPolicyStable M κ w π ↔
      0 < κ ∧ M.γ * κ < 1 ∧
      (∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s)) ∧
      (∃ C ≥ 0, ∀ s, |policyCost M π s| ≤ C * w s) ∧
      (∀ s, Integrable w (policyNextKernel M π s)) ∧
      (∀ s, ∫ s', w s' ∂(policyNextKernel M π s) ≤ κ * w s) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Set `Π_S(κ, w)` of all `(κ, w)`-stable Markov policies for `M`. -/
def policyStableSet (M : MDP S A) (κ : ℝ) (w : S → ℝ) : Set (Kernel S A) :=
  {π | IsMarkovKernel π ∧ IsPolicyStable M κ w π}

@[simp]
theorem mem_policyStableSet_iff {M : MDP S A} {κ : ℝ} {w : S → ℝ} {π : Kernel S A} :
    π ∈ policyStableSet M κ w ↔ IsMarkovKernel π ∧ IsPolicyStable M κ w π :=
  Iff.rfl

/-- Remark (`main.tex:272-274`): when `w ≡ 1` and `κ = 1`, `IsPolicyStable M 1 (fun _ ↦ 1) π`
reduces to uniform boundedness of `|c_π|` (plus `π`-integrability of `c(s, ·)`). -/
theorem isPolicyStable_const_one_iff (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    IsPolicyStable M 1 (fun _ ↦ 1) π ↔
      (∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s)) ∧
      ∃ C ≥ 0, ∀ s, |policyCost M π s| ≤ C := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  constructor
  · intro h
    refine ⟨h.integrable_cost, ?_⟩
    obtain ⟨C, hC, hb⟩ := h.cost_bdd
    exact ⟨C, hC, fun s ↦ by simpa using hb s⟩
  · rintro ⟨hint, C, hC, hb⟩
    refine ⟨zero_lt_one, by simpa using M.γ_lt_one, hint,
      ⟨C, hC, fun s ↦ by simpa using hb s⟩,
      fun _ ↦ integrable_const (1 : ℝ), fun s ↦ ?_⟩
    simp [integral_const, probReal_univ]

/-- `(κ̄, w̄)`-stability of an MDP model `M` (`def:model-stability`, Hernández-Lerma–Lasserre
Assumption 8.3.2): `0 < κ̄`, `γ * κ̄ < 1`, `∃ c_max, ∀ s a, |c(s, a)| ≤ c_max * w̄(s)`, and
`∫ w̄(s') P(ds'|s, a) ≤ κ̄ * w̄(s)` for all `s, a`. -/
structure IsModelStable (M : MDP S A) (κBar : ℝ) (wBar : S → ℝ) : Prop where
  /-- Positivity of `κ̄`. -/
  κBar_pos : 0 < κBar
  /-- Strict contraction condition `γ * κ̄ < 1`. -/
  γ_mul_κBar_lt_one : M.γ * κBar < 1
  /-- Uniform weighted per-step cost bound `|c(s, a)| ≤ cMax * w̄(s)`. -/
  cost_bdd : ∃ cMax ≥ 0, ∀ s a, |M.cost (s, a)| ≤ cMax * wBar s
  /-- Integrability of `w̄` under `P(·|s, a)`. -/
  integrable_weight : ∀ s a, Integrable wBar (M.kernel (s, a))
  /-- Uniform weighted Lyapunov drift `∫ w̄(s') P(ds'|s, a) ≤ κ̄ * w̄(s)`. -/
  drift : ∀ s a, ∫ s', wBar s' ∂(M.kernel (s, a)) ≤ κBar * wBar s

/-- Remark (`rem:pi-better`): `(κ̄, w̄)`-stability of `M` implies every Markov policy `π` is
`(κ̄, w̄)`-stable (for any measurable `w̄ ≥ 1`). -/
theorem IsModelStable.isPolicyStable {M : MDP S A} {κBar : ℝ} {wBar : S → ℝ}
    (hM : IsModelStable M κBar wBar) (hw_ge : ∀ s, 1 ≤ wBar s) (hw_m : Measurable wBar)
    (π : Kernel S A) [IsMarkovKernel π] :
    IsPolicyStable M κBar wBar π := by
  obtain ⟨cMax, hcMax, hcost⟩ := hM.cost_bdd
  have hc_int : ∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s) := fun s ↦
    (integrable_const (cMax * wBar s)).mono'
      (M.measurable_cost.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun a ↦ hcost s a)
  have hc_bdd : ∀ s, |policyCost M π s| ≤ cMax * wBar s := fun s ↦ by
    calc |∫ a, M.cost (s, a) ∂(π s)|
        ≤ ∫ a, |M.cost (s, a)| ∂(π s) := abs_integral_le_integral_abs
      _ ≤ ∫ _, cMax * wBar s ∂(π s) :=
          integral_mono (hc_int s).abs (integrable_const _) fun a ↦ hcost s a
      _ = cMax * wBar s := by simp
  have hw_nonneg : ∀ s', 0 ≤ wBar s' := fun s' ↦ zero_le_one.trans (hw_ge s')
  have hw_ofReal : Measurable fun s' ↦ ENNReal.ofReal (wBar s') :=
    ENNReal.measurable_ofReal.comp hw_m
  have hlint : ∀ s, ∫⁻ s', ENNReal.ofReal (wBar s') ∂(policyNextKernel M π s) ≤
      ENNReal.ofReal (κBar * wBar s) := fun s ↦ by
    rw [lintegral_policyNextKernel M π hw_ofReal s]
    calc ∫⁻ a, ∫⁻ s', ENNReal.ofReal (wBar s') ∂(M.kernel (s, a)) ∂(π s)
        ≤ ∫⁻ _, ENNReal.ofReal (κBar * wBar s) ∂(π s) := by
          refine lintegral_mono fun a ↦ ?_
          have hint_eq : ∫⁻ s', ENNReal.ofReal (wBar s') ∂(M.kernel (s, a)) =
              ENNReal.ofReal (∫ s', wBar s' ∂(M.kernel (s, a))) :=
            (ofReal_integral_eq_lintegral_ofReal (hM.integrable_weight s a)
              (ae_of_all _ hw_nonneg)).symm
          rw [hint_eq]
          exact ENNReal.ofReal_le_ofReal (hM.drift s a)
      _ = ENNReal.ofReal (κBar * wBar s) := by simp
  have hw_int : ∀ s, Integrable wBar (policyNextKernel M π s) := fun s ↦ by
    refine ⟨hw_m.aestronglyMeasurable, ?_⟩
    have heq : (fun s' ↦ ‖wBar s'‖ₑ) = fun s' ↦ ENNReal.ofReal (wBar s') :=
      funext fun s' ↦ Real.eNorm_eq_ofReal (hw_nonneg s')
    rw [HasFiniteIntegral, heq]
    exact lt_of_le_of_lt (hlint s) ENNReal.ofReal_lt_top
  have hdrift : ∀ s, ∫ s', wBar s' ∂(policyNextKernel M π s) ≤ κBar * wBar s := fun s ↦ by
    have h1 := hlint s
    have hint_eq : ∫⁻ s', ENNReal.ofReal (wBar s') ∂(policyNextKernel M π s) =
        ENNReal.ofReal (∫ s', wBar s' ∂(policyNextKernel M π s)) :=
      (ofReal_integral_eq_lintegral_ofReal (hw_int s) (ae_of_all _ hw_nonneg)).symm
    rw [hint_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hM.κBar_pos.le (hw_nonneg s))).mp h1
  exact ⟨hM.κBar_pos, hM.γ_mul_κBar_lt_one, hc_int, ⟨cMax, hcMax, hc_bdd⟩, hw_int, hdrift⟩

/-- Smallest policy drift constant `κ_w(π)` from `eq:kappa-bound`. -/
def minPolicyKappa (M : MDP S A) (w : S → ℝ) (π : Kernel S A) : ℝ≥0∞ :=
  ⨆ s : S, (∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π s)) / ENNReal.ofReal (w s)

/-- Definitional expansion of `minPolicyKappa`. -/
theorem minPolicyKappa_def (M : MDP S A) (w : S → ℝ) (π : Kernel S A) :
    minPolicyKappa M w π =
      ⨆ s : S, (∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π s)) /
        ENNReal.ofReal (w s) :=
  (rfl)

/-- Smallest model drift constant `κ̄_w` from `eq:bar-kappa-bound`. -/
def minModelKappa (M : MDP S A) (w : S → ℝ) : ℝ≥0∞ :=
  ⨆ (s : S) (a : A), (∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a))) / ENNReal.ofReal (w s)

/-- Definitional expansion of `minModelKappa`. -/
theorem minModelKappa_def (M : MDP S A) (w : S → ℝ) :
    minModelKappa M w =
      ⨆ (s : S) (a : A), (∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a))) /
        ENNReal.ofReal (w s) :=
  (rfl)

/-- When `w ≥ 1` is measurable and fails to be integrable under `P_π(·|s)`, `minPolicyKappa`
evaluates to `⊤` rather than collapsing to `0`. -/
theorem minPolicyKappa_eq_top_of_not_integrable (M : MDP S A) {w : S → ℝ}
    (hw_ge : ∀ s, 1 ≤ w s) (hw_m : Measurable w) (π : Kernel S A) {s : S}
    (hnot : ¬ Integrable w (policyNextKernel M π s)) :
    minPolicyKappa M w π = ⊤ := by
  have hlint : ∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π s) = ⊤ := by
    by_contra hne
    apply hnot
    refine ⟨hw_m.aestronglyMeasurable, ?_⟩
    have heq : (fun s' ↦ ‖w s'‖ₑ) = fun s' ↦ ENNReal.ofReal (w s') :=
      funext fun s' ↦ Real.eNorm_eq_ofReal (zero_le_one.trans (hw_ge s'))
    rw [HasFiniteIntegral, heq]
    exact lt_top_iff_ne_top.mpr hne
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) =
        (∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π s)) / ENNReal.ofReal (w s) := by
        rw [hlint, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    _ ≤ minPolicyKappa M w π :=
        le_iSup (fun t : S ↦
          (∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π t)) / ENNReal.ofReal (w t)) s

/-- When `w ≥ 1` is measurable and fails to be integrable under `P(·|s, a)`, `minModelKappa`
evaluates to `⊤` rather than collapsing to `0`. -/
theorem minModelKappa_eq_top_of_not_integrable (M : MDP S A) {w : S → ℝ}
    (hw_ge : ∀ s, 1 ≤ w s) (hw_m : Measurable w) {s : S} {a : A}
    (hnot : ¬ Integrable w (M.kernel (s, a))) :
    minModelKappa M w = ⊤ := by
  have hlint : ∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a)) = ⊤ := by
    by_contra hne
    apply hnot
    refine ⟨hw_m.aestronglyMeasurable, ?_⟩
    have heq : (fun s' ↦ ‖w s'‖ₑ) = fun s' ↦ ENNReal.ofReal (w s') :=
      funext fun s' ↦ Real.eNorm_eq_ofReal (zero_le_one.trans (hw_ge s'))
    rw [HasFiniteIntegral, heq]
    exact lt_top_iff_ne_top.mpr hne
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) =
        (∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a))) / ENNReal.ofReal (w s) := by
        rw [hlint, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    _ ≤ minModelKappa M w :=
        le_iSup₂ (f := fun t b ↦
          (∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (t, b))) / ENNReal.ofReal (w t)) s a

/-- Remark (`rem:pi-better`, `eq:kappa-bound` vs `eq:bar-kappa-bound`): `κ_w(π) ≤ κ̄_w` for any
Markov policy `π` and measurable weight `w : S → [1, ∞)` (including when either side is `⊤`). -/
theorem minPolicyKappa_le_minModelKappa (M : MDP S A) {w : S → ℝ}
    (hw_ge : ∀ s, 1 ≤ w s) (hw_m : Measurable w) (π : Kernel S A) [IsMarkovKernel π] :
    minPolicyKappa M w π ≤ minModelKappa M w := by
  refine iSup_le fun s ↦ ?_
  set K : ℝ≥0∞ := minModelKappa M w
  have hws : 0 < w s := zero_lt_one.trans_le (hw_ge s)
  have hact_le : ∀ a : A, ∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a)) ≤
      K * ENNReal.ofReal (w s) := fun a ↦ by
    have hK : (∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a))) / ENNReal.ofReal (w s) ≤ K :=
      le_iSup₂ (f := fun t b ↦
        (∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (t, b))) / ENNReal.ofReal (w t)) s a
    exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hws).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hK
  refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hws).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  have hw_ofReal : Measurable fun s' ↦ ENNReal.ofReal (w s') := ENNReal.measurable_ofReal.comp hw_m
  rw [lintegral_policyNextKernel M π hw_ofReal s]
  calc ∫⁻ a, ∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a)) ∂(π s)
      ≤ ∫⁻ _, K * ENNReal.ofReal (w s) ∂(π s) := lintegral_mono hact_le
    _ = K * ENNReal.ofReal (w s) := by simp

end Stability

end Papers.arxiv_2402_08813

end
