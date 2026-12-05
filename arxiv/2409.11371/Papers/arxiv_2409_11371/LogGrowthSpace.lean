module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.WeightedSpaces
public import Papers.arxiv_2409_11371.InductiveLimits
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Piecewise

/-!
# The Logarithmic Growth Space $VH(\mathbb{D})$ and Embeddings

This module formalizes the standard Korenblum weights $w_\gamma$, the logarithmic weights
$v$, $v_\alpha$, and $v_{k+1}$, the countable inductive-limit space $VH(\mathbb{D})$ of analytic
functions with logarithmic growth, its `(DFS)` and Montel locally convex structure, and its
canonical continuous embeddings from $H^\infty(\mathbb{D})$ and into
$\bigcap_{\gamma > 0} A^{-\gamma} = \bigcap_{\gamma > 0} A_0^{-\gamma}$ as well as its density in
$H(\mathbb{D})$, from Section 1 of José Bonet's *Cesàro operators on the space of analytic
functions with logarithmic growth* (`arXiv:2409.11371`) under standard Lean axioms.

## Main declarations

* `korenblumWeight`, `KorenblumInfty`, `KorenblumZero`:
  standard radial Korenblum weights $w_\gamma(r) = (1 - r)^\gamma$ ($\gamma > 0$) and the
  weighted Banach growth spaces $A^{-\gamma}$ and $A_0^{-\gamma}$.
* `logBaseWeight`, `logAlphaWeight`, `logWeight`:
  the logarithmic base weight $v(r)$, general power weights $v_\alpha(r) = v(r)^\alpha$, and
  integer-power weights $v_{k+1}(r) = v(r)^{k+1}$ with compact-linking ratio limits.
* `logGrowthSubmodule`, `LogGrowthHolomorphic`, `logGrowthStepCLM`, `logGrowthZeroStepCLM`,
  `logGrowthBond`, `isLBSystem_logGrowth`:
  the inductive limit space $VH(\mathbb{D}) = \mathrm{ind}_k H_{v_{k+1}}^\infty =
  \bigcup_k H_{v_{k+1}}^0$, its diamond-free uniform/locally convex `(DFS)` topology, and
  derived `LocallyConvexSpace`, `BornologicalSpace`, `SeparatingDual`, and `MontelSpace`
  instances.
* `boundedHolomorphicToLogStepOneCLM`, `boundedHolomorphicToLogGrowthCLM`,
  `logGrowthToKorenblumInftyCLM`, `logGrowthSubmodule_subset_iInter_korenblum`,
  `iInter_korenblumInfty_eq_iInter_korenblumZero`, `LogGrowthHolomorphic.ofPolynomial`,
  `LogGrowthHolomorphic.denseRange_toHolomorphicCLM`:
  continuous embeddings $H^\infty(\mathbb{D}) \hookrightarrow H_{v_1}^\infty \hookrightarrow
  VH(\mathbb{D}) \hookrightarrow \bigcap_{\gamma > 0} A^{-\gamma} =
  \bigcap_{\gamma > 0} A_0^{-\gamma}$ and density of $VH(\mathbb{D})$ in $H(\mathbb{D})$.

## Source correspondence

* `main.tex`, Section 1 (lines 216–234) and Section 2 (line 426):
  Korenblum weights, logarithmic weights, definition and `(DFS)`/Montel structure of
  $VH(\mathbb{D})$, embeddings with $H^\infty(\mathbb{D})$ and $A^{-\gamma}$/$A_0^{-\gamma}$,
  and density of $VH(\mathbb{D})$ in $H(\mathbb{D})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter Metric Set Topology TopologicalSpace BoundedContinuousFunction
open scoped BigOperators BoundedContinuousFunction ComplexOrder NNReal Uniformity

/-! ### Part 1: Standard Korenblum weights and spaces -/

section KorenblumWeights

/-- The standard Korenblum weight $w_\gamma(r) = (1 - r)^\gamma$ for $\gamma > 0$. -/
noncomputable def korenblumWeight (γ : ℝ) (r : ℝ) : ℝ := (1 - r) ^ γ

/-- Definitional unfolding of `korenblumWeight`. -/
theorem korenblumWeight_def (γ r : ℝ) : korenblumWeight γ r = (1 - r) ^ γ := rfl

/-- Evaluation formula for `korenblumWeight`. -/
@[simp, grind =]
theorem korenblumWeight_apply (γ r : ℝ) : korenblumWeight γ r = (1 - r) ^ γ := rfl

/-- Strict positivity of `korenblumWeight γ r` for `r < 1`. -/
theorem korenblumWeight_pos (γ : ℝ) {r : ℝ} (hr : r < 1) : 0 < korenblumWeight γ r :=
  Real.rpow_pos_of_pos (sub_pos.mpr hr) γ

/-- Upper bound `korenblumWeight γ r ≤ 1` for `0 ≤ γ` and `r ∈ Ico 0 1`. -/
theorem korenblumWeight_le_one {γ : ℝ} (hγ : 0 ≤ γ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    korenblumWeight γ r ≤ 1 :=
  Real.rpow_le_one (sub_pos.mpr hr1).le (by linarith) hγ

/-- Every standard Korenblum weight $w_\gamma$ with $\gamma > 0$ is a disc weight. -/
theorem isDiscWeight_korenblumWeight {γ : ℝ} (hγ : 0 < γ) : IsDiscWeight (korenblumWeight γ) where
  continuousOn :=
    ((continuous_const.sub continuous_id : Continuous fun r : ℝ ↦ 1 - r).continuousOn).rpow_const
      fun _ hr ↦ Or.inl (sub_pos.mpr hr.2).ne'
  pos := fun _ hr ↦ korenblumWeight_pos γ hr.2
  antitoneOn := fun _ _ _ hr₂ hle ↦
    Real.rpow_le_rpow (sub_pos.mpr hr₂.2).le (sub_le_sub_left hle 1) hγ.le
  tendsto_zero := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (by fun_prop : ContinuousAt (fun r : ℝ ↦ 1 - r) 1).tendsto
    exact (h1.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hγ

/-- Typeclass witness that `korenblumWeight γ` is a disc weight whenever `Fact (0 < γ)`. -/
instance instIsDiscWeightKorenblumWeight (γ : ℝ) [Fact (0 < γ)] :
    IsDiscWeight (korenblumWeight γ) :=
  isDiscWeight_korenblumWeight Fact.out

/-- The Korenblum Banach growth space $A^{-\gamma} = H_{w_\gamma}^\infty$. -/
abbrev KorenblumInfty (γ : ℝ) [Fact (0 < γ)] : Type :=
  WeightedHolomorphicInfty (korenblumWeight γ)

/-- The little Korenblum Banach growth space $A_0^{-\gamma} = H_{w_\gamma}^0$. -/
abbrev KorenblumZero (γ : ℝ) [Fact (0 < γ)] : Type :=
  WeightedHolomorphicZero (korenblumWeight γ)

end KorenblumWeights

/-! ### Part 2: Logarithmic weights -/

section LogarithmicWeights

/-- The logarithmic base weight $v(r) = 1$ for $r \le 1 - e^{-1}$ and
$v(r) = (-\log(1 - r))^{-1}$ for $r > 1 - e^{-1}$. -/
noncomputable def logBaseWeight (r : ℝ) : ℝ :=
  if r ≤ 1 - Real.exp (-1) then 1 else (-Real.log (1 - r))⁻¹

/-- Definitional unfolding of `logBaseWeight`. -/
theorem logBaseWeight_def (r : ℝ) :
    logBaseWeight r = if r ≤ 1 - Real.exp (-1) then 1 else (-Real.log (1 - r))⁻¹ := rfl

/-- Constant value of `logBaseWeight` on `(-∞, 1 - exp (-1)]`. -/
theorem logBaseWeight_eq_one_of_le {r : ℝ} (hr : r ≤ 1 - Real.exp (-1)) :
    logBaseWeight r = 1 := by
  rw [logBaseWeight_def, ite_eq_left_iff]
  intro hnot
  exact absurd hr hnot

/-- Logarithmic formula for `logBaseWeight` on `[1 - exp (-1), 1)`. -/
theorem logBaseWeight_eq_inv_neg_log_of_ge {r : ℝ} (hr0 : 1 - Real.exp (-1) ≤ r) (hr1 : r < 1) :
    logBaseWeight r = (-Real.log (1 - r))⁻¹ := by
  rw [logBaseWeight_def]
  split_ifs with hle
  · have heq : r = 1 - Real.exp (-1) := le_antisymm hle hr0
    subst heq
    simp
  · rfl

/-- Value at the origin: `logBaseWeight 0 = 1`. -/
@[simp, grind =]
theorem logBaseWeight_zero : logBaseWeight 0 = 1 :=
  logBaseWeight_eq_one_of_le (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])

/-- Strict positivity of `logBaseWeight r` for `r < 1`. -/
theorem logBaseWeight_pos {r : ℝ} (hr : r < 1) : 0 < logBaseWeight r := by
  rw [logBaseWeight_def]
  split_ifs with hle
  · exact one_pos
  · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
    have h1r_lt : 1 - r < Real.exp (-1) := by linarith
    have hlog : Real.log (1 - r) < -1 := by
      calc Real.log (1 - r) < Real.log (Real.exp (-1)) :=
            Real.log_lt_log h1r_pos h1r_lt
        _ = -1 := Real.log_exp (-1)
    have hneg_pos : 0 < -Real.log (1 - r) := by linarith
    exact inv_pos.mpr hneg_pos

/-- Upper bound `logBaseWeight r ≤ 1` for `r < 1`. -/
theorem logBaseWeight_le_one {r : ℝ} (hr : r < 1) : logBaseWeight r ≤ 1 := by
  rw [logBaseWeight_def]
  split_ifs with hle
  · exact le_rfl
  · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
    have h1r_lt : 1 - r < Real.exp (-1) := by linarith
    have hlog : Real.log (1 - r) < -1 := by
      calc Real.log (1 - r) < Real.log (Real.exp (-1)) :=
            Real.log_lt_log h1r_pos h1r_lt
        _ = -1 := Real.log_exp (-1)
    have hneg_ge : 1 ≤ -Real.log (1 - r) := by linarith
    exact inv_le_one_of_one_le₀ hneg_ge

private lemma continuousOn_logBaseWeight : ContinuousOn logBaseWeight (Ico 0 1) := by
  let a₀ : ℝ := 1 - Real.exp (-1)
  have hp : ∀ r ∈ Ico (0 : ℝ) 1 ∩ frontier {r : ℝ | r ≤ a₀},
      (1 : ℝ) = (-Real.log (1 - r))⁻¹ := by
    rintro r ⟨_, hr⟩
    have hr_eq : r = a₀ := by
      have hfr : frontier (Iic a₀) = {a₀} := frontier_Iic
      change r ∈ frontier (Iic a₀) at hr
      rw [hfr, mem_singleton_iff] at hr
      exact hr
    subst hr_eq
    simp [a₀]
  refine ContinuousOn.if hp continuousOn_const ?_
  rw [show {a : ℝ | ¬a ≤ a₀} = Ioi a₀ from Set.ext fun _ ↦ not_le, closure_Ioi]
  have hsub : Ico (0 : ℝ) 1 ∩ Ici a₀ ⊆ Ico a₀ 1 := fun _ ⟨⟨_, hr1⟩, hrcl⟩ ↦ ⟨hrcl, hr1⟩
  refine ContinuousOn.mono ?_ hsub
  refine (((continuous_const.sub continuous_id :
    Continuous fun r : ℝ ↦ 1 - r).continuousOn.log ?_).neg).inv₀ ?_
  · intro r hr
    exact (sub_pos.mpr hr.2).ne'
  · intro r hr hzero
    dsimp only [Pi.neg_apply, Pi.sub_apply] at hzero
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r_le : 1 - r ≤ Real.exp (-1) := by linarith [hr.1]
    have hlog : Real.log (1 - r) ≤ -1 := by
      calc Real.log (1 - r) ≤ Real.log (Real.exp (-1)) := Real.log_le_log h1r_pos h1r_le
        _ = -1 := Real.log_exp (-1)
    linarith

private lemma antitoneOn_logBaseWeight : AntitoneOn logBaseWeight (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  by_cases h1 : r₁ ≤ 1 - Real.exp (-1)
  · rw [logBaseWeight_eq_one_of_le h1]
    exact logBaseWeight_le_one hr₂.2
  · have h1' : 1 - Real.exp (-1) ≤ r₁ := le_of_not_ge h1
    have h2' : 1 - Real.exp (-1) ≤ r₂ := h1'.trans hle
    rw [logBaseWeight_eq_inv_neg_log_of_ge h1' hr₁.2,
      logBaseWeight_eq_inv_neg_log_of_ge h2' hr₂.2]
    have h1r₁_pos : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
    have h1r₂_pos : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
    have h1r₁_lt : 1 - r₁ < Real.exp (-1) := by linarith [not_le.mp h1]
    have hlog₁ : Real.log (1 - r₁) < -1 := by
      calc Real.log (1 - r₁) < Real.log (Real.exp (-1)) :=
            Real.log_lt_log h1r₁_pos h1r₁_lt
        _ = -1 := Real.log_exp (-1)
    have hneg_pos : 0 < -Real.log (1 - r₁) := by linarith
    have hlog_le : Real.log (1 - r₂) ≤ Real.log (1 - r₁) :=
      Real.log_le_log h1r₂_pos (sub_le_sub_left hle 1)
    exact inv_anti₀ hneg_pos (neg_le_neg hlog_le)

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ 1 - r) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (by fun_prop : ContinuousAt (fun r : ℝ ↦ 1 - r) 1).tendsto
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    exact sub_pos.mpr hr

private lemma tendsto_logBaseWeight_nhdsLT_one :
    Tendsto logBaseWeight (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 - r)) (nhdsWithin 1 (Iio 1)) atBot :=
    (Real.tendsto_log_nhdsNE_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ hx.ne'))).comp
      tendsto_one_sub_nhdsLT_one
  have hinv : Tendsto (fun r : ℝ ↦ (-Real.log (1 - r))⁻¹) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
    (tendsto_neg_atBot_atTop.comp hlog).inv_tendsto_atTop
  refine hinv.congr' ?_
  have hlt : 1 - Real.exp (-1) < (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
  exact (logBaseWeight_eq_inv_neg_log_of_ge hr.1.le hr.2).symm

/-- The logarithmic base weight `logBaseWeight` is a disc weight. -/
instance instIsDiscWeightLogBaseWeight : IsDiscWeight logBaseWeight where
  continuousOn := continuousOn_logBaseWeight
  pos := fun _ hr ↦ logBaseWeight_pos hr.2
  antitoneOn := antitoneOn_logBaseWeight
  tendsto_zero := tendsto_logBaseWeight_nhdsLT_one

/-- General logarithmic power weight $v_\alpha(r) = v(r)^\alpha$ (defined for $\alpha > 0$,
in particular $\alpha \ge 1$). -/
noncomputable def logAlphaWeight (α : ℝ) (r : ℝ) : ℝ := (logBaseWeight r) ^ α

/-- Definitional unfolding of `logAlphaWeight`. -/
theorem logAlphaWeight_def (α r : ℝ) : logAlphaWeight α r = (logBaseWeight r) ^ α := rfl

/-- Evaluation formula for `logAlphaWeight`. -/
@[simp, grind =]
theorem logAlphaWeight_apply (α r : ℝ) : logAlphaWeight α r = (logBaseWeight r) ^ α := rfl

/-- Strict positivity of `logAlphaWeight α r` for `r < 1`. -/
theorem logAlphaWeight_pos (α : ℝ) {r : ℝ} (hr : r < 1) : 0 < logAlphaWeight α r :=
  Real.rpow_pos_of_pos (logBaseWeight_pos hr) α

/-- Upper bound `logAlphaWeight α r ≤ 1` for `0 ≤ α` and `r < 1`. -/
theorem logAlphaWeight_le_one {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr : r < 1) :
    logAlphaWeight α r ≤ 1 :=
  Real.rpow_le_one (logBaseWeight_pos hr).le (logBaseWeight_le_one hr) hα

/-- Every logarithmic power weight $v_\alpha$ with $\alpha > 0$ (in particular $\alpha \ge 1$) is
a disc weight. -/
theorem isDiscWeight_logAlphaWeight {α : ℝ} (hα : 0 < α) : IsDiscWeight (logAlphaWeight α) where
  continuousOn :=
    IsDiscWeight.continuousOn.rpow_const fun _ hr ↦ Or.inl (logBaseWeight_pos hr.2).ne'
  pos := fun _ hr ↦ logAlphaWeight_pos α hr.2
  antitoneOn := fun _ hr₁ _ hr₂ hle ↦
    Real.rpow_le_rpow (logBaseWeight_pos hr₂.2).le (IsDiscWeight.antitoneOn hr₁ hr₂ hle) hα.le
  tendsto_zero := IsDiscWeight.tendsto_zero.rpow_const_nhds_zero hα

/-- The $(k + 1)$-th integer logarithmic weight $v_{k+1}(r) = v(r)^{k+1}$ for $k \in \mathbb{N}$
(representing $1$-indexed $k + 1 \ge 1$). -/
noncomputable def logWeight (k : ℕ) (r : ℝ) : ℝ := (logBaseWeight r) ^ (k + 1)

/-- Definitional unfolding of `logWeight`. -/
theorem logWeight_def (k : ℕ) (r : ℝ) : logWeight k r = (logBaseWeight r) ^ (k + 1) := rfl

/-- Compatibility between `logAlphaWeight` and `logWeight` at natural-number exponents
$\alpha = k + 1$. -/
theorem logAlphaWeight_natCast_succ (k : ℕ) (r : ℝ) :
    logAlphaWeight ((k + 1 : ℕ) : ℝ) r = logWeight k r := by
  rw [logAlphaWeight_def, logWeight_def, Real.rpow_natCast]

/-- Evaluation formula for `logWeight`. -/
@[simp, grind =]
theorem logWeight_apply (k : ℕ) (r : ℝ) : logWeight k r = (logBaseWeight r) ^ (k + 1) := rfl

/-- At index `0`, `logWeight 0` equals `logBaseWeight` ($v_1 = v$). -/
theorem logWeight_zero (r : ℝ) : logWeight 0 r = logBaseWeight r := by
  simp [logWeight]

/-- Multiplicative step formula `logWeight (k + 1) r = logWeight k r * logBaseWeight r`. -/
theorem logWeight_succ (k : ℕ) (r : ℝ) : logWeight (k + 1) r = logWeight k r * logBaseWeight r := by
  rw [logWeight_def, logWeight_def, pow_succ]

/-- Strict positivity of `logWeight k r` for `r < 1`. -/
theorem logWeight_pos (k : ℕ) {r : ℝ} (hr : r < 1) : 0 < logWeight k r :=
  pow_pos (logBaseWeight_pos hr) (k + 1)

/-- Upper bound `logWeight k r ≤ 1` for `r < 1`. -/
theorem logWeight_le_one (k : ℕ) {r : ℝ} (hr : r < 1) : logWeight k r ≤ 1 :=
  pow_le_one₀ (logBaseWeight_pos hr).le (logBaseWeight_le_one hr)

/-- Stepwise monotonicity in the index: $v_{k+2}(r) \le v_{k+1}(r)$ for $r \in [0, 1)$. -/
theorem logWeight_antitone_step (k : ℕ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    logWeight (k + 1) r ≤ logWeight k r := by
  rw [logWeight_succ]
  exact mul_le_of_le_one_right (logWeight_pos k hr.2).le (logBaseWeight_le_one hr.2)

/-- General index monotonicity: if $j \le k$, then `logWeight k r ≤ logWeight j r` for all
$r < 1$. -/
theorem logWeight_antitone_index {j k : ℕ} (hjk : j ≤ k) {r : ℝ} (hr : r < 1) :
    logWeight k r ≤ logWeight j r := by
  rw [logWeight_def, logWeight_def]
  exact pow_le_pow_of_le_one (logBaseWeight_pos hr).le (logBaseWeight_le_one hr) (by omega)

/-- Every `logWeight k` is a disc weight. -/
instance instIsDiscWeightLogWeight (k : ℕ) : IsDiscWeight (logWeight k) where
  continuousOn := IsDiscWeight.continuousOn.pow (k + 1)
  pos := fun _ hr ↦ logWeight_pos k hr.2
  antitoneOn := fun _ hr₁ _ hr₂ hle ↦
    pow_le_pow_left₀ (logBaseWeight_pos hr₂.2).le (IsDiscWeight.antitoneOn hr₁ hr₂ hle) (k + 1)
  tendsto_zero := by
    simpa [zero_pow (Nat.succ_ne_zero k)] using
      ((IsDiscWeight.tendsto_zero (v := logBaseWeight)).pow (k + 1)).congr
        fun r ↦ (logWeight_def k r).symm

/-- The ratio $v_{k+2}(r) / v_{k+1}(r)$ tends to $0$ as $r \to 1^-$, ensuring compact linking
maps between consecutive steps of $VH(\mathbb{D})$. -/
theorem tendsto_logWeight_succ_div (k : ℕ) :
    Tendsto (fun r : ℝ ↦ logWeight (k + 1) r / logWeight k r) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  refine (IsDiscWeight.tendsto_zero (v := logBaseWeight)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hpos : logWeight k r ≠ 0 := (logWeight_pos k hr).ne'
  rw [logWeight_succ, mul_div_cancel_left₀ _ hpos]

end LogarithmicWeights

/-! ### Part 3: The space $VH(\mathbb{D})$ (`LogGrowthHolomorphic`) -/

section LogGrowthSpace

/-- Monotonicity of the weighted Banach submodules along the logarithmic scale:
$H_{v_{j+1}}^\infty \subseteq H_{v_{k+1}}^\infty$ for $j \le k$. -/
theorem weightedInftySubmodule_logWeight_mono {j k : ℕ} (hjk : j ≤ k) :
    weightedInftySubmodule (logWeight j) ≤ weightedInftySubmodule (logWeight k) := by
  intro f hf
  obtain ⟨C, hC⟩ := memWeightedInfty_iff.mp ((mem_weightedInftySubmodule_iff (logWeight j)).mp hf)
  refine (mem_weightedInftySubmodule_iff (logWeight k)).mpr (memWeightedInfty_iff.mpr ⟨C, ?_⟩)
  intro z hz
  have hle : logWeight k ‖z‖ ≤ logWeight j ‖z‖ := logWeight_antitone_index hjk hz
  calc logWeight k ‖z‖ * ‖toFunC f z‖
      ≤ logWeight j ‖z‖ * ‖toFunC f z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ ≤ C := hC z hz

/-- The complex submodule of $H(\mathbb{D})$ consisting of analytic functions with logarithmic
growth: $VH(\mathbb{D}) = \bigcup_{k \in \mathbb{N}} H_{v_{k+1}}^\infty$. -/
noncomputable def logGrowthSubmodule : Submodule ℂ HolomorphicOnDisc :=
  ⨆ k : ℕ, weightedInftySubmodule (logWeight k)

/-- Definitional unfolding of `logGrowthSubmodule`. -/
theorem logGrowthSubmodule_def :
    logGrowthSubmodule = ⨆ k : ℕ, weightedInftySubmodule (logWeight k) := rfl

/-- Membership characterization for `logGrowthSubmodule`: $f \in VH(\mathbb{D})$ iff
$f \in H_{v_{k+1}}^\infty$ for some $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_logGrowthSubmodule_iff {f : HolomorphicOnDisc} :
    f ∈ logGrowthSubmodule ↔ ∃ k : ℕ, MemWeightedInfty (logWeight k) f := by
  let S : Submodule ℂ HolomorphicOnDisc :=
    { carrier := {g : HolomorphicOnDisc | ∃ k : ℕ, MemWeightedInfty (logWeight k) g}
      zero_mem' := ⟨0, (weightedInftySubmodule (logWeight 0)).zero_mem⟩
      add_mem' := by
        rintro g₁ g₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨max k₁ k₂, (weightedInftySubmodule (logWeight (max k₁ k₂))).add_mem ?_ ?_⟩
        · exact weightedInftySubmodule_logWeight_mono (le_max_left k₁ k₂) hk₁
        · exact weightedInftySubmodule_logWeight_mono (le_max_right k₁ k₂) hk₂
      smul_mem' := by
        rintro c g ⟨k, hk⟩
        exact ⟨k, (weightedInftySubmodule (logWeight k)).smul_mem c hk⟩ }
  have heq : logGrowthSubmodule = S := by
    refine le_antisymm (iSup_le fun k g hg ↦ ⟨k, hg⟩) ?_
    rintro g ⟨k, hk⟩
    exact le_iSup (fun n ↦ weightedInftySubmodule (logWeight n)) k hk
  rw [heq]
  rfl

/-- Little-$o$ membership characterization for `logGrowthSubmodule`:
$VH(\mathbb{D}) = \bigcup_{k \in \mathbb{N}} H_{v_{k+1}}^0$. -/
theorem mem_logGrowthSubmodule_iff_zero {f : HolomorphicOnDisc} :
    f ∈ logGrowthSubmodule ↔ ∃ k : ℕ, MemWeightedZero (logWeight k) f := by
  rw [mem_logGrowthSubmodule_iff]
  constructor
  · rintro ⟨k, hk⟩
    let g : WeightedHolomorphicInfty (logWeight k) := ⟨⟨f, hk⟩⟩
    exact ⟨k + 1, memWeightedZero_of_memWeightedInfty_of_tendsto_div (logWeight k)
      (logWeight (k + 1)) (tendsto_logWeight_succ_div k) g⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.memWeightedInfty⟩

/-- The space $VH(\mathbb{D})$ of analytic functions on the unit disc with logarithmic growth,
wrapped to carry the countable locally convex inductive-limit `(DFS)` topology rather than the
compact-open subspace topology of $H(\mathbb{D})$. -/
structure LogGrowthHolomorphic where
  /-- Underlying element of `logGrowthSubmodule`. -/
  toSubtype : ↥logGrowthSubmodule

namespace LogGrowthHolomorphic

/-- Underlying analytic function in $H(\mathbb{D})$ of an element of $VH(\mathbb{D})$. -/
def toHolomorphic (f : LogGrowthHolomorphic) : HolomorphicOnDisc := f.toSubtype.1

/-- Definitional unfolding of `toHolomorphic`. -/
theorem toHolomorphic_def (f : LogGrowthHolomorphic) : f.toHolomorphic = f.toSubtype.1 := rfl

/-- Extensionality for `LogGrowthHolomorphic` via `toHolomorphic`. -/
@[ext]
theorem ext {f g : LogGrowthHolomorphic} (h : f.toHolomorphic = g.toHolomorphic) : f = g := by
  cases f; cases g
  congr 1
  exact Subtype.ext h

lemma toSubtype_injective :
    Function.Injective (toSubtype : LogGrowthHolomorphic → ↥logGrowthSubmodule) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congr_arg mk h

/-- Zero element of $VH(\mathbb{D})$. -/
noncomputable instance instZero : Zero LogGrowthHolomorphic := ⟨⟨0⟩⟩
/-- Addition on $VH(\mathbb{D})$. -/
noncomputable instance instAdd : Add LogGrowthHolomorphic :=
  ⟨fun f g ↦ ⟨f.toSubtype + g.toSubtype⟩⟩
/-- Negation on $VH(\mathbb{D})$. -/
noncomputable instance instNeg : Neg LogGrowthHolomorphic := ⟨fun f ↦ ⟨-f.toSubtype⟩⟩
/-- Subtraction on $VH(\mathbb{D})$. -/
noncomputable instance instSub : Sub LogGrowthHolomorphic :=
  ⟨fun f g ↦ ⟨f.toSubtype - g.toSubtype⟩⟩
/-- Natural scalar multiplication on $VH(\mathbb{D})$. -/
noncomputable instance instSMulNat : SMul ℕ LogGrowthHolomorphic :=
  ⟨fun n f ↦ ⟨n • f.toSubtype⟩⟩
/-- Integer scalar multiplication on $VH(\mathbb{D})$. -/
noncomputable instance instSMulInt : SMul ℤ LogGrowthHolomorphic :=
  ⟨fun n f ↦ ⟨n • f.toSubtype⟩⟩
/-- Complex scalar multiplication on $VH(\mathbb{D})$. -/
noncomputable instance instSMulComplex : SMul ℂ LogGrowthHolomorphic :=
  ⟨fun c f ↦ ⟨c • f.toSubtype⟩⟩
/-- Real scalar multiplication on $VH(\mathbb{D})$. -/
noncomputable instance instSMulReal : SMul ℝ LogGrowthHolomorphic :=
  ⟨fun r f ↦ ⟨r • f.toSubtype⟩⟩

/-- Additive commutative group structure on $VH(\mathbb{D})$. -/
noncomputable instance instAddCommGroup : AddCommGroup LogGrowthHolomorphic :=
  toSubtype_injective.addCommGroup toSubtype rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on $VH(\mathbb{D})$. -/
noncomputable instance instModuleComplex : Module ℂ LogGrowthHolomorphic :=
  toSubtype_injective.module ℂ
    { toFun := toSubtype, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Real vector space structure on $VH(\mathbb{D})$. -/
noncomputable instance instModuleReal : Module ℝ LogGrowthHolomorphic :=
  toSubtype_injective.module ℝ
    { toFun := toSubtype, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Compatibility of real and complex scalar multiplication on $VH(\mathbb{D})$. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ LogGrowthHolomorphic where
  smul_assoc r c f := by
    apply toSubtype_injective
    exact smul_assoc r c f.toSubtype

@[simp, grind =]
theorem toHolomorphic_zero : (0 : LogGrowthHolomorphic).toHolomorphic = 0 := rfl

@[simp, grind =]
theorem toHolomorphic_add (f g : LogGrowthHolomorphic) :
    (f + g).toHolomorphic = f.toHolomorphic + g.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_neg (f : LogGrowthHolomorphic) :
    (-f).toHolomorphic = -f.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_sub (f g : LogGrowthHolomorphic) :
    (f - g).toHolomorphic = f.toHolomorphic - g.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_smul (c : ℂ) (f : LogGrowthHolomorphic) :
    (c • f).toHolomorphic = c • f.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_smul_real (r : ℝ) (f : LogGrowthHolomorphic) :
    (r • f).toHolomorphic = r • f.toHolomorphic := rfl

end LogGrowthHolomorphic

/-- Characterization of functions in $H(\mathbb{D})$ lying in the image of `LogGrowthHolomorphic`.
-/
theorem mem_logGrowthHolomorphic_iff {f : HolomorphicOnDisc} :
    (∃ g : LogGrowthHolomorphic, g.toHolomorphic = f) ↔
      ∃ k : ℕ, MemWeightedInfty (logWeight k) f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact mem_logGrowthSubmodule_iff.mp g.toSubtype.2
  · rintro ⟨k, hk⟩
    exact ⟨⟨⟨f, mem_logGrowthSubmodule_iff.mpr ⟨k, hk⟩⟩⟩, rfl⟩

/-- Every element of $VH(\mathbb{D})$ belongs to some step $H_{v_{k+1}}^\infty$. -/
theorem exists_step_of_mem (f : LogGrowthHolomorphic) :
    ∃ k : ℕ, MemWeightedInfty (logWeight k) f.toHolomorphic :=
  mem_logGrowthSubmodule_iff.mp f.toSubtype.2

/-- Algebraic step embedding $H_{v_{k+1}}^\infty \to VH(\mathbb{D})$. -/
noncomputable def logGrowthStepMap (k : ℕ) :
    WeightedHolomorphicInfty (logWeight k) →ₗ[ℂ] LogGrowthHolomorphic where
  toFun f := ⟨⟨f.toHolomorphic, mem_logGrowthSubmodule_iff.mpr ⟨k, f.toSubtype.2⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `logGrowthStepMap` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logGrowthStepMap_apply_toHolomorphic (k : ℕ) (f : WeightedHolomorphicInfty (logWeight k)) :
    (logGrowthStepMap k f).toHolomorphic = f.toHolomorphic := rfl

/-- `logGrowthStepMap k` is injective. -/
theorem logGrowthStepMap_injective (k : ℕ) : Function.Injective (logGrowthStepMap k) :=
  fun _ _ h ↦ WeightedHolomorphicInfty.ext (congrArg LogGrowthHolomorphic.toHolomorphic h)

/-- Compact linking bonding map $H_{v_{k+1}}^\infty \hookrightarrow H_{v_{k+2}}^\infty$. -/
noncomputable def logGrowthBond (k : ℕ) :
    WeightedHolomorphicInfty (logWeight k) →L[ℂ] WeightedHolomorphicInfty (logWeight (k + 1)) :=
  weightedLinkingCLM (logWeight k) (logWeight (k + 1)) (tendsto_logWeight_succ_div k)

/-- Definitional unfolding of `logGrowthBond`. -/
theorem logGrowthBond_def (k : ℕ) :
    logGrowthBond k =
      weightedLinkingCLM (logWeight k) (logWeight (k + 1)) (tendsto_logWeight_succ_div k) := rfl

/-- Evaluation of `logGrowthBond` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logGrowthBond_apply_toHolomorphic (k : ℕ) (f : WeightedHolomorphicInfty (logWeight k)) :
    (logGrowthBond k f).toHolomorphic = f.toHolomorphic := rfl

/-- `logGrowthBond k` is injective. -/
theorem logGrowthBond_injective (k : ℕ) : Function.Injective (logGrowthBond k) :=
  weightedLinkingCLM_injective (logWeight k) (logWeight (k + 1)) (tendsto_logWeight_succ_div k)

/-- Every bonding map `logGrowthBond k` is a compact operator. -/
theorem isCompactOperator_logGrowthBond (k : ℕ) : IsCompactOperator (logGrowthBond k) :=
  isCompactOperator_weightedLinkingCLM (logWeight k) (logWeight (k + 1))
    (tendsto_logWeight_succ_div k)

/-- Auxiliary final locally convex inductive-limit topology on `LogGrowthHolomorphic`. -/
@[instance_reducible]
noncomputable def logGrowthTopology : TopologicalSpace LogGrowthHolomorphic :=
  lbFinalTopology (fun k ↦ WeightedHolomorphicInfty (logWeight k)) logGrowthStepMap

/-- Definitional unfolding of `logGrowthTopology`. -/
theorem logGrowthTopology_def :
    logGrowthTopology =
      lbFinalTopology (fun k ↦ WeightedHolomorphicInfty (logWeight k)) logGrowthStepMap := rfl

/-- Topological additive group witness for `logGrowthTopology`. -/
lemma isTopologicalAddGroup_logGrowthTopology :
    @IsTopologicalAddGroup LogGrowthHolomorphic logGrowthTopology _ := by
  let _ (n : ℕ) : Module ℝ (WeightedHolomorphicInfty (logWeight n)) :=
    .restrictScalars ℝ ℂ (WeightedHolomorphicInfty (logWeight n))
  let _ (n : ℕ) : IsScalarTower ℝ ℂ (WeightedHolomorphicInfty (logWeight n)) :=
    .restrictScalars ℝ ℂ (WeightedHolomorphicInfty (logWeight n))
  rw [logGrowthTopology_def, lbFinalTopology_def]
  infer_instance

/-- Diamond-free uniform space structure on $VH(\mathbb{D})$ whose underlying topology is the
final locally convex inductive-limit topology `logGrowthTopology`. -/
noncomputable instance instUniformSpaceLogGrowthHolomorphic :
    UniformSpace LogGrowthHolomorphic :=
  @IsTopologicalAddGroup.rightUniformSpace LogGrowthHolomorphic _ logGrowthTopology
    isTopologicalAddGroup_logGrowthTopology

/-- Uniform additive group structure on $VH(\mathbb{D})$. -/
noncomputable instance instIsUniformAddGroupLogGrowthHolomorphic :
    IsUniformAddGroup LogGrowthHolomorphic :=
  @isUniformAddGroup_of_addCommGroup LogGrowthHolomorphic _ logGrowthTopology
    isTopologicalAddGroup_logGrowthTopology

/-- The `TopologicalSpace` instance on `LogGrowthHolomorphic` (from `UniformSpace`) equals
`logGrowthTopology` definitionally. -/
theorem topologicalSpace_logGrowthHolomorphic_eq :
    (inferInstance : TopologicalSpace LogGrowthHolomorphic) = logGrowthTopology := rfl

/-- Continuous linear step embedding $H_{v_{k+1}}^\infty \hookrightarrow VH(\mathbb{D})$. -/
noncomputable def logGrowthStepCLM (k : ℕ) :
    WeightedHolomorphicInfty (logWeight k) →L[ℂ] LogGrowthHolomorphic where
  toLinearMap := logGrowthStepMap k
  cont := by
    let _ (n : ℕ) : Module ℝ (WeightedHolomorphicInfty (logWeight n)) :=
      .restrictScalars ℝ ℂ (WeightedHolomorphicInfty (logWeight n))
    let _ (n : ℕ) : IsScalarTower ℝ ℂ (WeightedHolomorphicInfty (logWeight n)) :=
      .restrictScalars ℝ ℂ (WeightedHolomorphicInfty (logWeight n))
    change @Continuous (WeightedHolomorphicInfty (logWeight k)) LogGrowthHolomorphic
      inferInstance logGrowthTopology (fun y ↦ ((logGrowthStepMap k).restrictScalars ℝ) y)
    exact TauCeti.FinalLocallyConvexTopology.continuous
      (fun n ↦ (logGrowthStepMap n).restrictScalars ℝ) k

/-- Definitional unfolding of `logGrowthStepCLM` as a linear map. -/
theorem logGrowthStepCLM_toLinearMap (k : ℕ) :
    (logGrowthStepCLM k).toLinearMap = logGrowthStepMap k := rfl

/-- Evaluation of `logGrowthStepCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logGrowthStepCLM_apply_toHolomorphic (k : ℕ) (f : WeightedHolomorphicInfty (logWeight k)) :
    (logGrowthStepCLM k f).toHolomorphic = f.toHolomorphic := rfl

/-- `logGrowthStepCLM k` is injective. -/
theorem logGrowthStepCLM_injective (k : ℕ) : Function.Injective (logGrowthStepCLM k) :=
  logGrowthStepMap_injective k

/-- Continuous linear step embedding $H_{v_{k+1}}^0 \hookrightarrow VH(\mathbb{D})$. -/
noncomputable def logGrowthZeroStepCLM (k : ℕ) :
    WeightedHolomorphicZero (logWeight k) →L[ℂ] LogGrowthHolomorphic :=
  (logGrowthStepCLM k).comp (weightedZeroSubmodule (logWeight k)).subtypeL

/-- Definitional unfolding of `logGrowthZeroStepCLM`. -/
theorem logGrowthZeroStepCLM_def (k : ℕ) :
    logGrowthZeroStepCLM k =
      (logGrowthStepCLM k).comp (weightedZeroSubmodule (logWeight k)).subtypeL := rfl

/-- Evaluation of `logGrowthZeroStepCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logGrowthZeroStepCLM_apply_toHolomorphic (k : ℕ)
    (f : WeightedHolomorphicZero (logWeight k)) :
    (logGrowthZeroStepCLM k f).toHolomorphic = f.1.toHolomorphic := rfl

/-- `logGrowthZeroStepCLM k` is injective. -/
theorem logGrowthZeroStepCLM_injective (k : ℕ) : Function.Injective (logGrowthZeroStepCLM k) :=
  (logGrowthStepCLM_injective k).comp Subtype.val_injective

namespace LogGrowthHolomorphic

/-- Continuous linear inclusion $VH(\mathbb{D}) \hookrightarrow H(\mathbb{D})$. -/
noncomputable def toHolomorphicCLM : LogGrowthHolomorphic →L[ℂ] HolomorphicOnDisc where
  toFun := toHolomorphic
  map_add' := toHolomorphic_add
  map_smul' := toHolomorphic_smul
  cont := by
    let toLin : LogGrowthHolomorphic →ₗ[ℂ] HolomorphicOnDisc :=
      { toFun := toHolomorphic
        map_add' := toHolomorphic_add
        map_smul' := toHolomorphic_smul }
    let _ (n : ℕ) : Module ℝ (WeightedHolomorphicInfty (logWeight n)) :=
      .restrictScalars ℝ ℂ (WeightedHolomorphicInfty (logWeight n))
    let _ (n : ℕ) : IsScalarTower ℝ ℂ (WeightedHolomorphicInfty (logWeight n)) :=
      .restrictScalars ℝ ℂ (WeightedHolomorphicInfty (logWeight n))
    have _ : ContinuousSMul ℝ HolomorphicOnDisc := IsScalarTower.continuousSMul ℂ
    change @Continuous LogGrowthHolomorphic HolomorphicOnDisc
      (TauCeti.finalLocallyConvexTopology fun n ↦ (logGrowthStepMap n).restrictScalars ℝ)
      inferInstance toLin
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro k
    have heq : ⇑toLin ∘ ⇑((logGrowthStepMap k).restrictScalars ℝ) =
        ⇑(WeightedHolomorphicInfty.toHolomorphicCLM (logWeight k)) := rfl
    rw [heq]
    exact (WeightedHolomorphicInfty.toHolomorphicCLM (logWeight k)).continuous

/-- Evaluation of `LogGrowthHolomorphic.toHolomorphicCLM`. -/
@[simp, grind =]
theorem toHolomorphicCLM_apply (f : LogGrowthHolomorphic) :
    toHolomorphicCLM f = f.toHolomorphic := rfl

/-- `LogGrowthHolomorphic.toHolomorphicCLM` is injective. -/
theorem toHolomorphicCLM_injective : Function.Injective toHolomorphicCLM :=
  fun _ _ h ↦ ext h

/-- Continuous evaluation at the origin on $VH(\mathbb{D})$. -/
noncomputable def evalZeroCLM : LogGrowthHolomorphic →L[ℂ] ℂ :=
  Papers.arxiv_2409_11371.evalZeroCLM.comp toHolomorphicCLM

/-- Evaluation formula for `LogGrowthHolomorphic.evalZeroCLM`. -/
@[simp, grind =]
theorem evalZeroCLM_apply (f : LogGrowthHolomorphic) :
    evalZeroCLM f = toFunC f.toHolomorphic 0 := rfl

end LogGrowthHolomorphic

/-- $VH(\mathbb{D})$ is Hausdorff (`T2Space`), via its continuous injective embedding into
$H(\mathbb{D})$. -/
instance instT2SpaceLogGrowthHolomorphic : T2Space LogGrowthHolomorphic where
  t2 f g hne := by
    have hne' : LogGrowthHolomorphic.toHolomorphicCLM f ≠
        LogGrowthHolomorphic.toHolomorphicCLM g :=
      fun heq ↦ hne (LogGrowthHolomorphic.toHolomorphicCLM_injective heq)
    obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := T2Space.t2 hne'
    exact ⟨LogGrowthHolomorphic.toHolomorphicCLM ⁻¹' U,
      LogGrowthHolomorphic.toHolomorphicCLM ⁻¹' V,
      hUo.preimage LogGrowthHolomorphic.toHolomorphicCLM.continuous,
      hVo.preimage LogGrowthHolomorphic.toHolomorphicCLM.continuous,
      hfU, hgV, hUV.preimage _⟩

/-- Witness that $VH(\mathbb{D}) = \mathrm{ind}_k H_{v_{k+1}}^\infty$ is a countable Hausdorff
inductive-limit `(LB)`-system. -/
theorem isLBSystem_logGrowth :
    IsLBSystem (fun k ↦ WeightedHolomorphicInfty (logWeight k)) logGrowthStepCLM logGrowthBond :=
  ⟨fun _ ↦ ContinuousLinearMap.ext fun _ ↦ LogGrowthHolomorphic.ext rfl,
    logGrowthStepCLM_injective,
    fun x ↦
      let ⟨k, hk⟩ := exists_step_of_mem x
      ⟨k, ⟨⟨x.toHolomorphic, hk⟩⟩, LogGrowthHolomorphic.ext rfl⟩,
    topologicalSpace_logGrowthHolomorphic_eq,
    inferInstance⟩

/-- Continuous real scalar multiplication on $VH(\mathbb{D})$. -/
instance instContinuousSMulRealLogGrowthHolomorphic : ContinuousSMul ℝ LogGrowthHolomorphic :=
  isLBSystem_logGrowth.continuousSMul_real

/-- Continuous complex scalar multiplication on $VH(\mathbb{D})$. -/
instance instContinuousSMulComplexLogGrowthHolomorphic : ContinuousSMul ℂ LogGrowthHolomorphic :=
  isLBSystem_logGrowth.continuousSMul_complex

/-- Real locally convex space structure on $VH(\mathbb{D})$. -/
instance instLocallyConvexSpaceRealLogGrowthHolomorphic :
    LocallyConvexSpace ℝ LogGrowthHolomorphic :=
  isLBSystem_logGrowth.locallyConvexSpace_real

/-- Complex locally convex space structure on $VH(\mathbb{D})$. -/
instance instLocallyConvexSpaceComplexLogGrowthHolomorphic :
    LocallyConvexSpace ℂ LogGrowthHolomorphic :=
  LocallyConvexSpace.of_real

/-- Bornological real locally convex space structure on $VH(\mathbb{D})$. -/
instance instBornologicalSpaceRealLogGrowthHolomorphic :
    BornologicalSpace ℝ LogGrowthHolomorphic :=
  isLBSystem_logGrowth.bornologicalSpace_real

/-- Continuous linear functionals separate points of $VH(\mathbb{D})$. -/
instance instSeparatingDualComplexLogGrowthHolomorphic :
    SeparatingDual ℂ LogGrowthHolomorphic :=
  isLBSystem_logGrowth.separatingDual_complex

/-- $VH(\mathbb{D})$ is a Montel space (as a `(DFS)`-space with compact bonding maps). -/
instance instMontelSpaceComplexLogGrowthHolomorphic : MontelSpace ℂ LogGrowthHolomorphic :=
  isLBSystem_logGrowth.montelSpace_of_compact isCompactOperator_logGrowthBond

/-- Bounded regularity of $VH(\mathbb{D})$: every von Neumann bounded subset lies in the image
of a closed ball of a single Banach step $H_{v_{j+1}}^\infty$. -/
theorem isVonNBounded_logGrowth_iff {A : Set LogGrowthHolomorphic} :
    IsVonNBounded ℂ A ↔ ∃ j : ℕ, ∃ R : ℝ, A ⊆ logGrowthStepCLM j '' Metric.closedBall 0 R :=
  isLBSystem_logGrowth.isVonNBounded_iff_of_compact isCompactOperator_logGrowthBond

/-- Grothendieck's factorization criterion for linear maps $VH(\mathbb{D}) \to VH(\mathbb{D})$. -/
theorem continuous_logGrowth_linearMap_iff (T : LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic) :
    Continuous T ↔
      ∀ n : ℕ, ∃ (m : ℕ)
        (T_nm : WeightedHolomorphicInfty (logWeight n) →L[ℂ]
          WeightedHolomorphicInfty (logWeight m)),
        (logGrowthStepCLM m).toLinearMap.comp T_nm.toLinearMap =
          T.comp (logGrowthStepCLM n).toLinearMap :=
  isLBSystem_logGrowth.continuous_linearMap_iff_forall_exists_step isLBSystem_logGrowth T

/-- Compactness criterion on $VH(\mathbb{D})$: a continuous linear operator on $VH(\mathbb{D})$ is
compact iff its range on every step $H_{v_{k+1}}^\infty$ lands in a fixed step
$H_{v_{m+1}}^\infty$. -/
theorem isCompactLCHSOp_logGrowth_iff (T : LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic) :
    IsCompactLCHSOp T ↔
      ∃ m : ℕ, ∀ k : ℕ,
        Set.range (T.comp (logGrowthStepCLM k)) ⊆ Set.range (logGrowthStepCLM m) :=
  isLBSystem_logGrowth.isCompactLCHSOp_iff_forall_range_subset isCompactOperator_logGrowthBond T

end LogGrowthSpace

/-! ### Part 4: Embeddings and density -/

section EmbeddingsAndDensity

/-- Canonical ambient holomorphic representative in $H(\mathbb{D})$ of a bounded holomorphic
function $f \in H^\infty(\mathbb{D})$. -/
noncomputable def boundedToHolomorphic
    (f : TauCeti.boundedHolomorphicFunctions ℂ unitDisc) : HolomorphicOnDisc :=
  ofHolomorphicOn (TauCeti.BoundedHolomorphicFunctions.extend f)
    (unitDisc_def ▸ TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f)

lemma toFunC_boundedToHolomorphic
    (f : TauCeti.boundedHolomorphicFunctions ℂ unitDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (boundedToHolomorphic f) z = (f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩ := by
  dsimp only [boundedToHolomorphic]
  rw [toFunC_ofHolomorphicOn _ _ hz]
  exact TauCeti.BoundedHolomorphicFunctions.extend_apply f ⟨z, mem_unitDisc_iff.mpr hz⟩

lemma memWeightedInfty_logStepOne_of_bounded
    (f : TauCeti.boundedHolomorphicFunctions ℂ unitDisc) :
    MemWeightedInfty (logWeight 0) (boundedToHolomorphic f) := by
  refine memWeightedInfty_iff.mpr ⟨‖f‖, fun z hz ↦ ?_⟩
  rw [toFunC_boundedToHolomorphic f hz, logWeight_zero]
  have h1 : logBaseWeight ‖z‖ ≤ 1 := logBaseWeight_le_one hz
  have h2 : ‖(f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩‖ ≤ ‖f‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩
  calc logBaseWeight ‖z‖ * ‖(f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩‖
      ≤ 1 * ‖f‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

/-- Canonical continuous linear embedding $H^\infty(\mathbb{D}) \hookrightarrow H_{v_1}^\infty$. -/
noncomputable def boundedHolomorphicToLogStepOneCLM :
    TauCeti.boundedHolomorphicFunctions ℂ unitDisc →L[ℂ] WeightedHolomorphicInfty (logWeight 0) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨⟨boundedToHolomorphic f, memWeightedInfty_logStepOne_of_bounded f⟩⟩
      map_add' := fun f g ↦ by
        apply WeightedHolomorphicInfty.ext
        ext z hz
        rw [WeightedHolomorphicInfty.toHolomorphic_add, toFunC_add]
        change toFunC (boundedToHolomorphic (f + g)) z =
          toFunC (boundedToHolomorphic f) z + toFunC (boundedToHolomorphic g) z
        rw [toFunC_boundedToHolomorphic (f + g) hz, toFunC_boundedToHolomorphic f hz,
          toFunC_boundedToHolomorphic g hz]
        rfl
      map_smul' := fun c f ↦ by
        apply WeightedHolomorphicInfty.ext
        ext z hz
        rw [WeightedHolomorphicInfty.toHolomorphic_smul, toFunC_smul]
        change toFunC (boundedToHolomorphic (c • f)) z =
          c * toFunC (boundedToHolomorphic f) z
        rw [toFunC_boundedToHolomorphic (c • f) hz, toFunC_boundedToHolomorphic f hz]
        rfl }
    1 fun f ↦ by
      rw [one_mul]
      refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
      change logWeight 0 ‖z‖ * ‖toFunC (boundedToHolomorphic f) z‖ ≤ ‖f‖
      rw [toFunC_boundedToHolomorphic f hz, logWeight_zero]
      have h1 : logBaseWeight ‖z‖ ≤ 1 := logBaseWeight_le_one hz
      have h2 : ‖(f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩‖ ≤ ‖f‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩
      calc logBaseWeight ‖z‖ * ‖(f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩‖
          ≤ 1 * ‖f‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _

/-- Evaluation of `boundedHolomorphicToLogStepOneCLM` on $\mathbb{D}$. -/
theorem boundedHolomorphicToLogStepOneCLM_apply_toFunC
    (f : TauCeti.boundedHolomorphicFunctions ℂ unitDisc) (z : unitDisc) :
    toFunC (boundedHolomorphicToLogStepOneCLM f).toHolomorphic z.1 = (f : unitDisc →ᵇ ℂ) z :=
  toFunC_boundedToHolomorphic f (mem_unitDisc_iff.mp z.2)

/-- Norm bound `‖boundedHolomorphicToLogStepOneCLM f‖ ≤ ‖f‖`. -/
theorem norm_boundedHolomorphicToLogStepOneCLM_le
    (f : TauCeti.boundedHolomorphicFunctions ℂ unitDisc) :
    ‖boundedHolomorphicToLogStepOneCLM f‖ ≤ ‖f‖ := by
  refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
  have hmem : (⟨z, mem_unitDisc_iff.mpr hz⟩ : unitDisc).1 = z := rfl
  rw [← hmem, boundedHolomorphicToLogStepOneCLM_apply_toFunC, logWeight_zero]
  have h1 : logBaseWeight ‖z‖ ≤ 1 := logBaseWeight_le_one hz
  have h2 : ‖(f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩‖ ≤ ‖f‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩
  calc logBaseWeight ‖z‖ * ‖(f : unitDisc →ᵇ ℂ) ⟨z, mem_unitDisc_iff.mpr hz⟩‖
      ≤ 1 * ‖f‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

/-- `boundedHolomorphicToLogStepOneCLM` is injective. -/
theorem boundedHolomorphicToLogStepOneCLM_injective :
    Function.Injective boundedHolomorphicToLogStepOneCLM := by
  intro f g h
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro z
  have hz := congrArg (fun w : WeightedHolomorphicInfty (logWeight 0) ↦
    toFunC w.toHolomorphic z.1) h
  rwa [boundedHolomorphicToLogStepOneCLM_apply_toFunC f z,
    boundedHolomorphicToLogStepOneCLM_apply_toFunC g z] at hz

/-- Canonical continuous linear embedding $H^\infty(\mathbb{D}) \hookrightarrow VH(\mathbb{D})$. -/
noncomputable def boundedHolomorphicToLogGrowthCLM :
    TauCeti.boundedHolomorphicFunctions ℂ unitDisc →L[ℂ] LogGrowthHolomorphic :=
  (logGrowthStepCLM 0).comp boundedHolomorphicToLogStepOneCLM

/-- Definitional unfolding of `boundedHolomorphicToLogGrowthCLM`. -/
theorem boundedHolomorphicToLogGrowthCLM_def :
    boundedHolomorphicToLogGrowthCLM =
      (logGrowthStepCLM 0).comp boundedHolomorphicToLogStepOneCLM := rfl

/-- Evaluation of `boundedHolomorphicToLogGrowthCLM` on $\mathbb{D}$. -/
theorem boundedHolomorphicToLogGrowthCLM_apply_toFunC
    (f : TauCeti.boundedHolomorphicFunctions ℂ unitDisc) (z : unitDisc) :
    toFunC (boundedHolomorphicToLogGrowthCLM f).toHolomorphic z.1 = (f : unitDisc →ᵇ ℂ) z :=
  boundedHolomorphicToLogStepOneCLM_apply_toFunC f z

/-- `boundedHolomorphicToLogGrowthCLM` is injective. -/
theorem boundedHolomorphicToLogGrowthCLM_injective :
    Function.Injective boundedHolomorphicToLogGrowthCLM :=
  (logGrowthStepCLM_injective 0).comp boundedHolomorphicToLogStepOneCLM_injective

/-- For every $\gamma > 0$ and $k \in \mathbb{N}$,
$\lim_{r \to 1^-} w_\gamma(r) / v_{k+1}(r) = 0$. -/
theorem tendsto_korenblumWeight_div_logWeight {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Tendsto (fun r : ℝ ↦ korenblumWeight γ r / logWeight k r)
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  let δ : ℝ := γ / ((k + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hγ (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hmul : Tendsto (fun x : ℝ ↦ -Real.log x * x ^ δ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h0 := (tendsto_log_mul_rpow_nhdsGT_zero hδ).neg
    simpa [neg_zero, neg_mul] using h0
  have hcomp : Tendsto (fun r : ℝ ↦ (-Real.log (1 - r) * (1 - r) ^ δ) ^ (k + 1))
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    have hpow := (hmul.comp tendsto_one_sub_nhdsLT_one).pow (k + 1)
    simpa [zero_pow (Nat.succ_ne_zero k)] using hpow
  refine hcomp.congr' ?_
  have hlt : 1 - Real.exp (-1) < (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  rw [korenblumWeight_def, logWeight_def, logBaseWeight_eq_inv_neg_log_of_ge hr.1.le hr.2,
    inv_pow, div_inv_eq_mul, mul_pow, mul_comm ((1 - r) ^ γ)]
  congr 1
  rw [← Real.rpow_natCast ((1 - r) ^ δ) (k + 1), ← Real.rpow_mul h1r.le]
  congr 1
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  dsimp [δ]
  field_simp [hk0]

/-- Uniform weight comparison: for every $\gamma > 0$ and $k \in \mathbb{N}$, there exists
$C > 0$ such that $w_\gamma(r) \le C v_{k+1}(r)$ for all $r \in [0, 1)$. -/
theorem exists_korenblumWeight_le_mul_logWeight {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ∃ C > 0, ∀ r ∈ Ico (0 : ℝ) 1, korenblumWeight γ r ≤ C * logWeight k r := by
  have _ : IsDiscWeight (korenblumWeight γ) := isDiscWeight_korenblumWeight hγ
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_korenblumWeight_div_logWeight hγ k) 1 one_pos
  let r₀ : ℝ := max 0 (1 - δ / 2)
  have hr₀0 : 0 ≤ r₀ := le_max_left _ _
  have hr₀1 : r₀ < 1 := max_lt one_pos (by linarith)
  have hcont : ContinuousOn (fun r : ℝ ↦ korenblumWeight γ r / logWeight k r) (Icc 0 r₀) :=
    (IsDiscWeight.continuousOn.mono (Icc_subset_Ico_right hr₀1)).div
      (IsDiscWeight.continuousOn.mono (Icc_subset_Ico_right hr₀1))
      fun r hr ↦ (logWeight_pos k (Icc_subset_Ico_right hr₀1 hr).2).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max M 1, by positivity, fun r hr ↦ ?_⟩
  have hlog_pos : 0 < logWeight k r := logWeight_pos k hr.2
  rw [← div_le_iff₀ hlog_pos]
  by_cases hle : r ≤ r₀
  · exact (hM ⟨r, ⟨hr.1, hle⟩, rfl⟩).trans (le_max_left _ _)
  · have hr_gt : r₀ < r := not_le.mp hle
    have hdist : dist r 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
      linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
    have hlt := hδ_lt hr.2 hdist
    have hnn : 0 ≤ korenblumWeight γ r / logWeight k r :=
      div_nonneg (korenblumWeight_pos γ hr.2).le hlog_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact hlt.le.trans (le_max_right _ _)

/-- Continuous compact linking inclusion $H_{v_{k+1}}^\infty \hookrightarrow A_0^{-\gamma}$ for
$\gamma > 0$. -/
noncomputable def logStepToKorenblumZeroCLM (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    WeightedHolomorphicInfty (logWeight k) →L[ℂ] KorenblumZero γ :=
  weightedLinkingZeroCLM (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight Fact.out k)

/-- Definitional unfolding of `logStepToKorenblumZeroCLM`. -/
theorem logStepToKorenblumZeroCLM_def (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    logStepToKorenblumZeroCLM γ k = weightedLinkingZeroCLM (logWeight k) (korenblumWeight γ)
      (tendsto_korenblumWeight_div_logWeight Fact.out k) := rfl

/-- Evaluation of `logStepToKorenblumZeroCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logStepToKorenblumZeroCLM_apply_toHolomorphic (γ : ℝ) [Fact (0 < γ)] (k : ℕ)
    (f : WeightedHolomorphicInfty (logWeight k)) :
    (logStepToKorenblumZeroCLM γ k f : KorenblumInfty γ).toHolomorphic = f.toHolomorphic := rfl

/-- `logStepToKorenblumZeroCLM γ k` is injective. -/
theorem logStepToKorenblumZeroCLM_injective (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    Function.Injective (logStepToKorenblumZeroCLM γ k) :=
  weightedLinkingZeroCLM_injective (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight Fact.out k)

/-- `logStepToKorenblumZeroCLM γ k` is a compact operator. -/
theorem isCompactOperator_logStepToKorenblumZeroCLM (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    IsCompactOperator (logStepToKorenblumZeroCLM γ k) :=
  isCompactOperator_weightedLinkingZeroCLM (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight Fact.out k)

/-- Continuous compact linking inclusion $H_{v_{k+1}}^\infty \hookrightarrow A^{-\gamma}$ for
$\gamma > 0$. -/
noncomputable def logStepToKorenblumInftyCLM (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    WeightedHolomorphicInfty (logWeight k) →L[ℂ] KorenblumInfty γ :=
  weightedLinkingCLM (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight Fact.out k)

/-- Definitional unfolding of `logStepToKorenblumInftyCLM`. -/
theorem logStepToKorenblumInftyCLM_def (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    logStepToKorenblumInftyCLM γ k = weightedLinkingCLM (logWeight k) (korenblumWeight γ)
      (tendsto_korenblumWeight_div_logWeight Fact.out k) := rfl

/-- Evaluation of `logStepToKorenblumInftyCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logStepToKorenblumInftyCLM_apply_toHolomorphic (γ : ℝ) [Fact (0 < γ)] (k : ℕ)
    (f : WeightedHolomorphicInfty (logWeight k)) :
    (logStepToKorenblumInftyCLM γ k f).toHolomorphic = f.toHolomorphic := rfl

/-- `logStepToKorenblumInftyCLM γ k` is injective. -/
theorem logStepToKorenblumInftyCLM_injective (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    Function.Injective (logStepToKorenblumInftyCLM γ k) :=
  weightedLinkingCLM_injective (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight Fact.out k)

/-- `logStepToKorenblumInftyCLM γ k` is a compact operator. -/
theorem isCompactOperator_logStepToKorenblumInftyCLM (γ : ℝ) [Fact (0 < γ)] (k : ℕ) :
    IsCompactOperator (logStepToKorenblumInftyCLM γ k) :=
  isCompactOperator_weightedLinkingCLM (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight Fact.out k)

/-- Every function in $VH(\mathbb{D})$ belongs to $A_0^{-\gamma}$ for every $\gamma > 0$. -/
theorem memWeightedZero_korenblum_of_mem_logGrowth {γ : ℝ} (hγ : 0 < γ)
    (f : LogGrowthHolomorphic) : MemWeightedZero (korenblumWeight γ) f.toHolomorphic := by
  have _ : IsDiscWeight (korenblumWeight γ) := isDiscWeight_korenblumWeight hγ
  obtain ⟨k, hk⟩ := exists_step_of_mem f
  exact memWeightedZero_of_memWeightedInfty_of_tendsto_div (logWeight k) (korenblumWeight γ)
    (tendsto_korenblumWeight_div_logWeight hγ k) ⟨⟨f.toHolomorphic, hk⟩⟩

/-- Every function in $VH(\mathbb{D})$ belongs to $A^{-\gamma}$ for every $\gamma > 0$. -/
theorem memWeightedInfty_korenblum_of_mem_logGrowth {γ : ℝ} (hγ : 0 < γ)
    (f : LogGrowthHolomorphic) : MemWeightedInfty (korenblumWeight γ) f.toHolomorphic := by
  have _ : IsDiscWeight (korenblumWeight γ) := isDiscWeight_korenblumWeight hγ
  exact (memWeightedZero_korenblum_of_mem_logGrowth hγ f).memWeightedInfty

/-- Continuous linear embedding $VH(\mathbb{D}) \hookrightarrow A_0^{-\gamma}$ for
$\gamma > 0$. -/
noncomputable def logGrowthToKorenblumZeroCLM (γ : ℝ) [Fact (0 < γ)] :
    LogGrowthHolomorphic →L[ℂ] KorenblumZero γ :=
  let toLin : LogGrowthHolomorphic →ₗ[ℂ] KorenblumZero γ :=
    { toFun := fun f ↦
        ⟨⟨f.toHolomorphic, memWeightedInfty_korenblum_of_mem_logGrowth Fact.out f⟩,
          (mem_weightedZeroSubmodule_iff (korenblumWeight γ)).mpr
            (memWeightedZero_korenblum_of_mem_logGrowth Fact.out f)⟩
      map_add' := fun _ _ ↦ Subtype.ext (WeightedHolomorphicInfty.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (WeightedHolomorphicInfty.ext rfl) }
  { toLinearMap := toLin
    cont := by
      have _ : LocallyConvexSpace ℝ (KorenblumZero γ) :=
        LocallyConvexSpace.induced
          ((weightedZeroSubmodule (korenblumWeight γ)).subtype.restrictScalars ℝ)
      change Continuous ⇑toLin
      rw [isLBSystem_logGrowth.continuous_iff_continuous_comp toLin]
      intro k
      have heq : ⇑toLin ∘ ⇑(logGrowthStepCLM k) = ⇑(logStepToKorenblumZeroCLM γ k) := rfl
      rw [heq]
      exact (logStepToKorenblumZeroCLM γ k).continuous }

/-- Evaluation of `logGrowthToKorenblumZeroCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logGrowthToKorenblumZeroCLM_apply_toHolomorphic (γ : ℝ) [Fact (0 < γ)]
    (f : LogGrowthHolomorphic) :
    (logGrowthToKorenblumZeroCLM γ f : KorenblumInfty γ).toHolomorphic = f.toHolomorphic := rfl

/-- `logGrowthToKorenblumZeroCLM γ` is injective. -/
theorem logGrowthToKorenblumZeroCLM_injective (γ : ℝ) [Fact (0 < γ)] :
    Function.Injective (logGrowthToKorenblumZeroCLM γ) :=
  fun _ _ h ↦ LogGrowthHolomorphic.ext
    (congrArg (fun g : KorenblumZero γ ↦ g.1.toHolomorphic) h)

/-- Continuous linear embedding $VH(\mathbb{D}) \hookrightarrow A^{-\gamma}$ for
$\gamma > 0$. -/
noncomputable def logGrowthToKorenblumInftyCLM (γ : ℝ) [Fact (0 < γ)] :
    LogGrowthHolomorphic →L[ℂ] KorenblumInfty γ :=
  (weightedZeroSubmodule (korenblumWeight γ)).subtypeL.comp (logGrowthToKorenblumZeroCLM γ)

/-- Definitional unfolding of `logGrowthToKorenblumInftyCLM`. -/
theorem logGrowthToKorenblumInftyCLM_def (γ : ℝ) [Fact (0 < γ)] :
    logGrowthToKorenblumInftyCLM γ =
      (weightedZeroSubmodule (korenblumWeight γ)).subtypeL.comp
        (logGrowthToKorenblumZeroCLM γ) := rfl

/-- Evaluation of `logGrowthToKorenblumInftyCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem logGrowthToKorenblumInftyCLM_apply_toHolomorphic (γ : ℝ) [Fact (0 < γ)]
    (f : LogGrowthHolomorphic) :
    (logGrowthToKorenblumInftyCLM γ f).toHolomorphic = f.toHolomorphic := rfl

/-- `logGrowthToKorenblumInftyCLM γ` is injective. -/
theorem logGrowthToKorenblumInftyCLM_injective (γ : ℝ) [Fact (0 < γ)] :
    Function.Injective (logGrowthToKorenblumInftyCLM γ) :=
  fun _ _ h ↦ LogGrowthHolomorphic.ext
    (congrArg (fun g : KorenblumInfty γ ↦ g.toHolomorphic) h)

/-- Equality of intersections of Korenblum spaces in $H(\mathbb{D})$:
$\bigcap_{\gamma > 0} A^{-\gamma} = \bigcap_{\gamma > 0} A_0^{-\gamma}$. -/
theorem iInter_korenblumInfty_eq_iInter_korenblumZero :
    (⋂ (γ : ℝ) (_ : 0 < γ),
        {f : HolomorphicOnDisc | MemWeightedInfty (korenblumWeight γ) f}) =
      ⋂ (γ : ℝ) (_ : 0 < γ),
        {f : HolomorphicOnDisc | MemWeightedZero (korenblumWeight γ) f} := by
  ext f
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h γ hγ
    have _ : IsDiscWeight (korenblumWeight (γ / 2)) :=
      isDiscWeight_korenblumWeight (half_pos hγ)
    have _ : IsDiscWeight (korenblumWeight γ) := isDiscWeight_korenblumWeight hγ
    have hdiv : Tendsto (fun r : ℝ ↦ korenblumWeight γ r / korenblumWeight (γ / 2) r)
        (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      have hhalf : Tendsto (fun r : ℝ ↦ korenblumWeight (γ / 2) r)
          (nhdsWithin 1 (Iio 1)) (𝓝 0) := IsDiscWeight.tendsto_zero
      refine hhalf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h1r : 0 < 1 - r := sub_pos.mpr hr
      simp only [korenblumWeight_def]
      rw [← Real.rpow_sub h1r]
      congr 1
      ring
    exact memWeightedZero_of_memWeightedInfty_of_tendsto_div (korenblumWeight (γ / 2))
      (korenblumWeight γ) hdiv ⟨⟨f, h (γ / 2) (half_pos hγ)⟩⟩
  · intro h γ hγ
    have _ : IsDiscWeight (korenblumWeight γ) := isDiscWeight_korenblumWeight hγ
    exact (h γ hγ).memWeightedInfty

/-- Inclusion $VH(\mathbb{D}) \subseteq \bigcap_{\gamma > 0} A^{-\gamma}$ as subsets of
$H(\mathbb{D})$. -/
theorem logGrowthSubmodule_subset_iInter_korenblum :
    (logGrowthSubmodule : Set HolomorphicOnDisc) ⊆
      ⋂ (γ : ℝ) (_ : 0 < γ),
        {f : HolomorphicOnDisc | MemWeightedInfty (korenblumWeight γ) f} := by
  intro f hf
  simp only [mem_iInter, mem_ofPred_eq]
  intro γ hγ
  exact memWeightedInfty_korenblum_of_mem_logGrowth hγ ⟨⟨f, hf⟩⟩

/-- Inclusion $VH(\mathbb{D}) \subseteq \bigcap_{\gamma > 0} A_0^{-\gamma}$ as subsets of
$H(\mathbb{D})$. -/
theorem logGrowthSubmodule_subset_iInter_korenblumZero :
    (logGrowthSubmodule : Set HolomorphicOnDisc) ⊆
      ⋂ (γ : ℝ) (_ : 0 < γ),
        {f : HolomorphicOnDisc | MemWeightedZero (korenblumWeight γ) f} := by
  rw [← iInter_korenblumInfty_eq_iInter_korenblumZero]
  exact logGrowthSubmodule_subset_iInter_korenblum

namespace LogGrowthHolomorphic

/-- Canonical linear embedding of complex polynomials into $VH(\mathbb{D})$. -/
noncomputable def ofPolynomial : Polynomial ℂ →ₗ[ℂ] LogGrowthHolomorphic where
  toFun p := logGrowthStepCLM 0 (WeightedHolomorphicInfty.ofPolynomialInfty (logWeight 0) p)
  map_add' p q := by
    apply ext
    rw [toHolomorphic_add, logGrowthStepCLM_apply_toHolomorphic,
      logGrowthStepCLM_apply_toHolomorphic, logGrowthStepCLM_apply_toHolomorphic,
      WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty,
      WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty,
      WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty]
    exact map_add Papers.arxiv_2409_11371.ofPolynomial p q
  map_smul' c p := by
    apply ext
    rw [toHolomorphic_smul, logGrowthStepCLM_apply_toHolomorphic,
      logGrowthStepCLM_apply_toHolomorphic,
      WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty,
      WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty]
    exact map_smul Papers.arxiv_2409_11371.ofPolynomial c p

/-- Definitional unfolding of `LogGrowthHolomorphic.ofPolynomial`. -/
theorem ofPolynomial_def (p : Polynomial ℂ) :
    ofPolynomial p =
      logGrowthStepCLM 0 (WeightedHolomorphicInfty.ofPolynomialInfty (logWeight 0) p) := rfl

/-- Underlying holomorphic function of `LogGrowthHolomorphic.ofPolynomial p`. -/
@[simp, grind =]
theorem toHolomorphic_ofPolynomial (p : Polynomial ℂ) :
    (ofPolynomial p).toHolomorphic = Papers.arxiv_2409_11371.ofPolynomial p := by
  rw [ofPolynomial_def, logGrowthStepCLM_apply_toHolomorphic,
    WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty]

/-- `LogGrowthHolomorphic.ofPolynomial` is injective. -/
theorem ofPolynomial_injective : Function.Injective ofPolynomial := by
  intro p q hpq
  apply Papers.arxiv_2409_11371.ofPolynomial_injective
  have h := congrArg toHolomorphic hpq
  rwa [toHolomorphic_ofPolynomial, toHolomorphic_ofPolynomial] at h

/-- $VH(\mathbb{D})$ is dense in $H(\mathbb{D})$ (since it contains all polynomials). -/
theorem denseRange_toHolomorphicCLM : DenseRange toHolomorphicCLM := by
  rw [DenseRange]
  refine denseRange_ofPolynomial.mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨ofPolynomial p, by simp⟩

/-- $VH(\mathbb{D})$ is nontrivial (it contains nonzero polynomials such as $1$). -/
instance instNontrivialLogGrowthHolomorphic : Nontrivial LogGrowthHolomorphic :=
  ⟨⟨ofPolynomial 1, 0, fun h ↦ by
    have h0 : (ofPolynomial (1 : Polynomial ℂ)).toHolomorphic =
        (ofPolynomial (0 : Polynomial ℂ)).toHolomorphic := by
      rw [h, toHolomorphic_zero, toHolomorphic_ofPolynomial, map_zero]
    have hne : (1 : Polynomial ℂ) ≠ 0 := one_ne_zero
    exact hne (Papers.arxiv_2409_11371.ofPolynomial_injective h0)⟩⟩

end LogGrowthHolomorphic

end EmbeddingsAndDensity

end Papers.arxiv_2409_11371
