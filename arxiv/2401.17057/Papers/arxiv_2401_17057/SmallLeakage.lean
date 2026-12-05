module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_17057.ShannonBounds
public import Papers.arxiv_2401_17057.RenyiBounds

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Leakage Upper Bound and Asymptotics for Guessing Advantage vs. Rényi Entropy

This module formalizes Section III-C, Corollary 1 (`\label{thm:explicit}`, eqs. (17)–(18),
`main.tex` lines 487–510) of Julien Béguinot and Olivier Rioul,
*"What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages"*
(`arXiv:2401.17057v1`) across all three regimes (`0 < α < 1`, `α = 1`, and `1 < α`):

- Smooth parametric advantage curves (`subParamGuessingAdv`, `subParamInfoAdv`,
  `superParamGuessingAdv`, `superParamInfoAdv`, `oneParamGuessingAdv`, `oneParamInfoAdv`) and
  their exact connections to `subRenyiOptPMF`, `superRenyiOptPMF`, and
  `genGeomPMF ρ (Real.exp_pos (-γ))`.
- First- and second-order derivatives at `γ = 0` and Big-O Taylor expansions matching eq. (18)
  (`=O[𝓝 0]` `γ ^ 2` and `γ ^ 3` remainders).
- Small-leakage square-root asymptotic ratios as `γ → 0⁺` in all three regimes, together with
  their `ρ = 1` specializations `√((M ^ 2 - 1) / (6 * α))`.
- Universal small-leakage upper bound `smallLeakage_guessingAdvantage_upper_bound` for arbitrary
  measurable observation spaces `Y`, probability measures `ν`, and measurable posteriors `p`
  (eq. (17)), its `ρ = 1` specialization, sharpness `smallLeakage_guessingAdvantage_sharp`, and
  a standing-hypothesis non-vacuity witness `nonvacuity_smallLeakage`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Smooth Parametric Advantage Curves and Optimal-PMF Connections -/

section ParametricAdvantageCurves

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Parametric guessing advantage `ΔG_ρ(q_{α,ρ,γ})` along the Theorem 3 curve (`0 < α < 1`). -/
def subParamGuessingAdv (α ρ : ℝ) (M : ℕ) (γ : ℝ) : ℝ :=
  uniformGuessingEntropy ρ M -
    (∑ i : Fin M, rankVal i ^ ρ * subRenyiTerm ρ γ i ^ (holderConj α - 1)) /
      subRenyiDenom M α ρ γ

/-- Definitional unfolding of `subParamGuessingAdv`. -/
lemma subParamGuessingAdv_def (α ρ : ℝ) (M : ℕ) (γ : ℝ) :
    subParamGuessingAdv α ρ M γ =
      uniformGuessingEntropy ρ M -
        (∑ i : Fin M, rankVal i ^ ρ * subRenyiTerm ρ γ i ^ (holderConj α - 1)) /
          subRenyiDenom M α ρ γ := by
  rw [subParamGuessingAdv]

/-- Parametric information advantage `ΔH_α(q_{α,ρ,γ})` along the Theorem 3 curve
(`0 < α < 1`). -/
def subParamInfoAdv (α ρ : ℝ) (M : ℕ) (γ : ℝ) : ℝ :=
  Real.log M -
    (holderConj α * Real.log (subRenyiDenom M α ρ γ) +
      (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ))

/-- Definitional unfolding of `subParamInfoAdv`. -/
lemma subParamInfoAdv_def (α ρ : ℝ) (M : ℕ) (γ : ℝ) :
    subParamInfoAdv α ρ M γ =
      Real.log M -
        (holderConj α * Real.log (subRenyiDenom M α ρ γ) +
          (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ)) := by
  rw [subParamInfoAdv]

/-- Parametric guessing advantage `ΔG_ρ(q_{α,ρ,γ})` along the Theorem 3 curve (`1 < α`). -/
def superParamGuessingAdv (α ρ : ℝ) (M : ℕ) (γ : ℝ) : ℝ :=
  uniformGuessingEntropy ρ M -
    (∑ i : Fin M, rankVal i ^ ρ * superRenyiTerm ρ γ i ^ (holderConj α - 1)) /
      superRenyiDenom M α ρ γ

/-- Definitional unfolding of `superParamGuessingAdv`. -/
lemma superParamGuessingAdv_def (α ρ : ℝ) (M : ℕ) (γ : ℝ) :
    superParamGuessingAdv α ρ M γ =
      uniformGuessingEntropy ρ M -
        (∑ i : Fin M, rankVal i ^ ρ * superRenyiTerm ρ γ i ^ (holderConj α - 1)) /
          superRenyiDenom M α ρ γ := by
  rw [superParamGuessingAdv]

/-- Parametric information advantage `ΔH_α(q_{α,ρ,γ})` along the Theorem 3 curve (`1 < α`). -/
def superParamInfoAdv (α ρ : ℝ) (M : ℕ) (γ : ℝ) : ℝ :=
  Real.log M -
    (holderConj α * Real.log (superRenyiDenom M α ρ γ) +
      (1 - holderConj α) * Real.log (superRenyiNum M α ρ γ))

/-- Definitional unfolding of `superParamInfoAdv`. -/
lemma superParamInfoAdv_def (α ρ : ℝ) (M : ℕ) (γ : ℝ) :
    superParamInfoAdv α ρ M γ =
      Real.log M -
        (holderConj α * Real.log (superRenyiDenom M α ρ γ) +
          (1 - holderConj α) * Real.log (superRenyiNum M α ρ γ)) := by
  rw [superParamInfoAdv]

/-- Parametric guessing advantage `ΔG_ρ(q_{ρ,e^{-γ}})` along the Theorem 2 curve (`α = 1`). -/
def oneParamGuessingAdv (ρ : ℝ) (M : ℕ) (γ : ℝ) : ℝ :=
  uniformGuessingEntropy ρ M -
    (∑ i : Fin M, rankVal i ^ ρ * Real.exp (-γ * rankVal i ^ ρ)) /
      (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ))

/-- Definitional unfolding of `oneParamGuessingAdv`. -/
lemma oneParamGuessingAdv_def (ρ : ℝ) (M : ℕ) (γ : ℝ) :
    oneParamGuessingAdv ρ M γ =
      uniformGuessingEntropy ρ M -
        (∑ i : Fin M, rankVal i ^ ρ * Real.exp (-γ * rankVal i ^ ρ)) /
          (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ)) := by
  rw [oneParamGuessingAdv]

/-- Parametric information advantage `ΔH_1(q_{ρ,e^{-γ}})` along the Theorem 2 curve (`α = 1`). -/
def oneParamInfoAdv (ρ : ℝ) (M : ℕ) (γ : ℝ) : ℝ :=
  Real.log M -
    (Real.log (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ)) +
      γ * ((∑ i : Fin M, rankVal i ^ ρ * Real.exp (-γ * rankVal i ^ ρ)) /
        (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ))))

/-- Definitional unfolding of `oneParamInfoAdv`. -/
lemma oneParamInfoAdv_def (ρ : ℝ) (M : ℕ) (γ : ℝ) :
    oneParamInfoAdv ρ M γ =
      Real.log M -
        (Real.log (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ)) +
          γ * ((∑ i : Fin M, rankVal i ^ ρ * Real.exp (-γ * rankVal i ^ ρ)) /
            (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ)))) := by
  rw [oneParamInfoAdv]

@[simp]
theorem subParamGuessingAdv_zero (α ρ : ℝ) : subParamGuessingAdv α ρ M 0 = 0 := by
  rw [subParamGuessingAdv_def, subRenyiDenom_def, uniformGuessingEntropy_def]
  simp only [subRenyiTerm_apply, sub_zero, zero_mul, add_zero, Real.one_rpow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_inv_mul, sub_self]

@[simp]
theorem subParamInfoAdv_zero (α ρ : ℝ) : subParamInfoAdv α ρ M 0 = 0 := by
  rw [subParamInfoAdv_def, subRenyiDenom_def, subRenyiNum_def]
  simp only [subRenyiTerm_apply, sub_zero, zero_mul, add_zero, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

@[simp]
theorem superParamGuessingAdv_zero (α ρ : ℝ) : superParamGuessingAdv α ρ M 0 = 0 := by
  rw [superParamGuessingAdv_def, superRenyiDenom_def, uniformGuessingEntropy_def]
  simp only [superRenyiTerm_apply, zero_mul, sub_zero, max_eq_left zero_le_one, Real.one_rpow,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_inv_mul, sub_self]

@[simp]
theorem superParamInfoAdv_zero (α ρ : ℝ) : superParamInfoAdv α ρ M 0 = 0 := by
  rw [superParamInfoAdv_def, superRenyiDenom_def, superRenyiNum_def]
  simp only [superRenyiTerm_apply, zero_mul, sub_zero, max_eq_left zero_le_one, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

@[simp]
theorem oneParamGuessingAdv_zero (ρ : ℝ) : oneParamGuessingAdv ρ M 0 = 0 := by
  rw [oneParamGuessingAdv_def, uniformGuessingEntropy_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_inv_mul, sub_self]

@[simp]
theorem oneParamInfoAdv_zero (ρ : ℝ) : oneParamInfoAdv ρ M 0 = 0 := by
  rw [oneParamInfoAdv_def]; simp

/-- For `0 < α < 1`, `ρ ≥ 0`, and `γ ≥ 0`, `guessingAdvantage` of `subRenyiOptPMF` equals
`subParamGuessingAdv α ρ M γ`. -/
theorem guessingAdvantage_subRenyiOptPMF_eq [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {α : ℝ} (hα1 : α < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    guessingAdvantage ρ ν (fun _ ↦ subRenyiOptPMF (M := M) α hρ hγ) =
      subParamGuessingAdv α ρ M γ := by
  rw [guessingAdvantage_const, guessingEntropy_subRenyiOptPMF_eq_div hα1 hρ hγ,
    subParamGuessingAdv_def]

/-- For `0 < α < 1`, `ρ ≥ 0`, and `γ ≥ 0`, `infoAdvantage` of `subRenyiOptPMF` equals
`subParamInfoAdv α ρ M γ`. -/
theorem infoAdvantage_subRenyiOptPMF_eq [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    infoAdvantage α ν (fun _ ↦ subRenyiOptPMF (M := M) α hρ hγ) = subParamInfoAdv α ρ M γ := by
  rw [infoAdvantage_const, renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ hγ, subParamInfoAdv_def]

/-- For `1 < α`, `ρ ≥ 0`, and `0 ≤ γ < 1`, `guessingAdvantage` of `superRenyiOptPMF` equals
`superParamGuessingAdv α ρ M γ`. -/
theorem guessingAdvantage_superRenyiOptPMF_eq [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    guessingAdvantage ρ ν (fun _ ↦ superRenyiOptPMF (M := M) α ρ hγ1) =
      superParamGuessingAdv α ρ M γ := by
  rw [guessingAdvantage_const, guessingEntropy_superRenyiOptPMF_eq_div hα hρ hγ0 hγ1,
    superParamGuessingAdv_def]

/-- For `1 < α` and `γ < 1`, `infoAdvantage` of `superRenyiOptPMF` equals
`superParamInfoAdv α ρ M γ`. -/
theorem infoAdvantage_superRenyiOptPMF_eq [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    infoAdvantage α ν (fun _ ↦ superRenyiOptPMF (M := M) α ρ hγ1) =
      superParamInfoAdv α ρ M γ := by
  rw [infoAdvantage_const, renyiEntropy_superRenyiOptPMF_eq hα ρ hγ1, superParamInfoAdv_def]

private lemma exp_neg_mul_eq_rpow (γ r : ℝ) : Real.exp (-γ) ^ r = Real.exp (-γ * r) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (-γ)), Real.log_exp]

/-- For `ρ ≥ 0` and `γ ≥ 0`, `guessingAdvantage` of `genGeomPMF ρ (Real.exp_pos (-γ))` equals
`oneParamGuessingAdv ρ M γ`. -/
theorem guessingAdvantage_genGeomPMF_exp_eq [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    guessingAdvantage ρ ν (fun _ ↦ genGeomPMF (M := M) ρ (Real.exp_pos (-γ))) =
      oneParamGuessingAdv ρ M γ := by
  have hle : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [guessingAdvantage_const, guessingEntropy_genGeomPMF_eq hρ (Real.exp_pos (-γ)) hle,
    oneParamGuessingAdv_def, ← div_eq_mul_inv]
  simp_rw [exp_neg_mul_eq_rpow]

/-- For `ρ ≥ 0` and `γ ≥ 0`, `infoAdvantage 1` of `genGeomPMF ρ (Real.exp_pos (-γ))` equals
`oneParamInfoAdv ρ M γ`. -/
theorem infoAdvantage_genGeomPMF_exp_eq [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    infoAdvantage 1 ν (fun _ ↦ genGeomPMF (M := M) ρ (Real.exp_pos (-γ))) =
      oneParamInfoAdv ρ M γ := by
  have hle : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [infoAdvantage_const, renyiEntropy_one,
    shannonEntropy_genGeomPMF_eq hρ (Real.exp_pos (-γ)) hle,
    oneParamInfoAdv_def, Real.log_exp, neg_mul, sub_neg_eq_add]
  simp_rw [exp_neg_mul_eq_rpow]

private lemma tendsto_finset_sum_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_subRenyiTerm (ρ γ : ℝ) (i : Fin M) :
    ContinuousAt (fun t : ℝ ↦ subRenyiTerm (M := M) ρ t i) γ := by
  simp_rw [subRenyiTerm_def]
  exact ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousAt

private lemma continuousAt_superRenyiTerm (ρ γ : ℝ) (i : Fin M) :
    ContinuousAt (fun t : ℝ ↦ superRenyiTerm (M := M) ρ t i) γ := by
  simp_rw [superRenyiTerm_def]
  exact
    ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const).continuousAt

private lemma continuousOn_subParamInfoAdv [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ContinuousOn (subParamInfoAdv α ρ M) (Set.Ici 0) := fun γ (hγ : 0 ≤ γ) ↦ by
  have hq : ∀ q : ℝ, ContinuousAt (fun t ↦ ∑ i : Fin M, subRenyiTerm ρ t i ^ q) γ := fun _ ↦
    tendsto_finset_sum_real Finset.univ fun i _ ↦
      (continuousAt_subRenyiTerm ρ γ i).rpow_const (Or.inl (subRenyiTerm_pos hρ hγ i).ne')
  have hD : ContinuousAt (subRenyiDenom M α ρ) γ :=
    (hq _).congr (Eventually.of_forall fun t ↦ (subRenyiDenom_def M α ρ t).symm)
  have hN : ContinuousAt (subRenyiNum M α ρ) γ :=
    (hq _).congr (Eventually.of_forall fun t ↦ (subRenyiNum_def M α ρ t).symm)
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuousAt_const.sub (((hD.log (subRenyiDenom_pos α hρ hγ).ne').const_mul _).add
    ((hN.log (subRenyiNum_pos α hρ hγ).ne').const_mul _))).congr
    (Eventually.of_forall fun t ↦ (subParamInfoAdv_def α ρ M t).symm)

private lemma continuousOn_superParamInfoAdv [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ) :
    ContinuousOn (superParamInfoAdv α ρ M) (Set.Iio 1) := fun γ (hγ : γ < 1) ↦ by
  have hq : ∀ {q : ℝ}, 0 ≤ q →
      ContinuousAt (fun t ↦ ∑ i : Fin M, superRenyiTerm ρ t i ^ q) γ := fun hq0 ↦
    tendsto_finset_sum_real Finset.univ fun i _ ↦
      (continuousAt_superRenyiTerm ρ γ i).rpow_const (Or.inr hq0)
  have hD : ContinuousAt (superRenyiDenom M α ρ) γ :=
    (hq (holderConj_sub_one_pos_of_one_lt hα).le).congr
      (Eventually.of_forall fun t ↦ (superRenyiDenom_def M α ρ t).symm)
  have hN : ContinuousAt (superRenyiNum M α ρ) γ :=
    (hq (holderConj_pos_of_one_lt hα).le).congr
      (Eventually.of_forall fun t ↦ (superRenyiNum_def M α ρ t).symm)
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuousAt_const.sub (((hD.log (superRenyiDenom_pos α ρ hγ).ne').const_mul _).add
    ((hN.log (superRenyiNum_pos α ρ hγ).ne').const_mul _))).congr
    (Eventually.of_forall fun t ↦ (superParamInfoAdv_def α ρ M t).symm)

private lemma expSum_pos [NeZero M] (r : Fin M → ℝ) (γ : ℝ) :
    0 < ∑ i : Fin M, Real.exp (-γ * r i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

private lemma continuous_oneParamInfoAdv [NeZero M] (ρ : ℝ) : Continuous (oneParamInfoAdv ρ M) := by
  rw [show oneParamInfoAdv ρ M = fun γ ↦ Real.log M -
      (Real.log (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ)) +
        γ * ((∑ i : Fin M, rankVal i ^ ρ * Real.exp (-γ * rankVal i ^ ρ)) /
          (∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ))))
    from funext (oneParamInfoAdv_def ρ M)]
  have hE : Continuous fun γ ↦ ∑ i : Fin M, Real.exp (-γ * rankVal i ^ ρ) :=
    continuous_iff_continuousAt.mpr fun γ ↦ tendsto_finset_sum_real Finset.univ fun i _ ↦
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousAt
  have hS : Continuous fun γ ↦ ∑ i : Fin M, rankVal i ^ ρ * Real.exp (-γ * rankVal i ^ ρ) :=
    continuous_iff_continuousAt.mpr fun γ ↦ tendsto_finset_sum_real Finset.univ fun i _ ↦
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.neg.mul continuous_const))).continuousAt
  exact continuous_const.sub
    ((hE.log fun γ ↦ (expSum_pos (fun i ↦ rankVal i ^ ρ) γ).ne').add
      (continuous_id.mul (hS.div hE fun γ ↦ (expSum_pos (fun i ↦ rankVal i ^ ρ) γ).ne')))

end ParametricAdvantageCurves

/-! ### Derivatives, Big-O Taylor Expansions, and Small-Leakage Limits -/

section TaylorAndLimits

variable {M : ℕ}

private lemma mvt_isBigO_of_deriv_bound {h h' : ℝ → ℝ} {k : ℕ} (hh0 : h 0 = 0)
    (hderiv : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt h (h' x) x)
    (hbound : h' =O[𝓝 (0 : ℝ)] fun x ↦ x ^ k) :
    h =O[𝓝 (0 : ℝ)] fun x ↦ x ^ (k + 1) := by
  obtain ⟨C, hC_ev⟩ := hbound.bound
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hderiv.and hC_ev)
  have hC0 : 0 ≤ C := by
    have h1 := (hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)).2
    simp only [Real.norm_eq_abs, abs_pow] at h1
    nlinarith [abs_nonneg (h' (r / 2)), pow_pos (abs_pos.mpr (half_pos hr).ne') k]
  refine Asymptotics.IsBigO.of_bound C (Metric.mem_nhds_iff.mpr ⟨r, hr, fun {γ} hγ ↦ ?_⟩)
  have hγ_ball : ∀ t ∈ Set.uIcc (0 : ℝ) γ, t ∈ Metric.ball (0 : ℝ) r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hγ ⊢
    rcases Set.mem_uIcc.mp ht with h | h
    · exact (abs_le.mpr ⟨by linarith [h.1, abs_nonneg γ], h.2.trans (le_abs_self γ)⟩).trans_lt hγ
    · exact (abs_le.mpr
        ⟨by linarith [h.1, neg_abs_le γ], by linarith [h.2, abs_nonneg γ]⟩).trans_lt hγ
  have hmul_c : ∀ c : ℝ, |c| ≤ |γ| → c ∈ Metric.ball (0 : ℝ) r →
      ‖h' c * γ‖ ≤ C * ‖γ ^ (k + 1)‖ := fun c hc hc_mem ↦ by
    have hcb := (hball hc_mem).2
    simp only [Real.norm_eq_abs, abs_pow] at hcb ⊢
    rw [abs_mul, pow_succ]
    calc |h' c| * |γ| ≤ (C * |c| ^ k) * |γ| := mul_le_mul_of_nonneg_right hcb (abs_nonneg γ)
      _ ≤ (C * |γ| ^ k) * |γ| := by gcongr
      _ = C * (|γ| ^ k * |γ|) := by ring
  have hd_on : ∀ t ∈ Set.uIcc (0 : ℝ) γ, HasDerivAt h (h' t) t :=
    fun t ht ↦ (hball (hγ_ball t ht)).1
  change ‖h γ‖ ≤ C * ‖γ ^ (k + 1)‖
  rcases lt_trichotomy γ 0 with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hlt
      (fun x hx ↦ (hd_on x (Set.mem_uIcc.mpr (Or.inr hx))).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd_on x (Set.mem_uIcc.mpr (Or.inr (Set.Ioo_subset_Icc_self hx))))
    have hdiff : h γ = h' c * γ := by
      rw [hh0, zero_sub, zero_sub] at hslope; have hne : γ ≠ 0 := hlt.ne
      field_simp at hslope ⊢; linarith
    rw [hdiff]
    exact hmul_c c (abs_le.mpr ⟨by linarith [hc.1, neg_abs_le γ], hc.2.le.trans (abs_nonneg γ)⟩)
      (hγ_ball c (Set.mem_uIcc.mpr (Or.inr (Set.Ioo_subset_Icc_self hc))))
  · simp [hh0, zero_pow (by omega : k + 1 ≠ 0)]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hgt
      (fun x hx ↦ (hd_on x (Set.mem_uIcc.mpr (Or.inl hx))).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd_on x (Set.mem_uIcc.mpr (Or.inl (Set.Ioo_subset_Icc_self hx))))
    have hdiff : h γ = h' c * γ := by
      rw [hh0, sub_zero, sub_zero] at hslope; have hne : γ ≠ 0 := hgt.ne'
      field_simp at hslope ⊢; linarith
    rw [hdiff]
    exact hmul_c c (abs_le.mpr ⟨by linarith [hc.1, abs_nonneg γ], hc.2.le.trans (le_abs_self γ)⟩)
      (hγ_ball c (Set.mem_uIcc.mpr (Or.inl (Set.Ioo_subset_Icc_self hc))))

private lemma isBigO_sq_of_hasDerivAt {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (f' x) x) (hf' : DifferentiableAt ℝ f' 0) :
    (fun γ : ℝ ↦ f γ - f' 0 * γ) =O[𝓝 (0 : ℝ)] fun γ ↦ γ ^ 2 := by
  have hderiv' : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ f t - f' 0 * t) (f' x - f' 0) x :=
    hderiv.mono fun x hx ↦ hx.fun_sub (by simpa using (hasDerivAt_id x).const_mul (f' 0))
  have hbd : (fun x : ℝ ↦ f' x - f' 0) =O[𝓝 0] fun x ↦ x ^ 1 := by
    simpa using hf'.hasDerivAt.isBigO_sub
  simpa using mvt_isBigO_of_deriv_bound (by simp [hf0]) hderiv' hbd

private lemma isBigO_cube_of_hasDerivAt {g g' g'' : ℝ → ℝ} (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hd1 : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt g (g' x) x)
    (hd2 : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt g' (g'' x) x)
    (hg'' : DifferentiableAt ℝ g'' 0) :
    (fun γ : ℝ ↦ g γ - (g'' 0 / 2) * γ ^ 2) =O[𝓝 (0 : ℝ)] fun γ ↦ γ ^ 3 := by
  have hh'_big : (fun x ↦ g' x - g'' 0 * x) =O[𝓝 0] fun x ↦ x ^ 2 := by
    simpa [hg'0] using isBigO_sq_of_hasDerivAt hg'0 hd2 hg''
  have hhd1 : ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (fun t ↦ g t - (g'' 0 / 2) * t ^ 2) (g' x - g'' 0 * x) x :=
    hd1.mono fun x hx ↦ hx.fun_sub
      (by convert (hasDerivAt_pow 2 x).const_mul (g'' 0 / 2) using 1; ring)
  simpa using mvt_isBigO_of_deriv_bound (by simp [hg0]) hhd1 hh'_big

private lemma tendsto_div_sq_of_isBigO_cube {g : ℝ → ℝ} {a : ℝ}
    (hbig : (fun γ : ℝ ↦ g γ - a * γ ^ 2) =O[𝓝 (0 : ℝ)] fun γ ↦ γ ^ 3) :
    Tendsto (fun γ : ℝ ↦ g γ / γ ^ 2) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨C, hC_ev⟩ := hbig.bound
  have hlim : Tendsto (fun γ : ℝ ↦ C * |γ|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun γ : ℝ ↦ C * |γ|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (continuous_abs.tendsto 0)
    exact h0.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun γ : ℝ ↦ g γ / γ ^ 2 - a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hC_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with γ hγ
      (hγ0 : 0 < γ)
    simp only [Real.norm_eq_abs, abs_pow] at hγ ⊢
    have hsq : 0 < |γ| ^ 2 := sq_pos_of_ne_zero (abs_pos.mpr hγ0.ne').ne'
    calc |g γ / γ ^ 2 - a| = |g γ - a * γ ^ 2| / |γ| ^ 2 := by
          rw [show g γ / γ ^ 2 - a = (g γ - a * γ ^ 2) / γ ^ 2 by field_simp [hγ0.ne'],
            abs_div, abs_pow]
      _ ≤ (C * |γ| ^ 3) / |γ| ^ 2 := div_le_div_of_nonneg_right hγ hsq.le
      _ = C * |γ| := by field_simp [abs_pos.mpr hγ0.ne']
  simpa using hdiff.add_const a

private lemma tendsto_div_sqrt_of_limits {fG fI : ℝ → ℝ} {c₁ c₂ : ℝ}
    (_hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hG : Tendsto (fun γ : ℝ ↦ fG γ / γ) (𝓝[>] 0) (𝓝 c₁))
    (hI : Tendsto (fun γ : ℝ ↦ fI γ / γ ^ 2) (𝓝[>] 0) (𝓝 c₂)) :
    (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < fI γ) ∧
      Tendsto (fun γ : ℝ ↦ fG γ / Real.sqrt (fI γ / Real.log (Real.exp 1))) (𝓝[>] 0)
        (𝓝 (c₁ / Real.sqrt c₂)) := by
  have hI_pos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < fI γ := by
    filter_upwards [hI.eventually (lt_mem_nhds hc₂), self_mem_nhdsWithin] with γ hγ (hγ0 : 0 < γ)
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hγ0.ne')).mp hγ
  have hsqrt : Tendsto (fun γ : ℝ ↦ Real.sqrt (fI γ / γ ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt c₂)) :=
    (Real.continuous_sqrt.tendsto c₂).comp hI
  refine ⟨hI_pos, (hG.div hsqrt (Real.sqrt_pos.mpr hc₂).ne').congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with γ (hγ0 : 0 < γ)
  rw [Pi.div_apply, Real.log_exp, div_one, Real.sqrt_div' _ (sq_nonneg γ), Real.sqrt_sq hγ0.le]
  have hne : γ ≠ 0 := hγ0.ne'
  field_simp

private lemma rankVal_rpow_sum_sq (ρ : ℝ) :
    (M : ℝ)⁻¹ * ∑ i : Fin M, (rankVal i ^ ρ) ^ 2 -
        ((M : ℝ)⁻¹ * ∑ i : Fin M, rankVal i ^ ρ) ^ 2 =
      uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2 := by
  rw [uniformGuessingEntropy_def, uniformGuessingEntropy_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_two (rankVal i ^ ρ), ← Real.rpow_mul (rankVal_pos i).le, mul_comm]

private lemma affSum_hasDerivAt (c a : Fin M → ℝ) (q γ : ℝ)
    (hpos : ∀ i : Fin M, 0 < 1 + γ * a i) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin M, c i * (1 + t * a i) ^ q)
      (q * ∑ i : Fin M, c i * a i * (1 + γ * a i) ^ (q - 1)) γ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt (fun t : ℝ ↦ c i * (1 + t * a i) ^ q)
        (q * (c i * a i * (1 + γ * a i) ^ (q - 1))) γ := fun i _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * a i) (a i) γ := by
      simpa only [one_mul] using ((hasDerivAt_id' γ).mul_const (a i)).const_add 1
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t * a i) ^ q)
        (a i * q * (1 + γ * a i) ^ (q - 1)) γ :=
      hlin.rpow_const (Or.inl (hpos i).ne')
    convert hrpow.const_mul (c i) using 1; ring
  convert HasDerivAt.fun_sum hterm using 1
  rw [Finset.mul_sum]

private lemma eventually_aff_pos (a : Fin M → ℝ) :
    ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ i : Fin M, 0 < 1 + γ * a i := by
  let R : ℝ := ∑ i : Fin M, |a i| + 1
  have hR : 0 < R :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) zero_lt_one
  refine Metric.mem_nhds_iff.mpr ⟨R⁻¹, inv_pos.mpr hR, fun {γ} hγ i ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hγ
  have hle : |a i| ≤ R :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)).trans (by linarith)
  have hmul : |γ * a i| < 1 := by
    calc |γ * a i| = |γ| * |a i| := abs_mul γ (a i)
      _ ≤ |γ| * R := mul_le_mul_of_nonneg_left hle (abs_nonneg γ)
      _ < R⁻¹ * R := mul_lt_mul_of_pos_right hγ hR
      _ = 1 := inv_mul_cancel₀ hR.ne'
  linarith [neg_abs_le (γ * a i)]

private lemma affGuess_taylor [NeZero M] (r a : Fin M → ℝ) (p c d : ℝ)
    (hcd : ∀ i : Fin M, a i = c * r i + d) :
    let g : ℝ → ℝ := fun γ ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, r i -
      (∑ i : Fin M, r i * (1 + γ * a i) ^ p) / (∑ i : Fin M, (1 + γ * a i) ^ p)
    let V : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, r i ^ 2 - ((M : ℝ)⁻¹ * ∑ i : Fin M, r i) ^ 2
    HasDerivAt g (-p * c * V) 0 ∧ (fun γ ↦ g γ - (-p * c * V) * γ) =O[𝓝 0] (fun γ ↦ γ ^ 2) := by
  let D : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, (1 + γ * a i) ^ p
  let S : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, r i * (1 + γ * a i) ^ p
  let D1 : ℝ → ℝ := fun γ ↦ p * ∑ i : Fin M, a i * (1 + γ * a i) ^ (p - 1)
  let S1 : ℝ → ℝ := fun γ ↦ p * ∑ i : Fin M, r i * a i * (1 + γ * a i) ^ (p - 1)
  let g : ℝ → ℝ := fun γ ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, r i - S γ / D γ
  let g1 : ℝ → ℝ := fun γ ↦ -(S1 γ * D γ - S γ * D1 γ) / D γ ^ 2
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hD0 : D 0 = M := by simp [D]
  have hS0 : S 0 = ∑ i : Fin M, r i := by simp [S]
  have hD10 : D1 0 = p * ∑ i : Fin M, a i := by simp [D1]
  have hS10 : S1 0 = p * ∑ i : Fin M, r i * a i := by simp [S1]
  have hg0 : g 0 = 0 := by simp only [g, hS0, hD0, div_eq_inv_mul, sub_self]
  have hV_eq : g1 0 = -p * c * ((M : ℝ)⁻¹ * ∑ i : Fin M, r i ^ 2 -
      ((M : ℝ)⁻¹ * ∑ i : Fin M, r i) ^ 2) := by
    have hsum_ra : ∑ i : Fin M, r i * a i = c * ∑ i : Fin M, r i ^ 2 + d * ∑ i : Fin M, r i := by
      simp_rw [hcd, show ∀ i, r i * (c * r i + d) = c * r i ^ 2 + d * r i from fun _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_a : ∑ i : Fin M, a i = c * ∑ i : Fin M, r i + d * M := by
      simp_rw [hcd, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    simp only [g1, hS10, hD0, hS0, hD10, hsum_ra, hsum_a]; field_simp; ring
  have hderiv_ev : ∀ᶠ γ in 𝓝 (0 : ℝ), HasDerivAt g (g1 γ) γ := by
    filter_upwards [eventually_aff_pos a] with γ hγ
    have hD_pos : 0 < D γ :=
      Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hγ i) _) ⟨0, Finset.mem_univ 0⟩
    have hD_d : HasDerivAt D (D1 γ) γ := by
      simpa [D, D1] using affSum_hasDerivAt (fun _ ↦ 1) a p γ hγ
    have hS_d : HasDerivAt S (S1 γ) γ := by
      simpa [S, S1] using affSum_hasDerivAt r a p γ hγ
    convert (hasDerivAt_const γ ((M : ℝ)⁻¹ * ∑ i : Fin M, r i)).fun_sub
      (hS_d.fun_div hD_d hD_pos.ne') using 1
    simp only [g1]; ring
  have hg1_diff : DifferentiableAt ℝ g1 0 := by
    have h0pos : ∀ i : Fin M, 0 < 1 + (0 : ℝ) * a i := fun _ ↦ by norm_num
    have hD_d : DifferentiableAt ℝ D 0 := by
      simpa [D] using (affSum_hasDerivAt (fun _ ↦ 1) a p 0 h0pos).differentiableAt
    have hS_d : DifferentiableAt ℝ S 0 := by
      simpa [S] using (affSum_hasDerivAt r a p 0 h0pos).differentiableAt
    have hD1_d : DifferentiableAt ℝ D1 0 := by
      simpa [D1] using ((affSum_hasDerivAt a a (p - 1) 0 h0pos).const_mul p).differentiableAt
    have hS1_d : DifferentiableAt ℝ S1 0 := by
      simpa [S1] using
        ((affSum_hasDerivAt (fun i ↦ r i * a i) a (p - 1) 0 h0pos).const_mul p).differentiableAt
    exact ((hS1_d.fun_mul hD_d).fun_sub (hS_d.fun_mul hD1_d)).fun_neg.fun_div (hD_d.fun_pow 2)
      (by rw [hD0]; exact pow_ne_zero 2 hM)
  exact ⟨by rw [← hV_eq]; exact hderiv_ev.self_of_nhds,
    by rw [← hV_eq]; exact isBigO_sq_of_hasDerivAt hg0 hderiv_ev hg1_diff⟩

private lemma affInfo_taylor [NeZero M] (r a : Fin M → ℝ) (p c d : ℝ)
    (hcd : ∀ i : Fin M, a i = c * r i + d) :
    let h : ℝ → ℝ := fun γ ↦ Real.log M - ((p + 1) * Real.log (∑ i : Fin M, (1 + γ * a i) ^ p) -
      p * Real.log (∑ i : Fin M, (1 + γ * a i) ^ (p + 1)))
    let V : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, r i ^ 2 - ((M : ℝ)⁻¹ * ∑ i : Fin M, r i) ^ 2
    HasDerivAt h 0 0 ∧
      HasDerivAt (deriv h) (p * (p + 1) * c ^ 2 * V) 0 ∧
      (fun γ ↦ h γ - (p * (p + 1) * c ^ 2 * V / 2) * γ ^ 2) =O[𝓝 0] (fun γ ↦ γ ^ 3) := by
  let D : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, (1 + γ * a i) ^ p
  let N : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, (1 + γ * a i) ^ (p + 1)
  let D1 : ℝ → ℝ := fun γ ↦ p * ∑ i : Fin M, a i * (1 + γ * a i) ^ (p - 1)
  let N1 : ℝ → ℝ := fun γ ↦ (p + 1) * ∑ i : Fin M, a i * (1 + γ * a i) ^ p
  let D2 : ℝ → ℝ := fun γ ↦ p * (p - 1) * ∑ i : Fin M, a i ^ 2 * (1 + γ * a i) ^ (p - 2)
  let N2 : ℝ → ℝ := fun γ ↦ (p + 1) * p * ∑ i : Fin M, a i ^ 2 * (1 + γ * a i) ^ (p - 1)
  let h : ℝ → ℝ := fun γ ↦ Real.log M - ((p + 1) * Real.log (D γ) - p * Real.log (N γ))
  let h1 : ℝ → ℝ := fun γ ↦ -((p + 1) * (D1 γ / D γ) - p * (N1 γ / N γ))
  let h2 : ℝ → ℝ := fun γ ↦
    -((p + 1) * ((D2 γ * D γ - D1 γ ^ 2) / D γ ^ 2) -
      p * ((N2 γ * N γ - N1 γ ^ 2) / N γ ^ 2))
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hD0 : D 0 = M := by simp [D]
  have hN0 : N 0 = M := by simp [N]
  have hD10 : D1 0 = p * ∑ i : Fin M, a i := by simp [D1]
  have hN10 : N1 0 = (p + 1) * ∑ i : Fin M, a i := by simp [N1]
  have hD20 : D2 0 = p * (p - 1) * ∑ i : Fin M, a i ^ 2 := by simp [D2]
  have hN20 : N2 0 = (p + 1) * p * ∑ i : Fin M, a i ^ 2 := by simp [N2]
  have hh0 : h 0 = 0 := by simp [h, hD0, hN0]; ring
  have hh10 : h1 0 = 0 := by simp only [h1, hD10, hD0, hN10, hN0]; field_simp; ring
  have hh20 : h2 0 = p * (p + 1) * c ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, r i ^ 2 -
      ((M : ℝ)⁻¹ * ∑ i : Fin M, r i) ^ 2) := by
    have hvar_a : (M : ℝ)⁻¹ * ∑ i : Fin M, a i ^ 2 - ((M : ℝ)⁻¹ * ∑ i : Fin M, a i) ^ 2 =
        c ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, r i ^ 2 - ((M : ℝ)⁻¹ * ∑ i : Fin M, r i) ^ 2) := by
      have hsq : ∑ i : Fin M, a i ^ 2 =
          c ^ 2 * ∑ i : Fin M, r i ^ 2 + 2 * c * d * ∑ i : Fin M, r i + d ^ 2 * M := by
        simp_rw [hcd, show ∀ i, (c * r i + d) ^ 2 = c ^ 2 * r i ^ 2 + 2 * c * d * r i + d ^ 2
            from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hlin_a : ∑ i : Fin M, a i = c * ∑ i : Fin M, r i + d * M := by
        simp_rw [hcd, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hsq, hlin_a]; field_simp; ring
    have hh2_a : h2 0 = p * (p + 1) * ((M : ℝ)⁻¹ * ∑ i : Fin M, a i ^ 2 -
        ((M : ℝ)⁻¹ * ∑ i : Fin M, a i) ^ 2) := by
      simp only [h2, hD20, hD0, hD10, hN20, hN0, hN10]; field_simp; ring
    rw [hh2_a, hvar_a]; ring
  have hpos_DN : ∀ γ, (∀ i : Fin M, 0 < 1 + γ * a i) → 0 < D γ ∧ 0 < N γ := fun _ h ↦
    ⟨Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (h i) _) ⟨0, Finset.mem_univ 0⟩,
     Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (h i) _) ⟨0, Finset.mem_univ 0⟩⟩
  have hd_DN : ∀ γ, (∀ i : Fin M, 0 < 1 + γ * a i) →
      HasDerivAt D (D1 γ) γ ∧ HasDerivAt N (N1 γ) γ := fun γ h ↦
    ⟨by simpa [D, D1] using affSum_hasDerivAt (fun _ ↦ 1) a p γ h,
     by simpa [N, N1] using affSum_hasDerivAt (fun _ ↦ 1) a (p + 1) γ h⟩
  have hd_D1N1 : ∀ γ, (∀ i : Fin M, 0 < 1 + γ * a i) →
      HasDerivAt D1 (D2 γ) γ ∧ HasDerivAt N1 (N2 γ) γ := fun γ h ↦
    ⟨by convert (affSum_hasDerivAt a a (p - 1) γ h).const_mul p using 1
        simp only [D2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf,
     by convert (affSum_hasDerivAt a a p γ h).const_mul (p + 1) using 1
        simp only [N2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf⟩
  have hd1_ev : ∀ᶠ γ in 𝓝 (0 : ℝ), HasDerivAt h (h1 γ) γ := by
    filter_upwards [eventually_aff_pos a] with γ hγ
    obtain ⟨hD_pos, hN_pos⟩ := hpos_DN γ hγ
    obtain ⟨hD_d, hN_d⟩ := hd_DN γ hγ
    convert (hasDerivAt_const γ (Real.log M)).fun_sub
      (((hD_d.log hD_pos.ne').const_mul (p + 1)).fun_sub
        ((hN_d.log hN_pos.ne').const_mul p)) using 1
    simp only [h1, zero_sub]
  have hd2_ev : ∀ᶠ γ in 𝓝 (0 : ℝ), HasDerivAt h1 (h2 γ) γ := by
    filter_upwards [eventually_aff_pos a] with γ hγ
    obtain ⟨hD_pos, hN_pos⟩ := hpos_DN γ hγ
    obtain ⟨hD_d, hN_d⟩ := hd_DN γ hγ
    obtain ⟨hD1_d, hN1_d⟩ := hd_D1N1 γ hγ
    convert (((hD1_d.fun_div hD_d hD_pos.ne').const_mul (p + 1)).fun_sub
      ((hN1_d.fun_div hN_d hN_pos.ne').const_mul p)).fun_neg using 1
    simp only [h2, pow_two]
  have hh2_diff : DifferentiableAt ℝ h2 0 := by
    have h0pos : ∀ i : Fin M, 0 < 1 + (0 : ℝ) * a i := fun _ ↦ by norm_num
    obtain ⟨hD_d0, hN_d0⟩ := hd_DN 0 h0pos
    obtain ⟨hD1_d0, hN1_d0⟩ := hd_D1N1 0 h0pos
    have hD2_d : DifferentiableAt ℝ D2 0 := by
      simpa [D2] using
        ((affSum_hasDerivAt (fun i ↦ a i ^ 2) a (p - 2) 0 h0pos).const_mul
          (p * (p - 1))).differentiableAt
    have hN2_d : DifferentiableAt ℝ N2 0 := by
      simpa [N2] using
        ((affSum_hasDerivAt (fun i ↦ a i ^ 2) a (p - 1) 0 h0pos).const_mul
          ((p + 1) * p)).differentiableAt
    have hT1 := (((hD2_d.fun_mul hD_d0.differentiableAt).fun_sub
      (hD1_d0.differentiableAt.fun_pow 2)).fun_div (hD_d0.differentiableAt.fun_pow 2)
      (by rw [hD0]; exact pow_ne_zero 2 hM)).const_mul (p + 1)
    have hT2 := (((hN2_d.fun_mul hN_d0.differentiableAt).fun_sub
      (hN1_d0.differentiableAt.fun_pow 2)).fun_div (hN_d0.differentiableAt.fun_pow 2)
      (by rw [hN0]; exact pow_ne_zero 2 hM)).const_mul p
    exact (hT1.fun_sub hT2).fun_neg
  refine ⟨?_, ?_, ?_⟩
  · convert hd1_ev.self_of_nhds using 0; rw [hh10]
  · convert hd2_ev.self_of_nhds.congr_of_eventuallyEq (hd1_ev.mono fun _ hx ↦ hx.deriv)
      using 1
    exact hh20.symm
  · rw [← hh20]; exact isBigO_cube_of_hasDerivAt hh0 hh10 hd1_ev hd2_ev hh2_diff

private lemma subParamGuessingAdv_eq_aff (α ρ : ℝ) (M : ℕ) :
    subParamGuessingAdv α ρ M = fun γ ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, rankVal i ^ ρ -
        (∑ i : Fin M, rankVal i ^ ρ * (1 + γ * (rankVal i ^ ρ - 1)) ^ (holderConj α - 1)) /
          (∑ i : Fin M, (1 + γ * (rankVal i ^ ρ - 1)) ^ (holderConj α - 1)) := by
  ext γ
  rw [subParamGuessingAdv_def, uniformGuessingEntropy_def, subRenyiDenom_def]
  simp_rw [subRenyiTerm_apply, show ∀ r : ℝ, 1 - γ + γ * r = 1 + γ * (r - 1) from fun _ ↦ by ring]

private lemma subParamInfoAdv_eq_aff (α ρ : ℝ) (M : ℕ) :
    subParamInfoAdv α ρ M = fun γ ↦
      Real.log M - ((holderConj α - 1 + 1) *
        Real.log (∑ i : Fin M, (1 + γ * (rankVal i ^ ρ - 1)) ^ (holderConj α - 1)) -
        (holderConj α - 1) *
        Real.log (∑ i : Fin M, (1 + γ * (rankVal i ^ ρ - 1)) ^ (holderConj α - 1 + 1))) := by
  ext γ
  rw [subParamInfoAdv_def, subRenyiDenom_def, subRenyiNum_def]
  simp_rw [subRenyiTerm_apply, show ∀ r : ℝ, 1 - γ + γ * r = 1 + γ * (r - 1) from fun _ ↦ by ring]
  ring_nf

private lemma superParamGuessingAdv_eventually_eq_aff (α ρ : ℝ) (M : ℕ) :
    superParamGuessingAdv α ρ M =ᶠ[𝓝 (0 : ℝ)] fun γ ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, rankVal i ^ ρ -
        (∑ i : Fin M, rankVal i ^ ρ * (1 + γ * (-rankVal i ^ ρ)) ^ (holderConj α - 1)) /
          (∑ i : Fin M, (1 + γ * (-rankVal i ^ ρ)) ^ (holderConj α - 1)) := by
  filter_upwards [eventually_aff_pos (fun i : Fin M ↦ -rankVal i ^ ρ)] with γ hγ
  rw [superParamGuessingAdv_def, uniformGuessingEntropy_def, superRenyiDenom_def]
  have hterm : ∀ i : Fin M, superRenyiTerm ρ γ i = 1 + γ * (-rankVal i ^ ρ) := fun i ↦ by
    rw [superRenyiTerm_apply, max_eq_left (by linarith [hγ i])]; ring
  simp_rw [hterm]

private lemma superParamInfoAdv_eventually_eq_aff (α ρ : ℝ) (M : ℕ) :
    superParamInfoAdv α ρ M =ᶠ[𝓝 (0 : ℝ)] fun γ ↦
      Real.log M - ((holderConj α - 1 + 1) *
        Real.log (∑ i : Fin M, (1 + γ * (-rankVal i ^ ρ)) ^ (holderConj α - 1)) -
        (holderConj α - 1) *
        Real.log (∑ i : Fin M, (1 + γ * (-rankVal i ^ ρ)) ^ (holderConj α - 1 + 1))) := by
  filter_upwards [eventually_aff_pos (fun i : Fin M ↦ -rankVal i ^ ρ)] with γ hγ
  rw [superParamInfoAdv_def, superRenyiDenom_def, superRenyiNum_def]
  have hterm : ∀ i : Fin M, superRenyiTerm ρ γ i = 1 + γ * (-rankVal i ^ ρ) := fun i ↦ by
    rw [superRenyiTerm_apply, max_eq_left (by linarith [hγ i])]; ring
  simp_rw [hterm]
  ring_nf

private lemma abs_one_sub_holderConj_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    |1 - holderConj α| = 1 - holderConj α :=
  abs_of_pos (sub_pos.mpr (lt_trans (holderConj_neg_of_lt_one hα0 hα1) zero_lt_one))

private lemma abs_one_sub_holderConj_of_one_lt {α : ℝ} (hα : 1 < α) :
    |1 - holderConj α| = holderConj α - 1 := by
  rw [abs_sub_comm]; exact abs_of_pos (holderConj_sub_one_pos_of_one_lt hα)

private lemma abs_holderConj_mul_one_sub {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) :
    |holderConj α * (1 - holderConj α)| = holderConj α * (holderConj α - 1) := by
  have hpos : 0 < holderConj α * (holderConj α - 1) := by
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact mul_pos_of_neg_of_neg (holderConj_neg_of_lt_one hα hlt)
        (holderConj_sub_one_neg_of_lt_one hlt)
    · exact mul_pos (holderConj_pos_of_one_lt hgt) (holderConj_sub_one_pos_of_one_lt hgt)
  rw [show holderConj α * (1 - holderConj α) = -(holderConj α * (holderConj α - 1)) by ring,
    abs_neg, abs_of_pos hpos]

/-- First-order derivative of `subParamGuessingAdv α ρ M` at `γ = 0` (`0 < α < 1`). -/
theorem hasDerivAt_subParamGuessingAdv_zero [NeZero M] {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (ρ : ℝ) :
    HasDerivAt (subParamGuessingAdv α ρ M)
      ((1 - holderConj α) * (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2))
      0 := by
  have h := (affGuess_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ rankVal i ^ ρ - 1)
    (holderConj α - 1) 1 (-1) fun _ ↦ by ring).1
  rw [subParamGuessingAdv_eq_aff]
  convert h using 1
  rw [← rankVal_rpow_sum_sq]; ring

/-- First-order derivative of `superParamGuessingAdv α ρ M` at `γ = 0` (`1 < α`). -/
theorem hasDerivAt_superParamGuessingAdv_zero [NeZero M] {α : ℝ} (_hα : 1 < α) (ρ : ℝ) :
    HasDerivAt (superParamGuessingAdv α ρ M)
      ((holderConj α - 1) * (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2))
      0 := by
  have h := (affGuess_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ -rankVal i ^ ρ)
    (holderConj α - 1) (-1) 0 fun _ ↦ by ring).1
  refine (h.congr_of_eventuallyEq (superParamGuessingAdv_eventually_eq_aff α ρ M)).congr_deriv ?_
  rw [← rankVal_rpow_sum_sq]; ring

/-- Vanishing first-order derivative of `subParamInfoAdv α ρ M` at `γ = 0` (`0 < α < 1`). -/
theorem hasDerivAt_subParamInfoAdv_zero [NeZero M] {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (ρ : ℝ) :
    HasDerivAt (subParamInfoAdv α ρ M) 0 0 := by
  rw [subParamInfoAdv_eq_aff]
  exact (affInfo_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ rankVal i ^ ρ - 1)
    (holderConj α - 1) 1 (-1) fun _ ↦ by ring).1

/-- Vanishing first-order derivative of `superParamInfoAdv α ρ M` at `γ = 0` (`1 < α`). -/
theorem hasDerivAt_superParamInfoAdv_zero [NeZero M] {α : ℝ} (_hα : 1 < α) (ρ : ℝ) :
    HasDerivAt (superParamInfoAdv α ρ M) 0 0 :=
  (affInfo_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ -rankVal i ^ ρ)
    (holderConj α - 1) (-1) 0 fun _ ↦ by ring).1.congr_of_eventuallyEq
    (superParamInfoAdv_eventually_eq_aff α ρ M)

/-- Second-order derivative of `subParamInfoAdv α ρ M` at `γ = 0` (`0 < α < 1`). -/
theorem hasDerivAt_deriv_subParamInfoAdv_zero [NeZero M] {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (ρ : ℝ) :
    HasDerivAt (deriv (subParamInfoAdv α ρ M))
      (holderConj α * (holderConj α - 1) *
        (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2))
      0 := by
  rw [subParamInfoAdv_eq_aff]
  have h := (affInfo_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ rankVal i ^ ρ - 1)
    (holderConj α - 1) 1 (-1) fun _ ↦ by ring).2.1
  convert h using 1
  rw [← rankVal_rpow_sum_sq]; ring

/-- Second-order derivative of `superParamInfoAdv α ρ M` at `γ = 0` (`1 < α`). -/
theorem hasDerivAt_deriv_superParamInfoAdv_zero [NeZero M] {α : ℝ} (_hα : 1 < α) (ρ : ℝ) :
    HasDerivAt (deriv (superParamInfoAdv α ρ M))
      (holderConj α * (holderConj α - 1) *
        (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2))
      0 := by
  have h := (affInfo_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ -rankVal i ^ ρ)
    (holderConj α - 1) (-1) 0 fun _ ↦ by ring).2.1
  have heq : deriv (superParamInfoAdv α ρ M) =ᶠ[𝓝 (0 : ℝ)] deriv (fun γ ↦
      Real.log M - ((holderConj α - 1 + 1) *
        Real.log (∑ i : Fin M, (1 + γ * (-rankVal i ^ ρ)) ^ (holderConj α - 1)) -
        (holderConj α - 1) *
        Real.log (∑ i : Fin M, (1 + γ * (-rankVal i ^ ρ)) ^ (holderConj α - 1 + 1)))) :=
    (superParamInfoAdv_eventually_eq_aff α ρ M).deriv
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← rankVal_rpow_sum_sq]; ring

/-- First-order Big-O Taylor bound (`eq. (18)`) for `subParamGuessingAdv` at `γ = 0`. -/
theorem subParamGuessingAdv_isBigO [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ρ : ℝ) :
    (fun γ : ℝ ↦ subParamGuessingAdv α ρ M γ -
        γ * |1 - holderConj α| *
          (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2)) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 2 := by
  have h := (affGuess_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ rankVal i ^ ρ - 1)
    (holderConj α - 1) 1 (-1) fun _ ↦ by ring).2
  rw [subParamGuessingAdv_eq_aff]
  refine h.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  rw [abs_one_sub_holderConj_of_lt_one hα0 hα1, ← rankVal_rpow_sum_sq]; ring

/-- Second-order Big-O Taylor bound (`eq. (18)`) for `subParamInfoAdv` at `γ = 0`. -/
theorem subParamInfoAdv_isBigO [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ρ : ℝ) :
    (fun γ : ℝ ↦ subParamInfoAdv α ρ M γ / Real.log (Real.exp 1) -
        (|holderConj α * (1 - holderConj α)| / 2) *
          (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2) * γ ^ 2) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 3 := by
  have h := (affInfo_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ rankVal i ^ ρ - 1)
    (holderConj α - 1) 1 (-1) fun _ ↦ by ring).2.2
  rw [subParamInfoAdv_eq_aff]
  refine h.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  rw [Real.log_exp, div_one, abs_holderConj_mul_one_sub hα0 hα1.ne, ← rankVal_rpow_sum_sq]; ring

/-- First-order Big-O Taylor bound (`eq. (18)`) for `superParamGuessingAdv` at `γ = 0`. -/
theorem superParamGuessingAdv_isBigO [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ) :
    (fun γ : ℝ ↦ superParamGuessingAdv α ρ M γ -
        γ * |1 - holderConj α| *
          (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2)) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 2 := by
  have h := (affGuess_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ -rankVal i ^ ρ)
    (holderConj α - 1) (-1) 0 fun _ ↦ by ring).2
  refine Asymptotics.IsBigO.congr' h ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [superParamGuessingAdv_eventually_eq_aff α ρ M] with γ hγ
  rw [hγ, abs_one_sub_holderConj_of_one_lt hα, ← rankVal_rpow_sum_sq]; ring

/-- Second-order Big-O Taylor bound (`eq. (18)`) for `superParamInfoAdv` at `γ = 0`. -/
theorem superParamInfoAdv_isBigO [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ) :
    (fun γ : ℝ ↦ superParamInfoAdv α ρ M γ / Real.log (Real.exp 1) -
        (|holderConj α * (1 - holderConj α)| / 2) *
          (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2) * γ ^ 2) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 3 := by
  have h := (affInfo_taylor (M := M) (fun i ↦ rankVal i ^ ρ) (fun i ↦ -rankVal i ^ ρ)
    (holderConj α - 1) (-1) 0 fun _ ↦ by ring).2.2
  refine Asymptotics.IsBigO.congr' h ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [superParamInfoAdv_eventually_eq_aff α ρ M] with γ hγ
  rw [hγ, Real.log_exp, div_one, abs_holderConj_mul_one_sub (zero_lt_one.trans hα) hα.ne',
    ← rankVal_rpow_sum_sq]; ring

private lemma expSum_hasDerivAt (c r : Fin M → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin M, c i * Real.exp (-t * r i))
      (-∑ i : Fin M, c i * r i * Real.exp (-γ * r i)) γ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt (fun t : ℝ ↦ c i * Real.exp (-t * r i))
        (-(c i * r i * Real.exp (-γ * r i))) γ := fun i _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * r i) (-r i) γ := by
      simpa only [neg_one_mul] using (hasDerivAt_id' γ).fun_neg.mul_const (r i)
    convert (hlin.exp).const_mul (c i) using 1; ring
  convert HasDerivAt.fun_sum hterm using 1
  rw [Finset.sum_neg_distrib]

private lemma oneParam_taylor_all [NeZero M] (ρ : ℝ) :
    let V : ℝ := uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2
    HasDerivAt (oneParamGuessingAdv ρ M) V 0 ∧
      (fun γ ↦ oneParamGuessingAdv ρ M γ - γ * V) =O[𝓝 0] (fun γ ↦ γ ^ 2) ∧
      HasDerivAt (oneParamInfoAdv ρ M) 0 0 ∧
      HasDerivAt (deriv (oneParamInfoAdv ρ M)) V 0 ∧
      (fun γ ↦ oneParamInfoAdv ρ M γ / Real.log (Real.exp 1) - (1 / 2) * V * γ ^ 2) =O[𝓝 0]
        (fun γ ↦ γ ^ 3) := by
  let r : Fin M → ℝ := fun i ↦ rankVal i ^ ρ
  let E : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, Real.exp (-γ * r i)
  let S : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, r i * Real.exp (-γ * r i)
  let S2 : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, r i ^ 2 * Real.exp (-γ * r i)
  let S3 : ℝ → ℝ := fun γ ↦ ∑ i : Fin M, r i ^ 3 * Real.exp (-γ * r i)
  let g1 : ℝ → ℝ := fun γ ↦ (S2 γ * E γ - S γ ^ 2) / E γ ^ 2
  let g2 : ℝ → ℝ := fun γ ↦
    (((-S3 γ * E γ + S2 γ * (-S γ)) - 2 * S γ * (-S2 γ)) * E γ ^ 2 -
      (S2 γ * E γ - S γ ^ 2) * (2 * E γ * (-S γ))) / E γ ^ 4
  have hE_d : ∀ γ, HasDerivAt E (-S γ) γ := fun γ ↦ by
    simpa [E, S] using expSum_hasDerivAt (fun _ ↦ 1) r γ
  have hS_d : ∀ γ, HasDerivAt S (-S2 γ) γ := fun γ ↦ by
    convert expSum_hasDerivAt r r γ using 1
    simp only [S2, sq, mul_assoc]
  have hS2_d : ∀ γ, HasDerivAt S2 (-S3 γ) γ := fun γ ↦ by
    convert expSum_hasDerivAt (fun i ↦ r i ^ 2) r γ using 1
    simp only [S3]; rw [neg_inj]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hg10 : g1 0 = uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2 := by
    simp only [g1, E, S, S2, neg_zero, zero_mul, Real.exp_zero, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← rankVal_rpow_sum_sq (M := M) ρ, r]
    have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    field_simp
  have hG_eq : oneParamGuessingAdv ρ M = fun γ ↦ uniformGuessingEntropy ρ M - S γ / E γ :=
    funext fun γ ↦ oneParamGuessingAdv_def ρ M γ
  have hG_deriv : ∀ γ, HasDerivAt (oneParamGuessingAdv ρ M) (g1 γ) γ := fun γ ↦ by
    rw [hG_eq]
    convert (hasDerivAt_const γ (uniformGuessingEntropy ρ M)).fun_sub
      ((hS_d γ).fun_div (hE_d γ) (expSum_pos r γ).ne') using 1
    simp only [g1]; ring
  have hg1_deriv : ∀ γ, HasDerivAt g1 (g2 γ) γ := fun γ ↦ by
    have hnum : HasDerivAt (fun t ↦ S2 t * E t - S t ^ 2)
        ((-S3 γ * E γ + S2 γ * (-S γ)) - 2 * S γ * (-S2 γ)) γ := by
      convert ((hS2_d γ).fun_mul (hE_d γ)).fun_sub ((hS_d γ).fun_pow 2) using 1; ring
    have hden : HasDerivAt (fun t ↦ E t ^ 2) (2 * E γ * (-S γ)) γ := by
      convert (hE_d γ).fun_pow 2 using 1; ring
    convert hnum.fun_div hden (pow_ne_zero 2 (expSum_pos r γ).ne') using 1
    simp only [g2]; rw [show (E γ ^ 2) ^ 2 = E γ ^ 4 by ring]
  have hI_eq : oneParamInfoAdv ρ M = fun γ ↦ Real.log M - (Real.log (E γ) + γ * (S γ / E γ)) :=
    funext fun γ ↦ oneParamInfoAdv_def ρ M γ
  have hI_deriv : ∀ γ, HasDerivAt (oneParamInfoAdv ρ M) (γ * g1 γ) γ := fun γ ↦ by
    rw [hI_eq]
    convert (hasDerivAt_const γ (Real.log M)).fun_sub
      (((hE_d γ).log (expSum_pos r γ).ne').fun_add
        ((hasDerivAt_id' γ).fun_mul ((hS_d γ).fun_div (hE_d γ) (expSum_pos r γ).ne'))) using 1
    have hE_ne : E γ ≠ 0 := (expSum_pos r γ).ne'
    dsimp only [g1]
    first | (field_simp; done) | (field_simp; ring)
  have hI1_deriv : ∀ γ, HasDerivAt (fun t ↦ t * g1 t) (g1 γ + γ * g2 γ) γ := fun γ ↦ by
    convert (hasDerivAt_id' γ).fun_mul (hg1_deriv γ) using 1; rw [one_mul]
  have hg2_diff : DifferentiableAt ℝ g2 0 := by
    have hdE := (hE_d 0).differentiableAt
    have hdS := (hS_d 0).differentiableAt
    have hdS2 := (hS2_d 0).differentiableAt
    have hdS3 : DifferentiableAt ℝ S3 0 := by
      simpa [S3] using (expSum_hasDerivAt (fun i ↦ r i ^ 3) r 0).differentiableAt
    refine (((((hdS3.fun_neg.fun_mul hdE).fun_add (hdS2.fun_mul hdS.fun_neg)).fun_sub
      ((hdS.const_mul 2).fun_mul hdS2.fun_neg)).fun_mul (hdE.fun_pow 2)).fun_sub
      (((hdS2.fun_mul hdE).fun_sub (hdS.fun_pow 2)).fun_mul
        ((hdE.const_mul 2).fun_mul hdS.fun_neg))).fun_div
      (hdE.fun_pow 4) (pow_ne_zero 4 (expSum_pos r 0).ne')
  have hG_big : (fun γ ↦ oneParamGuessingAdv ρ M γ -
      γ * (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2)) =O[𝓝 0]
      fun γ ↦ γ ^ 2 :=
    (isBigO_sq_of_hasDerivAt (oneParamGuessingAdv_zero ρ)
      (Eventually.of_forall hG_deriv) (hg1_deriv 0).differentiableAt).congr
      (fun γ ↦ by rw [hg10]; ring) (fun _ ↦ rfl)
  have hI_big : (fun γ ↦ oneParamInfoAdv ρ M γ / Real.log (Real.exp 1) -
      (1 / 2) * (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2) * γ ^ 2) =O[𝓝 0]
      fun γ ↦ γ ^ 3 :=
    (isBigO_cube_of_hasDerivAt (oneParamInfoAdv_zero ρ) (by simp)
      (Eventually.of_forall hI_deriv) (Eventually.of_forall hI1_deriv)
      ((hg1_deriv 0).differentiableAt.fun_add (differentiableAt_id.fun_mul hg2_diff))).congr
      (fun γ ↦ by rw [Real.log_exp, div_one, zero_mul, add_zero, hg10]; ring) (fun _ ↦ rfl)
  refine ⟨by simpa [hg10] using hG_deriv 0, hG_big, by simpa using hI_deriv 0, ?_, hI_big⟩
  have heq : deriv (oneParamInfoAdv ρ M) = fun γ ↦ γ * g1 γ := funext fun γ ↦ (hI_deriv γ).deriv
  rw [heq]; simpa [hg10] using hI1_deriv 0

/-- First-order derivative of `oneParamGuessingAdv ρ M` at `γ = 0`. -/
theorem hasDerivAt_oneParamGuessingAdv_zero [NeZero M] (ρ : ℝ) :
    HasDerivAt (oneParamGuessingAdv ρ M)
      (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2) 0 :=
  (oneParam_taylor_all ρ).1

/-- First-order Big-O Taylor bound (`eq. (18)`) for `oneParamGuessingAdv` at `γ = 0`. -/
theorem oneParamGuessingAdv_isBigO [NeZero M] (ρ : ℝ) :
    (fun γ : ℝ ↦ oneParamGuessingAdv ρ M γ -
        γ * (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2)) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 2 :=
  (oneParam_taylor_all ρ).2.1

/-- Vanishing first-order derivative of `oneParamInfoAdv ρ M` at `γ = 0`. -/
theorem hasDerivAt_oneParamInfoAdv_zero [NeZero M] (ρ : ℝ) :
    HasDerivAt (oneParamInfoAdv ρ M) 0 0 :=
  (oneParam_taylor_all ρ).2.2.1

/-- Second-order derivative of `oneParamInfoAdv ρ M` at `γ = 0`. -/
theorem hasDerivAt_deriv_oneParamInfoAdv_zero [NeZero M] (ρ : ℝ) :
    HasDerivAt (deriv (oneParamInfoAdv ρ M))
      (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2) 0 :=
  (oneParam_taylor_all ρ).2.2.2.1

/-- Second-order Big-O Taylor bound (`eq. (18)`) for `oneParamInfoAdv` at `γ = 0`. -/
theorem oneParamInfoAdv_isBigO [NeZero M] (ρ : ℝ) :
    (fun γ : ℝ ↦ oneParamInfoAdv ρ M γ / Real.log (Real.exp 1) -
        (1 / 2) * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) * γ ^ 2) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 3 :=
  (oneParam_taylor_all ρ).2.2.2.2

private lemma sqrt_holderConj_ratio {α V c : ℝ} (hα : α ≠ 0) (h1 : α ≠ 1) (hV : 0 < V)
    (hc : 0 ≤ c * V) (hcsq : c ^ 2 = (holderConj α - 1) ^ 2) :
    (c * V) / Real.sqrt (holderConj α * (holderConj α - 1) * V / 2) = Real.sqrt (2 * V / α) := by
  have hconj_ne : holderConj α ≠ 0 := by
    rw [holderConj_def]; exact div_ne_zero hα (sub_ne_zero.mpr h1)
  have hsub_ne : holderConj α - 1 ≠ 0 := by
    rw [holderConj_sub_one h1]; exact inv_ne_zero (sub_ne_zero.mpr h1)
  have hdiv : (holderConj α - 1) / holderConj α = α⁻¹ := by
    have hs : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [holderConj_def]; field_simp; ring
  calc (c * V) / Real.sqrt (holderConj α * (holderConj α - 1) * V / 2)
      = Real.sqrt ((c * V) ^ 2) / Real.sqrt (holderConj α * (holderConj α - 1) * V / 2) := by
        rw [Real.sqrt_sq hc]
    _ = Real.sqrt ((c * V) ^ 2 / (holderConj α * (holderConj α - 1) * V / 2)) :=
        (Real.sqrt_div (sq_nonneg _) _).symm
    _ = Real.sqrt (2 * V / α) := by
        congr 1
        calc (c * V) ^ 2 / (holderConj α * (holderConj α - 1) * V / 2)
            = ((holderConj α - 1) ^ 2 * V ^ 2) / (holderConj α * (holderConj α - 1) * V / 2) := by
              rw [mul_pow, hcsq]
          _ = 2 * ((holderConj α - 1) / holderConj α) * V := by field_simp
          _ = 2 * V / α := by rw [hdiv]; ring

private lemma subParam_smallLeakage_aux (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < subParamInfoAdv α ρ M γ) ∧
      Tendsto
        (fun γ : ℝ ↦ subParamGuessingAdv α ρ M γ /
          Real.sqrt (subParamInfoAdv α ρ M γ / Real.log (Real.exp 1)))
        (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) / α))) := by
  have : NeZero M := ⟨by omega⟩
  let V : ℝ := uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2
  have hV : 0 < V := uniformGuessingEntropy_pos_var hM hρ
  have hc1_pos : 0 < (1 - holderConj α) * V :=
    mul_pos (sub_pos.mpr ((holderConj_neg_of_lt_one hα0 hα1).trans zero_lt_one)) hV
  have hc2_pos : 0 < holderConj α * (holderConj α - 1) * V / 2 :=
    div_pos (mul_pos (mul_pos_of_neg_of_neg (holderConj_neg_of_lt_one hα0 hα1)
      (holderConj_sub_one_neg_of_lt_one hα1)) hV) two_pos
  have hG : Tendsto (fun γ : ℝ ↦ subParamGuessingAdv α ρ M γ / γ) (𝓝[>] 0)
      (𝓝 ((1 - holderConj α) * V)) := by
    simpa [div_eq_inv_mul] using
      (hasDerivAt_subParamGuessingAdv_zero (M := M) hα0 hα1 ρ).tendsto_slope_zero_right
  have hI_big : (fun γ : ℝ ↦ subParamInfoAdv α ρ M γ -
      (holderConj α * (holderConj α - 1) * V / 2) * γ ^ 2) =O[𝓝 0] fun γ : ℝ ↦ γ ^ 3 := by
    refine (subParamInfoAdv_isBigO (M := M) hα0 hα1 ρ).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    rw [Real.log_exp, div_one, abs_holderConj_mul_one_sub hα0 hα1.ne]; ring
  obtain ⟨hpos, hlim⟩ := tendsto_div_sqrt_of_limits hc1_pos.le hc2_pos hG
    (tendsto_div_sq_of_isBigO_cube hI_big)
  refine ⟨hpos, ?_⟩
  rwa [sqrt_holderConj_ratio hα0.ne' hα1.ne hV hc1_pos.le (by ring)] at hlim

private lemma superParam_smallLeakage_aux (hM : 2 ≤ M) {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < superParamInfoAdv α ρ M γ) ∧
      Tendsto
        (fun γ : ℝ ↦ superParamGuessingAdv α ρ M γ /
          Real.sqrt (superParamInfoAdv α ρ M γ / Real.log (Real.exp 1)))
        (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) / α))) := by
  have : NeZero M := ⟨by omega⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  let V : ℝ := uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2
  have hV : 0 < V := uniformGuessingEntropy_pos_var hM hρ
  have hc1_pos : 0 < (holderConj α - 1) * V := mul_pos (holderConj_sub_one_pos_of_one_lt hα) hV
  have hc2_pos : 0 < holderConj α * (holderConj α - 1) * V / 2 :=
    div_pos (mul_pos (mul_pos (holderConj_pos_of_one_lt hα)
      (holderConj_sub_one_pos_of_one_lt hα)) hV) two_pos
  have hG : Tendsto (fun γ : ℝ ↦ superParamGuessingAdv α ρ M γ / γ) (𝓝[>] 0)
      (𝓝 ((holderConj α - 1) * V)) := by
    simpa [div_eq_inv_mul] using
      (hasDerivAt_superParamGuessingAdv_zero (M := M) hα ρ).tendsto_slope_zero_right
  have hI_big : (fun γ : ℝ ↦ superParamInfoAdv α ρ M γ -
      (holderConj α * (holderConj α - 1) * V / 2) * γ ^ 2) =O[𝓝 0] fun γ : ℝ ↦ γ ^ 3 := by
    refine (superParamInfoAdv_isBigO (M := M) hα ρ).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    rw [Real.log_exp, div_one, abs_holderConj_mul_one_sub hα0 hα.ne']; ring
  obtain ⟨hpos, hlim⟩ := tendsto_div_sqrt_of_limits hc1_pos.le hc2_pos hG
    (tendsto_div_sq_of_isBigO_cube hI_big)
  refine ⟨hpos, ?_⟩
  rwa [sqrt_holderConj_ratio hα0.ne' hα.ne' hV hc1_pos.le rfl] at hlim

private lemma oneParam_smallLeakage_aux (hM : 2 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < oneParamInfoAdv ρ M γ) ∧
      Tendsto
        (fun γ : ℝ ↦ oneParamGuessingAdv ρ M γ /
          Real.sqrt (oneParamInfoAdv ρ M γ / Real.log (Real.exp 1)))
        (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2)))) := by
  have : NeZero M := ⟨by omega⟩
  let V : ℝ := uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2
  have hV : 0 < V := uniformGuessingEntropy_pos_var hM hρ
  have hG : Tendsto (fun γ : ℝ ↦ oneParamGuessingAdv ρ M γ / γ) (𝓝[>] 0) (𝓝 V) := by
    simpa [div_eq_inv_mul] using
      (hasDerivAt_oneParamGuessingAdv_zero (M := M) ρ).tendsto_slope_zero_right
  have hI_big : (fun γ : ℝ ↦ oneParamInfoAdv ρ M γ - (V / 2) * γ ^ 2) =O[𝓝 0]
      fun γ : ℝ ↦ γ ^ 3 := by
    refine (oneParamInfoAdv_isBigO (M := M) ρ).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    rw [Real.log_exp, div_one]; ring
  obtain ⟨hpos, hlim⟩ := tendsto_div_sqrt_of_limits hV.le (div_pos hV two_pos) hG
    (tendsto_div_sq_of_isBigO_cube hI_big)
  refine ⟨hpos, ?_⟩
  have hval : V / Real.sqrt (V / 2) = Real.sqrt (2 * V) := by
    calc V / Real.sqrt (V / 2) = Real.sqrt (V ^ 2) / Real.sqrt (V / 2) := by rw [Real.sqrt_sq hV.le]
      _ = Real.sqrt (V ^ 2 / (V / 2)) := (Real.sqrt_div (sq_nonneg V) _).symm
      _ = Real.sqrt (2 * V) := by congr 1; field_simp
  rwa [hval] at hlim

/-- **Small-leakage curve ratio (`0 < α < 1`)**:
`subParamGuessingAdv α ρ M γ / √(subParamInfoAdv α ρ M γ / log e) →
√(2 (G_{2ρ}(M) - G_ρ(M)^2) / α)` as `γ → 0⁺`. -/
theorem tendsto_subParamGuessingAdv_div_sqrt_infoAdv (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦ subParamGuessingAdv α ρ M γ /
        Real.sqrt (subParamInfoAdv α ρ M γ / Real.log (Real.exp 1)))
      (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
        uniformGuessingEntropy ρ M ^ 2) / α))) :=
  (subParam_smallLeakage_aux hM hα0 hα1 hρ).2

/-- **`ρ = 1` specialization (`0 < α < 1`)**:
`subParamGuessingAdv α 1 M γ / √(subParamInfoAdv α 1 M γ / log e) → √((M^2 - 1) / (6 α))`
as `γ → 0⁺`. -/
theorem tendsto_subParamGuessingAdv_div_sqrt_infoAdv_rho_one (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    Tendsto
      (fun γ : ℝ ↦ subParamGuessingAdv α 1 M γ /
        Real.sqrt (subParamInfoAdv α 1 M γ / Real.log (Real.exp 1)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (((M : ℝ) ^ 2 - 1) / (6 * α)))) := by
  have : NeZero M := ⟨by omega⟩
  have h := tendsto_subParamGuessingAdv_div_sqrt_infoAdv hM hα0 hα1 zero_lt_one
  rwa [mul_one, two_mul_uniformGuessingEntropy_two_sub_sq_one, div_div] at h

/-- **Small-leakage curve ratio (`1 < α`)**:
`superParamGuessingAdv α ρ M γ / √(superParamInfoAdv α ρ M γ / log e) →
√(2 (G_{2ρ}(M) - G_ρ(M)^2) / α)` as `γ → 0⁺`. -/
theorem tendsto_superParamGuessingAdv_div_sqrt_infoAdv (hM : 2 ≤ M) {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦ superParamGuessingAdv α ρ M γ /
        Real.sqrt (superParamInfoAdv α ρ M γ / Real.log (Real.exp 1)))
      (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
        uniformGuessingEntropy ρ M ^ 2) / α))) :=
  (superParam_smallLeakage_aux hM hα hρ).2

/-- **`ρ = 1` specialization (`1 < α`)**:
`superParamGuessingAdv α 1 M γ / √(superParamInfoAdv α 1 M γ / log e) → √((M^2 - 1) / (6 α))`
as `γ → 0⁺`. -/
theorem tendsto_superParamGuessingAdv_div_sqrt_infoAdv_rho_one (hM : 2 ≤ M) {α : ℝ} (hα : 1 < α) :
    Tendsto
      (fun γ : ℝ ↦ superParamGuessingAdv α 1 M γ /
        Real.sqrt (superParamInfoAdv α 1 M γ / Real.log (Real.exp 1)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (((M : ℝ) ^ 2 - 1) / (6 * α)))) := by
  have : NeZero M := ⟨by omega⟩
  have h := tendsto_superParamGuessingAdv_div_sqrt_infoAdv hM hα zero_lt_one
  rwa [mul_one, two_mul_uniformGuessingEntropy_two_sub_sq_one, div_div] at h

/-- **Small-leakage curve ratio (`α = 1`)**:
`oneParamGuessingAdv ρ M γ / √(oneParamInfoAdv ρ M γ / log e) →
√(2 (G_{2ρ}(M) - G_ρ(M)^2))` as `γ → 0⁺`. -/
theorem tendsto_oneParamGuessingAdv_div_sqrt_infoAdv (hM : 2 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦ oneParamGuessingAdv ρ M γ /
        Real.sqrt (oneParamInfoAdv ρ M γ / Real.log (Real.exp 1)))
      (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2)))) :=
  (oneParam_smallLeakage_aux hM hρ).2

/-- **`ρ = 1` specialization (`α = 1`)**:
`oneParamGuessingAdv 1 M γ / √(oneParamInfoAdv 1 M γ / log e) → √((M^2 - 1) / 6)`
as `γ → 0⁺`. -/
theorem tendsto_oneParamGuessingAdv_div_sqrt_infoAdv_rho_one (hM : 2 ≤ M) :
    Tendsto
      (fun γ : ℝ ↦ oneParamGuessingAdv 1 M γ /
        Real.sqrt (oneParamInfoAdv 1 M γ / Real.log (Real.exp 1)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (((M : ℝ) ^ 2 - 1) / (6 * 1)))) := by
  have : NeZero M := ⟨by omega⟩
  have h := tendsto_oneParamGuessingAdv_div_sqrt_infoAdv hM zero_lt_one
  rw [mul_one, two_mul_uniformGuessingEntropy_two_sub_sq_one] at h
  simpa only [mul_one] using h

end TaylorAndLimits

/-! ### Universal Small-Leakage Upper Bound (`thm:explicit`) and Sharpness -/

section UniversalSmallLeakage

variable {M : ℕ}

private lemma gibbs_uniform_rhs_eq [NeZero M] {α : ℝ} (hα : 0 < α) (p : PMF (Fin M)) :
    (∑ i : Fin M, prob p i * prob (PMF.uniformFintype (Fin M)) i ^ (α - 1)) /
        renyiNorm α (PMF.uniformFintype (Fin M)) ^ (α - 1) =
      (M : ℝ) ^ ((1 - α) / α) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  simp_rw [prob_uniformFintype]
  rw [← Finset.sum_mul, sum_prob, one_mul, renyiNorm_uniformFintype,
    Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, ← Real.rpow_mul hM.le, ← Real.rpow_sub hM]
  congr 1
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp; ring

private lemma integral_eq_const_iff_ae_eq [NeZero M] {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) {α k : ℝ} (hα : 0 < α)
    (hord : (∀ y : Y, renyiNorm α (p y) ≤ k) ∨ (∀ y : Y, k ≤ renyiNorm α (p y)))
    (heq_iff : ∀ y : Y, renyiNorm α (p y) = k ↔ p y = PMF.uniformFintype (Fin M)) :
    condRenyiNorm α ν p = k ↔ ∀ᵐ y ∂ν, p y = PMF.uniformFintype (Fin M) := by
  constructor
  · intro hK
    rcases hord with hle | hge
    · have hint : Integrable (fun y ↦ k - renyiNorm α (p y)) ν :=
        (integrable_const k).sub (hp.integrable_renyiNorm hα)
      have hzero : ∫ y, (k - renyiNorm α (p y)) ∂ν = 0 := by
        rw [integral_sub (integrable_const k) (hp.integrable_renyiNorm hα),
          integral_const, probReal_univ, one_smul, ← condRenyiNorm_def, hK, sub_self]
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun y ↦ sub_nonneg.mpr (hle y)) hint).mp hzero] with y hy
      exact (heq_iff y).mp (by dsimp at hy; linarith)
    · have hint : Integrable (fun y ↦ renyiNorm α (p y) - k) ν :=
        (hp.integrable_renyiNorm hα).sub (integrable_const k)
      have hzero : ∫ y, (renyiNorm α (p y) - k) ∂ν = 0 := by
        rw [integral_sub (hp.integrable_renyiNorm hα) (integrable_const k),
          integral_const, probReal_univ, one_smul, ← condRenyiNorm_def, hK, sub_self]
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun y ↦ sub_nonneg.mpr (hge y)) hint).mp hzero] with y hy
      exact (heq_iff y).mp (by dsimp at hy; linarith)
  · intro hae
    rw [condRenyiNorm_def]
    calc ∫ y, renyiNorm α (p y) ∂ν = ∫ _y, k ∂ν := integral_congr_ae
          (by filter_upwards [hae] with y hy; rw [(heq_iff y).mpr hy])
      _ = k := by simp

/-- For `α > 0`, Arimoto conditional Rényi entropy equals `log M` if and only if `p y` equals
the uniform distribution `PMF.uniformFintype (Fin M)` `ν`-almost everywhere. -/
theorem condRenyiEntropy_eq_log_card_iff [NeZero M] {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    condRenyiEntropy α ν p = Real.log M ↔ ∀ᵐ y ∂ν, p y = PMF.uniformFintype (Fin M) := by
  by_cases h1 : α = 1
  · subst h1; rw [condRenyiEntropy_one]; exact condShannonEntropy_eq_log_card_iff ν hp
  · have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    let k : ℝ := (M : ℝ) ^ ((1 - α) / α)
    have hq_pos : ∀ i : Fin M, 0 < prob (PMF.uniformFintype (Fin M)) i := fun i ↦ by
      rw [prob_uniformFintype]; positivity
    have hcoeff_ne : (1 - α) / α ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) hα.ne'
    have hK_iff : condRenyiEntropy α ν p = Real.log M ↔ condRenyiNorm α ν p = k := by
      constructor
      · intro h
        rw [← exp_one_sub_div_mul_condRenyiEntropy ν hp hα h1, h, mul_comm,
          ← Real.rpow_def_of_pos hM]
      · intro h
        apply mul_left_cancel₀ hcoeff_ne; apply Real.exp_injective
        rw [exp_one_sub_div_mul_condRenyiEntropy ν hp hα h1, mul_comm _ (Real.log M),
          ← Real.rpow_def_of_pos hM, h]
    rw [hK_iff]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · refine integral_eq_const_iff_ae_eq ν hp hα (Or.inl fun y ↦ ?_) fun y ↦ ?_
      · have hg := renyiGibbs_norm_le_of_lt_one hα hlt (p y) (PMF.uniformFintype (Fin M)) hq_pos
        rwa [gibbs_uniform_rhs_eq hα (p y)] at hg
      · have hg := renyiGibbs_norm_eq_iff_of_lt_one hα hlt (p y) (PMF.uniformFintype (Fin M)) hq_pos
        rwa [gibbs_uniform_rhs_eq hα (p y), eq_comm] at hg
    · refine integral_eq_const_iff_ae_eq ν hp hα (Or.inr fun y ↦ ?_) fun y ↦ ?_
      · have hg := renyiGibbs_norm_ge_of_one_lt hgt (p y) (PMF.uniformFintype (Fin M))
        rwa [gibbs_uniform_rhs_eq hα (p y)] at hg
      · have hg := renyiGibbs_norm_eq_iff_of_one_lt hgt (p y) (PMF.uniformFintype (Fin M))
        rwa [gibbs_uniform_rhs_eq hα (p y), eq_comm] at hg

/-- If `H_α(X|Y) = log M` for some `α > 0`, then `G_ρ(X|Y) = G_ρ(M)` for every `ρ ≥ 0`. -/
theorem condGuessingEntropy_eq_uniform_of_condRenyiEntropy_eq [NeZero M] {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hH : condRenyiEntropy α ν p = Real.log M) :
    condGuessingEntropy ρ ν p = uniformGuessingEntropy ρ M := by
  by_cases h1 : α = 1
  · subst h1
    rw [condRenyiEntropy_one] at hH
    exact condGuessingEntropy_eq_uniform_of_condShannonEntropy_eq ν hp hρ hH
  · have hae := (condRenyiEntropy_eq_log_card_iff ν hp hα).mp hH
    rw [condGuessingEntropy_def]
    calc ∫ y, guessingEntropy ρ (p y) ∂ν = ∫ _y, uniformGuessingEntropy ρ M ∂ν :=
          integral_congr_ae (by
            filter_upwards [hae] with y hy
            rw [hy, guessingEntropy_uniformFintype hρ])
      _ = uniformGuessingEntropy ρ M := by simp

private lemma smallLeakage_upper_bound_of_curve.{u} [NeZero M] {α ρ ε c : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hε : 0 < ε) (fG fI : ℝ → ℝ) (hfI0 : fI 0 = 0)
    (hfI_cont : ∀ γ₀ : ℝ, 0 < γ₀ → γ₀ < 1 → ContinuousOn fI (Set.Icc 0 γ₀))
    (hI_pos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < fI γ)
    (hlim : Tendsto (fun γ : ℝ ↦ fG γ / Real.sqrt (fI γ / Real.log (Real.exp 1))) (𝓝[>] 0) (𝓝 c))
    (hbound : ∀ {Y : Type u} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (p : Y → PMF (Fin M)), IsMeasurablePosterior p →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, fI γ = infoAdvantage α ν p → guessingAdvantage ρ ν p ≤ fG γ) :
    ∃ δ > 0, ∀ {Y : Type u} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (p : Y → PMF (Fin M)), IsMeasurablePosterior p → infoAdvantage α ν p < δ →
      guessingAdvantage ρ ν p ≤
        (c + ε) * Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) := by
  have hratio : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      fG γ / Real.sqrt (fI γ / Real.log (Real.exp 1)) < c + ε :=
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right c hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hI_pos.and hratio)
  let γ₀ : ℝ := min (r / 2) (1 / 2)
  have hγ₀_pos : 0 < γ₀ := lt_min (half_pos hr) (by norm_num)
  have hγ₀_lt1 : γ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hIoc_mem : ∀ γ ∈ Set.Ioc 0 γ₀,
      0 < fI γ ∧ fG γ / Real.sqrt (fI γ / Real.log (Real.exp 1)) < c + ε := fun γ hγ ↦ by
    apply hball
    refine ⟨?_, hγ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ.1]
    exact hγ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  have hδ : 0 < fI γ₀ := (hIoc_mem γ₀ ⟨hγ₀_pos, le_rfl⟩).1
  refine ⟨fI γ₀, hδ, fun {Y} _ ν _ p hp hinfo ↦ ?_⟩
  rcases eq_or_lt_of_le (infoAdvantage_nonneg ν hp hα) with h0 | hpos
  · have hH : condRenyiEntropy α ν p = Real.log M := by
      rw [infoAdvantage_def] at h0; linarith
    have hG : condGuessingEntropy ρ ν p = uniformGuessingEntropy ρ M :=
      condGuessingEntropy_eq_uniform_of_condRenyiEntropy_eq ν hp hα hρ hH
    rw [guessingAdvantage_def, hG, sub_self, ← h0, zero_div, Real.sqrt_zero, mul_zero]
  · obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Ioo hγ₀_pos.le
      (hfI_cont γ₀ hγ₀_pos hγ₀_lt1) ⟨by linarith, hinfo⟩
    have hγ_Ioo1 : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ_mem.1, hγ_mem.2.trans hγ₀_lt1⟩
    have hG_le := hbound ν p hp γ hγ_Ioo1 hγ_eq
    have hmem := hIoc_mem γ ⟨hγ_mem.1, hγ_mem.2.le⟩
    have hsqrt_pos : 0 < Real.sqrt (fI γ / Real.log (Real.exp 1)) := by
      rw [Real.log_exp, div_one]; exact Real.sqrt_pos.mpr hmem.1
    have hfG_le : fG γ ≤ (c + ε) * Real.sqrt (fI γ / Real.log (Real.exp 1)) :=
      (div_lt_iff₀ hsqrt_pos).mp hmem.2 |>.le
    rw [← hγ_eq]
    exact hG_le.trans hfG_le

/-- **Universal small-leakage upper bound (Corollary 1, eq. (17))**:
for `M ≥ 2`, `α > 0` (covering `0 < α < 1`, `α = 1`, and `1 < α`), `ρ > 0`, and `ε > 0`, there
exists `δ > 0` such that for any measurable space `Y`, probability measure `ν`, and measurable
posterior `p : Y → PMF (Fin M)` with `ΔH_α(X; Y) < δ`,
`ΔG_ρ(X; Y) ≤ (√(2 (G_{2ρ}(M) - G_ρ(M)^2) / α) + ε) √(ΔH_α(X; Y) / log e)`. -/
theorem smallLeakage_guessingAdvantage_upper_bound {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α)
    {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (p : Y → PMF (Fin M)), IsMeasurablePosterior p → infoAdvantage α ν p < δ →
      guessingAdvantage ρ ν p ≤
        (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) / α) + ε) *
          Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) := by
  have : NeZero M := ⟨by omega⟩
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have haux := subParam_smallLeakage_aux hM hα hlt hρ
    refine smallLeakage_upper_bound_of_curve hα hρ.le hε (subParamGuessingAdv α ρ M)
      (subParamInfoAdv α ρ M) (subParamInfoAdv_zero α ρ) ?_ haux.1 haux.2 ?_
    · intro γ₀ _ _
      exact (continuousOn_subParamInfoAdv (M := M) α hρ.le).mono (Set.Icc_subset_Ici_self)
    · intro Y _ ν _ p hp γ hγ hγ_eq
      rw [subParamInfoAdv_def, infoAdvantage_def] at hγ_eq
      have hH : holderConj α * Real.log (subRenyiDenom M α ρ γ) +
          (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ) ≤ condRenyiEntropy α ν p := by
        linarith
      have hlow := optimal_lower_bound_GrhoHalpha_of_lt_one ν hp hα hlt hρ.le hγ.1 hH
      rw [← guessingEntropy_subRenyiOptPMF_eq hlt hρ.le hγ.1,
        guessingEntropy_subRenyiOptPMF_eq_div hlt hρ.le hγ.1.le] at hlow
      rw [guessingAdvantage_def, subParamGuessingAdv_def]
      linarith
  · have haux := oneParam_smallLeakage_aux hM hρ
    have hlim : Tendsto (fun γ : ℝ ↦ oneParamGuessingAdv ρ M γ /
        Real.sqrt (oneParamInfoAdv ρ M γ / Real.log (Real.exp 1))) (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) / 1))) := by
      simpa [div_one] using haux.2
    refine smallLeakage_upper_bound_of_curve hα hρ.le hε (oneParamGuessingAdv ρ M)
      (oneParamInfoAdv ρ M) (oneParamInfoAdv_zero ρ) ?_ haux.1 hlim ?_
    · intro γ₀ _ _; exact (continuous_oneParamInfoAdv (M := M) ρ).continuousOn
    · intro Y _ ν _ p hp γ hγ hγ_eq
      have hle : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hγ.1])
      have hsh : shannonEntropy (genGeomPMF (M := M) ρ (Real.exp_pos (-γ))) =
          condShannonEntropy ν p := by
        have h1 := infoAdvantage_genGeomPMF_exp_eq (M := M) (Measure.dirac ()) hρ.le hγ.1.le
        rw [infoAdvantage_const, renyiEntropy_one] at h1
        rw [infoAdvantage_def, condRenyiEntropy_one] at hγ_eq
        linarith
      have hlow := optimal_lower_bound_GrhoH hp hρ.le (Real.exp_pos (-γ)) hle hsh.le
      rw [← guessingEntropy_genGeomPMF_eq hρ.le (Real.exp_pos (-γ)) hle] at hlow
      have hG1 := guessingAdvantage_genGeomPMF_exp_eq (M := M) (Measure.dirac ()) hρ.le hγ.1.le
      rw [guessingAdvantage_const] at hG1
      rw [guessingAdvantage_def]
      linarith
  · have haux := superParam_smallLeakage_aux hM hgt hρ
    refine smallLeakage_upper_bound_of_curve hα hρ.le hε (superParamGuessingAdv α ρ M)
      (superParamInfoAdv α ρ M) (superParamInfoAdv_zero α ρ) ?_ haux.1 haux.2 ?_
    · intro γ₀ _ hγ₀1
      exact (continuousOn_superParamInfoAdv (M := M) hgt ρ).mono fun x hx ↦ hx.2.trans_lt hγ₀1
    · intro Y _ ν _ p hp γ hγ hγ_eq
      rw [superParamInfoAdv_def, infoAdvantage_def] at hγ_eq
      have hH : holderConj α * Real.log (superRenyiDenom M α ρ γ) +
          (1 - holderConj α) * Real.log (superRenyiNum M α ρ γ) ≤ condRenyiEntropy α ν p := by
        linarith
      have hlow := optimal_lower_bound_GrhoHalpha_of_one_lt ν hp hgt hρ.le hγ.1 hγ.2 hH
      rw [← guessingEntropy_superRenyiOptPMF_eq hgt hρ.le hγ.1 hγ.2,
        guessingEntropy_superRenyiOptPMF_eq_div hgt hρ.le hγ.1.le hγ.2] at hlow
      rw [guessingAdvantage_def, superParamGuessingAdv_def]
      linarith

/-- **`ρ = 1` specialization of `smallLeakage_guessingAdvantage_upper_bound` (`thm:explicit`)**:
`ΔG_1(X; Y) ≤ (√((M^2 - 1) / (6 α)) + ε) √(ΔH_α(X; Y) / log e)`. -/
theorem smallLeakage_guessingAdvantage_rho_one_upper_bound {M : ℕ} (hM : 2 ≤ M) {α : ℝ}
    (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (p : Y → PMF (Fin M)), IsMeasurablePosterior p → infoAdvantage α ν p < δ →
      guessingAdvantage 1 ν p ≤
        (Real.sqrt (((M : ℝ) ^ 2 - 1) / (6 * α)) + ε) *
          Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨δ, hδ, h⟩ := smallLeakage_guessingAdvantage_upper_bound hM hα zero_lt_one hε
  refine ⟨δ, hδ, fun ν _ p hp hinfo ↦ ?_⟩
  have hle := h ν p hp hinfo
  rwa [mul_one, two_mul_uniformGuessingEntropy_two_sub_sq_one, div_div] at hle

private lemma sharp_of_curve {α ρ ε c : ℝ} (hε : 0 < ε)
    (fG fI : ℝ → ℝ) (q : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, PMF (Fin M))
    (hqI : ∀ γ (hγ : γ ∈ Set.Ioo (0 : ℝ) 1),
      infoAdvantage α (Measure.dirac ()) (fun _ : Unit ↦ q γ hγ) = fI γ)
    (hqG : ∀ γ (hγ : γ ∈ Set.Ioo (0 : ℝ) 1),
      guessingAdvantage ρ (Measure.dirac ()) (fun _ : Unit ↦ q γ hγ) = fG γ)
    (hfI_lim : Tendsto fI (𝓝[>] 0) (𝓝 0))
    (hI_pos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < fI γ)
    (hlim : Tendsto (fun γ : ℝ ↦ fG γ / Real.sqrt (fI γ / Real.log (Real.exp 1))) (𝓝[>] 0) (𝓝 c)) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (p : Y → PMF (Fin M)),
      IsMeasurablePosterior p ∧ 0 < infoAdvantage α ν p ∧ infoAdvantage α ν p < ε ∧
        (c - ε) * Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) ≤
          guessingAdvantage ρ ν p := by
  have hI_lt : ∀ᶠ γ in 𝓝[>] (0 : ℝ), fI γ < ε := hfI_lim.eventually (gt_mem_nhds hε)
  have hratio : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      c - ε < fG γ / Real.sqrt (fI γ / Real.log (Real.exp 1)) :=
    hlim.eventually (lt_mem_nhds (sub_lt_self c hε))
  have hlt1 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨γ, hγ, hpos, hlt, hrat⟩ := (hlt1.and (hI_pos.and (hI_lt.and hratio))).exists
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ ↦ q γ hγ,
    isMeasurablePosterior_const _, ?_, ?_, ?_⟩
  · rwa [hqI γ hγ]
  · rwa [hqI γ hγ]
  · rw [hqI γ hγ, hqG γ hγ]
    have hsqrt_pos : 0 < Real.sqrt (fI γ / Real.log (Real.exp 1)) := by
      rw [Real.log_exp, div_one]; exact Real.sqrt_pos.mpr hpos
    exact ((lt_div_iff₀ hsqrt_pos).mp hrat).le

/-- **Sharpness of `smallLeakage_guessingAdvantage_upper_bound`**: for `M ≥ 2`, `α > 0`, `ρ > 0`,
and any `ε > 0`, there exists a measurable posterior `(Y, ν, p)` with `0 < ΔH_α(X; Y) < ε` whose
guessing advantage satisfies
`(√(2 (G_{2ρ}(M) - G_ρ(M)^2) / α) - ε) √(ΔH_α(X; Y) / log e) ≤ ΔG_ρ(X; Y)`. -/
theorem smallLeakage_guessingAdvantage_sharp {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α)
    {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (p : Y → PMF (Fin M)),
      IsMeasurablePosterior p ∧ 0 < infoAdvantage α ν p ∧ infoAdvantage α ν p < ε ∧
        (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) / α) - ε) *
          Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) ≤
          guessingAdvantage ρ ν p := by
  have : NeZero M := ⟨by omega⟩
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have haux := subParam_smallLeakage_aux hM hα hlt hρ
    have hI_lim : Tendsto (subParamInfoAdv α ρ M) (𝓝[>] 0) (𝓝 0) := by
      have hcont := (continuousOn_subParamInfoAdv (M := M) α hρ.le) 0 le_rfl
      dsimp only [ContinuousWithinAt] at hcont
      rw [subParamInfoAdv_zero] at hcont
      exact hcont.mono_left (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx)
    exact sharp_of_curve hε (subParamGuessingAdv α ρ M) (subParamInfoAdv α ρ M)
      (fun γ hγ ↦ subRenyiOptPMF (M := M) α hρ.le hγ.1.le)
      (fun γ hγ ↦ infoAdvantage_subRenyiOptPMF_eq (Measure.dirac ()) hα hlt hρ.le hγ.1.le)
      (fun γ hγ ↦ guessingAdvantage_subRenyiOptPMF_eq (Measure.dirac ()) hlt hρ.le hγ.1.le)
      hI_lim haux.1 haux.2
  · have haux := oneParam_smallLeakage_aux hM hρ
    have hI_lim : Tendsto (oneParamInfoAdv ρ M) (𝓝[>] 0) (𝓝 0) := by
      have hcont := ((continuous_oneParamInfoAdv (M := M) ρ).continuousAt (x := 0)).tendsto
      rw [oneParamInfoAdv_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun γ : ℝ ↦ oneParamGuessingAdv ρ M γ /
        Real.sqrt (oneParamInfoAdv ρ M γ / Real.log (Real.exp 1))) (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 * (uniformGuessingEntropy (2 * ρ) M -
          uniformGuessingEntropy ρ M ^ 2) / 1))) := by
      simpa [div_one] using haux.2
    exact sharp_of_curve hε (oneParamGuessingAdv ρ M) (oneParamInfoAdv ρ M)
      (fun γ _ ↦ genGeomPMF (M := M) ρ (Real.exp_pos (-γ)))
      (fun γ hγ ↦ infoAdvantage_genGeomPMF_exp_eq (Measure.dirac ()) hρ.le hγ.1.le)
      (fun γ hγ ↦ guessingAdvantage_genGeomPMF_exp_eq (Measure.dirac ()) hρ.le hγ.1.le)
      hI_lim haux.1 hlim
  · have haux := superParam_smallLeakage_aux hM hgt hρ
    have hI_lim : Tendsto (superParamInfoAdv α ρ M) (𝓝[>] 0) (𝓝 0) := by
      have hcont := ((continuousOn_superParamInfoAdv (M := M) hgt ρ) 0 (by norm_num)).continuousAt
        (isOpen_Iio.mem_nhds (by norm_num))
      rw [ContinuousAt, superParamInfoAdv_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    exact sharp_of_curve hε (superParamGuessingAdv α ρ M) (superParamInfoAdv α ρ M)
      (fun γ hγ ↦ superRenyiOptPMF (M := M) α ρ hγ.2)
      (fun γ hγ ↦ infoAdvantage_superRenyiOptPMF_eq (Measure.dirac ()) hgt ρ hγ.2)
      (fun γ hγ ↦ guessingAdvantage_superRenyiOptPMF_eq (Measure.dirac ()) hgt hρ.le hγ.1.le hγ.2)
      hI_lim haux.1 haux.2

/-- **Standing-hypothesis non-vacuity witness** for `smallLeakage_guessingAdvantage_upper_bound`:
exhibits non-degenerate measurable posteriors on `Fin 2` with strictly positive leakage and
strictly positive guessing advantage satisfying the `δ`-threshold and upper bound in all three
regimes (`α = 1 / 2`, `α = 1`, and `α = 2`). -/
theorem nonvacuity_smallLeakage :
    ∀ α ∈ ({(1 / 2 : ℝ), 1, 2} : Set ℝ),
      ∃ (δ : ℝ) (_ : 0 < δ) (Y : Type) (_ : MeasurableSpace Y)
        (ν : Measure Y) (_ : IsProbabilityMeasure ν) (p : Y → PMF (Fin 2)),
        IsMeasurablePosterior p ∧ 0 < infoAdvantage α ν p ∧ infoAdvantage α ν p < δ ∧
          0 < guessingAdvantage 1 ν p ∧
          guessingAdvantage 1 ν p ≤
            (Real.sqrt (((2 : ℝ) ^ 2 - 1) / (6 * α)) + 1 / 2) *
              Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) := by
  intro α hαmem
  have hα_pos : 0 < α := by rcases hαmem with rfl | rfl | rfl <;> norm_num
  obtain ⟨δ, hδ, hup⟩ :=
    smallLeakage_guessingAdvantage_rho_one_upper_bound (M := 2) (by norm_num) hα_pos
      (by norm_num : (0 : ℝ) < 1 / 2)
  let c : ℝ := Real.sqrt (2 * (uniformGuessingEntropy (2 * 1) 2 -
    uniformGuessingEntropy 1 2 ^ 2) / α)
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [mul_one, two_mul_uniformGuessingEntropy_two_sub_sq_one, div_div]
    exact Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) hα_pos))
  let ε' : ℝ := min δ (c / 2)
  have hε' : 0 < ε' := lt_min hδ (half_pos hc_pos)
  obtain ⟨Y, hms, ν, hprob, p, hp, hinfo_pos, hinfo_lt, hsharp⟩ :=
    smallLeakage_guessingAdvantage_sharp (M := 2) (by norm_num) hα_pos zero_lt_one hε'
  have hinfo_lt_δ : infoAdvantage α ν p < δ := lt_of_lt_of_le hinfo_lt (min_le_left _ _)
  have hG_pos : 0 < guessingAdvantage 1 ν p := by
    have hc_sub : 0 < c - ε' := by linarith [min_le_right δ (c / 2)]
    have hsqrt_pos : 0 < Real.sqrt (infoAdvantage α ν p / Real.log (Real.exp 1)) := by
      rw [Real.log_exp, div_one]; exact Real.sqrt_pos.mpr hinfo_pos
    exact lt_of_lt_of_le (mul_pos hc_sub hsqrt_pos) hsharp
  exact ⟨δ, hδ, Y, hms, ν, hprob, p, hp, hinfo_pos, hinfo_lt_δ, hG_pos, hup ν p hp hinfo_lt_δ⟩

end UniversalSmallLeakage

end Papers.arxiv_2401_17057

end
