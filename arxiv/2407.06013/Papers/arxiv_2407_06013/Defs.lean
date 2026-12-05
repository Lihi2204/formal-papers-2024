module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v1), https://arxiv.org/abs/2407.06013v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Convergence
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminaries, Error Function, Simplex Balls, and Convergence-Rate Definitions

Foundational paper-local definitions and helpers for `arXiv:2407.06013v1` (*Revisit the
Arimoto-Blahut algorithm: New Analysis with Approximation*):

- Natural-base mutual information `channelMutualInfoNat` and capacity `infoCapacityNat`, matching
  the natural-logarithm convention of `main.tex`.
- Alternating-iteration capacity functional `arimotoBlahutIterCap` (`eq: capacity at t and t - 1`)
  and error function `abError W p := arimotoBlahutGap W p` (`f(p) = C* - C(t+1, t)`), with range
  `[0, C*]`, monotone descent, and a witness showing `abError W p = 0` does not by itself force
  `p ∈ optimalInputSet W`.
- Simplex $\ell_1$-balls `simplexBall`, simplex relative interior `interiorSimplex`, and finite
  `r`-norms `pmfRNormDist` with norm equivalence to `pmfL1Dist`.
- Paper-local KL convexity (`discreteKLDiv_convex_right`), discrete Pinsker inequality, and
  uniform-reference KL bounds.
- Formalizations of Definitions 1–3 (`IsApproxOptimal`, `HasInverseLinearRate`,
  `HasInverseExponentialRate`).

## Source correspondence

In `main.tex`:
- Section 2 (`main.tex:84-132`): `channelMutualInfoNat`, `infoCapacityNat`, `simplexBall`,
  `interiorSimplex`, `arimotoBlahutIterCap`.
- Subsection `\label{sec:approximate Arimoto Blahut}` (`main.tex:134-161`): `abError`,
  `IsApproxOptimal` (Def 1), `HasInverseLinearRate` (Def 2), `HasInverseExponentialRate` (Def 3).

## Formalization notes

None in this module (see `Papers/arxiv_2407_06013/README.md`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Natural-base mutual information, capacity, and Arimoto–Blahut error function -/

section NaturalBaseAndError

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma mix_toReal_apply {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) (x : α) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Natural-base channel mutual information `I_nat(p, W) = (log 2) * I(p, W)`. -/
def channelMutualInfoNat (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * channelMutualInfo p W

/-- Definitional unfolding of `channelMutualInfoNat`. -/
lemma channelMutualInfoNat_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W = Real.log 2 * channelMutualInfo p W := by
  rfl

/-- Natural-base mutual information equals `H(p W) - ∑ x, p x * H(W x)`. -/
theorem channelMutualInfoNat_eq_sub (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  rw [channelMutualInfoNat_def, channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne']

/-- Natural-base conditional KL representation `I_nat(p, W) = ∑ x, p x * D_KL(W x ‖ p W)`. -/
theorem channelMutualInfoNat_eq_sum_discreteKLDiv (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
  rw [channelMutualInfoNat_def, channelMutualInfo_eq_sum_discreteKLDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, mul_comm (Real.log 2) (p x).toReal, mul_assoc,
    mul_div_cancel₀ _ log_two_pos.ne']

/-- Nonnegativity of `channelMutualInfoNat`. -/
theorem channelMutualInfoNat_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelMutualInfoNat p W :=
  mul_nonneg log_two_pos.le (channelMutualInfo_nonneg p W)

/-- Natural-base channel capacity `C_nat(W) = (log 2) * C(W)`. -/
def infoCapacityNat (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * infoCapacity W

/-- Definitional unfolding of `infoCapacityNat`. -/
lemma infoCapacityNat_def (W : DiscreteChannel X Y) :
    infoCapacityNat W = Real.log 2 * infoCapacity W := by
  rfl

/-- Every `p` satisfies `channelMutualInfoNat p W ≤ infoCapacityNat W`. -/
theorem channelMutualInfoNat_le_infoCapacityNat (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ infoCapacityNat W :=
  mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p W) log_two_pos.le

/-- Nonnegativity of `infoCapacityNat`. -/
theorem infoCapacityNat_nonneg [Nonempty X] (W : DiscreteChannel X Y) : 0 ≤ infoCapacityNat W :=
  mul_nonneg log_two_pos.le (infoCapacity_nonneg W)

/-- Cardinality upper bound `infoCapacityNat W ≤ Real.log (Fintype.card X)`. -/
theorem infoCapacityNat_le_log_card_left [Nonempty X] (W : DiscreteChannel X Y) :
    infoCapacityNat W ≤ Real.log (Fintype.card X) := by
  calc infoCapacityNat W
      = Real.log 2 * infoCapacity W := infoCapacityNat_def W
    _ ≤ Real.log 2 * Real.logb 2 (Fintype.card X) :=
        mul_le_mul_of_nonneg_left (infoCapacity_le_logb_card_left W) log_two_pos.le
    _ = Real.log (Fintype.card X) := by rw [Real.logb, mul_div_cancel₀ _ log_two_pos.ne']

/-- Output cardinality upper bound `infoCapacityNat W ≤ Real.log (Fintype.card Y)`. -/
theorem infoCapacityNat_le_log_card_right [Nonempty X] (W : DiscreteChannel X Y) :
    infoCapacityNat W ≤ Real.log (Fintype.card Y) := by
  calc infoCapacityNat W
      = Real.log 2 * infoCapacity W := infoCapacityNat_def W
    _ ≤ Real.log 2 * Real.logb 2 (Fintype.card Y) :=
        mul_le_mul_of_nonneg_left (infoCapacity_le_logb_card_right W) log_two_pos.le
    _ = Real.log (Fintype.card Y) := by rw [Real.logb, mul_div_cancel₀ _ log_two_pos.ne']

/-- Natural-base optimality characterization `p ∈ optimalInputSet W`. -/
theorem mem_optimalInputSet_iff_nat {W : DiscreteChannel X Y} {p : PMF X} :
    p ∈ optimalInputSet W ↔ channelMutualInfoNat p W = infoCapacityNat W := by
  rw [mem_optimalInputSet_iff, channelMutualInfoNat_def, infoCapacityNat_def,
    mul_right_inj' log_two_pos.ne']

/-- Two-step alternating-optimization capacity estimate `C(t+1, t)` of `eq: capacity at t and t - 1`
evaluated at `p = p^t` and `p' = arimotoBlahutStep W p`. -/
def arimotoBlahutIterCap (W : DiscreteChannel X Y) (p : PMF X) : ℝ :=
  pmfShannonEntropyReal (arimotoBlahutStep W p) +
    ∑ x : X, ∑ y : Y,
      ((arimotoBlahutStep W p) x).toReal * (W x y).toReal *
        Real.log (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal)

/-- Definitional unfolding of `arimotoBlahutIterCap`. -/
lemma arimotoBlahutIterCap_def (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutIterCap W p =
      pmfShannonEntropyReal (arimotoBlahutStep W p) +
        ∑ x : X, ∑ y : Y,
          ((arimotoBlahutStep W p) x).toReal * (W x y).toReal *
            Real.log (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal) := by
  rfl

/-- Whenever `p` has full support, `arimotoBlahutIterCap W p` equals `arimotoBlahutAuxCap W p`. -/
theorem arimotoBlahutIterCap_eq_arimotoBlahutAuxCap (W : DiscreteChannel X Y) (p : PMF X)
    (hp : p.support = Set.univ) :
    arimotoBlahutIterCap W p = arimotoBlahutAuxCap W p :=
  (arimotoBlahutAuxCap_eq_add W p hp).symm

/-- Arimoto–Blahut error function `f(p) = C* - C(t+1, t) = arimotoBlahutGap W p`. -/
def abError (W : DiscreteChannel X Y) (p : PMF X) : ℝ :=
  arimotoBlahutGap W p

/-- Definitional unfolding of `abError`. -/
lemma abError_def (W : DiscreteChannel X Y) (p : PMF X) :
    abError W p = arimotoBlahutGap W p := by
  rfl

/-- For full-support `p`, `abError W p = infoCapacityNat W - arimotoBlahutIterCap W p`. -/
theorem abError_eq_sub_iterCap (W : DiscreteChannel X Y) (p : PMF X)
    (hp : p.support = Set.univ) :
    abError W p = infoCapacityNat W - arimotoBlahutIterCap W p := by
  rw [abError_def, arimotoBlahutGap_def, arimotoBlahutIterCap_eq_arimotoBlahutAuxCap W p hp,
    infoCapacityNat_def]

/-- Nonnegativity `0 ≤ abError W p`. -/
theorem abError_nonneg (W : DiscreteChannel X Y) (p : PMF X) : 0 ≤ abError W p :=
  arimotoBlahutGap_nonneg W p

/-- Upper bound `abError W p ≤ infoCapacityNat W`, confirming `abError W : Δ^{m-1} → [0, C*]`. -/
theorem abError_le_infoCapacityNat (W : DiscreteChannel X Y) (p : PMF X) :
    abError W p ≤ infoCapacityNat W := by
  rw [abError_def, arimotoBlahutGap_def, infoCapacityNat_def]
  linarith [arimotoBlahutAuxCap_nonneg W p]

/-- Range inclusion `abError W p ∈ Set.Icc 0 (infoCapacityNat W)`. -/
theorem abError_mem_Icc (W : DiscreteChannel X Y) (p : PMF X) :
    abError W p ∈ Set.Icc 0 (infoCapacityNat W) :=
  ⟨abError_nonneg W p, abError_le_infoCapacityNat W p⟩

/-- Optimality implies zero error: `abError W p_star = 0` for `p_star ∈ optimalInputSet W`. -/
theorem abError_eq_zero_of_mem_optimalInputSet {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp : p_star ∈ optimalInputSet W) : abError W p_star = 0 :=
  arimotoBlahutGap_eq_zero_of_mem_optimalInputSet hp

/-- Monotone descent of `abError` along any Arimoto–Blahut sequence. -/
theorem abError_antitone (W : DiscreteChannel X Y) (p₀ : PMF X) :
    Antitone (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) :=
  arimotoBlahutGap_antitone W p₀

/-- **Sanity witness**: `abError W p = 0` only guarantees
`arimotoBlahutStep W p ∈ optimalInputSet W` and does not imply `p ∈ optimalInputSet W`. On the
binary noiseless channel `fun x : Bool ↦ PMF.pure x`, `p = (1/4, 3/4)` satisfies `abError W p = 0`
while `p ∉ optimalInputSet W`. -/
theorem exists_abError_eq_zero_not_mem_optimalInputSet :
    ∃ (W : DiscreteChannel Bool Bool) (p : PMF Bool),
      p.support = Set.univ ∧ abError W p = 0 ∧ p ∉ optimalInputSet W := by
  let W : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  let p : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 3 / 4 else 1 / 4)) (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  have hp_false : (p false).toReal = 1 / 4 := by
    rw [PMF.ofFintype_apply, ite_eq_right_iff.mpr (by decide),
      ENNReal.toReal_ofReal (by norm_num)]
  have hp_true : (p true).toReal = 3 / 4 := by
    rw [PMF.ofFintype_apply, ite_eq_left_iff.mpr (by decide),
      ENNReal.toReal_ofReal (by norm_num)]
  have hsupp : p.support = Set.univ := by
    ext b
    simp only [PMF.mem_support_iff, ne_eq, Set.mem_univ, iff_true, p, PMF.ofFintype_apply]
    cases b <;> norm_num
  have hout : ∀ q : PMF Bool, channelOutputPMF q W = q := fun q ↦ by
    ext y
    simp [channelOutputPMF_def, W]
  have hu_opt : PMF.uniformFintype Bool ∈ optimalInputSet W := by
    rw [mem_optimalInputSet_iff]
    refine le_antisymm (channelMutualInfo_le_infoCapacity _ _) ?_
    have hle : infoCapacity W ≤ 1 := by
      simpa [Fintype.card_bool] using infoCapacity_le_logb_card_left W
    have hu_mi : channelMutualInfo (PMF.uniformFintype Bool) W = 1 := by
      have hcond0 : ∑ x : Bool, (PMF.uniformFintype Bool x).toReal *
          pmfShannonEntropyReal (W x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [W]
      have hent : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
        simpa [Fintype.card_bool] using
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
      rw [channelMutualInfo_def, hout, hent, hcond0, sub_zero, div_self log_two_pos.ne']
    linarith
  have hcap : infoCapacityNat W = Real.log 2 := by
    rw [infoCapacityNat_def, ← (mem_optimalInputSet_iff.1 hu_opt)]
    have hcond0 : ∑ x : Bool, (PMF.uniformFintype Bool x).toReal *
        pmfShannonEntropyReal (W x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [W]
    have hent : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
      simpa [Fintype.card_bool] using
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
    rw [channelMutualInfo_def, hout, hent, hcond0, sub_zero,
      mul_div_cancel₀ _ log_two_pos.ne']
  have hkl_false :
      discreteKLDiv (fun y ↦ (W false y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) =
        Real.log 4 := by
    rw [hout, discreteKLDiv_eq_sum, Fintype.sum_bool]
    simp [W, hp_false]
  have hkl_true :
      discreteKLDiv (fun y ↦ (W true y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) =
        Real.log (4 / 3) := by
    rw [hout, discreteKLDiv_eq_sum, Fintype.sum_bool]
    simp [W, hp_true]
  have hZ : ∑ x : Bool, arimotoBlahutWeight W p x = 2 := by
    rw [Fintype.sum_bool]
    simp_rw [arimotoBlahutWeight_def]
    rw [hp_false, hp_true, hkl_false, hkl_true,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have herr0 : abError W p = 0 := by
    rw [abError_def, arimotoBlahutGap_def, ← infoCapacityNat_def, hcap,
      arimotoBlahutAuxCap_def, hZ, sub_self]
  have hp_not_opt : p ∉ optimalInputSet W := by
    intro hopt
    have hmi : channelMutualInfoNat p W = Real.log 2 :=
      ((mem_optimalInputSet_iff_nat.1 hopt).trans hcap)
    have hcond0 : ∑ x : Bool, (p x).toReal * pmfShannonEntropyReal (W x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [W]
    have hent_eq : pmfShannonEntropyReal p = Real.log 2 := by
      have h1 := channelMutualInfoNat_eq_sub p W
      rw [hout, hcond0, sub_zero] at h1
      linarith
    have hp_eq := (pmfShannonEntropyReal_eq_log_card_iff p).1
      (by simpa [Fintype.card_bool] using hent_eq)
    have h1 := congrArg (fun q : PMF Bool ↦ (q false).toReal) hp_eq
    rw [hp_false, PMF.uniformFintype_apply] at h1
    norm_num [Fintype.card_bool] at h1
  exact ⟨W, p, hsupp, herr0, hp_not_opt⟩

end NaturalBaseAndError

/-! ### Simplex balls, relative interior, and finite $r$-norms -/

section SimplexGeometry

variable {X : Type*}

/-- Closed $\ell_1$-ball `B(p, δ) := {q : PMF X | pmfL1Dist p q ≤ δ}` on the probability simplex. -/
def simplexBall [Fintype X] (p : PMF X) (δ : ℝ) : Set (PMF X) :=
  {q : PMF X | pmfL1Dist p q ≤ δ}

/-- Definitional unfolding of `simplexBall`. -/
lemma simplexBall_def [Fintype X] (p : PMF X) (δ : ℝ) :
    simplexBall p δ = {q : PMF X | pmfL1Dist p q ≤ δ} := by
  rfl

/-- Membership characterization for `simplexBall`. -/
@[simp, grind =]
theorem mem_simplexBall_iff [Fintype X] {p q : PMF X} {δ : ℝ} :
    q ∈ simplexBall p δ ↔ pmfL1Dist p q ≤ δ := by
  exact Iff.rfl

/-- Center membership `p ∈ simplexBall p δ` for `0 ≤ δ`. -/
theorem self_mem_simplexBall [Fintype X] (p : PMF X) {δ : ℝ} (hδ : 0 ≤ δ) :
    p ∈ simplexBall p δ := by
  simpa using hδ

/-- Convex mixture closure of `simplexBall p δ`. -/
theorem mix_mem_simplexBall [Fintype X] {p q₁ q₂ : PMF X} {δ : ℝ}
    (hq₁ : q₁ ∈ simplexBall p δ) (hq₂ : q₂ ∈ simplexBall p δ) {a b : ℝ≥0} (hab : a + b = 1) :
    q₁.mix hab q₂ ∈ simplexBall p δ := by
  rw [mem_simplexBall_iff, pmfL1Dist_def] at hq₁ hq₂ ⊢
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc ∑ x : X, |(p x).toReal - (q₁.mix hab q₂ x).toReal|
      = ∑ x : X, |(a : ℝ) * ((p x).toReal - (q₁ x).toReal) +
          (b : ℝ) * ((p x).toReal - (q₂ x).toReal)| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mix_toReal_apply hab]
        congr 1
        have h1 : (p x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (p x).toReal := by
          rw [← add_mul, hab_r, one_mul]
        linarith
    _ ≤ ∑ x : X, ((a : ℝ) * |(p x).toReal - (q₁ x).toReal| +
          (b : ℝ) * |(p x).toReal - (q₂ x).toReal|) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg a.coe_nonneg, abs_of_nonneg b.coe_nonneg]
    _ = (a : ℝ) * (∑ x : X, |(p x).toReal - (q₁ x).toReal|) +
          (b : ℝ) * (∑ x : X, |(p x).toReal - (q₂ x).toReal|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (a : ℝ) * δ + (b : ℝ) * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁ a.coe_nonneg)
          (mul_le_mul_of_nonneg_left hq₂ b.coe_nonneg)
    _ = δ := by rw [← add_mul, hab_r, one_mul]

/-- Relative interior `interiorSimplex X` consisting of all full-support probability distributions
`p : PMF X` (`p.support = Set.univ`). -/
def interiorSimplex (X : Type*) : Set (PMF X) :=
  {p : PMF X | p.support = Set.univ}

/-- Definitional unfolding of `interiorSimplex`. -/
lemma interiorSimplex_def (X : Type*) :
    interiorSimplex X = {p : PMF X | p.support = Set.univ} := by
  rfl

/-- Membership characterization for `interiorSimplex X`. -/
@[simp, grind =]
theorem mem_interiorSimplex_iff {p : PMF X} :
    p ∈ interiorSimplex X ↔ p.support = Set.univ := by
  exact Iff.rfl

/-- Coordinatewise strict positivity characterization of `interiorSimplex X`. -/
theorem mem_interiorSimplex_iff_pos {p : PMF X} :
    p ∈ interiorSimplex X ↔ ∀ x : X, 0 < (p x).toReal := by
  rw [mem_interiorSimplex_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h x ↦ ENNReal.toReal_pos ((p.mem_support_iff x).1 (h x)) (p.apply_ne_top x),
    fun h x ↦ (p.mem_support_iff x).2 (fun hx ↦ ?_)⟩
  have hpos := h x
  rw [hx, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Uniform distribution lies in `interiorSimplex X`. -/
theorem uniformFintype_mem_interiorSimplex [Fintype X] [Nonempty X] :
    PMF.uniformFintype X ∈ interiorSimplex X := by
  simp

/-- `arimotoBlahutStep` preserves `interiorSimplex X`. -/
theorem arimotoBlahutStep_mem_interiorSimplex_iff {Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutStep W p ∈ interiorSimplex X ↔ p ∈ interiorSimplex X := by
  simp only [mem_interiorSimplex_iff, support_arimotoBlahutStep]

/-- `arimotoBlahutSeq` preserves `interiorSimplex X` at all steps `t`. -/
theorem arimotoBlahutSeq_mem_interiorSimplex_iff {Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    arimotoBlahutSeq W p₀ t ∈ interiorSimplex X ↔ p₀ ∈ interiorSimplex X := by
  simp only [mem_interiorSimplex_iff, support_arimotoBlahutSeq]

/-- Finite-dimensional $\ell_r$ norm `vecRNorm r v = (∑ x, |v x| ^ r) ^ (1 / r)` on `X → ℝ`. -/
def vecRNorm [Fintype X] (r : ℕ) (v : X → ℝ) : ℝ :=
  (∑ x : X, |v x| ^ r) ^ ((r : ℝ)⁻¹)

/-- Definitional unfolding of `vecRNorm`. -/
lemma vecRNorm_def [Fintype X] (r : ℕ) (v : X → ℝ) :
    vecRNorm r v = (∑ x : X, |v x| ^ r) ^ ((r : ℝ)⁻¹) := by
  rfl

/-- Finite-dimensional $\ell_r$ distance `‖p - q‖_r` between `p, q : PMF X`. -/
def pmfRNormDist [Fintype X] (r : ℕ) (p q : PMF X) : ℝ :=
  vecRNorm r (fun x ↦ (p x).toReal - (q x).toReal)

/-- Definitional unfolding of `pmfRNormDist`. -/
lemma pmfRNormDist_def [Fintype X] (r : ℕ) (p q : PMF X) :
    pmfRNormDist r p q = vecRNorm r (fun x ↦ (p x).toReal - (q x).toReal) := by
  rfl

/-- Nonnegativity of `vecRNorm`. -/
theorem vecRNorm_nonneg [Fintype X] (r : ℕ) (v : X → ℝ) : 0 ≤ vecRNorm r v := by
  rw [vecRNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) _

/-- Nonnegativity of `pmfRNormDist`. -/
theorem pmfRNormDist_nonneg [Fintype X] (r : ℕ) (p q : PMF X) : 0 ≤ pmfRNormDist r p q :=
  vecRNorm_nonneg r _

/-- At `r = 1`, `pmfRNormDist 1 p q = pmfL1Dist p q`. -/
@[simp]
theorem pmfRNormDist_one_eq_pmfL1Dist [Fintype X] (p q : PMF X) :
    pmfRNormDist 1 p q = pmfL1Dist p q := by
  simp [pmfRNormDist_def, vecRNorm_def, pmfL1Dist_def]

/-- Coordinatewise domination `|v x| ≤ vecRNorm r v` for `1 ≤ r`. -/
theorem abs_apply_le_vecRNorm [Fintype X] {r : ℕ} (hr : 1 ≤ r) (v : X → ℝ) (x : X) :
    |v x| ≤ vecRNorm r v := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hterm : |v x| ^ r ≤ ∑ x' : X, |v x'| ^ r :=
    Finset.single_le_sum (f := fun x' : X ↦ |v x'| ^ r)
      (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) (Finset.mem_univ x)
  have hrpow := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hterm (inv_nonneg.mpr hr_pos.le)
  have hlhs : (|v x| ^ r) ^ ((r : ℝ)⁻¹) = |v x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hr_pos.ne',
      Real.rpow_one]
  rwa [hlhs] at hrpow

/-- Norm equivalence upper bound `∑ x, |v x| ≤ |X| * vecRNorm r v` for `1 ≤ r`. -/
theorem sum_abs_le_card_mul_vecRNorm [Fintype X] {r : ℕ} (hr : 1 ≤ r) (v : X → ℝ) :
    ∑ x : X, |v x| ≤ (Fintype.card X : ℝ) * vecRNorm r v := by
  calc ∑ x : X, |v x|
      ≤ ∑ _x : X, vecRNorm r v := Finset.sum_le_sum fun x _ ↦ abs_apply_le_vecRNorm hr v x
    _ = (Fintype.card X : ℝ) * vecRNorm r v := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Norm equivalence lower bound `vecRNorm r v ≤ ∑ x, |v x|` for `1 ≤ r`. -/
theorem vecRNorm_le_sum_abs [Fintype X] {r : ℕ} (hr : 1 ≤ r) (v : X → ℝ) :
    vecRNorm r v ≤ ∑ x : X, |v x| := by
  set S : ℝ := ∑ x : X, |v x|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hv0 : ∀ x : X, |v x| = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 hS0.symm x (Finset.mem_univ x)
    have hr_ne : (r : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hr))
    have hpow0 : ∑ x : X, |v x| ^ r = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hv0 x, Nat.pos_iff_ne_zero.1 hr]
    rw [vecRNorm_def, hpow0, Real.zero_rpow hr_ne, ← hS0]
  · have hterm : ∀ x : X, (|v x| / S) ^ r ≤ |v x| / S := fun x ↦ by
      have hratio_le : |v x| / S ≤ 1 :=
        (div_le_one hS_pos).2
          (Finset.single_le_sum (f := fun x' : X ↦ |v x'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ x))
      exact pow_le_of_le_one (div_nonneg (abs_nonneg _) hS_pos.le) hratio_le
        (Nat.pos_iff_ne_zero.1 hr)
    have hsum_le : ∑ x : X, (|v x| / S) ^ r ≤ 1 := by
      refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hpow_le : ∑ x : X, |v x| ^ r ≤ S ^ r := by
      have h1 : (∑ x : X, |v x| ^ r) / S ^ r ≤ 1 := by
        simpa [Finset.sum_div, div_pow] using hsum_le
      exact (div_le_one (pow_pos hS_pos r)).1 h1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
      hpow_le (inv_nonneg.mpr hr_pos.le)
    have hrhs : (S ^ r) ^ ((r : ℝ)⁻¹) = S := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hr_pos.ne',
        Real.rpow_one]
    rwa [← vecRNorm_def, hrhs] at hrpow

/-- Norm equivalence `pmfL1Dist p q ≤ |X| * pmfRNormDist r p q` for `1 ≤ r`. -/
theorem pmfL1Dist_le_card_mul_pmfRNormDist [Fintype X] {r : ℕ} (hr : 1 ≤ r) (p q : PMF X) :
    pmfL1Dist p q ≤ (Fintype.card X : ℝ) * pmfRNormDist r p q :=
  sum_abs_le_card_mul_vecRNorm hr _

/-- Norm equivalence `pmfRNormDist r p q ≤ pmfL1Dist p q` for `1 ≤ r`. -/
theorem pmfRNormDist_le_pmfL1Dist [Fintype X] {r : ℕ} (hr : 1 ≤ r) (p q : PMF X) :
    pmfRNormDist r p q ≤ pmfL1Dist p q :=
  vecRNorm_le_sum_abs hr _

end SimplexGeometry

/-! ### Paper-local KL convexity, Pinsker inequality, and uniform KL bounds -/

section PaperKLHelpers

variable {X Y : Type*}

/-- Nonnegativity of `discreteKLDiv p_star p` whenever `p_star.support ⊆ p.support`. -/
theorem discreteKLDiv_input_nonneg [Fintype X] {p_star p : PMF X}
    (hsub : p_star.support ⊆ p.support) :
    0 ≤ discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p_star.sum_toReal_eq_one p.sum_toReal_eq_one fun x hx ↦ by
      have hp0 : p x = 0 := ((ENNReal.toReal_eq_zero_iff (p x)).1 hx).resolve_right
        (p.apply_ne_top x)
      have hstar0 : p_star x = 0 := not_ne_iff.1 fun hne ↦
        (p.apply_eq_zero_iff x).1 hp0 (hsub ((p_star.mem_support_iff x).2 hne))
      simp [hstar0]

/-- **Convexity of KL divergence in its second argument**: for `q_star, q₁, q₂ : PMF Y` with
`q_star.support ⊆ q₁.support` and `q_star.support ⊆ q₂.support`, and `a + b = 1`,
`D_KL(q* ‖ a q₁ + b q₂) ≤ a * D_KL(q* ‖ q₁) + b * D_KL(q* ‖ q₂)`. -/
theorem discreteKLDiv_convex_right [Fintype Y] {q_star q₁ q₂ : PMF Y}
    (h₁ : q_star.support ⊆ q₁.support) (h₂ : q_star.support ⊆ q₂.support)
    {a b : ℝ≥0} (hab : a + b = 1) :
    discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ ((q₁.mix hab q₂) y).toReal) ≤
      (a : ℝ) * discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q₁ y).toReal) +
        (b : ℝ) * discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q₂ y).toReal) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : q_star y = 0
  · simp [hy]
  · have hq_star_pos : 0 < (q_star y).toReal := ENNReal.toReal_pos hy (q_star.apply_ne_top y)
    have hq₁_ne : q₁ y ≠ 0 := (q₁.mem_support_iff y).1 (h₁ ((q_star.mem_support_iff y).2 hy))
    have hq₂_ne : q₂ y ≠ 0 := (q₂.mem_support_iff y).1 (h₂ ((q_star.mem_support_iff y).2 hy))
    have hu₁_pos : 0 < (q₁ y).toReal := ENNReal.toReal_pos hq₁_ne (q₁.apply_ne_top y)
    have hu₂_pos : 0 < (q₂ y).toReal := ENNReal.toReal_pos hq₂_ne (q₂.apply_ne_top y)
    set u₁ : ℝ := (q₁ y).toReal
    set u₂ : ℝ := (q₂ y).toReal
    set u : ℝ := (a : ℝ) * u₁ + (b : ℝ) * u₂
    have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hu_pos : 0 < u := by
      rcases eq_or_lt_of_le a.coe_nonneg with ha0 | ha_pos
      · have hb1 : (b : ℝ) = 1 := by linarith
        dsimp only [u]; rw [← ha0, hb1, zero_mul, zero_add, one_mul]; exact hu₂_pos
      · have h1 : 0 < (a : ℝ) * u₁ := mul_pos ha_pos hu₁_pos
        have h2 : 0 ≤ (b : ℝ) * u₂ := mul_nonneg b.coe_nonneg hu₂_pos.le
        dsimp only [u]; linarith
    have hlog₁ := Real.log_le_sub_one_of_pos (div_pos hu₁_pos hu_pos)
    have hlog₂ := Real.log_le_sub_one_of_pos (div_pos hu₂_pos hu_pos)
    rw [Real.log_div hu₁_pos.ne' hu_pos.ne'] at hlog₁
    rw [Real.log_div hu₂_pos.ne' hu_pos.ne'] at hlog₂
    have hcomb : (a : ℝ) * Real.log u₁ + (b : ℝ) * Real.log u₂ ≤ Real.log u := by
      have h1 : (a : ℝ) * Real.log u₁ + (b : ℝ) * Real.log u₂ - Real.log u =
          ((a : ℝ) * Real.log u₁ - (a : ℝ) * Real.log u) +
            ((b : ℝ) * Real.log u₂ - (b : ℝ) * Real.log u) := by
        have hmul : ((a : ℝ) + (b : ℝ)) * Real.log u = Real.log u := by rw [hab_r, one_mul]
        linarith [add_mul (a : ℝ) (b : ℝ) (Real.log u)]
      have hm₁' : (a : ℝ) * Real.log u₁ - (a : ℝ) * Real.log u ≤ (a : ℝ) * (u₁ / u - 1) :=
        (mul_sub _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hlog₁ a.coe_nonneg)
      have hm₂' : (b : ℝ) * Real.log u₂ - (b : ℝ) * Real.log u ≤ (b : ℝ) * (u₂ / u - 1) :=
        (mul_sub _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hlog₂ b.coe_nonneg)
      have hsum_le : (a : ℝ) * (u₁ / u - 1) + (b : ℝ) * (u₂ / u - 1) = 0 := by
        have hu1 : (a : ℝ) * (u₁ / u) + (b : ℝ) * (u₂ / u) = 1 := by
          rw [mul_div_assoc', mul_div_assoc', ← add_div, div_self hu_pos.ne']
        linarith [mul_sub (a : ℝ) (u₁ / u) 1, mul_sub (b : ℝ) (u₂ / u) 1]
      linarith
    have hmix_eq : ((q₁.mix hab q₂) y).toReal = u := mix_toReal_apply hab q₁ q₂ y
    rw [hmix_eq, Real.log_div hq_star_pos.ne' hu_pos.ne',
      Real.log_div hq_star_pos.ne' hu₁_pos.ne', Real.log_div hq_star_pos.ne' hu₂_pos.ne']
    have hterm_le : Real.log (q_star y).toReal - Real.log u ≤
        (a : ℝ) * (Real.log (q_star y).toReal - Real.log u₁) +
          (b : ℝ) * (Real.log (q_star y).toReal - Real.log u₂) := by
      have hid : (a : ℝ) * (Real.log (q_star y).toReal - Real.log u₁) +
          (b : ℝ) * (Real.log (q_star y).toReal - Real.log u₂) =
          ((a : ℝ) + (b : ℝ)) * Real.log (q_star y).toReal -
            ((a : ℝ) * Real.log u₁ + (b : ℝ) * Real.log u₂) := by ring
      rw [hid, hab_r, one_mul]
      linarith
    calc (q_star y).toReal * (Real.log (q_star y).toReal - Real.log u)
        ≤ (q_star y).toReal *
            ((a : ℝ) * (Real.log (q_star y).toReal - Real.log u₁) +
              (b : ℝ) * (Real.log (q_star y).toReal - Real.log u₂)) :=
          mul_le_mul_of_nonneg_left hterm_le hq_star_pos.le
      _ = (a : ℝ) * ((q_star y).toReal * (Real.log (q_star y).toReal - Real.log u₁)) +
            (b : ℝ) * ((q_star y).toReal * (Real.log (q_star y).toReal - Real.log u₂)) := by ring

private lemma pmf_ac_iff_support_subset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx
    apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma toReal_klDiv_pmf_eq_discreteKLDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  have hac : p.toMeasure ≪ q.toMeasure := (pmf_ac_iff_support_subset p q).2 hsub
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite,
    discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hpx : p x = 0
  · have hp_real0 : (p.toMeasure).real {x} = 0 := by
      rw [measureReal_def, p.toMeasure_apply_singleton x (measurableSet_singleton x), hpx,
        ENNReal.toReal_zero]
    simp [hpx, hp_real0]
  · have hq_meas : q.toMeasure {x} ≠ 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact hsub ((p.mem_support_iff x).2 hpx)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hq_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def,
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- **Discrete Pinsker inequality (squared form)**: `pmfL1Dist p q ^ 2 ≤ 2 * D_KL(p ‖ q)`. -/
theorem pmfL1Dist_sq_le_two_mul_discreteKLDiv {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    pmfL1Dist p q ^ 2 ≤ 2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hac : p.toMeasure ≪ q.toMeasure := (pmf_ac_iff_support_subset p q).2 hsub
  have hfin : klDiv p.toMeasure q.toMeasure ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  have hpinsker := probTvDist_le_sqrt_half_klDiv hfin
  rw [toReal_klDiv_pmf_eq_discreteKLDiv hsub] at hpinsker
  have hl1_eq : pmfL1Dist p q = 2 * probTvDist p.toMeasure q.toMeasure := by
    rw [probTvDist_eq_half_sum_abs p.toMeasure q.toMeasure, pmfL1Dist_def]
    have hsum : (∑ x : α, |(p.toMeasure).real {x} - (q.toMeasure).real {x}|) =
        ∑ x : α, |(p x).toReal - (q x).toReal| :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [measureReal_def, measureReal_def,
          p.toMeasure_apply_singleton x (measurableSet_singleton x),
          q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    rw [hsum]
    ring
  have hkl_nn := discreteKLDiv_input_nonneg hsub
  have hsq : probTvDist p.toMeasure q.toMeasure ^ 2 ≤
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) / 2 := by
    calc probTvDist p.toMeasure q.toMeasure ^ 2
        ≤ (√(discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) / 2)) ^ 2 :=
          pow_le_pow_left₀ (probTvDist_nonneg _ _) hpinsker 2
      _ = discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) / 2 :=
          Real.sq_sqrt (by positivity)
  rw [hl1_eq]
  linarith

/-- **Discrete Pinsker inequality**: `pmfL1Dist p q ≤ √(2 * D_KL(p ‖ q))`. -/
theorem pmfL1Dist_le_sqrt_two_mul_discreteKLDiv {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    pmfL1Dist p q ≤ √(2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
  calc pmfL1Dist p q
      = √(pmfL1Dist p q ^ 2) := (Real.sqrt_sq (pmfL1Dist_nonneg p q)).symm
    _ ≤ √(2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) :=
        Real.sqrt_le_sqrt (pmfL1Dist_sq_le_two_mul_discreteKLDiv hsub)

/-- Relative entropy to the uniform distribution: `D_KL(p ‖ uniform) = log |X| - H(p)`. -/
theorem discreteKLDiv_uniformFintype_right [Fintype X] [Nonempty X] (p : PMF X) :
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (PMF.uniformFintype X x).toReal) =
      Real.log (Fintype.card X) - pmfShannonEntropyReal p := by
  rw [discreteKLDiv_eq_sum, pmfShannonEntropyReal_def]
  have hterm : ∀ x : X,
      (p x).toReal * Real.log ((p x).toReal / (PMF.uniformFintype X x).toReal) =
        (p x).toReal * Real.log (Fintype.card X) - Real.negMulLog (p x).toReal := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx]
    · have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
      have hu_eq : (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := by
        simp [PMF.uniformFintype_apply]
      rw [hu_eq, div_inv_eq_mul, Real.log_mul hpx_pos.ne' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
        Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

/-- Uniform-reference relative entropy upper bound `D_KL(p ‖ uniform) ≤ log |X|`. -/
theorem discreteKLDiv_uniformFintype_right_le [Fintype X] [Nonempty X] (p : PMF X) :
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (PMF.uniformFintype X x).toReal) ≤
      Real.log (Fintype.card X) := by
  rw [discreteKLDiv_uniformFintype_right]
  linarith [pmfShannonEntropyReal_nonneg p]

end PaperKLHelpers

/-! ### Definitions 1–3: Approximate optimality and convergence-rate notions -/

section RateDefinitions

variable {X Y : Type*}

/-- **Definition 1 (`main.tex:138-143`, Approximate optimum solution)**: for `ε : ℝ`, an input
distribution `p : PMF X` is `ε`-optimal for `W` iff `abError W p ≤ ε`. -/
def IsApproxOptimal [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (ε : ℝ) (p : PMF X) :
    Prop :=
  abError W p ≤ ε

/-- Definitional unfolding of `IsApproxOptimal`. -/
lemma isApproxOptimal_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (ε : ℝ)
    (p : PMF X) : IsApproxOptimal W ε p = (abError W p ≤ ε) := by
  rfl

/-- Equivalence characterization for `IsApproxOptimal`. -/
@[simp, grind =]
theorem isApproxOptimal_iff [Fintype X] [Fintype Y] {W : DiscreteChannel X Y} {ε : ℝ}
    {p : PMF X} : IsApproxOptimal W ε p ↔ abError W p ≤ ε := by
  exact Iff.rfl

/-- Exact capacity-achieving distributions are `0`-optimal. -/
theorem isApproxOptimal_zero_of_mem_optimalInputSet [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    IsApproxOptimal W 0 p_star := by
  rw [isApproxOptimal_iff, abError_eq_zero_of_mem_optimalInputSet hp]

/-- **Definition 2 (`main.tex:147-153`, Inverse linear rate)**: `u t → ε` from above with
`u t - ε = O(1/t)`. -/
def HasInverseLinearRate (u : ℕ → ℝ) (ε : ℝ) : Prop :=
  (∀ t : ℕ, ε ≤ u t) ∧ Tendsto u atTop (𝓝 ε) ∧
    (fun t : ℕ ↦ u t - ε) =O[atTop] (fun t : ℕ ↦ (t : ℝ)⁻¹)

/-- Definitional unfolding of `HasInverseLinearRate`. -/
lemma hasInverseLinearRate_def (u : ℕ → ℝ) (ε : ℝ) :
    HasInverseLinearRate u ε =
      ((∀ t : ℕ, ε ≤ u t) ∧ Tendsto u atTop (𝓝 ε) ∧
        (fun t : ℕ ↦ u t - ε) =O[atTop] (fun t : ℕ ↦ (t : ℝ)⁻¹)) := by
  rfl

/-- Equivalence characterization for `HasInverseLinearRate`. -/
@[simp, grind =]
theorem hasInverseLinearRate_iff {u : ℕ → ℝ} {ε : ℝ} :
    HasInverseLinearRate u ε ↔
      (∀ t : ℕ, ε ≤ u t) ∧ Tendsto u atTop (𝓝 ε) ∧
        (fun t : ℕ ↦ u t - ε) =O[atTop] (fun t : ℕ ↦ (t : ℝ)⁻¹) := by
  exact Iff.rfl

/-- Helper establishing `HasInverseLinearRate u 0` from `0 ≤ u t` and `u t ≤ C / t` (`t ≥ N`). -/
theorem hasInverseLinearRate_zero_of_le_div {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 0 ≤ u t)
    (C : ℝ) {N : ℕ} (hN : 1 ≤ N) (hbound : ∀ t : ℕ, N ≤ t → u t ≤ C / t) :
    HasInverseLinearRate u 0 := by
  have hO : u =O[atTop] (fun t : ℕ ↦ (t : ℝ)⁻¹) := by
    refine IsBigO.of_bound C ?_
    refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hN.trans ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn t), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht_pos.le), ← div_eq_mul_inv]
    exact hbound t ht
  have htend : Tendsto u atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℕ ↦ C * (t : ℝ)⁻¹) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall hu_nn) ?_
    refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    rw [← div_eq_mul_inv]
    exact hbound t ht
  refine ⟨hu_nn, htend, by simpa using hO⟩

/-- **Definition 3 (`main.tex:155-161`, Inverse exponential rate)**: `u t → ε` from above with
`u t - ε = O(1 / c^t)` for some `c > 1`. -/
def HasInverseExponentialRate (u : ℕ → ℝ) (ε : ℝ) : Prop :=
  (∀ t : ℕ, ε ≤ u t) ∧ Tendsto u atTop (𝓝 ε) ∧
    ∃ c : ℝ, 1 < c ∧ (fun t : ℕ ↦ u t - ε) =O[atTop] (fun t : ℕ ↦ (c ^ t)⁻¹)

/-- Definitional unfolding of `HasInverseExponentialRate`. -/
lemma hasInverseExponentialRate_def (u : ℕ → ℝ) (ε : ℝ) :
    HasInverseExponentialRate u ε =
      ((∀ t : ℕ, ε ≤ u t) ∧ Tendsto u atTop (𝓝 ε) ∧
        ∃ c : ℝ, 1 < c ∧ (fun t : ℕ ↦ u t - ε) =O[atTop] (fun t : ℕ ↦ (c ^ t)⁻¹)) := by
  rfl

/-- Equivalence characterization for `HasInverseExponentialRate`. -/
@[simp, grind =]
theorem hasInverseExponentialRate_iff {u : ℕ → ℝ} {ε : ℝ} :
    HasInverseExponentialRate u ε ↔
      (∀ t : ℕ, ε ≤ u t) ∧ Tendsto u atTop (𝓝 ε) ∧
        ∃ c : ℝ, 1 < c ∧ (fun t : ℕ ↦ u t - ε) =O[atTop] (fun t : ℕ ↦ (c ^ t)⁻¹) := by
  exact Iff.rfl

/-- Helper establishing `HasInverseExponentialRate u 0` from `0 ≤ u t` and
`u t ≤ C * θ ^ t` (`0 ≤ θ < 1`, `t ≥ N`). -/
theorem hasInverseExponentialRate_zero_of_le_mul_pow {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 0 ≤ u t)
    {C θ : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {N : ℕ}
    (hbound : ∀ t : ℕ, N ≤ t → u t ≤ C * θ ^ t) :
    HasInverseExponentialRate u 0 := by
  set θ' : ℝ := max (1 / 2 : ℝ) θ
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ'_lt : θ' < 1 := max_lt (by norm_num) hθ1
  set c : ℝ := θ'⁻¹
  have hc_gt : 1 < c := one_lt_inv₀ hθ'_pos |>.mpr hθ'_lt
  have hθ_le : θ ≤ θ' := le_max_right _ _
  have hpow_le : ∀ t : ℕ, N ≤ t → u t ≤ C * (c ^ t)⁻¹ := fun t ht ↦ by
    have h1 := hbound t ht
    have h2 : θ ^ t ≤ θ' ^ t := pow_le_pow_left₀ hθ0 hθ_le t
    have h3 : θ' ^ t = (c ^ t)⁻¹ := by
      simp [c, inv_pow, inv_inv]
    calc u t ≤ C * θ ^ t := h1
      _ ≤ C * θ' ^ t := mul_le_mul_of_nonneg_left h2 hC
      _ = C * (c ^ t)⁻¹ := by rw [h3]
  have hO : u =O[atTop] (fun t : ℕ ↦ (c ^ t)⁻¹) := by
    refine IsBigO.of_bound C ?_
    refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn t), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans hc_gt).le t))]
    exact hpow_le t ht
  have htend : Tendsto u atTop (𝓝 0) := by
    have hc_inv_norm : ‖c⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans hc_gt).le)]
      exact inv_lt_one_of_one_lt₀ hc_gt
    have hpow0 : Tendsto (fun t : ℕ ↦ C * (c ^ t)⁻¹) atTop (𝓝 (C * 0)) := by
      simpa [inv_pow] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (zero_lt_one.trans hc_gt).le) (inv_lt_one_of_one_lt₀ hc_gt))
    rw [mul_zero] at hpow0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
      (Eventually.of_forall hu_nn) ?_
    exact eventually_atTop.mpr ⟨N, hpow_le⟩
  refine ⟨hu_nn, htend, c, hc_gt, by simpa using hO⟩

end RateDefinitions

end Papers.arxiv_2407_06013

end
