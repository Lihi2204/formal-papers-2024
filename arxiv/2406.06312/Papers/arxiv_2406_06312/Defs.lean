module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-State Entropy and Mutual Information Estimators and Minimax Memory Complexity

Foundational definitions and finite-state Markov evolution for memory-bounded estimation of
discrete Shannon entropy and mutual information over finite alphabets, following Tomer Berg,
Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Base-2 entropy and mutual information**: `shannonEntropyBits`, `shannonEntropyBits_nonneg`,
  `shannonEntropyBits_pure`, `shannonEntropyBits_eq_zero_iff`, `shannonEntropyBits_le_logb_card`,
  `shannonEntropyBits_uniformFintype`, `shannonEntropyBits_eq_logb_card_iff`,
  `shannonEntropyBits_eq_sum_neg_mul_logb`, `exists_pmf_shannonEntropyBits_eq`,
  `two_div_log_two_mul_sq_tvDistVec_le_logb_sub_shannonEntropyBits`, `mutualInfoBits`,
  `mutualInfoBits_eq_toReal_mutualInfo_div_log_two`, `mutualInfoBits_nonneg`,
  `mutualInfoBits_le_left`, `mutualInfoBits_le_right`, `mutualInfoBits_prod`.
- **Finite-state machines and estimators**: `FiniteStateMachine`, `EntropyEstimator`,
  `MutualInfoEstimator`, `FiniteStateMachine.transMatrix`,
  `FiniteStateMachine.transMatrix_isStochasticMatrix`, `FiniteStateMachine.stateDist`,
  `FiniteStateMachine.stateDist_toProbDist_eq_vecMul`.
- **Asymptotic error probability and minimax memory complexity**:
  `EntropyEstimator.errProb`, `EntropyEstimator.worstCaseErrProb`,
  `MutualInfoEstimator.errProb`, `MutualInfoEstimator.worstCaseErrProb`,
  `minimaxEntropyStates`, `minimaxEntropyStates_le_of_exists`, `minimaxEntropyStates_spec`,
  `minimaxEntropyStates_antitone_eps`, `minimaxEntropyStates_antitone_delta`,
  `minimaxEntropyStates_eq_one_of_half_logb_le`, `minimaxEntropyStates_eq_one_of_one_le_delta`,
  `minimaxMutualInfoStates`, `minimaxMutualInfoStates_le_of_exists`,
  `minimaxMutualInfoStates_spec`, `minimaxMutualInfoStates_antitone_eps`,
  `minimaxMutualInfoStates_antitone_delta`, `minimaxMutualInfoStates_eq_one_of_half_min_logb_le`,
  `minimaxMutualInfoStates_eq_one_of_one_le_delta`.

## Source correspondence

Source file: `EntropyPaper.tex`:

- Section 1:
  `FiniteStateMachine`, `EntropyEstimator`, `MutualInfoEstimator`, `EntropyEstimator.errProb`,
  `EntropyEstimator.worstCaseErrProb`, `minimaxEntropyStates`, `minimaxMutualInfoStates`.
- Section 2.1: `shannonEntropyBits`, `mutualInfoBits`,
  `two_div_log_two_mul_sq_tvDistVec_le_logb_sub_shannonEntropyBits`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory

/-! ### 1. Base-2 Shannon Entropy and Mutual Information -/

section BaseTwoInformation

/-- Base-$2$ Shannon entropy $H(p) = H_{\mathbb{R}}(p) / \ln 2$ (in bits) of a probability mass
function `p` on a finite type `X`. -/
def shannonEntropyBits {X : Type*} [Fintype X] (p : PMF X) : ℝ :=
  pmfShannonEntropyReal p / Real.log 2

/-- Unfolding formula for `shannonEntropyBits`. -/
lemma shannonEntropyBits_def {X : Type*} [Fintype X] (p : PMF X) :
    shannonEntropyBits p = pmfShannonEntropyReal p / Real.log 2 := by
  rfl

/-- Base-$2$ Shannon entropy is nonnegative. -/
lemma shannonEntropyBits_nonneg {X : Type*} [Fintype X] (p : PMF X) :
    0 ≤ shannonEntropyBits p :=
  div_nonneg (pmfShannonEntropyReal_nonneg p) (Real.log_pos one_lt_two).le

/-- Base-$2$ Shannon entropy of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem shannonEntropyBits_pure {X : Type*} [Fintype X] (a : X) :
    shannonEntropyBits (PMF.pure a) = 0 := by
  simp [shannonEntropyBits_def]

/-- Base-$2$ Shannon entropy vanishes if and only if `p` is a Dirac point mass. -/
@[simp, grind =]
theorem shannonEntropyBits_eq_zero_iff {X : Type*} [Fintype X] (p : PMF X) :
    shannonEntropyBits p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  rw [shannonEntropyBits_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    pmfShannonEntropyReal_eq_zero_iff]

/-- Base-$2$ Shannon entropy on a finite type `X` is at most $\log_2 |X|$. -/
theorem shannonEntropyBits_le_logb_card {X : Type*} [Fintype X] (p : PMF X) :
    shannonEntropyBits p ≤ Real.logb 2 (Fintype.card X) := by
  rw [shannonEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p)
    (Real.log_pos one_lt_two).le

/-- The uniform distribution on a nonempty finite type `X` has base-$2$ entropy $\log_2 |X|$. -/
theorem shannonEntropyBits_uniformFintype (X : Type*) [Fintype X] [Nonempty X] :
    shannonEntropyBits (PMF.uniformFintype X) = Real.logb 2 (Fintype.card X) := by
  rw [shannonEntropyBits_def, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Real.logb]

/-- Base-$2$ Shannon entropy equals $\log_2 |X|$ if and only if `p` is uniform on `X`. -/
theorem shannonEntropyBits_eq_logb_card_iff {X : Type*} [Fintype X] [Nonempty X] (p : PMF X) :
    shannonEntropyBits p = Real.logb 2 (Fintype.card X) ↔ p = PMF.uniformFintype X := by
  rw [shannonEntropyBits_def, Real.logb,
    div_left_inj₀ (Real.log_pos one_lt_two).ne',
    pmfShannonEntropyReal_eq_log_card_iff]

/-- Sum-of-terms representation $H(p) = \sum_{x \in X} -p(x) \log_2 p(x)$. -/
theorem shannonEntropyBits_eq_sum_neg_mul_logb {X : Type*} [Fintype X] (p : PMF X) :
    shannonEntropyBits p = ∑ x : X, -(p x).toReal * Real.logb 2 (p x).toReal := by
  rw [shannonEntropyBits_def, pmfShannonEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb, mul_div_assoc]

/-- **Intermediate-value realization of base-2 Shannon entropy**: for `1 ≤ n`, every target
entropy `h ∈ [0, \log_2 n]` is attained by a probability mass function on `Fin n`. -/
theorem exists_pmf_shannonEntropyBits_eq {n : ℕ} (hn : 1 ≤ n)
    {h : ℝ} (hh : h ∈ Set.Icc 0 (Real.logb 2 n)) :
    ∃ p : PMF (Fin n), shannonEntropyBits p = h := by
  have _hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let x₀ : Fin n := ⟨0, hn⟩
  let u : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hu0 : ∀ t : ℝ, 0 ≤ u t := fun t ↦ le_max_left _ _
  have hu1 : ∀ t : ℝ, u t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_right _ _)
  let a : ℝ → ℝ≥0 := fun t ↦ ⟨1 - u t, sub_nonneg.mpr (hu1 t)⟩
  let b : ℝ → ℝ≥0 := fun t ↦ ⟨u t, hu0 t⟩
  have hab : ∀ t : ℝ, a t + b t = 1 := fun t ↦ Subtype.ext (sub_add_cancel 1 (u t))
  let q : ℝ → PMF (Fin n) :=
    fun t ↦ (PMF.pure x₀).mix (hab t) (PMF.uniformFintype (Fin n))
  let φ : ℝ → ℝ := fun t ↦ shannonEntropyBits (q t)
  have hφ0 : φ 0 = 0 := by
    have hq0 : q 0 = PMF.pure x₀ := by
      ext x
      have ha0 : a 0 = 1 := Subtype.ext (by simp [a, u])
      have hb0 : b 0 = 0 := Subtype.ext (by simp [b, u])
      rw [PMF.mix_apply, ha0, hb0]
      simp
    simp only [φ, hq0, shannonEntropyBits_pure]
  have hφ1 : φ 1 = Real.logb 2 n := by
    have hq1 : q 1 = PMF.uniformFintype (Fin n) := by
      ext x
      have ha1 : a 1 = 0 := Subtype.ext (by simp [a, u])
      have hb1 : b 1 = 1 := Subtype.ext (by simp [b, u])
      rw [PMF.mix_apply, ha1, hb1]
      simp
    have hu := shannonEntropyBits_uniformFintype (Fin n)
    rw [Fintype.card_fin] at hu
    simpa [φ, hq1] using hu
  have hcont : Continuous φ := by
    have hcoord : ∀ x : Fin n,
        Continuous (fun t : ℝ ↦ (q t x).toReal) := fun x ↦ by
      have heq : (fun t : ℝ ↦ (q t x).toReal) =
          fun t ↦ (1 - u t) * (PMF.pure x₀ x).toReal +
            u t * (PMF.uniformFintype (Fin n) x).toReal := by
        funext t
        rw [PMF.mix_apply, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
        rfl
      rw [heq]
      have hu_cont : Continuous u := continuous_const.max (continuous_id.min continuous_const)
      exact ((continuous_const.sub hu_cont).mul continuous_const).add
        (hu_cont.mul continuous_const)
    have hsum : Continuous (fun t : ℝ ↦ pmfShannonEntropyReal (q t)) := by
      simp_rw [pmfShannonEntropyReal_def]
      have hterm : ∀ x ∈ (Finset.univ : Finset (Fin n)),
          Continuous (fun t : ℝ ↦ Real.negMulLog (q t x).toReal) :=
        fun x _ ↦ Real.continuous_negMulLog.comp (hcoord x)
      fun_prop
    exact hsum.div_const (Real.log 2)
  have hmem : h ∈ Set.Icc (φ 0) (φ 1) := by rwa [hφ0, hφ1]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
  exact ⟨q t, ht⟩

/-- **Base-$2$ Pinsker bound against the uniform distribution**: for a nonempty finite alphabet
`Fin n` and `p : PMF (Fin n)`,
`(2 / Real.log 2) * d_TV(p, u)^2 ≤ log_2 n - H(p)`. -/
theorem two_div_log_two_mul_sq_tvDistVec_le_logb_sub_shannonEntropyBits
    {n : ℕ} [NeZero n] (p : PMF (Fin n)) :
    (2 / Real.log 2) * (tvDistVec p.toProbDist (PMF.uniformFintype (Fin n)).toProbDist) ^ 2 ≤
      Real.logb 2 n - shannonEntropyBits p := by
  let _ : MeasurableSpace (Fin n) := ⊤
  have _ : MeasurableSingletonClass (Fin n) := ⟨fun _ ↦ trivial⟩
  let u : PMF (Fin n) := PMF.uniformFintype (Fin n)
  have hu_cross : pmfCrossEntropy p u = ENNReal.ofReal (Real.log n) := by
    rw [pmfCrossEntropy_fintype (p := p) (q := u) (by simp [u])]
    congr 1
    have hterm : ∀ x : Fin n, -(p x).toReal * Real.log (u x).toReal =
        (p x).toReal * Real.log n := fun x ↦ by
      have hux : (u x).toReal = (n : ℝ)⁻¹ := by
        simp [u, PMF.uniformFintype_apply, Fintype.card_fin]
      rw [hux, Real.log_inv]
      ring
    simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
  have hdecomp := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p u
  have hkl_ne_top : klDiv p.toMeasure u.toMeasure ≠ ⊤ := by
    intro htop
    have hcr_top : pmfCrossEntropy p u = ⊤ := by rw [hdecomp, htop, add_top]
    rw [hu_cross] at hcr_top
    exact ENNReal.ofReal_ne_top hcr_top
  have hkl_toReal : (klDiv p.toMeasure u.toMeasure).toReal =
      Real.log n - pmfShannonEntropyReal p := by
    have hlog_nn : 0 ≤ Real.log n := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
      exact Real.log_nonneg hn1
    have hcr_toReal := congrArg ENNReal.toReal hdecomp
    rw [hu_cross, ENNReal.toReal_ofReal hlog_nn,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_ne_top,
      ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p)] at hcr_toReal
    linarith
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := p.toMeasure) (ν := u.toMeasure)
  have htv_eq : 2 * tvDistVec p.toProbDist u.toProbDist = tvDist p.toMeasure u.toMeasure := by
    have h := two_mul_tvDistVec_eq_tvDist p.isProbDist_toProbDist u.isProbDist_toProbDist
    simpa only [PMF.toPMF_toProbDist] using h
  have hp_real : (tvDist p.toMeasure u.toMeasure) ^ 2 ≤
      2 * (klDiv p.toMeasure u.toMeasure).toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl_ne_top) hpinsker
    have htv_toReal :
        tvDist p.toMeasure u.toMeasure = (etvDist p.toMeasure u.toMeasure).toReal := by
      have h := congrArg ENNReal.toReal (ofReal_tvDist p.toMeasure u.toMeasure)
      rwa [ENNReal.toReal_ofReal tvDist_nonneg] at h
    rw [ENNReal.toReal_pow, ← htv_toReal, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hle
    exact hle
  rw [← htv_eq, hkl_toReal] at hp_real
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnat : 2 * (tvDistVec p.toProbDist u.toProbDist) ^ 2 ≤
      Real.log n - pmfShannonEntropyReal p := by linarith
  have hdiv := div_le_div_of_nonneg_right hnat hlog2.le
  rw [sub_div, ← Real.logb, ← shannonEntropyBits_def] at hdiv
  calc (2 / Real.log 2) * (tvDistVec p.toProbDist u.toProbDist) ^ 2
      = (2 * (tvDistVec p.toProbDist u.toProbDist) ^ 2) / Real.log 2 := by ring
    _ ≤ Real.logb 2 n - shannonEntropyBits p := hdiv

/-- Base-$2$ mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ (in bits) of a joint
probability mass function `p` on `X × Y`. -/
def mutualInfoBits {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF (X × Y)) : ℝ :=
  shannonEntropyBits (p.map Prod.fst) + shannonEntropyBits (p.map Prod.snd) -
    shannonEntropyBits p

/-- Unfolding formula for `mutualInfoBits`. -/
lemma mutualInfoBits_def {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    mutualInfoBits p = shannonEntropyBits (p.map Prod.fst) +
      shannonEntropyBits (p.map Prod.snd) - shannonEntropyBits p := by
  rfl

/-- Base-$2$ mutual information equals `(mutualInfo p.toMeasure).toReal / Real.log 2`. -/
theorem mutualInfoBits_eq_toReal_mutualInfo_div_log_two {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF (X × Y)) :
    mutualInfoBits p = (mutualInfo p.toMeasure).toReal / Real.log 2 := by
  have hfst : p.toMeasure.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map Prod.fst p measurable_fst]
  have hsnd : p.toMeasure.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd p measurable_snd]
  rw [mutualInfoBits_def, shannonEntropyBits_def, shannonEntropyBits_def, shannonEntropyBits_def,
    toReal_mutualInfo_eq p.toMeasure, hfst, hsnd, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
  ring

/-- Base-$2$ mutual information is nonnegative. -/
theorem mutualInfoBits_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    0 ≤ mutualInfoBits p := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [mutualInfoBits_eq_toReal_mutualInfo_div_log_two]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Mutual information is bounded above by the first marginal entropy $H(X)$. -/
theorem mutualInfoBits_le_left {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    mutualInfoBits p ≤ shannonEntropyBits (p.map Prod.fst) := by
  have hsnd : shannonEntropyBits (p.map Prod.snd) ≤ shannonEntropyBits p := by
    rw [shannonEntropyBits_def, shannonEntropyBits_def]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p Prod.snd)
      (Real.log_pos one_lt_two).le
  rw [mutualInfoBits_def]
  linarith

/-- Mutual information is bounded above by the second marginal entropy $H(Y)$. -/
theorem mutualInfoBits_le_right {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    mutualInfoBits p ≤ shannonEntropyBits (p.map Prod.snd) := by
  have hfst : shannonEntropyBits (p.map Prod.fst) ≤ shannonEntropyBits p := by
    rw [shannonEntropyBits_def, shannonEntropyBits_def]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p Prod.fst)
      (Real.log_pos one_lt_two).le
  rw [mutualInfoBits_def]
  linarith

/-- Mutual information of an independent product distribution `p.prod q` vanishes. -/
@[simp, grind =]
theorem mutualInfoBits_prod {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (q : PMF Y) :
    mutualInfoBits (p.prod q) = 0 := by
  classical
  have hfst : (p.prod q).map Prod.fst = p := by
    ext x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    calc ∑ a : X, ∑ b : Y, (if x = a then (p.prod q) (a, b) else 0)
        = ∑ b : Y, (p.prod q) (x, b) := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro a _ ha
              exact Finset.sum_eq_zero fun b _ ↦ by
                have hne : x ≠ a := ha.symm; simp [hne]
            · intro hx; exact absurd (Finset.mem_univ x) hx
      _ = p x * ∑ b : Y, q b := by
            simp_rw [PMF.prod_apply]; rw [← Finset.mul_sum]
      _ = p x := by
            have hq : ∑ b : Y, q b = 1 := by simpa [tsum_fintype] using q.tsum_coe
            rw [hq, mul_one]
  have hsnd : (p.prod q).map Prod.snd = q := by
    ext y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ b : Y, ∑ a : X, (if y = b then (p.prod q) (a, b) else 0)
        = ∑ a : X, (p.prod q) (a, y) := by
            rw [Finset.sum_eq_single y]
            · simp
            · intro b _ hb
              exact Finset.sum_eq_zero fun a _ ↦ by
                have hne : y ≠ b := hb.symm; simp [hne]
            · intro hy; exact absurd (Finset.mem_univ y) hy
      _ = (∑ a : X, p a) * q y := by
            simp_rw [PMF.prod_apply]; rw [← Finset.sum_mul]
      _ = q y := by
            have hp : ∑ a : X, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
            rw [hp, one_mul]
  rw [mutualInfoBits_def, hfst, hsnd, shannonEntropyBits_def, shannonEntropyBits_def,
    shannonEntropyBits_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hjoint : ∑ x : X, ∑ y : Y, Real.negMulLog ((p.prod q) (x, y)).toReal =
      (∑ x : X, Real.negMulLog (p x).toReal) +
        ∑ y : Y, Real.negMulLog (q y).toReal := by
    have hxy (x : X) (y : Y) :
        Real.negMulLog ((p.prod q) (x, y)).toReal =
          (q y).toReal * Real.negMulLog (p x).toReal +
            (p x).toReal * Real.negMulLog (q y).toReal := by
      rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hxy, Finset.sum_add_distrib]
    have h1 : ∑ x : X, ∑ y : Y, (q y).toReal * Real.negMulLog (p x).toReal =
        ∑ x : X, Real.negMulLog (p x).toReal := by
      simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one q, one_mul]
    have h2 : ∑ x : X, ∑ y : Y, (p x).toReal * Real.negMulLog (q y).toReal =
        ∑ y : Y, Real.negMulLog (q y).toReal := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
    rw [h1, h2]
  rw [hjoint]
  ring

end BaseTwoInformation

/-! ### 2. Finite-State Machines and Estimators -/

section Machines

/-- A time-invariant (possibly randomized) `S`-state finite-state machine consuming symbols from
alphabet `α`. -/
@[ext]
structure FiniteStateMachine (S : ℕ) (α : Type*) where
  /-- Initial memory state $s_{\mathrm{init}} \in [S]$. -/
  init : Fin S
  /-- Time-invariant Markov transition law given current state and input symbol. -/
  transition : Fin S → α → PMF (Fin S)

/-- An `S`-state entropy estimator on alphabet `Fin n`, assigning an estimate in `[0, \log_2 n]`
to every memory state. -/
@[ext]
structure EntropyEstimator (S n : ℕ) where
  /-- Underlying `S`-state finite-state machine over alphabet `Fin n`. -/
  machine : FiniteStateMachine S (Fin n)
  /-- Entropy estimate assigned to each state $s \in [S]$. -/
  estimate : Fin S → ℝ
  /-- Every state estimate lies in $[0, \log_2 n]$. -/
  estimate_mem : ∀ s : Fin S, estimate s ∈ Set.Icc 0 (Real.logb 2 n)

/-- An `S`-state mutual information estimator on paired alphabet `Fin n × Fin m`. -/
@[ext]
structure MutualInfoEstimator (S n m : ℕ) where
  /-- Underlying `S`-state finite-state machine over paired alphabet `Fin n × Fin m`. -/
  machine : FiniteStateMachine S (Fin n × Fin m)
  /-- Mutual information estimate assigned to each state $s \in [S]$. -/
  estimate : Fin S → ℝ

/-- Induced transition matrix on `Fin S` when a finite-state machine `M` is driven by i.i.d.
samples from `p : PMF α`. -/
def FiniteStateMachine.transMatrix {S : ℕ} {α : Type*} [Fintype α]
    (M : FiniteStateMachine S α) (p : PMF α) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun s s' ↦ ∑ x : α, (p x).toReal * (M.transition s x s').toReal

/-- Definitional unfolding of `FiniteStateMachine.transMatrix`. -/
lemma FiniteStateMachine.transMatrix_def {S : ℕ} {α : Type*} [Fintype α]
    (M : FiniteStateMachine S α) (p : PMF α) :
    M.transMatrix p =
      Matrix.of fun s s' ↦ ∑ x : α, (p x).toReal * (M.transition s x s').toReal := by
  rfl

/-- Entrywise evaluation of `FiniteStateMachine.transMatrix`. -/
@[simp, grind =]
lemma FiniteStateMachine.transMatrix_apply {S : ℕ} {α : Type*} [Fintype α]
    (M : FiniteStateMachine S α) (p : PMF α) (s s' : Fin S) :
    M.transMatrix p s s' = ∑ x : α, (p x).toReal * (M.transition s x s').toReal := by
  rfl

/-- The transition matrix induced by any input distribution `p` is row-stochastic. -/
theorem FiniteStateMachine.transMatrix_isStochasticMatrix {S : ℕ} {α : Type*} [Fintype α]
    (M : FiniteStateMachine S α) (p : PMF α) :
    IsStochasticMatrix (M.transMatrix p) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  simp only [FiniteStateMachine.transMatrix_apply]
  rw [Finset.sum_comm]
  calc ∑ x : α, ∑ s' : Fin S, (p x).toReal * (M.transition s x s').toReal
      = ∑ x : α, (p x).toReal * ∑ s' : Fin S, (M.transition s x s').toReal :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x : α, (p x).toReal :=
        Finset.sum_congr rfl fun x _ ↦ by rw [PMF.sum_toReal_eq_one (M.transition s x), mul_one]
    _ = 1 := PMF.sum_toReal_eq_one p

/-- Distribution of the memory state $M_t$ after `t` i.i.d. draws from `p : PMF α`. -/
def FiniteStateMachine.stateDist {S : ℕ} {α : Type*}
    (M : FiniteStateMachine S α) (p : PMF α) : ℕ → PMF (Fin S)
  | 0 => PMF.pure M.init
  | t + 1 => (M.stateDist p t).bind fun s ↦ p.bind (M.transition s)

/-- Initial state distribution at `t = 0`. -/
@[simp, grind =]
lemma FiniteStateMachine.stateDist_zero {S : ℕ} {α : Type*}
    (M : FiniteStateMachine S α) (p : PMF α) :
    M.stateDist p 0 = PMF.pure M.init := by
  rfl

/-- One-step Markov recursion for `FiniteStateMachine.stateDist`. -/
@[simp, grind =]
lemma FiniteStateMachine.stateDist_succ {S : ℕ} {α : Type*}
    (M : FiniteStateMachine S α) (p : PMF α) (t : ℕ) :
    M.stateDist p (t + 1) = (M.stateDist p t).bind fun s ↦ p.bind (M.transition s) := by
  rfl

/-- Matrix-power evolution of the state distribution vector:
`(M.stateDist p t).toProbDist = (PMF.pure M.init).toProbDist ᵥ* (M.transMatrix p) ^ t`. -/
theorem FiniteStateMachine.stateDist_toProbDist_eq_vecMul {S : ℕ} {α : Type*} [Fintype α]
    (M : FiniteStateMachine S α) (p : PMF α) (t : ℕ) :
    (M.stateDist p t).toProbDist = (PMF.pure M.init).toProbDist ᵥ* (M.transMatrix p) ^ t := by
  induction t with
  | zero =>
    rw [FiniteStateMachine.stateDist_zero, pow_zero, Matrix.vecMul_one]
  | succ t ih =>
    rw [FiniteStateMachine.stateDist_succ, pow_succ, ← Matrix.vecMul_vecMul, ← ih]
    ext s'
    simp only [PMF.toProbDist_apply, PMF.bind_apply, Matrix.vecMul, dotProduct,
      FiniteStateMachine.transMatrix_apply]
    rw [tsum_fintype, ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (by
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun x _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine congrArg ((M.stateDist p t s).toReal * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    exact ENNReal.toReal_mul

end Machines

/-! ### 3. Asymptotic Error Probability and Minimax Memory Complexity -/

section MinimaxComplexity

/-- Finite-time $\varepsilon$-error probability $\Pr(|\hat{H}(M_t) - H(p)| > \varepsilon)$
of an entropy estimator `est` on input distribution `p` at step `t`. -/
def EntropyEstimator.errProb {S n : ℕ} (est : EntropyEstimator S n)
    (p : PMF (Fin n)) (ε : ℝ) (t : ℕ) : ℝ :=
  by classical exact ∑ s : Fin S,
    if |est.estimate s - shannonEntropyBits p| > ε then
      ((est.machine.stateDist p t) s).toReal
    else 0

/-- Definitional unfolding of `EntropyEstimator.errProb`. -/
lemma EntropyEstimator.errProb_def {S n : ℕ} (est : EntropyEstimator S n)
    (p : PMF (Fin n)) (ε : ℝ) (t : ℕ) :
    est.errProb p ε t = by
      classical exact ∑ s : Fin S,
        if |est.estimate s - shannonEntropyBits p| > ε then
          ((est.machine.stateDist p t) s).toReal
        else 0 := by
  rfl

/-- Evaluation of `EntropyEstimator.errProb` for any `DecidablePred` instance. -/
lemma EntropyEstimator.errProb_eq_sum_ite {S n : ℕ} (est : EntropyEstimator S n)
    (p : PMF (Fin n)) (ε : ℝ) (t : ℕ)
    [DecidablePred (fun s : Fin S ↦ |est.estimate s - shannonEntropyBits p| > ε)] :
    est.errProb p ε t = ∑ s : Fin S,
      if |est.estimate s - shannonEntropyBits p| > ε then
        ((est.machine.stateDist p t) s).toReal
      else 0 := by
  rw [EntropyEstimator.errProb_def]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl

/-- Finite-time error probability is nonnegative. -/
lemma EntropyEstimator.errProb_nonneg {S n : ℕ} (est : EntropyEstimator S n)
    (p : PMF (Fin n)) (ε : ℝ) (t : ℕ) :
    0 ≤ est.errProb p ε t := by
  classical
  rw [EntropyEstimator.errProb_eq_sum_ite]
  exact Finset.sum_nonneg fun s _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Finite-time error probability is at most $1$. -/
lemma EntropyEstimator.errProb_le_one {S n : ℕ} (est : EntropyEstimator S n)
    (p : PMF (Fin n)) (ε : ℝ) (t : ℕ) :
    est.errProb p ε t ≤ 1 := by
  classical
  rw [EntropyEstimator.errProb_eq_sum_ite]
  refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
    (PMF.sum_toReal_eq_one (est.machine.stateDist p t))
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Worst-case asymptotic $\varepsilon$-error probability
$\mathsf{P_e}(f, \hat{H}, \varepsilon) = \sup_{p \in \Delta_n} \limsup_{t \to \infty}
\Pr(|\hat{H}(M_t) - H(p)| > \varepsilon)$. -/
def EntropyEstimator.worstCaseErrProb {S n : ℕ} (est : EntropyEstimator S n)
    (ε : ℝ) : ℝ :=
  ⨆ p : PMF (Fin n), Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop

/-- Definitional unfolding of `EntropyEstimator.worstCaseErrProb`. -/
lemma EntropyEstimator.worstCaseErrProb_def {S n : ℕ} (est : EntropyEstimator S n)
    (ε : ℝ) :
    est.worstCaseErrProb ε =
      ⨆ p : PMF (Fin n), Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop := by
  rfl

private lemma isCoboundedUnder_of_nonneg {u : ℕ → ℝ} (hu0 : ∀ t, 0 ≤ u t) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0) (Eventually.of_forall hu0)

private lemma isBoundedUnder_of_le_one {u : ℕ → ℝ} (hu1 : ∀ t, u t ≤ 1) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) u :=
  ⟨1, Filter.eventually_map.mpr (Eventually.of_forall hu1)⟩

private lemma limsup_errProb_bddAbove {u : ℕ → ℝ} (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) :
    0 ≤ Filter.limsup u Filter.atTop ∧ Filter.limsup u Filter.atTop ≤ 1 :=
  ⟨Filter.le_limsup_of_frequently_le (Eventually.of_forall hu0).frequently
      (isBoundedUnder_of_le_one hu1),
    Filter.limsup_le_of_le (isCoboundedUnder_of_nonneg hu0) (Eventually.of_forall hu1)⟩

/-- Worst-case asymptotic error probability is nonnegative. -/
lemma EntropyEstimator.worstCaseErrProb_nonneg {S n : ℕ} (est : EntropyEstimator S n)
    (ε : ℝ) :
    0 ≤ est.worstCaseErrProb ε := by
  rw [EntropyEstimator.worstCaseErrProb_def]
  rcases isEmpty_or_nonempty (PMF (Fin n)) with hEmpty | hNe
  · simp
  · exact le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun p ↦
      (limsup_errProb_bddAbove (est.errProb_nonneg p ε) (est.errProb_le_one p ε)).2⟩
      hNe.some (limsup_errProb_bddAbove (est.errProb_nonneg hNe.some ε)
        (est.errProb_le_one hNe.some ε)).1

/-- Worst-case asymptotic error probability is at most $1$. -/
lemma EntropyEstimator.worstCaseErrProb_le_one {S n : ℕ} (est : EntropyEstimator S n)
    (ε : ℝ) :
    est.worstCaseErrProb ε ≤ 1 := by
  rw [EntropyEstimator.worstCaseErrProb_def]
  rcases isEmpty_or_nonempty (PMF (Fin n)) with hEmpty | hNe
  · simp
  · exact ciSup_le fun p ↦
      (limsup_errProb_bddAbove (est.errProb_nonneg p ε) (est.errProb_le_one p ε)).2

/-- Every distribution's asymptotic error limsup is bounded by `worstCaseErrProb`. -/
lemma EntropyEstimator.limsup_errProb_le_worstCaseErrProb {S n : ℕ}
    (est : EntropyEstimator S n) (p : PMF (Fin n)) (ε : ℝ) :
    Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop ≤ est.worstCaseErrProb ε := by
  rw [EntropyEstimator.worstCaseErrProb_def]
  exact le_ciSup ⟨1, Set.forall_mem_range.2 fun q ↦
    (limsup_errProb_bddAbove (est.errProb_nonneg q ε) (est.errProb_le_one q ε)).2⟩ p

/-- Worst-case asymptotic error probability is antitone in the tolerance `ε`. -/
theorem EntropyEstimator.worstCaseErrProb_antitone {S n : ℕ} (est : EntropyEstimator S n) :
    Antitone est.worstCaseErrProb := by
  intro ε₁ ε₂ hε
  rw [EntropyEstimator.worstCaseErrProb_def, EntropyEstimator.worstCaseErrProb_def]
  rcases isEmpty_or_nonempty (PMF (Fin n)) with hEmpty | hNe
  · simp
  · refine ciSup_mono ⟨1, Set.forall_mem_range.2 fun p ↦
      (limsup_errProb_bddAbove (est.errProb_nonneg p ε₁) (est.errProb_le_one p ε₁)).2⟩ fun p ↦ ?_
    refine Filter.limsup_le_limsup (Eventually.of_forall fun t ↦ ?_)
      (isCoboundedUnder_of_nonneg (est.errProb_nonneg p ε₂))
      (isBoundedUnder_of_le_one (est.errProb_le_one p ε₁))
    classical
    rw [EntropyEstimator.errProb_eq_sum_ite, EntropyEstimator.errProb_eq_sum_ite]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt hε h2) h1
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Finite-time $\varepsilon$-error probability $\Pr(|\hat{I}(M_t) - I(X; Y)| > \varepsilon)$
of a mutual information estimator `est` on joint law `p` at step `t`. -/
def MutualInfoEstimator.errProb {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (p : PMF (Fin n × Fin m)) (ε : ℝ) (t : ℕ) : ℝ :=
  by classical exact ∑ s : Fin S,
    if |est.estimate s - mutualInfoBits p| > ε then
      ((est.machine.stateDist p t) s).toReal
    else 0

/-- Definitional unfolding of `MutualInfoEstimator.errProb`. -/
lemma MutualInfoEstimator.errProb_def {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (p : PMF (Fin n × Fin m)) (ε : ℝ) (t : ℕ) :
    est.errProb p ε t = by
      classical exact ∑ s : Fin S,
        if |est.estimate s - mutualInfoBits p| > ε then
          ((est.machine.stateDist p t) s).toReal
        else 0 := by
  rfl

/-- Evaluation of `MutualInfoEstimator.errProb` for any `DecidablePred` instance. -/
lemma MutualInfoEstimator.errProb_eq_sum_ite {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (p : PMF (Fin n × Fin m)) (ε : ℝ) (t : ℕ)
    [DecidablePred (fun s : Fin S ↦ |est.estimate s - mutualInfoBits p| > ε)] :
    est.errProb p ε t = ∑ s : Fin S,
      if |est.estimate s - mutualInfoBits p| > ε then
        ((est.machine.stateDist p t) s).toReal
      else 0 := by
  rw [MutualInfoEstimator.errProb_def]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl

/-- Finite-time mutual-information error probability is nonnegative. -/
lemma MutualInfoEstimator.errProb_nonneg {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (p : PMF (Fin n × Fin m)) (ε : ℝ) (t : ℕ) :
    0 ≤ est.errProb p ε t := by
  classical
  rw [MutualInfoEstimator.errProb_eq_sum_ite]
  exact Finset.sum_nonneg fun s _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Finite-time mutual-information error probability is at most $1$. -/
lemma MutualInfoEstimator.errProb_le_one {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (p : PMF (Fin n × Fin m)) (ε : ℝ) (t : ℕ) :
    est.errProb p ε t ≤ 1 := by
  classical
  rw [MutualInfoEstimator.errProb_eq_sum_ite]
  refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
    (PMF.sum_toReal_eq_one (est.machine.stateDist p t))
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Worst-case asymptotic $\varepsilon$-error probability of a mutual information estimator. -/
def MutualInfoEstimator.worstCaseErrProb {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (ε : ℝ) : ℝ :=
  ⨆ p : PMF (Fin n × Fin m), Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop

/-- Definitional unfolding of `MutualInfoEstimator.worstCaseErrProb`. -/
lemma MutualInfoEstimator.worstCaseErrProb_def {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (ε : ℝ) :
    est.worstCaseErrProb ε =
      ⨆ p : PMF (Fin n × Fin m), Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop := by
  rfl

/-- Worst-case mutual-information error probability is nonnegative. -/
lemma MutualInfoEstimator.worstCaseErrProb_nonneg {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (ε : ℝ) :
    0 ≤ est.worstCaseErrProb ε := by
  rw [MutualInfoEstimator.worstCaseErrProb_def]
  rcases isEmpty_or_nonempty (PMF (Fin n × Fin m)) with hEmpty | hNe
  · simp
  · exact le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun p ↦
      (limsup_errProb_bddAbove (est.errProb_nonneg p ε) (est.errProb_le_one p ε)).2⟩
      hNe.some (limsup_errProb_bddAbove (est.errProb_nonneg hNe.some ε)
        (est.errProb_le_one hNe.some ε)).1

/-- Worst-case mutual-information error probability is at most $1$. -/
lemma MutualInfoEstimator.worstCaseErrProb_le_one {S n m : ℕ} (est : MutualInfoEstimator S n m)
    (ε : ℝ) :
    est.worstCaseErrProb ε ≤ 1 := by
  rw [MutualInfoEstimator.worstCaseErrProb_def]
  rcases isEmpty_or_nonempty (PMF (Fin n × Fin m)) with hEmpty | hNe
  · simp
  · exact ciSup_le fun p ↦
      (limsup_errProb_bddAbove (est.errProb_nonneg p ε) (est.errProb_le_one p ε)).2

/-- Every joint law's asymptotic error limsup is bounded by `worstCaseErrProb`. -/
lemma MutualInfoEstimator.limsup_errProb_le_worstCaseErrProb {S n m : ℕ}
    (est : MutualInfoEstimator S n m) (p : PMF (Fin n × Fin m)) (ε : ℝ) :
    Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop ≤ est.worstCaseErrProb ε := by
  rw [MutualInfoEstimator.worstCaseErrProb_def]
  exact le_ciSup ⟨1, Set.forall_mem_range.2 fun q ↦
    (limsup_errProb_bddAbove (est.errProb_nonneg q ε) (est.errProb_le_one q ε)).2⟩ p

/-- Worst-case mutual-information error probability is antitone in the tolerance `ε`. -/
theorem MutualInfoEstimator.worstCaseErrProb_antitone {S n m : ℕ}
    (est : MutualInfoEstimator S n m) :
    Antitone est.worstCaseErrProb := by
  intro ε₁ ε₂ hε
  rw [MutualInfoEstimator.worstCaseErrProb_def, MutualInfoEstimator.worstCaseErrProb_def]
  rcases isEmpty_or_nonempty (PMF (Fin n × Fin m)) with hEmpty | hNe
  · simp
  · refine ciSup_mono ⟨1, Set.forall_mem_range.2 fun p ↦
      (limsup_errProb_bddAbove (est.errProb_nonneg p ε₁) (est.errProb_le_one p ε₁)).2⟩ fun p ↦ ?_
    refine Filter.limsup_le_limsup (Eventually.of_forall fun t ↦ ?_)
      (isCoboundedUnder_of_nonneg (est.errProb_nonneg p ε₂))
      (isBoundedUnder_of_le_one (est.errProb_le_one p ε₁))
    classical
    rw [MutualInfoEstimator.errProb_eq_sum_ite, MutualInfoEstimator.errProb_eq_sum_ite]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt hε h2) h1
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Minimax memory complexity $S^*(n, \varepsilon, \delta)$: the least positive integer `S`
admitting an `S`-state entropy estimator on `Fin n` with worst-case asymptotic `ε`-error
probability at most `δ` (returns `0` when the feasible set is empty). -/
def minimaxEntropyStates (n : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n, est.worstCaseErrProb ε ≤ δ}

/-- Definitional unfolding of `minimaxEntropyStates`. -/
lemma minimaxEntropyStates_def (n : ℕ) (ε δ : ℝ) :
    minimaxEntropyStates n ε δ =
      sInf {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n, est.worstCaseErrProb ε ≤ δ} := by
  rfl

/-- Upper bound on `minimaxEntropyStates` from any feasible estimator. -/
theorem minimaxEntropyStates_le_of_exists {S n : ℕ} {ε δ : ℝ} (hS : 0 < S)
    (h : ∃ est : EntropyEstimator S n, est.worstCaseErrProb ε ≤ δ) :
    minimaxEntropyStates n ε δ ≤ S :=
  Nat.sInf_le ⟨hS, h⟩

/-- Attainment witness for `minimaxEntropyStates` when the feasible set is nonempty. -/
theorem minimaxEntropyStates_spec {n : ℕ} {ε δ : ℝ}
    (hne : {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n,
      est.worstCaseErrProb ε ≤ δ}.Nonempty) :
    0 < minimaxEntropyStates n ε δ ∧
      ∃ est : EntropyEstimator (minimaxEntropyStates n ε δ) n,
        est.worstCaseErrProb ε ≤ δ :=
  Nat.sInf_mem hne

/-- Monotonicity of `minimaxEntropyStates` in the accuracy tolerance `ε` when feasible at `ε₁`. -/
theorem minimaxEntropyStates_antitone_eps {n : ℕ} {ε₁ ε₂ δ : ℝ} (hε : ε₁ ≤ ε₂)
    (hne : {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n,
      est.worstCaseErrProb ε₁ ≤ δ}.Nonempty) :
    minimaxEntropyStates n ε₂ δ ≤ minimaxEntropyStates n ε₁ δ := by
  obtain ⟨hS, est, hest⟩ := minimaxEntropyStates_spec hne
  exact minimaxEntropyStates_le_of_exists hS ⟨est, (est.worstCaseErrProb_antitone hε).trans hest⟩

/-- Monotonicity of `minimaxEntropyStates` in the failure probability `δ` when feasible at `δ₁`. -/
theorem minimaxEntropyStates_antitone_delta {n : ℕ} {ε δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hne : {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n,
      est.worstCaseErrProb ε ≤ δ₁}.Nonempty) :
    minimaxEntropyStates n ε δ₂ ≤ minimaxEntropyStates n ε δ₁ := by
  obtain ⟨hS, est, hest⟩ := minimaxEntropyStates_spec hne
  exact minimaxEntropyStates_le_of_exists hS ⟨est, hest.trans hδ⟩

/-- When `1 ≤ n`, `Real.logb 2 n / 2 ≤ ε`, and `0 ≤ δ`, a trivial $1$-state estimator
outputting `(Real.logb 2 n) / 2` achieves zero error everywhere, so
`minimaxEntropyStates n ε δ = 1`. -/
theorem minimaxEntropyStates_eq_one_of_half_logb_le {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : Real.logb 2 n / 2 ≤ ε) (hδ : 0 ≤ δ) :
    minimaxEntropyStates n ε δ = 1 := by
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  set c : ℝ := Real.logb 2 n / 2 with hc_def
  have hc_mem : c ∈ Set.Icc 0 (Real.logb 2 n) := ⟨by linarith [hc_def], by linarith [hc_def]⟩
  let est : EntropyEstimator 1 n :=
    { machine := ⟨0, fun _ _ ↦ PMF.pure 0⟩
      estimate := fun _ ↦ c
      estimate_mem := fun _ ↦ hc_mem }
  have herr0 : ∀ (p : PMF (Fin n)) (t : ℕ), est.errProb p ε t = 0 := by
    intro p t
    classical
    rw [EntropyEstimator.errProb_eq_sum_ite]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hp0 : 0 ≤ shannonEntropyBits p := shannonEntropyBits_nonneg p
    have hp1 : shannonEntropyBits p ≤ Real.logb 2 n := by
      simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card p
    have hnot : ¬ (|est.estimate s - shannonEntropyBits p| > ε) := by
      rw [not_lt]
      have habs : |c - shannonEntropyBits p| ≤ c :=
        abs_le.mpr ⟨by linarith [hc_def], by linarith [hc_def]⟩
      exact habs.trans hε
    simp [hnot]
  have hwc : est.worstCaseErrProb ε = 0 := by
    rw [EntropyEstimator.worstCaseErrProb_def]
    have hlim : ∀ p : PMF (Fin n),
        Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop = 0 := fun p ↦ by
      simp_rw [herr0 p]
      exact Filter.limsup_const (0 : ℝ)
    simp_rw [hlim]
    have _hne : Nonempty (PMF (Fin n)) := ⟨PMF.pure ⟨0, hn⟩⟩
    exact ciSup_const
  have hmem : 1 ∈ {S : ℕ | 0 < S ∧ ∃ e : EntropyEstimator S n, e.worstCaseErrProb ε ≤ δ} :=
    ⟨Nat.one_pos, est, hwc.symm ▸ hδ⟩
  have hmin := Nat.sInf_mem ⟨1, hmem⟩
  exact le_antisymm (Nat.sInf_le hmem) hmin.1

/-- When `1 ≤ δ`, any $1$-state estimator achieves worst-case error probability at most `δ`,
so `minimaxEntropyStates n ε δ = 1`. -/
theorem minimaxEntropyStates_eq_one_of_one_le_delta (n : ℕ) {ε δ : ℝ} (hδ : 1 ≤ δ) :
    minimaxEntropyStates n ε δ = 1 := by
  let est : EntropyEstimator 1 n :=
    { machine := ⟨0, fun _ _ ↦ PMF.pure 0⟩
      estimate := fun _ ↦ 0
      estimate_mem := fun _ ↦ ⟨le_rfl, by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · exact Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero hn)⟩ }
  have hmem : 1 ∈ {S : ℕ | 0 < S ∧ ∃ e : EntropyEstimator S n, e.worstCaseErrProb ε ≤ δ} :=
    ⟨Nat.one_pos, est, (est.worstCaseErrProb_le_one ε).trans hδ⟩
  have hmin := Nat.sInf_mem ⟨1, hmem⟩
  exact le_antisymm (Nat.sInf_le hmem) hmin.1

/-- Minimax memory complexity $S_{\mathrm{MI}}^*(n, m, \varepsilon, \delta)$: the least positive
integer `S` admitting an `S`-state mutual information estimator on `Fin n × Fin m` with worst-case
asymptotic `ε`-error probability at most `δ` (returns `0` when the feasible set is empty). -/
def minimaxMutualInfoStates (n m : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S n m, est.worstCaseErrProb ε ≤ δ}

/-- Definitional unfolding of `minimaxMutualInfoStates`. -/
lemma minimaxMutualInfoStates_def (n m : ℕ) (ε δ : ℝ) :
    minimaxMutualInfoStates n m ε δ =
      sInf {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S n m, est.worstCaseErrProb ε ≤ δ} := by
  rfl

/-- Upper bound on `minimaxMutualInfoStates` from any feasible estimator. -/
theorem minimaxMutualInfoStates_le_of_exists {S n m : ℕ} {ε δ : ℝ} (hS : 0 < S)
    (h : ∃ est : MutualInfoEstimator S n m, est.worstCaseErrProb ε ≤ δ) :
    minimaxMutualInfoStates n m ε δ ≤ S :=
  Nat.sInf_le ⟨hS, h⟩

/-- Attainment witness for `minimaxMutualInfoStates` when the feasible set is nonempty. -/
theorem minimaxMutualInfoStates_spec {n m : ℕ} {ε δ : ℝ}
    (hne : {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S n m,
      est.worstCaseErrProb ε ≤ δ}.Nonempty) :
    0 < minimaxMutualInfoStates n m ε δ ∧
      ∃ est : MutualInfoEstimator (minimaxMutualInfoStates n m ε δ) n m,
        est.worstCaseErrProb ε ≤ δ :=
  Nat.sInf_mem hne

/-- Monotonicity of `minimaxMutualInfoStates` in `ε` when feasible at `ε₁`. -/
theorem minimaxMutualInfoStates_antitone_eps {n m : ℕ} {ε₁ ε₂ δ : ℝ} (hε : ε₁ ≤ ε₂)
    (hne : {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S n m,
      est.worstCaseErrProb ε₁ ≤ δ}.Nonempty) :
    minimaxMutualInfoStates n m ε₂ δ ≤ minimaxMutualInfoStates n m ε₁ δ := by
  obtain ⟨hS, est, hest⟩ := minimaxMutualInfoStates_spec hne
  exact minimaxMutualInfoStates_le_of_exists hS ⟨est, (est.worstCaseErrProb_antitone hε).trans hest⟩

/-- Monotonicity of `minimaxMutualInfoStates` in `δ` when feasible at `δ₁`. -/
theorem minimaxMutualInfoStates_antitone_delta {n m : ℕ} {ε δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hne : {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S n m,
      est.worstCaseErrProb ε ≤ δ₁}.Nonempty) :
    minimaxMutualInfoStates n m ε δ₂ ≤ minimaxMutualInfoStates n m ε δ₁ := by
  obtain ⟨hS, est, hest⟩ := minimaxMutualInfoStates_spec hne
  exact minimaxMutualInfoStates_le_of_exists hS ⟨est, hest.trans hδ⟩

/-- When `1 ≤ n`, `1 ≤ m`, `min (Real.logb 2 n) (Real.logb 2 m) / 2 ≤ ε`, and `0 ≤ δ`, a
$1$-state constant estimator achieves zero error, so `minimaxMutualInfoStates n m ε δ = 1`. -/
theorem minimaxMutualInfoStates_eq_one_of_half_min_logb_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε δ : ℝ} (hε : min (Real.logb 2 n) (Real.logb 2 m) / 2 ≤ ε) (hδ : 0 ≤ δ) :
    minimaxMutualInfoStates n m ε δ = 1 := by
  set c : ℝ := min (Real.logb 2 n) (Real.logb 2 m) / 2 with hc_def
  let est : MutualInfoEstimator 1 n m :=
    { machine := ⟨0, fun _ _ ↦ PMF.pure 0⟩
      estimate := fun _ ↦ c }
  have herr0 : ∀ (p : PMF (Fin n × Fin m)) (t : ℕ), est.errProb p ε t = 0 := by
    intro p t
    classical
    rw [MutualInfoEstimator.errProb_eq_sum_ite]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hp0 : 0 ≤ mutualInfoBits p := mutualInfoBits_nonneg p
    have hpl : mutualInfoBits p ≤ Real.logb 2 n :=
      (mutualInfoBits_le_left p).trans (by
        simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card (p.map Prod.fst))
    have hpr : mutualInfoBits p ≤ Real.logb 2 m :=
      (mutualInfoBits_le_right p).trans (by
        simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card (p.map Prod.snd))
    have hp1 : mutualInfoBits p ≤ min (Real.logb 2 n) (Real.logb 2 m) := le_min hpl hpr
    have hnot : ¬ (|est.estimate s - mutualInfoBits p| > ε) := by
      rw [not_lt]
      have h1 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
      have h2 : 0 ≤ Real.logb 2 m := Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
      have hc0 : 0 ≤ c := by linarith [hc_def, le_min h1 h2]
      have habs : |c - mutualInfoBits p| ≤ c :=
        abs_le.mpr ⟨by linarith [hc_def], by linarith [hc_def]⟩
      exact habs.trans hε
    simp [hnot]
  have hwc : est.worstCaseErrProb ε = 0 := by
    rw [MutualInfoEstimator.worstCaseErrProb_def]
    have hlim : ∀ p : PMF (Fin n × Fin m),
        Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop = 0 := fun p ↦ by
      simp_rw [herr0 p]
      exact Filter.limsup_const (0 : ℝ)
    simp_rw [hlim]
    have _hne : Nonempty (PMF (Fin n × Fin m)) := ⟨PMF.pure (⟨0, hn⟩, ⟨0, hm⟩)⟩
    exact ciSup_const
  have hmem : 1 ∈ {S : ℕ | 0 < S ∧ ∃ e : MutualInfoEstimator S n m,
      e.worstCaseErrProb ε ≤ δ} :=
    ⟨Nat.one_pos, est, hwc.symm ▸ hδ⟩
  have hmin := Nat.sInf_mem ⟨1, hmem⟩
  exact le_antisymm (Nat.sInf_le hmem) hmin.1

/-- When `1 ≤ δ`, any $1$-state mutual information estimator satisfies `worstCaseErrProb ε ≤ δ`,
so `minimaxMutualInfoStates n m ε δ = 1`. -/
theorem minimaxMutualInfoStates_eq_one_of_one_le_delta (n m : ℕ) {ε δ : ℝ} (hδ : 1 ≤ δ) :
    minimaxMutualInfoStates n m ε δ = 1 := by
  let est : MutualInfoEstimator 1 n m :=
    { machine := ⟨0, fun _ _ ↦ PMF.pure 0⟩
      estimate := fun _ ↦ 0 }
  have hmem : 1 ∈ {S : ℕ | 0 < S ∧ ∃ e : MutualInfoEstimator S n m,
      e.worstCaseErrProb ε ≤ δ} :=
    ⟨Nat.one_pos, est, (est.worstCaseErrProb_le_one ε).trans hδ⟩
  have hmin := Nat.sInf_mem ⟨1, hmem⟩
  exact le_antisymm (Nat.sInf_le hmem) hmin.1

end MinimaxComplexity

end Papers.arxiv_2406_06312

end
