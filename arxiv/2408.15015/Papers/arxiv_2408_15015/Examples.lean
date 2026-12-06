module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.Duality
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import Papers.arxiv_2408_15015.StoppingBounds

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Numerical Examples, Smooth Generators, and Operating-Region Classification

Formalization of Section VI (`example: NAM`, `example: RAM`, Cases I and II, and smooth
arctangent NAM lower bounds for total-variation perception) of
`main.tex`. See `ExamplesTV` for the closed-form Blau–Michaeli
total-variation formula and `ExamplesWitnesses` for strict Case III operating-point witnesses.

## Main declarations
* `bernoulliPMF_toReal_true`, `bernoulliPMF_toReal_false`, `bernoulliPMF_ne_zero`,
  `bernoulliPMF_eq_iff`, `ber15`, `expectedDistortion_bernoulliPMF_hamming`,
  `expectedDistortion_bernoulliPMF_const_hamming`, `pmfFDivReal_fTV_bernoulliPMF`,
  `pmfFDiv_fTV_bernoulliPMF_le_iff`.
* `contDiffOn_fAlphaGen`, `contDiffOn_fJS`, `contDiffOn_mul_log`,
  `example_smooth_generators_spec`, `not_differentiableAt_fTV_one`,
  `rdpfReal_halfArctanTVApproxGen_mono`, `ber15_halfArctanTVApproxGen_bounds`.
* `rateDistortion_le_rdpfReal`, `rdpfReal_eq_rateDistortion_of_caseI`, `rdpfReal_eq_zero_iff`,
  `rdpfReal_pmfFDiv_eq_zero_iff`, `ber15_rdpfReal_pmfFDiv_eq_zero_iff_of_P_zero`,
  `ber15_rdpfReal_fTV_eq_zero_iff`.

## Source correspondence (`main.tex`)
* `\label{example: NAM}` (`lines 646–722`) and `\label{fig:NAMCasesExample}`:
  smoothness/convexity verification for all five generators (`fJS`, $x\log x$, $f_2$, $f_{-1}$,
  $f_{1/2}$), and general characterization of Cases I and II.
* `\label{example: RAM}` (`lines 726–803`): non-differentiability of `fTV` at `1` and the
  Case II linear threshold for `ber15`.
* Section VI-C (`lines 804–860`), `\label{fig:ComparisonTV}`:
  monotonicity in $n$ and specialization of `rdpfReal_halfArctanTVApproxGen_le_fTV` and the
  $1 / (n \pi)$ divergence error bounds to `n = 1, 10, 100`.

## Formalization notes
* The smooth arctangent TV approximation inherits the Section VI-C normalization repair from
  `Papers/arxiv-2408.15015/FDivergenceSmooth.lean` (`halfArctanTVApproxGen n` in place of
  unnormalized `arctanTVApproxGen n`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Bernoulli Source, Hamming Distortion, and Total-Variation Helpers -/

section BinarySetup

/-- Real probability `(bernoulliPMF p true).toReal = p` for `0 ≤ p ≤ 1`. -/
theorem bernoulliPMF_toReal_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p true).toReal = p := by
  rw [bernoulliPMF_apply_true hp0 hp1, ENNReal.toReal_ofReal hp0]

/-- Real probability `(bernoulliPMF p false).toReal = 1 - p` for `0 ≤ p ≤ 1`. -/
theorem bernoulliPMF_toReal_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p false).toReal = 1 - p := by
  rw [bernoulliPMF_apply_false hp0 hp1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Full support of `bernoulliPMF p` when `0 < p < 1`. -/
theorem bernoulliPMF_ne_zero {p : ℝ} (hp_pos : 0 < p) (hp_lt : p < 1) (b : Bool) :
    bernoulliPMF p b ≠ 0 :=
  (PMF.mem_support_iff (bernoulliPMF p) b).mp
    ((support_bernoulliPMF hp_pos hp_lt).symm ▸ Set.mem_univ b)

/-- Equality of a `PMF Bool` to `bernoulliPMF p` (`0 ≤ p ≤ 1`) holds iff their `true` masses
match. -/
theorem bernoulliPMF_eq_iff (q : PMF Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    q = bernoulliPMF p ↔ (q true).toReal = p := by
  refine ⟨fun h ↦ by rw [h, bernoulliPMF_toReal_true hp0 hp1], fun h ↦ ?_⟩
  ext b
  refine (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top b)
    ((bernoulliPMF p).apply_ne_top b)).mp ?_
  have hsum := q.sum_toReal_eq_one
  rw [Fintype.sum_bool] at hsum
  cases b
  · rw [bernoulliPMF_toReal_false hp0 hp1]; linarith
  · rw [bernoulliPMF_toReal_true hp0 hp1, h]

/-- Canonical Section VI source $\mathrm{Ber}(0.15)$ on `Bool`. -/
def ber15 : PMF Bool := bernoulliPMF (3 / 20)

/-- Definitional unfolding of `ber15`. -/
theorem ber15_def : ber15 = bernoulliPMF (3 / 20) := by rfl

/-- Mass assigned to `true` by `ber15`. -/
@[simp, grind =]
theorem ber15_apply_true : ber15 true = ENNReal.ofReal (3 / 20) :=
  bernoulliPMF_apply_true (by norm_num) (by norm_num)

/-- Mass assigned to `false` by `ber15`. -/
@[simp, grind =]
theorem ber15_apply_false : ber15 false = ENNReal.ofReal (17 / 20) := by
  rw [ber15_def, bernoulliPMF_apply_false (by norm_num) (by norm_num)]; norm_num

/-- Real probability `(ber15 true).toReal = 3 / 20`. -/
theorem ber15_toReal_true : (ber15 true).toReal = 3 / 20 := by
  rw [ber15_apply_true, ENNReal.toReal_ofReal (by norm_num)]

/-- Real probability `(ber15 false).toReal = 17 / 20`. -/
theorem ber15_toReal_false : (ber15 false).toReal = 17 / 20 := by
  rw [ber15_apply_false, ENNReal.toReal_ofReal (by norm_num)]

/-- Full support of `ber15` on `Bool`. -/
theorem ber15_ne_zero (b : Bool) : ber15 b ≠ 0 :=
  bernoulliPMF_ne_zero (by norm_num) (by norm_num) b

/-- Binary Hamming distortion of a channel `Q : DiscreteChannel Bool Bool` in terms of `p`, joint
mass `p * (Q true true).toReal`, and marginal
`(channelOutputPMF (bernoulliPMF p) Q true).toReal`. -/
theorem expectedDistortion_bernoulliPMF_hamming {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : DiscreteChannel Bool Bool) :
    expectedDistortion (bernoulliPMF p) Q (hammingDistortion Bool) =
      p + (channelOutputPMF (bernoulliPMF p) Q true).toReal -
        2 * (p * (Q true true).toReal) := by
  have hqt : (channelOutputPMF (bernoulliPMF p) Q true).toReal =
      p * (Q true true).toReal + (1 - p) * (Q false true).toReal := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, bernoulliPMF_toReal_true hp0 hp1,
      bernoulliPMF_toReal_false hp0 hp1]
  have hQt_sum := (Q true).sum_toReal_eq_one
  have hQf_sum := (Q false).sum_toReal_eq_one
  rw [Fintype.sum_bool] at hQt_sum hQf_sum
  have hpQt : p * (Q true true).toReal + p * (Q true false).toReal = p := by
    linear_combination p * hQt_sum
  rw [expectedDistortion_def, Fintype.sum_bool]
  simp only [Fintype.sum_bool, hammingDistortion_def, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true, mul_zero, mul_one, zero_add, add_zero, bernoulliPMF_toReal_true hp0 hp1,
    bernoulliPMF_toReal_false hp0 hp1]
  linarith

/-- Product-channel Hamming distortion of `fun _ ↦ q` for source `bernoulliPMF p`. -/
theorem expectedDistortion_bernoulliPMF_const_hamming {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : PMF Bool) :
    (∑ x : Bool, ∑ y : Bool,
        (bernoulliPMF p x).toReal * (q y).toReal * hammingDistortion Bool x y) =
      p + (1 - 2 * p) * (q true).toReal := by
  have hq_sum := q.sum_toReal_eq_one
  rw [Fintype.sum_bool] at hq_sum
  rw [Fintype.sum_bool]
  simp only [Fintype.sum_bool, hammingDistortion_def, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true, mul_zero, mul_one, zero_add, add_zero, bernoulliPMF_toReal_true hp0 hp1,
    bernoulliPMF_toReal_false hp0 hp1]
  rw [show (q false).toReal = 1 - (q true).toReal by linarith]
  ring

/-- Total-variation divergence between `bernoulliPMF p` and `q : PMF Bool` (`0 ≤ p ≤ 1`) equals
`|p - (q true).toReal|`. -/
theorem pmfFDivReal_fTV_bernoulliPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : PMF Bool) :
    pmfFDivReal fTV (bernoulliPMF p) q = |p - (q true).toReal| := by
  have hq_sum := q.sum_toReal_eq_one
  rw [Fintype.sum_bool] at hq_sum
  rw [pmfFDivReal_fTV, Fintype.sum_bool, bernoulliPMF_toReal_true hp0 hp1,
    bernoulliPMF_toReal_false hp0 hp1]
  have hqf : (q false).toReal = 1 - (q true).toReal := by linarith
  rw [hqf, show 1 - p - (1 - (q true).toReal) = -(p - (q true).toReal) by ring, abs_neg]
  ring

/-- Total-variation constraint `pmfFDiv fTV (bernoulliPMF p) q ≤ ENNReal.ofReal P` for
`0 ≤ p ≤ 1` and `0 ≤ P` holds iff `|p - (q true).toReal| ≤ P`. -/
theorem pmfFDiv_fTV_bernoulliPMF_le_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : PMF Bool)
    {P : ℝ} (hP : 0 ≤ P) :
    pmfFDiv fTV (bernoulliPMF p) q ≤ ENNReal.ofReal P ↔ |p - (q true).toReal| ≤ P := by
  rw [← ENNReal.ofReal_toReal (pmfFDiv_fTV_ne_top (bernoulliPMF p) q), ← pmfFDivReal_def,
    pmfFDivReal_fTV_bernoulliPMF hp0 hp1, ENNReal.ofReal_le_ofReal_iff hP]

end BinarySetup

/-! ### 2. Smoothness of Section VI Generators, TV Non-Differentiability, and Smooth Bounds -/

section SmoothGeneratorsAndTV

/-- The $\alpha$-divergence generator `fAlphaGen α` is $C^\infty$ (in fact $C^\omega$) on
$(0, \infty)$ for every $\alpha \in \mathbb{R}$ (in particular $\alpha \in \{2, -1, 1/2\}$). -/
theorem contDiffOn_fAlphaGen (α : ℝ) : ContDiffOn ℝ ⊤ (fAlphaGen α) (Set.Ioi 0) := by
  by_cases h0 : α = 0
  · subst h0
    have hfun : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ -Real.log x + x - 1) (Set.Ioi 0) :=
      (((contDiffOn_id.log fun _ hx ↦ ne_of_gt hx).neg).add contDiffOn_id).sub contDiffOn_const
    exact hfun.congr fun x _ ↦ fAlphaGen_zero x
  by_cases h1 : α = 1
  · subst h1
    have hfun : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x * Real.log x - x + 1) (Set.Ioi 0) :=
      ((contDiffOn_id.mul (contDiffOn_id.log fun _ hx ↦ ne_of_gt hx)).sub contDiffOn_id).add
        contDiffOn_const
    exact hfun.congr fun x _ ↦ fAlphaGen_one_left x
  have hfun : ContDiffOn ℝ ⊤
      (fun x : ℝ ↦ (x ^ α - α * x - (1 - α)) / (α * (α - 1))) (Set.Ioi 0) :=
    (((contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).sub
      (contDiffOn_const.mul contDiffOn_id)).sub contDiffOn_const).div_const _
  exact hfun.congr fun x _ ↦ fAlphaGen_of_ne h0 h1 x

/-- The KL generator `fun x ↦ x * Real.log x` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_mul_log : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x * Real.log x) (Set.Ioi 0) :=
  contDiffOn_id.mul (contDiffOn_id.log fun _ hx ↦ ne_of_gt hx)

/-- The Jensen–Shannon generator `fJS` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_fJS : ContDiffOn ℝ ⊤ fJS (Set.Ioi 0) := by
  have hxp1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x + 1) (Set.Ioi 0) := contDiffOn_id.add contDiffOn_const
  have hxp1_ne : ∀ x ∈ Set.Ioi (0 : ℝ), x + 1 ≠ 0 := fun _ hx ↦ by
    simp only [Set.mem_Ioi] at hx; linarith
  have hq1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioi 0) :=
    (contDiffOn_const.mul contDiffOn_id).div hxp1 hxp1_ne
  have hq1_ne : ∀ x ∈ Set.Ioi (0 : ℝ), 2 * x / (x + 1) ≠ 0 := fun _ hx ↦ by
    simp only [Set.mem_Ioi] at hx
    exact div_ne_zero (mul_ne_zero two_ne_zero hx.ne') (by linarith)
  have hq2 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 2 / (x + 1)) (Set.Ioi 0) :=
    contDiffOn_const.div hxp1 hxp1_ne
  have hq2_ne : ∀ x ∈ Set.Ioi (0 : ℝ), 2 / (x + 1) ≠ 0 := fun _ hx ↦ by
    simp only [Set.mem_Ioi] at hx
    exact div_ne_zero two_ne_zero (by linarith)
  have hfun : ContDiffOn ℝ ⊤
      (fun x : ℝ ↦ x * Real.log (2 * x / (x + 1)) + Real.log (2 / (x + 1))) (Set.Ioi 0) :=
    (contDiffOn_id.mul (hq1.log hq1_ne)).add (hq2.log hq2_ne)
  exact hfun.congr fun x _ ↦ fJS_def x

/-- Verification of convexity, unit normalization `f 1 = 0`, and $C^2$/$C^3$ smoothness on
$(0, \infty)$ for **all five** smooth generators in `\label{example: NAM}` and
`\label{example: RAM}`: Jensen–Shannon (`fJS`), KL ($x \log x$), Pearson $\chi^2$
(`fAlphaGen 2`), reverse $\chi^2$ / Neyman $\chi^2$ (`fAlphaGen (-1)`), and Hellinger
(`fAlphaGen (1 / 2)`). -/
theorem example_smooth_generators_spec :
    (∀ f ∈ ({fJS, (fun x : ℝ ↦ x * Real.log x), fAlphaGen 2, fAlphaGen (-1),
        fAlphaGen (1 / 2)} : Set (ℝ → ℝ)),
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
        ContDiffOn ℝ 2 f (Set.Ioi 0) ∧ ContDiffOn ℝ 3 f (Set.Ioi 0)) := by
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨convexOn_fJS, fJS_one, contDiffOn_fJS.of_le le_top, contDiffOn_fJS.of_le le_top⟩
  · exact ⟨convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0), by simp,
      contDiffOn_mul_log.of_le le_top, contDiffOn_mul_log.of_le le_top⟩
  · exact ⟨convexOn_fAlphaGen 2, fAlphaGen_apply_one 2,
      (contDiffOn_fAlphaGen 2).of_le le_top, (contDiffOn_fAlphaGen 2).of_le le_top⟩
  · exact ⟨convexOn_fAlphaGen (-1), fAlphaGen_apply_one (-1),
      (contDiffOn_fAlphaGen (-1)).of_le le_top, (contDiffOn_fAlphaGen (-1)).of_le le_top⟩
  · exact ⟨convexOn_fAlphaGen (1 / 2), fAlphaGen_apply_one (1 / 2),
      (contDiffOn_fAlphaGen (1 / 2)).of_le le_top, (contDiffOn_fAlphaGen (1 / 2)).of_le le_top⟩

/-- The total-variation generator `fTV` fails differentiability at `1`, explaining why NAM cannot
be applied directly to `pmfFDiv fTV` (`main.tex` lines 457–459, 801). -/
theorem not_differentiableAt_fTV_one : ¬ DifferentiableAt ℝ fTV 1 := by
  intro hdiff
  have hdiff' : DifferentiableAt ℝ fTV (0 + 1) := by simpa using hdiff
  have hshift : DifferentiableAt ℝ (fun x : ℝ ↦ x + 1) 0 := by fun_prop
  have hcomp : DifferentiableAt ℝ (fun x : ℝ ↦ 2 * fTV (x + 1)) 0 :=
    ((hdiff'.comp 0 hshift).const_mul 2)
  have heq : (fun x : ℝ ↦ 2 * fTV (x + 1)) = (abs : ℝ → ℝ) := by
    ext x; rw [fTV_def]; ring_nf
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Pointwise monotonicity of `halfArctanTVApproxGen n` in `n : ℕ`. -/
theorem halfArctanTVApproxGen_mono {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    halfArctanTVApproxGen m x ≤ halfArctanTVApproxGen n x := by
  rw [halfArctanTVApproxGen_def, halfArctanTVApproxGen_def, arctanTVApproxGen_def,
    arctanTVApproxGen_def]
  have hmn_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hpi : (0 : ℝ) < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hmul : (x - 1) * Real.arctan ((m : ℝ) * (x - 1)) ≤
      (x - 1) * Real.arctan ((n : ℝ) * (x - 1)) := by
    rcases le_total 0 (x - 1) with hx | hx
    · exact mul_le_mul_of_nonneg_left
        (Real.arctan_mono (mul_le_mul_of_nonneg_right hmn_r hx)) hx
    · exact mul_le_mul_of_nonpos_left
        (Real.arctan_mono (mul_le_mul_of_nonpos_right hmn_r hx)) hx
  have h2 : (2 / Real.pi) * (x - 1) * Real.arctan ((m : ℝ) * (x - 1)) ≤
      (2 / Real.pi) * (x - 1) * Real.arctan ((n : ℝ) * (x - 1)) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul hpi.le
  linarith

private lemma pmfFDivReal_halfArctanTVApproxGen_eq_sum {X : Type*} [Fintype X] {n : ℕ}
    (hn : 1 ≤ n) (p q : PMF X) :
    pmfFDiv (halfArctanTVApproxGen n) p q ≠ ⊤ ∧
      pmfFDivReal (halfArctanTVApproxGen n) p q =
        ∑ x : X, @ite ℝ (q x = 0) (Classical.propDecidable _)
          ((p x).toReal * (1 / 2 : ℝ))
          ((q x).toReal * halfArctanTVApproxGen n ((p x).toReal / (q x).toReal)) := by
  have hcont := (contDiff_halfArctanTVApproxGen n).continuous
  have h := pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe (convexOn_halfArctanTVApproxGen n)
    (halfArctanTVApproxGen_one n) (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (fRecessionSlope_halfArctanTVApproxGen hn) p q
  exact ⟨h.2.1, h.2.2⟩

/-- Monotonicity of `pmfFDiv` and `pmfFDivReal` for `halfArctanTVApproxGen n` in `n ≥ 1`. -/
theorem pmfFDiv_halfArctanTVApproxGen_mono {X : Type*} [Fintype X] {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (p q : PMF X) :
    pmfFDivReal (halfArctanTVApproxGen m) p q ≤ pmfFDivReal (halfArctanTVApproxGen n) p q ∧
      pmfFDiv (halfArctanTVApproxGen m) p q ≤ pmfFDiv (halfArctanTVApproxGen n) p q := by
  have hn : 1 ≤ n := hm.trans hmn
  obtain ⟨hm_fin, hm_sum⟩ := pmfFDivReal_halfArctanTVApproxGen_eq_sum hm p q
  obtain ⟨hn_fin, hn_sum⟩ := pmfFDivReal_halfArctanTVApproxGen_eq_sum hn p q
  have hle : pmfFDivReal (halfArctanTVApproxGen m) p q ≤
      pmfFDivReal (halfArctanTVApproxGen n) p q := by
    rw [hm_sum, hn_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hqx : q x = 0
    · rw [ite_eq_left hqx, ite_eq_left hqx]
    · rw [ite_eq_right hqx, ite_eq_right hqx]
      exact mul_le_mul_of_nonneg_left (halfArctanTVApproxGen_mono hmn _) ENNReal.toReal_nonneg
  refine ⟨hle, ?_⟩
  rw [← ENNReal.ofReal_toReal hm_fin, ← ENNReal.ofReal_toReal hn_fin, ← pmfFDivReal_def,
    ← pmfFDivReal_def]
  exact ENNReal.ofReal_le_ofReal hle

/-- Monotonicity of the smooth arctangent RDPF lower bounds in `n` for `1 ≤ m ≤ n`. -/
theorem rdpfReal_halfArctanTVApproxGen_mono {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d (pmfFDiv (halfArctanTVApproxGen n)) D P).Nonempty) :
    rdpfReal p_X d (pmfFDiv (halfArctanTVApproxGen m)) D P ≤
      rdpfReal p_X d (pmfFDiv (halfArctanTVApproxGen n)) D P :=
  rdpfReal_mono_div (fun p q ↦ (pmfFDiv_halfArctanTVApproxGen_mono hm hmn p q).2) hne

/-- Section VI-C (`lines 832–859`, `\label{fig:ComparisonTV}`) specialization to `ber15`,
`hammingDistortion Bool`, and `n ∈ {1, 10, 100}`: each `halfArctanTVApproxGen n` is $C^\infty$,
convex on `(0, ∞)` with `= 0` at `1`, achieves explicit uniform TV divergence closeness
`1 / (n * π)`, and monotonically lower-bounds
`rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P`. -/
theorem ber15_halfArctanTVApproxGen_bounds {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    (∀ n ∈ ({1, 10, 100} : Set ℕ),
      ContDiff ℝ ⊤ (halfArctanTVApproxGen n) ∧
        ConvexOn ℝ (Set.Ioi 0) (halfArctanTVApproxGen n) ∧
        halfArctanTVApproxGen n 1 = 0 ∧
        (∀ q : PMF Bool,
          0 ≤ pmfFDivReal fTV ber15 q - pmfFDivReal (halfArctanTVApproxGen n) ber15 q ∧
          pmfFDivReal fTV ber15 q - pmfFDivReal (halfArctanTVApproxGen n) ber15 q ≤
            1 / ((n : ℝ) * Real.pi))) ∧
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv (halfArctanTVApproxGen 1)) D P ≤
        rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv (halfArctanTVApproxGen 10)) D P ∧
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv (halfArctanTVApproxGen 10)) D P ≤
        rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv (halfArctanTVApproxGen 100)) D P ∧
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv (halfArctanTVApproxGen 100)) D P ≤
        rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P := by
  have hfeas_tv :
      (rdpfFeasibleSet ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P).Nonempty :=
    ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
      (pmfFDiv_self fTV_one ber15) hD hP⟩
  have hfeas_100 : (rdpfFeasibleSet ber15 (hammingDistortion Bool)
      (pmfFDiv (halfArctanTVApproxGen 100)) D P).Nonempty :=
    hfeas_tv.mono (rdpfFeasibleSet_mono_div
      (fun p q ↦ (pmfFDivReal_halfArctanTVApproxGen_le_fTV (by norm_num : 1 ≤ 100) p q).2) D P)
  have hfeas_10 : (rdpfFeasibleSet ber15 (hammingDistortion Bool)
      (pmfFDiv (halfArctanTVApproxGen 10)) D P).Nonempty :=
    hfeas_100.mono (rdpfFeasibleSet_mono_div
      (fun p q ↦ (pmfFDiv_halfArctanTVApproxGen_mono (by norm_num : 1 ≤ 10)
        (by norm_num : 10 ≤ 100) p q).2) D P)
  refine ⟨fun n hn ↦ ?_,
    rdpfReal_halfArctanTVApproxGen_mono (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 10) hfeas_10,
    rdpfReal_halfArctanTVApproxGen_mono (by norm_num : 1 ≤ 10) (by norm_num : 10 ≤ 100) hfeas_100,
    rdpfReal_halfArctanTVApproxGen_le_fTV (by norm_num : 1 ≤ 100) hfeas_tv⟩
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl <;> norm_num
  exact ⟨contDiff_halfArctanTVApproxGen n, convexOn_halfArctanTVApproxGen n,
    halfArctanTVApproxGen_one n, fun q ↦ tv_sub_pmfFDivReal_halfArctanTVApproxGen_le hn1 ber15 q⟩

end SmoothGeneratorsAndTV

/-! ### 3. Exact Characterization of Cases I, II, and III (`lines 715–722`) -/

section OperatingRegions

/-- Whenever `rdpfFeasibleSet p_X d div D P` is nonempty, the classical rate-distortion function
lower-bounds `rdpfReal p_X d div D P`. -/
theorem rateDistortion_le_rdpfReal {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ}
    {div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d div D P).Nonempty) :
    rateDistortion p_X d D ≤ rdpfReal p_X d div D P := by
  rw [le_rdpfReal_iff hne]
  intro Q hQ
  exact rateDistortion_le_of_mem_rdFeasibleChannels (mem_rdpfFeasibleSet_iff.mp hQ).1

/-- **Case I (`main.tex` line 717)**: whenever a rate-distortion achiever `Q` also satisfies
`div p_X (channelOutputPMF p_X Q) ≤ ENNReal.ofReal P` (`0 ≤ P`), the perception constraint is
inactive and `rdpfReal p_X d div D P = rateDistortion p_X d D`. -/
theorem rdpfReal_eq_rateDistortion_of_caseI {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ}
    {div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ} (hP : 0 ≤ P)
    {Q : DiscreteChannel X X} (hQ_dist : Q ∈ rdFeasibleChannels p_X d D)
    (hQ_rate : channelMutualInfoNat p_X Q = rateDistortion p_X d D)
    (hQ_div : div p_X (channelOutputPMF p_X Q) ≤ ENNReal.ofReal P) :
    rdpfReal p_X d div D P = rateDistortion p_X d D := by
  have hQ_feas : Q ∈ rdpfFeasibleSet p_X d div D P :=
    mem_rdpfFeasibleSet_iff.mpr ⟨mem_rdFeasibleChannels_iff.mp hQ_dist, hP, hQ_div⟩
  exact le_antisymm ((rdpfReal_le_of_mem hQ_feas).trans_eq hQ_rate)
    (rateDistortion_le_rdpfReal ⟨Q, hQ_feas⟩)

/-- **Case II (`main.tex` line 718)**: when `rdpfFeasibleSet p_X d div D P` is nonempty and the
`P`-sublevel of `div p_X` is closed, `rdpfReal p_X d div D P = 0` iff a product channel `p_X ⊗ q`
is `(D, P)`-feasible. -/
theorem rdpfReal_eq_zero_iff {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ}
    {div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d div D P).Nonempty)
    (hclosed : IsClosed {w : X → ℝ |
      ∃ q : PMF X, (∀ y, (q y).toReal = w y) ∧ div p_X q ≤ ENNReal.ofReal P}) :
    rdpfReal p_X d div D P = 0 ↔
      ∃ q : PMF X, (∑ x : X, ∑ y : X, (p_X x).toReal * (q y).toReal * d x y) ≤ D ∧
        0 ≤ P ∧ div p_X q ≤ ENNReal.ofReal P := by
  constructor
  · intro hzero
    obtain ⟨Qstar, hQstar_feas, _, hQstar_mi⟩ := exists_achiever_rdpf hne hclosed
    have hmi0 : channelMutualInfoENN p_X Qstar = 0 := by
      have hreal0 : (channelMutualInfoENN p_X Qstar).toReal = 0 := by
        rw [toReal_channelMutualInfoENN]; exact hQstar_mi.trans hzero
      exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right
        (channelMutualInfoENN_ne_top p_X Qstar)
    have hkl0 : klDiv (channelJointPMF p_X Qstar).toMeasure
        (p_X.toMeasure.prod (channelOutputPMF p_X Qstar).toMeasure) = 0 := by
      rw [← channelKL_def, ← channelMutualInfoENN_eq_channelKL_outputPMF]; exact hmi0
    have hmeas_eq := (klDiv_eq_zero_iff (μ := (channelJointPMF p_X Qstar).toMeasure)
      (ν := p_X.toMeasure.prod (channelOutputPMF p_X Qstar).toMeasure)).mp hkl0
    let q : PMF X := channelOutputPMF p_X Qstar
    have hjoint_eq (x y : X) : (p_X x).toReal * (Qstar x y).toReal =
        (p_X x).toReal * (q y).toReal := by
      have hsing := congrArg (fun m ↦ (m {(x, y)}).toReal) hmeas_eq
      rw [(channelJointPMF p_X Qstar).toMeasure_apply_singleton (x, y) (measurableSet_singleton _),
        channelJointPMF_apply, ENNReal.toReal_mul, ← Set.singleton_prod_singleton,
        Measure.prod_prod, p_X.toMeasure_apply_singleton x (measurableSet_singleton x),
        q.toMeasure_apply_singleton y (measurableSet_singleton y), ENNReal.toReal_mul] at hsing
      exact hsing
    have hQstar_m := mem_rdpfFeasibleSet_iff.mp hQstar_feas
    refine ⟨q, ?_, hQstar_m.2.1, hQstar_m.2.2⟩
    have hdist : (∑ x : X, ∑ y : X, (p_X x).toReal * (q y).toReal * d x y) =
        expectedDistortion p_X Qstar d := by
      rw [expectedDistortion_def]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hjoint_eq x y]
    exact hdist.trans_le hQstar_m.1
  · rintro ⟨q, hdist, hP0, hdiv⟩
    let Qprod : DiscreteChannel X X := fun _ ↦ q
    have hmarg : channelOutputPMF p_X Qprod = q := by
      rw [channelOutputPMF_def]; exact PMF.bind_const p_X q
    have hfeas : Qprod ∈ rdpfFeasibleSet p_X d div D P := by
      rw [mem_rdpfFeasibleSet_iff]
      refine ⟨?_, hP0, hmarg ▸ hdiv⟩
      simpa [expectedDistortion_def, Qprod] using hdist
    have hmi0 : channelMutualInfoNat p_X Qprod = 0 := by
      rw [channelMutualInfoNat_def, hmarg]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hqy : (q y).toReal = 0
      · simp [Qprod, hqy]
      · simp [Qprod, div_self hqy]
    exact le_antisymm ((rdpfReal_le_of_mem hfeas).trans_eq hmi0) (rdpfReal_nonneg p_X d div D P)

/-- Case II characterization specialized to `pmfFDiv f` for any convex `f` on `(0, ∞)` with
`f 1 = 0`. -/
theorem rdpfReal_pmfFDiv_eq_zero_iff {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p_X : PMF X} {d : X → X → ℝ} {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d (pmfFDiv f) D P).Nonempty) :
    rdpfReal p_X d (pmfFDiv f) D P = 0 ↔
      ∃ q : PMF X, (∑ x : X, ∑ y : X, (p_X x).toReal * (q y).toReal * d x y) ≤ D ∧
        0 ≤ P ∧ pmfFDiv f p_X q ≤ ENNReal.ofReal P :=
  rdpfReal_eq_zero_iff hne (isClosed_pmfFDiv_sublevel hf hf1 p_X P)

/-- **Case II corner at `P = 0` for `ber15` and Hamming distortion**: for any convex `f` with
`f 1 = 0` satisfying `pmfFDiv f ber15 q = 0 ↔ q = ber15`, and `0 ≤ D`, `rdpfReal = 0` iff
`51 / 200 ≤ D` (`0.255 = 2 * 0.15 * 0.85`). -/
theorem ber15_rdpfReal_pmfFDiv_eq_zero_iff_of_P_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_ind : ∀ q : PMF Bool, pmfFDiv f ber15 q = 0 ↔ q = ber15)
    {D : ℝ} (hD : 0 ≤ D) :
    rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv f) D 0 = 0 ↔ 51 / 200 ≤ D := by
  have hfeas : (rdpfFeasibleSet ber15 (hammingDistortion Bool) (pmfFDiv f) D 0).Nonempty :=
    ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
      (pmfFDiv_self hf1 ber15) hD le_rfl⟩
  rw [rdpfReal_pmfFDiv_eq_zero_iff hf hf1 hfeas]
  constructor
  · rintro ⟨q, hdist, _, hdiv⟩
    rw [ENNReal.ofReal_zero, le_zero_iff, hf_ind] at hdiv
    subst hdiv
    rw [ber15_def, expectedDistortion_bernoulliPMF_const_hamming (by norm_num) (by norm_num),
      bernoulliPMF_toReal_true (by norm_num) (by norm_num)] at hdist
    linarith
  · intro hD51
    refine ⟨ber15, ?_, le_rfl, by rw [pmfFDiv_self hf1, ENNReal.ofReal_zero]⟩
    rw [ber15_def, expectedDistortion_bernoulliPMF_const_hamming (by norm_num) (by norm_num),
      bernoulliPMF_toReal_true (by norm_num) (by norm_num)]
    linarith

/-- Specialization of the `P = 0` Case II threshold `51 / 200 ≤ D` to any strictly convex
$f$-divergence generator (covering KL, JS, Pearson $\chi^2$, and all $\alpha$-divergences). -/
theorem ber15_rdpfReal_strictConvex_eq_zero_iff_of_P_zero {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {D : ℝ} (hD : 0 ≤ D) :
    rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv f) D 0 = 0 ↔ 51 / 200 ≤ D :=
  ber15_rdpfReal_pmfFDiv_eq_zero_iff_of_P_zero hf.convexOn hf1
    (fun q ↦ by rw [pmfFDiv_eq_zero_iff hf hf1, eq_comm]) hD

/-- **Case II linear boundary under `pmfFDiv fTV` on `ber15`** (`fig:RAM_TV`): for `0 ≤ D` and
`0 ≤ P`, `rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P = 0` iff
`51 / 200 - (7 / 10) * max (min P (3 / 20)) 0 ≤ D` (the line `D = 0.255 - 0.7 P` connecting
`(0.15, 0.15)` to `(0.255, 0)`). -/
theorem ber15_rdpfReal_fTV_eq_zero_iff {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P = 0 ↔
      51 / 200 - (7 / 10) * max (min P (3 / 20)) 0 ≤ D := by
  have hfeas : (rdpfFeasibleSet ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P).Nonempty :=
    ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
      (pmfFDiv_self fTV_one ber15) hD hP⟩
  rw [rdpfReal_pmfFDiv_eq_zero_iff convexOn_fTV fTV_one hfeas]
  have hmax : max (min P (3 / 20)) 0 = min P (3 / 20) := max_eq_left (le_min hP (by norm_num))
  rw [hmax]
  constructor
  · rintro ⟨q, hdist, _, hdiv⟩
    rw [ber15_def, expectedDistortion_bernoulliPMF_const_hamming (by norm_num) (by norm_num)]
      at hdist
    rw [ber15_def, pmfFDiv_fTV_bernoulliPMF_le_iff (by norm_num) (by norm_num) q hP] at hdiv
    have hq0 : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
    have hq_ge : 3 / 20 - min P (3 / 20) ≤ (q true).toReal := by
      rcases le_total P (3 / 20) with hle | hle
      · rw [min_eq_left hle]; linarith [(abs_le.mp hdiv).2]
      · rw [min_eq_right hle]; linarith
    linarith
  · intro hD_ge
    let q0 : ℝ := 3 / 20 - min P (3 / 20)
    have hq0_nn : 0 ≤ q0 := sub_nonneg.mpr (min_le_right P (3 / 20))
    have hq0_le1 : q0 ≤ 1 := by
      dsimp [q0]; linarith [le_min hP (by norm_num : (0 : ℝ) ≤ 3 / 20)]
    refine ⟨bernoulliPMF q0, ?_, hP, ?_⟩
    · rw [ber15_def, expectedDistortion_bernoulliPMF_const_hamming (by norm_num) (by norm_num),
        bernoulliPMF_toReal_true hq0_nn hq0_le1]
      dsimp [q0]; linarith
    · rw [ber15_def, pmfFDiv_fTV_bernoulliPMF_le_iff (by norm_num) (by norm_num) _ hP,
        bernoulliPMF_toReal_true hq0_nn hq0_le1]
      dsimp [q0]
      rw [show (3 / 20 : ℝ) - (3 / 20 - min P (3 / 20)) = min P (3 / 20) by ring,
        abs_of_nonneg (le_min hP (by norm_num))]
      exact min_le_left P (3 / 20)

/-- Specialization of `ber15_rdpfReal_fTV_eq_zero_iff` at `P = 0`:
`rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D 0 = 0 ↔ 51 / 200 ≤ D`. -/
theorem ber15_rdpfReal_fTV_eq_zero_iff_of_P_zero {D : ℝ} (hD : 0 ≤ D) :
    rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D 0 = 0 ↔ 51 / 200 ≤ D := by
  simpa using ber15_rdpfReal_fTV_eq_zero_iff hD le_rfl

end OperatingRegions

end Papers.arxiv_2408_15015
end

