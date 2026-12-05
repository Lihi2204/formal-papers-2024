module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.GoodnessOfFit

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Verified Source Discrepancies, Part 1: Sections III–IV.A (`arXiv:2406.00939v1`)

Machine-checked counterexamples on genuine probability measures (`Bool`, `Fin 3`, and
`ProbabilityTheory.gaussianReal`) and genuine `IsD2Generator` generators demonstrating
discrepancies 1–4 in Yu–Wei–Zhang (`arXiv:2406.00939v1`); discrepancies 5–10 appear in
`Papers/arxiv-2406.00939/ErrataApplications.lean`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 608–1420):
  1. Lemma 1 integral remainder (`lines 762, 817, 824`) and tail remainder sign cases `cHat = 0` /
     `cHat' = 0` (`lines 789, 885–886, 971`).
  2. Remark 3 upper bound (`lines 608, 613`) and invalid $(1 - \tilde c)$ multiplier on negative
     $\bar c_i$ in `G'_g` (`lines 968–975, 1003`).
  3. Missing `deltaCoeff` in reverse-Pinsker / $\varepsilon$ upper-bound denominators (`lines 800,
     953, 1378, 1418`).
  4. Section IV.A Gaussian local family (`lines 1330, 1334, 1349, 1373`).

## Discrepancies and repairs

All declarations in this module document the above discrepancies via explicit counterexamples
on genuine probability measures and `IsD2Generator` generators; the repaired positive theorems
appear in `TaylorBounds.lean`, `NeighborhoodBounds.lean`, and `GaussianApplications.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00939

open Convexity Filter MeasureTheory ProbabilityTheory Real Set Statistics TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology BigOperators

/-! ### Shared Helpers for Counterexamples -/

section Helpers

private lemma iteratedDeriv_two_eq (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma mkFin3Simplex_eq_total {a b c : ℝ≥0} (hsum : a + b + c = 1) :
    Finsupp.sum (Finsupp.equivFunOnFinite.symm ![a, b, c]) (fun _ x ↦ x) = 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
  simpa using hsum

private noncomputable def fin3Simplex (a b c : ℝ≥0) (hsum : a + b + c = 1) :
    StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a, b, c]
  nonneg := fun _ ↦ bot_le
  total := mkFin3Simplex_eq_total hsum

private lemma fin3Simplex_pos {a b c : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) (i : Fin 3) : 0 < (fin3Simplex a b c hsum).weights i := by
  fin_cases i <;> simpa [fin3Simplex]

private lemma fin3Simplex_weight0 (a b c : ℝ≥0) (hsum : a + b + c = 1) :
    ((fin3Simplex a b c hsum).weights 0 : ℝ) = a := by simp [fin3Simplex]

private lemma fin3Simplex_weight1 (a b c : ℝ≥0) (hsum : a + b + c = 1) :
    ((fin3Simplex a b c hsum).weights 1 : ℝ) = b := by simp [fin3Simplex]

private lemma fin3Simplex_weight2 (a b c : ℝ≥0) (hsum : a + b + c = 1) :
    ((fin3Simplex a b c hsum).weights 2 : ℝ) = c := by simp [fin3Simplex]

private lemma categorical_fin3_ac_and_chiSq {p q : StdSimplex ℝ≥0 (Fin 3)}
    (hq : ∀ i : Fin 3, 0 < q.weights i) :
    categoricalMeasure p ≪ categoricalMeasure q ∧
      InformationTheory.chiSqDiv (categoricalMeasure p) (categoricalMeasure q) ≠ ⊤ ∧
      ∀ i : Fin 3, ((categoricalMeasure p).rnDeriv (categoricalMeasure q) i).toReal =
        (p.weights i : ℝ) / (q.weights i : ℝ) := by
  have hsing (i : Fin 3) : categoricalMeasure q {i} ≠ 0 := by
    rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hq i).ne'
  have hPQ : categoricalMeasure p ≪ categoricalMeasure q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hsing
  have hchi : InformationTheory.chiSqDiv (categoricalMeasure p) (categoricalMeasure q) ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hPQ, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
  refine ⟨hPQ, hchi, fun i ↦ ?_⟩
  rw [Measure.rnDeriv_eq_measure_singleton_div (hsing i)
    (by rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_top), ENNReal.toReal_div,
    categoricalMeasure_singleton, categoricalMeasure_singleton]
  simp

private lemma isD2Generator_cube :
    let g : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
    IsD2Generator g ∧ deriv g 1 = 0 ∧ iteratedDeriv 2 g 1 = 6 ∧
      ∀ θ : ℝ, iteratedDeriv 3 g θ = 6 := by
  intro g
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hpow := (convexOn_pow 3).2 (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) ha hb hab
    simp only [smul_eq_mul] at hpow ⊢; dsimp only [g]
    linarith [hpow, show 3 * (a * x + b * y) - 2 = a * (3 * x - 2) + b * (3 * y - 2) by
      linear_combination 2 * hab]
  have hd1 : deriv g = fun t : ℝ ↦ 3 * t ^ 2 - 3 := funext fun t ↦ by
    have h := ((hasDerivAt_pow 3 t).fun_sub
      ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_id t))).fun_add (hasDerivAt_const t 2)
    simpa [g] using h.deriv
  have hd2 : deriv (deriv g) = fun t : ℝ ↦ 6 * t := funext fun t ↦ by
    rw [hd1]
    have h := ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_pow 2 t)).fun_sub
      (hasDerivAt_const t 3)
    rw [h.deriv]; simp; ring
  have hd1_1 : deriv g 1 = 0 := by rw [hd1]; norm_num
  have hd2_1 : iteratedDeriv 2 g 1 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; norm_num
  have hd3 (θ : ℝ) : iteratedDeriv 3 g θ = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  exact ⟨⟨hg_cvx, by norm_num [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩, hd1_1, hd2_1, hd3⟩

private lemma isD2Generator_neg_log :
    let g : ℝ → ℝ := fun t ↦ -Real.log t
    IsD2Generator g ∧ deriv g 1 = -1 ∧ iteratedDeriv 2 g 1 = 1 ∧
      ∀ {t : ℝ}, 0 < t → iteratedDeriv 3 g t = -2 / t ^ 3 := by
  intro g
  have hcvx : ConvexOn ℝ (Set.Ioi 0) g := strictConcaveOn_log_Ioi.concaveOn.neg
  have hcd : ContDiffOn ℝ 3 g (Set.Ioi 0) :=
    (ContDiffOn.log contDiffOn_id fun _ hx ↦ ne_of_gt hx).neg
  have hd1 : Set.EqOn (deriv g) (fun t : ℝ ↦ -t⁻¹) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_log ht.ne').neg.deriv
  have hd1_1 : deriv g 1 = -1 := by simpa using hd1 (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)
  have hd2 : Set.EqOn (deriv (deriv g)) (fun t : ℝ ↦ t⁻¹ ^ 2) (Set.Ioi 0) := fun t ht ↦ by
    have hev : deriv g =ᶠ[𝓝 t] fun u ↦ -u⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hd1
    have hd : deriv (fun u : ℝ ↦ -u⁻¹) t = t⁻¹ ^ 2 := by
      simp [sq]
    rw [hev.deriv_eq, hd]
  have hd2_1 : iteratedDeriv 2 g 1 = 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2 (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)]; norm_num
  have hd3 {t : ℝ} (ht : 0 < t) : iteratedDeriv 3 g t = -2 / t ^ 3 := by
    have hev : deriv (deriv g) =ᶠ[𝓝 t] fun u ↦ u⁻¹ ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hd2
    have hd : deriv (fun u : ℝ ↦ u⁻¹ ^ 2) t = -2 / t ^ 3 := by
      have h := ((hasDerivAt_inv ht.ne').pow 2).deriv
      change deriv (fun u : ℝ ↦ u⁻¹ ^ 2) t = ↑2 * t⁻¹ ^ (2 - 1) * -(t ^ 2)⁻¹ at h
      rw [h]; norm_num; field_simp [ht.ne']
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd]
  exact ⟨⟨hcvx, by simp [g], hcd⟩, hd1_1, hd2_1, hd3⟩

private lemma bernoulli_eval_true_e (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_eval_false_e (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulli_pos_e {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : Bool) : bernoulliMeasure true false p {b} ≠ 0 := by
  intro h0
  have hreal : (bernoulliMeasure true false p).real {b} = 0 := by simp [Measure.real, h0]
  cases b <;> [rw [bernoulli_eval_false_e] at hreal; rw [bernoulli_eval_true_e] at hreal] <;>
    linarith

private lemma bernoulli_ac_and_chiSq {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    bernoulliMeasure true false p ≪ bernoulliMeasure true false q ∧
      InformationTheory.chiSqDiv (bernoulliMeasure true false p)
        (bernoulliMeasure true false q) ≠ ⊤ ∧
      ∀ b : Bool,
        ((bernoulliMeasure true false p).rnDeriv (bernoulliMeasure true false q) b).toReal =
          (bernoulliMeasure true false p).real {b} /
            (bernoulliMeasure true false q).real {b} := by
  have hPQ : bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (bernoulli_pos_e hq0 hq1)
  have hchi : InformationTheory.chiSqDiv (bernoulliMeasure true false p)
      (bernoulliMeasure true false q) ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hPQ, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨hPQ, hchi, fun b ↦ ?_⟩
  rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulli_pos_e hq0 hq1 b)
    (measure_ne_top _ {b}), ENNReal.toReal_div]; rfl

private lemma fDiv_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {g : ℝ → ℝ} (hg : IsD2Generator g)
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hPQ : P₁ ≪ P₀) (hr_pos : ∀ x : Ω, 0 < (P₁.rnDeriv P₀ x).toReal) :
    InformationTheory.fDiv g P₁ P₀ ≠ ⊤ ∧
      (InformationTheory.fDiv g P₁ P₀).toReal =
        ∑ x : Ω, P₀.real {x} * (g (P₁.rnDeriv P₀ x).toReal -
          deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) := by
  have hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤ := by
    rw [fDiv_eq_lintegral_ofReal_sub_deriv hg hPQ (Or.inr (ae_of_all _ hr_pos)), lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
  refine ⟨hfin, ?_⟩
  rw [fDiv_toReal_eq_integral_sub_deriv hg hfin hPQ (Or.inr (ae_of_all _ hr_pos)),
    integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [smul_eq_mul]

private lemma probTvDist_bool_eq (p q : unitInterval) :
    ProbabilityTheory.probTvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      |(p : ℝ) - (q : ℝ)| := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs, Fintype.sum_bool,
    bernoulli_eval_false_e, bernoulli_eval_false_e, bernoulli_eval_true_e, bernoulli_eval_true_e,
    show 1 - (p : ℝ) - (1 - (q : ℝ)) = -((p : ℝ) - (q : ℝ)) by ring, abs_neg]
  ring

private lemma rnDeriv_gaussianReal_mean_zero (s : ℝ) :
    (gaussianReal s 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * x - s ^ 2 / 2)) := by
  have h1 := Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous s one_ne_zero)
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  filter_upwards [h1,
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (rnDeriv_gaussianReal s 1),
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (rnDeriv_gaussianReal 0 1)]
    with x hx h1' h0'
  rw [hx, h1', h0', gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_div_mul_left _ _ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'),
    ← Real.exp_sub]
  congr 1; ring

private lemma gaussianPDFReal_zero_one_mul_exp (s x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (s * x - s ^ 2 / 2) = gaussianPDFReal s 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma chiSqDiv_gaussianReal_mean_zero (s : ℝ) :
    InformationTheory.chiSqDiv (gaussianReal s 1) (gaussianReal 0 1) ≠ ⊤ ∧
      chiSqDivReal (gaussianReal s 1) (gaussianReal 0 1) = Real.exp (s ^ 2) - 1 := by
  have hac : gaussianReal s 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous s one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hfn : (fun x : ℝ ↦ (((gaussianReal s 1).rnDeriv (gaussianReal 0 1) x).toReal - 1) ^ 2)
      =ᵐ[gaussianReal 0 1] fun x : ℝ ↦ (Real.exp (s * x - s ^ 2 / 2) - 1) ^ 2 := by
    filter_upwards [rnDeriv_gaussianReal_mean_zero s] with x hx
    rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (Real.exp (s * x - s ^ 2 / 2) - 1) ^ 2) =
      fun x ↦ Real.exp (s ^ 2) * gaussianPDFReal (2 * s) 1 x -
        2 * gaussianPDFReal s 1 x + gaussianPDFReal 0 1 x := by
    ext x
    have h1 : gaussianPDFReal 0 1 x * (Real.exp (s * x - s ^ 2 / 2)) ^ 2 =
        Real.exp (s ^ 2) * gaussianPDFReal (2 * s) 1 x := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have h2 : gaussianPDFReal 0 1 x * (2 * Real.exp (s * x - s ^ 2 / 2)) =
        2 * gaussianPDFReal s 1 x := by
      rw [← mul_assoc, mul_comm (gaussianPDFReal 0 1 x) 2, mul_assoc,
        gaussianPDFReal_zero_one_mul_exp]
    rw [sub_sq (Real.exp (s * x - s ^ 2 / 2)) 1, one_pow, mul_one, mul_add, mul_sub, mul_one]
    linarith
  have hint : Integrable (fun x : ℝ ↦
      gaussianPDFReal 0 1 x * (Real.exp (s * x - s ^ 2 / 2) - 1) ^ 2) volume := by
    rw [heq]
    exact (((integrable_gaussianPDFReal (2 * s) 1).const_mul (Real.exp (s ^ 2))).sub
      ((integrable_gaussianPDFReal s 1).const_mul 2)).add (integrable_gaussianPDFReal 0 1)
  have hint_g : Integrable (fun x : ℝ ↦ (Real.exp (s * x - s ^ 2 / 2) - 1) ^ 2)
      (gaussianReal 0 1) := by
    refine (integrable_congr (ae_of_all _ fun _ ↦ rfl)).mpr ?_
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using hint
  have hval : ∫ x : ℝ, (Real.exp (s * x - s ^ 2 / 2) - 1) ^ 2 ∂(gaussianReal 0 1) =
      Real.exp (s ^ 2) - 1 := by
    have hi1 : Integrable (fun x : ℝ ↦ Real.exp (s ^ 2) * gaussianPDFReal (2 * s) 1 x) volume :=
      (integrable_gaussianPDFReal (2 * s) 1).const_mul _
    have hi2 : Integrable (fun x : ℝ ↦ 2 * gaussianPDFReal s 1 x) volume :=
      (integrable_gaussianPDFReal s 1).const_mul _
    have hi12 : Integrable (fun x : ℝ ↦
        Real.exp (s ^ 2) * gaussianPDFReal (2 * s) 1 x - 2 * gaussianPDFReal s 1 x) volume :=
      hi1.sub hi2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul]
    rw [heq, integral_add hi12 (integrable_gaussianPDFReal 0 1), integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one (2 * s) one_ne_zero,
      integral_gaussianPDFReal_eq_one s one_ne_zero,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    ring
  have hchi_ne : InformationTheory.chiSqDiv (gaussianReal s 1) (gaussianReal 0 1) ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hac]
    have hint2 : Integrable
        (fun x ↦ (((gaussianReal s 1).rnDeriv (gaussianReal 0 1) x).toReal - 1) ^ 2)
        (gaussianReal 0 1) := hint_g.congr hfn.symm
    have hlt := ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [← hlt]; exact ENNReal.ofReal_ne_top
  refine ⟨hchi_ne, ?_⟩
  rw [chiSqDivReal_eq_integral_of_ac hchi_ne, integral_congr_ae hfn, hval]

end Helpers

/-! ### Erratum 1: Lemma 1 Remainder Formula and Unconditional `cHat = 0` / `cHat' = 0` -/

section ErratumOne

/-- Disproof of the literal integral remainder formula printed with `u ^ 2` and `(1 - φ)`: for
`f(t) = t ^ 3 - 3 * t + 2` (`IsD2Generator f`, `deriv f 1 = 0`, `f''(1) = 6`), evaluating at
`u = 1` gives `(1/2) * f''(1) * 1^2 + (1/2) * 1^2 * ∫₀¹ f'''(1 + φ)(1 - φ) dφ = 9/2 ≠ 4 = f 2`. -/
theorem erratum_lemma1_integral_remainder :
    ∃ f : ℝ → ℝ, IsD2Generator f ∧ deriv f 1 = 0 ∧ 0 < iteratedDeriv 2 f 1 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 f 1 * (1 : ℝ) ^ 2 +
          (1 / 2 : ℝ) * (1 : ℝ) ^ 2 *
            ∫ φ in (0 : ℝ)..1, iteratedDeriv 3 f (1 + φ * 1) * (1 - φ) ≠
        f (1 + 1) := by
  obtain ⟨hg, hd1, hd2, hd3⟩ := isD2Generator_cube
  let f : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  refine ⟨f, hg, hd1, by rw [hd2]; norm_num, ?_⟩
  have hint : ∫ φ in (0 : ℝ)..1, iteratedDeriv 3 f (1 + φ * 1) * (1 - φ) = 3 := by
    have hcongr : ∀ φ ∈ Set.uIcc (0 : ℝ) 1,
        iteratedDeriv 3 f (1 + φ * 1) * (1 - φ) = 6 - 6 * φ := fun φ _ ↦ by
      rw [hd3]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (6 : ℝ)) (g := fun φ : ℝ ↦ 6 * φ)
        continuousOn_const.intervalIntegrable
        (continuous_const.mul continuous_id).continuousOn.intervalIntegrable,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hd2, hint]
  norm_num [f]

/-- Disproof of setting `cHat = 0` from `∀ t > 0, g'''(t) < 0` and the resulting upper bound
with `G_g(c, 0)`: on `Fin 3` with `g(t) = -log t`, `tailTaylorRemainder g 1 P₁ P₀ {0, 1} > 0`
and `(fDiv g P₁ P₀).toReal` strictly exceeds the `G_g(c, 0)` upper bound. -/
theorem erratum_tail_cHat_zero_of_thirdDeriv_neg :
    ∃ (P₁ P₀ : Measure (Fin 3)) (S : Set (Fin 3)) (g : ℝ → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧ IsD2Generator g ∧
      0 < iteratedDeriv 2 g 1 ∧ (∀ t > 0, iteratedDeriv 3 g t < 0) ∧
      IsInGenQuasiEps 1 (1 / 10) 1 (3 / 4) P₁ P₀ S ∧ 0 < 1 - (1 / 10 : ℝ) * 1 ∧
      0 < tailTaylorRemainder g 1 P₁ P₀ S ∧
      ((1 : ℝ) ^ 2 / 2) * deltaCoeff 1 P₁ P₀ *
          ((1 + 1 * gammaSup g 1 (1 / 10) 1 / (3 * iteratedDeriv 2 g 1)) *
            iteratedDeriv 2 g 1) <
        (InformationTheory.fDiv g P₁ P₀).toReal := by
  let p_vec := fin3Simplex (98 / 100) (127 / 6400) (1 / 6400) (by norm_num)
  let q_vec := fin3Simplex (98 / 100) (1 / 100) (1 / 100) (by norm_num)
  let P₁ := categoricalMeasure p_vec; let P₀ := categoricalMeasure q_vec
  let S : Set (Fin 3) := {0, 1}
  let g : ℝ → ℝ := fun t ↦ -Real.log t
  obtain ⟨hg_d2, hdg1, hg2_1, hg3⟩ := isD2Generator_neg_log
  have hq_pos : ∀ i : Fin 3, 0 < q_vec.weights i :=
    fin3Simplex_pos (by norm_num) (by norm_num) (by norm_num) _
  obtain ⟨hPQ, hchi, hrn⟩ := categorical_fin3_ac_and_chiSq hq_pos
  have hr0 : (P₁.rnDeriv P₀ 0).toReal = 1 := by
    rw [hrn 0, fin3Simplex_weight0, fin3Simplex_weight0]; norm_num
  have hr1 : (P₁.rnDeriv P₀ 1).toReal = 127 / 64 := by
    rw [hrn 1, fin3Simplex_weight1, fin3Simplex_weight1]; norm_num
  have hr2 : (P₁.rnDeriv P₀ 2).toReal = 1 / 64 := by
    rw [hrn 2, fin3Simplex_weight2, fin3Simplex_weight2]; norm_num
  have hr_pos : ∀ i : Fin 3, 0 < (P₁.rnDeriv P₀ i).toReal := fun i ↦ by
    fin_cases i <;> dsimp <;> [rw [hr0]; rw [hr1]; rw [hr2]] <;> norm_num
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hae : ∀ᵐ x ∂P₀.restrict S,
      -(1 / 10 : ℝ) ≤ relPerturb 1 P₁ P₀ x ∧ relPerturb 1 P₁ P₀ x ≤ 1 := by
    rw [ae_restrict_iff' hS_meas]
    refine ae_of_all _ fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · rw [relPerturb_def, hr0]; norm_num
    · rw [relPerturb_def, hr1]; norm_num
  have hSc : Sᶜ = {2} := by ext i; fin_cases i <;> simp [S]
  have htail_sq : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ =
      (1 / 100 : ℝ) * (63 / 64) ^ 2 := by
    rw [hSc, MeasureTheory.integral_singleton, smul_eq_mul, categoricalMeasure_real_singleton,
      fin3Simplex_weight2, hr2]; norm_num
  have hchi_eq : chiSqDivReal P₁ P₀ = (2 / 100 : ℝ) * (63 / 64) ^ 2 := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fin.sum_univ_three]
    simp only [smul_eq_mul, categoricalMeasure_real_singleton]
    rw [hr0, hr1, hr2, fin3Simplex_weight0, fin3Simplex_weight1, fin3Simplex_weight2]
    norm_num
  have hnb : IsInGenQuasiEps 1 (1 / 10) 1 (3 / 4) P₁ P₀ S :=
    ⟨one_pos, by norm_num, one_pos, by norm_num, hPQ, hchi, hS_meas, hae, by
      rw [htail_sq, hchi_eq]; norm_num⟩
  have hlog64 : Real.log (1 / 64 : ℝ) = -(6 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; ring
  have hrem : tailTaylorRemainder g 1 P₁ P₀ S =
      2 * ((1 / 100 : ℝ) * (6 * Real.log 2 - 63 / 64 - (1 / 2) * (63 / 64) ^ 2)) := by
    rw [tailTaylorRemainder_def, hSc, MeasureTheory.integral_singleton, smul_eq_mul,
      categoricalMeasure_real_singleton, fin3Simplex_weight2, hr2, hdg1, ← iteratedDeriv_two_eq,
      hg2_1]
    dsimp only [g]; rw [Real.log_one, hlog64]; push_cast; ring
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hrem_pos : 0 < tailTaylorRemainder g 1 P₁ P₀ S := by rw [hrem]; linarith
  have hg_neg : ∀ θ ∈ Set.Ioo (1 - (1 / 10 : ℝ) * 1) (1 + (1 : ℝ) * 1),
      iteratedDeriv 3 g θ ≤ 0 := fun θ hθ ↦ by
    have ht : 0 < θ := by linarith [hθ.1]
    rw [hg3 ht]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ht.le 3)
  have hgamma_sup : gammaSup g 1 (1 / 10) 1 ≤ (1 / 10 : ℝ) * (2 / (9 / 10) ^ 3) := by
    have h1 := (gammaSup_gammaInf_of_thirdDeriv_nonpos hg_d2.contDiff (ε := 1) (m := 1 / 10)
      (M := 1) one_pos (by norm_num) one_pos (by norm_num) hg_neg).1
    have hbd : (-2 / (9 / 10 : ℝ) ^ 3 : ℝ) ≤
        sInf (iteratedDeriv 3 g '' Set.Ioo (1 - (1 / 10) * 1) (1 + 1 * 1)) := by
      refine le_csInf ⟨iteratedDeriv 3 g 1, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have ht : 0 < θ := by linarith [hθ.1]
      rw [hg3 ht, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by linarith [hθ.1]) 3)
    rw [h1]; nlinarith
  have hdelta_eq : deltaCoeff 1 P₁ P₀ = (2 / 100 : ℝ) * (63 / 64) ^ 2 := by
    rw [deltaCoeff_eq_chiSqDivReal_div one_ne_zero hchi, hchi_eq]; norm_num
  have hbound_lt : ((1 : ℝ) ^ 2 / 2) * deltaCoeff 1 P₁ P₀ *
      ((1 + 1 * gammaSup g 1 (1 / 10) 1 / (3 * iteratedDeriv 2 g 1)) *
        iteratedDeriv 2 g 1) < (2 / 100 : ℝ) * (63 / 64) ^ 2 * (11 / 18) := by
    rw [hdelta_eq, hg2_1]
    have hc_le : 1 * gammaSup g 1 (1 / 10) 1 / (3 * (1 : ℝ)) ≤ 1 / 9 := by
      have : (1 / 10 : ℝ) * (2 / (9 / 10) ^ 3) / 3 = 200 / 2187 := by norm_num
      linarith
    have hmul : (1 + 1 * gammaSup g 1 (1 / 10) 1 / (3 * (1 : ℝ))) * 1 ≤ 10 / 9 := by linarith
    nlinarith
  have hfdiv_eq : (InformationTheory.fDiv g P₁ P₀).toReal =
      (1 / 100 : ℝ) * (-(Real.log (127 / 64)) + 63 / 64) +
        (1 / 100 : ℝ) * (6 * Real.log 2 - 63 / 64) := by
    rw [(fDiv_fintype_eq_sum hg_d2 hPQ hr_pos).2, Fin.sum_univ_three,
      categoricalMeasure_real_singleton, categoricalMeasure_real_singleton,
      categoricalMeasure_real_singleton, hr0, hr1, hr2, fin3Simplex_weight0, fin3Simplex_weight1,
      fin3Simplex_weight2, hdg1]
    simp only [Real.log_one, neg_zero, hlog64]; push_cast; ring
  have h1_nn : 0 ≤ -(Real.log (127 / 64 : ℝ)) + 63 / 64 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 127 / 64)]
  have hfdiv_gt : (1 / 100 : ℝ) * (6 * 0.693 - 63 / 64) <
      (InformationTheory.fDiv g P₁ P₀).toReal := by
    rw [hfdiv_eq]; nlinarith
  refine ⟨P₁, P₀, S, g, inferInstance, inferInstance, hg_d2, by rw [hg2_1]; norm_num,
    fun t ht ↦ by rw [hg3 ht]; exact div_neg_of_neg_of_pos (by norm_num) (pow_pos ht 3),
    hnb, by norm_num, hrem_pos, ?_⟩
  exact hbound_lt.trans_le (le_trans (by norm_num) hfdiv_gt.le)

/-- Disproof of setting `cHat' = 0` from `∀ t > 0, 0 < g'''(t)` and the resulting `G'_g` lower
bound on `Fin 3` with cubic generator `g(t) = t ^ 3 - 3 * t + 2`: `tailTaylorRemainder < 0` and
`(fDiv g P₁ P₀).toReal` falls strictly below the truncated `G'_g` bound even with `(1 - cTilde)`. -/
theorem erratum_tail_cHatPrime_zero_of_thirdDeriv_pos :
    ∃ (P₁ P₀ : Measure (Fin 3)) (S : Set (Fin 3)) (g : ℝ → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧ IsD2Generator g ∧
      0 < iteratedDeriv 2 g 1 ∧ (∀ t > 0, 0 < iteratedDeriv 3 g t) ∧
      IsInGenQuasiEps 1 (1 / 20) (1 / 20) (1 / 2) P₁ P₀ S ∧ 0 < 1 - (1 / 20 : ℝ) * 1 ∧
      tailTaylorRemainder g 1 P₁ P₀ S < 0 ∧
      (InformationTheory.fDiv g P₁ P₀).toReal <
        (1 + (1 * gammaInf g 1 (1 / 20) (1 / 20) / (3 * iteratedDeriv 2 g 1)) * (1 - 1 / 2)) *
          iteratedDeriv 2 g 1 * (deltaCoeff 1 P₁ P₀ * (1 : ℝ) ^ 2 / 2) := by
  let p_vec := fin3Simplex (52500 / 100000) (47499 / 100000) (1 / 100000) (by norm_num)
  let q_vec := fin3Simplex (500 / 1000) (499 / 1000) (1 / 1000) (by norm_num)
  let P₁ := categoricalMeasure p_vec; let P₀ := categoricalMeasure q_vec
  let S : Set (Fin 3) := {0, 1}
  let g : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  obtain ⟨hg_d2, hdg1, hg2_1, hg3⟩ := isD2Generator_cube
  have hq_pos : ∀ i : Fin 3, 0 < q_vec.weights i :=
    fin3Simplex_pos (by norm_num) (by norm_num) (by norm_num) _
  obtain ⟨hPQ, hchi, hrn⟩ := categorical_fin3_ac_and_chiSq hq_pos
  have hr0 : (P₁.rnDeriv P₀ 0).toReal = 21 / 20 := by
    rw [hrn 0, fin3Simplex_weight0, fin3Simplex_weight0]; norm_num
  have hr1 : (P₁.rnDeriv P₀ 1).toReal = 47499 / 49900 := by
    rw [hrn 1, fin3Simplex_weight1, fin3Simplex_weight1]; norm_num
  have hr2 : (P₁.rnDeriv P₀ 2).toReal = 1 / 100 := by
    rw [hrn 2, fin3Simplex_weight2, fin3Simplex_weight2]; norm_num
  have hr_pos : ∀ i : Fin 3, 0 < (P₁.rnDeriv P₀ i).toReal := fun i ↦ by
    fin_cases i <;> dsimp <;> [rw [hr0]; rw [hr1]; rw [hr2]] <;> norm_num
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hae : ∀ᵐ x ∂P₀.restrict S,
      -(1 / 20 : ℝ) ≤ relPerturb 1 P₁ P₀ x ∧ relPerturb 1 P₁ P₀ x ≤ 1 / 20 := by
    rw [ae_restrict_iff' hS_meas]
    refine ae_of_all _ fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · rw [relPerturb_def, hr0]; norm_num
    · rw [relPerturb_def, hr1]; norm_num
  have hSc : Sᶜ = {2} := by ext i; fin_cases i <;> simp [S]
  have htail_sq : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ =
      (1 / 1000 : ℝ) * (-99 / 100) ^ 2 := by
    rw [hSc, MeasureTheory.integral_singleton, smul_eq_mul, categoricalMeasure_real_singleton,
      fin3Simplex_weight2, hr2]; norm_num
  have hchi_eq : chiSqDivReal P₁ P₀ =
      (1 / 2 : ℝ) * (1 / 20) ^ 2 + (499 / 1000 : ℝ) * (-2401 / 49900) ^ 2 +
        (1 / 1000 : ℝ) * (-99 / 100) ^ 2 := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fin.sum_univ_three]
    simp only [smul_eq_mul, categoricalMeasure_real_singleton]
    rw [hr0, hr1, hr2, fin3Simplex_weight0, fin3Simplex_weight1, fin3Simplex_weight2]
    norm_num
  have hnb : IsInGenQuasiEps 1 (1 / 20) (1 / 20) (1 / 2) P₁ P₀ S :=
    ⟨one_pos, by norm_num, by norm_num, by norm_num, hPQ, hchi, hS_meas, hae, by
      rw [htail_sq, hchi_eq]; norm_num⟩
  have hrem_eq : tailTaylorRemainder g 1 P₁ P₀ S = 2 * ((1 / 1000 : ℝ) * (-99 / 100) ^ 3) := by
    rw [tailTaylorRemainder_def, hSc, MeasureTheory.integral_singleton, smul_eq_mul,
      categoricalMeasure_real_singleton, fin3Simplex_weight2, hr2, hdg1, ← iteratedDeriv_two_eq,
      hg2_1]
    dsimp only [g]; norm_num
  have hgamma_inf : gammaInf g 1 (1 / 20) (1 / 20) = -(1 / 20 : ℝ) * 6 := by
    have h2 := (gammaSup_gammaInf_of_thirdDeriv_nonneg hg_d2.contDiff (ε := 1) (m := 1 / 20)
      (M := 1 / 20) one_pos (by norm_num) (by norm_num) (by norm_num)
      fun θ _ ↦ by rw [hg3]; norm_num).2
    have himg : iteratedDeriv 3 g '' Set.Ioo (1 - (1 / 20 : ℝ) * 1) (1 + (1 / 20) * 1) = {6} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩; exact hg3 x
      · rintro rfl; exact ⟨1, ⟨by norm_num, by norm_num⟩, hg3 1⟩
    rw [h2, himg, csSup_singleton]
  have hdelta_eq : deltaCoeff 1 P₁ P₀ = chiSqDivReal P₁ P₀ := by
    rw [deltaCoeff_eq_chiSqDivReal_div one_ne_zero hchi]; ring
  have hfdiv_eq : (InformationTheory.fDiv g P₁ P₀).toReal =
      3 * chiSqDivReal P₁ P₀ +
        ((1 / 2 : ℝ) * (1 / 20) ^ 3 + (499 / 1000 : ℝ) * (-2401 / 49900) ^ 3 +
          (1 / 1000 : ℝ) * (-99 / 100) ^ 3) := by
    rw [(fDiv_fintype_eq_sum hg_d2 hPQ hr_pos).2, Fin.sum_univ_three,
      categoricalMeasure_real_singleton, categoricalMeasure_real_singleton,
      categoricalMeasure_real_singleton, hr0, hr1, hr2, fin3Simplex_weight0, fin3Simplex_weight1,
      fin3Simplex_weight2, hdg1, hchi_eq]
    norm_num [g]
  refine ⟨P₁, P₀, S, g, inferInstance, inferInstance, hg_d2, by rw [hg2_1]; norm_num,
    fun t _ ↦ by rw [hg3]; norm_num, hnb, by norm_num, by rw [hrem_eq]; norm_num, ?_⟩
  rw [hfdiv_eq, hgamma_inf, hg2_1, hdelta_eq, hchi_eq]
  norm_num

end ErratumOne

/-! ### Erratum 2: Remark 3 `M ^ 2` vs `γ ^ 2` and `G'_g` Invalid `(1 - cTilde)` Factor -/

section ErratumTwo

/-- Disproof of Remark 3's upper bound `(1 - cTilde) * χ² ≤ ε^2 * M^2` and
`χ² < ε^2 * M^2 / (1 - cTilde)`: replacing `γ = max m M` by `M` fails whenever `m > M`, even
on a `Fin 3` distribution pair with non-null tail `Sᶜ`. -/
theorem erratum_remark3_upper_bound_M_sq :
    ∃ (P₁ P₀ : Measure (Fin 3)) (S : Set (Fin 3)),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
      IsInGenQuasiEps 1 (1 / 4) (1 / 40) (1 / 2) P₁ P₀ S ∧
      (1 : ℝ) ^ 2 * (1 / 40) ^ 2 < (1 - 1 / 2) * chiSqDivReal P₁ P₀ ∧
      (1 : ℝ) ^ 2 * (1 / 40) ^ 2 / (1 - 1 / 2) < chiSqDivReal P₁ P₀ := by
  let p_vec := fin3Simplex (410 / 500) (88 / 500) (2 / 500) (by norm_num)
  let q_vec := fin3Simplex (400 / 500) (99 / 500) (1 / 500) (by norm_num)
  let P₁ := categoricalMeasure p_vec; let P₀ := categoricalMeasure q_vec
  let S : Set (Fin 3) := {0, 1}
  have hq_pos : ∀ i : Fin 3, 0 < q_vec.weights i :=
    fin3Simplex_pos (by norm_num) (by norm_num) (by norm_num) _
  obtain ⟨hPQ, hchi, hrn⟩ := categorical_fin3_ac_and_chiSq hq_pos
  have hr0 : (P₁.rnDeriv P₀ 0).toReal = 41 / 40 := by
    rw [hrn 0, fin3Simplex_weight0, fin3Simplex_weight0]; norm_num
  have hr1 : (P₁.rnDeriv P₀ 1).toReal = 8 / 9 := by
    rw [hrn 1, fin3Simplex_weight1, fin3Simplex_weight1]; norm_num
  have hr2 : (P₁.rnDeriv P₀ 2).toReal = 2 := by
    rw [hrn 2, fin3Simplex_weight2, fin3Simplex_weight2]; norm_num
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hae : ∀ᵐ x ∂P₀.restrict S,
      -(1 / 4 : ℝ) ≤ relPerturb 1 P₁ P₀ x ∧ relPerturb 1 P₁ P₀ x ≤ 1 / 40 := by
    rw [ae_restrict_iff' hS_meas]
    refine ae_of_all _ fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · rw [relPerturb_def, hr0]; norm_num
    · rw [relPerturb_def, hr1]; norm_num
  have hSc : Sᶜ = {2} := by ext i; fin_cases i <;> simp [S]
  have htail_sq : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ = (1 / 500 : ℝ) := by
    rw [hSc, MeasureTheory.integral_singleton, smul_eq_mul, categoricalMeasure_real_singleton,
      fin3Simplex_weight2, hr2]; norm_num
  have hchi_eq : chiSqDivReal P₁ P₀ =
      (4 / 5 : ℝ) * (1 / 40) ^ 2 + (99 / 500 : ℝ) * (-1 / 9) ^ 2 + (1 / 500 : ℝ) := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fin.sum_univ_three]
    simp only [smul_eq_mul, categoricalMeasure_real_singleton]
    rw [hr0, hr1, hr2, fin3Simplex_weight0, fin3Simplex_weight1, fin3Simplex_weight2]
    norm_num
  refine ⟨P₁, P₀, S, inferInstance, inferInstance,
    ⟨one_pos, by norm_num, by norm_num, by norm_num, hPQ, hchi, hS_meas, hae, by
      rw [htail_sq, hchi_eq]; norm_num⟩, ?_, ?_⟩ <;> [rw [hchi_eq]; rw [hchi_eq]] <;> norm_num

/-- Disproof of the `(1 - cTilde)` factor multiplying negative `cBar` in `G'_g`: on `Bool`
with `P₀ = Ber(3/4)`, `P₁ = Ber(7/8)`, `S = {false}`, and `g(t) = t^3 - 3t + 2`, the exact
remainder ratio is `cHat' = 1 / 12`, yet `(fDiv g P₁ P₀).toReal` is strictly below
`((1 + cBar * (1 - cTilde)) * g''(1) + cHat') * (deltaCoeff * ε^2 / 2)`. -/
theorem erratum_theorem2_GLowerBound_one_sub_cTilde :
    ∃ (P₁ P₀ : Measure Bool) (S : Set Bool) (g : ℝ → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧ IsD2Generator g ∧
      0 < iteratedDeriv 2 g 1 ∧ (∀ t > 0, 0 < iteratedDeriv 3 g t) ∧
      IsInGenQuasiEps 1 (1 / 2) (1 / 2) (1 / 2) P₁ P₀ S ∧
      GenQuasiEpsRemainderBound g 1 (1 / 12) (1 / 12) P₁ P₀ S ∧
      (InformationTheory.fDiv g P₁ P₀).toReal <
        ((1 + (1 * gammaInf g 1 (1 / 2) (1 / 2) / (3 * iteratedDeriv 2 g 1)) * (1 - 1 / 2)) *
          iteratedDeriv 2 g 1 + (1 / 12 : ℝ)) * (deltaCoeff 1 P₁ P₀ * (1 : ℝ) ^ 2 / 2) := by
  let p : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p; let P₀ := bernoulliMeasure true false q
  let S : Set Bool := {false}
  let g : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  obtain ⟨hg_d2, hdg1, hg2_1, hg3⟩ := isD2Generator_cube
  obtain ⟨hPQ, hchi, hrn⟩ := bernoulli_ac_and_chiSq (p := p) (q := q) (by norm_num) (by norm_num)
  have hrf : (P₁.rnDeriv P₀ false).toReal = 1 / 2 := by
    rw [hrn false, bernoulli_eval_false_e, bernoulli_eval_false_e]; norm_num [p, q]
  have hrt : (P₁.rnDeriv P₀ true).toReal = 7 / 6 := by
    rw [hrn true, bernoulli_eval_true_e, bernoulli_eval_true_e]; norm_num [p, q]
  have hr_pos : ∀ b : Bool, 0 < (P₁.rnDeriv P₀ b).toReal := fun b ↦ by
    cases b <;> [rw [hrf]; rw [hrt]] <;> norm_num
  have hS_meas : MeasurableSet S := measurableSet_singleton false
  have hae : ∀ᵐ x ∂P₀.restrict S,
      -(1 / 2 : ℝ) ≤ relPerturb 1 P₁ P₀ x ∧ relPerturb 1 P₁ P₀ x ≤ 1 / 2 := by
    rw [ae_restrict_iff' hS_meas]
    exact ae_of_all _ fun x hx ↦ by
      obtain rfl : x = false := hx; rw [relPerturb_def, hrf]; norm_num
  have hSc : Sᶜ = {true} := by ext b; cases b <;> simp [S]
  have htail_sq : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ = (1 / 48 : ℝ) := by
    rw [hSc, MeasureTheory.integral_singleton, smul_eq_mul, bernoulli_eval_true_e, hrt]
    norm_num [q]
  have hchi_eq : chiSqDivReal P₁ P₀ = (1 / 12 : ℝ) := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false_e, bernoulli_eval_true_e,
      hrf, hrt]
    norm_num [q]
  have hdelta_eq : deltaCoeff 1 P₁ P₀ = (1 / 12 : ℝ) := by
    rw [deltaCoeff_eq_chiSqDivReal_div one_ne_zero hchi, hchi_eq]; norm_num
  have hrem_eq : tailTaylorRemainder g 1 P₁ P₀ S = (1 / 144 : ℝ) := by
    rw [tailTaylorRemainder_def, hSc, MeasureTheory.integral_singleton, smul_eq_mul,
      bernoulli_eval_true_e, hrt, hdg1, ← iteratedDeriv_two_eq, hg2_1]
    norm_num [g, q]
  have hgamma_inf : gammaInf g 1 (1 / 2) (1 / 2) = -3 := by
    have h2 := (gammaSup_gammaInf_of_thirdDeriv_nonneg hg_d2.contDiff (ε := 1) (m := 1 / 2)
      (M := 1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)
      fun θ _ ↦ by rw [hg3]; norm_num).2
    have himg : iteratedDeriv 3 g '' Set.Ioo (1 - (1 / 2 : ℝ) * 1) (1 + (1 / 2) * 1) = {6} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩; exact hg3 x
      · rintro rfl; exact ⟨1, ⟨by norm_num, by norm_num⟩, hg3 1⟩
    rw [h2, himg, csSup_singleton]; norm_num
  have hfdiv_eq : (InformationTheory.fDiv g P₁ P₀).toReal = (1 / 4 - 1 / 32 + 1 / 288 : ℝ) := by
    rw [(fDiv_fintype_eq_sum hg_d2 hPQ hr_pos).2, Fintype.sum_bool, bernoulli_eval_false_e,
      bernoulli_eval_true_e, hrf, hrt, hdg1]
    norm_num [g, q]
  refine ⟨P₁, P₀, S, g, inferInstance, inferInstance, hg_d2, by rw [hg2_1]; norm_num,
    fun t _ ↦ by rw [hg3]; norm_num,
    ⟨one_pos, by norm_num, by norm_num, by norm_num, hPQ, hchi, hS_meas, hae, by
      rw [htail_sq, hchi_eq]; norm_num⟩,
    ⟨by rw [hrem_eq, hdelta_eq]; norm_num, by rw [hrem_eq, hdelta_eq]; norm_num⟩, ?_⟩
  rw [hfdiv_eq, hgamma_inf, hg2_1, hdelta_eq]; norm_num

end ErratumTwo

/-! ### Erratum 3: Missing `deltaCoeff` Factor in Reverse-Pinsker / `ε` Denominators -/

section ErratumThree

/-- Disproof of the `ε` lower bound omitting `deltaCoeff` in the denominator: on `Bool` with
`P₀ = Ber(1/2)`, `P₁ = Ber(1/4)`, `ε = 1/4`, `m = M = 2`, and `g(t) = (t - 1)^2` (`G_g = 2`,
`c = 0`, `cHat = 0`), one has `IsInGenQuasiEps` yet `√(2 D_g / G_g(0, 0)) = 1/2 > 1/4 = ε`. -/
theorem erratum_theorem1_missing_delta_in_eps_lower :
    ∃ (P₁ P₀ : Measure Bool) (S : Set Bool) (g : ℝ → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧ IsD2Generator g ∧
      0 < iteratedDeriv 2 g 1 ∧ IsInGenQuasiEps (1 / 4) 2 2 (1 / 2) P₁ P₀ S ∧
      (1 / 4 : ℝ) < Real.sqrt (2 * (InformationTheory.fDiv g P₁ P₀).toReal /
        iteratedDeriv 2 g 1) := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p; let P₀ := bernoulliMeasure true false q
  let g : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  obtain ⟨hPQ, hchi, hrn⟩ := bernoulli_ac_and_chiSq (p := p) (q := q) (by norm_num) (by norm_num)
  have hrf : (P₁.rnDeriv P₀ false).toReal = 3 / 2 := by
    rw [hrn false, bernoulli_eval_false_e, bernoulli_eval_false_e]; norm_num [p, q]
  have hrt : (P₁.rnDeriv P₀ true).toReal = 1 / 2 := by
    rw [hrn true, bernoulli_eval_true_e, bernoulli_eval_true_e]; norm_num [p, q]
  have hcvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linear_combination -1 * hab] at h
  have hd2 : iteratedDeriv 2 g 1 = 2 := by
    have hd1 : deriv g = fun t : ℝ ↦ 2 * (t - 1) := funext fun t ↦ by simp [g]
    have hd2' : deriv (deriv g) = fun _ : ℝ ↦ 2 := funext fun t ↦ by rw [hd1]; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2']
  have hchi_eq : chiSqDivReal P₁ P₀ = (1 / 4 : ℝ) := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false_e, bernoulli_eval_true_e,
      hrf, hrt]
    norm_num [q]
  have htail0 : ∫ x in (Set.univ : Set Bool)ᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ = 0 := by
    rw [Set.compl_univ, MeasureTheory.setIntegral_empty]
  have hnb : IsInGenQuasiEps (1 / 4) 2 2 (1 / 2) P₁ P₀ Set.univ :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, hPQ, hchi, MeasurableSet.univ,
      ae_of_all _ fun b ↦ by cases b <;> rw [relPerturb_def] <;>
        [rw [hrf]; rw [hrt]] <;> norm_num,
      by rw [htail0, hchi_eq]; norm_num⟩
  have hfdiv_eq : (InformationTheory.fDiv g P₁ P₀).toReal = 1 / 4 := by
    rw [← chiSqDivReal_eq_toReal_fDiv_sub_one_sq, hchi_eq]
  refine ⟨P₁, P₀, Set.univ, g, inferInstance, inferInstance,
    ⟨hcvx, by norm_num [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩,
    by rw [hd2]; norm_num, hnb, ?_⟩
  rw [hfdiv_eq, hd2, show (2 * (1 / 4 : ℝ) / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Disproof of the Section IV.A Gaussian inequality `√(χ²) ≤ 2 γ TV / ((1 - cTilde) Δ)` lacking
`√Δ`: fixing `M ε = 10` and `m ε = 1 / 2` and letting `ε → 0⁺` drives the right-hand side to `0`
while `√(χ²(N(1,1) ‖ N(0,1))) = √(e - 1) > 0` stays constant. -/
theorem erratum_sec4_gaussian_missing_delta :
    ∃ (ε m M cTilde : ℝ) (S : Set ℝ),
      IsInGenQuasiEps ε m M cTilde (gaussianReal 1 1) (gaussianReal 0 1) S ∧
      2 * max m M * ProbabilityTheory.probTvDist (gaussianReal 1 1) (gaussianReal 0 1) /
          ((1 - cTilde) * deltaCoeff ε (gaussianReal 1 1) (gaussianReal 0 1)) <
        Real.sqrt (chiSqDivReal (gaussianReal 1 1) (gaussianReal 0 1)) := by
  let P₁ := gaussianReal 1 1; let P₀ := gaussianReal 0 1
  obtain ⟨hchi, hchi_val⟩ := chiSqDiv_gaussianReal_mean_zero 1
  rw [one_pow] at hchi_val
  have hac : P₁ ≪ P₀ := (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hchi_pos : 0 < chiSqDivReal P₁ P₀ := by
    rw [hchi_val, sub_pos]; linarith [Real.add_one_lt_exp one_ne_zero]
  let S : Set ℝ := {x : ℝ | -1 / 2 ≤ (P₁.rnDeriv P₀ x).toReal - 1 ∧
    (P₁.rnDeriv P₀ x).toReal - 1 ≤ 10}
  have hmeas_r : Measurable (fun x ↦ (P₁.rnDeriv P₀ x).toReal - 1) :=
    (P₁.measurable_rnDeriv P₀).ennreal_toReal.sub measurable_const
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const hmeas_r).inter (measurableSet_le hmeas_r measurable_const)
  have hint_sq := (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi).2
  have hsplit : chiSqDivReal P₁ P₀ =
      (∫ x in S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀) +
        (∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀) := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, ← integral_add_compl hS_meas hint_sq]
  have hS_pos : 0 < ∫ x in S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ := by
    let T : Set ℝ := Set.Ioo 1 2
    have hT_sub_ae : ∀ᵐ x ∂P₀.restrict T, x ∈ S := by
      have hr_sub : ∀ᵐ x ∂P₀, x ∈ T → x ∈ S := by
        filter_upwards [rnDeriv_gaussianReal_mean_zero 1] with x hx hxT
        have hrx : (P₁.rnDeriv P₀ x).toReal = Real.exp (x - 1 / 2) := by
          rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]; ring_nf
        have he1 : 1 < Real.exp (x - 1 / 2) := Real.one_lt_exp_iff.mpr (by linarith [hxT.1])
        have he2 : Real.exp (x - 1 / 2) ≤ Real.exp (3 / 2) :=
          Real.exp_le_exp.mpr (by linarith [hxT.2])
        have he3 : Real.exp (3 / 2) ≤ 11 := by
          have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          have hpow2 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
          nlinarith [pow_pos (Real.exp_pos (1 : ℝ)) 2, Real.exp_pos (3 / 2 : ℝ)]
        exact ⟨by rw [hrx]; linarith, by rw [hrx]; linarith⟩
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact hr_sub.mono fun x hx hxT ↦ hx hxT
    have hT_lt_S : ∫ x in T, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ ≤
        ∫ x in S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ := by
      have hind : ∫ x in T, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ ≤
          ∫ x in T ∩ S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ := by
        rw [← setIntegral_indicator hS_meas]
        refine integral_mono_ae (hint_sq.integrableOn (s := T))
          ((hint_sq.indicator hS_meas).integrableOn (s := T)) ?_
        filter_upwards [hT_sub_ae] with x hx
        simp [Set.indicator_of_mem hx]
      exact hind.trans (setIntegral_mono_set hint_sq.integrableOn
        (ae_of_all _ fun _ ↦ sq_nonneg _) Set.inter_subset_right.eventuallySubset)
    have hT_pos : 0 < ∫ x in T, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ := by
      have h1_4_ae : ∀ᵐ x ∂P₀.restrict T,
          (Real.exp (1 / 2 : ℝ) - 1) ^ 2 ≤ ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [rnDeriv_gaussianReal_mean_zero 1] with x hx hxT
        rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        have hge : Real.exp (1 / 2) ≤ Real.exp (1 * x - 1 ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by linarith [hxT.1])
        have hpos1 : 0 < Real.exp (1 / 2) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
        exact pow_le_pow_left₀ hpos1.le (by linarith) 2
      have hT_meas : 0 < P₀.real T :=
        TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
          (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2)) fun x hx ↦
          ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
      have hc_pos : 0 < (Real.exp (1 / 2 : ℝ) - 1) ^ 2 * P₀.real T :=
        mul_pos (pow_pos (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)]) 2)
          hT_meas
      have hconst := integral_mono_ae (integrableOn_const (C := (Real.exp (1 / 2 : ℝ) - 1) ^ 2))
        (hint_sq.integrableOn (s := T)) h1_4_ae
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hconst
      exact hc_pos.trans_le hconst
    exact hT_pos.trans_le hT_lt_S
  set T_tail := ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀
  have hT_lt : T_tail < chiSqDivReal P₁ P₀ := by linarith
  let cTilde : ℝ := (T_tail / chiSqDivReal P₁ P₀ + 1) / 2
  have hcT_lt : cTilde < 1 := by
    have : T_tail / chiSqDivReal P₁ P₀ < 1 := (div_lt_one hchi_pos).mpr hT_lt
    dsimp only [cTilde]; linarith
  have htail_bd : T_tail < cTilde * chiSqDivReal P₁ P₀ := by
    have hdiv : T_tail / chiSqDivReal P₁ P₀ < cTilde := by
      have : T_tail / chiSqDivReal P₁ P₀ < 1 := (div_lt_one hchi_pos).mpr hT_lt
      dsimp only [cTilde]; linarith
    exact (div_lt_iff₀ hchi_pos).mp hdiv
  let A : ℝ := 20 * ProbabilityTheory.probTvDist P₁ P₀ / ((1 - cTilde) * chiSqDivReal P₁ P₀)
  have hcT_pos : 0 < 1 - cTilde := sub_pos.mpr hcT_lt
  let ε : ℝ := min 1 (Real.sqrt (chiSqDivReal P₁ P₀) / (2 * (A + 1)))
  have hA_nn : 0 ≤ A := by positivity [probTvDist_nonneg P₁ P₀]
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_lt : A * ε < Real.sqrt (chiSqDivReal P₁ P₀) := by
    have h1 : ε ≤ Real.sqrt (chiSqDivReal P₁ P₀) / (2 * (A + 1)) := min_le_right _ _
    have h2 : A * ε ≤ (A / (2 * (A + 1))) * Real.sqrt (chiSqDivReal P₁ P₀) := by
      calc A * ε ≤ A * (Real.sqrt (chiSqDivReal P₁ P₀) / (2 * (A + 1))) :=
            mul_le_mul_of_nonneg_left h1 hA_nn
        _ = (A / (2 * (A + 1))) * Real.sqrt (chiSqDivReal P₁ P₀) := by ring
    have h3 : A / (2 * (A + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact h2.trans_lt ((mul_lt_iff_lt_one_left (Real.sqrt_pos.mpr hchi_pos)).mpr h3)
  let m : ℝ := (1 / 2) / ε; let M : ℝ := 10 / ε
  have hae_bd : ∀ᵐ x ∂P₀.restrict S, -m ≤ relPerturb ε P₁ P₀ x ∧ relPerturb ε P₁ P₀ x ≤ M := by
    rw [ae_restrict_iff' hS_meas]
    exact ae_of_all _ fun x hx ↦
      ⟨by rw [relPerturb_def, show -m = ε⁻¹ * (-1 / 2) by dsimp [m]; ring]
          exact mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr hε_pos.le),
       by rw [relPerturb_def, show M = ε⁻¹ * 10 by dsimp [M]; ring]
          exact mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hε_pos.le)⟩
  refine ⟨ε, m, M, cTilde, S, ⟨hε_pos, by positivity, by positivity, hcT_lt, hac, hchi, hS_meas,
    hae_bd, htail_bd⟩, ?_⟩
  have hmax : max m M = 10 / ε := max_eq_right (div_le_div_of_nonneg_right (by norm_num) hε_pos.le)
  have hΔ : deltaCoeff ε P₁ P₀ = chiSqDivReal P₁ P₀ / ε ^ 2 :=
    deltaCoeff_eq_chiSqDivReal_div hε_pos.ne' hchi
  have heq_lhs : 2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
      ((1 - cTilde) * deltaCoeff ε P₁ P₀) = A * ε := by
    rw [hmax, hΔ]; dsimp only [A]; field_simp [hε_pos.ne', hcT_pos.ne', hchi_pos.ne']; ring
  rwa [heq_lhs]

/-- Disproof of the Section IV.B inequality `√(χ²) ≤ 2 γ TV / ((1 - cTilde) Δ)` lacking `√Δ`:
for `(1 - λ) Q + λ P` on `Bool` (`λ = 1/2`, `Q = Ber(1/2)`, `P = Ber(1)`), taking `ε = 1/8` and
`m = M = 4` gives `Δ = 16`, so `2 γ TV / ((1 - cTilde) Δ) = 1/4 < 1/2 = √(χ²)`. -/
theorem erratum_sec4_convex_comb_missing_delta :
    ∃ (P Q : Measure Bool) (S : Set Bool) (lam ε m M cTilde : ℝ),
      0 < lam ∧ lam < 1 ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsInGenQuasiEps ε m M cTilde ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q
        S ∧
      2 * max m M *
          ProbabilityTheory.probTvDist
            ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q /
          ((1 - cTilde) *
            deltaCoeff ε ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q) <
        Real.sqrt (chiSqDivReal
          ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Q := bernoulliMeasure true false q; let P := bernoulliMeasure true false 1
  let P₁ : Measure Bool := (ENNReal.ofReal (1 - 1 / 2 : ℝ)) • Q + (ENNReal.ofReal (1 / 2 : ℝ)) • P
  let r : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P₁_ber := bernoulliMeasure true false r
  have hP₁_eq : P₁ = P₁_ber := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    simp only [P₁, add_apply, smul_apply, smul_eq_mul]
    rw [← ofReal_measureReal (μ := Q), ← ofReal_measureReal (μ := P),
      ← ofReal_measureReal (μ := P₁_ber), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    cases b <;> [simp only [Q, P, P₁_ber, bernoulli_eval_false_e];
      simp only [Q, P, P₁_ber, bernoulli_eval_true_e]] <;> norm_num [q, r]
  have hP₁_prob : IsProbabilityMeasure P₁ := by rw [hP₁_eq]; infer_instance
  obtain ⟨hPQ, hchi, hrn⟩ :=
    bernoulli_ac_and_chiSq (p := r) (q := q) (by norm_num) (by norm_num)
  rw [show (bernoulliMeasure true false r : Measure Bool) = P₁ from hP₁_eq.symm] at hPQ hchi hrn
  have hrf : (P₁.rnDeriv Q false).toReal = 1 / 2 := by
    rw [hrn false, hP₁_eq, bernoulli_eval_false_e, bernoulli_eval_false_e]; norm_num [q]
  have hrt : (P₁.rnDeriv Q true).toReal = 3 / 2 := by
    rw [hrn true, hP₁_eq, bernoulli_eval_true_e, bernoulli_eval_true_e]; norm_num [q]
  have hchi_eq : chiSqDivReal P₁ Q = 1 / 4 := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false_e, bernoulli_eval_true_e,
      hrf, hrt]
    norm_num [q]
  have htv_eq : ProbabilityTheory.probTvDist P₁ Q = 1 / 4 := by
    rw [hP₁_eq, probTvDist_bool_eq]; norm_num [q]
  have hdelta_eq : deltaCoeff (1 / 8) P₁ Q = 16 := by
    rw [deltaCoeff_eq_chiSqDivReal_div (by norm_num) hchi, hchi_eq]; norm_num
  have htail0 : ∫ x in (Set.univ : Set Bool)ᶜ, ((P₁.rnDeriv Q x).toReal - 1) ^ 2 ∂Q = 0 := by
    rw [Set.compl_univ, MeasureTheory.setIntegral_empty]
  have hnb : IsInGenQuasiEps (1 / 8) 4 4 (1 / 2) P₁ Q Set.univ :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, hPQ, hchi, MeasurableSet.univ,
      ae_of_all _ fun b ↦ by
        cases b <;> rw [relPerturb_def] <;> [rw [hrf]; rw [hrt]] <;> norm_num,
      by rw [htail0, hchi_eq]; norm_num⟩
  refine ⟨P, Q, Set.univ, 1 / 2, 1 / 8, 4, 4, 1 / 2, by norm_num, by norm_num, inferInstance,
    inferInstance, hnb, ?_⟩
  change 2 * max 4 4 * ProbabilityTheory.probTvDist P₁ Q /
      ((1 - 1 / 2) * deltaCoeff (1 / 8) P₁ Q) < Real.sqrt (chiSqDivReal P₁ Q)
  rw [htv_eq, hdelta_eq, hchi_eq, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end ErratumThree

/-! ### Erratum 4: Section IV.A Local Gaussian Family -/

section ErratumFour

private lemma probTvDist_gaussianReal_eq_half_integral_abs (r : ℝ) :
    ProbabilityTheory.probTvDist (gaussianReal r 1) (gaussianReal 0 1) =
      (1 / 2 : ℝ) * ∫ x : ℝ, |gaussianPDFReal 0 1 x - gaussianPDFReal r 1 x| := by
  have hac : gaussianReal r 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous r one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  rw [ProbabilityTheory.probTvDist_def, MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hac]
  have hcongr : (fun x ↦ |1 - ((gaussianReal r 1).rnDeriv (gaussianReal 0 1) x).toReal|)
      =ᵐ[gaussianReal 0 1] fun x ↦ |1 - Real.exp (r * x - r ^ 2 / 2)| := by
    filter_upwards [rnDeriv_gaussianReal_mean_zero r] with x hx
    rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [integral_congr_ae hcongr, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  conv_lhs =>
    rw [← abs_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero), ← abs_mul, mul_sub,
      mul_one, gaussianPDFReal_zero_one_mul_exp]

/-- Disproof of `TV(N(t, 1), N(0, 1)) = |t| / √(2 π)`: for every `t ≠ 0`, strict inequality
`probTvDist (gaussianReal t 1) (gaussianReal 0 1) < |t| / √(2 π)` holds. -/
theorem erratum_sec4a_gaussian_tv_strict_lt {t : ℝ} (ht : t ≠ 0) :
    ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) <
      |t| / Real.sqrt (2 * Real.pi) := by
  have hpos_tv (s : ℝ) (hs : 0 < s) :
      ProbabilityTheory.probTvDist (gaussianReal s 1) (gaussianReal 0 1) <
        s / Real.sqrt (2 * Real.pi) := by
    have hint_abs : Integrable (fun x : ℝ ↦ |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x|)
        volume := ((integrable_gaussianPDFReal 0 1).sub (integrable_gaussianPDFReal s 1)).abs
    have hIic : ∫ x in Set.Iic (s / 2), |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x| =
        cdf (gaussianReal 0 1) (s / 2) - cdf (gaussianReal s 1) (s / 2) := by
      have hcongr : Set.EqOn (fun x ↦ |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x|)
          (fun x ↦ gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x) (Set.Iic (s / 2)) := by
        intro x hx
        have hle : s * x - s ^ 2 / 2 ≤ 0 := by nlinarith [Set.mem_Iic.mp hx]
        have hratio : gaussianPDFReal s 1 x ≤ gaussianPDFReal 0 1 x := by
          rw [← gaussianPDFReal_zero_one_mul_exp]
          exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) (Real.exp_le_one_iff.mpr hle)
        exact abs_of_nonneg (sub_nonneg.mpr hratio)
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
        integral_sub (integrable_gaussianPDFReal 0 1).integrableOn
          (integrable_gaussianPDFReal s 1).integrableOn,
        TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero (s / 2),
        TauCeti.Probability.integral_Iic_gaussianPDFReal s one_ne_zero (s / 2),
        TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (s / 2),
        TauCeti.Probability.cdf_gaussianReal_eq s one_ne_zero (s / 2)]
    have hIoi : ∫ x in Set.Ioi (s / 2), |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x| =
        cdf (gaussianReal 0 1) (s / 2) - cdf (gaussianReal 0 1) (-s / 2) := by
      have hcongr : Set.EqOn (fun x ↦ |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x|)
          (fun x ↦ gaussianPDFReal s 1 x - gaussianPDFReal 0 1 x) (Set.Ioi (s / 2)) := by
        intro x hx
        have hle : 0 ≤ s * x - s ^ 2 / 2 := by nlinarith [Set.mem_Ioi.mp hx]
        have hratio : gaussianPDFReal 0 1 x ≤ gaussianPDFReal s 1 x := by
          rw [← gaussianPDFReal_zero_one_mul_exp s x]
          exact le_mul_of_one_le_right (gaussianPDFReal_nonneg 0 1 x) (Real.one_le_exp hle)
        dsimp only; rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hratio)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_sub (integrable_gaussianPDFReal s 1).integrableOn
          (integrable_gaussianPDFReal 0 1).integrableOn,
        TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf s one_ne_zero (s / 2),
        TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (s / 2)]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub]
      rw [show s - s / 2 = s / 2 by ring, neg_div]
    have hcdf_eq : cdf (gaussianReal s 1) (s / 2) = cdf (gaussianReal 0 1) (-s / 2) := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one s one_ne_zero]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]; congr 1; ring
    have htv_int : ProbabilityTheory.probTvDist (gaussianReal s 1) (gaussianReal 0 1) =
        ∫ u in (-s / 2)..(s / 2), gaussianPDFReal 0 1 u := by
      rw [probTvDist_gaussianReal_eq_half_integral_abs,
        ← integral_add_compl measurableSet_Iic hint_abs, Set.compl_Iic, hIic, hIoi, hcdf_eq]
      have hii := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) (-s / 2) (s / 2)
      have hc1 := TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (s / 2)
      have hc2 := TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (-s / 2)
      simp only [sub_zero, NNReal.coe_one, mul_one] at hii hc1 hc2
      linarith
    rw [htv_int]
    have hconst : ∫ _ in (-s / 2)..(s / 2), (Real.sqrt (2 * Real.pi))⁻¹ =
        s / Real.sqrt (2 * Real.pi) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) (by rw [gaussianPDFReal_def]; fun_prop) continuousOn_const
      (fun u _ ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])))
      ⟨s / 4, ⟨by linarith, by linarith⟩, by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have hexp : Real.exp (-((s / 4) ^ 2 / 2)) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hs])
        exact mul_lt_of_lt_one_right (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) hexp⟩
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · rw [abs_of_neg ht_neg]
    have hneg_eq : ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) =
        ProbabilityTheory.probTvDist (gaussianReal (-t) 1) (gaussianReal 0 1) := by
      rw [probTvDist_gaussianReal_eq_half_integral_abs,
        probTvDist_gaussianReal_eq_half_integral_abs]
      congr 1
      conv_lhs =>
        rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
          integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
      congr 1; congr 1
      · congr 2; ring
      · congr 2; ring
    rw [hneg_eq]
    exact hpos_tv (-t) (neg_pos.mpr ht_neg)
  · rw [abs_of_pos ht_pos]
    exact hpos_tv t ht_pos

/-- Disproof of the Section IV.A asymptotic claim `D_g(N(t,1) ‖ N(0,1)) = (g''(1)/2) t^2 + o(t^2)`
for arbitrary smooth convex generators with finite `χ²`: the `IsD2Generator` function
`g(u) = exp u - exp 1` satisfies `g''(1) = exp 1 > 0` and `chiSqDiv (N(t,1)) (N(0,1)) ≠ ⊤`, yet
`fDiv g (N(t,1)) (N(0,1)) = ⊤` for every `t ≠ 0`. -/
theorem erratum_sec4a_gaussian_fDiv_top {t : ℝ} (ht : t ≠ 0) :
    let g : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp 1
    IsD2Generator g ∧ 0 < iteratedDeriv 2 g 1 ∧
      InformationTheory.chiSqDiv (gaussianReal t 1) (gaussianReal 0 1) ≠ ⊤ ∧
      InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1) = ⊤ := by
  intro g
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ by
    have h := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
    have h1 : a * Real.exp 1 + b * Real.exp 1 = Real.exp 1 := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at h ⊢; dsimp only [g]; linarith⟩
  have hg_d2 : IsD2Generator g :=
    ⟨hg_cvx, by simp [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩
  have hd1 : deriv g = Real.exp := funext fun u ↦
    ((Real.hasDerivAt_exp u).sub_const (Real.exp 1)).deriv
  have hd2_1 : iteratedDeriv 2 g 1 = Real.exp 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, Real.deriv_exp]
  have hchi := (chiSqDiv_gaussianReal_mean_zero t).1
  have hac : gaussianReal t 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous t one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hr_meas : Measurable (fun x ↦ ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal) :=
    ((gaussianReal t 1).measurable_rnDeriv (gaussianReal 0 1)).ennreal_toReal
  have hφ_meas : Measurable (fun x ↦ ENNReal.ofReal
      (g ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal -
        Real.exp 1 * (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1))) :=
    ENNReal.measurable_ofReal.comp (((Real.continuous_exp.measurable.sub measurable_const).comp
      hr_meas).sub (measurable_const.mul (hr_meas.sub measurable_const)))
  have deriv_eq_hd1 : deriv g 1 = Real.exp 1 := by rw [hd1]
  have hfdiv_eq : InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1) =
      ∫⁻ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal
        (g ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal -
          Real.exp 1 * (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1)) ∂volume := by
    have hmul := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
      (measurable_gaussianPDF 0 1).aemeasurable hφ_meas.aemeasurable
    simp only [Pi.mul_apply] at hmul
    rw [fDiv_eq_lintegral_ofReal_sub_deriv hg_d2 hac
        (Or.inl (((by fun_prop : Continuous g).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds)),
      deriv_eq_hd1, ← hmul, ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
  let K : ℝ := max 4 (max |t| (48 / |t| ^ 3))
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  let I : Set ℝ := if 0 < t then Set.Ici K else Set.Iic (-K)
  have hI_meas : MeasurableSet I := by
    dsimp only [I]; split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hI_vol : volume I = ⊤ := by
    dsimp only [I]; split_ifs <;> [exact Real.volume_Ici; exact Real.volume_Iic]
  let c : ℝ := (2 * Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := by positivity
  have hae_vol : ∀ᵐ x ∂volume, x ∈ I →
      ENNReal.ofReal c ≤ gaussianPDF 0 1 x * ENNReal.ofReal
        (g ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal -
          Real.exp 1 * (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1)) := by
    filter_upwards [(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
        (rnDeriv_gaussianReal_mean_zero t)] with x hx hxI
    have hr_eq : ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal =
        Real.exp (t * x - t ^ 2 / 2) := by
      rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    let u : ℝ := t * x / |t|
    have hu_ge_K : K ≤ u := by
      dsimp only [I, u] at hxI ⊢
      split_ifs at hxI with htpos
      · rw [abs_of_pos htpos, mul_div_cancel_left₀ x htpos.ne']; exact Set.mem_Ici.mp hxI
      · have htneg : t < 0 := lt_of_le_of_ne (not_lt.mp htpos) ht
        rw [abs_of_neg htneg, show t * x / -t = -x by field_simp [htneg.ne']]
        exact le_neg.mp (Set.mem_Iic.mp hxI)
    have hu_sq : u ^ 2 = x ^ 2 := by
      dsimp only [u]; rw [div_pow, mul_pow, sq_abs]; field_simp [pow_ne_zero 2 ht]
    have htx_eq : t * x = |t| * u := by dsimp only [u]; field_simp [ht_abs.ne']
    have hz_ge : (|t| / 2) * u ≤ t * x - t ^ 2 / 2 := by
      rw [htx_eq, ← sq_abs t]
      have htu : |t| ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu_ge_K)
      nlinarith
    have hu_nn : 0 ≤ u := le_trans (by norm_num) ((le_max_left _ _).trans hu_ge_K)
    have hz_nn : 0 ≤ t * x - t ^ 2 / 2 :=
      le_trans (mul_nonneg (by positivity) hu_nn) hz_ge
    have hy_ge_z3 : (t * x - t ^ 2 / 2) ^ 3 / 6 ≤ Real.exp (t * x - t ^ 2 / 2) := by
      have hs := Real.sum_le_exp_of_nonneg hz_nn 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ,
        Nat.reduceMul] at hs
      nlinarith [sq_nonneg (t * x - t ^ 2 / 2)]
    have h48_le : 48 ≤ |t| ^ 3 * u := by
      have hu48 : 48 / |t| ^ 3 ≤ u :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hu_ge_K)
      rw [mul_comm]; exact (div_le_iff₀ (pow_pos ht_abs 3)).mp hu48
    have hz3_ge_x2 : x ^ 2 ≤ (t * x - t ^ 2 / 2) ^ 3 / 6 := by
      have h1 : ((|t| / 2) * u) ^ 3 / 6 ≤ (t * x - t ^ 2 / 2) ^ 3 / 6 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by positivity) hu_nn) hz_ge 3)
          (by norm_num)
      have h2 : ((|t| / 2) * u) ^ 3 / 6 = (|t| ^ 3 * u / 48) * u ^ 2 := by ring
      have h3 : u ^ 2 ≤ (|t| ^ 3 * u / 48) * u ^ 2 := by
        exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      linarith [hu_sq]
    set y : ℝ := Real.exp (t * x - t ^ 2 / 2)
    have hx2_le_y : x ^ 2 ≤ y := hz3_ge_x2.trans hy_ge_z3
    have hy_ge16 : 16 ≤ y := by
      have h4u : 4 ≤ u := (le_max_left _ _).trans hu_ge_K
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) h4u 2
        _ = x ^ 2 := hu_sq
        _ ≤ y := hx2_le_y
    have hey_ge : y ^ 3 / 6 ≤ Real.exp y := by
      have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ,
        Nat.reduceMul] at hs
      nlinarith
    have h6y_le : 6 * y ≤ y ^ 3 / 6 := by
      have h36 : (36 : ℝ) ≤ y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h36 (by linarith : 0 ≤ y)]
    have he1_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hdiff_ge : (1 / 2 : ℝ) * Real.exp y ≤ g y - Real.exp 1 * (y - 1) := by
      have he_le : Real.exp 1 * y ≤ 3 * y := mul_le_mul_of_nonneg_right he1_lt.le (by linarith)
      have hsub : 3 * y ≤ (1 / 2 : ℝ) * Real.exp y := by linarith
      dsimp only [g]; linarith
    have hexp_ge : Real.exp (x ^ 2) ≤ Real.exp y := Real.exp_le_exp.mpr hx2_le_y
    have hprod_ge : c ≤ gaussianPDFReal 0 1 x * (g y - Real.exp 1 * (y - 1)) := by
      have hstep : gaussianPDFReal 0 1 x * ((1 / 2 : ℝ) * Real.exp (x ^ 2)) ≤
          gaussianPDFReal 0 1 x * (g y - Real.exp 1 * (y - 1)) :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))
          hdiff_ge) (gaussianPDFReal_nonneg 0 1 x)
      have hsimp : gaussianPDFReal 0 1 x * ((1 / 2 : ℝ) * Real.exp (x ^ 2)) =
          c * Real.exp (x ^ 2 / 2) := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
              ((1 / 2 : ℝ) * Real.exp (x ^ 2))
            = c * (Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2)) := by dsimp only [c]; ring
          _ = c * Real.exp (x ^ 2 / 2) := by rw [← Real.exp_add]; congr 2; ring
      have hone_le : 1 ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
      linarith [mul_le_mul_of_nonneg_left hone_le hc_pos.le]
    rw [hr_eq, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    exact ENNReal.ofReal_le_ofReal hprod_ge
  refine ⟨hg_d2, by rw [hd2_1]; exact Real.exp_pos 1, hchi, eq_top_iff.mpr ?_⟩
  rw [hfdiv_eq]
  calc ⊤ = ENNReal.ofReal c * ⊤ := (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne').symm
    _ = ENNReal.ofReal c * volume I := by rw [hI_vol]
    _ = ∫⁻ _ in I, ENNReal.ofReal c ∂volume := (setLIntegral_const I (ENNReal.ofReal c)).symm
    _ ≤ ∫⁻ x in I, gaussianPDF 0 1 x * ENNReal.ofReal
          (g ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal -
            Real.exp 1 * (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1))
          ∂volume := setLIntegral_mono_ae' hI_meas hae_vol
    _ ≤ ∫⁻ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal
          (g ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal -
            Real.exp 1 * (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1))
          ∂volume := setLIntegral_le_lintegral _ _

/-- Disproof of the pointwise inequality `e^{tx/2} - 1 ≤ e^{tx - t^2/2} - 1` for `x > 0`: for
every `t > 0`, evaluating at `x = t / 2 > 0` yields `e^{tx - t^2/2} - 1 = 0 < e^{tx/2} - 1`. -/
theorem erratum_sec4a_exp_bound_false {t : ℝ} (ht : 0 < t) :
    ∃ x > 0, Real.exp (t * x - t ^ 2 / 2) - 1 < Real.exp ((1 / 2 : ℝ) * t * x) - 1 := by
  refine ⟨t / 2, half_pos ht, ?_⟩
  rw [show t * (t / 2) - t ^ 2 / 2 = 0 by ring, Real.exp_zero, sub_self, sub_pos,
    Real.one_lt_exp_iff]
  positivity

/-- Disproof of the Section IV.A closed-form formula for `cTilde`: the printed formula becomes
negative at `(t = 1, M = 1/100, m = 1/2, ε = 1)` and exceeds `1` at
`(t = 1/100, M = 1, m = 1/10, ε = 1)`. -/
theorem erratum_sec4a_cTilde_formula_invalid :
    let formula (t m M ε : ℝ) : ℝ :=
      (1 / (2 * Real.pi)) * (1 / (Real.exp (t ^ 2) - 1)) *
        ((2 * t * M ^ 2 * ε ^ 2 * Real.log (1 + M * ε)) /
            (t ^ 2 + 4 * Real.log (1 + M * ε) ^ 2) +
          (t * m ^ 2 * ε ^ 2 * Real.log (1 - m * ε)) /
            (t ^ 2 + 4 * Real.log (1 - m * ε) ^ 2))
    formula 1 (1 / 2) (1 / 100) 1 < 0 ∧ 1 < formula (1 / 100) (1 / 10) 1 1 := by
  intro formula
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  refine ⟨?_, ?_⟩
  · have hpre : 0 < (1 / (2 * Real.pi)) * (1 / (Real.exp ((1 : ℝ) ^ 2) - 1)) := by
      have hexp1 : 1 < Real.exp ((1 : ℝ) ^ 2) := Real.one_lt_exp_iff.mpr (by norm_num)
      positivity [Real.pi_pos]
    have ht1 : (2 * 1 * (1 / 100 : ℝ) ^ 2 * 1 ^ 2 * Real.log (1 + (1 / 100) * 1)) /
        ((1 : ℝ) ^ 2 + 4 * Real.log (1 + (1 / 100) * 1) ^ 2) < 1 / 1000 := by
      have hlog_bd : Real.log (1 + (1 / 100 : ℝ) * 1) ≤ 1 / 100 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + (1 / 100) * 1)]
      have hden : (1 : ℝ) ≤ (1 : ℝ) ^ 2 + 4 * Real.log (1 + (1 / 100) * 1) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (1 + (1 / 100 : ℝ) * 1))]
      have hnum : 2 * 1 * (1 / 100 : ℝ) ^ 2 * 1 ^ 2 * Real.log (1 + (1 / 100) * 1) ≤
          2 * (1 / 100 : ℝ) ^ 3 := by nlinarith
      have hle : (2 * 1 * (1 / 100 : ℝ) ^ 2 * 1 ^ 2 * Real.log (1 + (1 / 100) * 1)) /
          ((1 : ℝ) ^ 2 + 4 * Real.log (1 + (1 / 100) * 1) ^ 2) ≤ 2 * (1 / 100 : ℝ) ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        exact hnum.trans (le_mul_of_one_le_right (by positivity) hden)
      linarith
    have ht2 : (1 * (1 / 2 : ℝ) ^ 2 * 1 ^ 2 * Real.log (1 - (1 / 2) * 1)) /
        ((1 : ℝ) ^ 2 + 4 * Real.log (1 - (1 / 2) * 1) ^ 2) < -(1 / 20 : ℝ) := by
      have hsub : (1 - (1 / 2 : ℝ) * 1) = (2 : ℝ)⁻¹ := by norm_num
      rw [hsub, Real.log_inv, neg_sq]
      have hden_pos : 0 < (1 : ℝ) ^ 2 + 4 * Real.log 2 ^ 2 := by positivity
      have hden_lt : (1 : ℝ) ^ 2 + 4 * Real.log 2 ^ 2 < 3 := by nlinarith
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    exact mul_neg_of_pos_of_neg hpre (by linarith)
  · have hexp_pos : 0 < Real.exp ((1 / 100 : ℝ) ^ 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
    have hexp_le : Real.exp ((1 / 100 : ℝ) ^ 2) - 1 ≤ 1 / 9999 := by
      have h1 : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-(1 / 100 : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) ^ 2)]
      have hinv : Real.exp ((1 / 100 : ℝ) ^ 2) = (Real.exp (-(1 / 100 : ℝ) ^ 2))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      have hle : Real.exp ((1 / 100 : ℝ) ^ 2) ≤ 10000 / 9999 := by
        rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
    have hpre : (1000 : ℝ) <
        (1 / (2 * Real.pi)) * (1 / (Real.exp ((1 / 100 : ℝ) ^ 2) - 1)) := by
      have hden_pos : 0 < 2 * Real.pi * (Real.exp ((1 / 100 : ℝ) ^ 2) - 1) := by
        positivity [Real.pi_pos]
      have hden_lt : 2 * Real.pi * (Real.exp ((1 / 100 : ℝ) ^ 2) - 1) < 1 / 1000 := by
        have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
        calc 2 * Real.pi * (Real.exp ((1 / 100 : ℝ) ^ 2) - 1)
            ≤ 2 * Real.pi * (1 / 9999) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity [Real.pi_pos])
          _ < 8 * (1 / 9999) := mul_lt_mul_of_pos_right hpi (by norm_num)
          _ < 1 / 1000 := by norm_num
      have heq : (1 / (2 * Real.pi)) * (1 / (Real.exp ((1 / 100 : ℝ) ^ 2) - 1)) =
          1 / (2 * Real.pi * (Real.exp ((1 / 100 : ℝ) ^ 2) - 1)) :=
        one_div_mul_one_div _ _
      rw [heq, lt_div_iff₀ hden_pos]; linarith
    have ht1 : (0.0069 : ℝ) <
        (2 * (1 / 100 : ℝ) * 1 ^ 2 * 1 ^ 2 * Real.log (1 + 1 * 1)) /
          ((1 / 100 : ℝ) ^ 2 + 4 * Real.log (1 + 1 * 1) ^ 2) := by
      rw [show (1 + (1 : ℝ) * 1) = 2 by norm_num]
      have hden_pos : 0 < (1 / 100 : ℝ) ^ 2 + 4 * Real.log 2 ^ 2 := by positivity
      have hden_lt : (1 / 100 : ℝ) ^ 2 + 4 * Real.log 2 ^ 2 < 2 := by nlinarith
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    have ht2 : -(1 / 3600 : ℝ) ≤
        ((1 / 100 : ℝ) * (1 / 10) ^ 2 * 1 ^ 2 * Real.log (1 - (1 / 10) * 1)) /
          ((1 / 100 : ℝ) ^ 2 + 4 * Real.log (1 - (1 / 10) * 1) ^ 2) := by
      rw [show (1 - (1 / 10 : ℝ) * 1) = 9 / 10 by norm_num]
      have hlog_hi : Real.log (9 / 10 : ℝ) ≤ -(1 / 10 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      have hlog_lo : -(1 / 9 : ℝ) ≤ Real.log (9 / 10 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
        rw [show (10 / 9 : ℝ) = (9 / 10 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
        linarith
      have hden : (1 / 25 : ℝ) ≤ (1 / 100 : ℝ) ^ 2 + 4 * Real.log (9 / 10) ^ 2 := by nlinarith
      have hden_pos : 0 < (1 / 100 : ℝ) ^ 2 + 4 * Real.log (9 / 10) ^ 2 := by linarith
      rw [le_div_iff₀ hden_pos]
      nlinarith
    have hsum : (0.005 : ℝ) <
        (2 * (1 / 100 : ℝ) * 1 ^ 2 * 1 ^ 2 * Real.log (1 + 1 * 1)) /
          ((1 / 100 : ℝ) ^ 2 + 4 * Real.log (1 + 1 * 1) ^ 2) +
          ((1 / 100 : ℝ) * (1 / 10) ^ 2 * 1 ^ 2 * Real.log (1 - (1 / 10) * 1)) /
            ((1 / 100 : ℝ) ^ 2 + 4 * Real.log (1 - (1 / 10) * 1) ^ 2) := by
      linarith
    have h1 := mul_lt_mul hpre hsum.le (by norm_num) (by linarith)
    exact (by norm_num : (1 : ℝ) < 1000 * 0.005).trans h1

end ErratumFour

end Papers.arxiv_2406_00939
