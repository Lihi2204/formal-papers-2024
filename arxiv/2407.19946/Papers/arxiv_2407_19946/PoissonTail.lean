module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Uddalok Sarkar, Divesh Aggarwal,
   Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski, "Engineering an Efficient Approximate
   DNF-Counter", arXiv:2407.19946, https://arxiv.org/abs/2407.19946. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Poisson Additivity and Tail Bounds

Formalization of Claim 1 (`cl:poissonsum`), Fact 1 (`fact:log`), Lemma 3 (`lem:chernoff3`),
Lemma 2 (`lem:chernoff2`), and Lemma 1 (`lem:chernoff`) from `arXiv:2407.19946`
("Engineering an Efficient Approximate DNF-Counter").

All results are proved under standard Lean axioms using Mathlib's `ProbabilityTheory.poissonMeasure`
and TauCeti's Poisson cumulant-generating-function and finite-sum APIs.

## Main definitions

* `Papers.arxiv_2407_19946.poissonTailH`: Canonne's auxiliary function
  `h(z) = 2 * ((1 + z) * log (1 + z) - z) / z ^ 2`.

## Main results

* `Papers.arxiv_2407_19946.poisson_add_hasLaw`: Claim 1 (`cl:poissonsum`, `main.tex:214-217`).
* `Papers.arxiv_2407_19946.poisson_sum_hasLaw`: Finite independent sum of Poisson laws.
* `Papers.arxiv_2407_19946.log_one_add_ge_two_mul_div`: Fact 1 (`fact:log`, `main.tex:1012-1016`).
* `Papers.arxiv_2407_19946.poisson_upper_tail_canonne`,
  `Papers.arxiv_2407_19946.poisson_lower_tail_canonne`: Lemma 3 (`lem:chernoff3`,
  `main.tex:1019-1029`).
* `Papers.arxiv_2407_19946.poisson_upper_tail_le`,
  `Papers.arxiv_2407_19946.poisson_lower_tail_le`: Lemma 2 (`lem:chernoff2`, `main.tex:990-1000`).
* `Papers.arxiv_2407_19946.poisson_chernoff_abs`,
  `Papers.arxiv_2407_19946.poisson_chernoff_upper`: Lemma 1 (`lem:chernoff`, `main.tex:458-467`).
-/

public section

namespace Papers.arxiv_2407_19946

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Claim 1: Additivity of independent Poisson random variables -/

/-- Claim 1 (`cl:poissonsum`, `main.tex:214-217`): the sum of two independent Poisson random
variables with parameters `r₁` and `r₂` has law `Poisson(r₁ + r₂)`. -/
theorem poisson_add_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r₁ r₂ : ℝ≥0} {X Y : Ω → ℕ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (poissonMeasure r₁) P) (hY : HasLaw Y (poissonMeasure r₂) P) :
    HasLaw (X + Y) (poissonMeasure (r₁ + r₂)) P :=
  hXY.hasLaw_add_poissonMeasure hX hY

/-- Finite independent sum of Poisson random variables has Poisson law with summed rate. -/
theorem poisson_sum_hasLaw {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → ℕ} {r : ι → ℝ≥0} {s : Finset ι}
    (hindep : iIndepFun X P) (hlaw : ∀ i ∈ s, HasLaw (X i) (poissonMeasure (r i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (poissonMeasure (∑ i ∈ s, r i)) P :=
  hindep.hasLaw_sum_poissonMeasure hlaw

/-! ### Auxiliary function `h` and Fact 1 (Kozma's logarithm inequality) -/

/-- Auxiliary function `h(z) = 2 * ((1 + z) * log (1 + z) - z) / z ^ 2` used in the Poisson
Chernoff bounds (`main.tex:1011`). Here `Real.log` is the natural logarithm. -/
noncomputable def poissonTailH (z : ℝ) : ℝ :=
  2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2

private lemma hasDerivAt_log_sub_rational (t : ℝ) (ht0 : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - 2 * u / (2 + u))
      (1 / (1 + t) - 4 / (2 + t) ^ 2) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).const_add 1).log (by linarith)
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u / (2 + u)) (4 / (2 + t) ^ 2) t := by
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun u : ℝ ↦ 2 + u) 1 t := (hasDerivAt_id' t).const_add 2
    convert hnum.div hden (by linarith) using 1
    ring
  exact h1.sub h2

/-- Fact 1 (`fact:log`, `main.tex:1012-1016`, Kozma): for all `x ≥ 0`,
`log (1 + x) ≥ 2 * x / (2 + x)`. -/
theorem log_one_add_ge_two_mul_div {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - 2 * t / (2 + t)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
        have ht0 : (0 : ℝ) ≤ t := ht
        linarith
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
        have ht0 : (0 : ℝ) ≤ t := ht
        linarith
    · intro t ht
      have ht0 : 0 < t := by simpa only [interior_Ici, Set.mem_Ioi] using ht
      exact (hasDerivAt_log_sub_rational t ht0).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := by simpa only [interior_Ici, Set.mem_Ioi] using ht
      rw [(hasDerivAt_log_sub_rational t ht0).deriv]
      have hdiff : 1 / (1 + t) - 4 / (2 + t) ^ 2 = t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by
        field_simp
        ring
      rw [hdiff]
      positivity
  have h0 : f 0 ≤ f x := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_self, sub_nonneg] at h0
  exact h0

/-- Lower bound `h(z) ≥ 2 / (2 + z)` for `z > 0`, as in the proof of Lemma 2
(`main.tex:1036-1045`). -/
theorem poissonTailH_ge_two_div {z : ℝ} (hz : 0 < z) :
    2 / (2 + z) ≤ poissonTailH z := by
  rw [poissonTailH, div_le_div_iff₀ (by positivity) (by positivity)]
  have hlog := log_one_add_ge_two_mul_div hz.le
  have hmul : 2 * z ≤ Real.log (1 + z) * (2 + z) := (div_le_iff₀ (by positivity)).mp hlog
  have hstep : 2 * z * (1 + z) ≤ (1 + z) * (Real.log (1 + z) * (2 + z)) := by
    nlinarith
  nlinarith

private lemma hasDerivAt_lower_tail_aux (t : ℝ) (ht1 : t < 1) :
    HasDerivAt (fun v : ℝ ↦ 2 * ((1 - v) * Real.log (1 - v) + v) - v ^ 2)
      (2 * (-Real.log (1 - t) - t)) t := by
  have ha : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hb : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) (-1 / (1 - t)) t := by
    simpa [div_eq_mul_inv] using ha.log (by linarith)
  have h1 : HasDerivAt (fun v : ℝ ↦ (1 - v) * Real.log (1 - v))
      (-(Real.log (1 - t) + 1)) t := by
    convert ha.mul hb using 1
    have hne : 1 - t ≠ 0 := by linarith
    field_simp
    ring
  have hsum : HasDerivAt (fun v : ℝ ↦ (1 - v) * Real.log (1 - v) + v)
      (-(Real.log (1 - t) + 1) + 1) t := h1.add (hasDerivAt_id' t)
  have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  convert (hsum.const_mul 2).sub hsq using 1
  ring

/-- Lower bound `h(-u) ≥ 1` for `u ∈ (0, 1)`, used for the lower tail of Lemma 2. -/
theorem poissonTailH_neg_ge_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    1 ≤ poissonTailH (-u) := by
  have hsq_pos : 0 < (-u) ^ 2 := by
    have : (-u) ^ 2 = u ^ 2 := by ring
    rw [this]; positivity
  rw [poissonTailH, one_le_div hsq_pos]
  let g : ℝ → ℝ := fun t ↦ 2 * ((1 - t) * Real.log (1 - t) + t) - t ^ 2
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ (by fun_prop))
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_)
      linarith [ht.2]
    · intro t ht
      rw [interior_Ico] at ht
      exact (hasDerivAt_lower_tail_aux t ht.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hasDerivAt_lower_tail_aux t ht.2).deriv]
      have hlog_le : Real.log (1 - t) ≤ -t := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith [ht.2])
        linarith
      linarith
  have h0 : g 0 ≤ g u := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0.le
  simp only [g, sub_zero, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_self, sub_nonneg] at h0
  have hlin : (-u) ^ 2 = u ^ 2 := by ring
  have hlin2 : (1 + -u) * Real.log (1 + -u) - -u = (1 - u) * Real.log (1 - u) + u := by
    rw [← sub_eq_add_neg, sub_neg_eq_add]
  rw [hlin, hlin2]
  exact h0

/-! ### Helper connecting `HasLaw X (poissonMeasure r) P` to `Po(ℝ, r)` -/

private lemma hasLaw_natCast_poissonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P where
  aemeasurable := measurable_from_top.comp_aemeasurable hX.aemeasurable
  map_eq := by
    change P.map ((Nat.cast : ℕ → ℝ) ∘ X) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_from_top.aemeasurable hX.aemeasurable,
      hX.map_eq]

private lemma measureReal_preimage_eq_map_natCast {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real {ω | (X ω : ℝ) ∈ s} =
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).real s := by
  have hcast := hasLaw_natCast_poissonMeasure hX
  rw [← hcast.map_eq, Measure.real_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable hcast.aemeasurable hs]
  rfl

/-! ### Lemma 3 (Canonne's Poisson tail bounds) -/

/-- Lemma 3, upper tail (`lem:chernoff3`, `main.tex:1019-1029`, Canonne): for `X ~ Poisson(r)`
with `r > 0` and any `x > 0`,
`P(X ≥ r + x) ≤ exp (-(x ^ 2 / (2 * r)) * h(x / r))`. -/
theorem poisson_upper_tail_canonne {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) :
    P.real {ω | (r : ℝ) + x ≤ (X ω : ℝ)} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ))) * poissonTailH (x / (r : ℝ))) := by
  rw [show {ω | (r : ℝ) + x ≤ (X ω : ℝ)} = {ω | (X ω : ℝ) ∈ Set.Ici ((r : ℝ) + x)} from rfl]
  rw [measureReal_preimage_eq_map_natCast hX measurableSet_Ici]
  have : IsProbabilityMeasure ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    ⟨by rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let t : ℝ := Real.log (1 + x / (r : ℝ))
  have hxr_pos : 0 < x / (r : ℝ) := by positivity
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hint : Integrable (fun y : ℝ ↦ Real.exp (t * y))
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r t
  have hch := ProbabilityTheory.measure_ge_le_exp_cgf (X := fun y : ℝ ↦ y)
    (μ := (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) ((r : ℝ) + x) ht hint
  have hcgf : cgf (fun y : ℝ ↦ y) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t =
      (r : ℝ) * (Real.exp t - 1) :=
    congrFun (TauCeti.Probability.cgf_id_map_cast_poissonMeasure r) t
  refine hch.trans (le_of_eq ?_)
  rw [hcgf]
  congr 1
  have hpos : 0 < 1 + x / (r : ℝ) := by positivity
  have hexp : Real.exp t = 1 + x / (r : ℝ) := Real.exp_log hpos
  rw [hexp, poissonTailH]
  have hrne : (r : ℝ) ≠ 0 := hr.ne'
  have hxne : x ≠ 0 := hx.ne'
  dsimp only [t]
  field_simp
  ring

/-- Lemma 3, lower tail (`lem:chernoff3`, `main.tex:1019-1029`, Canonne): for `X ~ Poisson(r)`
with `r > 0` and any `0 < x < r`,
`P(X ≤ r - x) ≤ exp (-(x ^ 2 / (2 * r)) * h(-x / r))`. -/
theorem poisson_lower_tail_canonne {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) (hxr : x < (r : ℝ)) :
    P.real {ω | (X ω : ℝ) ≤ (r : ℝ) - x} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ))) * poissonTailH (-(x / (r : ℝ)))) := by
  rw [show {ω | (X ω : ℝ) ≤ (r : ℝ) - x} = {ω | (X ω : ℝ) ∈ Set.Iic ((r : ℝ) - x)} from rfl]
  rw [measureReal_preimage_eq_map_natCast hX measurableSet_Iic]
  have : IsProbabilityMeasure ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    ⟨by rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hxr_pos : 0 < x / (r : ℝ) := by positivity
  have hpos : 0 < 1 - x / (r : ℝ) := by
    rw [sub_pos, div_lt_one hr]
    exact hxr
  let t : ℝ := Real.log (1 - x / (r : ℝ))
  have ht : t ≤ 0 := Real.log_nonpos hpos.le (by linarith)
  have hint : Integrable (fun y : ℝ ↦ Real.exp (t * y))
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r t
  have hch := ProbabilityTheory.measure_le_le_exp_cgf (X := fun y : ℝ ↦ y)
    (μ := (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) ((r : ℝ) - x) ht hint
  have hcgf : cgf (fun y : ℝ ↦ y) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t =
      (r : ℝ) * (Real.exp t - 1) :=
    congrFun (TauCeti.Probability.cgf_id_map_cast_poissonMeasure r) t
  refine hch.trans (le_of_eq ?_)
  rw [hcgf]
  congr 1
  have hexp : Real.exp t = 1 - x / (r : ℝ) := Real.exp_log hpos
  rw [hexp, poissonTailH]
  have hrne : (r : ℝ) ≠ 0 := hr.ne'
  have hxne : x ≠ 0 := hx.ne'
  have h1 : 1 + -(x / (r : ℝ)) = 1 - x / (r : ℝ) := by ring
  rw [h1]
  dsimp only [t]
  field_simp
  ring

/-! ### Lemma 2 and Lemma 1 (Simplified Poisson Chernoff bounds) -/

/-- Lemma 2, upper tail (`lem:chernoff2`, `main.tex:990-1000`): for `X ~ Poisson(r)` with `r > 0`
and any `x > 0`, `P(X ≥ r + x) ≤ exp (-x ^ 2 / (2 * r + x))`. -/
theorem poisson_upper_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) :
    P.real {ω | (r : ℝ) + x ≤ (X ω : ℝ)} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ) + x))) := by
  refine (poisson_upper_tail_canonne hX hr hx).trans ?_
  rw [Real.exp_le_exp]
  have hH := poissonTailH_ge_two_div (show 0 < x / (r : ℝ) by positivity)
  have hprod : x ^ 2 / (2 * (r : ℝ) + x) =
      x ^ 2 / (2 * (r : ℝ)) * (2 / (2 + x / (r : ℝ))) := by
    have hrne : (r : ℝ) ≠ 0 := hr.ne'
    have hden : 2 * (r : ℝ) + x ≠ 0 := by positivity
    have hden2 : 2 + x / (r : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hprod]
  have hcoef : 0 ≤ x ^ 2 / (2 * (r : ℝ)) := by positivity
  nlinarith

/-- Upper tail bound also covering `r = 0`: for any `r : ℝ≥0` and `x > 0`,
`P(X ≥ r + x) ≤ exp (-x ^ 2 / (2 * r + x))`. -/
theorem poisson_upper_tail_le_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | (r : ℝ) + x ≤ (X ω : ℝ)} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ) + x))) := by
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hrpos
  · have hr_eq : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    subst hr_eq
    rw [show {ω | ((0 : ℝ≥0) : ℝ) + x ≤ (X ω : ℝ)} =
        {ω | (X ω : ℝ) ∈ Set.Ici (((0 : ℝ≥0) : ℝ) + x)} from rfl]
    rw [measureReal_preimage_eq_map_natCast hX measurableSet_Ici]
    rw [TauCeti.Probability.poissonMeasure_zero, Measure.map_dirac' measurable_from_top]
    have h0not : ((0 : ℕ) : ℝ) ∉ Set.Ici (((0 : ℝ≥0) : ℝ) + x) := by
      simp only [Nat.cast_zero, NNReal.coe_zero, zero_add, Set.mem_Ici, not_le]
      exact hx
    rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem h0not, ENNReal.toReal_zero]
    positivity
  · exact poisson_upper_tail_le hX hrpos hx

/-- Lemma 2, lower tail (`lem:chernoff2`, `main.tex:990-1000`): for `X ~ Poisson(r)` with `r > 0`
and `0 < x < r`, `P(X ≤ r - x) ≤ exp (-x ^ 2 / (2 * r + x))`. -/
theorem poisson_lower_tail_le_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) (hxr : x < (r : ℝ)) :
    P.real {ω | (X ω : ℝ) ≤ (r : ℝ) - x} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ) + x))) := by
  refine (poisson_lower_tail_canonne hX hr hx hxr).trans ?_
  rw [Real.exp_le_exp]
  have hH := poissonTailH_neg_ge_one (show 0 < x / (r : ℝ) by positivity)
    ((div_lt_one hr).mpr hxr)
  have hle : x ^ 2 / (2 * (r : ℝ) + x) ≤ x ^ 2 / (2 * (r : ℝ)) := by
    gcongr
    linarith
  have hcoef : 0 ≤ x ^ 2 / (2 * (r : ℝ)) := by positivity
  nlinarith

/-- Unrestricted lower tail for `X ~ Poisson(r)` (`r > 0`, any `x > 0`), extending Lemma 2 to
`x ≥ r` where `P(X ≤ 0) = exp (-r)` and `P(X < 0) = 0`. -/
theorem poisson_lower_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) :
    P.real {ω | (X ω : ℝ) ≤ (r : ℝ) - x} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ) + x))) := by
  rcases lt_trichotomy x (r : ℝ) with hlt | heq | hgt
  · exact poisson_lower_tail_le_of_lt hX hr hx hlt
  · subst heq
    have hset : {ω | (X ω : ℝ) ≤ (r : ℝ) - (r : ℝ)} =
        {ω | (X ω : ℝ) ∈ ({(0 : ℝ)} : Set ℝ)} := by
      ext ω
      simp only [sub_self, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_nonpos,
        Nat.cast_eq_zero]
    rw [hset, measureReal_preimage_eq_map_natCast hX (measurableSet_singleton 0)]
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)} = {(0 : ℕ)} := by
      ext k; simp
    rw [Measure.real_def, Measure.map_apply measurable_from_top (measurableSet_singleton 0),
      hpre, ← Measure.real_def, TauCeti.Probability.poissonMeasure_real_singleton_zero,
      Real.exp_le_exp]
    have hfrac : (r : ℝ) ^ 2 / (2 * (r : ℝ) + (r : ℝ)) = (r : ℝ) / 3 := by
      have hrne : (r : ℝ) ≠ 0 := hr.ne'
      field_simp
      ring
    linarith
  · have hempty : {ω | (X ω : ℝ) ≤ (r : ℝ) - x} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : (0 : ℝ) ≤ (X ω : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hempty, measureReal_empty]
    positivity

/-- Lemma 1, two-sided bound (`lem:chernoff`, `main.tex:458-467` & `1002-1009`): for
`X ~ Poisson(r)` with `r > 0` and any `x > 0`,
`P(|X - r| ≥ x) ≤ 2 * exp (-x ^ 2 / (2 * r + x))`. -/
theorem poisson_chernoff_abs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x ≤ |(X ω : ℝ) - (r : ℝ)|} ≤
      2 * Real.exp (-(x ^ 2 / (2 * (r : ℝ) + x))) := by
  have : IsFiniteMeasure P := by
    have : IsProbabilityMeasure (P.map X) := by rw [hX.map_eq]; infer_instance
    refine ⟨?_⟩
    have h1 : P Set.univ = (P.map X) Set.univ := by
      rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, Set.preimage_univ]
    rw [h1, measure_univ]
    exact ENNReal.one_lt_top
  have hsub : {ω | x ≤ |(X ω : ℝ) - (r : ℝ)|} ⊆
      {ω | (r : ℝ) + x ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (r : ℝ) - x} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, le_abs] at hω
    rcases hω with h1 | h2
    · exact Or.inl (show (r : ℝ) + x ≤ (X ω : ℝ) by linarith)
    · exact Or.inr (show (X ω : ℝ) ≤ (r : ℝ) - x by linarith)
  have h1 := measureReal_mono (μ := P) hsub
  have h2 := measureReal_union_le (μ := P)
    {ω | (r : ℝ) + x ≤ (X ω : ℝ)} {ω | (X ω : ℝ) ≤ (r : ℝ) - x}
  have hu := poisson_upper_tail_le hX hr hx
  have hl := poisson_lower_tail_le hX hr hx
  linarith

/-- Lemma 1, upper-tail bound (`lem:chernoff`, `main.tex:458-467`): for `X ~ Poisson(r)` with
`r > 0` and any `x > 0`, `P(X - r ≥ x) ≤ exp (-x ^ 2 / (2 * r + x))`. -/
theorem poisson_chernoff_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 0 < (r : ℝ)) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x ≤ (X ω : ℝ) - (r : ℝ)} ≤
      Real.exp (-(x ^ 2 / (2 * (r : ℝ) + x))) := by
  have hset : {ω | x ≤ (X ω : ℝ) - (r : ℝ)} = {ω | (r : ℝ) + x ≤ (X ω : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact poisson_upper_tail_le hX hr hx

end Papers.arxiv_2407_19946
