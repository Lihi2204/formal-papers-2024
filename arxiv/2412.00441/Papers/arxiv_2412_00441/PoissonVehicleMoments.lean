module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_00441.SignalFractionBasics
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# 1D Poisson Vehicle Exponential Moments and Giry Evaluation Kernel

Formalizes the Giry-measurable evaluation kernel on `egoFinSet`, logarithmic integrability bounds
for `condSuccessFactor` along line coordinates, 1D Poisson exponential moments for both nonnegative
complex order (`Re b ≥ 0`) and arbitrary real order (`b : ℝ`, including `b = -1`), and the
ego-street and single-line vehicle PPP laws (`lineVehicleLaw`, `egoStreet_*_moment`,
`lineVehicle_*_moment`) used by the PLCP and BLCP moment proofs of `arXiv:2412.00441v1`.

## Main declarations

- `egoFinSet`, `measurableSet_egoFinSet`: set of locally finite measures on `ℝ`.
- `lineVehicleLaw`, `lineVehicleLaw_def`, `ae_mem_egoFinSet_lineVehicleLaw`,
  `lineVehicleLaw_egoFinSet_compl`, `ae_measure_bad_eq_zero`: 1D Poisson vehicle law on `ℝ` and
  a.s. local finiteness lemmas.
- `poisson_exp_integral_nonneg`, `poisson_1d_complex_moment`, `poisson_1d_real_moment`,
  `egoStreet_complex_moment`, `egoStreet_real_moment`, `lineVehicle_complex_moment`,
  `lineVehicle_real_moment`, `lineVehicle_one_sub_exp_le`: exact Laplace/exponential moment
  identities for 1D Poisson point processes of interferers.
- `measurable_street_u_good`, `integrableOn_neg_log_condSuccessFactor_blcp`,
  `intervalIntegrable_condSuccessFactor_rpow_sub`, `complex_ofReal_exp_cpow`: measurability and
  integrability helpers for PLCP and BLCP line-vehicle integrals.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 4.2 (`Lemma 3`, `Lemma 4`): 1D Poisson vehicle PPP moments on the ego street and
    interfering streets.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-- Scaling a `σ`-finite measure by `ENNReal.ofReal x` preserves `σ`-finiteness. -/
theorem sigmaFinite_ofReal_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (x : ℝ) :
    SigmaFinite ((ENNReal.ofReal x) • μ) :=
  ⟨⟨{ set := spanningSets μ
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top μ n)
      spanning := iUnion_spanningSets μ }⟩⟩

/-! ### Giry Evaluation Kernel and Complex/Real Exponential Helpers -/

/-- Set of measures on `ℝ` that assign finite mass to every compact interval `[-n, n]`. -/
def egoFinSet : Set (Measure ℝ) :=
  {η : Measure ℝ | ∀ n : ℕ, η (Icc (-n : ℝ) n) < ∞}

/-- Defining equation for `egoFinSet`. -/
theorem egoFinSet_def :
    egoFinSet = {η : Measure ℝ | ∀ n : ℕ, η (Icc (-n : ℝ) n) < ∞} := (rfl)

/-- Measurability of `egoFinSet` in the Giry σ-algebra on `Measure ℝ`. -/
theorem measurableSet_egoFinSet : MeasurableSet egoFinSet := by
  have heq : egoFinSet = ⋂ n : ℕ, {η : Measure ℝ | η (Icc (-n : ℝ) n) < ∞} := by
    ext η; simp [egoFinSet_def]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_lt (Measure.measurable_coe measurableSet_Icc) measurable_const

private def giryEvalBSeq (n : ℕ) : Set ℝ :=
  disjointed (fun k : ℕ ↦ Icc (-k : ℝ) k) n

private def giryEvalASeq (n _m : ℕ) : Set (Measure ℝ) :=
  {η : Measure ℝ | η (Icc (-n : ℝ) n) ≤ _m}

private def giryEvalSSeq (n k : ℕ) : Set (Measure ℝ) :=
  egoFinSet ∩ disjointed (giryEvalASeq n) k

private lemma measurableSet_giryEvalBSeq (n : ℕ) : MeasurableSet (giryEvalBSeq n) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_Icc) n

private lemma measurableSet_giryEvalSSeq (n k : ℕ) : MeasurableSet (giryEvalSSeq n k) :=
  measurableSet_egoFinSet.inter (MeasurableSet.disjointed (fun _m ↦
    measurableSet_le (Measure.measurable_coe measurableSet_Icc) measurable_const) k)

private def giryEvalPiece (n k : ℕ) : Kernel (Measure ℝ) ℝ where
  toFun η := @ite _ (η ∈ giryEvalSSeq n k) (Classical.propDecidable _)
    (η.restrict (giryEvalBSeq n)) 0
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun η : Measure ℝ ↦
        (@ite _ (η ∈ giryEvalSSeq n k) (Classical.propDecidable _)
          (η.restrict (giryEvalBSeq n)) 0) s) =
        (giryEvalSSeq n k).indicator (fun η : Measure ℝ ↦ η (s ∩ giryEvalBSeq n)) := by
      ext η; by_cases hη : η ∈ giryEvalSSeq n k <;> simp [hη, Measure.restrict_apply hs]
    rw [heq]
    exact (Measure.measurable_coe (hs.inter (measurableSet_giryEvalBSeq n))).indicator
      (measurableSet_giryEvalSSeq n k)

private instance instIsFiniteKernel_giryEvalPiece (n k : ℕ) :
    IsFiniteKernel (giryEvalPiece n k) := by
  classical
  refine ⟨⟨k, ENNReal.natCast_lt_top k, fun η ↦ ?_⟩⟩
  dsimp [giryEvalPiece]; split_ifs with hη
  · rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (disjointed_subset _ n)).trans
      ((disjointed_subset (giryEvalASeq n) k) hη.2)
  · simp

private def giryEvalKernel : Kernel (Measure ℝ) ℝ :=
  Kernel.sum (fun p : ℕ × ℕ ↦ giryEvalPiece p.1 p.2)

private lemma giryEvalKernel_apply [DecidablePred (· ∈ egoFinSet)] (η : Measure ℝ) :
    giryEvalKernel η = if η ∈ egoFinSet then η else 0 := by
  ext s hs
  rw [giryEvalKernel, Kernel.sum_apply' _ _ hs]
  by_cases hη : η ∈ egoFinSet
  · rw [ite_eq_left hη]
    have htsum : (∑' n : ℕ × ℕ, giryEvalPiece n.1 n.2 η s) =
        ∑' n : ℕ, ∑' k : ℕ, giryEvalPiece n k η s :=
      tsum_prod (f := fun n k ↦ giryEvalPiece n k η s)
    rw [htsum]
    have hrow : ∀ n : ℕ, (∑' k : ℕ, giryEvalPiece n k η s) = η.restrict (giryEvalBSeq n) s := by
      intro n
      have hlt : η (Icc (-n : ℝ) n) < ∞ := by
        rw [egoFinSet_def] at hη; exact hη n
      obtain ⟨m, hm⟩ := exists_nat_ge (η (Icc (-n : ℝ) n)).toReal
      have hm_enn : η ∈ giryEvalASeq n m := by
        simp only [giryEvalASeq, mem_ofPred_eq]
        rw [← ENNReal.ofReal_toReal hlt.ne]
        exact (ENNReal.ofReal_le_ofReal hm).trans (by simp)
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ((iUnion_disjointed (f := giryEvalASeq n)).symm ▸
        mem_iUnion.mpr ⟨m, hm_enn⟩)
      rw [tsum_eq_single k₀]
      · simp [giryEvalPiece, giryEvalSSeq, hη, hk₀]
      · intro k hne
        have hnot : η ∉ disjointed (giryEvalASeq n) k := fun hk ↦
          Set.disjoint_left.mp (disjoint_disjointed (giryEvalASeq n) hne) hk hk₀
        simp [giryEvalPiece, giryEvalSSeq, hnot]
    simp_rw [hrow, Measure.restrict_apply hs]
    have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ s ∩ giryEvalBSeq n) :=
      fun i j hij ↦ (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
    rw [← measure_iUnion hdisj (fun n ↦ hs.inter (measurableSet_giryEvalBSeq n)),
      ← inter_iUnion]
    have huniv : (⋃ n : ℕ, giryEvalBSeq n) = univ := by
      rw [eq_univ_iff_forall]
      intro x; unfold giryEvalBSeq; rw [iUnion_disjointed, mem_iUnion]
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, mem_Icc.mpr ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hn⟩⟩
    rw [huniv, inter_univ]
  · rw [ite_eq_right hη]; simp [giryEvalPiece, giryEvalSSeq, hη]

private lemma measurable_giryEval_integral {α : Type*} [MeasurableSpace α]
    [DecidablePred (· ∈ egoFinSet)]
    {F : α × Measure ℝ → ℝ → ℝ} (hF : Measurable (uncurry F)) :
    Measurable fun q : α × Measure ℝ ↦
      if q.2 ∈ egoFinSet then ∫ v, F q v ∂q.2 else 0 := by
  let κs : ℕ → Kernel (α × Measure ℝ) ℝ := fun m ↦
    (giryEvalPiece (Nat.unpair m).1 (Nat.unpair m).2).comap Prod.snd measurable_snd
  let κ : Kernel (α × Measure ℝ) ℝ := Kernel.sum κs
  have hSFin : IsSFiniteKernel κ := ⟨⟨κs, fun _ ↦ inferInstance, rfl⟩⟩
  have hκ_apply : ∀ q : α × Measure ℝ, κ q = giryEvalKernel q.2 := by
    intro q; ext s hs
    rw [Kernel.sum_apply' _ _ hs, giryEvalKernel, Kernel.sum_apply' _ _ hs]
    exact Equiv.tsum_eq Nat.pairEquiv.symm fun p : ℕ × ℕ ↦ giryEvalPiece p.1 p.2 q.2 s
  have hsm := hF.stronglyMeasurable.integral_kernel_prod_right (κ := κ)
  have heq : (fun q : α × Measure ℝ ↦ if q.2 ∈ egoFinSet then ∫ v, F q v ∂q.2 else 0) =
      fun q ↦ ∫ v, F q v ∂κ q := by
    ext q; simp only [hκ_apply q, giryEvalKernel_apply]; split_ifs <;> simp
  rw [heq]; exact hsm.measurable

/-- Complex power identity `((Real.exp x : ℝ) : ℂ) ^ b = Complex.exp (b * (x : ℂ))`. -/
theorem complex_ofReal_exp_cpow (x : ℝ) (b : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ b = Complex.exp (b * (x : ℂ)) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero (x : ℂ))]
  have hlog : Complex.log (Complex.exp (x : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  rw [hlog, mul_comm]

private lemma complex_ofReal_cpow_eq_exp_neg {y : ℝ} (hy : 0 < y) (b : ℂ) :
    ((y : ℝ) : ℂ) ^ b = Complex.exp (- (b * ((- Real.log y : ℝ) : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le]
  congr 1; push_cast; ring

/-! ### Logarithmic Integrability Bounds for Interferer Factors -/

private lemma integrableOn_log_abs_sub (a b v₀ : ℝ) :
    IntegrableOn (fun v : ℝ ↦ Real.log |v - v₀|) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  · have hi : IntervalIntegrable (fun v : ℝ ↦ Real.log |v - v₀|) volume a b := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log u) volume (a - v₀) (b - v₀) :=
        intervalIntegral.intervalIntegrable_log'
      simpa only [Real.log_abs, sub_add_cancel] using h1.comp_sub_right v₀
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi

private lemma integrableOn_neg_log_condSuccessFactor_bound
    {p β_SF' α a b v₀ M : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hw_low : ∀ v ∈ Icc a b, |v - v₀| ≤ w v) (hw_up : ∀ v ∈ Icc a b, w v ≤ M) :
    IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) (Icc a b) := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))
      (volume.restrict (Icc a b)) := by
    simp_rw [condSuccessFactor_def]
    exact (Real.measurable_log.comp ((measurable_const.div (measurable_const.add
      (measurable_const.mul (hw_meas.pow_const (-α))))).add
      measurable_const)).neg.aestronglyMeasurable
  have h1β : 0 < (1 + β_SF') / p := by positivity
  let C₀ : ℝ := max (Real.log ((1 + β_SF') / p))
    (max (- Real.log (p / (1 + β_SF' * max 1 (M ^ (-α))))) 0)
  have hbound : IntegrableOn (fun v : ℝ ↦ C₀ + |α| * |Real.log (|v - v₀|)|) (Icc a b) :=
    (integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne)).add
      ((integrableOn_log_abs_sub a b v₀).norm.const_mul |α|)
  refine hbound.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  have hae_ne : ∀ᵐ v : ℝ, v ≠ v₀ := by rw [ae_iff]; simp
  filter_upwards [hae_ne] with v hv₀ hv
  have hnonneg : 0 ≤ - Real.log (condSuccessFactor p β_SF' α (w v)) :=
    neg_nonneg.mpr (log_condSuccessFactor_nonpos hp0 hp1 hβ (hw_nonneg v))
  rw [Real.norm_of_nonneg hnonneg]
  have hle_val : - Real.log (condSuccessFactor p β_SF' α (w v)) ≤
      C₀ + |α| * |Real.log (|v - v₀|)| := by
    rcases le_or_gt α 0 with hα | hα
    · have hpow : w v ^ (-α) ≤ max 1 (M ^ (-α)) := by
        rcases le_or_gt (w v) 1 with hw1 | hw1
        · exact (Real.rpow_le_one (hw_nonneg v) hw1 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow (hw_nonneg v) (hw_up v hv) (by linarith)).trans
            (le_max_right _ _)
      have hden_pos : 0 < 1 + β_SF' * max 1 (M ^ (-α)) := by positivity
      have hcf_ge :
          p / (1 + β_SF' * max 1 (M ^ (-α))) ≤ condSuccessFactor p β_SF' α (w v) := by
        rw [condSuccessFactor_def]
        have hwv0 : 0 ≤ w v := hw_nonneg v
        have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        have hdiv : p / (1 + β_SF' * max 1 (M ^ (-α))) ≤ p / (1 + β_SF' * w v ^ (-α)) :=
          div_le_div_of_nonneg_left hp0.le (by positivity)
            (add_le_add_right (mul_le_mul_of_nonneg_left hpow hβ) 1)
        linarith
      have hlog_le := neg_le_neg (Real.log_le_log (div_pos hp0 hden_pos) hcf_ge)
      have hC₀ : - Real.log (p / (1 + β_SF' * max 1 (M ^ (-α)))) ≤ C₀ :=
        (le_max_left _ 0).trans (le_max_right _ _)
      linarith [mul_nonneg (abs_nonneg α) (abs_nonneg (Real.log (|v - v₀|)))]
    · have habs_pos : 0 < |v - v₀| := abs_pos.mpr (sub_ne_zero.mpr hv₀)
      have hm_pos : 0 < min 1 |v - v₀| := lt_min zero_lt_one habs_pos
      have hm_le_w : min 1 |v - v₀| ≤ w v := (min_le_right _ _).trans (hw_low v hv)
      have hden_le : 1 + β_SF' * w v ^ (-α) ≤ (1 + β_SF') * (min 1 |v - v₀|) ^ (-α) := by
        have hpow_le : w v ^ (-α) ≤ (min 1 |v - v₀|) ^ (-α) := by
          rw [Real.rpow_neg (hw_nonneg v), Real.rpow_neg hm_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
            (Real.rpow_le_rpow hm_pos.le hm_le_w hα.le)
        have h1_le : 1 ≤ (min 1 |v - v₀|) ^ (-α) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm_pos (min_le_left _ _) (by linarith)
        nlinarith
      have hcf_ge : p / ((1 + β_SF') * (min 1 |v - v₀|) ^ (-α)) ≤
          condSuccessFactor p β_SF' α (w v) := by
        rw [condSuccessFactor_def]
        have hwv0 : 0 ≤ w v := hw_nonneg v
        have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        have hdiv : p / ((1 + β_SF') * (min 1 |v - v₀|) ^ (-α)) ≤
            p / (1 + β_SF' * w v ^ (-α)) :=
          div_le_div_of_nonneg_left hp0.le (by positivity) hden_le
        linarith
      have hlog_le : - Real.log (condSuccessFactor p β_SF' α (w v)) ≤
          Real.log ((1 + β_SF') / p) + α * (- Real.log (min 1 |v - v₀|)) := by
        have h1 := neg_le_neg (Real.log_le_log (by positivity) hcf_ge)
        have h2 : - Real.log (p / ((1 + β_SF') * (min 1 |v - v₀|) ^ (-α))) =
            Real.log ((1 + β_SF') / p) + α * (- Real.log (min 1 |v - v₀|)) := by
          rw [Real.log_div hp0.ne' (by positivity),
            Real.log_mul (by positivity) (Real.rpow_pos_of_pos hm_pos _).ne',
            Real.log_rpow hm_pos, Real.log_div (by positivity) hp0.ne']
          ring
        linarith
      have hmin_bound : - Real.log (min 1 |v - v₀|) ≤ |Real.log (|v - v₀|)| := by
        rcases le_or_gt |v - v₀| 1 with h1 | h1
        · rw [min_eq_right h1]; exact neg_le_abs _
        · rw [min_eq_left h1.le, Real.log_one, neg_zero]; exact abs_nonneg _
      have hC₀ : Real.log ((1 + β_SF') / p) ≤ C₀ := le_max_left _ _
      rw [abs_of_pos hα]; nlinarith
  exact hle_val

private lemma blcpInterferingDist_ge_abs (r₀ r θ v : ℝ) :
    |v + |Real.cos θ| * (r / Real.sin θ - r₀)| ≤
      √((r / Real.sin θ - r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2) := by
  let c := r / Real.sin θ - r₀
  have hsq : (v + |Real.cos θ| * c) ^ 2 ≤
      (c + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2 := by
    have htrig : |Real.cos θ| ^ 2 + Real.sin θ ^ 2 = 1 := by
      rw [sq_abs, Real.cos_sq_add_sin_sq]
    have hdiff : (c + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2 -
        (v + |Real.cos θ| * c) ^ 2 =
        c ^ 2 * (1 - |Real.cos θ| ^ 2) + v ^ 2 * (|Real.cos θ| ^ 2 + Real.sin θ ^ 2 - 1) := by
      ring
    have h1 : 0 ≤ 1 - |Real.cos θ| ^ 2 := by linarith [sq_nonneg (Real.sin θ)]
    have h2 : |Real.cos θ| ^ 2 + Real.sin θ ^ 2 - 1 = 0 := by linarith
    nlinarith [sq_nonneg c]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- Local integrability of `- log (condSuccessFactor ...)` along a BLCP or PLCP line coordinate
interval `[a, b]`, even when the line passes through the origin `(0, r₀)`. -/
theorem integrableOn_neg_log_condSuccessFactor_blcp
    {p β_SF' α r₀ r θ a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') :
    IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α
      (√((r / Real.sin θ - r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2)))) (Icc a b) := by
  let w : ℝ → ℝ := fun v ↦ √((r / Real.sin θ - r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2)
  let v₀ := - (|Real.cos θ| * (r / Real.sin θ - r₀))
  let M : ℝ := |r / Real.sin θ - r₀| + 2 * max |a| |b|
  change IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) (Icc a b)
  refine integrableOn_neg_log_condSuccessFactor_bound (v₀ := v₀) (M := M) hp0 hp1 hβ
    (by fun_prop)
    (fun v ↦ Real.sqrt_nonneg _)
    (fun v _ ↦ by
      dsimp only [w, v₀]; rw [sub_neg_eq_add]; exact blcpInterferingDist_ge_abs r₀ r θ v)
    (fun v hv ↦ ?_)
  have hv_abs : |v| ≤ max |a| |b| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hv.1],
      hv.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have h1 : |r / Real.sin θ - r₀ + v * (|Real.cos θ|)| ≤
      |r / Real.sin θ - r₀| + max |a| |b| := by
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans hv_abs
  have h2 : |v * Real.sin θ| ≤ max |a| |b| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans hv_abs
  have hm0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  dsimp only [w, M]
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [← sq_abs (r / Real.sin θ - r₀ + v * |Real.cos θ|), ← sq_abs (v * Real.sin θ)]
  nlinarith [abs_nonneg (r / Real.sin θ - r₀ + v * |Real.cos θ|), abs_nonneg (v * Real.sin θ),
    abs_nonneg (r / Real.sin θ - r₀)]

private lemma integrableOn_neg_log_condSuccessFactor_self
    {p β_SF' α R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (_hR : 0 ≤ R) :
    IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α v)) (Icc 0 R) := by
  let w : ℝ → ℝ := fun v ↦ max v 0
  have heq : EqOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α v))
      (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) (Icc 0 R) :=
    fun v hv ↦ by simp [w, max_eq_left hv.1]
  refine (integrableOn_congr_fun heq measurableSet_Icc).mpr ?_
  refine integrableOn_neg_log_condSuccessFactor_bound (v₀ := 0) (M := R) hp0 hp1 hβ
    (measurable_id.max measurable_const) (fun v ↦ le_max_right v 0)
    (fun v hv ↦ by simp [w, max_eq_left hv.1, abs_of_nonneg hv.1])
    (fun v hv ↦ by simp [w, max_eq_left hv.1, hv.2])

/-! ### 1D Poisson Exponential Moment Identities -/

/-- Laplace functional of a Poisson random measure `N` with intensity `Λ` for nonnegative
measurable functions `U ≥ 0` satisfying `exp(U) - 1 ∈ L¹(Λ)`. -/
theorem poisson_exp_integral_nonneg
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {U : X → ℝ} (hU : Measurable U)
    (hU0 : ∀ x, 0 ≤ U x) (hint : Integrable (fun x ↦ Real.exp (U x) - 1) Λ) :
    Integrable (fun ω ↦ Real.exp (∫ x, U x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, U x ∂N ω) ∂P =
        Real.exp (∫ x, (Real.exp (U x) - 1) ∂Λ) := by
  classical
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let A : ℕ → Set X := fun n ↦ {x | ((n : ℝ) + 1)⁻¹ ≤ U x}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_le measurable_const hU
  have hA_fin : ∀ n, Λ (A n) < ∞ := by
    intro n; have hc_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hconst_int : Integrable ((A n).indicator fun _ : X ↦ ((n : ℝ) + 1)⁻¹) Λ := by
      refine hint.mono' (measurable_const.indicator (hA_meas n)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ A n
      · simp only [hx, indicator_of_mem, Real.norm_of_nonneg hc_pos.le]
        have hx' : ((n : ℝ) + 1)⁻¹ ≤ U x := hx
        exact hx'.trans (by linarith [Real.add_one_le_exp (U x)])
      · rw [indicator_of_notMem hx, norm_zero]
        exact sub_nonneg.mpr (Real.one_le_exp (hU0 x))
    exact ((integrableOn_const_iff).mp
      ((integrable_indicator_iff (hA_meas n)).mp hconst_int)).resolve_left
      (by simp [hc_pos.ne'])
  have hA_mono : Monotone A := fun m n hmn x hx ↦
    (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hx
  let Φ : ℕ → SimpleFunc X ℝ≥0∞ := fun n ↦
    SimpleFunc.piecewise (A n) (hA_meas n)
      (SimpleFunc.eapprox (fun x ↦ ENNReal.ofReal (U x)) n) 0
  have hΦ_le : ∀ n x, Φ n x ≤ ENNReal.ofReal (U x) := by
    intro n x; simp only [Φ, SimpleFunc.piecewise_apply]; split_ifs
    · exact ge_of_tendsto (SimpleFunc.tendsto_eapprox hU.ennreal_ofReal x)
        ((eventually_ge_atTop n).mono fun m hm ↦ SimpleFunc.monotone_eapprox _ hm x)
    · exact bot_le
  have hΦ_mono : Monotone Φ := fun m n hmn x ↦ by
    simp only [Φ, SimpleFunc.piecewise_apply]
    by_cases hxm : x ∈ A m
    · simp only [hxm, hA_mono hmn hxm, ↓reduceIte]; exact SimpleFunc.monotone_eapprox _ hmn x
    · simp [hxm]
  let ψ : ℕ → SimpleFunc X ℝ := fun n ↦ (Φ n).map ENNReal.toReal
  have hψ_mono : Monotone ψ := fun m n hmn x ↦
    ENNReal.toReal_mono ((hΦ_le n x).trans_lt ENNReal.ofReal_lt_top).ne (hΦ_mono hmn x)
  have hψ_bd : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ U x := fun n x ↦
    ⟨ENNReal.toReal_nonneg, by
      simpa [ψ, ENNReal.toReal_ofReal (hU0 x)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hΦ_le n x)⟩
  have hψ_supp : ∀ n x, x ∉ A n → ψ n x = 0 := fun n x hx ↦ by simp [ψ, Φ, A, hx]
  have hψ_tend : ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (U x)) := by
    intro x
    by_cases hux : U x = 0
    · have h0 : ∀ n, x ∉ A n := fun n ↦ by simp only [A, mem_ofPred_eq, hux, not_le]; positivity
      simp [ψ, hψ_supp _ x (h0 _), hux]
    · have hpos : 0 < U x := lt_of_le_of_ne (hU0 x) (Ne.symm hux)
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (U x)⁻¹
      have hmem0 : x ∈ A n₀ := by
        simp only [A, mem_ofPred_eq]
        exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (n₀ : ℝ) + 1) hpos).mpr
          (hn₀.le.trans (by linarith))
      have ht0 := (ENNReal.tendsto_toReal (a := ENNReal.ofReal (U x)) ENNReal.ofReal_ne_top).comp
        (SimpleFunc.tendsto_eapprox hU.ennreal_ofReal x)
      rw [ENNReal.toReal_ofReal (hU0 x)] at ht0
      exact ht0.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ by
        simp [ψ, Φ, hA_mono hn hmem0])
  have hψ_step : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, ψ n x ∂N ω)) ∂P =
        ENNReal.ofReal (Real.exp (∫ x, (Real.exp (ψ n x) - 1) ∂Λ)) := by
    intro n; let s : Finset ℝ := (ψ n).range.erase 0
    have hs_fin : ∀ v ∈ s, Λ (ψ n ⁻¹' {v}) < ∞ := fun v hv ↦ by
      refine (measure_mono (s := ψ n ⁻¹' {v}) (t := A n) fun (x : X) (hx : ψ n x = v) ↦ ?_).trans_lt
        (hA_fin n)
      by_contra hnot
      exact Finset.ne_of_mem_erase hv (hx.symm.trans (hψ_supp n x hnot))
    have hae_fin : ∀ᵐ ω ∂P, ∀ v ∈ s, N ω (ψ n ⁻¹' {v}) < ∞ :=
      (eventually_all_finset s).mpr fun v hv ↦
        h.ae_lt_top ((ψ n).measurableSet_fiber v) (hs_fin v hv)
    have hae_int : ∀ᵐ ω ∂P, Integrable (⇑(ψ n)) (N ω) := by
      filter_upwards [hae_fin] with ω hω
      have hdecomp : (⇑(ψ n)) = fun x ↦ ∑ v ∈ s, (ψ n ⁻¹' {v}).indicator (fun _ ↦ v) x := by
        ext x; by_cases hx0 : ψ n x = 0
        · rw [hx0, Finset.sum_eq_zero fun v hv ↦ indicator_of_notMem
            (fun hm : ψ n x = v ↦ Finset.ne_of_mem_erase hv (hm.symm.trans hx0)) _]
        · refine ((Finset.sum_eq_single (ψ n x) (fun v _ hne ↦ ?_) (fun hnot ↦ ?_)).trans
            (indicator_of_mem (s := ψ n ⁻¹' {ψ n x}) rfl _)).symm
          · exact indicator_of_notMem (fun hm : ψ n x = v ↦ hne hm.symm) _
          · exact False.elim (hnot (Finset.mem_erase.mpr ⟨hx0, (ψ n).mem_range_self x⟩))
      rw [hdecomp]
      exact integrable_finsetSum s fun v hv ↦
        (integrable_indicator_iff ((ψ n).measurableSet_fiber v)).mpr
          (integrableOn_const (hω v hv).ne)
    let e : Fin s.card ≃ ↥s := s.equivFin.symm
    let Y : Ω → Fin s.card → ℕ := fun ω j ↦ ⌊(N ω (ψ n ⁻¹' {(e j).1})).toNNReal⌋₊
    have hdisj : (s : Set ℝ).PairwiseDisjoint (fun v ↦ ψ n ⁻¹' {v}) :=
      fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb)
    have hfloor : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊ :=
      (measurable_to_countable' fun m : ℕ ↦ by
        convert measurableSet_Ico (a := (m : ℝ≥0)) (b := (m : ℝ≥0) + 1)
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        exact Nat.floor_eq_iff zero_le).comp ENNReal.measurable_toNNReal
    have hpi :
        HasLaw Y (Measure.pi fun j ↦ poissonMeasure (Λ (ψ n ⁻¹' {(e j).1})).toNNReal) P :=
      ((h.iIndepFun (fun j ↦ (ψ n).measurableSet_fiber _) (fun j ↦ hs_fin _ (e j).2)
        (fun _ _ hne ↦ hdisj (e _).2 (e _).2
          (Subtype.val_injective.ne (e.injective.ne hne)))).comp
        (fun _ x ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ hfloor)).hasLaw_pi
        fun j ↦ h.hasLaw_natFloor ((ψ n).measurableSet_fiber _) (hs_fin _ (e j).2)
    have hae_nat : ∀ᵐ ω ∂P, ∀ j, (N ω).real (ψ n ⁻¹' {(e j).1}) = (Y ω j : ℝ) :=
      ae_all_iff.mpr fun j ↦
        (h.ae_natCast_natFloor_eq ((ψ n).measurableSet_fiber _) (hs_fin _ (e j).2)).mono
          fun _ hω ↦ by rw [measureReal_def, ← hω, ENNReal.toReal_natCast]
    let G : (Fin s.card → ℕ) → ℝ≥0∞ := fun y ↦
      ∏ j : Fin s.card, ENNReal.ofReal ((Real.exp (e j).1) ^ (y j))
    have hG_meas : Measurable G := Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_const.pow (measurable_pi_apply j)).ennreal_ofReal
    have hlhs_eq : (fun ω ↦ ENNReal.ofReal (Real.exp (∫ x, ψ n x ∂N ω))) =ᵐ[P]
        fun ω ↦ G (Y ω) := by
      filter_upwards [hae_int, hae_nat] with ω hωint hωnat
      rw [(ψ n).integral_eq_sum hωint, ← Finset.sum_subset (Finset.erase_subset 0 (ψ n).range)
        fun v hv hv0 ↦ by
          have hv_eq : v = 0 := by_contra fun hne ↦ hv0 (Finset.mem_erase.mpr ⟨hne, hv⟩)
          simp [hv_eq]]
      have hsum_e : (∑ v ∈ s, (N ω).real (ψ n ⁻¹' {v}) • v) =
          ∑ j : Fin s.card, (e j).1 * (Y ω j : ℝ) := by
        rw [← s.sum_attach, ← Finset.univ_eq_attach, ← Equiv.sum_comp e]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, hωnat j, mul_comm]
      rw [hsum_e, Real.exp_sum]
      have hexp_pow : (∏ j : Fin s.card, Real.exp ((e j).1 * (Y ω j : ℝ))) =
          ∏ j : Fin s.card, (Real.exp (e j).1) ^ (Y ω j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_pow, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ pow_nonneg (Real.exp_pos _).le _)]
    rw [lintegral_congr_ae hlhs_eq, ← lintegral_map' hG_meas.aemeasurable hpi.aemeasurable,
      hpi.map_eq]
    let Q := Measure.pi (fun j : Fin s.card ↦
      poissonMeasure (Λ (ψ n ⁻¹' {(e j).1})).toNNReal)
    have _ : ∀ j, IsProbabilityMeasure (poissonMeasure (Λ (ψ n ⁻¹' {(e j).1})).toNNReal) :=
      fun _ ↦ inferInstance
    have hind : iIndepFun
        (fun j (y : Fin s.card → ℕ) ↦ ENNReal.ofReal ((Real.exp (e j).1) ^ (y j))) Q :=
      (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun j k ↦ ENNReal.ofReal ((Real.exp (e j).1) ^ k))
        (fun j ↦ (measurable_const.pow measurable_id).ennreal_ofReal)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun j (y : Fin s.card → ℕ) ↦ ENNReal.ofReal ((Real.exp (e j).1) ^ (y j))) hind
      (fun j ↦ (measurable_const.pow (measurable_pi_apply j)).ennreal_ofReal)]
    have hfacQ : ∀ j : Fin s.card,
        (∫⁻ y, ENNReal.ofReal ((Real.exp (e j).1) ^ (y j)) ∂Q) =
          ENNReal.ofReal (Real.exp ((Real.exp (e j).1 - 1) * Λ.real (ψ n ⁻¹' {(e j).1}))) := by
      intro j
      have hmp : (∫⁻ y : Fin s.card → ℕ, ENNReal.ofReal ((Real.exp (e j).1) ^ (y j)) ∂Q) =
          ∫⁻ k : ℕ, ENNReal.ofReal ((Real.exp (e j).1) ^ k)
            ∂(poissonMeasure (Λ (ψ n ⁻¹' {(e j).1})).toNNReal) :=
        (measurePreserving_eval
          (fun j : Fin s.card ↦ poissonMeasure (Λ (ψ n ⁻¹' {(e j).1})).toNNReal) j).lintegral_comp
          ((measurable_const.pow measurable_id).ennreal_ofReal)
      rw [hmp, lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg (Real.exp_pos _).le k) _
        (hasSum_pow_poissonMeasure _ (Real.exp (e j).1)), measureReal_def]
      rfl
    simp_rw [hfacQ, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
      ← Real.exp_sum]
    congr 2
    have hsum_back : (∑ j : Fin s.card, (Real.exp (e j).1 - 1) * Λ.real (ψ n ⁻¹' {(e j).1})) =
        ∑ v ∈ s, Λ.real (ψ n ⁻¹' {v}) * (Real.exp v - 1) := by
      rw [← s.sum_attach, ← Finset.univ_eq_attach, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum_back]
    have h_pt : (fun x ↦ Real.exp (ψ n x) - 1) =
        fun x ↦ ∑ v ∈ s, (ψ n ⁻¹' {v}).indicator (fun _ ↦ Real.exp v - 1) x := by
      ext x; by_cases hx0 : ψ n x = 0
      · rw [hx0, Real.exp_zero, sub_self, Finset.sum_eq_zero fun v hv ↦ indicator_of_notMem
          (fun hm : ψ n x = v ↦ Finset.ne_of_mem_erase hv (hm.symm.trans hx0)) _]
      · refine ((Finset.sum_eq_single (ψ n x) (fun v _ hne ↦ ?_) (fun hnot ↦ ?_)).trans
          (indicator_of_mem (s := ψ n ⁻¹' {ψ n x}) rfl _)).symm
        · exact indicator_of_notMem (fun hm : ψ n x = v ↦ hne hm.symm) _
        · exact False.elim (hnot (Finset.mem_erase.mpr ⟨hx0, (ψ n).mem_range_self x⟩))
    rw [h_pt, integral_finsetSum s fun v hv ↦
      (integrable_indicator_iff ((ψ n).measurableSet_fiber v)).mpr
        (integrableOn_const (hs_fin v hv).ne)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [integral_indicator_const _ ((ψ n).measurableSet_fiber v), smul_eq_mul]
  have hint_U : Integrable U Λ := by
    refine hint.mono' hU.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hU0 x)]
    linarith [Real.add_one_le_exp (U x)]
  have hae_U : ∀ᵐ ω ∂P, Integrable U (N ω) := h.ae_integrable hU hint_U
  have hmono_lhs : ∀ᵐ ω ∂P, Monotone fun n ↦ ENNReal.ofReal (Real.exp (∫ x, ψ n x ∂N ω)) := by
    filter_upwards [hae_U] with ω hω m n hmn
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    have hψ_int : ∀ k, Integrable (⇑(ψ k)) (N ω) := fun k ↦
      hω.mono' (ψ k).measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hψ_bd k x).1]; exact (hψ_bd k x).2)
    exact integral_mono (hψ_int m) (hψ_int n) (fun x ↦ hψ_mono hmn x)
  have htend_lhs : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (∫ x, ψ n x ∂N ω))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∫ x, U x ∂N ω)))) := by
    filter_upwards [hae_U] with ω hω
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ?_)
    exact tendsto_integral_of_dominated_convergence U
      (fun n ↦ (ψ n).measurable.aestronglyMeasurable) hω
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hψ_bd n x).1]; exact (hψ_bd n x).2)
      (ae_of_all _ hψ_tend)
  have hmeas_n : ∀ n : ℕ, Measurable fun ω ↦ ENNReal.ofReal (Real.exp (∫ x, ψ n x ∂N ω)) :=
    fun n ↦ (((ψ n).measurable.stronglyMeasurable.integral_kernel
      (κ := ⟨N, h.measurable⟩)).measurable.exp).ennreal_ofReal
  have hlin_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, U x ∂N ω)) ∂P =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (U x) - 1) ∂Λ)) := by
    have ht1 := lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hmeas_n n).aemeasurable)
      hmono_lhs htend_lhs
    simp_rw [hψ_step] at ht1
    refine tendsto_nhds_unique ht1 (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ?_))
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (U x) - 1)
      (fun n ↦ ((ψ n).measurable.exp.sub measurable_const).aestronglyMeasurable) hint
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦
        (Real.continuous_exp.sub continuous_const).continuousAt.tendsto.comp (hψ_tend x))
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hψ_bd n x).1))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr (hψ_bd n x).2) 1
  have haesm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (∫ x, U x ∂N ω)) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
      ((ψ n).measurable.stronglyMeasurable.integral_kernel
        (κ := ⟨N, h.measurable⟩)).measurable.exp.aestronglyMeasurable) ?_
    filter_upwards [hae_U] with ω hω
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    exact tendsto_integral_of_dominated_convergence U
      (fun n ↦ (ψ n).measurable.aestronglyMeasurable) hω
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hψ_bd n x).1]; exact (hψ_bd n x).2)
      (ae_of_all _ hψ_tend)
  have hfin_exp : HasFiniteIntegral (fun ω ↦ Real.exp (∫ x, U x ∂N ω)) P := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (fun ω ↦ ‖Real.exp (∫ x, U x ∂N ω)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (∫ x, U x ∂N ω)) := by
      ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hen, hlin_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨⟨haesm_exp, hfin_exp⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) haesm_exp,
    hlin_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Complex moment `0 ≤ s.re` for a 1D Poisson random measure of vehicles along `[a, b] ⊆ T`. -/
theorem poisson_1d_complex_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ} {T : Set ℝ}
    {lamV : ℝ} (hlamV : 0 ≤ lamV)
    (hN : IsPoissonRandomMeasure P N ((ENNReal.ofReal lamV) • (volume.restrict T)))
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T)
    {p β_SF' α : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hw_int : IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) (Icc a b))
    {s : ℂ} (hs : 0 ≤ s.re) :
    ∫ ω, ((Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω) :
        ℝ) : ℂ) ^ s ∂P =
      Complex.exp (- (lamV : ℂ) * ∫ v in a..b,
        (1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ s)) := by
  let Λ : Measure ℝ := (ENNReal.ofReal lamV) • (volume.restrict T)
  let u : ℝ → ℝ := (Icc a b).indicator
    (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))
  have hu_meas : Measurable u := by
    simp_rw [u, condSuccessFactor_def]
    exact (Real.measurable_log.comp ((measurable_const.div (measurable_const.add
      (measurable_const.mul (hw_meas.pow_const (-α))))).add measurable_const)).neg.indicator
      measurableSet_Icc
  have hu_nonneg : ∀ v, 0 ≤ u v := fun v ↦ by
    by_cases hv : v ∈ Icc a b
    · simp only [u, hv, indicator_of_mem, neg_nonneg]
      exact log_condSuccessFactor_nonpos hp0 hp1 hβ (hw_nonneg v)
    · simp [u, hv]
  have hu_int : Integrable u Λ :=
    (((integrable_indicator_iff measurableSet_Icc).mpr hw_int).mono_measure
      Measure.restrict_le_self).smul_measure ENNReal.ofReal_ne_top
  have hae_u : ∀ᵐ ω ∂P, Integrable u (N ω) := hN.ae_integrable hu_meas hu_int
  let g : ℝ → ℂ := fun v ↦ s * (u v : ℂ)
  have hg_meas : Measurable g := measurable_const.mul hu_meas.complex_ofReal
  have hg_re : ∀ v, 0 ≤ (g v).re := fun v ↦ by
    simp only [g, Complex.re_mul_ofReal]; exact mul_nonneg hs (hu_nonneg v)
  have hg_int : Integrable (fun v ↦ min ‖g v‖ 1) Λ := by
    have hΛ_icc : Λ (Icc a b) < ∞ := by
      simp only [Λ, smul_apply, Measure.restrict_apply measurableSet_Icc,
        inter_eq_self_of_subset_left hsub, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine (((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := hΛ_icc.ne))).mono'
      (hg_meas.norm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_))
    by_cases hv : v ∈ Icc a b
    · simp only [hv, indicator_of_mem, Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
    · simp [g, u, hv]
  have hlap := (hN.complex_laplace_eq hg_meas hg_re hg_int).2
  have hlhs : ∫ ω, ((Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω) :
      ℝ) : ℂ) ^ s ∂P = ∫ ω, Complex.exp (- ∫ v, g v ∂N ω) ∂P := by
    refine integral_congr_ae (hae_u.mono fun ω _ ↦ ?_)
    dsimp only; rw [complex_ofReal_exp_cpow]; congr 1
    have hlog_eq : ∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω =
        - ∫ v, u v ∂N ω := by
      rw [← integral_indicator measurableSet_Icc, ← integral_neg]
      congr 1 with v; by_cases hv : v ∈ Icc a b <;> simp [u, hv]
    have hg_eq : ∫ v, g v ∂N ω = s * ((∫ v, u v ∂N ω : ℝ) : ℂ) := by
      simp only [g]; rw [integral_const_mul, integral_complex_ofReal]
    rw [hlog_eq, hg_eq, Complex.ofReal_neg]; ring
  rw [hlhs, hlap]; congr 1
  have hrhs_eq : (fun v ↦ 1 - Complex.exp (- g v)) =
      (Icc a b).indicator (fun v ↦ 1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ s) := by
    ext v; by_cases hv : v ∈ Icc a b
    · simp only [hv, indicator_of_mem, g, u]
      rw [complex_ofReal_cpow_eq_exp_neg (condSuccessFactor_pos hp0 hp1 hβ (hw_nonneg v)) s]
    · simp [g, u, hv]
  rw [hrhs_eq, integral_smul_measure, ENNReal.toReal_ofReal hlamV, Complex.real_smul,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, neg_mul]

/-- Arbitrary real moment `s : ℝ` (including `s < 0`) for a 1D Poisson random measure on
`[a, b] ⊆ T` when `0 < p < 1`. -/
theorem poisson_1d_real_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ} {T : Set ℝ}
    {lamV : ℝ} (hlamV : 0 ≤ lamV)
    (hN : IsPoissonRandomMeasure P N ((ENNReal.ofReal lamV) • (volume.restrict T)))
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T)
    {p β_SF' α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF')
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ v, 0 ≤ w v) (s : ℝ) :
    Integrable (fun ω ↦
      (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω)) ^ s) P ∧
      ∫ ω, (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω)) ^ s ∂P =
        Real.exp (- lamV * ∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ s)) := by
  let Λ : Measure ℝ := (ENNReal.ofReal lamV) • (volume.restrict T)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hw_int : IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))
      (Icc a b) := by
    have hmeas : AEStronglyMeasurable
        (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))
        (volume.restrict (Icc a b)) := by
      simp_rw [condSuccessFactor_def]
      exact (Real.measurable_log.comp ((measurable_const.div (measurable_const.add
        (measurable_const.mul (hw_meas.pow_const (-α))))).add
        measurable_const)).neg.aestronglyMeasurable
    refine (integrableOn_const (C := - Real.log (1 - p))
      (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun v _ ↦ ?_
    have hneg := neg_nonneg.mpr
      (log_condSuccessFactor_nonpos (α := α) hp0 hp1.le hβ (hw_nonneg v))
    rw [Real.norm_of_nonneg hneg]
    exact neg_le_neg (Real.log_le_log h1p (sub_le_condSuccessFactor hp0.le hβ (hw_nonneg v)))
  rcases le_or_gt 0 s with hs | hs
  · have hc := poisson_1d_complex_moment hlamV hN hab hsub hp0 hp1.le hβ hw_meas hw_nonneg
      hw_int (s := (s : ℂ)) (by simpa using hs)
    have hint : Integrable (fun ω ↦
        (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω)) ^ s) P := by
      have _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
      have hmeas : Measurable fun ω ↦
          (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω)) ^ s := by
        let u : ℝ → ℝ := (Icc a b).indicator
          (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))
        have hu_meas : Measurable u := by
          simp_rw [u, condSuccessFactor_def]
          exact (Real.measurable_log.comp ((measurable_const.div (measurable_const.add
            (measurable_const.mul (hw_meas.pow_const (-α))))).add
            measurable_const)).neg.indicator measurableSet_Icc
        have heq_fn : (fun ω ↦
            (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω)) ^ s) =
            fun ω ↦ (Real.exp (- ∫ v, u v ∂N ω)) ^ s := by
          ext ω; congr 2; rw [← integral_indicator measurableSet_Icc, ← integral_neg]
          congr 1 with v; by_cases hv : v ∈ Icc a b <;> simp [u, hv]
        rw [heq_fn]
        exact (hu_meas.stronglyMeasurable.integral_kernel
          (κ := ⟨N, hN.measurable⟩)).measurable.neg.exp.pow_const s
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      have hexp_le :
          Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (integral_nonpos_of_ae (ae_of_all _ fun v ↦
          log_condSuccessFactor_nonpos hp0 hp1.le hβ (hw_nonneg v)))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le s)]
      exact Real.rpow_le_one (Real.exp_pos _).le hexp_le hs
    refine ⟨hint, Complex.ofReal_injective ?_⟩
    have hlhs : (∫ ω, ((Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v))
        ∂N ω) : ℝ) : ℂ) ^ (s : ℂ) ∂P) =
        ((∫ ω, (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v))
          ∂N ω)) ^ s ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (Complex.ofReal_cpow (Real.exp_pos _).le s).symm)
    have hrhs : Complex.exp (- (lamV : ℂ) * ∫ v in a..b,
        (1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ (s : ℂ))) =
        ((Real.exp (- lamV * ∫ v in a..b,
          (1 - (condSuccessFactor p β_SF' α (w v)) ^ s)) : ℝ) : ℂ) := by
      have hint_eq : (∫ v in a..b, (1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ (s : ℂ))) =
          ((∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ s) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [← Complex.ofReal_cpow (condSuccessFactor_pos hp0 hp1.le hβ (hw_nonneg v)).le s]
        push_cast; rfl
      rw [hint_eq, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
    exact hlhs.symm.trans (hc.trans hrhs)
  · let U : ℝ → ℝ := (Icc a b).indicator
      (fun v ↦ (-s) * (- Real.log (condSuccessFactor p β_SF' α (w v))))
    have hU_meas : Measurable U := by
      simp_rw [U, condSuccessFactor_def]
      exact (measurable_const.mul (Real.measurable_log.comp ((measurable_const.div
        (measurable_const.add (measurable_const.mul (hw_meas.pow_const (-α))))).add
        measurable_const)).neg).indicator measurableSet_Icc
    have hU0 : ∀ v, 0 ≤ U v := fun v ↦ by
      by_cases hv : v ∈ Icc a b
      · simp only [U, hv, indicator_of_mem]
        exact mul_nonneg (by linarith) (neg_nonneg.mpr
          (log_condSuccessFactor_nonpos hp0 hp1.le hβ (hw_nonneg v)))
      · simp [U, hv]
    have hU_int : Integrable (fun v ↦ Real.exp (U v) - 1) Λ := by
      have hΛ_icc : Λ (Icc a b) < ∞ := by
        simp only [Λ, smul_apply, Measure.restrict_apply measurableSet_Icc,
          inter_eq_self_of_subset_left hsub, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      refine (((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := (1 - p) ^ s - 1) (hs := hΛ_icc.ne))).mono'
        (hU_meas.exp.sub measurable_const).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_))
      by_cases hv : v ∈ Icc a b
      · have hpos := condSuccessFactor_pos (α := α) hp0 hp1.le hβ (hw_nonneg v)
        have hexp_eq : Real.exp (U v) = (condSuccessFactor p β_SF' α (w v)) ^ s := by
          simp only [U, hv, indicator_of_mem]; rw [Real.rpow_def_of_pos hpos]; congr 1; ring
        have hle : (condSuccessFactor p β_SF' α (w v)) ^ s ≤ (1 - p) ^ s :=
          Real.rpow_le_rpow_of_nonpos h1p (sub_le_condSuccessFactor hp0.le hβ (hw_nonneg v)) hs.le
        have hge : 1 ≤ (condSuccessFactor p β_SF' α (w v)) ^ s :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos
            (condSuccessFactor_le_one hp0.le hβ (hw_nonneg v)) hs.le
        simp only [hv, indicator_of_mem, hexp_eq, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
        exact sub_le_sub_right hle 1
      · simp [U, hv]
    obtain ⟨hint, heq⟩ := poisson_exp_integral_nonneg hN hU_meas hU0 hU_int
    have hu_meas : Measurable ((Icc a b).indicator
        (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))) := by
      simp_rw [condSuccessFactor_def]
      exact (Real.measurable_log.comp ((measurable_const.div (measurable_const.add
        (measurable_const.mul (hw_meas.pow_const (-α))))).add measurable_const)).neg.indicator
        measurableSet_Icc
    have hu_int : Integrable ((Icc a b).indicator
        (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v)))) Λ :=
      (((integrable_indicator_iff measurableSet_Icc).mpr hw_int).mono_measure
        Measure.restrict_le_self).smul_measure ENNReal.ofReal_ne_top
    have hae_u := hN.ae_integrable hu_meas hu_int
    have hpt_ae : (fun ω ↦ Real.exp (∫ v, U v ∂N ω)) =ᵐ[P]
        fun ω ↦ (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂N ω)) ^
          s := by
      filter_upwards [hae_u] with ω _
      rw [← Real.exp_mul]; congr 1
      have hU_eq : U = fun v ↦ (-s) * (Icc a b).indicator
          (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) v := by
        ext v; by_cases hv : v ∈ Icc a b <;> simp [U, hv]
      have hneg_eq : (∫ v, (Icc a b).indicator
          (fun v ↦ Real.log (condSuccessFactor p β_SF' α (w v))) v ∂N ω) =
          - ∫ v, (Icc a b).indicator
            (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) v ∂N ω := by
        rw [← integral_neg]; congr 1 with v; by_cases hv : v ∈ Icc a b <;> simp [hv]
      rw [hU_eq, integral_const_mul, ← integral_indicator measurableSet_Icc, hneg_eq]; ring
    refine ⟨hint.congr hpt_ae, ?_⟩
    rw [← integral_congr_ae hpt_ae, heq]; congr 1
    have hrhs_eq : (fun v ↦ Real.exp (U v) - 1) =
        (Icc a b).indicator (fun v ↦ (condSuccessFactor p β_SF' α (w v)) ^ s - 1) := by
      ext v; by_cases hv : v ∈ Icc a b
      · have hpos := condSuccessFactor_pos (α := α) hp0 hp1.le hβ (hw_nonneg v)
        simp only [U, hv, indicator_of_mem]; rw [Real.rpow_def_of_pos hpos]; congr 2; ring
      · simp [U, hv]
    have hint_neg : (∫ v in a..b, ((condSuccessFactor p β_SF' α (w v)) ^ s - 1)) =
        - ∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hrhs_eq, integral_smul_measure, ENNReal.toReal_ofReal hlamV, smul_eq_mul,
      integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left hsub, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, hint_neg]; ring

/-- Ego-street complex `b`-th moment (`0 ≤ b.re`) on `[0, R]` for vehicle intensity `lamV`. -/
theorem egoStreet_complex_moment
    {lamV p β_SF' α R : ℝ} {b : ℂ}
    (hb : 0 ≤ b.re) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hR : 0 < R) :
    ∫ ω₁ : Measure ℝ,
      ((Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) : ℝ) : ℂ) ^ b
      ∂(@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R)))
        (sigmaFinite_ofReal_smul _ _)) =
      Complex.exp (- (lamV : ℂ) * ∫ v in (0 : ℝ)..R,
        (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ b)) := by
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc 0 R)) lamV
  let w : ℝ → ℝ := fun v ↦ max v 0
  have hw_eq : ∀ v ∈ Icc 0 R, w v = v := fun v hv ↦ max_eq_left hv.1
  have hw_int : IntegrableOn (fun v ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) (Icc 0 R) :=
    (integrableOn_congr_fun (f := fun v ↦ - Real.log (condSuccessFactor p β_SF' α v))
      (fun v hv ↦ by dsimp only; rw [hw_eq v hv]) measurableSet_Icc).mp
      (integrableOn_neg_log_condSuccessFactor_self (α := α) hp0 hp1 hβ hR.le)
  have hmom := poisson_1d_complex_moment hlamV
    (isPoissonRandomMeasure_poissonLaw ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R))))
    hR.le (Subset.refl _) hp0 hp1 hβ (measurable_id.max measurable_const)
    (fun v ↦ le_max_right v 0) hw_int hb
  have hlhs_eq : (fun ω₁ : Measure ℝ ↦
      ((Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) : ℝ) : ℂ) ^ b) =
      fun ω₁ : Measure ℝ ↦
      ((Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α (w v)) ∂ω₁) : ℝ) :
        ℂ) ^ b := by
    ext ω₁; congr 3; exact setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by rw [hw_eq v hv]
  have hrhs_eq : (∫ v in (0 : ℝ)..R, (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ b)) =
      ∫ v in (0 : ℝ)..R, (1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ b) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hR.le] at hv; rw [hw_eq v hv]
  rw [hlhs_eq, hrhs_eq]; exact hmom

/-- Ego-street real `b`-th moment (`b : ℝ`) on `[0, R]` for `0 < p < 1`. -/
theorem egoStreet_real_moment
    {lamV p β_SF' α R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hR : 0 < R) (b : ℝ) :
    Integrable (fun ω₁ : Measure ℝ ↦
      (Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ b)
      (@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R)))
        (sigmaFinite_ofReal_smul _ _)) ∧
      ∫ ω₁ : Measure ℝ,
        (Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ b
        ∂(@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R)))
          (sigmaFinite_ofReal_smul _ _)) =
        Real.exp (- lamV * ∫ v in (0 : ℝ)..R, (1 - (condSuccessFactor p β_SF' α v) ^ b)) := by
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc 0 R)) lamV
  let w : ℝ → ℝ := fun v ↦ max v 0
  have hw_eq : ∀ v ∈ Icc 0 R, w v = v := fun v hv ↦ max_eq_left hv.1
  obtain ⟨hint, hmom⟩ := poisson_1d_real_moment hlamV
    (isPoissonRandomMeasure_poissonLaw ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R))))
    hR.le (Subset.refl _) hp0 hp1 hβ (measurable_id.max measurable_const)
    (fun v ↦ le_max_right v 0) b
  have hlhs_eq : (fun ω₁ : Measure ℝ ↦
      (Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ b) =
      fun ω₁ : Measure ℝ ↦
      (Real.exp (∫ v in Icc 0 R, Real.log (condSuccessFactor p β_SF' α (w v)) ∂ω₁)) ^ b := by
    ext ω₁; congr 2; exact setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by rw [hw_eq v hv]
  have hrhs_eq : (∫ v in (0 : ℝ)..R, (1 - (condSuccessFactor p β_SF' α v) ^ b)) =
      ∫ v in (0 : ℝ)..R, (1 - (condSuccessFactor p β_SF' α (w v)) ^ b) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hR.le] at hv; rw [hw_eq v hv]
  rw [hlhs_eq, hrhs_eq]; exact ⟨hint, hmom⟩

/-! ### Single-Street Vehicle Law and Line-Integral Helpers -/

/-- Law of the 1D Poisson point process of vehicles with intensity `lamV` along a single street. -/
def lineVehicleLaw (lamV : ℝ) : Measure (Measure ℝ) :=
  @Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume : Measure ℝ))
    (sigmaFinite_ofReal_smul _ _)

/-- Defining equation for `lineVehicleLaw`. -/
theorem lineVehicleLaw_def (lamV : ℝ) :
    lineVehicleLaw lamV =
      @Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume : Measure ℝ))
        (sigmaFinite_ofReal_smul _ _) := (rfl)

/-- `lineVehicleLaw lamV` is a probability measure. -/
instance isProbabilityMeasure_lineVehicleLaw (lamV : ℝ) :
    IsProbabilityMeasure (lineVehicleLaw lamV) := by
  have := sigmaFinite_ofReal_smul (volume : Measure ℝ) lamV
  rw [lineVehicleLaw_def]; infer_instance

/-- A 1D vehicle PPP realization `η` under `lineVehicleLaw lamV` is almost surely locally finite
(`η ∈ egoFinSet`). -/
theorem ae_mem_egoFinSet_lineVehicleLaw (lamV : ℝ) :
    ∀ᵐ η ∂(lineVehicleLaw lamV), η ∈ egoFinSet := by
  have := sigmaFinite_ofReal_smul (volume : Measure ℝ) lamV
  change ∀ᵐ η : Measure ℝ ∂(lineVehicleLaw lamV), ∀ n : ℕ, η (Icc (-n : ℝ) n) < ∞
  rw [ae_all_iff]; intro n
  have hp := isPoissonRandomMeasure_poissonLaw ((ENNReal.ofReal lamV) • (volume : Measure ℝ))
  have hfin : ((ENNReal.ofReal lamV) • (volume : Measure ℝ)) (Icc (-n : ℝ) n) < ∞ := by
    simp only [smul_apply, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact hp.ae_lt_top measurableSet_Icc hfin

/-- The complement of `egoFinSet` has measure zero under `lineVehicleLaw lamV`. -/
theorem lineVehicleLaw_egoFinSet_compl (lamV : ℝ) :
    (lineVehicleLaw lamV) egoFinSetᶜ = 0 :=
  ae_iff.mp (ae_mem_egoFinSet_lineVehicleLaw lamV)

/-- A `Λ`-null measurable subset `Bad` receives zero points almost surely under `Λ.poissonLaw`. -/
theorem ae_measure_bad_eq_zero {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {Bad : Set X} (hBad : MeasurableSet Bad) (h0 : Λ Bad = 0) :
    ∀ᵐ ω ∂(Λ.poissonLaw), ω Bad = 0 := by
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  have hfin : Λ Bad < ∞ := by simp [h0]
  have hfloor := hp.hasLaw_natFloor hBad hfin
  have hae := hp.ae_natCast_natFloor_eq hBad hfin
  dsimp only [id] at hfloor hae
  have hmem : ∀ᵐ n : ℕ ∂((Λ.poissonLaw).map fun ω : Measure X ↦ ⌊(ω Bad).toNNReal⌋₊),
      n ∈ ({0} : Set ℕ) := by
    rw [hfloor.map_eq, h0]
    simp [poissonMeasure_zero]
  have hzero : ∀ᵐ ω ∂(Λ.poissonLaw), ⌊(ω Bad).toNNReal⌋₊ = 0 := by
    simpa using (ae_map_iff hfloor.aemeasurable (measurableSet_singleton 0)).mp hmem
  filter_upwards [hae, hzero] with ω h1 h2
  rw [← h1, h2, Nat.cast_zero]

/-- Elementary truncation inequality `min (a * u) 1 ≤ max a 1 * min u 1` for `0 ≤ a, u`. -/
theorem min_mul_le_max_mul_min {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    min (a * u) 1 ≤ max a 1 * min u 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · exact (min_le_min_right 1 (mul_le_of_le_one_left hu ha1)).trans
      (le_mul_of_one_le_left (le_min hu zero_le_one) (le_max_right a 1))
  · have h1 : min (a * u) 1 ≤ a * min u 1 := by
      rw [mul_min_of_nonneg _ _ ha, mul_one]; exact min_le_min_left (a * u) ha1.le
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left a 1) (le_min hu zero_le_one))

/-- Elementary bound `1 - exp(-z) ≤ min z 1` for `z ≥ 0`. -/
theorem one_sub_exp_neg_le_min {z : ℝ} (_hz : 0 ≤ z) :
    1 - Real.exp (-z) ≤ min z 1 :=
  le_min (by linarith [Real.add_one_le_exp (-z)]) (by linarith [Real.exp_pos (-z)])

/-- Joint measurability in `(line, vehicleProcess)` of the truncated log-success integral on
`egoFinSet`. -/
theorem measurable_street_u_good
    {p β_SF' α r₀ : ℝ} {a b : ℝ × ℝ → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b) :
    Measurable (fun q : (ℝ × ℝ) × Measure ℝ ↦ egoFinSet.indicator (fun η ↦
      ∫ v in Icc (a q.1) (b q.1),
        - Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂η)
      q.2) := by
  classical
  let F_int : ((ℝ × ℝ) × Measure ℝ) → ℝ → ℝ := fun q v ↦
    if a q.1 ≤ v ∧ v ≤ b q.1 then
      - Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) else 0
  have hS : MeasurableSet {z : ((ℝ × ℝ) × Measure ℝ) × ℝ |
      a z.1.1 ≤ z.2 ∧ z.2 ≤ b z.1.1} :=
    (measurableSet_le (ha_meas.comp measurable_fst.fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb_meas.comp measurable_fst.fst))
  have hF_meas : Measurable (uncurry F_int) := by
    refine Measurable.ite hS ?_ measurable_const
    simp_rw [condSuccessFactor_def, blcpInterferingDist_def]; fun_prop
  have heq : (fun q : (ℝ × ℝ) × Measure ℝ ↦ egoFinSet.indicator (fun η ↦
      ∫ v in Icc (a q.1) (b q.1),
        - Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂η)
      q.2) = fun q ↦ if q.2 ∈ egoFinSet then ∫ v, F_int q v ∂q.2 else 0 := by
    ext q; simp only [Set.indicator_apply]; split_ifs
    · rw [← integral_indicator measurableSet_Icc]
      congr 1 with v; by_cases hv : a q.1 ≤ v ∧ v ≤ b q.1
      · rw [indicator_of_mem (mem_Icc.mpr hv)]
        dsimp only [F_int]; rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
      · rw [indicator_of_notMem (mt mem_Icc.mp hv)]
        dsimp only [F_int]; rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    · rfl
  rw [heq]; exact measurable_giryEval_integral hF_meas

/-- Complex moment (`0 ≤ s.re`) along a single infinite street under `lineVehicleLaw lamV`. -/
theorem lineVehicle_complex_moment
    {lamV p β_SF' α a b : ℝ} {w : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hab : a ≤ b)
    (hw_meas : Measurable w) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hw_int : IntegrableOn (fun v : ℝ ↦ - Real.log (condSuccessFactor p β_SF' α (w v))) (Icc a b)) :
    ∫ η : Measure ℝ,
      ((Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂η) : ℝ) : ℂ) ^ s
      ∂(lineVehicleLaw lamV) =
      Complex.exp (- (lamV : ℂ) * ∫ v in a..b,
        (1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ s)) := by
  have := sigmaFinite_ofReal_smul (volume : Measure ℝ) lamV
  have hprm : IsPoissonRandomMeasure (lineVehicleLaw lamV) id
      ((ENNReal.ofReal lamV) • (volume.restrict univ)) := by
    rw [lineVehicleLaw_def, Measure.restrict_univ]
    exact isPoissonRandomMeasure_poissonLaw ((ENNReal.ofReal lamV) • (volume : Measure ℝ))
  exact poisson_1d_complex_moment hlamV hprm hab (subset_univ _) hp0 hp1 hβ hw_meas hw_nonneg
    hw_int hs

/-- Real moment (`s : ℝ`) along a single infinite street under `lineVehicleLaw lamV`. -/
theorem lineVehicle_real_moment
    {lamV p β_SF' α a b : ℝ} {w : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hab : a ≤ b)
    (hw_meas : Measurable w) (hw_nonneg : ∀ v, 0 ≤ w v) (s : ℝ) :
    Integrable (fun η : Measure ℝ ↦
      (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂η)) ^ s)
      (lineVehicleLaw lamV) ∧
      ∫ η : Measure ℝ,
        (Real.exp (∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂η)) ^ s
        ∂(lineVehicleLaw lamV) =
        Real.exp (- lamV * ∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ s)) := by
  have := sigmaFinite_ofReal_smul (volume : Measure ℝ) lamV
  have hprm : IsPoissonRandomMeasure (lineVehicleLaw lamV) id
      ((ENNReal.ofReal lamV) • (volume.restrict univ)) := by
    rw [lineVehicleLaw_def, Measure.restrict_univ]
    exact isPoissonRandomMeasure_poissonLaw ((ENNReal.ofReal lamV) • (volume : Measure ℝ))
  exact poisson_1d_real_moment hlamV hprm hab (subset_univ _) hp0 hp1 hβ hw_meas hw_nonneg s

/-- Single-street moment defect upper bound `1 - exp(-lamV * ∫ (1 - condSuccessFactor)) ≤
max lamV 1 * min (b - a) 1`. -/
theorem lineVehicle_one_sub_exp_le
    {lamV p β_SF' α a b : ℝ} {w : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hab : a ≤ b)
    (hw_meas : Measurable w) (hw_nonneg : ∀ v, 0 ≤ w v) :
    1 - Real.exp (- lamV * ∫ v in a..b, (1 - condSuccessFactor p β_SF' α (w v))) ≤
      max lamV 1 * min (b - a) 1 := by
  have hf_meas : Measurable fun v ↦ 1 - condSuccessFactor p β_SF' α (w v) := by
    simp_rw [condSuccessFactor_def]; fun_prop
  have hf_intOn : IntegrableOn (fun v ↦ 1 - condSuccessFactor p β_SF' α (w v)) (Icc a b) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hf_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun v _ ↦ ?_
    have h0 : 0 ≤ 1 - condSuccessFactor p β_SF' α (w v) :=
      sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (hw_nonneg v))
    have h1 : 1 - condSuccessFactor p β_SF' α (w v) ≤ 1 := by
      linarith [condSuccessFactor_nonneg (α := α) hp0.le hp1 hβ (hw_nonneg v)]
    rwa [Real.norm_of_nonneg h0]
  have hf_ii : IntervalIntegrable (fun v ↦ 1 - condSuccessFactor p β_SF' α (w v)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf_intOn
  have hint_nonneg : 0 ≤ ∫ v in a..b, (1 - condSuccessFactor p β_SF' α (w v)) :=
    intervalIntegral.integral_nonneg hab fun v _ ↦
      sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (hw_nonneg v))
  have hint_le : ∫ v in a..b, (1 - condSuccessFactor p β_SF' α (w v)) ≤ b - a := by
    simpa using intervalIntegral.integral_mono_on hab hf_ii
      (intervalIntegrable_const (c := (1 : ℝ)))
      fun v _ ↦ by linarith [condSuccessFactor_nonneg (α := α) hp0.le hp1 hβ (hw_nonneg v)]
  have h1 := one_sub_exp_neg_le_min (mul_nonneg hlamV hint_nonneg)
  have h2 : min (lamV * ∫ v in a..b, (1 - condSuccessFactor p β_SF' α (w v))) 1 ≤
      min (lamV * (b - a)) 1 :=
    min_le_min_right 1 (mul_le_mul_of_nonneg_left hint_le hlamV)
  rw [neg_mul]
  exact h1.trans (h2.trans (min_mul_le_max_mul_min hlamV (sub_nonneg.mpr hab)))

/-- Interval integrability of `(condSuccessFactor ...)^s - 1` along `[a, b]` for `0 < p < 1`
and arbitrary real `s : ℝ`. -/
theorem intervalIntegrable_condSuccessFactor_rpow_sub
    {p β_SF' α r₀ r θ a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF')
    (hab : a ≤ b) (s : ℝ) :
    IntervalIntegrable (fun v ↦
      (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s - 1) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : Measurable fun v ↦
      (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s - 1 := by
    simp_rw [condSuccessFactor_def, blcpInterferingDist_def]; fun_prop
  let M : ℝ := max ((1 - p) ^ s) 1 + 1
  refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
    hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine ae_of_all _ fun v _ ↦ ?_
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hcf0 := condSuccessFactor_nonneg (α := α) hp0.le hp1.le hβ
    (blcpInterferingDist_nonneg r₀ r θ v)
  have hcf1 := condSuccessFactor_le_one (α := α) hp0.le hβ (blcpInterferingDist_nonneg r₀ r θ v)
  have hlow := sub_le_condSuccessFactor (α := α) hp0.le hβ (blcpInterferingDist_nonneg r₀ r θ v)
  have hpow_nonneg : 0 ≤ (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s :=
    Real.rpow_nonneg hcf0 s
  have hpow_le : (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s ≤
      max ((1 - p) ^ s) 1 := by
    rcases le_or_gt 0 s with hs0 | hs0
    · exact (Real.rpow_le_one hcf0 hcf1 hs0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos h1p hlow hs0.le).trans (le_max_left _ _)
  exact (norm_sub_le _ _).trans (add_le_add
    (by simpa [Real.norm_of_nonneg hpow_nonneg] using hpow_le) (by simp))

end Papers.arxiv_2412_00441
