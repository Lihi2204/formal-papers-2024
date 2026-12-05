module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphKernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2408_01825.Process
public import Papers.arxiv_2408_01825.TelegraphLaw
public import Papers.arxiv_2408_01825.VerticalPDE

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2408_01825.InteriorCharFunc
import Papers.arxiv_2408_01825.PoissonThinning
import Papers.arxiv_2408_01825.PoissonThinningCharFun
import Papers.arxiv_2408_01825.PoissonThinningLaw

/-!
# Section 4 Exact Distribution, Characteristic Function, and Hydrodynamic Limit of `T(t)`

Probabilistic distribution of the vertical occupation time
`T(t) = ∫_0^t 1_{D(τ) ∈ {d_1, d_3}} dτ` (`verticalTime t`) under `motionMeasure lam p t` for
Section 4 (and Eq. `\label{introTdens}`) of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* **Pathwise affine law (`map_verticalTime_eq_map_telegraphLaw`)**: from the exact identity
  `T(t) = (t + W(t)) / 2` (`verticalTime_eq_half_add_telegraph`) and Kac's unit-speed telegraph
  law `W(t) ~ telegraphLaw lam 1 t` (`map_verticalTelegraph_eq_telegraphLaw`), the distribution of
  `T(t)` is the affine pushforward of `telegraphLaw lam 1 t` under `u ↦ (t + u) / 2` and is
  independent of the turn bias `p`;
* **Boundary point masses**: exact atomic masses
  `ℙ(T(t) = 0) = ℙ(T(t) = t) = (1 / 2) e^{-λ t}` and continuous interior mass
  `ℙ(T(t) ∈ (0, t)) = 1 - e^{-λ t}`;
* **Theorem 7 (`\label{verticaldistrthm}`, Eqs. `\label{hdef}`)**: exact
  Radon–Nikodym density `2 * Real.telegraphKernel lam 1 t (2 * s - t)` of `T(t)` on `(0, t)`, its
  explicit modified Bessel expansion (`two_mul_telegraphKernel_eq_bessel`), and a genuine-carrier
  counterexample (`map_verticalTime_restrict_Ioo_ne_verticalTimeDensity`) demonstrating the
  asymmetry in the paper's formula `verticalTimeDensity`;
* **Theorem 8 (`\label{italo70}`, Eq. `\label{verticalchf}`)**: exact characteristic function
  `E[e^{i α T(t)}] = verticalChfFormula lam alpha t` for all `α ∈ ℝ`, together with the literal
  square-root quotient formula when `4 λ² - α² ≠ 0`;
* **Hydrodynamic limit**: weak convergence `T(t) ⇒ δ_{t / 2}` as
  `λ → +∞` proved via convergence of characteristic functions
  `charFun ((motionMeasure lam p t).map (verticalTime t)) alpha` to
  `charFun (Measure.dirac (t / 2)) alpha`.

## Main declarations

* `Papers.arxiv_2408_01825.measurable_verticalTime`,
  `Papers.arxiv_2408_01825.map_verticalTime_eq_map_telegraphLaw`: measurability and exact affine
  telegraph pushforward law of `T(t)`.
* `Papers.arxiv_2408_01825.prob_verticalTime_eq_zero`,
  `Papers.arxiv_2408_01825.prob_verticalTime_eq_time`,
  `prob_verticalTime_mem_Ioo`: boundary point masses and open-interval probability mass.
* `Papers.arxiv_2408_01825.two_mul_telegraphKernel_eq_bessel`,
  `Papers.arxiv_2408_01825.map_verticalTime_restrict_Ioo`,
  `Papers.arxiv_2408_01825.map_verticalTime_restrict_Ioo_ne_verticalTimeDensity`: exact interior
  density of `T(t)` on `(0, t)` (sharp repair of Theorem 7) and
  counterexample to the asymmetric formula `verticalTimeDensity`.
* `Papers.arxiv_2408_01825.charFun_verticalTime`,
  `Papers.arxiv_2408_01825.integral_cexp_verticalTime`,
  `Papers.arxiv_2408_01825.charFun_verticalTime_eq_div`: Theorem 8 (`\label{italo70}`,
  Eq. `\label{verticalchf}`).
* `Papers.arxiv_2408_01825.tendsto_charFun_verticalTime_hydrodynamic`: hydrodynamic convergence
  of characteristic functions to `Measure.dirac (t / 2)`.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`):
  - Section 1, Eq. `\label{introTdens}` (lines 114–115) & Section 4, Theorem 7
    (`\label{verticaldistrthm}`, Eq. `\label{hdef}`, lines 288, 299–307):
    `two_mul_telegraphKernel_eq_bessel`, `map_verticalTime_restrict_Ioo`,
    `map_verticalTime_restrict_Ioo_ne_verticalTimeDensity`.
  - Section 4, Eq. `\label{verticalboundary}` (lines 285–286):
    `prob_verticalTime_eq_zero`, `prob_verticalTime_eq_time`, `prob_verticalTime_mem_Ioo`.
  - Section 4, Theorem 8 (`\label{italo70}`, Eq. `\label{verticalchf}`, lines 311–320):
    `charFun_verticalTime`, `integral_cexp_verticalTime`, `charFun_verticalTime_eq_div`.
  - Section 4, Eq. `\label{gpdelimit}` (lines 321–322):
    `tendsto_charFun_verticalTime_hydrodynamic`.

## Formalization Notes

* In `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`), Eq. `\label{introTdens}` (line 115)
  and Theorem 7 (`\label{verticaldistrthm}`, Eq. `\label{hdef}`, lines 288 and 300) write the
  interior density of `T(t)` on `s ∈ (0, t)` as
  `h(s, t) = e^{-λ t} [λ I_0(2 λ √(s(t - s))) + (∂/∂t) I_0(2 λ √(s(t - s)))]`
  (`verticalTimeDensity lam s t`), whose second term evaluates to
  `e^{-λ t} (λ s / √(s(t - s))) I_1(2 λ √(s(t - s)))`. Because `T(t) = (t + W(t)) / 2` where
  `W(t)` is a symmetric unit-speed telegraph process, the true continuous-component density of
  `T(t)` on `(0, t)` is the symmetric kernel
  `2 * Real.telegraphKernel lam 1 t (2 * s - t)` is given by
  `e^{-λ t} [λ I_0(2 λ √(s(t - s))) + (λ (t / 2) / √(s(t - s))) I_1(2 λ √(s(t - s)))]`
  (`two_mul_telegraphKernel_eq_bessel`, `map_verticalTime_restrict_Ioo`), which replaces `s` in
  the numerator of the `I_1` term by `t / 2`. The discrepancy
  `e^{-λ t} (λ (s - t / 2) / √(s(t - s))) I_1(2 λ √(s(t - s)))` is antisymmetric about
  `s = t / 2`, so its integral over `(0, t)` vanishes, while for every `λ > 0` and `t > 0` the two
  measures disagree on `(0, t)` (`map_verticalTime_restrict_Ioo_ne_verticalTimeDensity`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Measurability and affine telegraph law of `verticalTime` -/

private lemma verticalTime_eq_affine_verticalTelegraph (t : ℝ) (ω : MotionSampleSpace) :
    verticalTime t ω = (t + verticalTelegraph t ω) / 2 := by
  rw [verticalTime_eq_half_add_telegraph, verticalTelegraph_def]

private lemma measurable_verticalTelegraph (t : ℝ) : Measurable (verticalTelegraph t) := by
  let f1 : Fin 4 → Bool := fun d ↦ xor (dirToSigns d).1 (dirToSigns d).2
  let g2 : (ℕ → ℝ × Bool) → (ℕ → ℝ) := fun ub k ↦ (ub k).1
  let projVert : MotionSampleSpace → Bool × ℕ × (ℕ → ℝ) :=
    Prod.map f1 (Prod.map id g2)
  have hproj_meas : Measurable projVert :=
    Measurable.of_discrete.prodMap
      (measurable_id.prodMap
        (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)))
  have hcomp : verticalTelegraph t = (telegraph1DPath 1 t) ∘ projVert := by
    ext ω
    rw [Function.comp_apply, verticalTelegraph_def, telegraph1DPath_def, one_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [plusSign_def, minusSign_def]
    have hsign : -(signVal (dirToSigns ω.1).1 * signVal (dirToSigns ω.1).2) =
        signVal (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2) := by
      cases h1 : (dirToSigns ω.1).1 <;> cases h2 : (dirToSigns ω.1).2 <;> simp
    have hcount : plusCountAt s ω + minusCountAt s ω =
        ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).card := by
      rw [plusCountAt_def, minusCountAt_def, add_comm]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s) (p := fun k ↦ (ω.2.2 k).2)
      have hpos : (((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).filter
          fun k ↦ (ω.2.2 k).2) =
          (Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s := by
        ext k; simp only [Finset.mem_filter]; tauto
      have hneg : (((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).filter
          fun k ↦ ¬(ω.2.2 k).2) =
          (Finset.range ω.2.1).filter fun k ↦ !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s := by
        ext k; simp only [Finset.mem_filter, Bool.not_eq_true, Bool.not_eq_true']; tauto
      rw [hpos, hneg] at hpart; exact hpart
    calc -(signVal (dirToSigns ω.1).1 * (-1 : ℝ) ^ plusCountAt s ω *
            (signVal (dirToSigns ω.1).2 * (-1 : ℝ) ^ minusCountAt s ω))
        = -(signVal (dirToSigns ω.1).1 * signVal (dirToSigns ω.1).2) *
            ((-1 : ℝ) ^ plusCountAt s ω * (-1 : ℝ) ^ minusCountAt s ω) := by ring
      _ = signVal (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2) *
            (-1 : ℝ) ^ (plusCountAt s ω + minusCountAt s ω) := by rw [hsign, ← pow_add]
      _ = signVal (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2) *
            (-1 : ℝ) ^ ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).card := by rw [hcount]
  rw [hcomp]
  exact (measurable_telegraph1DPath 1 t).comp hproj_meas

/-- Measurability of the vertical occupation time `verticalTime t` on `MotionSampleSpace`. -/
theorem measurable_verticalTime (t : ℝ) : Measurable (verticalTime t) := by
  have heq : verticalTime t = fun ω ↦ (t + verticalTelegraph t ω) / 2 :=
    funext (verticalTime_eq_affine_verticalTelegraph t)
  rw [heq]
  exact (measurable_const.add (measurable_verticalTelegraph t)).div_const 2

/-- Under `motionMeasure lam p t` (`0 ≤ lam`, `0 < t`), the law of `verticalTime t` is the
affine pushforward of Kac's unit-speed telegraph law `telegraphLaw lam 1 t` under
`u ↦ (t + u) / 2` (and in particular does not depend on `p`). -/
theorem map_verticalTime_eq_map_telegraphLaw {lam p t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    (motionMeasure lam p t).map (verticalTime t) =
      (telegraphLaw lam 1 t).map (fun u : ℝ ↦ (t + u) / 2) := by
  have hcomp : verticalTime t = (fun u : ℝ ↦ (t + u) / 2) ∘ verticalTelegraph t :=
    funext (verticalTime_eq_affine_verticalTelegraph t)
  have haff : Measurable (fun u : ℝ ↦ (t + u) / 2) := by fun_prop
  rw [hcomp, ← Measure.map_map haff (measurable_verticalTelegraph t),
    map_verticalTelegraph_eq_telegraphLaw hlam ht]

/-! ### 2. Boundary point masses and open-interval probability -/

/-- **Boundary point mass at `0`**: for `0 ≤ lam`, `0 < t`, and any
`p : ℝ`, `ℙ(T(t) = 0) = (1 / 2) e^{-λ t}`. -/
theorem prob_verticalTime_eq_zero {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    motionMeasure lam p t {ω | verticalTime t ω = 0} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t)) := by
  have haff : Measurable (fun u : ℝ ↦ (t + u) / 2) := by fun_prop
  have hpre : (fun u : ℝ ↦ (t + u) / 2) ⁻¹' {(0 : ℝ)} = {-(1 * t)} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  change motionMeasure lam p t ((verticalTime t) ⁻¹' {(0 : ℝ)}) = _
  rw [← Measure.map_apply (measurable_verticalTime t) (measurableSet_singleton 0),
    map_verticalTime_eq_map_telegraphLaw hlam ht,
    Measure.map_apply haff (measurableSet_singleton 0), hpre,
    telegraphLaw_singleton_neg zero_lt_one ht]
  ring_nf

/-- **Boundary point mass at `t`**: for `0 ≤ lam`, `0 < t`, and any
`p : ℝ`, `ℙ(T(t) = t) = (1 / 2) e^{-λ t}`. -/
theorem prob_verticalTime_eq_time {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    motionMeasure lam p t {ω | verticalTime t ω = t} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t)) := by
  have haff : Measurable (fun u : ℝ ↦ (t + u) / 2) := by fun_prop
  have hpre : (fun u : ℝ ↦ (t + u) / 2) ⁻¹' {t} = {1 * t} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  change motionMeasure lam p t ((verticalTime t) ⁻¹' {t}) = _
  rw [← Measure.map_apply (measurable_verticalTime t) (measurableSet_singleton t),
    map_verticalTime_eq_map_telegraphLaw hlam ht,
    Measure.map_apply haff (measurableSet_singleton t), hpre,
    telegraphLaw_singleton_pos zero_lt_one ht]
  ring_nf

/-- **Continuous interior mass**: for `0 ≤ lam`, `0 < t`, and any
`p : ℝ`, `ℙ(T(t) ∈ (0, t)) = 1 - e^{-λ t}`. -/
theorem prob_verticalTime_mem_Ioo {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    motionMeasure lam p t {ω | verticalTime t ω ∈ Ioo 0 t} =
      ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
  have _ : IsProbabilityMeasure (motionMeasure lam p t) :=
    isProbabilityMeasure_motionMeasure lam p ht
  have hmeas_T : Measurable (verticalTime t) := measurable_verticalTime t
  have huniv_eq : {ω : MotionSampleSpace | verticalTime t ω ∈ Icc 0 t} = Set.univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact verticalTime_mem_Icc ht.le ω
  have hpart : {ω : MotionSampleSpace | verticalTime t ω ∈ Icc 0 t} =
      ({ω | verticalTime t ω = 0} ∪ {ω | verticalTime t ω = t}) ∪
        {ω | verticalTime t ω ∈ Ioo 0 t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_Icc, mem_union, mem_Ioo]
    constructor
    · rintro ⟨h0, ht_le⟩
      rcases eq_or_lt_of_le h0 with heq0 | h0_lt
      · exact Or.inl (Or.inl heq0.symm)
      · rcases eq_or_lt_of_le ht_le with heqt | h_lt
        · exact Or.inl (Or.inr heqt)
        · exact Or.inr ⟨h0_lt, h_lt⟩
    · rintro ((heq0 | heqt) | ⟨h0_lt, h_lt⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, heqt.le⟩
      · exact ⟨h0_lt.le, h_lt.le⟩
  have hdisj1 : Disjoint {ω : MotionSampleSpace | verticalTime t ω = 0}
      {ω : MotionSampleSpace | verticalTime t ω = t} := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    simp only [mem_ofPred_eq] at h0 h1
    linarith [show (0 : ℝ) = t from h0.symm.trans h1]
  have hdisj2 : Disjoint ({ω : MotionSampleSpace | verticalTime t ω = 0} ∪
      {ω : MotionSampleSpace | verticalTime t ω = t})
      {ω : MotionSampleSpace | verticalTime t ω ∈ Ioo 0 t} := by
    rw [Set.disjoint_left]
    rintro ω (h0 | h1) ⟨h0_lt, h_lt⟩
    · simp only [mem_ofPred_eq] at h0; linarith
    · simp only [mem_ofPred_eq] at h1; linarith
  have hm0 : MeasurableSet {ω : MotionSampleSpace | verticalTime t ω = 0} :=
    hmeas_T (measurableSet_singleton 0)
  have hmt : MeasurableSet {ω : MotionSampleSpace | verticalTime t ω = t} :=
    hmeas_T (measurableSet_singleton t)
  have hmoo : MeasurableSet {ω : MotionSampleSpace | verticalTime t ω ∈ Ioo 0 t} :=
    hmeas_T measurableSet_Ioo
  have htot : (1 : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-lam * t)) +
        motionMeasure lam p t {ω | verticalTime t ω ∈ Ioo 0 t} := by
    calc (1 : ℝ≥0∞) = motionMeasure lam p t Set.univ := measure_univ.symm
      _ = motionMeasure lam p t {ω | verticalTime t ω ∈ Icc 0 t} := by rw [huniv_eq]
      _ = motionMeasure lam p t {ω | verticalTime t ω = 0} +
            motionMeasure lam p t {ω | verticalTime t ω = t} +
            motionMeasure lam p t {ω | verticalTime t ω ∈ Ioo 0 t} := by
          rw [hpart, measure_union hdisj2 hmoo, measure_union hdisj1 hmt]
      _ = ENNReal.ofReal (Real.exp (-lam * t)) +
            motionMeasure lam p t {ω | verticalTime t ω ∈ Ioo 0 t} := by
          rw [prob_verticalTime_eq_zero hlam ht p, prob_verticalTime_eq_time hlam ht p,
            ← add_mul, ENNReal.add_halves, one_mul]
  have hexp_nonneg : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1_split : (1 : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-lam * t)) + ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
    rw [← ENNReal.ofReal_add hexp_nonneg (sub_nonneg.mpr hexp_le)]
    simp
  rw [h1_split] at htot
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp htot).symm

/-! ### 3. Theorem 7: exact interior density of `T(t)` on `(0, t)` -/

private lemma measurePreserving_half_add_volume (t : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ (t + u) / 2) volume ((2 : ℝ≥0∞) • volume) := by
  have hmeas : Measurable (fun u : ℝ ↦ (t + u) / 2) := by fun_prop
  have hlf : IsLocallyFiniteMeasure ((2 : ℝ≥0∞) • (volume : Measure ℝ)) :=
    ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [smul_apply, Real.volume_Ioo, smul_eq_mul]
      exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩⟩
  refine ⟨hmeas,
    (Measure.ext_of_Ioc ((2 : ℝ≥0∞) • (volume : Measure ℝ)) _ fun a b _ ↦ ?_).symm⟩
  have hpre : (fun u : ℝ ↦ (t + u) / 2) ⁻¹' Ioc a b = Ioc (2 * a - t) (2 * b - t) := by
    ext u
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [Measure.map_apply hmeas measurableSet_Ioc, hpre, smul_apply, Real.volume_Ioc,
    Real.volume_Ioc, smul_eq_mul,
    show 2 * b - t - (2 * a - t) = (2 : ℝ) * (b - a) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

private lemma measurable_telegraphKernel_ENNReal (mu v t : ℝ) :
    Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.telegraphKernel mu v t u) := by
  have hb0 : Measurable (Real.besselI 0) := by
    simpa using (Real.continuous_besselI_natCast 0).measurable
  have hb1 : Measurable (Real.besselI 1) := by
    simpa using (Real.continuous_besselI_natCast 1).measurable
  have hrad : Measurable fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2)).measurable
  have harg : Measurable fun u : ℝ ↦ mu / v * Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    measurable_const.mul hrad
  have hk_meas : Measurable fun u : ℝ ↦ Real.telegraphKernel mu v t u := by
    simp_rw [Real.telegraphKernel_def]
    exact measurable_const.mul
      ((measurable_const.mul (hb0.comp harg)).add
        ((measurable_const.div hrad).mul (hb1.comp harg)))
  exact ENNReal.measurable_ofReal.comp hk_meas

/-- Explicit modified Bessel representation of the shifted symmetric telegraph kernel
`2 * Real.telegraphKernel lam 1 t (2 * s - t)` on `0 < s < t` (matching
Eq. `\label{verticaldistrthm}` with `t / 2` in place of `s` in the coefficient of `I_1`). -/
theorem two_mul_telegraphKernel_eq_bessel (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    2 * Real.telegraphKernel lam 1 t (2 * s - t) =
      Real.exp (-lam * t) *
        (lam * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
          (lam * (t / 2) / Real.sqrt (s * (t - s))) *
            Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s)))) := by
  have hdiff := verticalTimeDensity_sub_two_mul_telegraphKernel lam hs hst
  rw [verticalTimeDensity_eq_bessel lam hs hst] at hdiff
  linarith [show Real.exp (-lam * t) *
      (lam * s / Real.sqrt (s * (t - s))) *
      Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))) -
    Real.exp (-lam * t) *
      (lam * (s - t / 2) / Real.sqrt (s * (t - s))) *
      Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))) =
    Real.exp (-lam * t) *
      (lam * (t / 2) / Real.sqrt (s * (t - s))) *
      Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))) by ring]

/-- **Theorem 7 (`\label{verticaldistrthm}`, sharp density on `(0, t)`)**: for `0 ≤ lam`, `0 < t`,
and any `p : ℝ`, the continuous component of `T(t)` on `Ioo 0 t` has exact Lebesgue density
`s ↦ 2 * Real.telegraphKernel lam 1 t (2 * s - t)`. -/
theorem map_verticalTime_restrict_Ioo {lam p t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    ((motionMeasure lam p t).map (verticalTime t)).restrict (Ioo 0 t) =
      (volume.restrict (Ioo 0 t)).withDensity
        (fun s ↦ ENNReal.ofReal (2 * Real.telegraphKernel lam 1 t (2 * s - t))) := by
  let φ : ℝ → ℝ := fun u ↦ (t + u) / 2
  have hφ_mp : MeasurePreserving φ volume ((2 : ℝ≥0∞) • volume) :=
    measurePreserving_half_add_volume t
  ext E hE
  have hEI_meas : MeasurableSet (E ∩ Ioo 0 t) := hE.inter measurableSet_Ioo
  have hpre_Ioo : φ ⁻¹' Ioo 0 t = Ioo (-(1 * t)) (1 * t) := by
    ext u
    simp only [φ, mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hpre_inter : φ ⁻¹' (E ∩ Ioo 0 t) = φ ⁻¹' E ∩ Ioo (-(1 * t)) (1 * t) := by
    rw [Set.preimage_inter, hpre_Ioo]
  rw [Measure.restrict_apply hE, map_verticalTime_eq_map_telegraphLaw hlam ht,
    Measure.map_apply hφ_mp.measurable hEI_meas, hpre_inter,
    ← Measure.restrict_apply (hE.preimage hφ_mp.measurable),
    telegraphLaw_restrict_Ioo zero_lt_one ht,
    withDensity_apply _ (hE.preimage hφ_mp.measurable),
    ← lintegral_indicator (hE.preimage hφ_mp.measurable),
    withDensity_apply _ hE, Measure.restrict_restrict hE,
    ← lintegral_indicator hEI_meas]
  let g : ℝ → ℝ≥0∞ := (E ∩ Ioo 0 t).indicator
    (fun s ↦ ENNReal.ofReal (Real.telegraphKernel lam 1 t (2 * s - t)))
  have hg_meas : Measurable g :=
    ((measurable_telegraphKernel_ENNReal lam 1 t).comp (by fun_prop)).indicator hEI_meas
  have hpoint :
      (φ ⁻¹' E).indicator
        (fun u ↦ if |u| < 1 * t then ENNReal.ofReal (Real.telegraphKernel lam 1 t u) else 0) =
      g ∘ φ := by
    ext u
    dsimp only [g, Function.comp_apply, indicator]
    by_cases huE : φ u ∈ E
    · have huE' : u ∈ φ ⁻¹' E := huE
      by_cases huI : φ u ∈ Ioo 0 t
      · have huEI : φ u ∈ E ∩ Ioo 0 t := ⟨huE, huI⟩
        have hu_mem : u ∈ Ioo (-(1 * t)) (1 * t) := by rw [← hpre_Ioo]; exact huI
        have hu_abs : |u| < 1 * t := abs_lt.mpr hu_mem
        have hback : 2 * φ u - t = u := by dsimp only [φ]; ring
        simp only [huE', huEI, hu_abs, ↓reduceIte, hback]
      · have huEI : φ u ∉ E ∩ Ioo 0 t := fun h ↦ huI h.2
        have hu_not_mem : u ∉ Ioo (-(1 * t)) (1 * t) := by rw [← hpre_Ioo]; exact huI
        have hu_not_abs : ¬(|u| < 1 * t) := fun h ↦ hu_not_mem (abs_lt.mp h)
        simp only [huE', huEI, hu_not_abs, ↓reduceIte]
    · have huE' : u ∉ φ ⁻¹' E := huE
      have huEI : φ u ∉ E ∩ Ioo 0 t := fun h ↦ huE h.1
      simp only [huE', huEI, ↓reduceIte]
  rw [hpoint]
  simp only [Function.comp_apply]
  rw [← lintegral_map hg_meas hφ_mp.measurable, hφ_mp.map_eq, lintegral_smul_measure,
    smul_eq_mul, ← lintegral_const_mul _ hg_meas]
  refine lintegral_congr fun s ↦ ?_
  dsimp only [g, indicator]
  split_ifs with hs
  · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  · simp

/-- **Counterexample to Eq. `\label{introTdens}` / Theorem 7**:
for every `0 < lam`, `0 < t`, and `p : ℝ`, the paper's candidate density `verticalTimeDensity`
does not equal the Radon–Nikodym density of `T(t)` on `(0, t)`. -/
theorem map_verticalTime_restrict_Ioo_ne_verticalTimeDensity {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 < t) (p : ℝ) :
    ((motionMeasure lam p t).map (verticalTime t)).restrict (Ioo 0 t) ≠
      (volume.restrict (Ioo 0 t)).withDensity
        (fun s ↦ ENNReal.ofReal (verticalTimeDensity lam s t)) := by
  intro heq
  let J : Set ℝ := Ioo (5 * t / 8) (7 * t / 8)
  have hJ_meas : MeasurableSet J := measurableSet_Ioo
  have hJ_sub : J ⊆ Ioo 0 t := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hval := congrArg (fun m : Measure ℝ ↦ m J) heq
  rw [map_verticalTime_restrict_Ioo hlam.le ht, withDensity_apply _ hJ_meas,
    withDensity_apply _ hJ_meas, Measure.restrict_restrict hJ_meas,
    Set.inter_eq_left.mpr hJ_sub] at hval
  let f1 : ℝ → ℝ := fun s ↦ 2 * Real.telegraphKernel lam 1 t (2 * s - t)
  let f2 : ℝ → ℝ := fun s ↦ verticalTimeDensity lam s t
  have hf1_cont : ContinuousOn f1 (Icc (5 * t / 8) (7 * t / 8)) := by
    have hb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    have hb1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
    have hrad : ContinuousOn (fun s : ℝ ↦ Real.sqrt ((1 * t) ^ 2 - (2 * s - t) ^ 2))
        (Icc (5 * t / 8) (7 * t / 8)) := by fun_prop
    have hrad_ne : ∀ s ∈ Icc (5 * t / 8) (7 * t / 8),
        Real.sqrt ((1 * t) ^ 2 - (2 * s - t) ^ 2) ≠ 0 := by
      intro s hs
      have hpos : 0 < (1 * t) ^ 2 - (2 * s - t) ^ 2 := by
        rw [show (1 * t) ^ 2 - (2 * s - t) ^ 2 = 4 * s * (t - s) by ring]
        have hs1 : 0 < s := by linarith [hs.1]
        have hs2 : 0 < t - s := by linarith [hs.2]
        positivity
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hrew : f1 = fun s ↦ 2 * (Real.exp (-(lam * t)) / (2 * 1) *
        (lam * Real.besselI 0 (lam / 1 * Real.sqrt ((1 * t) ^ 2 - (2 * s - t) ^ 2)) +
          (lam * 1 * t / Real.sqrt ((1 * t) ^ 2 - (2 * s - t) ^ 2)) *
            Real.besselI 1 (lam / 1 * Real.sqrt ((1 * t) ^ 2 - (2 * s - t) ^ 2)))) := by
      ext s; simp [f1, Real.telegraphKernel_def]
    rw [hrew]
    exact continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_const.mul (hb0.comp_continuousOn (continuousOn_const.mul hrad))).add
        ((continuousOn_const.div hrad hrad_ne).mul
          (hb1.comp_continuousOn (continuousOn_const.mul hrad)))))
  have hf2_eq_on : EqOn f2
      (fun s ↦ Real.exp (-lam * t) *
        (lam * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
          (lam * s / Real.sqrt (s * (t - s))) *
            Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s)))))
      (Icc (5 * t / 8) (7 * t / 8)) := fun s hs ↦
    verticalTimeDensity_eq_bessel lam (by linarith [hs.1]) (by linarith [hs.2])
  have hf2_cont : ContinuousOn f2 (Icc (5 * t / 8) (7 * t / 8)) := by
    refine ContinuousOn.congr ?_ hf2_eq_on
    have hb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    have hb1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
    have hrad : ContinuousOn (fun s : ℝ ↦ Real.sqrt (s * (t - s)))
        (Icc (5 * t / 8) (7 * t / 8)) := by fun_prop
    have hrad_ne : ∀ s ∈ Icc (5 * t / 8) (7 * t / 8),
        Real.sqrt (s * (t - s)) ≠ 0 := by
      intro s hs
      have hpos : 0 < s * (t - s) := mul_pos (by linarith [hs.1]) (by linarith [hs.2])
      exact (Real.sqrt_pos.mpr hpos).ne'
    exact continuousOn_const.mul
      ((continuousOn_const.mul (hb0.comp_continuousOn (continuousOn_const.mul hrad))).add
        (((continuousOn_const.mul continuousOn_id).div hrad hrad_ne).mul
          (hb1.comp_continuousOn (continuousOn_const.mul hrad))))
  have hf1_int : IntegrableOn f1 J volume :=
    hf1_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf2_int : IntegrableOn f2 J volume :=
    hf2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf1_nonneg : ∀ᵐ s ∂volume.restrict J, 0 ≤ f1 s := by
    filter_upwards [ae_restrict_mem hJ_meas] with s hs
    have habs : |2 * s - t| < 1 * t := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact mul_nonneg (by norm_num) (Real.telegraphKernel_nonneg hlam.le zero_lt_one ht habs)
  have hf_lt_all : ∀ s ∈ J, f1 s < f2 s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hst : s < t := by linarith [hs.2]
    have hsub := verticalTimeDensity_sub_two_mul_telegraphKernel lam hs0 hst
    have hpos_rad : 0 < Real.sqrt (s * (t - s)) :=
      Real.sqrt_pos.mpr (mul_pos hs0 (sub_pos.mpr hst))
    have hI1_pos : 0 < Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))) :=
      Real.besselI_pos (by norm_num) (by positivity)
    have hsmid : 0 < s - t / 2 := by linarith [hs.1]
    have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
    have hdiff_pos : 0 < Real.exp (-lam * t) *
        (lam * (s - t / 2) / Real.sqrt (s * (t - s))) *
        Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))) := by positivity
    dsimp only [f1, f2]
    linarith
  have hf2_nonneg : ∀ᵐ s ∂volume.restrict J, 0 ≤ f2 s := by
    filter_upwards [ae_restrict_mem hJ_meas, hf1_nonneg] with s hs h1
    exact h1.trans (hf_lt_all s hs).le
  have hdiff_nonneg : 0 ≤ᵐ[volume.restrict J] fun s ↦ f2 s - f1 s := by
    filter_upwards [ae_restrict_mem hJ_meas] with s hs
    exact sub_nonneg.mpr (hf_lt_all s hs).le
  have hsupp_eq : Function.support (fun s ↦ f2 s - f1 s) ∩ J = J := by
    ext s
    simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro hs
    exact sub_ne_zero.mpr (hf_lt_all s hs).ne'
  have hvol_pos : 0 < volume (Function.support (fun s ↦ f2 s - f1 s) ∩ J) := by
    rw [hsupp_eq]
    dsimp only [J]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hdiff_int_pos : 0 < ∫ s in J, (f2 s - f1 s) :=
    (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nonneg (hf2_int.sub hf1_int)).mpr
      hvol_pos
  have hint_lt : (∫ s in J, f1 s) < ∫ s in J, f2 s := by
    rw [MeasureTheory.integral_sub hf2_int hf1_int] at hdiff_int_pos
    linarith
  have hint1_nonneg : 0 ≤ ∫ s in J, f1 s := setIntegral_nonneg hJ_meas fun s hs ↦ by
    have habs : |2 * s - t| < 1 * t := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact mul_nonneg (by norm_num) (Real.telegraphKernel_nonneg hlam.le zero_lt_one ht habs)
  rw [← ofReal_integral_eq_lintegral_ofReal hf1_int hf1_nonneg,
    ← ofReal_integral_eq_lintegral_ofReal hf2_int hf2_nonneg] at hval
  exact ((ENNReal.ofReal_lt_ofReal_iff (hint1_nonneg.trans_lt hint_lt)).mpr hint_lt).ne hval

/-! ### 4. Theorem 8 (`\label{italo70}`, Eq. `\label{verticalchf}`): characteristic function -/

private lemma complex_sqrt_four_mul (w : ℂ) :
    Complex.sqrt (4 * w) = 2 * Complex.sqrt w := by
  let a : ℂ := Complex.sqrt (4 * w)
  let b : ℂ := 2 * Complex.sqrt w
  have hsq : a ^ 2 = b ^ 2 := by
    dsimp only [a, b]
    rw [Complex.sq_sqrt, mul_pow, Complex.sq_sqrt]
    ring
  have hfac : (a - b) * (a + b) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hneg : a = -b := eq_neg_of_add_eq_zero_left hadd
    have ha_re : 0 ≤ a.re := Complex.sqrt_re_nonneg (4 * w)
    have hb_re : 0 ≤ (Complex.sqrt w).re := Complex.sqrt_re_nonneg w
    have hre_eq : a.re = -2 * (Complex.sqrt w).re := by
      have := congrArg Complex.re hneg
      simpa [b] using this
    have hre_zero : (Complex.sqrt w).re = 0 := by linarith
    have hw_sq : Complex.sqrt w ^ 2 = w := Complex.sq_sqrt w
    have hw_im : w.im = 0 := by
      have := congrArg Complex.im hw_sq
      simp [sq, hre_zero] at this
      exact this.symm
    have ha_im : 0 ≤ a.im := Complex.sqrt_im_nonneg (by simp [hw_im])
    have hb_im : 0 ≤ (Complex.sqrt w).im := Complex.sqrt_im_nonneg hw_im.ge
    have him_eq : a.im = -2 * (Complex.sqrt w).im := by
      have := congrArg Complex.im hneg
      simpa [b] using this
    have him_zero : (Complex.sqrt w).im = 0 := by linarith
    have hzero : Complex.sqrt w = 0 := Complex.ext hre_zero him_zero
    have ha_zero : a = 0 := by rw [hneg]; simp [b, hzero]
    change a = 2 * Complex.sqrt w
    rw [ha_zero, hzero, mul_zero]

/-- **Theorem 8 (`\label{italo70}`, Eq. `\label{verticalchf}`)**: for `0 ≤ lam`, `0 < t`, and all
`p, alpha : ℝ`, the characteristic function of the vertical occupation time `T(t)` equals
`verticalChfFormula lam alpha t`. -/
theorem charFun_verticalTime {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t)
    (p alpha : ℝ) :
    charFun ((motionMeasure lam p t).map (verticalTime t)) alpha =
      verticalChfFormula lam alpha t := by
  let φ : ℝ → ℝ := fun u ↦ (t + u) / 2
  have hφ : Measurable φ := by fun_prop
  have _ : IsProbabilityMeasure (telegraphLaw lam 1 t) :=
    isProbabilityMeasure_telegraphLaw hlam zero_lt_one ht
  rw [map_verticalTime_eq_map_telegraphLaw hlam ht, charFun_apply,
    integral_map hφ.aemeasurable
      (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp ((inner ℝ s alpha : ℂ) * Complex.I)).aestronglyMeasurable]
  have hpoint :
      (fun u : ℝ ↦ Complex.exp ((inner ℝ (φ u) alpha : ℂ) * Complex.I)) =
      fun u : ℝ ↦ Complex.exp (Complex.I * alpha * (t / 2)) *
        Complex.exp ((inner ℝ u (alpha / 2) : ℂ) * Complex.I) := by
    ext u
    simp only [φ, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hpoint, integral_const_mul, ← charFun_apply,
    charFun_telegraphLaw hlam zero_lt_one ht (alpha / 2), ← mul_assoc, ← Complex.exp_add,
    verticalChfFormula_def]
  have hexp_eq : Complex.I * alpha * (t / 2) + -(lam : ℂ) * t =
      Complex.I * alpha * (t / 2) - (lam : ℂ) * t := by ring
  have hrad_eq : Complex.sqrt ((lam : ℂ) ^ 2 - (((alpha / 2 : ℝ) : ℂ) * (1 : ℝ)) ^ 2) =
      Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) / 2 := by
    have h4 : 4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 =
        4 * ((lam : ℂ) ^ 2 - (((alpha / 2 : ℝ) : ℂ) * (1 : ℝ)) ^ 2) := by
      push_cast; ring
    rw [h4, complex_sqrt_four_mul]
    ring
  rw [hexp_eq, hrad_eq]

/-- Expectation form `E[e^{i α T(t)}] = verticalChfFormula lam alpha t` of Theorem 8. -/
theorem integral_cexp_verticalTime {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t)
    (p alpha : ℝ) :
    (∫ ω, Complex.exp (Complex.I * alpha * verticalTime t ω) ∂(motionMeasure lam p t)) =
      verticalChfFormula lam alpha t := by
  have hmeas := measurable_verticalTime t
  rw [← charFun_verticalTime hlam ht p alpha, charFun_apply,
    integral_map hmeas.aemeasurable
      (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp ((inner ℝ s alpha : ℂ) * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  push_cast
  ring

/-- Literal square-root quotient representation of Theorem 8 when
`4 λ² - α² ≠ 0`. -/
theorem charFun_verticalTime_eq_div {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t)
    {alpha : ℝ} (hdisc : 4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 ≠ 0) (p : ℝ) :
    charFun ((motionMeasure lam p t).map (verticalTime t)) alpha =
      (1 / 2 : ℂ) * (1 + 2 * (lam : ℂ) / Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (alpha / 2) * t - (lam : ℂ) * t +
            (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) * t) +
        (1 / 2 : ℂ) * (1 - 2 * (lam : ℂ) / Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (alpha / 2) * t - (lam : ℂ) * t -
            (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) * t) := by
  rw [charFun_verticalTime hlam ht p alpha, verticalChfFormula_eq_div hdisc t]

/-! ### 5. Hydrodynamic limit: `T(t) ⇒ δ_{t / 2}` as `λ → +∞` -/

/-- **Hydrodynamic limit of `T(t)`**: for every `t > 0` and `p, alpha : ℝ`,
the characteristic function of `T(t)` converges as `λ → +∞` to the characteristic function of the
Dirac mass `Measure.dirac (t / 2)` at `t / 2`, proving weak convergence `T(t) ⇒ δ_{t / 2}`. -/
theorem tendsto_charFun_verticalTime_hydrodynamic {t : ℝ} (ht : 0 < t) (p alpha : ℝ) :
    Tendsto (fun lam : ℝ ↦ charFun ((motionMeasure lam p t).map (verticalTime t)) alpha)
      atTop (𝓝 (charFun (Measure.dirac (t / 2)) alpha)) := by
  have hev : ∀ᶠ lam : ℝ in atTop,
      charFun ((motionMeasure lam p t).map (verticalTime t)) alpha =
        verticalChfFormula lam alpha t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact charFun_verticalTime hlam ht p alpha
  have hdirac : charFun (Measure.dirac (t / 2)) alpha =
      Complex.exp (Complex.I * alpha * (t / 2)) := by
    rw [charFun_apply, integral_dirac]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    ring
  rw [hdirac]
  exact (tendsto_verticalChfFormula_hydrodynamic ht alpha).congr'
    (hev.mono fun _ h ↦ h.symm)

end Papers.arxiv_2408_01825

end
