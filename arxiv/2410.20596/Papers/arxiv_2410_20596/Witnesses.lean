module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu Xin Cheng, Raul Astudillo, Thomas
   Desautels, Yisong Yue, "Practical Bayesian Algorithm Execution via Posterior Sampling",
   arXiv:2410.20596 (v1), https://arxiv.org/abs/2410.20596v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_20596.Counterexamples
public import Papers.arxiv_2410_20596.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Degenerate Two-Point Gaussian Process PS-BAX Witness

This module constructs a non-degenerate two-point Gaussian process superlevel-set problem instance
witnessing joint satisfiability of `IsComplementIndependent` and `IsPSBAXExecution` from
*Practical Bayesian Algorithm Execution via Posterior Sampling* (`arXiv:2410.20596v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20596.TwoPointSampleSpace`,
  `Papers.arxiv_2410_20596.twoPointPriorMeasure`,
  `Papers.arxiv_2410_20596.twoPointFunc`: two-point standard normal Gaussian process sample
  space and objective with independent `N(0, 1)` marginals.
* `Papers.arxiv_2410_20596.prob_twoPoint_superlevelSet_eq_quarter`: every subset of `Fin 2` is
  realized by `superlevelSet 0 (twoPointFunc ω)` with positive probability `1 / 4`.
* `Papers.arxiv_2410_20596.selectMaxStdTwoPoint`,
  `Papers.arxiv_2410_20596.measurable_twoPointEvalAt`,
  `Papers.arxiv_2410_20596.twoPointCoords`, `Papers.arxiv_2410_20596.twoPointHybridIdx`,
  `Papers.arxiv_2410_20596.setIntegral_twoPointHybrid_eq`: greedy
  maximum-posterior-standard-deviation selection and coordinate-block conditional integration
  helpers on `TwoPointSampleSpace`.
* `Papers.arxiv_2410_20596.isPSBAXExecution_twoPoint_superlevelSet`,
  `Papers.arxiv_2410_20596.exists_nondegenerate_psBax_superlevelSet_witness`: joint
  non-vacuity and intended-domain satisfiability witness for `IsComplementIndependent` and
  `IsPSBAXExecution`.

## Source correspondence

* `body.tex` (`Algorithm 1`, `Theorem 1`): `isPSBAXExecution_twoPoint_superlevelSet`,
  `exists_nondegenerate_psBax_superlevelSet_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_20596

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Two-point Gaussian process sample space and prior -/

/-- Product sample space for a two-point standard normal Gaussian process and sequential draws. -/
abbrev TwoPointSampleSpace : Type := (Fin 2 ⊕ (ℕ × Fin 2)) → ℝ

/-- Product standard normal probability measure on `TwoPointSampleSpace`. -/
noncomputable def twoPointPriorMeasure : Measure TwoPointSampleSpace :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- Unfolding identity for `twoPointPriorMeasure`. -/
theorem twoPointPriorMeasure_def :
    twoPointPriorMeasure = Measure.infinitePi fun _ ↦ gaussianReal 0 1 := by rfl

/-- `twoPointPriorMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTwoPointPrior :
    IsProbabilityMeasure twoPointPriorMeasure := by
  dsimp [twoPointPriorMeasure]; infer_instance

/-- Two-point objective function with independent `N(0, 1)` values at `0` and `1`. -/
def twoPointFunc (ω : TwoPointSampleSpace) (pt : Fin 2) : ℝ := ω (Sum.inl pt)

/-- Pointwise evaluation identity for `twoPointFunc`. -/
@[simp]
theorem twoPointFunc_apply (ω : TwoPointSampleSpace) (pt : Fin 2) :
    twoPointFunc ω pt = ω (Sum.inl pt) := by rfl

/-- Each coordinate of `twoPointFunc` has non-degenerate standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_twoPointFunc (pt : Fin 2) :
    HasLaw (fun ω ↦ twoPointFunc ω pt) (gaussianReal 0 1) twoPointPriorMeasure :=
  hasLaw_infinitePi_eval (fun _ ↦ gaussianReal 0 1) (Sum.inl pt)

/-- The coordinates `twoPointFunc · 0` and `twoPointFunc · 1` are mutually independent. -/
theorem iIndepFun_twoPointFunc :
    iIndepFun (fun pt ω ↦ twoPointFunc ω pt) twoPointPriorMeasure :=
  (iIndepFun_infinitePi (P := fun _ : Fin 2 ⊕ (ℕ × Fin 2) ↦ gaussianReal 0 1)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp Sum.inl_injective

/-- `twoPointFunc` is a Gaussian process on `Fin 2` under `twoPointPriorMeasure`. -/
theorem isGaussianProcess_twoPointFunc :
    IsGaussianProcess (fun pt ω ↦ twoPointFunc ω pt) twoPointPriorMeasure where
  hasGaussianLaw _I :=
    (iIndepFun_twoPointFunc.precomp Subtype.val_injective).hasGaussianLaw
      fun i ↦ (hasLaw_twoPointFunc i).hasGaussianLaw

/-- `twoPointFunc` is measurable on `TwoPointSampleSpace`. -/
theorem measurable_twoPointFunc : Measurable twoPointFunc :=
  Measurable.of_eval fun pt ↦ measurable_pi_apply (Sum.inl pt)

/-- Every level-equality event `{g | superlevelSet τ g = S}` on `Fin 2 → ℝ` is measurable. -/
theorem measurableSet_superlevelSet_eq (τ : ℝ) (S : Set (Fin 2)) :
    MeasurableSet {g : Fin 2 → ℝ | superlevelSet τ g = S} := by
  classical
  have heq : {g : Fin 2 → ℝ | superlevelSet τ g = S} =
      ⋂ pt : Fin 2, if pt ∈ S then (fun g : Fin 2 → ℝ ↦ g pt) ⁻¹' Ioi τ
        else (fun g : Fin 2 → ℝ ↦ g pt) ⁻¹' Iic τ := by
    ext g
    simp only [Set.ext_iff, mem_superlevelSet, Set.mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun pt ↦ ?_
    by_cases hpt : pt ∈ S <;> simp [hpt, not_lt]
  rw [heq]
  refine MeasurableSet.iInter fun pt ↦ ?_
  by_cases hpt : pt ∈ S
  · simpa [hpt] using measurableSet_Ioi.preimage (measurable_pi_apply pt)
  · simpa [hpt] using measurableSet_Iic.preimage (measurable_pi_apply pt)

/-- Every subset `S ⊆ Fin 2` is realized by `superlevelSet 0 (twoPointFunc ω)` with positive
probability `1 / 4`. -/
theorem prob_twoPoint_superlevelSet_eq_quarter (S : Set (Fin 2)) :
    twoPointPriorMeasure.real {ω | superlevelSet 0 (twoPointFunc ω) = S} = 1 / 4 := by
  classical
  let t : Fin 2 → Set ℝ := fun pt ↦ if pt ∈ S then Ioi 0 else Iic 0
  have ht_meas (pt : Fin 2) : MeasurableSet (t pt) := by
    by_cases hpt : pt ∈ S <;> simp [t, hpt, measurableSet_Ioi, measurableSet_Iic]
  have ht_prob (pt : Fin 2) : (gaussianReal 0 1) (t pt) = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    by_cases hpt : pt ∈ S <;>
      simp [t, hpt, gaussianReal_zero_one_half.2.1, gaussianReal_zero_one_half.2.2.2]
  have hlaw : twoPointPriorMeasure.map twoPointFunc =
      Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := Sum.inl) Sum.inl_injective
  have hev : {ω : TwoPointSampleSpace | superlevelSet 0 (twoPointFunc ω) = S} =
      twoPointFunc ⁻¹' (Set.univ.pi t) := by
    ext ω
    simp only [Set.ext_iff, mem_superlevelSet, Set.mem_ofPred_eq, mem_preimage, mem_univ_pi]
    refine forall_congr' fun pt ↦ ?_
    by_cases hpt : pt ∈ S <;> simp [t, hpt, not_lt]
  have hm : twoPointPriorMeasure {ω | superlevelSet 0 (twoPointFunc ω) = S} =
      ENNReal.ofReal (1 / 4) := by
    rw [hev, ← Measure.map_apply measurable_twoPointFunc (MeasurableSet.univ_pi ht_meas), hlaw,
      Measure.pi_pi, Fin.prod_univ_two, ht_prob 0, ht_prob 1, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [measureReal_def, hm, ENNReal.toReal_ofReal (by norm_num)]

/-! ### 2. Posterior-standard-deviation selector on `Fin 2` -/

/-- `fun ω ↦ postStd twoPointPriorMeasure m twoPointFunc pt ω` is `m`-measurable. -/
theorem measurable_postStd_twoPoint (m : MeasurableSpace TwoPointSampleSpace) (pt : Fin 2) :
    Measurable[m] (fun ω ↦ postStd twoPointPriorMeasure m twoPointFunc pt ω) := by
  have heq : (fun ω ↦ postStd twoPointPriorMeasure m twoPointFunc pt ω) =
      fun ω ↦ Real.sqrt
        (ProbabilityTheory.condVar (m₀ := MeasurableSpace.pi) m
          (fun ω' ↦ twoPointFunc ω' pt) twoPointPriorMeasure ω) := by
    ext ω; rw [postStd_def, postVar_def]
  rw [heq]
  exact stronglyMeasurable_condVar.measurable.sqrt

/-- Selects the element of `cand ω ⊆ Fin 2` maximizing posterior standard deviation under `m`
(defaulting to `0` if empty). -/
noncomputable def selectMaxStdTwoPoint (m : MeasurableSpace TwoPointSampleSpace)
    (cand : TwoPointSampleSpace → Set (Fin 2)) (ω : TwoPointSampleSpace) : Fin 2 := by
  classical
  exact
    if (0 : Fin 2) ∈ cand ω ∧ (1 : Fin 2) ∈ cand ω then
      if postStd twoPointPriorMeasure m twoPointFunc 1 ω ≤
          postStd twoPointPriorMeasure m twoPointFunc 0 ω then 0 else 1
    else if (0 : Fin 2) ∈ cand ω then 0
    else if (1 : Fin 2) ∈ cand ω then 1
    else 0

/-- `selectMaxStdTwoPoint` depends only on the candidate set and the posterior standard deviations
at `0` and `1`. -/
theorem selectMaxStdTwoPoint_congr {m : MeasurableSpace TwoPointSampleSpace}
    {cand₁ cand₂ : TwoPointSampleSpace → Set (Fin 2)} {ω₁ ω₂ : TwoPointSampleSpace}
    (hcand : cand₁ ω₁ = cand₂ ω₂)
    (h0 : postStd twoPointPriorMeasure m twoPointFunc 0 ω₁ =
      postStd twoPointPriorMeasure m twoPointFunc 0 ω₂)
    (h1 : postStd twoPointPriorMeasure m twoPointFunc 1 ω₁ =
      postStd twoPointPriorMeasure m twoPointFunc 1 ω₂) :
    selectMaxStdTwoPoint m cand₁ ω₁ = selectMaxStdTwoPoint m cand₂ ω₂ := by
  classical
  simp only [selectMaxStdTwoPoint, hcand, h0, h1]

/-- Measurability of `selectMaxStdTwoPoint` with respect to any sub-σ-algebra containing `m` and
the candidate membership events. -/
theorem measurable_selectMaxStdTwoPoint_of_le
    {m mTarget : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi }}
    (hm : m.1 ≤ mTarget.1)
    {cand : TwoPointSampleSpace → Set (Fin 2)}
    (hc0 : MeasurableSet[mTarget.1] {ω | (0 : Fin 2) ∈ cand ω})
    (hc1 : MeasurableSet[mTarget.1] {ω | (1 : Fin 2) ∈ cand ω}) :
    Measurable[mTarget.1] (selectMaxStdTwoPoint m.1 cand) := by
  classical
  have hstd0 : Measurable[mTarget.1]
      (fun ω ↦ postStd twoPointPriorMeasure m.1 twoPointFunc 0 ω) :=
    (measurable_postStd_twoPoint m.1 0).mono hm le_rfl
  have hstd1 : Measurable[mTarget.1]
      (fun ω ↦ postStd twoPointPriorMeasure m.1 twoPointFunc 1 ω) :=
    (measurable_postStd_twoPoint m.1 1).mono hm le_rfl
  refine Measurable.ite (hc0.inter hc1)
    (Measurable.ite (measurableSet_le hstd1 hstd0) measurable_const measurable_const) ?_
  exact Measurable.ite hc0 measurable_const (Measurable.ite hc1 measurable_const measurable_const)

/-- Measurability of `selectMaxStdTwoPoint` given measurability of candidate membership events. -/
theorem measurable_selectMaxStdTwoPoint (m : MeasurableSpace TwoPointSampleSpace)
    (hm : m ≤ MeasurableSpace.pi)
    {cand : TwoPointSampleSpace → Set (Fin 2)}
    (hc0 : MeasurableSet[MeasurableSpace.pi] {ω | (0 : Fin 2) ∈ cand ω})
    (hc1 : MeasurableSet[MeasurableSpace.pi] {ω | (1 : Fin 2) ∈ cand ω}) :
    Measurable[MeasurableSpace.pi] (selectMaxStdTwoPoint m cand) :=
  measurable_selectMaxStdTwoPoint_of_le
    (m := ⟨m, hm⟩) (mTarget := ⟨MeasurableSpace.pi, le_rfl⟩) hm hc0 hc1

/-- `selectMaxStdTwoPoint` lies in `cand ω` whenever `cand ω` is nonempty. -/
theorem selectMaxStdTwoPoint_mem (m : MeasurableSpace TwoPointSampleSpace)
    (cand : TwoPointSampleSpace → Set (Fin 2)) (ω : TwoPointSampleSpace)
    (hne : (cand ω).Nonempty) :
    selectMaxStdTwoPoint m cand ω ∈ cand ω := by
  classical
  rcases hne with ⟨pt, hpt⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) pt with rfl | rfl
  · by_cases h1 : (1 : Fin 2) ∈ cand ω
    · simp only [selectMaxStdTwoPoint, hpt, h1, and_self, ↓reduceIte]
      split_ifs <;> assumption
    · simp [selectMaxStdTwoPoint, hpt, h1]
  · by_cases h0 : (0 : Fin 2) ∈ cand ω
    · simp only [selectMaxStdTwoPoint, h0, hpt, and_self, ↓reduceIte]
      split_ifs <;> assumption
    · simp [selectMaxStdTwoPoint, h0, hpt]

/-- `selectMaxStdTwoPoint` maximizes `postStd` over `cand ω`. -/
theorem selectMaxStdTwoPoint_max_std (m : MeasurableSpace TwoPointSampleSpace)
    (cand : TwoPointSampleSpace → Set (Fin 2)) (ω : TwoPointSampleSpace)
    {x' : Fin 2} (hx' : x' ∈ cand ω) :
    postStd twoPointPriorMeasure m twoPointFunc x' ω ≤
      postStd twoPointPriorMeasure m twoPointFunc (selectMaxStdTwoPoint m cand ω) ω := by
  classical
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x' with rfl | rfl
  · by_cases h1 : (1 : Fin 2) ∈ cand ω
    · simp only [selectMaxStdTwoPoint, hx', h1, and_self, ↓reduceIte]
      split_ifs with hle; exacts [le_rfl, le_of_not_ge hle]
    · simp [selectMaxStdTwoPoint, hx', h1]
  · by_cases h0 : (0 : Fin 2) ∈ cand ω
    · simp only [selectMaxStdTwoPoint, h0, hx', and_self, ↓reduceIte]
      split_ifs with hle; exacts [hle, le_rfl]
    · simp [selectMaxStdTwoPoint, h0, hx']

/-- Measurability of evaluating `twoPointFunc` at a measurable random query point `q`. -/
theorem measurable_twoPointEvalAt {q : TwoPointSampleSpace → Fin 2} (hq : Measurable q) :
    Measurable (fun ω ↦ twoPointFunc ω (q ω)) := by
  have heq : (fun ω ↦ twoPointFunc ω (q ω)) =
      fun ω ↦ if q ω = 0 then ω (Sum.inl 0) else ω (Sum.inl 1) := by
    ext ω
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (q ω) with h | h <;> simp [h]
  rw [heq]
  exact Measurable.ite (hq (measurableSet_singleton 0))
    (measurable_pi_apply (Sum.inl (0 : Fin 2))) (measurable_pi_apply (Sum.inl (1 : Fin 2)))

/-! ### 3. Sequential PS-BAX witness on `Fin 2` -/

private structure TwoPointStepState where
  m : MeasurableSpace TwoPointSampleSpace
  hm : m ≤ MeasurableSpace.pi
  obs : TwoPointSampleSpace → Finset (Fin 2)
  obs_meas : Measurable[m] obs
  val : TwoPointSampleSpace → Fin 2 → ℝ
  val_meas : Measurable[m] val
  val_eq : ∀ ω pt, pt ∈ obs ω → val ω pt = twoPointFunc ω pt

private noncomputable def twoPointStepSample (st : TwoPointStepState) (n : ℕ)
    (ω : TwoPointSampleSpace) (pt : Fin 2) : ℝ :=
  if pt ∈ st.obs ω then st.val ω pt else ω (Sum.inr (n, pt))

private lemma measurable_twoPointStepSample (st : TwoPointStepState) (n : ℕ) :
    Measurable (twoPointStepSample st n) := by
  rw [measurable_pi_iff]
  intro pt
  have hmem : MeasurableSet {ω | pt ∈ st.obs ω} :=
    (st.obs_meas.mono st.hm le_rfl) (MeasurableSet.of_discrete (s := {S : Finset (Fin 2) | pt ∈ S}))
  have hval : Measurable fun ω ↦ st.val ω pt :=
    (measurable_pi_apply pt).comp (st.val_meas.mono st.hm le_rfl)
  exact Measurable.ite hmem hval (measurable_pi_apply (Sum.inr (n, pt)))

private noncomputable def twoPointStepQuery (st : TwoPointStepState) (n : ℕ) :
    TwoPointSampleSpace → Fin 2 :=
  selectMaxStdTwoPoint st.m (fun ω ↦ superlevelSet 0 (twoPointStepSample st n ω))

private lemma measurable_twoPointStepQuery (st : TwoPointStepState) (n : ℕ) :
    Measurable (twoPointStepQuery st n) := by
  have hfS := measurable_twoPointStepSample st n
  refine measurable_selectMaxStdTwoPoint st.m st.hm ?_ ?_
  · rw [show {ω | (0 : Fin 2) ∈ superlevelSet 0 (twoPointStepSample st n ω)} =
        (fun ω ↦ twoPointStepSample st n ω 0) ⁻¹' Ioi 0 from by ext ω; simp]
    exact ((measurable_pi_apply (0 : Fin 2)).comp hfS) measurableSet_Ioi
  · rw [show {ω | (1 : Fin 2) ∈ superlevelSet 0 (twoPointStepSample st n ω)} =
        (fun ω ↦ twoPointStepSample st n ω 1) ⁻¹' Ioi 0 from by ext ω; simp]
    exact ((measurable_pi_apply (1 : Fin 2)).comp hfS) measurableSet_Ioi

private noncomputable def twoPointStepObs (st : TwoPointStepState) (n : ℕ)
    (ω : TwoPointSampleSpace) : ℝ :=
  twoPointFunc ω (twoPointStepQuery st n ω) + 0

private lemma measurable_twoPointStepObs (st : TwoPointStepState) (n : ℕ) :
    Measurable (twoPointStepObs st n) := by
  rw [show twoPointStepObs st n = fun ω ↦ twoPointFunc ω (twoPointStepQuery st n ω) from
    funext fun ω ↦ by simp [twoPointStepObs]]
  exact measurable_twoPointEvalAt (measurable_twoPointStepQuery st n)

private noncomputable def twoPointState : ℕ → TwoPointStepState
  | 0 =>
    { m := ⊥, hm := bot_le, obs := fun _ ↦ ∅, obs_meas := measurable_const,
      val := fun _ _ ↦ 0, val_meas := measurable_const,
      val_eq := fun _ _ h ↦ absurd h (Finset.notMem_empty _) }
  | n + 1 =>
    let st := twoPointState n
    let q := twoPointStepQuery st n
    let y := twoPointStepObs st n
    let mNext : Unit → MeasurableSpace TwoPointSampleSpace := fun _ ↦
      st.m ⊔ MeasurableSpace.comap (fun ω ↦ (q ω, y ω)) inferInstance
    have hq_m : Measurable[mNext ()] q :=
      measurable_fst.comp (measurable_iff_comap_le.mpr le_sup_right)
    have hy_m : Measurable[mNext ()] y :=
      measurable_snd.comp (measurable_iff_comap_le.mpr le_sup_right)
    { m := mNext ()
      hm := sup_le st.hm ((measurable_twoPointStepQuery st n).prodMk
        (measurable_twoPointStepObs st n)).comap_le
      obs := fun ω ↦ insert (q ω) (st.obs ω)
      obs_meas :=
        (measurable_of_countable (f := fun p : Fin 2 × Finset (Fin 2) ↦ insert p.1 p.2)).comp
          (hq_m.prodMk (st.obs_meas.mono le_sup_left le_rfl))
      val := fun ω pt ↦ if pt = q ω then y ω else st.val ω pt
      val_meas := by
        rw [@measurable_pi_iff _ _ _ (mNext ())]
        intro pt
        have heq_pt : MeasurableSet[mNext ()] {ω | pt = q ω} := by
          rw [show {ω | pt = q ω} = q ⁻¹' {pt} by ext ω; simp [eq_comm]]
          exact hq_m (measurableSet_singleton pt)
        exact Measurable.ite heq_pt hy_m
          ((measurable_pi_apply pt).comp (st.val_meas.mono le_sup_left le_rfl))
      val_eq := fun ω pt hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hprev
        · simp [y, twoPointStepObs, q]
        · by_cases hpt : pt = q ω <;> simp [hpt, y, twoPointStepObs, q, st.val_eq ω pt hprev] }

/-- Posterior sample process for the two-point Gaussian process superlevel-set problem. -/
noncomputable def twoPointPostSample (n : ℕ) : TwoPointSampleSpace → Fin 2 → ℝ :=
  twoPointStepSample (twoPointState n) n

/-- Selected query sequence for the two-point Gaussian process superlevel-set problem. -/
noncomputable def twoPointQuery (n : ℕ) : TwoPointSampleSpace → Fin 2 :=
  twoPointStepQuery (twoPointState n) n

/-- Noiseless innovation sequence (`v = 0`) for the two-point PS-BAX witness. -/
def twoPointNoise (_n : ℕ) (_ω : TwoPointSampleSpace) : ℝ := 0

/-- Pointwise evaluation identity for `twoPointNoise`. -/
@[simp]
theorem twoPointNoise_apply (n : ℕ) (ω : TwoPointSampleSpace) :
    twoPointNoise n ω = 0 := by rfl

/-- Observation sequence `y_n = f(x_n) + ε_n` for the two-point PS-BAX witness. -/
noncomputable def twoPointObs (n : ℕ) : TwoPointSampleSpace → ℝ :=
  twoPointStepObs (twoPointState n) n

private lemma measurable_twoPointPostSample (n : ℕ) : Measurable (twoPointPostSample n) :=
  measurable_twoPointStepSample (twoPointState n) n

private lemma measurable_twoPointQuery (n : ℕ) : Measurable (twoPointQuery n) :=
  measurable_twoPointStepQuery (twoPointState n) n

private lemma measurable_twoPointNoise (n : ℕ) : Measurable (twoPointNoise n) := measurable_const

private lemma measurable_twoPointObs (n : ℕ) : Measurable (twoPointObs n) :=
  measurable_twoPointStepObs (twoPointState n) n

private lemma twoPointState_m_eq_dataFiltration (n : ℕ) :
    (twoPointState n).m =
      dataFiltration ⟨⊥, bot_le⟩ twoPointQuery measurable_twoPointQuery
        twoPointObs measurable_twoPointObs n := by
  induction n with
  | zero => rw [dataFiltration_zero]; rfl
  | succ n ih => rw [dataFiltration_succ]; change (twoPointState n).m ⊔ _ = _; rw [ih]; rfl

/-- Coordinate index set on `TwoPointSampleSpace` consisting of latent function coordinates in
`S` together with sample block coordinates indexed by `K : Set ℕ`. -/
def twoPointCoords (S : Finset (Fin 2)) (K : Set ℕ) : Set (Fin 2 ⊕ (ℕ × Fin 2)) :=
  (Sum.inl '' (S : Set (Fin 2))) ∪ {idx | ∃ k ∈ K, ∃ pt : Fin 2, idx = Sum.inr (k, pt)}

/-- Unfolding identity for `twoPointCoords`. -/
theorem twoPointCoords_def (S : Finset (Fin 2)) (K : Set ℕ) :
    twoPointCoords S K =
      (Sum.inl '' (S : Set (Fin 2))) ∪ {idx | ∃ k ∈ K, ∃ pt : Fin 2, idx = Sum.inr (k, pt)} := by
  rfl

/-- Latent coordinates in `S` belong to `twoPointCoords S K`. -/
theorem mem_twoPointCoords_inl {S : Finset (Fin 2)} {K : Set ℕ} {pt : Fin 2} (hpt : pt ∈ S) :
    Sum.inl pt ∈ twoPointCoords S K :=
  Or.inl ⟨pt, hpt, rfl⟩

/-- Sample-block coordinates indexed by `k ∈ K` belong to `twoPointCoords S K`. -/
theorem mem_twoPointCoords_inr {S : Finset (Fin 2)} {K : Set ℕ} {k : ℕ} (hk : k ∈ K)
    (pt : Fin 2) :
    Sum.inr (k, pt) ∈ twoPointCoords S K :=
  Or.inr ⟨k, hk, pt, rfl⟩

/-- Monotonicity of `twoPointCoords` with respect to domain and sample-index inclusion. -/
theorem twoPointCoords_mono {S₁ S₂ : Finset (Fin 2)} {K₁ K₂ : Set ℕ}
    (hS : S₁ ⊆ S₂) (hK : K₁ ⊆ K₂) :
    twoPointCoords S₁ K₁ ⊆ twoPointCoords S₂ K₂ := by
  refine Set.union_subset_union (Set.image_mono hS) ?_
  rintro idx ⟨k, hk, pt, rfl⟩
  exact ⟨k, hK hk, pt, rfl⟩

/-- `twoPointFunc` is measurable with respect to `coordSpace _ (twoPointCoords Finset.univ K)`
for every index set `K : Set ℕ`. -/
theorem measurable_twoPointFunc_coordSpace (K : Set ℕ) :
    Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords Finset.univ K)] twoPointFunc := by
  rw [@measurable_pi_iff _ _ _
    (coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords Finset.univ K))]
  intro pt
  exact measurable_coord_of_mem (Or.inl ⟨pt, Finset.mem_univ pt, rfl⟩)

private def twoPointHistCoords (S : Finset (Fin 2)) (n : ℕ) : Set (Fin 2 ⊕ (ℕ × Fin 2)) :=
  twoPointCoords S (Set.Iio n)

private def twoPointMask (S : Finset (Fin 2)) (n : ℕ) (ω : TwoPointSampleSpace) :
    TwoPointSampleSpace
  | Sum.inl pt => if pt ∈ S then ω (Sum.inl pt) else 0
  | Sum.inr (k, pt) => if k < n then ω (Sum.inr (k, pt)) else 0

private lemma measurable_twoPointMask (S : Finset (Fin 2)) (n : ℕ) :
    Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointHistCoords S n)] (twoPointMask S n) := by
  rw [@measurable_pi_iff _ _ _ (coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointHistCoords S n))]
  intro idx
  rcases idx with pt | ⟨k, pt⟩
  · by_cases hpt : pt ∈ S
    · simpa [twoPointMask, hpt] using measurable_coord_of_mem (Or.inl ⟨pt, hpt, rfl⟩)
    · simp [twoPointMask, hpt]
  · by_cases hk : k < n
    · simpa [twoPointMask, hk] using measurable_coord_of_mem (Or.inr ⟨k, hk, pt, rfl⟩)
    · simp [twoPointMask, hk]

private lemma twoPointMask_idem_le (S : Finset (Fin 2)) {k n : ℕ} (hkn : k ≤ n)
    (ω : TwoPointSampleSpace) :
    twoPointMask S k (twoPointMask S n ω) = twoPointMask S k ω := by
  ext idx
  rcases idx with pt | ⟨j, pt⟩
  · by_cases hpt : pt ∈ S <;> simp [twoPointMask, hpt]
  · by_cases hj : j < k
    · simp [twoPointMask, hj, lt_of_lt_of_le hj hkn]
    · simp [twoPointMask, hj]

/-- Two points agreeing on every `m`-measurable set receive the same value under any `m`-measurable
map into a space with measurable singletons. -/
theorem eq_of_measurable_of_mem_iff {Ω α : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSingletonClass α] {g : Ω → α} (hg : Measurable[m] g)
    {ω ω' : Ω} (hiff : ∀ A : Set Ω, MeasurableSet[m] A → (ω ∈ A ↔ ω' ∈ A)) :
    g ω = g ω' :=
  (hiff (g ⁻¹' {g ω'}) (hg (measurableSet_singleton _))).mpr rfl

private lemma twoPointMask_hist_invariants (S : Finset (Fin 2)) (n : ℕ) :
    (∀ ω, (twoPointState n).obs ω ⊆ S ↔ (twoPointState n).obs (twoPointMask S n ω) ⊆ S) ∧
    (∀ A : Set TwoPointSampleSpace,
      MeasurableSet[histFiltration ⟨⊥, bot_le⟩ twoPointPostSample measurable_twoPointPostSample
        twoPointQuery measurable_twoPointQuery twoPointObs measurable_twoPointObs n] A →
      ∀ ω, (twoPointState n).obs ω ⊆ S → (ω ∈ A ↔ twoPointMask S n ω ∈ A)) := by
  let FHist := histFiltration ⟨⊥, bot_le⟩ twoPointPostSample measurable_twoPointPostSample
    twoPointQuery measurable_twoPointQuery twoPointObs measurable_twoPointObs
  induction n with
  | zero =>
    refine ⟨fun _ ↦ by simp [twoPointState], fun A hA _ _ ↦ ?_⟩
    rw [histFiltration_zero] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl <;> simp
  | succ n ih =>
    rcases ih with ⟨ih_obs, ih_meas⟩
    have hm_le_Hn : (twoPointState n).m ≤ FHist n := by
      rw [twoPointState_m_eq_dataFiltration]
      exact dataFiltration_le_histFiltration ⟨⊥, bot_le⟩ twoPointPostSample
        measurable_twoPointPostSample twoPointQuery measurable_twoPointQuery
        twoPointObs measurable_twoPointObs n
    have hStepEq : ∀ ω, (twoPointState n).obs ω ⊆ S →
        let ω' := twoPointMask S (n + 1) ω
        (twoPointState n).obs ω = (twoPointState n).obs ω' ∧
        twoPointPostSample n ω = twoPointPostSample n ω' ∧
        twoPointQuery n ω = twoPointQuery n ω' := by
      intro ω hSub ω'
      have hidem := twoPointMask_idem_le S (Nat.le_succ n) ω
      have hSub' : (twoPointState n).obs ω' ⊆ S := by rw [ih_obs ω', hidem, ← ih_obs ω]; exact hSub
      have hA_iff : ∀ A : Set TwoPointSampleSpace, MeasurableSet[FHist n] A → (ω ∈ A ↔ ω' ∈ A) :=
        fun A hA ↦ by rw [ih_meas A hA ω hSub, ← hidem, ← ih_meas A hA ω' hSub']
      have hobs_eq := eq_of_measurable_of_mem_iff ((twoPointState n).obs_meas.mono hm_le_Hn le_rfl)
        hA_iff
      have hval_eq : (twoPointState n).val ω = (twoPointState n).val ω' := by
        ext pt
        exact eq_of_measurable_of_mem_iff
          (((measurable_pi_apply pt).comp (twoPointState n).val_meas).mono hm_le_Hn le_rfl) hA_iff
      have hfS_eq : twoPointPostSample n ω = twoPointPostSample n ω' := by
        ext pt
        have hc : ω' (Sum.inr (n, pt)) = ω (Sum.inr (n, pt)) := by
          simp [ω', twoPointMask, Nat.lt_succ_self n]
        simp [twoPointPostSample, twoPointStepSample, hobs_eq, hval_eq, hc]
      have hstd_eq (pt : Fin 2) :
          postStd twoPointPriorMeasure (twoPointState n).m twoPointFunc pt ω =
          postStd twoPointPriorMeasure (twoPointState n).m twoPointFunc pt ω' :=
        eq_of_measurable_of_mem_iff
          ((measurable_postStd_twoPoint (twoPointState n).m pt).mono hm_le_Hn le_rfl) hA_iff
      have hq_eq : twoPointQuery n ω = twoPointQuery n ω' := by
        classical
        have hstep_eq : twoPointStepSample (twoPointState n) n ω =
            twoPointStepSample (twoPointState n) n ω' := hfS_eq
        simp only [twoPointQuery, twoPointStepQuery, selectMaxStdTwoPoint, hstep_eq,
          hstd_eq 0, hstd_eq 1]
      exact ⟨hobs_eq, hfS_eq, hq_eq⟩
    have hObsIff : ∀ ω, (twoPointState (n + 1)).obs ω ⊆ S ↔
        (twoPointState (n + 1)).obs (twoPointMask S (n + 1) ω) ⊆ S := by
      intro ω
      let ω' := twoPointMask S (n + 1) ω
      have hidem := twoPointMask_idem_le S (Nat.le_succ n) ω
      have hSub_iff : (twoPointState n).obs ω ⊆ S ↔ (twoPointState n).obs ω' ⊆ S := by
        rw [ih_obs ω, ← hidem, ← ih_obs ω']
      change insert (twoPointQuery n ω) ((twoPointState n).obs ω) ⊆ S ↔
        insert (twoPointQuery n ω') ((twoPointState n).obs ω') ⊆ S
      rw [Finset.insert_subset_iff, Finset.insert_subset_iff]
      refine ⟨fun ⟨hqS, hSub⟩ ↦ ?_, fun ⟨hqS', hSub'⟩ ↦ ?_⟩
      · obtain ⟨_, _, hq_eq⟩ := hStepEq ω hSub
        exact ⟨hq_eq ▸ hqS, hSub_iff.mp hSub⟩
      · have hSub := hSub_iff.mpr hSub'
        obtain ⟨_, _, hq_eq⟩ := hStepEq ω hSub
        exact ⟨hq_eq.symm ▸ hqS', hSub⟩
    refine ⟨hObsIff, ?_⟩
    let mInv : Unit → MeasurableSpace TwoPointSampleSpace := fun _ ↦
      { MeasurableSet' A := ∀ ω, (twoPointState (n + 1)).obs ω ⊆ S →
          (ω ∈ A ↔ twoPointMask S (n + 1) ω ∈ A)
        measurableSet_empty := fun _ _ ↦ Iff.rfl
        measurableSet_compl := fun _ hA ω hSub ↦ not_congr (hA ω hSub)
        measurableSet_iUnion := fun f hf ω hSub ↦ by
          simp only [mem_iUnion]; exact exists_congr fun i ↦ hf i ω hSub }
    suffices hle : FHist (n + 1) ≤ mInv () from fun A hA ↦ hle A hA
    rw [histFiltration_succ]
    refine sup_le ?_ ?_
    · intro A hA ω hSub1
      have hSub := (Finset.subset_insert _ _).trans hSub1
      have hSub' := (Finset.subset_insert _ _).trans ((hObsIff ω).mp hSub1)
      have hidem := twoPointMask_idem_le S (Nat.le_succ n) ω
      rw [ih_meas A hA ω hSub, ← hidem, ← ih_meas A hA (twoPointMask S (n + 1) ω) hSub']
    · rintro _ ⟨T, _, rfl⟩ ω hSub1
      have hSub := (Finset.subset_insert _ _).trans hSub1
      have hqS := hSub1 (Finset.mem_insert_self _ _)
      obtain ⟨_, hfS_eq, hq_eq⟩ := hStepEq ω hSub
      have hy_eq : twoPointObs n ω = twoPointObs n (twoPointMask S (n + 1) ω) := by
        change twoPointFunc ω (twoPointQuery n ω) + 0 =
          twoPointFunc (twoPointMask S (n + 1) ω) (twoPointQuery n (twoPointMask S (n + 1) ω)) + 0
        rw [← hq_eq]
        simp [twoPointFunc, twoPointMask, show twoPointQuery n ω ∈ S from hqS]
      simp only [mem_preimage, hfS_eq, hq_eq, hy_eq]

private lemma histFiltration_twoPoint_le_univ (n : ℕ) :
    histFiltration ⟨⊥, bot_le⟩ twoPointPostSample measurable_twoPointPostSample
        twoPointQuery measurable_twoPointQuery twoPointObs measurable_twoPointObs n ≤
      coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointHistCoords Finset.univ n) := by
  let FHist := histFiltration ⟨⊥, bot_le⟩ twoPointPostSample measurable_twoPointPostSample
    twoPointQuery measurable_twoPointQuery twoPointObs measurable_twoPointObs
  intro A hA
  have hpre : A = twoPointMask Finset.univ n ⁻¹' A := by
    ext ω; exact (twoPointMask_hist_invariants Finset.univ n).2 A hA ω (Finset.subset_univ _)
  rw [hpre]
  exact (measurable_twoPointMask Finset.univ n) (FHist.le n A hA)

private noncomputable def twoPointPostLawProb (n : ℕ) (B : Set (Fin 2 → ℝ))
    (ω : TwoPointSampleSpace) : ℝ :=
  ∫ z : Fin 2 → ℝ,
    B.indicator (1 : (Fin 2 → ℝ) → ℝ)
      (fun pt ↦ if pt ∈ (twoPointState n).obs ω then (twoPointState n).val ω pt else z pt)
    ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)

private lemma stronglyMeasurable_twoPointPostLawProb (n : ℕ) {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet B) :
    StronglyMeasurable[(twoPointState n).m] (twoPointPostLawProb n B) := by
  let K : (Finset (Fin 2) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → ℝ := fun p ↦
    B.indicator (1 : (Fin 2 → ℝ) → ℝ) (fun pt ↦ if pt ∈ p.1.1 then p.1.2 pt else p.2 pt)
  have hK_meas : Measurable K := by
    refine (measurable_const.indicator hB).comp (Measurable.of_eval fun pt ↦ ?_)
    have hmem : MeasurableSet
        {p : (Finset (Fin 2) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | pt ∈ p.1.1} :=
      (measurable_fst.comp measurable_fst)
        (MeasurableSet.of_discrete (s := {S : Finset (Fin 2) | pt ∈ S}))
    exact Measurable.ite hmem
      ((measurable_pi_apply pt).comp (measurable_snd.comp measurable_fst))
      ((measurable_pi_apply pt).comp measurable_snd)
  exact hK_meas.stronglyMeasurable.integral_prod_right'.comp_measurable
    ((twoPointState n).obs_meas.prodMk (twoPointState n).val_meas)

private lemma integrable_twoPointPostLawProb (n : ℕ) {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet B) :
    Integrable (twoPointPostLawProb n B) twoPointPriorMeasure := by
  refine Integrable.of_bound
    ((stronglyMeasurable_twoPointPostLawProb n hB).mono (twoPointState n).hm).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnorm (z : Fin 2 → ℝ) :
      ‖B.indicator (1 : (Fin 2 → ℝ) → ℝ)
        (fun pt ↦ if pt ∈ (twoPointState n).obs ω then (twoPointState n).val ω pt else z pt)‖ ≤
        1 := by
    by_cases hz : (fun pt ↦
        if pt ∈ (twoPointState n).obs ω then (twoPointState n).val ω pt else z pt) ∈ B <;>
      simp [hz]
  dsimp only [twoPointPostLawProb]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hnorm)).trans (by simp)

/-- Hybrid coordinate map assigning unqueried points in `Fin 2 \ S` to their latent prior
coordinates and queried points in `S` to fresh sample block `fresh`. -/
def twoPointHybridIdx (S : Finset (Fin 2)) (fresh : ℕ) (pt : Fin 2) :
    Fin 2 ⊕ (ℕ × Fin 2) :=
  if pt ∈ S then Sum.inr (fresh, pt) else Sum.inl pt

/-- Unfolding identity for `twoPointHybridIdx`. -/
theorem twoPointHybridIdx_def (S : Finset (Fin 2)) (fresh : ℕ) (pt : Fin 2) :
    twoPointHybridIdx S fresh pt = if pt ∈ S then Sum.inr (fresh, pt) else Sum.inl pt := by
  rfl

/-- `twoPointHybridIdx` maps points in `S` to sample block `fresh`. -/
@[simp]
theorem twoPointHybridIdx_of_mem {S : Finset (Fin 2)} {fresh : ℕ} {pt : Fin 2} (h : pt ∈ S) :
    twoPointHybridIdx S fresh pt = Sum.inr (fresh, pt) := by
  simp [twoPointHybridIdx, h]

/-- `twoPointHybridIdx` maps points outside `S` to their latent coordinate. -/
@[simp]
theorem twoPointHybridIdx_of_notMem {S : Finset (Fin 2)} {fresh : ℕ} {pt : Fin 2}
    (h : pt ∉ S) :
    twoPointHybridIdx S fresh pt = Sum.inl pt := by
  simp [twoPointHybridIdx, h]

/-- `twoPointHybridIdx S fresh` is injective on `Fin 2`. -/
theorem injective_twoPointHybridIdx (S : Finset (Fin 2)) (fresh : ℕ) :
    Function.Injective (twoPointHybridIdx S fresh) := by
  intro pt₁ pt₂ hEq
  rw [twoPointHybridIdx, twoPointHybridIdx] at hEq
  by_cases h1 : pt₁ ∈ S <;> by_cases h2 : pt₂ ∈ S <;>
    simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and,
      reduceCtorEq] at hEq
  all_goals exact hEq

/-- Integrating an indicator event of a hybrid sample (using stored values `v` on `o` and fresh
coordinates `twoPointHybridIdx S fresh` off `o`) over an event measurable in
`coordSpace _ (twoPointCoords S K)` equals integrating the conditional probability law against
`Measure.pi (fun _ ↦ gaussianReal 0 1)` whenever `fresh ∉ K`. -/
theorem setIntegral_twoPointHybrid_eq (S : Finset (Fin 2)) {K : Set ℕ} {fresh : ℕ}
    (hfresh : fresh ∉ K)
    {B : Set (Fin 2 → ℝ)} (hB : MeasurableSet B)
    {E : Set TwoPointSampleSpace}
    (hE : MeasurableSet[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S K)] E)
    {o : TwoPointSampleSpace → Finset (Fin 2)}
    (ho : Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S K)] o)
    {v : TwoPointSampleSpace → Fin 2 → ℝ}
    (hv : Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S K)] v) :
    ∫ ω in E,
        B.indicator (1 : (Fin 2 → ℝ) → ℝ)
          (fun pt ↦ if pt ∈ o ω then v ω pt else ω (twoPointHybridIdx S fresh pt))
        ∂twoPointPriorMeasure =
      ∫ ω in E,
        (∫ z : Fin 2 → ℝ,
          B.indicator (1 : (Fin 2 → ℝ) → ℝ) (fun pt ↦ if pt ∈ o ω then v ω pt else z pt)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))
        ∂twoPointPriorMeasure := by
  classical
  let Z : TwoPointSampleSpace → Fin 2 → ℝ := fun ω pt ↦ ω (twoPointHybridIdx S fresh pt)
  let bE : TwoPointSampleSpace → Bool := fun ω ↦ if ω ∈ E then true else false
  let U : TwoPointSampleSpace → Bool × Finset (Fin 2) × (Fin 2 → ℝ) :=
    fun ω ↦ (bE ω, o ω, v ω)
  have hU_m : Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S K)] U :=
    (Measurable.ite hE measurable_const measurable_const).prodMk (ho.prodMk hv)
  have hU_meas : Measurable U := hU_m.mono (coordSpace_le _) le_rfl
  have hZ_m : Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (Set.range (twoPointHybridIdx S fresh))]
      Z := by
    rw [@measurable_pi_iff _ _ _
      (coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (Set.range (twoPointHybridIdx S fresh)))]
    intro pt
    exact measurable_coord_of_mem ⟨pt, rfl⟩
  have hZ_meas : Measurable Z := hZ_m.mono (coordSpace_le _) le_rfl
  have hDisj : Disjoint (twoPointCoords S K) (Set.range (twoPointHybridIdx S fresh)) := by
    rw [Set.disjoint_left]
    rintro idx hL ⟨pt, rfl⟩
    by_cases hpt : pt ∈ S
    · simp only [twoPointHybridIdx, hpt, ↓reduceIte] at hL
      rcases hL with ⟨_, _, hEq⟩ | ⟨k, hk, _, hEq⟩
      · cases hEq
      · cases hEq; exact hfresh hk
    · simp only [twoPointHybridIdx, hpt, ↓reduceIte] at hL
      rcases hL with ⟨pt', hpt', hEq⟩ | ⟨_, _, _, hEq⟩
      · cases hEq; exact hpt hpt'
      · cases hEq
  have hIndep : U ⟂ᵢ[twoPointPriorMeasure] Z := by
    rw [IndepFun_iff_Indep]
    exact indep_infinitePi_of_disjoint hDisj _ _ hU_m.comap_le hZ_m.comap_le
  have hZ_law : twoPointPriorMeasure.map Z = Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (injective_twoPointHybridIdx S fresh)
  let Φ : (Bool × Finset (Fin 2) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → ℝ := fun p ↦
    if p.1.1 = true then
      B.indicator (1 : (Fin 2 → ℝ) → ℝ)
        (fun pt ↦ if pt ∈ p.1.2.1 then p.1.2.2 pt else p.2 pt)
    else 0
  have hΦ_meas : Measurable Φ := by
    refine Measurable.ite
      ((measurable_fst.comp measurable_fst) (measurableSet_singleton true)) ?_ measurable_const
    refine (measurable_const.indicator hB).comp (Measurable.of_eval fun pt ↦ ?_)
    exact Measurable.ite
      ((measurable_fst.comp (measurable_snd.comp measurable_fst))
        (MeasurableSet.of_discrete (s := {T : Finset (Fin 2) | pt ∈ T})))
      ((measurable_pi_apply pt).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      ((measurable_pi_apply pt).comp measurable_snd)
  have _ : IsProbabilityMeasure (twoPointPriorMeasure.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have hΦ_int : Integrable Φ
      ((twoPointPriorMeasure.map U).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) := by
    refine Integrable.of_bound hΦ_meas.stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Φ]
    split_ifs with hb
    · by_cases hmem : (fun pt ↦ if pt ∈ p.1.2.1 then p.1.2.2 pt else p.2 pt) ∈ B <;> simp [hmem]
    · simp
  have hE_meas : MeasurableSet E := coordSpace_le _ E hE
  rw [← integral_indicator hE_meas, ← integral_indicator hE_meas]
  have hL : E.indicator
      (fun ω ↦ B.indicator (1 : (Fin 2 → ℝ) → ℝ)
        (fun pt ↦ if pt ∈ o ω then v ω pt else ω (twoPointHybridIdx S fresh pt))) =
      fun ω ↦ Φ (U ω, Z ω) := by ext ω; by_cases hω : ω ∈ E <;> simp [Φ, U, Z, bE, hω]
  have hR : E.indicator
      (fun ω ↦ ∫ z : Fin 2 → ℝ,
        B.indicator (1 : (Fin 2 → ℝ) → ℝ) (fun pt ↦ if pt ∈ o ω then v ω pt else z pt)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) =
      fun ω ↦ ∫ z : Fin 2 → ℝ, Φ (U ω, z) ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [Φ, U, bE, hω]
  rw [hL, hR,
    ← integral_map (hU_meas.prodMk hZ_meas).aemeasurable
      hΦ_meas.stronglyMeasurable.aestronglyMeasurable,
    hIndep.map_prod_eq_prod_map_map hU_meas.aemeasurable hZ_meas.aemeasurable, hZ_law,
    MeasureTheory.integral_prod Φ hΦ_int,
    integral_map hU_meas.aemeasurable
      (hΦ_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable]

/-- The two-point standard normal Gaussian process with `superlevelSet 0` and noiseless updates
satisfies all requirements of `IsPSBAXExecution`. -/
theorem isPSBAXExecution_twoPoint_superlevelSet :
    IsPSBAXExecution twoPointPriorMeasure twoPointFunc (superlevelSet 0) ⟨⊥, bot_le⟩
      twoPointPostSample twoPointQuery twoPointNoise 0 twoPointObs where
  prior_gp := isGaussianProcess_twoPointFunc
  f_meas := measurable_twoPointFunc
  O_meas := measurableSet_superlevelSet_eq 0
  fSample_meas := measurable_twoPointPostSample
  x_meas := measurable_twoPointQuery
  ε_meas := measurable_twoPointNoise
  y_meas := measurable_twoPointObs
  obs_eq := fun _ _ ↦ rfl
  noise_law _ := ⟨measurable_const.aemeasurable, by
    change Measure.map (fun _ ↦ (0 : ℝ)) twoPointPriorMeasure = gaussianReal 0 0
    rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]⟩
  noise_indep n := by
    have hle : MeasurableSpace.comap (twoPointNoise n) inferInstance ≤ ⊥ :=
      (measurable_const : Measurable[⊥] (twoPointNoise n)).comap_le
    exact indep_of_indep_of_le_left (indep_bot_left _) hle
  posterior_sample n B hB := by
    rw [condProb_def, condProb_def]
    let FData := dataFiltration ⟨⊥, bot_le⟩ twoPointQuery measurable_twoPointQuery
      twoPointObs measurable_twoPointObs
    let FHist := histFiltration ⟨⊥, bot_le⟩ twoPointPostSample measurable_twoPointPostSample
      twoPointQuery measurable_twoPointQuery twoPointObs measurable_twoPointObs
    have hmData_eq : (twoPointState n).m = FData n := twoPointState_m_eq_dataFiltration n
    have hmData_le_Hist : FData n ≤ FHist n :=
      dataFiltration_le_histFiltration ⟨⊥, bot_le⟩ twoPointPostSample
        measurable_twoPointPostSample twoPointQuery measurable_twoPointQuery
        twoPointObs measurable_twoPointObs n
    have hPL_int := integrable_twoPointPostLawProb n hB
    have hPL_sm_data : StronglyMeasurable[FData n] (twoPointPostLawProb n B) :=
      hmData_eq ▸ stronglyMeasurable_twoPointPostLawProb n hB
    have hPL_sm_hist :
        StronglyMeasurable[FHist n ⊔ MeasurableSpace.comap twoPointFunc inferInstance]
          (twoPointPostLawProb n B) :=
      hPL_sm_data.mono (hmData_le_Hist.trans le_sup_left)
    have hHistF_le_univ :
        FHist n ⊔ MeasurableSpace.comap twoPointFunc inferInstance ≤
          coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords Finset.univ (Set.Iio n)) :=
      sup_le (histFiltration_twoPoint_le_univ n)
        (measurable_twoPointFunc_coordSpace (Set.Iio n)).comap_le
    have hfS_cond : twoPointPostLawProb n B =ᵐ[twoPointPriorMeasure]
        twoPointPriorMeasure[(twoPointPostSample n ⁻¹' B).indicator 1 |
          FHist n ⊔ MeasurableSpace.comap twoPointFunc inferInstance] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq
        (sup_le (FHist.le n) measurable_twoPointFunc.comap_le)
        ((integrable_const (1 : ℝ)).indicator (hB.preimage (measurable_twoPointPostSample n)))
        (fun _ _ _ ↦ hPL_int.integrableOn) (fun A hA _ ↦ ?_) hPL_sm_hist.aestronglyMeasurable
      have hA_c := hHistF_le_univ A hA
      have hm_le_c := (hmData_eq.trans_le (hmData_le_Hist.trans le_sup_left)).trans hHistF_le_univ
      have ho_c := (twoPointState n).obs_meas.mono hm_le_c le_rfl
      have hv_c := (twoPointState n).val_meas.mono hm_le_c le_rfl
      refine (setIntegral_twoPointHybrid_eq Finset.univ (by simp : n ∉ Set.Iio n)
        hB hA_c ho_c hv_c).symm.trans ?_
      refine setIntegral_congr_ae
        (sup_le (FHist.le n) measurable_twoPointFunc.comap_le A hA)
        (Filter.Eventually.of_forall fun ω _ ↦ ?_)
      have hfS_eq : (fun pt ↦ if pt ∈ (twoPointState n).obs ω then (twoPointState n).val ω pt
          else ω (twoPointHybridIdx Finset.univ n pt)) = twoPointPostSample n ω := by
        ext pt; simp [twoPointHybridIdx, twoPointPostSample, twoPointStepSample]
      rw [hfS_eq]; rfl
    have hf_cond : twoPointPostLawProb n B =ᵐ[twoPointPriorMeasure]
        twoPointPriorMeasure[(twoPointFunc ⁻¹' B).indicator 1 | FData n] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (FData.le n)
        ((integrable_const (1 : ℝ)).indicator (hB.preimage measurable_twoPointFunc))
        (fun _ _ _ ↦ hPL_int.integrableOn) (fun A hA _ ↦ ?_) hPL_sm_data.aestronglyMeasurable
      have hA_meas : MeasurableSet A := FData.le n A hA
      let E (S : Finset (Fin 2)) : Set TwoPointSampleSpace :=
        A ∩ {ω | (twoPointState n).obs ω = S}
      have hE_meas (S : Finset (Fin 2)) : MeasurableSet (E S) :=
        hA_meas.inter (((twoPointState n).obs_meas.mono (twoPointState n).hm le_rfl)
          (measurableSet_singleton S))
      have hE_disj : Pairwise fun S T : Finset (Fin 2) ↦ Disjoint (E S) (E T) := fun _ _ hST ↦
        Set.disjoint_left.mpr fun _ hS hT ↦ hST (hS.2.symm.trans hT.2)
      have hE_union : (⋃ S : Finset (Fin 2), E S) = A := by ext ω; simp [E]
      simp only [Pi.one_def]
      rw [← hE_union,
        integral_iUnion_fintype hE_meas hE_disj (fun _ ↦ hPL_int.integrableOn),
        integral_iUnion_fintype hE_meas hE_disj (fun _ ↦
          ((integrable_const (1 : ℝ)).indicator
            (hB.preimage measurable_twoPointFunc)).integrableOn)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rcases twoPointMask_hist_invariants S n with ⟨hObsIff, hMeasIff⟩
      have hES_hist : MeasurableSet[FHist n] (E S) :=
        (hmData_le_Hist A hA).inter
          (hmData_le_Hist _ (hmData_eq ▸ (twoPointState n).obs_meas (measurableSet_singleton S)))
      have hES_pre : E S = twoPointMask S n ⁻¹' E S := by
        ext ω
        exact ⟨fun hω ↦ (hMeasIff (E S) hES_hist ω hω.2.le).mp hω, fun hω' ↦
          (hMeasIff (E S) hES_hist ω ((hObsIff ω).mpr hω'.2.le)).mpr hω'⟩
      have hES_c :
          MeasurableSet[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S (Set.Iio n))] (E S) :=
        hES_pre ▸ measurable_twoPointMask S n (hE_meas S)
      let oMask (ω : TwoPointSampleSpace) := (twoPointState n).obs (twoPointMask S n ω)
      let vMask (ω : TwoPointSampleSpace) := (twoPointState n).val (twoPointMask S n ω)
      have ho_c :
          Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S (Set.Iio n))] oMask :=
        ((twoPointState n).obs_meas.mono (twoPointState n).hm le_rfl).comp
          (measurable_twoPointMask S n)
      have hv_c :
          Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S (Set.Iio n))] vMask :=
        ((twoPointState n).val_meas.mono (twoPointState n).hm le_rfl).comp
          (measurable_twoPointMask S n)
      have hStep :=
        (setIntegral_twoPointHybrid_eq S (by simp : n ∉ Set.Iio n) hB hES_c ho_c hv_c).symm
      have hOV_eq (ω : TwoPointSampleSpace) (hω : ω ∈ E S) :
          (twoPointState n).obs ω = oMask ω ∧ (twoPointState n).val ω = vMask ω := by
        have hiff : ∀ C : Set TwoPointSampleSpace, MeasurableSet[FHist n] C →
            (ω ∈ C ↔ twoPointMask S n ω ∈ C) := fun C hC ↦ hMeasIff C hC ω hω.2.le
        refine ⟨eq_of_measurable_of_mem_iff
          ((twoPointState n).obs_meas.mono (hmData_eq.trans_le hmData_le_Hist) le_rfl) hiff, ?_⟩
        ext pt
        exact eq_of_measurable_of_mem_iff
          (((measurable_pi_apply pt).comp (twoPointState n).val_meas).mono
            (hmData_eq.trans_le hmData_le_Hist) le_rfl) hiff
      have hLHS_c : ∫ ω in E S, twoPointPostLawProb n B ω ∂twoPointPriorMeasure =
          ∫ ω in E S,
            (∫ z : Fin 2 → ℝ,
              B.indicator (1 : (Fin 2 → ℝ) → ℝ)
                (fun pt ↦ if pt ∈ oMask ω then vMask ω pt else z pt)
              ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))
            ∂twoPointPriorMeasure := by
        refine setIntegral_congr_ae (hE_meas S) (Filter.Eventually.of_forall fun ω hω ↦ ?_)
        rcases hOV_eq ω hω with ⟨ho_eq, hv_eq⟩
        simp only [twoPointPostLawProb, ho_eq, hv_eq]
      have hRHS_c : ∫ ω in E S,
            B.indicator (1 : (Fin 2 → ℝ) → ℝ)
              (fun pt ↦ if pt ∈ oMask ω then vMask ω pt else ω (twoPointHybridIdx S n pt))
            ∂twoPointPriorMeasure =
          ∫ ω in E S, (twoPointFunc ⁻¹' B).indicator 1 ω ∂twoPointPriorMeasure := by
        refine setIntegral_congr_ae (hE_meas S) (Filter.Eventually.of_forall fun ω hω ↦ ?_)
        rcases hOV_eq ω hω with ⟨ho_eq, hv_eq⟩
        have hfn : (fun pt ↦ if pt ∈ oMask ω then vMask ω pt else ω (twoPointHybridIdx S n pt)) =
            twoPointFunc ω := by
          ext pt
          rw [← ho_eq, ← hv_eq, hω.2]
          by_cases hpt : pt ∈ S
          · simp [hpt, (twoPointState n).val_eq ω pt (hω.2.symm ▸ hpt)]
          · simp [hpt, twoPointHybridIdx]
        rw [hfn]; rfl
      exact hLHS_c.trans (hStep.trans hRHS_c)
    exact hfS_cond.symm.trans hf_cond
  x_adapted n := by
    let FData := dataFiltration ⟨⊥, bot_le⟩ twoPointQuery measurable_twoPointQuery
      twoPointObs measurable_twoPointObs
    have hmData_eq : (twoPointState n).m = FData n := twoPointState_m_eq_dataFiltration n
    let mTarget : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨FData n ⊔ MeasurableSpace.comap (twoPointPostSample n) inferInstance,
        sup_le (FData.le n) (measurable_twoPointPostSample n).comap_le⟩
    have hm_le : (twoPointState n).m ≤ mTarget.1 := hmData_eq.trans_le le_sup_left
    have hfS_m : Measurable[mTarget.1] (twoPointPostSample n) :=
      measurable_iff_comap_le.mpr le_sup_right
    have hc (pt : Fin 2) : MeasurableSet[mTarget.1]
        {ω | pt ∈ superlevelSet 0 (twoPointPostSample n ω)} := by
      rw [show {ω | pt ∈ superlevelSet 0 (twoPointPostSample n ω)} =
          (fun ω ↦ twoPointPostSample n ω pt) ⁻¹' Ioi 0 from by ext ω; simp]
      exact ((measurable_pi_apply pt).comp hfS_m) measurableSet_Ioi
    exact measurable_selectMaxStdTwoPoint_of_le
      (m := ⟨(twoPointState n).m, (twoPointState n).hm⟩) (mTarget := mTarget)
      hm_le (hc 0) (hc 1)
  x_mem_of_nonempty n ω hne :=
    selectMaxStdTwoPoint_mem (twoPointState n).m
      (fun ω' ↦ superlevelSet 0 (twoPointPostSample n ω')) ω hne
  x_max_std n ω x' hx' := by
    rw [← twoPointState_m_eq_dataFiltration n]
    exact selectMaxStdTwoPoint_max_std (twoPointState n).m
      (fun ω' ↦ superlevelSet 0 (twoPointPostSample n ω')) ω hx'

/-- Joint non-vacuity and intended-domain satisfiability witness for `IsComplementIndependent` and
`IsPSBAXExecution` on `Fin 2`: a two-point Gaussian process with independent `N(0, 1)` marginals
whose strict superlevel set realizes every subset of `Fin 2` with probability `1 / 4`. -/
theorem exists_nondegenerate_psBax_superlevelSet_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : Ω → Fin 2 → ℝ) (O : (Fin 2 → ℝ) → Set (Fin 2))
      (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
      (fSample : ℕ → Ω → Fin 2 → ℝ) (x : ℕ → Ω → Fin 2) (ε : ℕ → Ω → ℝ)
      (v : ℝ≥0) (y : ℕ → Ω → ℝ),
      IsComplementIndependent O ∧
      (∀ pt : Fin 2, HasLaw (fun ω ↦ f ω pt) (gaussianReal 0 1) P) ∧
      iIndepFun (fun pt ω ↦ f ω pt) P ∧
      (∀ S : Set (Fin 2), P.real {ω | O (f ω) = S} = 1 / 4) ∧
      IsPSBAXExecution P f O D0 fSample x ε v y :=
  ⟨TwoPointSampleSpace, inferInstance, twoPointPriorMeasure, inferInstance,
    twoPointFunc, superlevelSet 0, ⟨⊥, bot_le⟩,
    twoPointPostSample, twoPointQuery, twoPointNoise, 0, twoPointObs,
    isComplementIndependent_superlevelSet 0, hasLaw_twoPointFunc, iIndepFun_twoPointFunc,
    prob_twoPoint_superlevelSet_eq_quarter, isPSBAXExecution_twoPoint_superlevelSet⟩

end Papers.arxiv_2410_20596
