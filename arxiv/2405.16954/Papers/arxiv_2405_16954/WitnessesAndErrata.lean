module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.RademacherWitness

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.ProductMeasure

/-!
# Counterexamples for Literal `λ = 0, ν > 0` Statements (`arXiv:2405.16954`)

This module supplies compiling counterexamples refuting the literal `λ = 0, ν > 0` statements of
`lem:iterate-bound`, `lem:approx-desent`, and `lem:kl-ineq` from Junwen Qiu, Bohao Ma, and Andre
Milzarek, *Convergence of SGD with momentum in the nonconvex setting: A time window-based analysis*,
`arXiv:2405.16954` (2024).

On `Ω = ℕ × Bool × Bool` equipped with a geometric-product-Bernoulli probability measure, the
`1`-smooth lower-bounded objective `f(y) = y^2 / 2` (satisfying `HasLojasiewiczOnCrit`), step
sizes `α_k = (1 / (1 + ν)) / (k + 1)`, and natural filtration `ℱ_k = σ(x^0, ..., x^k)`, for
every `ν > 0` the literal inequalities evaluated at `x^{γ_k}` (rather than `meritFirst 0 x (γ_k) =
x^{γ_k - 1}`) fail with strictly positive probability for every threshold `K_T ≥ 1`.

## Main declarations

* `Papers.arxiv_2405_16954.refute_literal_iterate_bound`: refutation of literal
  `lem:iterate-bound` for all `ν > 0`.
* `Papers.arxiv_2405_16954.refute_literal_approx_descent`: refutation of literal
  `lem:approx-desent` for all `ν > 0`.
* `Papers.arxiv_2405_16954.refute_literal_kl_ineq`: refutation of literal `lem:kl-ineq` for all
  `ν > 0` and all Łojasiewicz parameters `(U, η, C, θ, ϑ)`.

## Source correspondence

* `\label{lem:iterate-bound}`, `\label{lem:kl-ineq}`
  (`sgdm.tex`, lines 612–626, 655–662, 767–772, 1138–1417):
  `refute_literal_iterate_bound`, `refute_literal_approx_descent`, `refute_literal_kl_ineq`.

## Formalization Notes

* Each counterexample constructs a genuine `SGDM` process with `λ = 0, ν > 0`, `As:sgd`,
  `Assumption:1`, `Assumption:2`, and `ℱ_k = σ(x^0, ..., x^k)` refuting the literal `x^{γ_k}`
  formulation for all `K_T ≥ 1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section LambdaZeroCounterexamples

private def geomNatMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

private lemma geomNatMeasure_singleton (n : ℕ) :
    geomNatMeasure {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [geomNatMeasure, Measure.sum_apply _ (MeasurableSet.singleton n)]
  simp only [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton n), Set.indicator_singleton]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [Ne.symm hm]

private lemma isProbabilityMeasure_geomNat : IsProbabilityMeasure geomNatMeasure where
  measure_univ := by
    rw [geomNatMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by simp)

private def ceSpaceMeasure : Measure (ℕ × Bool × Bool) :=
  geomNatMeasure.prod (fairBoolMeasure.prod fairBoolMeasure)

private lemma isProbabilityMeasure_ceSpace : IsProbabilityMeasure ceSpaceMeasure := by
  have : IsProbabilityMeasure geomNatMeasure := isProbabilityMeasure_geomNat
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  dsimp [ceSpaceMeasure]
  infer_instance

private lemma ceSpaceMeasure_singleton (n : ℕ) (b₁ b₂ : Bool) :
    ceSpaceMeasure {(n, b₁, b₂)} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ((2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞)) := by
  have : IsProbabilityMeasure geomNatMeasure := isProbabilityMeasure_geomNat
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have hset : ({(n, b₁, b₂)} : Set (ℕ × Bool × Bool)) = {n} ×ˢ ({b₁} ×ˢ {b₂}) := by
    ext ⟨m, c₁, c₂⟩
    simp [Prod.ext_iff]
  rw [ceSpaceMeasure, hset, Measure.prod_prod, Measure.prod_prod, geomNatMeasure_singleton,
    fairBoolMeasure_singleton, fairBoolMeasure_singleton]

private def ceFun (y : ℝ) : ℝ :=
  y ^ 2 / 2

private lemma hasGradientAt_ceFun (y : ℝ) : HasGradientAt ceFun y y := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
    simpa using ((hasDerivAt_pow 2 y).div_const 2)
  exact (hd : HasDerivAt ceFun y y).hasGradientAt'

private lemma gradient_ceFun (y : ℝ) : gradient ceFun y = y :=
  (hasGradientAt_ceFun y).gradient

private def ceAlpha (nu : ℝ) : ℕ → ℝ :=
  polyStepSchedule (1 / (1 + nu)) 1 1

private lemma ceAlpha_pos {nu : ℝ} (hnu : 0 < nu) (j : ℕ) : 0 < ceAlpha nu j := by
  rw [ceAlpha, polyStepSchedule_apply]
  have hnu1 : 0 < 1 + nu := by linarith
  positivity

private lemma ceAlpha_le {nu : ℝ} (hnu : 0 < nu) (j : ℕ) : ceAlpha nu j ≤ 1 / (1 + nu) := by
  rw [ceAlpha, polyStepSchedule_apply, Real.rpow_one]
  have hnu1 : 0 < 1 + nu := by linarith
  exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])

private lemma ceAlpha_le_one {nu : ℝ} (hnu : 0 < nu) (j : ℕ) : ceAlpha nu j ≤ 1 := by
  have hnu1 : 0 < 1 + nu := by linarith
  exact (ceAlpha_le hnu j).trans ((div_le_one hnu1).mpr (by linarith))

private def ceTrigIdx (nu : ℝ) (n : ℕ) : ℕ :=
  windowIndex (ceAlpha nu) (canonicalWindow 1 0 nu) (n + 3)

private lemma three_le_ceTrigIdx (nu : ℝ) (n : ℕ) : 3 ≤ ceTrigIdx nu n := by
  have hmono := windowIndex_strictMono (ceAlpha nu) (canonicalWindow 1 0 nu)
  have h1 : windowIndex (ceAlpha nu) (canonicalWindow 1 0 nu) 1 = 1 := windowIndex_one _ _
  have h2 : 2 ≤ windowIndex (ceAlpha nu) (canonicalWindow 1 0 nu) 2 := by
    have := hmono (by decide : 1 < 2)
    omega
  have h3 : 3 ≤ windowIndex (ceAlpha nu) (canonicalWindow 1 0 nu) 3 := by
    have := hmono (by decide : 2 < 3)
    omega
  exact h3.trans (hmono.monotone (by omega : 3 ≤ n + 3))

private def ceFlip (nu : ℝ) (k : ℕ) (ω : ℕ × Bool × Bool) : ℕ × Bool × Bool :=
  if ceTrigIdx nu ω.1 = k + 2 then (ω.1, !ω.2.1, ω.2.2)
  else if ceTrigIdx nu ω.1 = k + 1 then (ω.1, ω.2.1, !ω.2.2)
  else ω

private lemma ceFlip_involutive (nu : ℝ) (k : ℕ) : Function.Involutive (ceFlip nu k) := by
  intro ⟨n, b₁, b₂⟩
  dsimp only [ceFlip]
  by_cases h1 : ceTrigIdx nu n = k + 2
  · simp [h1]
  · by_cases h2 : ceTrigIdx nu n = k + 1
    · simp [h2]
    · simp [h1, h2]

private lemma measurePreserving_ceFlip (nu : ℝ) (k : ℕ) :
    MeasurePreserving (ceFlip nu k) ceSpaceMeasure ceSpaceMeasure := by
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro ⟨n, b₁, b₂⟩
  have hinv := ceFlip_involutive nu k
  have hpre : ceFlip nu k ⁻¹' {(n, b₁, b₂)} = {ceFlip nu k (n, b₁, b₂)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, hinv ω]
    · intro h
      rw [h, hinv (n, b₁, b₂)]
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _), hpre]
  rcases hflip : ceFlip nu k (n, b₁, b₂) with ⟨n', c₁, c₂⟩
  have hn' : n' = n := by
    dsimp only [ceFlip] at hflip
    split_ifs at hflip <;> exact (Prod.mk.inj hflip).1.symm
  subst hn'
  rw [ceSpaceMeasure_singleton, ceSpaceMeasure_singleton]

private def ceSgn (b : Bool) : ℝ := if b then 1 else -1

private lemma ceSgn_not (b : Bool) : ceSgn (!b) = -ceSgn b := by
  cases b <;> simp [ceSgn]

private lemma abs_ceSgn (b : Bool) : |ceSgn b| = 1 := by
  cases b <;> simp [ceSgn]

private def ceNoise (nu : ℝ) (k : ℕ) (ω : ℕ × Bool × Bool) : ℝ :=
  if k + 2 = ceTrigIdx nu ω.1 then ceAlpha nu (k + 1) * ceSgn ω.2.1
  else if k + 1 = ceTrigIdx nu ω.1 then
    -(1 - (1 + nu) * ceAlpha nu k) * ceAlpha nu (k - 1) * ceSgn ω.2.1 * ceSgn ω.2.2
  else 0

private lemma ceNoise_flip (nu : ℝ) (k : ℕ) (ω : ℕ × Bool × Bool) :
    ceNoise nu k (ceFlip nu k ω) = -ceNoise nu k ω := by
  rcases ω with ⟨n, b₁, b₂⟩
  dsimp only [ceFlip, ceNoise]
  by_cases h1 : ceTrigIdx nu n = k + 2
  · rw [ite_eq_left h1, ite_eq_left h1.symm]
    dsimp only
    rw [ite_eq_left h1.symm, ceSgn_not]
    ring
  · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
    by_cases h2 : ceTrigIdx nu n = k + 1
    · rw [ite_eq_left h2]
      dsimp only
      rw [ite_eq_right (Ne.symm h1), ite_eq_left h2.symm, ite_eq_left h2.symm, ceSgn_not]
      ring
    · rw [ite_eq_right h2, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), neg_zero]

private lemma ceNoise_zero (nu : ℝ) (ω : ℕ × Bool × Bool) : ceNoise nu 0 ω = 0 := by
  have hm := three_le_ceTrigIdx nu ω.1
  dsimp only [ceNoise]
  have h1 : (0 : ℕ) + 2 ≠ ceTrigIdx nu ω.1 := by omega
  have h2 : (0 : ℕ) + 1 ≠ ceTrigIdx nu ω.1 := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

private lemma abs_ceNoise_le_one {nu : ℝ} (hnu : 0 < nu) (k : ℕ) (ω : ℕ × Bool × Bool) :
    |ceNoise nu k ω| ≤ 1 := by
  have hnu1 : 0 < 1 + nu := by linarith
  have hfac : |1 - (1 + nu) * ceAlpha nu k| ≤ 1 := by
    have h0 : 0 ≤ (1 + nu) * ceAlpha nu k := mul_nonneg hnu1.le (ceAlpha_pos hnu k).le
    have h1 : (1 + nu) * ceAlpha nu k ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left (ceAlpha_le hnu k) hnu1.le
      rwa [mul_one_div_cancel hnu1.ne'] at hm
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  dsimp only [ceNoise]
  split_ifs
  · rw [abs_mul, abs_ceSgn, mul_one, abs_of_pos (ceAlpha_pos hnu (k + 1))]
    exact ceAlpha_le_one hnu (k + 1)
  · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_ceSgn, abs_ceSgn, mul_one, mul_one,
      abs_of_pos (ceAlpha_pos hnu (k - 1))]
    nlinarith [abs_nonneg (1 - (1 + nu) * ceAlpha nu k), hfac, ceAlpha_le_one hnu (k - 1)]
  · norm_num

private lemma ceNoise_eq_zero_of_ge {nu : ℝ} {k : ℕ} {ω : ℕ × Bool × Bool}
    (hk : ceTrigIdx nu ω.1 ≤ k) : ceNoise nu k ω = 0 := by
  dsimp only [ceNoise]
  have h1 : k + 2 ≠ ceTrigIdx nu ω.1 := by omega
  have h2 : k + 1 ≠ ceTrigIdx nu ω.1 := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

private def ceX (nu : ℝ) (k : ℕ) (ω : ℕ × Bool × Bool) : ℝ :=
  sgdmSeq ceFun 0 nu (ceAlpha nu) 0 (fun j ↦ ceNoise nu j ω) k

private def ceFilt (nu : ℝ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × Bool × Bool)) :=
  Filtration.natural (ceX nu) (fun _ ↦ StronglyMeasurable.of_discrete)

private lemma ceIterate_formula {nu : ℝ} (ω : ℕ × Bool × Bool) :
    let m := ceTrigIdx nu ω.1
    (∀ k ≤ m - 2, ceX nu k ω = 0) ∧
      ceX nu (m - 1) ω = ceAlpha nu (m - 2) * ceAlpha nu (m - 1) * ceSgn ω.2.1 ∧
      (ω.2.2 = true → ceX nu m ω = 0) := by
  intro m
  have hm3 : 3 ≤ m := three_le_ceTrigIdx nu ω.1
  have hzero : ∀ k ≤ m - 2, ceX nu k ω = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => exact sgdmSeq_zero _ _ _ _ _ _
      | 1 => exact sgdmSeq_one _ _ _ _ _ _
      | j + 2 =>
        have hj1 : j + 1 ≤ m - 2 := by omega
        have hj0 : j ≤ m - 2 := by omega
        have hx1 : ceX nu (j + 1) ω = 0 := ih (j + 1) (Nat.lt_succ_self _) hj1
        have hx0 : ceX nu j ω = 0 := ih j (by omega) hj0
        have he0 : ceNoise nu (j + 1) ω = 0 := by
          dsimp only [ceNoise]
          have h1 : j + 1 + 2 ≠ m := by omega
          have h2 : j + 1 + 1 ≠ m := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
        rw [ceX, sgdmSeq_succ_succ]
        change ceX nu (j + 1) ω -
            ceAlpha nu (j + 1) • (gradient ceFun (ceX nu (j + 1) ω +
              nu • (ceX nu (j + 1) ω - ceX nu j ω)) - ceNoise nu (j + 1) ω) +
            (0 : ℝ) • (ceX nu (j + 1) ω - ceX nu j ω) = 0
        rw [hx1, hx0, he0, sub_self, smul_zero, add_zero, gradient_ceFun 0, sub_self, smul_zero,
          sub_zero, zero_smul, add_zero]
  have hxm1 : ceX nu (m - 1) ω = ceAlpha nu (m - 2) * ceAlpha nu (m - 1) * ceSgn ω.2.1 := by
    obtain ⟨j, hj⟩ : ∃ j, m - 2 = j + 1 := ⟨m - 3, by omega⟩
    have hm1_eq : m - 1 = j + 2 := by omega
    have hj1 : j + 1 = m - 2 := hj.symm
    have hxj1 : ceX nu (j + 1) ω = 0 := hzero (j + 1) (by omega)
    have hxj0 : ceX nu j ω = 0 := hzero j (by omega)
    have hej : ceNoise nu (j + 1) ω = ceAlpha nu (m - 1) * ceSgn ω.2.1 := by
      dsimp only [ceNoise]
      have h1 : j + 1 + 2 = m := by omega
      rw [ite_eq_left h1, show j + 1 + 1 = m - 1 by omega]
    conv_lhs => rw [hm1_eq, ceX, sgdmSeq_succ_succ]
    change ceX nu (j + 1) ω -
        ceAlpha nu (j + 1) • (gradient ceFun (ceX nu (j + 1) ω +
          nu • (ceX nu (j + 1) ω - ceX nu j ω)) - ceNoise nu (j + 1) ω) +
        (0 : ℝ) • (ceX nu (j + 1) ω - ceX nu j ω) =
      ceAlpha nu (m - 2) * ceAlpha nu (m - 1) * ceSgn ω.2.1
    rw [hxj1, hxj0, hej, hj1, sub_self, smul_zero, add_zero, gradient_ceFun 0]
    simp [smul_eq_mul, mul_assoc]
  have hxm : ω.2.2 = true → ceX nu m ω = 0 := by
    intro hb2
    obtain ⟨j, hj⟩ : ∃ j, m - 1 = j + 1 := ⟨m - 2, by omega⟩
    have hm_eq : m = j + 2 := by omega
    have hj1 : j + 1 = m - 1 := hj.symm
    have hxj0 : ceX nu j ω = 0 := hzero j (by omega)
    have hej : ceNoise nu (j + 1) ω =
        -(1 - (1 + nu) * ceAlpha nu (m - 1)) * ceAlpha nu (m - 2) * ceSgn ω.2.1 := by
      dsimp only [ceNoise]
      have h1 : j + 1 + 2 ≠ m := by omega
      have h2 : j + 1 + 1 = m := by omega
      rw [ite_eq_right h1, ite_eq_left h2, hj1, show m - 1 - 1 = m - 2 by omega, hb2]
      simp [ceSgn]
    conv_lhs => rw [hm_eq, ceX, sgdmSeq_succ_succ]
    change ceX nu (j + 1) ω -
        ceAlpha nu (j + 1) • (gradient ceFun (ceX nu (j + 1) ω +
          nu • (ceX nu (j + 1) ω - ceX nu j ω)) - ceNoise nu (j + 1) ω) +
        (0 : ℝ) • (ceX nu (j + 1) ω - ceX nu j ω) = 0
    rw [hej, hj1, hxm1, hxj0, gradient_ceFun]
    simp only [sub_zero, smul_eq_mul]
    ring
  exact ⟨hzero, hxm1, hxm⟩

private lemma sgdmSeq_ceFlip_eq {nu : ℝ} {k j : ℕ} (hjk : j ≤ k) (ω : ℕ × Bool × Bool) :
    ceX nu j (ceFlip nu k ω) = ceX nu j ω := by
  have h1 : (ceFlip nu k ω).1 = ω.1 := by
    dsimp [ceFlip]; split_ifs <;> rfl
  set m := ceTrigIdx nu ω.1
  have hm_flip : ceTrigIdx nu (ceFlip nu k ω).1 = m := by rw [h1]
  have hm3 : 3 ≤ m := three_le_ceTrigIdx nu ω.1
  by_cases hA : m = k + 2
  · have hjA : j ≤ m - 2 := by omega
    have hL := (ceIterate_formula (nu := nu) (ceFlip nu k ω)).1 j (by rw [hm_flip]; exact hjA)
    have hR := (ceIterate_formula (nu := nu) ω).1 j hjA
    exact hL.trans hR.symm
  · by_cases hB : m = k + 1
    · have h21 : (ceFlip nu k ω).2.1 = ω.2.1 := by
        dsimp [ceFlip]; rw [ite_eq_right hA, ite_eq_left hB]
      have hnoise : ∀ i < k, ceNoise nu i (ceFlip nu k ω) = ceNoise nu i ω := fun i hi ↦ by
        dsimp only [ceNoise]
        rw [hm_flip, h21]
        have hne : i + 1 ≠ m := by omega
        by_cases h2 : i + 2 = m
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hne, ite_eq_right hne]
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        match j with
        | 0 => simp [ceX]
        | 1 => simp [ceX]
        | t + 2 =>
          have ht_k : t + 1 < k := by omega
          have ih1 := ih (t + 1) (Nat.lt_succ_self _) (by omega)
          have ih0 := ih t (by omega) (by omega)
          rw [ceX, ceX, sgdmSeq_succ_succ, sgdmSeq_succ_succ]
          change ceX nu (t + 1) (ceFlip nu k ω) -
              ceAlpha nu (t + 1) • (gradient ceFun (ceX nu (t + 1) (ceFlip nu k ω) +
                nu • (ceX nu (t + 1) (ceFlip nu k ω) - ceX nu t (ceFlip nu k ω))) -
                ceNoise nu (t + 1) (ceFlip nu k ω)) +
              (0 : ℝ) • (ceX nu (t + 1) (ceFlip nu k ω) - ceX nu t (ceFlip nu k ω)) =
            ceX nu (t + 1) ω -
              ceAlpha nu (t + 1) • (gradient ceFun (ceX nu (t + 1) ω +
                nu • (ceX nu (t + 1) ω - ceX nu t ω)) - ceNoise nu (t + 1) ω) +
              (0 : ℝ) • (ceX nu (t + 1) ω - ceX nu t ω)
          rw [ih1, ih0, hnoise (t + 1) ht_k]
    · have hfix : ceFlip nu k ω = ω := by
        dsimp [ceFlip]; rw [ite_eq_right hA, ite_eq_right hB]
      rw [hfix]

private lemma ceSystem_valid {nu : ℝ} (hnu : 0 < nu) :
    IsSmoothLowerBounded 1 0 ceFun ∧ HasLojasiewiczOnCrit ceFun ∧
      IsAdmissibleStepSize (ceAlpha nu) (fun _ ↦ 1) ∧
      IsSGDMProcess (ceFilt nu) ceFun 0 nu (ceAlpha nu) (ceX nu) (ceNoise nu) ∧
      IsSGDMNoise (ceNoise nu) (ceFilt nu) ceSpaceMeasure 1 := by
  have : IsProbabilityMeasure ceSpaceMeasure := isProbabilityMeasure_ceSpace
  have hf : IsSmoothLowerBounded 1 0 ceFun := by
    rw [isSmoothLowerBounded_iff]
    refine ⟨zero_lt_one, fun y ↦ by dsimp [ceFun]; positivity, zero_le_one, ?_, ?_⟩
    · intro y
      rw [gradient_ceFun y]
      exact (hasGradientAt_ceFun y).hasFDerivAt
    · intro y z
      rw [gradient_ceFun y, gradient_ceFun z, one_mul]
  have hkl : HasLojasiewiczOnCrit ceFun := by
    rw [hasLojasiewiczOnCrit_iff]
    intro xStar hx
    have hx0 : xStar = 0 := by simpa [mem_critSet_iff, gradient_ceFun] using hx
    subst hx0
    refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [hasSmoothLojasiewiczAt_iff]
    refine ⟨⟨le_rfl, by norm_num⟩, Set.univ, Filter.univ_mem, 1, zero_lt_one, 1, zero_lt_one,
      fun y _ _ _ ↦ ?_⟩
    rw [gradient_ceFun y, one_mul, show ceFun 0 = 0 by simp [ceFun], sub_zero,
      abs_of_nonneg (by dsimp [ceFun]; positivity), ← Real.sqrt_eq_rpow, Real.norm_eq_abs]
    have hle : y ^ 2 / 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq_eq_abs y)
  have hbasic := isBasicStepSize_polyStepSchedule (α := 1 / (1 + nu)) (β := 1) (γ := 1)
    (div_pos one_pos (by linarith)) zero_le_one (by norm_num) le_rfl
  have hαβ : IsAdmissibleStepSize (ceAlpha nu) (fun _ ↦ 1) := hbasic.isAdmissibleStepSize
  have hsm_ceX : ∀ k, StronglyMeasurable[ceFilt nu k] (ceX nu k) := fun k ↦
    (comap_measurable (ceX nu k)).stronglyMeasurable.mono
      (le_iSup_of_le k (le_iSup_of_le (le_refl k) le_rfl))
  have hx_proc : IsSGDMProcess (ceFilt nu) ceFun 0 nu (ceAlpha nu) (ceX nu) (ceNoise nu) := by
    rw [isSGDMProcess_iff]
    refine ⟨⟨0, fun ω ↦ ⟨?_, ?_⟩⟩, hsm_ceX, fun ω ↦ ?_⟩
    · exact sgdmSeq_zero _ _ _ _ _ _
    · exact sgdmSeq_one _ _ _ _ _ _
    · exact isSGDMSeq_sgdmSeq ceFun 0 nu (ceAlpha nu) 0 (fun j ↦ ceNoise nu j ω)
  have he_noise : IsSGDMNoise (ceNoise nu) (ceFilt nu) ceSpaceMeasure 1 := by
    rw [isSGDMNoise_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        have hz : ceNoise nu 0 = 0 := funext (ceNoise_zero nu)
        rw [hz]
        exact stronglyMeasurable_zero
      | succ m =>
        have hk1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        have heq : ceNoise nu (m + 1) = fun ω ↦
            (ceAlpha nu (m + 1))⁻¹ * (ceX nu (m + 2) ω - ceX nu (m + 1) ω) +
              gradient ceFun (ceX nu (m + 1) ω + nu • (ceX nu (m + 1) ω - ceX nu m ω)) := by
          ext ω
          have hupd := (hx_proc.isSGDMSeq ω).step hk1
          have hα_pos : 0 < ceAlpha nu (m + 1) := ceAlpha_pos hnu (m + 1)
          have hid : ceX nu (m + 2) ω - ceX nu (m + 1) ω =
              -(ceAlpha nu (m + 1) * (gradient ceFun
                (ceX nu (m + 1) ω + nu • (ceX nu (m + 1) ω - ceX nu m ω)) -
                ceNoise nu (m + 1) ω)) := by
            rw [hupd, sgdmGrad_def, sgdmTilde_def, zero_smul, add_zero, smul_eq_mul]
            simp only [Nat.add_sub_cancel]
            ring
          rw [hid]
          field_simp [hα_pos.ne']
          ring
        rw [heq]
        have hm2 : StronglyMeasurable[ceFilt nu (m + 2)] (ceX nu (m + 2)) := hsm_ceX (m + 2)
        have hm1 : StronglyMeasurable[ceFilt nu (m + 2)] (ceX nu (m + 1)) :=
          (hsm_ceX (m + 1)).mono ((ceFilt nu).mono (Nat.le_succ _))
        have hm0 : StronglyMeasurable[ceFilt nu (m + 2)] (ceX nu m) :=
          (hsm_ceX m).mono ((ceFilt nu).mono (by omega))
        have hg : StronglyMeasurable[ceFilt nu (m + 2)]
            (fun ω ↦ gradient ceFun (ceX nu (m + 1) ω + nu • (ceX nu (m + 1) ω - ceX nu m ω))) :=
          hf.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
            (hm1.add ((hm1.sub hm0).const_smul nu))
        exact (((hm2.sub hm1).const_mul (ceAlpha nu (m + 1))⁻¹).add hg)
    · intro k
      refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ceNoise_le_one hnu k ω
    · intro k
      have he_int : Integrable (ceNoise nu k) ceSpaceMeasure :=
        Integrable.of_mem_Icc (-1) 1 Measurable.of_discrete.aemeasurable
          (Eventually.of_forall fun ω ↦ by
            have := abs_le.mp (abs_ceNoise_le_one hnu k ω)
            exact ⟨this.1, this.2⟩)
      refine (ae_eq_condExp_of_forall_setIntegral_eq ((ceFilt nu).le k) he_int ?_ ?_
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      · intro _ _ _; exact integrableOn_zero
      · intro s hs _
        simp only [Pi.zero_apply, MeasureTheory.integral_zero]
        have hinv : ceFlip nu k ⁻¹' s = s := by
          let mFlip : MeasurableSpace (ℕ × Bool × Bool) :=
            { MeasurableSet' := fun t ↦ ceFlip nu k ⁻¹' t = t
              measurableSet_empty := rfl
              measurableSet_compl := fun t ht ↦ by simp [Set.preimage_compl, ht]
              measurableSet_iUnion := fun f hf ↦ by simp [Set.preimage_iUnion, hf] }
          have hle : ceFilt nu k ≤ mFlip := by
            refine iSup₂_le fun j hj ↦ ?_
            rintro t ⟨u, _, rfl⟩
            change ceFlip nu k ⁻¹' (ceX nu j ⁻¹' u) = ceX nu j ⁻¹' u
            rw [← Set.preimage_comp]
            congr 1
            ext ω
            exact sgdmSeq_ceFlip_eq hj ω
          exact hle s hs
        have hmp := measurePreserving_ceFlip nu k
        have hint_flip : ∫ ω in s, ceNoise nu k ω ∂ceSpaceMeasure =
            ∫ ω in s, ceNoise nu k (ceFlip nu k ω) ∂ceSpaceMeasure := by
          have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.ofInvolutive (ceFlip nu k)
            (ceFlip_involutive nu k) Measurable.of_discrete).measurableEmbedding (ceNoise nu k) s
          simpa [hinv] using h1.symm
        have hneg : ∫ ω in s, ceNoise nu k (ceFlip nu k ω) ∂ceSpaceMeasure =
            -∫ ω in s, ceNoise nu k ω ∂ceSpaceMeasure := by
          simp_rw [show ∀ ω, ceNoise nu k (ceFlip nu k ω) = -ceNoise nu k ω
            from fun ω ↦ ceNoise_flip nu k ω]
          exact integral_neg _
        linarith [hint_flip, hneg]
    · intro k
      have hsq_le : (fun ω ↦ ‖ceNoise nu k ω‖ ^ 2) ≤ᵐ[ceSpaceMeasure] fun _ ↦ (1 : ℝ) ^ 2 :=
        Eventually.of_forall fun ω ↦ by
          dsimp only
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (ceNoise nu k ω), abs_ceNoise_le_one hnu k ω]
      have hsq_int : Integrable (fun ω ↦ ‖ceNoise nu k ω‖ ^ 2) ceSpaceMeasure :=
        Integrable.of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable
          (Eventually.of_forall fun ω ↦ ⟨by positivity, by
            rw [Real.norm_eq_abs]
            nlinarith [abs_nonneg (ceNoise nu k ω), abs_ceNoise_le_one hnu k ω]⟩)
      have hc_int : Integrable (fun _ : ℕ × Bool × Bool ↦ (1 : ℝ) ^ 2) ceSpaceMeasure :=
        integrable_const _
      refine (condExp_mono hsq_int hc_int hsq_le).trans_eq ?_
      rw [condExp_const ((ceFilt nu).le k) ((1 : ℝ) ^ 2)]
  exact ⟨hf, hkl, hαβ, hx_proc, he_noise⟩

private lemma ceWitness_point_bounds {nu : ℝ} (hnu : 0 < nu) (n : ℕ) :
    let T := canonicalWindow 1 0 nu
    let k := n + 3
    let ω : ℕ × Bool × Bool := (n, true, true)
    ceSpaceMeasure {ω} ≠ 0 ∧
      ω ∈ errorEvent (ceAlpha nu) (fun _ ↦ 1) T (ceNoise nu) ∧
      ceX nu (windowIndex (ceAlpha nu) T k) ω = 0 ∧
      auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k) = 0 ∧
      aggError (ceAlpha nu) T (ceNoise nu) k ω = 0 ∧
      tailError 0 T (ceAlpha nu) (ceNoise nu) k ω = 0 ∧
      tailError 0 T (ceAlpha nu) (ceNoise nu) (k + 1) ω = 0 ∧
      0 < windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) k := by
  intro T k ω
  have hmeas_ne : ceSpaceMeasure {ω} ≠ 0 := by
    rw [ceSpaceMeasure_singleton]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (by simp)
  let m := ceTrigIdx nu n
  have hm_eq : windowIndex (ceAlpha nu) T k = m := rfl
  have hm_lt : m < windowIndex (ceAlpha nu) T (k + 1) :=
    windowIndex_strictMono (ceAlpha nu) T (Nat.lt_succ_self k)
  have hmem_succ : m + 1 ∈ windowSet (ceAlpha nu) T k :=
    (mem_windowSet_iff (ceAlpha nu) T k (m + 1)).mpr ⟨Nat.lt_succ_self m, hm_lt⟩
  have hagg_zero : ∀ j ≥ k, aggError (ceAlpha nu) T (ceNoise nu) j ω = 0 := by
    intro j hj
    have hm_le : m ≤ windowIndex (ceAlpha nu) T j :=
      (windowIndex_strictMono (ceAlpha nu) T).monotone hj
    have hsum0 : ∀ ℓ ∈ windowSet (ceAlpha nu) T j,
        ∑ i ∈ Finset.Ico (windowIndex (ceAlpha nu) T j) ℓ,
          ceAlpha nu i • ceNoise nu i ω = 0 := fun ℓ _ ↦ Finset.sum_eq_zero fun i hi ↦ by
      have hi_ge : m ≤ i := hm_le.trans (Finset.mem_Ico.mp hi).1
      rw [ceNoise_eq_zero_of_ge (by exact hi_ge), smul_zero]
    exact le_antisymm (aggError_le (ceAlpha nu) T (ceNoise nu) fun ℓ hℓ ↦ by
      rw [hsum0 ℓ hℓ, norm_zero]) (aggError_nonneg (ceAlpha nu) T (ceNoise nu) j ω)
  have herr_mem : ω ∈ errorEvent (ceAlpha nu) (fun _ ↦ 1) T (ceNoise nu) := by
    rw [mem_errorEvent_iff]
    refine (summable_nat_add_iff k).mp ?_
    exact (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr fun i ↦ by
      simp [hagg_zero (i + k) (Nat.le_add_left k i)]
  have htail_k : tailError 0 T (ceAlpha nu) (ceNoise nu) k ω = 0 := by
    have hz : ∀ i : ℕ, aggError (ceAlpha nu) T (ceNoise nu) (k + i) ω ^ 2 = 0 := fun i ↦ by
      rw [hagg_zero (k + i) (Nat.le_add_right k i), zero_pow two_ne_zero]
    rw [tailError_def]
    simp [hz]
  have htail_k1 : tailError 0 T (ceAlpha nu) (ceNoise nu) (k + 1) ω = 0 := by
    have hz : ∀ i : ℕ, aggError (ceAlpha nu) T (ceNoise nu) (k + 1 + i) ω ^ 2 = 0 := fun i ↦ by
      rw [hagg_zero (k + 1 + i) (by omega), zero_pow two_ne_zero]
    rw [tailError_def]
    simp [hz]
  have hform := ceIterate_formula (nu := nu) ω
  have hxm0 : ceX nu m ω = 0 := hform.2.2 rfl
  have hz0 : auxZ 0 (fun j ↦ ceX nu j ω) m = 0 := by rw [auxZ_zero, hxm0]
  have hxm1_ne : ceX nu (m - 1) ω ≠ 0 := by
    rw [hform.2.1]
    dsimp only [ω, ceSgn]
    simp only [ite_true, mul_one]
    exact (mul_pos (ceAlpha_pos hnu _) (ceAlpha_pos hnu _)).ne'
  have hm3 : 3 ≤ m := three_le_ceTrigIdx nu n
  have hxm_succ : ceX nu (m + 1) ω = ceAlpha nu m * (nu * ceX nu (m - 1) ω) := by
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hm1_eq : m + 1 = j + 2 := by omega
    have hj1 : j + 1 = m := hj.symm
    have hj0 : j = m - 1 := by omega
    have hem : ceNoise nu m ω = 0 := ceNoise_eq_zero_of_ge (by exact le_rfl)
    rw [hm1_eq, ceX, sgdmSeq_succ_succ]
    change ceX nu (j + 1) ω -
        ceAlpha nu (j + 1) • (gradient ceFun (ceX nu (j + 1) ω +
          nu • (ceX nu (j + 1) ω - ceX nu j ω)) - ceNoise nu (j + 1) ω) +
        (0 : ℝ) • (ceX nu (j + 1) ω - ceX nu j ω) =
      ceAlpha nu m * (nu * ceX nu (m - 1) ω)
    rw [hj1, hj0, hxm0, hem, gradient_ceFun]
    simp [smul_eq_mul]
  have hdiam_pos : 0 < windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) k := by
    have hnorm_pos : 0 < ‖ceX nu (m + 1) ω - ceX nu m ω‖ := by
      rw [hxm0, sub_zero, hxm_succ, Real.norm_eq_abs, abs_pos]
      exact mul_ne_zero (ceAlpha_pos hnu m).ne' (mul_ne_zero hnu.ne' hxm1_ne)
    exact hnorm_pos.trans_le
      (norm_sub_windowIndex_le_windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) hmem_succ)
  exact ⟨hmeas_ne, herr_mem, hm_eq ▸ hxm0, hm_eq ▸ hz0, hagg_zero k le_rfl, htail_k, htail_k1,
    hdiam_pos⟩

/-- **Refutation of literal `lem:iterate-bound` for `λ = 0, ν > 0` (`sgdm.tex`, lines
612–626)**: for every `ν > 0`, there exists a valid `1`-smooth `SGDM` process with
`ℱ_k = σ(x^0, ..., x^k)` and `IsSGDMNoise e ℱ P 1` for which no threshold `K_T ≥ 1` makes the
first literal inequality of `lem:iterate-bound` hold almost surely for `k ≥ K_T`. -/
theorem refute_literal_iterate_bound {nu : ℝ} (hnu : 0 < nu) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_hP : IsProbabilityMeasure P) (f : ℝ → ℝ) (α : ℕ → ℝ) (x e : ℕ → Ω → ℝ),
      IsSmoothLowerBounded 1 0 f ∧ HasLojasiewiczOnCrit f ∧
      IsAdmissibleStepSize α (fun _ ↦ 1) ∧
      IsSGDMProcess ℱ f 0 nu α x e ∧ IsSGDMNoise e ℱ P 1 ∧
      0 < canonicalWindow 1 0 nu ∧
      canonicalWindow 1 0 nu ≤ (1 - (0 : ℝ)) ^ 2 / (20 * 1 * (1 + 2 * nu)) ∧
      ¬ ∃ K_T ≥ 1, ∀ᵐ ω ∂P, ∀ k ≥ K_T,
        let T := canonicalWindow 1 0 nu
        windowDiam α T 0 (fun j ↦ x j ω) k ^ 2 ≤
          (3 / 2 : ℝ) *
              ‖auxZ 0 (fun j ↦ x j ω) (windowIndex α T k) - x (windowIndex α T k) ω‖ ^ 2 +
            (15 / (1 - (0 : ℝ)) ^ 2) *
              (T ^ 2 * ‖gradient f (auxZ 0 (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 +
                aggError α T e k ω ^ 2) := by
  let T := canonicalWindow 1 0 nu
  obtain ⟨hf, hkl, hαβ, hx_proc, he_noise⟩ := ceSystem_valid hnu
  have hT0 : 0 < T := canonicalWindow_pos zero_lt_one zero_lt_one hnu.le
  have hT_iter : T ≤ (1 - (0 : ℝ)) ^ 2 / (20 * 1 * (1 + 2 * nu)) :=
    descentWindow_le_iterateWindow zero_lt_one ⟨le_rfl, zero_lt_one⟩ hnu.le
      (canonicalWindow_mem_descentIoc zero_lt_one zero_lt_one hnu.le).2
  have hgrad0 : gradient ceFun 0 = 0 := gradient_ceFun 0
  refine ⟨ℕ × Bool × Bool, inferInstance, ceFilt nu, ceSpaceMeasure, isProbabilityMeasure_ceSpace,
    ceFun, ceAlpha nu, ceX nu, ceNoise nu, hf, hkl, hαβ, hx_proc, he_noise, hT0, hT_iter, ?_⟩
  rintro ⟨K_T, _, hK⟩
  let ω₀ : ℕ × Bool × Bool := (K_T, true, true)
  obtain ⟨hmeas_ne, _, hxm0, hz0, hs0, _, _, hdiam⟩ := ceWitness_point_bounds hnu K_T
  rw [ae_iff] at hK
  have hnot : ω₀ ∉ {ω : ℕ × Bool × Bool | ∀ k ≥ K_T,
      windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) k ^ 2 ≤
        (3 / 2 : ℝ) *
            ‖auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k) -
              ceX nu (windowIndex (ceAlpha nu) T k) ω‖ ^ 2 +
          (15 / (1 - (0 : ℝ)) ^ 2) *
            (T ^ 2 *
                ‖gradient ceFun (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k))‖ ^ 2 +
              aggError (ceAlpha nu) T (ceNoise nu) k ω ^ 2)} := by
    intro hmem
    have hpt := hmem (K_T + 3) (by omega)
    rw [hxm0, hz0, hs0, hgrad0] at hpt
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hpt
    nlinarith [sq_pos_of_pos hdiam]
  have hsub : {ω₀} ⊆ {ω : ℕ × Bool × Bool | ∀ k ≥ K_T,
      windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) k ^ 2 ≤
        (3 / 2 : ℝ) *
            ‖auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k) -
              ceX nu (windowIndex (ceAlpha nu) T k) ω‖ ^ 2 +
          (15 / (1 - (0 : ℝ)) ^ 2) *
            (T ^ 2 *
                ‖gradient ceFun (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k))‖ ^ 2 +
              aggError (ceAlpha nu) T (ceNoise nu) k ω ^ 2)}ᶜ :=
    Set.singleton_subset_iff.mpr hnot
  exact hmeas_ne (measure_mono_null hsub hK)

/-- **Refutation of literal `lem:approx-desent` for `λ = 0, ν > 0` (`sgdm.tex`, lines
655–662)**: on the same process, no threshold `K_T ≥ 1` makes the literal approximate descent
inequality at `(x^{γ_k}, z^{γ_k})` hold almost surely for `k ≥ K_T`. -/
theorem refute_literal_approx_descent {nu : ℝ} (hnu : 0 < nu) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_hP : IsProbabilityMeasure P) (f : ℝ → ℝ) (α : ℕ → ℝ) (x e : ℕ → Ω → ℝ),
      IsSmoothLowerBounded 1 0 f ∧ HasLojasiewiczOnCrit f ∧
      IsAdmissibleStepSize α (fun _ ↦ 1) ∧
      IsSGDMProcess ℱ f 0 nu α x e ∧ IsSGDMNoise e ℱ P 1 ∧
      0 < canonicalWindow 1 0 nu ∧
      canonicalWindow 1 0 nu ≤ (1 - (0 : ℝ)) ^ 3 / (50 * 1 * (1 + 2 * nu) ^ 2) ∧
      ¬ ∃ K_T ≥ 1, ∀ᵐ ω ∂P, ∀ k ≥ K_T,
        let T := canonicalWindow 1 0 nu
        merit f 1 0 (x (windowIndex α T (k + 1)) ω)
            (auxZ 0 (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
          (1 / 12 : ℝ) * windowDiam α T 0 (fun j ↦ x j ω) k ^ 2 +
          (T / (100 * (1 - (0 : ℝ)))) *
            ‖meritGrad f 1 0 (x (windowIndex α T k) ω)
              (auxZ 0 (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
        merit f 1 0 (x (windowIndex α T k) ω) (auxZ 0 (fun j ↦ x j ω) (windowIndex α T k)) +
          (8 / ((1 - (0 : ℝ)) * T)) * aggError α T e k ω ^ 2 := by
  let T := canonicalWindow 1 0 nu
  obtain ⟨hf, hkl, hαβ, hx_proc, he_noise⟩ := ceSystem_valid hnu
  have hT0 : 0 < T := canonicalWindow_pos zero_lt_one zero_lt_one hnu.le
  have hT_desc : T ≤ (1 - (0 : ℝ)) ^ 3 / (50 * 1 * (1 + 2 * nu) ^ 2) :=
    (canonicalWindow_mem_descentIoc zero_lt_one zero_lt_one hnu.le).2
  have hmer_nn : ∀ a b : ℝ, 0 ≤ merit ceFun 1 0 a b := fun a b ↦
    merit_ge_of_lowerBounded zero_lt_one zero_lt_one (fun y ↦ by dsimp [ceFun]; positivity) a b
  refine ⟨ℕ × Bool × Bool, inferInstance, ceFilt nu, ceSpaceMeasure, isProbabilityMeasure_ceSpace,
    ceFun, ceAlpha nu, ceX nu, ceNoise nu, hf, hkl, hαβ, hx_proc, he_noise, hT0, hT_desc, ?_⟩
  rintro ⟨K_T, _, hK⟩
  let ω₀ : ℕ × Bool × Bool := (K_T, true, true)
  obtain ⟨hmeas_ne, _, hxm0, hz0, hs0, _, _, hdiam⟩ := ceWitness_point_bounds hnu K_T
  rw [ae_iff] at hK
  have hnot : ω₀ ∉ {ω : ℕ × Bool × Bool | ∀ k ≥ K_T,
      merit ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T (k + 1)) ω)
          (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T (k + 1))) +
        (1 / 12 : ℝ) * windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) k ^ 2 +
        (T / (100 * (1 - (0 : ℝ)))) *
          ‖meritGrad ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T k) ω)
            (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k))‖ ^ 2 ≤
      merit ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T k) ω)
          (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k)) +
        (8 / ((1 - (0 : ℝ)) * T)) * aggError (ceAlpha nu) T (ceNoise nu) k ω ^ 2} := by
    intro hmem
    have hpt := hmem (K_T + 3) (by omega)
    rw [hxm0, hz0, hs0] at hpt
    have hmg_nn : 0 ≤ (T / (100 * (1 - (0 : ℝ)))) * ‖meritGrad ceFun 1 0 0 0‖ ^ 2 := by
      positivity
    have hmn : 0 ≤ merit ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T (K_T + 3 + 1)) ω₀)
        (auxZ 0 (fun j ↦ ceX nu j ω₀) (windowIndex (ceAlpha nu) T (K_T + 3 + 1))) := hmer_nn _ _
    have hm0 : merit ceFun 1 0 0 0 = 0 := by simp [merit_diag, ceFun]
    rw [hm0] at hpt
    nlinarith [sq_pos_of_pos hdiam]
  have hsub : {ω₀} ⊆ {ω : ℕ × Bool × Bool | ∀ k ≥ K_T,
      merit ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T (k + 1)) ω)
          (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T (k + 1))) +
        (1 / 12 : ℝ) * windowDiam (ceAlpha nu) T 0 (fun j ↦ ceX nu j ω) k ^ 2 +
        (T / (100 * (1 - (0 : ℝ)))) *
          ‖meritGrad ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T k) ω)
            (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k))‖ ^ 2 ≤
      merit ceFun 1 0 (ceX nu (windowIndex (ceAlpha nu) T k) ω)
          (auxZ 0 (fun j ↦ ceX nu j ω) (windowIndex (ceAlpha nu) T k)) +
        (8 / ((1 - (0 : ℝ)) * T)) * aggError (ceAlpha nu) T (ceNoise nu) k ω ^ 2}ᶜ :=
    Set.singleton_subset_iff.mpr hnot
  exact hmeas_ne (measure_mono_null hsub hK)

/-- **Refutation of literal `lem:kl-ineq` for `λ = 0, ν > 0` (`sgdm.tex`, lines 767–772)**:
for every `ν > 0`, and for every choice of neighborhood `U ∈ 𝓝 0`, level threshold `η > 0`,
constant `C > 0`, exponent `θ ∈ [1/2, 1)`, and `ϑ ∈ [θ, 1)`, no threshold `K_T ≥ 1` makes the
literal trajectory KL inequality at `(x^{γ_k}, z^{γ_k})` hold on `errorEvent`. -/
theorem refute_literal_kl_ineq {nu : ℝ} (hnu : 0 < nu) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_hP : IsProbabilityMeasure P) (f : ℝ → ℝ) (α : ℕ → ℝ) (x e : ℕ → Ω → ℝ),
      IsSmoothLowerBounded 1 0 f ∧ HasLojasiewiczOnCrit f ∧
      IsAdmissibleStepSize α (fun _ ↦ 1) ∧
      IsSGDMProcess ℱ f 0 nu α x e ∧ IsSGDMNoise e ℱ P 1 ∧
      (0 : ℝ) ∈ critSet f ∧ HasSmoothLojasiewiczAt f 0 (1 / 2) ∧
      ∀ (U : Set ℝ), U ∈ 𝓝 (0 : ℝ) → ∀ η > (0 : ℝ), ∀ C > (0 : ℝ),
        ∀ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ ϑ ∈ Set.Ico θ 1,
          ¬ ∃ K_T ≥ 1,
            let T := canonicalWindow 1 0 nu
            ∀ (ω : Ω), ω ∈ errorEvent α (fun _ ↦ 1) T e →
              ∀ k ≥ K_T,
                let ak := x (windowIndex α T k) ω
                let bk := auxZ 0 (fun j ↦ x j ω) (windowIndex α T k)
                let ak1 := x (windowIndex α T (k + 1)) ω
                let bk1 := auxZ 0 (fun j ↦ x j ω) (windowIndex α T (k + 1))
                ak ∈ U ∩ {y : ℝ | |f y - f 0| < η} →
                bk ∈ U ∩ {y : ℝ | |f y - f 0| < η} →
                C * |merit f 1 0 ak bk - f 0| ^ θ ≤ ‖meritGrad f 1 0 ak bk‖ →
                |merit f 1 0 ak bk - f 0| < 1 →
                f 0 ≤ merit f 1 0 ak bk + tailError 0 T α e k ω →
                f 0 ≤ merit f 1 0 ak1 bk1 + tailError 0 T α e (k + 1) ω →
                let Ψk := klPotential f 1 0 C ϑ (f 0) ak bk (tailError 0 T α e k ω)
                let Ψk1 := klPotential f 1 0 C ϑ (f 0) ak1 bk1 (tailError 0 T α e (k + 1) ω)
                windowDiam α T 0 (fun j ↦ x j ω) k ≤
                  (150 * (1 + 2 * nu) / (1 - (0 : ℝ)) ^ 3) * (Ψk - Ψk1) +
                    3 * (1 + 2 * nu) * C * T * tailError 0 T α e k ω ^ ϑ := by
  let T := canonicalWindow 1 0 nu
  obtain ⟨hf, hkl, hαβ, hx_proc, he_noise⟩ := ceSystem_valid hnu
  have h0_crit : (0 : ℝ) ∈ critSet ceFun := by
    rw [mem_critSet_iff, gradient_ceFun]
  have h0_kl : HasSmoothLojasiewiczAt ceFun 0 (1 / 2) := by
    rw [hasSmoothLojasiewiczAt_iff]
    refine ⟨⟨le_rfl, by norm_num⟩, Set.univ, Filter.univ_mem, 1, zero_lt_one, 1, zero_lt_one,
      fun y _ _ _ ↦ ?_⟩
    rw [gradient_ceFun y, one_mul, show ceFun 0 = 0 by simp [ceFun], sub_zero,
      abs_of_nonneg (by dsimp [ceFun]; positivity), ← Real.sqrt_eq_rpow, Real.norm_eq_abs]
    have hle : y ^ 2 / 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq_eq_abs y)
  refine ⟨ℕ × Bool × Bool, inferInstance, ceFilt nu, ceSpaceMeasure, isProbabilityMeasure_ceSpace,
    ceFun, ceAlpha nu, ceX nu, ceNoise nu, hf, hkl, hαβ, hx_proc, he_noise, h0_crit, h0_kl, ?_⟩
  intro U hU η hη C hC θ hθ ϑ hϑ ⟨K_T, _, hK⟩
  let ω₀ : ℕ × Bool × Bool := (K_T, true, true)
  obtain ⟨_, herr_mem, hxm0, hz0, _, huk0, huk1, hdiam⟩ := ceWitness_point_bounds hnu K_T
  have hf0 : ceFun 0 = 0 := by simp [ceFun]
  have h0_in_V : (0 : ℝ) ∈ U ∩ {y : ℝ | |ceFun y - ceFun 0| < η} :=
    ⟨mem_of_mem_nhds hU, by simp [ceFun, hη]⟩
  have hm0 : merit ceFun 1 0 0 0 = 0 := by simp [merit_diag, ceFun]
  have hmer_nn : ∀ a b : ℝ, 0 ≤ merit ceFun 1 0 a b := fun a b ↦
    merit_ge_of_lowerBounded zero_lt_one zero_lt_one (fun y ↦ by dsimp [ceFun]; positivity) a b
  have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
  have hϑ_ne : ϑ ≠ 0 := by linarith [hθ.1, hϑ.1]
  have h1ϑ_ne : 1 - ϑ ≠ 0 := sub_ne_zero.mpr hϑ.2.ne'
  have hkl0 : C * |merit ceFun 1 0 0 0 - ceFun 0| ^ θ ≤ ‖meritGrad ceFun 1 0 0 0‖ := by
    rw [hm0, hf0, sub_self, abs_zero, Real.zero_rpow hθ_ne, mul_zero]
    exact norm_nonneg _
  have hΨ_bound := hK ω₀ herr_mem (K_T + 3) (by omega)
    (by rw [hxm0]; exact h0_in_V) (by rw [hz0]; exact h0_in_V)
    (by rw [hxm0, hz0]; exact hkl0)
    (by rw [hxm0, hz0, hm0, hf0, sub_self, abs_zero]; exact zero_lt_one)
    (by rw [hxm0, hz0, hm0, hf0, huk0, add_zero])
    (by rw [hf0, huk1, add_zero]; exact hmer_nn _ _)
  have hΨ0 : klPotential ceFun 1 0 C ϑ (ceFun 0) 0 0 0 = 0 := by
    rw [klPotential_def, hm0, hf0, sub_self, add_zero, Real.zero_rpow h1ϑ_ne, mul_zero]
  rw [hxm0, hz0, huk0, huk1, hΨ0] at hΨ_bound
  have hΨ1_nn : 0 ≤ klPotential ceFun 1 0 C ϑ (ceFun 0)
      (ceX nu (windowIndex (ceAlpha nu) T (K_T + 3 + 1)) ω₀)
      (auxZ 0 (fun j ↦ ceX nu j ω₀) (windowIndex (ceAlpha nu) T (K_T + 3 + 1))) 0 :=
    klPotential_nonneg hC hϑ.2 (by rw [add_zero, hf0, sub_zero]; exact hmer_nn _ _)
  have hright_nonpos : (150 * (1 + 2 * nu) / (1 - (0 : ℝ)) ^ 3) * (0 -
      klPotential ceFun 1 0 C ϑ (ceFun 0)
        (ceX nu (windowIndex (ceAlpha nu) T (K_T + 3 + 1)) ω₀)
        (auxZ 0 (fun j ↦ ceX nu j ω₀) (windowIndex (ceAlpha nu) T (K_T + 3 + 1))) 0) +
      3 * (1 + 2 * nu) * C * T * (0 : ℝ) ^ ϑ ≤ 0 := by
    rw [Real.zero_rpow hϑ_ne, mul_zero, add_zero]
    have hc : 0 ≤ 150 * (1 + 2 * nu) / (1 - (0 : ℝ)) ^ 3 := by positivity
    nlinarith [hΨ1_nn]
  linarith

end LambdaZeroCounterexamples

end Papers.arxiv_2405_16954
