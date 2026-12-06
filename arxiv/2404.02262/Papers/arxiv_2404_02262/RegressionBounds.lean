module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.Concentration
public import Papers.arxiv_2404_02262.RegressionModel

/-!
# Local Ball Expectations, Second Moments, and Uniform Ball Convergence (`arXiv:2404.02262v1`)

This module establishes the local $k$-nearest neighbour ($k$-NN) theoretical radius, regularity
good sets, exact expectations, centered second-moment bounds, and uniform Cesàro ball-count
convergence (Equations (2.3)–(2.4)) from Section 2 of Ghurumuruhan Ganesan, *Classification and
Regression Error Bounds for Inhomogenous Data With Applications to Wireless Networks*
(`arXiv:2404.02262v1`).

## Main declarations

- `knnTheoreticalRadius`, `regGoodSet`, `regJointGoodSet`, `knnExpectedBallCount`,
  `knnExpectedBallObsSum`: theoretical local $k$-NN radius, regularity good sets, and expected
  local ball counts and observation sums.
- `integral_knnBallCount_regTrainMeasure`, `integral_knnBallObsSum_regTrainMeasure`,
  `integral_sq_knnBallCount_sub_expected_le`, `integral_sq_knnBallObsSum_sub_expected_le`:
  expectations and centered second-moment bounds under `regTrainMeasure`.
- `tendsto_knnTheoreticalRadius_upper_zero`,
  `tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral`,
  `tendstoUniformlyOn_knnExpectedBallCount_div_sub_one`: vanishing radius upper bound and uniform
  Cesàro ball-count convergence on good sets.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`):
  - Section 2, local radius and good sets: `knnTheoreticalRadius`, `regGoodSet`,
    `regJointGoodSet`, `knnExpectedBallCount`, `knnExpectedBallObsSum`.
  - Eq. (2.3): `tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral`.
  - Eq. (2.4): `tendstoUniformlyOn_knnExpectedBallCount_div_sub_one`.

## Formalization notes

- Eq. (2.3) omits the ball-volume normalization factor
  `(unitBallVolume d * r ^ d)⁻¹` before `∫_{B_r(x)} f(y) dy`; restored in
  `tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral`.
- See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Theoretical $k$-NN radius, good sets, and local ball moments -/

section BallExpectationAndVariance

/-- The theoretical local $k$-NN ball radius
`r(n, x) = (k / (unitBallVolume d * n * fLim x)) ^ (1 / d)`. -/
@[nolint defsWithUnderscore]
noncomputable def knnTheoreticalRadius {d : ℕ} (k n : ℕ) (fLim : Euc d → ℝ) (x : Euc d) : ℝ :=
  ((k : ℝ) / (unitBallVolume d * (n : ℝ) * fLim x)) ^ (1 / (d : ℝ))

/-- Function-level definitional expansion of `knnTheoreticalRadius`. -/
theorem knnTheoreticalRadius_def {d : ℕ} (k n : ℕ) (fLim : Euc d → ℝ) :
    knnTheoreticalRadius k n fLim =
      fun x ↦ ((k : ℝ) / (unitBallVolume d * (n : ℝ) * fLim x)) ^ (1 / (d : ℝ)) := by rfl

/-- Pointwise evaluation of `knnTheoreticalRadius k n fLim x`. -/
@[simp, grind =] theorem knnTheoreticalRadius_apply {d : ℕ} (k n : ℕ) (fLim : Euc d → ℝ)
    (x : Euc d) : knnTheoreticalRadius k n fLim x =
      ((k : ℝ) / (unitBallVolume d * (n : ℝ) * fLim x)) ^ (1 / (d : ℝ)) := by rfl

/-- Strict positivity of `knnTheoreticalRadius k n fLim x` in dimension `d > 0` when `0 < k`,
`0 < n`, `0 < fLim x`. -/
theorem knnTheoreticalRadius_pos {d : ℕ} (hd : 0 < d) {k n : ℕ} {fLim : Euc d → ℝ} {x : Euc d}
    (hk : 0 < k) (hn : 0 < n) (hx : 0 < fLim x) :
    0 < knnTheoreticalRadius k n fLim x := by
  have _ := hd
  rw [knnTheoreticalRadius_apply]; have hπ := unitBallVolume_pos d
  exact Real.rpow_pos_of_pos (by positivity) _

/-- In dimension `d > 0`, when `0 < n` and `0 < fLim x`, the rescaled ball volume satisfies
`n * fLim x * (unitBallVolume d * (knnTheoreticalRadius k n fLim x) ^ d) = k`. -/
theorem mul_unitBallVolume_knnTheoreticalRadius_pow {d : ℕ} (hd : 0 < d) (k : ℕ) {n : ℕ}
    (hn : 0 < n) {fLim : Euc d → ℝ} {x : Euc d} (hx : 0 < fLim x) :
    (n : ℝ) * fLim x * (unitBallVolume d * (knnTheoreticalRadius k n fLim x) ^ d) = (k : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hπ := unitBallVolume_pos d
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [knnTheoreticalRadius_apply, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hd_ne, Real.rpow_one]
  field_simp [hπ.ne', hn', hx.ne']

/-- Upper bound on `knnTheoreticalRadius k n fLim x` on `{x | c₁ ≤ fLim x}` with `0 < d`,
`0 < n`, and `0 < c₁`. -/
theorem knnTheoreticalRadius_le_of_le {d : ℕ} (hd : 0 < d) (k : ℕ) {n : ℕ} (hn : 0 < n)
    {fLim : Euc d → ℝ} {x : Euc d} {c₁ : ℝ} (hc₁ : 0 < c₁) (hx : c₁ ≤ fLim x) :
    knnTheoreticalRadius k n fLim x ≤
      ((k : ℝ) / (unitBallVolume d * (n : ℝ) * c₁)) ^ (1 / (d : ℝ)) := by
  have _ := hd
  rw [knnTheoreticalRadius_apply]
  have hπ := unitBallVolume_pos d
  have hd_nn : 0 ≤ 1 / (d : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfx_nn : 0 ≤ fLim x := hc₁.le.trans hx
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
      (mul_le_mul_of_nonneg_left hx (by positivity))) hd_nn

/-- The density regularity good set `{x | ζ < fLim x ∧ fLim x < ζ⁻¹}`. -/
@[nolint defsWithUnderscore]
def regGoodSet {d : ℕ} (fLim : Euc d → ℝ) (ζ : ℝ) : Set (Euc d) :=
  {x | ζ < fLim x ∧ fLim x < ζ⁻¹}

/-- Definitional expansion of `regGoodSet`. -/
theorem regGoodSet_def {d : ℕ} (fLim : Euc d → ℝ) (ζ : ℝ) :
    regGoodSet fLim ζ = {x | ζ < fLim x ∧ fLim x < ζ⁻¹} := by rfl

/-- Membership characterization for `regGoodSet fLim ζ`. -/
theorem mem_regGoodSet_iff {d : ℕ} {fLim : Euc d → ℝ} {ζ : ℝ} {x : Euc d} :
    x ∈ regGoodSet fLim ζ ↔ ζ < fLim x ∧ fLim x < ζ⁻¹ := Iff.rfl

/-- The joint density-regression good set `{x | ζ < fLim x < ζ⁻¹} ∩ {x | ζ < h x < ζ⁻¹}`. -/
@[nolint defsWithUnderscore]
def regJointGoodSet {d : ℕ} (fLim h : Euc d → ℝ) (ζ : ℝ) : Set (Euc d) :=
  {x | ζ < fLim x ∧ fLim x < ζ⁻¹} ∩ {x | ζ < h x ∧ h x < ζ⁻¹}

/-- Definitional expansion of `regJointGoodSet`. -/
theorem regJointGoodSet_def {d : ℕ} (fLim h : Euc d → ℝ) (ζ : ℝ) :
    regJointGoodSet fLim h ζ =
      {x | ζ < fLim x ∧ fLim x < ζ⁻¹} ∩ {x | ζ < h x ∧ h x < ζ⁻¹} := by rfl

/-- Membership characterization for `regJointGoodSet fLim h ζ`. -/
theorem mem_regJointGoodSet_iff {d : ℕ} {fLim h : Euc d → ℝ} {ζ : ℝ}
    {x : Euc d} : x ∈ regJointGoodSet fLim h ζ ↔
      (ζ < fLim x ∧ fLim x < ζ⁻¹) ∧ (ζ < h x ∧ h x < ζ⁻¹) := Iff.rfl

/-- The expected number of training covariates `𝔼[N_X(x)] = ∑_{i < n} ∫_{B_r(x)} f_i(y) dy`. -/
@[nolint defsWithUnderscore]
noncomputable def knnExpectedBallCount {d : ℕ} (f : ℕ → Euc d → ℝ) (n : ℕ) (r : ℝ)
    (x : Euc d) : ℝ :=
  ∑ i ∈ Finset.range n, ∫ y in closedBall x r, f i y

/-- Function-level definitional expansion of `knnExpectedBallCount`. -/
theorem knnExpectedBallCount_def {d : ℕ} (f : ℕ → Euc d → ℝ) (n : ℕ) (r : ℝ) :
    knnExpectedBallCount f n r = fun x ↦ ∑ i ∈ Finset.range n, ∫ y in closedBall x r, f i y := by
  rfl

/-- Pointwise evaluation of `knnExpectedBallCount f n r x`. -/
@[simp, grind =] theorem knnExpectedBallCount_apply {d : ℕ} (f : ℕ → Euc d → ℝ) (n : ℕ) (r : ℝ)
    (x : Euc d) :
    knnExpectedBallCount f n r x = ∑ i ∈ Finset.range n, ∫ y in closedBall x r, f i y := by rfl

/-- Identity expressing `knnExpectedBallCount f n r x` via `inhomCesaroMean` for `n ≠ 0`. -/
theorem knnExpectedBallCount_eq_mul_setIntegral_inhomCesaroMean {d : ℕ} {f : ℕ → Euc d → ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) {n : ℕ} (hn : n ≠ 0) (r : ℝ) (x : Euc d) :
    knnExpectedBallCount f n r x =
      (n : ℝ) * ∫ y in closedBall x r, inhomCesaroMean (fun i ↦ f i y) n := by
  simp only [knnExpectedBallCount_apply, inhomCesaroMean_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hf i).integrable.integrableOn,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]

/-- The expected local response sum `𝔼[Z_{est}(x)] = ∑_{i < n} ∫_{B_r(x)} h(y) f_i(y) dy`. -/
@[nolint defsWithUnderscore]
noncomputable def knnExpectedBallObsSum {d : ℕ} (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ)
    (n : ℕ) (r : ℝ) (x : Euc d) : ℝ :=
  ∑ i ∈ Finset.range n, ∫ y in closedBall x r, h y * f i y

/-- Function-level definitional expansion of `knnExpectedBallObsSum`. -/
theorem knnExpectedBallObsSum_def {d : ℕ} (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ) (n : ℕ) (r : ℝ) :
    knnExpectedBallObsSum f h n r =
      fun x ↦ ∑ i ∈ Finset.range n, ∫ y in closedBall x r, h y * f i y := by rfl

/-- Pointwise evaluation of `knnExpectedBallObsSum f h n r x`. -/
@[simp, grind =] theorem knnExpectedBallObsSum_apply {d : ℕ} (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ)
    (n : ℕ) (r : ℝ) (x : Euc d) :
    knnExpectedBallObsSum f h n r x =
      ∑ i ∈ Finset.range n, ∫ y in closedBall x r, h y * f i y := by rfl

private lemma measurable_ballIndicator_fst {d : ℕ} (r : ℝ) (x : Euc d) :
    Measurable (fun p : Euc d × ℝ ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1) :=
  (measurable_const.indicator measurableSet_closedBall).comp measurable_fst

private lemma measurable_ballIndicator_snd {d : ℕ} (r : ℝ) (x : Euc d) :
    Measurable (fun p : Euc d × ℝ ↦ (closedBall x r).indicator (fun _ ↦ p.2) p.1) := by
  have heq : (fun p : Euc d × ℝ ↦ (closedBall x r).indicator (fun _ ↦ p.2) p.1) =
      fun p ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2 := by
    ext p; by_cases hp : p.1 ∈ closedBall x r <;> simp [hp]
  rw [heq]; exact (measurable_ballIndicator_fst r x).mul measurable_snd

private lemma ballIndicator_fst_mem_Icc {d : ℕ} (r : ℝ) (x : Euc d) (p : Euc d × ℝ) :
    (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1 ∈ Icc (0 : ℝ) 1 := by
  by_cases hp : p.1 ∈ closedBall x r <;> simp [hp]

/-- Under `regStepLaw f h ν`, the expectation of `(closedBall x r).indicator 1 p.1` equals
`∫ y in closedBall x r, f y`. -/
theorem integral_ballIndicator_fst_regStepLaw {d : ℕ} {f h : Euc d → ℝ} {ν : Measure ℝ}
    (hf : IsProbDensityOn volume f) (hh : Measurable h) [IsProbabilityMeasure ν]
    (r : ℝ) (x : Euc d) :
    ∫ p, (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1 ∂(regStepLaw f h ν) =
      ∫ y in closedBall x r, f y := by
  have : IsProbabilityMeasure (regCovariateMeasure f) :=
    isProbabilityMeasure_regCovariateMeasure hf
  rw [regStepLaw_def, integral_map (measurable_regObsPair hh).aemeasurable
    (measurable_ballIndicator_fst r x).aestronglyMeasurable]
  simp only [regObsPair_apply]
  have hind_mul : (fun y ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) y * f y) =
      (closedBall x r).indicator f := by
    ext y; by_cases hy : y ∈ closedBall x r <;> simp [hy]
  rw [integral_fun_fst (fun z ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) z),
    probReal_univ, one_smul, integral_regCovariateMeasure hf, hind_mul,
    integral_indicator measurableSet_closedBall]

/-- Under `regStepLaw f h ν`, when `|h y| ≤ M` and `IsBoundedZeroMeanNoise ν C σSq` holds,
`|p.2| ≤ M + C` almost everywhere. -/
theorem ae_abs_snd_le_regStepLaw {d : ℕ} {f h : Euc d → ℝ} {ν : Measure ℝ} {M C σSq : ℝ}
    (hf : IsProbDensityOn volume f) (hh : Measurable h) (hM : ∀ y, |h y| ≤ M)
    (hν : IsBoundedZeroMeanNoise ν C σSq) :
    ∀ᵐ p ∂(regStepLaw f h ν), |p.2| ≤ M + C := by
  have : IsProbabilityMeasure (regCovariateMeasure f) :=
    isProbabilityMeasure_regCovariateMeasure hf
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hclosed : MeasurableSet {p : Euc d × ℝ | |p.2| ≤ M + C} :=
    (isClosed_le continuous_snd.abs continuous_const).measurableSet
  rw [regStepLaw_def, ae_map_iff (measurable_regObsPair hh).aemeasurable hclosed]
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hν.ae_abs_le]
    with z hz
  simp only [regObsPair_apply]; exact (abs_add_le _ _).trans (add_le_add (hM z.1) hz)

/-- Under `regTrainMeasure f h ν n`, when `|h y| ≤ M` and each `ν i` satisfies
`IsBoundedZeroMeanNoise (ν i) C σSq`, every response satisfies `|(smp i).2| ≤ M + C` a.e. -/
theorem ae_forall_abs_snd_le_regTrainMeasure {d : ℕ} {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ}
    {ν : ℕ → Measure ℝ} {M C σSq : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (n : ℕ) : ∀ᵐ smp ∂(regTrainMeasure f h ν n), ∀ i : Fin n, |(smp i).2| ≤ M + C := by
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have : IsProbabilityMeasure (ν j) := (hν j).isProbabilityMeasure
    exact isProbabilityMeasure_regStepLaw (hf j) hh
  rw [eventually_all]; intro i; rw [regTrainMeasure_def]
  exact (measurePreserving_eval (fun j : Fin n ↦ regStepLaw (f j) h (ν j))
    i).quasiMeasurePreserving.ae (ae_abs_snd_le_regStepLaw (hf i) hh hM (hν i))

/-- **Expectation of `knnBallCount` under `regTrainMeasure`**. -/
theorem integral_knnBallCount_regTrainMeasure {d : ℕ} {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ}
    {ν : ℕ → Measure ℝ} (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (n : ℕ) (r : ℝ) (x : Euc d) :
    ∫ smp, (knnBallCount r (fun j ↦ (smp j).1) x : ℝ) ∂(regTrainMeasure f h ν n) =
      knnExpectedBallCount f n r x := by
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have : IsProbabilityMeasure (ν j) := hν j; exact isProbabilityMeasure_regStepLaw (hf j) hh
  let φ : Euc d × ℝ → ℝ := fun p ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1
  have hcast : (fun smp : Fin n → Euc d × ℝ ↦ (knnBallCount r (fun j ↦ (smp j).1) x : ℝ)) =
      fun smp ↦ ∑ i : Fin n, φ (smp i) := by
    ext smp; exact knnBallCount_cast_eq_sum_indicator r (fun j ↦ (smp j).1) x
  rw [hcast, regTrainMeasure_def]
  have hint : ∀ i : Fin n, Integrable φ (regStepLaw (f i) h (ν i)) := fun i ↦
    (memLp_of_bounded (ae_of_all _ (ballIndicator_fst_mem_Icc r x))
      (measurable_ballIndicator_fst r x).aestronglyMeasurable 2).integrable one_le_two
  rw [integral_finsetSum _ fun i _ ↦ integrable_comp_eval (hint i)]
  have hsum : (∑ i : Fin n, ∫ smp : Fin n → Euc d × ℝ, φ (smp i)
      ∂(Measure.pi fun j : Fin n ↦ regStepLaw (f j) h (ν j))) =
      ∑ i : Fin n, ∫ y in closedBall x r, f i y := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : IsProbabilityMeasure (ν i) := hν i
    rw [integral_comp_eval (measurable_ballIndicator_fst r x).aestronglyMeasurable,
      integral_ballIndicator_fst_regStepLaw (hf i) hh r x]
  rw [hsum, knnExpectedBallCount_apply,
    Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in closedBall x r, f i y)]

/-- **Expectation of `knnBallObsSum` under `regTrainMeasure`**. -/
theorem integral_knnBallObsSum_regTrainMeasure {d : ℕ} {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ}
    {ν : ℕ → Measure ℝ} {M C σSq : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (n : ℕ) (r : ℝ) (x : Euc d) : ∫ smp, knnBallObsSum r smp x ∂(regTrainMeasure f h ν n) =
      knnExpectedBallObsSum f h n r x := by
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have : IsProbabilityMeasure (ν j) := (hν j).isProbabilityMeasure
    exact isProbabilityMeasure_regStepLaw (hf j) hh
  let ψ : Euc d × ℝ → ℝ := fun p ↦ (closedBall x r).indicator (fun _ ↦ p.2) p.1
  have hcast : (fun smp : Fin n → Euc d × ℝ ↦ knnBallObsSum r smp x) =
      fun smp ↦ ∑ i : Fin n, ψ (smp i) := by ext smp; exact knnBallObsSum_eq_sum_indicator r smp x
  rw [hcast, regTrainMeasure_def]
  have hint : ∀ i : Fin n, Integrable ψ (regStepLaw (f i) h (ν i)) := fun i ↦ by
    refine Integrable.of_bound (measurable_ballIndicator_snd r x).aestronglyMeasurable (M + C) ?_
    filter_upwards [ae_abs_snd_le_regStepLaw (hf i) hh hM (hν i)] with p hp
    have hMC : 0 ≤ M + C := (abs_nonneg p.2).trans hp
    dsimp [ψ]; by_cases hball : p.1 ∈ closedBall x r <;> simp [hball, hp, hMC]
  rw [integral_finsetSum _ fun i _ ↦ integrable_comp_eval (hint i)]
  have hsum : (∑ i : Fin n, ∫ smp : Fin n → Euc d × ℝ, ψ (smp i)
      ∂(Measure.pi fun j : Fin n ↦ regStepLaw (f j) h (ν j))) =
      ∑ i : Fin n, ∫ y in closedBall x r, h y * f i y := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_comp_eval (measurable_ballIndicator_snd r x).aestronglyMeasurable]
    have : IsProbabilityMeasure (regCovariateMeasure (f i)) :=
      isProbabilityMeasure_regCovariateMeasure (hf i)
    have : IsProbabilityMeasure (ν i) := (hν i).isProbabilityMeasure
    rw [regStepLaw_def, integral_map (measurable_regObsPair hh).aemeasurable
      (measurable_ballIndicator_snd r x).aestronglyMeasurable]
    have hdecomp : (fun z : Euc d × ℝ ↦ ψ (regObsPair h z)) =
        fun z ↦ (closedBall x r).indicator h z.1 +
          (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) z.1 * z.2 := by
      ext z; dsimp [ψ]; by_cases hz : z.1 ∈ closedBall x r <;> simp [hz]
    have hint_h : Integrable (fun y ↦ (closedBall x r).indicator h y)
        (regCovariateMeasure (f i)) := by
      refine Integrable.of_bound (hh.indicator measurableSet_closedBall).aestronglyMeasurable |M|
        (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ closedBall x r
      · simp only [hy, indicator_of_mem, Real.norm_eq_abs]; exact (hM y).trans (le_abs_self M)
      · simp [hy]
    have hint_1 : Integrable (fun y ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) y)
        (regCovariateMeasure (f i)) := by
      refine Integrable.of_bound
        (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ closedBall x r <;> simp [hy]
    have hind_mul : (fun y ↦ (closedBall x r).indicator h y * f i y) =
        (closedBall x r).indicator (fun y ↦ h y * f i y) := by
      ext y; by_cases hy : y ∈ closedBall x r <;> simp [hy]
    rw [hdecomp, integral_add (hint_h.comp_fst (ν i)) (hint_1.mul_prod (hν i).integrable_id),
      integral_fun_fst (fun y ↦ (closedBall x r).indicator h y),
      integral_prod_mul (fun y ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) y) (fun u : ℝ ↦ u),
      (hν i).integral_eq_zero, mul_zero, add_zero, probReal_univ, one_smul,
      integral_regCovariateMeasure (hf i), hind_mul, integral_indicator measurableSet_closedBall]
  rw [hsum, knnExpectedBallObsSum_apply,
    Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in closedBall x r, h y * f i y)]

/-- **Variance bound for `knnBallCount`**: under `regTrainMeasure`, the centered second moment of
`knnBallCount` is at most `knnExpectedBallCount f n r x`. -/
theorem integral_sq_knnBallCount_sub_expected_le {d : ℕ} {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ}
    {ν : ℕ → Measure ℝ} (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (n : ℕ) (r : ℝ) (x : Euc d) :
    ∫ smp, ((knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - knnExpectedBallCount f n r x) ^ 2
      ∂(regTrainMeasure f h ν n) ≤ knnExpectedBallCount f n r x := by
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have : IsProbabilityMeasure (ν j) := hν j; exact isProbabilityMeasure_regStepLaw (hf j) hh
  let W : Fin n → Euc d × ℝ → ℝ := fun _ p ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1
  have hW_lp : ∀ i : Fin n, MemLp (W i) 2 (regStepLaw (f i) h (ν i)) := fun i ↦
    memLp_of_bounded (ae_of_all _ (ballIndicator_fst_mem_Icc r x))
      (measurable_ballIndicator_fst r x).aestronglyMeasurable 2
  have hsum_eq : (fun smp : Fin n → Euc d × ℝ ↦
      (knnBallCount r (fun j ↦ (smp j).1) x : ℝ)) = ∑ i : Fin n, fun smp ↦ W i (smp i) := by
    ext smp; rw [knnBallCount_cast_eq_sum_indicator, Finset.sum_apply]
  have hsum_meas : AEMeasurable (fun smp : Fin n → Euc d × ℝ ↦
      (knnBallCount r (fun j ↦ (smp j).1) x : ℝ)) (regTrainMeasure f h ν n) := by
    rw [hsum_eq]
    exact Finset.aemeasurable_sum _ fun i _ ↦
      ((measurable_ballIndicator_fst r x).comp (continuous_apply i).measurable).aemeasurable
  have hvar_eq : ∫ smp, ((knnBallCount r (fun j ↦ (smp j).1) x : ℝ) -
      knnExpectedBallCount f n r x) ^ 2 ∂(regTrainMeasure f h ν n) =
      ∑ i : Fin n, Var[W i; regStepLaw (f i) h (ν i)] := by
    rw [← integral_knnBallCount_regTrainMeasure hf hh hν n r x, ← variance_eq_integral hsum_meas,
      hsum_eq, regTrainMeasure_def, variance_sum_pi hW_lp]
  rw [hvar_eq, knnExpectedBallCount_apply,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in closedBall x r, f i y)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have : IsProbabilityMeasure (ν i) := hν i
  rw [variance_eq_sub (hW_lp i)]
  have hsq : (W i ^ 2) = W i := by
    ext p; dsimp [W]; by_cases hp : p.1 ∈ closedBall x r <;> simp [hp]
  rw [hsq, integral_ballIndicator_fst_regStepLaw (hf i) hh r x]; exact sub_le_self _ (sq_nonneg _)

/-- **Variance bound for `knnBallObsSum`**: when `|h y| ≤ M` and each `ν i` has amplitude bound
`C`, the centered second moment of `knnBallObsSum` is at most
`(M + C) ^ 2 * knnExpectedBallCount f n r x`. -/
theorem integral_sq_knnBallObsSum_sub_expected_le {d : ℕ} {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ}
    {ν : ℕ → Measure ℝ} {M C σSq : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (n : ℕ) (r : ℝ) (x : Euc d) :
    ∫ smp, (knnBallObsSum r smp x - knnExpectedBallObsSum f h n r x) ^ 2
      ∂(regTrainMeasure f h ν n) ≤ (M + C) ^ 2 * knnExpectedBallCount f n r x := by
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have : IsProbabilityMeasure (ν j) := (hν j).isProbabilityMeasure
    exact isProbabilityMeasure_regStepLaw (hf j) hh
  have hMC : 0 ≤ M + C := add_nonneg ((abs_nonneg (h 0)).trans (hM 0)) (hν 0).bound_nonneg
  let W : Fin n → Euc d × ℝ → ℝ := fun _ p ↦ (closedBall x r).indicator (fun _ ↦ p.2) p.1
  have hW_Icc : ∀ i : Fin n, ∀ᵐ p ∂(regStepLaw (f i) h (ν i)),
      W i p ∈ Icc (-(M + C)) (M + C) := fun i ↦ by
    filter_upwards [ae_abs_snd_le_regStepLaw (hf i) hh hM (hν i)] with p hp
    dsimp [W]; by_cases hball : p.1 ∈ closedBall x r
    · simp only [hball, indicator_of_mem]; exact abs_le.mp hp
    · simp only [hball, indicator_of_notMem, not_false_eq_true, mem_Icc]; exact ⟨by linarith, hMC⟩
  have hW_lp : ∀ i : Fin n, MemLp (W i) 2 (regStepLaw (f i) h (ν i)) := fun i ↦
    memLp_of_bounded (hW_Icc i) (measurable_ballIndicator_snd r x).aestronglyMeasurable 2
  have hsum_eq : (fun smp : Fin n → Euc d × ℝ ↦ knnBallObsSum r smp x) =
      ∑ i : Fin n, fun smp ↦ W i (smp i) := by
    ext smp; rw [knnBallObsSum_eq_sum_indicator, Finset.sum_apply]
  have hsum_meas : AEMeasurable (fun smp : Fin n → Euc d × ℝ ↦ knnBallObsSum r smp x)
      (regTrainMeasure f h ν n) := by
    rw [hsum_eq]
    exact Finset.aemeasurable_sum _ fun i _ ↦
      ((measurable_ballIndicator_snd r x).comp (continuous_apply i).measurable).aemeasurable
  have hvar_eq : ∫ smp, (knnBallObsSum r smp x - knnExpectedBallObsSum f h n r x) ^ 2
      ∂(regTrainMeasure f h ν n) = ∑ i : Fin n, Var[W i; regStepLaw (f i) h (ν i)] := by
    rw [← integral_knnBallObsSum_regTrainMeasure hf hh hM hν n r x,
      ← variance_eq_integral hsum_meas, hsum_eq, regTrainMeasure_def, variance_sum_pi hW_lp]
  rw [hvar_eq, knnExpectedBallCount_apply,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in closedBall x r, f i y), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have : IsProbabilityMeasure (ν i) := (hν i).isProbabilityMeasure
  rw [variance_eq_sub (hW_lp i)]
  have hsq_le : ∫ p, (W i ^ 2) p ∂(regStepLaw (f i) h (ν i)) ≤
      (M + C) ^ 2 * ∫ y in closedBall x r, f i y := by
    rw [← integral_ballIndicator_fst_regStepLaw (hf i) (ν := ν i) hh r x, ← integral_const_mul]
    have hint_rhs : Integrable (fun p : Euc d × ℝ ↦
        (M + C) ^ 2 * (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1)
        (regStepLaw (f i) h (ν i)) :=
      ((memLp_of_bounded (ae_of_all _ (ballIndicator_fst_mem_Icc r x))
        (measurable_ballIndicator_fst r x).aestronglyMeasurable 2).integrable
          one_le_two).const_mul ((M + C) ^ 2)
    refine integral_mono_ae (hW_lp i).integrable_sq hint_rhs ?_
    filter_upwards [ae_abs_snd_le_regStepLaw (hf i) hh hM (hν i)] with p hp
    change (W i p) ^ 2 ≤ (M + C) ^ 2 * (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1
    dsimp [W]; by_cases hball : p.1 ∈ closedBall x r
    · simp only [hball, indicator_of_mem, mul_one, ← sq_abs p.2]
      exact pow_le_pow_left₀ (abs_nonneg p.2) hp 2
    · simp [hball]
  linarith [hsq_le, sq_nonneg (∫ p, W i p ∂(regStepLaw (f i) h (ν i)))]

end BallExpectationAndVariance

/-! ### 2. Uniform local ball convergence, Chernoff deviation, and $L^2$ error bounds -/

section UniformConvergenceAndMSEBounds

/-- Uniform vanishing of the upper radius bound on `{x | c₁ ≤ fLim x}` when `k n / n → 0` and
`0 < c₁`. -/
theorem tendsto_knnTheoreticalRadius_upper_zero {d : ℕ} (hd : 0 < d) {k : ℕ → ℕ}
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun n ↦ ((k n : ℝ) / (unitBallVolume d * (n : ℝ) * c₁)) ^ (1 / (d : ℝ)))
      atTop (𝓝 0) := by
  have _ := hc₁
  have hd_pos : 0 < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hbase : Tendsto (fun n ↦ (k n : ℝ) / (unitBallVolume d * (n : ℝ) * c₁)) atTop (𝓝 0) := by
    have hmul := hk_ratio.const_mul (unitBallVolume d * c₁)⁻¹
    rw [mul_zero] at hmul; exact hmul.congr fun n ↦ by ring
  have hrpow := (Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr hd_pos.le)).tendsto.comp
    hbase
  rwa [Real.zero_rpow hd_pos.ne'] at hrpow

/-- **Uniform convergence of normalized expected ball counts**: the rescaled expected local ball
count minus the ball-volume-averaged limiting density converges uniformly to `0` on `s`. -/
theorem tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral {d : ℕ}
    {f : ℕ → Euc d → ℝ} {fLim : Euc d → ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hfLim : IsProbDensityOn volume fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    {r : ℕ → Euc d → ℝ} {s : Set (Euc d)} (hr : ∀ n, ∀ x ∈ s, 0 < r n x) :
    TendstoUniformlyOn (fun n x ↦
      knnExpectedBallCount f n (r n x) x / ((n : ℝ) * (unitBallVolume d * (r n x) ^ d)) -
        (unitBallVolume d * (r n x) ^ d)⁻¹ * ∫ y in closedBall x (r n x), fLim y)
      0 atTop s := by
  rw [tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(hasUniformCesaroConvergence_iff.mp h_cesaro) (ε / 2) (half_pos hε),
    eventually_ne_atTop 0] with n hn_unif hn0 x hx
  have hr_pos : 0 < r n x := hr n x hx
  let B := closedBall x (r n x)
  let V : ℝ := unitBallVolume d * (r n x) ^ d
  have hV_pos : 0 < V := mul_pos (unitBallVolume_pos d) (pow_pos hr_pos d)
  have hV_vol : (volume : Measure (Euc d)).real B = V := volume_real_closedBall x hr_pos.le
  let fm : Euc d → ℝ := fun y ↦ inhomCesaroMean (fun i ↦ f i y) n
  have hfn_int : Integrable fm volume := integrable_inhomCesaroMean_of_isProbDensityOn hf n
  have hdiff : knnExpectedBallCount f n (r n x) x / ((n : ℝ) * V) - V⁻¹ * (∫ y in B, fLim y) =
      V⁻¹ * ∫ y in B, (fm y - fLim y) := by
    rw [knnExpectedBallCount_eq_mul_setIntegral_inhomCesaroMean hf hn0,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn0), div_eq_inv_mul, ← mul_sub,
      ← integral_sub hfn_int.integrableOn hfLim.integrable.integrableOn]
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  change |knnExpectedBallCount f n (r n x) x / ((n : ℝ) * V) - V⁻¹ * (∫ y in B, fLim y)| < ε
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
  have h1 : |∫ y in B, (fm y - fLim y)| ≤ ∫ y in B, |fm y - fLim y| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ fm y - fLim y)
  have h2 : ∫ y in B, |fm y - fLim y| ≤ ∫ _y in B, (ε / 2) :=
    setIntegral_mono_on (hfn_int.sub hfLim.integrable).abs.integrableOn
      (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
      fun y _ ↦ (hn_unif y).le
  rw [setIntegral_const, smul_eq_mul, hV_vol] at h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hV_pos.le)
  rw [inv_mul_cancel_left₀ hV_pos.ne' (ε / 2)] at h3; exact h3.trans_lt (half_lt_self hε)

/-- **Uniform convergence `𝔼[N_X(x)] / k → 1` on `{x | c₁ ≤ fLim x}`**. -/
theorem tendstoUniformlyOn_knnExpectedBallCount_div_sub_one {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim : Euc d → ℝ} {k : ℕ → ℕ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim_uc : UniformContinuous fLim)
    (h_cesaro : HasUniformCesaroConvergence f fLim) (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    TendstoUniformlyOn (fun n x ↦
      knnExpectedBallCount f n (knnTheoreticalRadius (k n) n fLim x) x / (k n : ℝ))
      (fun _ ↦ (1 : ℝ)) atTop {x | c₁ ≤ fLim x} := by
  rw [tendstoUniformlyOn_iff]; intro ε hε
  have hεc : 0 < c₁ * ε / 4 := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hfLim_uc (c₁ * ε / 4) hεc
  have hrad_lt : ∀ᶠ n in atTop,
      ((k n : ℝ) / (unitBallVolume d * (n : ℝ) * c₁)) ^ (1 / (d : ℝ)) < δ :=
    (tendsto_order.mp (tendsto_knnTheoreticalRadius_upper_zero hd hk_ratio hc₁)).2 δ hδ_pos
  filter_upwards [(hasUniformCesaroConvergence_iff.mp h_cesaro) (c₁ * ε / 4) hεc, hrad_lt,
    hk_pos, eventually_gt_atTop 0] with n hn_unif hn_rad hn_k hn_pos x hx
  have hfx_pos : 0 < fLim x := lt_of_lt_of_le hc₁ hx
  let r : ℝ := knnTheoreticalRadius (k n) n fLim x
  let B := closedBall x r
  have hr_pos : 0 < r := knnTheoreticalRadius_pos hd hn_k hn_pos hfx_pos
  have hr_lt_δ : r < δ := (knnTheoreticalRadius_le_of_le hd (k n) hn_pos hc₁ hx).trans_lt hn_rad
  let V : ℝ := unitBallVolume d * r ^ d
  have hV_pos : 0 < V := mul_pos (unitBallVolume_pos d) (pow_pos hr_pos d)
  have hV_vol : (volume : Measure (Euc d)).real B = V := volume_real_closedBall x hr_pos.le
  have hk_eq : (n : ℝ) * fLim x * V = (k n : ℝ) :=
    mul_unitBallVolume_knnTheoreticalRadius_pow hd (k n) hn_pos hfx_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hn_k
  let fm : Euc d → ℝ := fun y ↦ inhomCesaroMean (fun i ↦ f i y) n
  have hfn_int : Integrable fm volume := integrable_inhomCesaroMean_of_isProbDensityOn hf n
  have hconst_int : IntegrableOn (fun _ ↦ fLim x) B volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have halg : knnExpectedBallCount f n r x / (k n : ℝ) - 1 =
      ((n : ℝ) * V / (k n : ℝ)) * (V⁻¹ * ∫ y in B, (fm y - fLim x)) := by
    rw [knnExpectedBallCount_eq_mul_setIntegral_inhomCesaroMean hf hn_pos.ne',
      integral_sub hfn_int.integrableOn hconst_int, setIntegral_const, smul_eq_mul, hV_vol]
    field_simp [hV_pos.ne', hk_real.ne']; linarith [hk_eq]
  have hratio_le : (n : ℝ) * V / (k n : ℝ) ≤ c₁⁻¹ := by
    have h1 : (n : ℝ) * V / (k n : ℝ) = (fLim x)⁻¹ := by
      rw [← hk_eq]; field_simp [hfx_pos.ne', hk_real.ne', hn_real.ne', hV_pos.ne']
    rw [h1]; exact inv_anti₀ hc₁ hx
  have hpt : ∀ y ∈ B, |fm y - fLim x| ≤ c₁ * ε / 2 := fun y hy ↦ by
    have huc : |fLim y - fLim x| < c₁ * ε / 4 := by
      simpa [Real.dist_eq] using hδ_uc ((mem_closedBall.mp hy).trans_lt hr_lt_δ)
    linarith [abs_sub_le (fm y) (fLim y) (fLim x), hn_unif y]
  have h1 : |∫ y in B, (fm y - fLim x)| ≤ ∫ y in B, |fm y - fLim x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ fm y - fLim x)
  have h2 : ∫ y in B, |fm y - fLim x| ≤ ∫ _y in B, (c₁ * ε / 2) :=
    setIntegral_mono_on (hfn_int.integrableOn.sub hconst_int).abs
      (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall hpt
  rw [setIntegral_const, smul_eq_mul, hV_vol] at h2
  rw [Real.dist_eq, abs_sub_comm]
  change |knnExpectedBallCount f n r x / (k n : ℝ) - 1| < ε
  rw [halg, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (mul_nonneg hn_real.le hV_pos.le) hk_real.le),
    abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
  have h3 := mul_le_mul hratio_le
    (mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hV_pos.le))
    (by positivity) (inv_nonneg.mpr hc₁.le)
  have h4 : c₁⁻¹ * (V⁻¹ * (V * (c₁ * ε / 2))) = ε / 2 := by field_simp [hc₁.ne', hV_pos.ne']
  linarith [half_lt_self hε]


end UniformConvergenceAndMSEBounds

end Papers.arxiv_2404_02262
