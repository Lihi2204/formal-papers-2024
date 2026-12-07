module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sepideh Javadi, Sajad Faramarzi, Farshad
   Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck,
   George K. Karagiannidis, "SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
   Multiple Access", arXiv:2402.16629 (v2), https://arxiv.org/abs/2402.16629v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_16629.ChannelAndDimming

/-!
# RSMA Data Rates, SLIPT Energy Harvesting, and Power Consumption

This module formalizes the RSMA achievable data rate model (Section II-D) and the SLIPT energy
harvesting, total optical power consumption, and system energy efficiency model (Sections II-E and
IV) of Sepideh Javadi, Sajad Faramarzi, Farshad Zeinali, Hosein Zarini, Mohammad Robat Mili,
Panagiotis D. Diamantoulakis, Eduard Jorswieck, and George K. Karagiannidis, *"SLIPT in Joint
Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access"* (`arXiv:2402.16629v2`).

## Main declarations

### RSMA Data Rates (Section II-D)
- `effectiveChannelInner`: active-LED gated inner product between channel and precoder vectors.
- `commonSinr`, `commonRate`: common-stream SINR and achievable rate at user `k`.
- `privateSinr`, `privateRate`: private-stream SINR and achievable rate at user `k`.
- `SatisfiesCommonDecoding`, `minCommonRate`: common-stream rate-splitting decoding constraint.
- `aggregateRate`: sum of allocated common rates and private rates across all `K` users.
- `exists_commonSplit_eq_minCommon`, `exists_nonneg_commonSplit_eq_minCommon`: existence of
  QoS-feasible common-rate splits achieving the full common-rate budget.
- `rsma_reduces_to_sdma`, `rsma_embeds_twoUser_noma`: specializations of RSMA to SDMA and
  two-user NOMA with successive interference cancellation.

### SLIPT Energy Harvesting & Power Consumption (Sections II-E & IV)
- `harvestedPower`: nonlinear SLIPT DC harvested power `P_k^Har` at user `k`.
- `totalDCPower`: total DC power `phi * N_a * iDC` consumed by active LEDs.
- `totalPower`: total system optical power consumption `P^tot` net of harvested energy.
- `systemEnergyEfficiency`: ratio `R^Agg / P^tot` of aggregate rate to total power.
- `harvestedPower_nonneg`, `harvestedPower_mono_iDC`, `harvestedPower_mono_active`: nonnegativity
  and monotonicity of harvested power in DC bias and active LED set.
- `totalDCPower_jd_eq`: joint-dimming DC power invariance under active-LED target matching.
- `systemEnergyEfficiency_pos`: positivity of system energy efficiency for positive rate and power.

## Source correspondence

- Section II-D (`Data Rate`, Eqs. 8–11): `effectiveChannelInner`, `commonSinr`, `commonRate`,
  `privateSinr`, `privateRate`, `SatisfiesCommonDecoding`, `minCommonRate`, `aggregateRate`, and
  rate-splitting feasibility and multiple-access reduction theorems.
- Section II-E (`Energy Harvesting`, Eqs. 12–13) & Section IV (`Simulation Results`):
  `harvestedPower`, `totalDCPower`, `totalPower`, `systemEnergyEfficiency`, and their
  nonnegativity, monotonicity, and joint-dimming power identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_16629

/-! ### Section II-D: RSMA Data Rates -/

/-- Active-LED gated inner product between user channel vector `h` and transmit precoder `w`
under binary LED selection `a`. -/
def effectiveChannelInner {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool)
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n : Fin N, h n * (if a n then 1 else 0) * w n

/-- Definitional unfolding of `effectiveChannelInner`. -/
theorem effectiveChannelInner_def {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool)
    (w : EuclideanSpace ℝ (Fin N)) :
    effectiveChannelInner h a w = ∑ n : Fin N, h n * (if a n then 1 else 0) * w n :=
  rfl

/-- Equivalence between `effectiveChannelInner` and the matrix-vector product with
`ledSelectionMatrix a`. -/
theorem effectiveChannelInner_eq_mulVec {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool)
    (w : EuclideanSpace ℝ (Fin N)) :
    effectiveChannelInner h a w = ∑ n : Fin N, h n * Matrix.mulVec (ledSelectionMatrix a) w n := by
  rw [effectiveChannelInner_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ledSelectionMatrix_mulVec_apply]
  cases a n <;> simp

private lemma effectiveChannelInner_zero_right {N : ℕ} (h : EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) :
    effectiveChannelInner h a 0 = 0 := by
  simp only [effectiveChannelInner_def, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Signal-to-interference-plus-noise ratio for decoding the common RSMA stream at user `k`,
treating all `K` private streams as interference. -/
noncomputable def commonSinr {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (k : Fin K) : ℝ :=
  (effectiveChannelInner (h k) a wCommon) ^ 2 /
    ((∑ j : Fin K, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) + noiseVar k)

/-- Definitional unfolding of `commonSinr`. -/
theorem commonSinr_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (k : Fin K) :
    commonSinr h wCommon wPrivate a noiseVar k =
      (effectiveChannelInner (h k) a wCommon) ^ 2 /
        ((∑ j : Fin K, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) + noiseVar k) :=
  rfl

/-- The common-stream SINR at user `k` is nonnegative whenever `0 ≤ noiseVar k`. -/
theorem commonSinr_nonneg {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (k : Fin K) (hk : 0 ≤ noiseVar k) :
    0 ≤ commonSinr h wCommon wPrivate a noiseVar k := by
  rw [commonSinr_def]
  exact div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk)

/-- Achievable common-stream data rate at user `k`. -/
noncomputable def commonRate {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + commonSinr h wCommon wPrivate a noiseVar k)

/-- Definitional unfolding of `commonRate`. -/
theorem commonRate_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (k : Fin K) :
    commonRate h wCommon wPrivate a noiseVar k =
      Real.logb 2 (1 + commonSinr h wCommon wPrivate a noiseVar k) :=
  rfl

/-- The common-stream achievable rate at user `k` is nonnegative whenever `0 ≤ noiseVar k`. -/
theorem commonRate_nonneg {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (k : Fin K) (hk : 0 ≤ noiseVar k) :
    0 ≤ commonRate h wCommon wPrivate a noiseVar k := by
  rw [commonRate_def]
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (commonSinr_nonneg h wCommon wPrivate a noiseVar k hk))

/-- Signal-to-interference-plus-noise ratio for decoding the private stream of user `k` after
canceling the common stream, treating all other private streams `j ≠ k` as interference. -/
noncomputable def privateSinr {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 /
    ((∑ j ∈ Finset.univ.erase k, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) + noiseVar k)

/-- Definitional unfolding of `privateSinr`. -/
theorem privateSinr_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) :
    privateSinr h wPrivate a noiseVar k =
      (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) +
          noiseVar k) :=
  rfl

/-- The private-stream SINR at user `k` is nonnegative whenever `0 ≤ noiseVar k`. -/
theorem privateSinr_nonneg {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) (hk : 0 ≤ noiseVar k) :
    0 ≤ privateSinr h wPrivate a noiseVar k := by
  rw [privateSinr_def]
  exact div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk)

/-- Achievable private-stream data rate at user `k`. -/
noncomputable def privateRate {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  Real.logb 2 (1 + privateSinr h wPrivate a noiseVar k)

/-- Definitional unfolding of `privateRate`. -/
theorem privateRate_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) :
    privateRate h wPrivate a noiseVar k =
      Real.logb 2 (1 + privateSinr h wPrivate a noiseVar k) :=
  rfl

/-- The private-stream achievable rate at user `k` is nonnegative whenever `0 ≤ noiseVar k`. -/
theorem privateRate_nonneg {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) (hk : 0 ≤ noiseVar k) :
    0 ≤ privateRate h wPrivate a noiseVar k := by
  rw [privateRate_def]
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (privateSinr_nonneg h wPrivate a noiseVar k hk))

/-- For strictly positive noise variance `0 < noiseVar k`, inter-user private interference bounds
`privateRate` above by the single-user interference-free capacity. -/
theorem privateRate_le_interferenceFree {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (k : Fin K) (hk : 0 < noiseVar k) :
    privateRate h wPrivate a noiseVar k ≤
      Real.logb 2 (1 + (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 / noiseVar k) := by
  rw [privateRate_def, privateSinr_def]
  have hInterf : 0 ≤ ∑ j ∈ Finset.univ.erase k,
      (effectiveChannelInner (h k) a (wPrivate j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hDiv : (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 /
      ((∑ j ∈ Finset.univ.erase k, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) +
        noiseVar k) ≤
      (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 / noiseVar k :=
    div_le_div_of_nonneg_left (sq_nonneg _) hk (le_add_of_nonneg_left hInterf)
  have hArgPos : 0 < 1 + (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 /
      ((∑ j ∈ Finset.univ.erase k, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) +
        noiseVar k) := by
    positivity
  have hArgLe : 1 + (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 /
      ((∑ j ∈ Finset.univ.erase k, (effectiveChannelInner (h k) a (wPrivate j)) ^ 2) +
        noiseVar k) ≤
      1 + (effectiveChannelInner (h k) a (wPrivate k)) ^ 2 / noiseVar k := by
    gcongr
  exact Real.logb_le_logb_of_le (by norm_num) hArgPos hArgLe

/-- Common-stream decoding constraint requiring the sum of allocated common rates `∑ j, rCommon j`
not to exceed the common rate `commonRate ... k` achievable by every user `k`. -/
def SatisfiesCommonDecoding {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (rCommon : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, ∑ j : Fin K, rCommon j ≤ commonRate h wCommon wPrivate a noiseVar k

/-- Definitional unfolding of `SatisfiesCommonDecoding`. -/
theorem satisfiesCommonDecoding_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (rCommon : Fin K → ℝ) :
    SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon ↔
      ∀ k : Fin K, ∑ j : Fin K, rCommon j ≤ commonRate h wCommon wPrivate a noiseVar k :=
  Iff.rfl

/-- Simp and grind characterization of `SatisfiesCommonDecoding`. -/
@[simp, grind =]
theorem satisfiesCommonDecoding_iff {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (rCommon : Fin K → ℝ) :
    SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon ↔
      ∀ k : Fin K, ∑ j : Fin K, rCommon j ≤ commonRate h wCommon wPrivate a noiseVar k :=
  Iff.rfl

/-- Minimum common-stream achievable rate across all `K` users (for `0 < K`). -/
noncomputable def minCommonRate {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (hK : 0 < K) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (commonRate h wCommon wPrivate a noiseVar)

/-- Definitional unfolding of `minCommonRate`. -/
theorem minCommonRate_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wCommon : EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (hK : 0 < K) :
    minCommonRate h wCommon wPrivate a noiseVar hK =
      Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (commonRate h wCommon wPrivate a noiseVar) :=
  rfl

/-- For `0 < K`, `SatisfiesCommonDecoding` holds if and only if the total allocated common rate is
bounded above by `minCommonRate`. -/
theorem satisfiesCommonDecoding_iff_sum_le_minCommonRate {N K : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (rCommon : Fin K → ℝ) (hK : 0 < K) :
    SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon ↔
      ∑ j : Fin K, rCommon j ≤ minCommonRate h wCommon wPrivate a noiseVar hK := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hInf : minCommonRate h wCommon wPrivate a noiseVar hK =
      Finset.univ.inf' Finset.univ_nonempty (commonRate h wCommon wPrivate a noiseVar) :=
    rfl
  rw [satisfiesCommonDecoding_iff, hInf, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Aggregate system data rate `∑ k, (rCommon k + privateRate ... k)` across all `K` users. -/
noncomputable def aggregateRate {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (rCommon : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (rCommon k + privateRate h wPrivate a noiseVar k)

/-- Definitional unfolding of `aggregateRate`. -/
theorem aggregateRate_def {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (rCommon : Fin K → ℝ) :
    aggregateRate h wPrivate a noiseVar rCommon =
      ∑ k : Fin K, (rCommon k + privateRate h wPrivate a noiseVar k) :=
  rfl

/-- Under `SatisfiesCommonDecoding`, the aggregate system rate cannot exceed the sum of the minimum
common rate and all users' private rates. -/
theorem aggregateRate_le_minCommon_add_sum_private {N K : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (rCommon : Fin K → ℝ) (hK : 0 < K)
    (hDec : SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon) :
    aggregateRate h wPrivate a noiseVar rCommon ≤
      minCommonRate h wCommon wPrivate a noiseVar hK +
        ∑ k : Fin K, privateRate h wPrivate a noiseVar k := by
  rw [aggregateRate_def, Finset.sum_add_distrib]
  have hSum : ∑ j : Fin K, rCommon j ≤ minCommonRate h wCommon wPrivate a noiseVar hK :=
    (satisfiesCommonDecoding_iff_sum_le_minCommonRate
      h wCommon wPrivate a noiseVar rCommon hK).mp hDec
  gcongr

/-- Whenever the total rate budget `minCommonRate + ∑ k, privateRate k` is at least `K * qos`,
there exists a common-rate allocation satisfying common decoding, per-user `qos`, and equality in
the aggregate rate bound. -/
theorem exists_commonSplit_eq_minCommon {N K : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (qos : ℝ) (hK : 0 < K)
    (hFeas : (K : ℝ) * qos ≤
      minCommonRate h wCommon wPrivate a noiseVar hK +
        ∑ k : Fin K, privateRate h wPrivate a noiseVar k) :
    ∃ rCommon : Fin K → ℝ,
      SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon ∧
      (∀ k : Fin K, qos ≤ rCommon k + privateRate h wPrivate a noiseVar k) ∧
      aggregateRate h wPrivate a noiseVar rCommon =
        minCommonRate h wCommon wPrivate a noiseVar hK +
          ∑ k : Fin K, privateRate h wPrivate a noiseVar k := by
  set p : Fin K → ℝ := fun k ↦ privateRate h wPrivate a noiseVar k
  set m : ℝ := minCommonRate h wCommon wPrivate a noiseVar hK
  set excess : ℝ := m + (∑ k : Fin K, p k) - (K : ℝ) * qos
  have hexcess : 0 ≤ excess := sub_nonneg.mpr hFeas
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hsum : ∑ k : Fin K, ((qos - p k) + excess / (K : ℝ)) = m := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, excess]
    field_simp
    ring
  refine ⟨fun k ↦ (qos - p k) + excess / (K : ℝ), ?_, ?_, ?_⟩
  · rw [satisfiesCommonDecoding_iff_sum_le_minCommonRate h wCommon wPrivate a noiseVar _ hK]
    exact hsum.le
  · intro k
    have hdiv : 0 ≤ excess / (K : ℝ) := div_nonneg hexcess hKpos.le
    change qos ≤ (qos - p k) + excess / (K : ℝ) + p k
    linarith
  · rw [aggregateRate_def, Finset.sum_add_distrib, hsum]

/-- Whenever the sum of positive per-user QoS deficits `∑ k, max 0 (qos - privateRate k)` is at
most `minCommonRate`, there exists a nonnegative common-rate allocation satisfying common decoding,
per-user `qos`, and equality in the aggregate rate bound. -/
theorem exists_nonneg_commonSplit_eq_minCommon {N K : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (qos : ℝ) (hK : 0 < K)
    (hFeas : ∑ k : Fin K, max 0 (qos - privateRate h wPrivate a noiseVar k) ≤
      minCommonRate h wCommon wPrivate a noiseVar hK) :
    ∃ rCommon : Fin K → ℝ,
      (∀ k : Fin K, 0 ≤ rCommon k) ∧
      SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon ∧
      (∀ k : Fin K, qos ≤ rCommon k + privateRate h wPrivate a noiseVar k) ∧
      aggregateRate h wPrivate a noiseVar rCommon =
        minCommonRate h wCommon wPrivate a noiseVar hK +
          ∑ k : Fin K, privateRate h wPrivate a noiseVar k := by
  set p : Fin K → ℝ := fun k ↦ privateRate h wPrivate a noiseVar k
  set d : Fin K → ℝ := fun k ↦ max 0 (qos - p k)
  set m : ℝ := minCommonRate h wCommon wPrivate a noiseVar hK
  set excess : ℝ := m - ∑ j : Fin K, d j
  have hexcess : 0 ≤ excess := sub_nonneg.mpr hFeas
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hsum : ∑ k : Fin K, (d k + excess / (K : ℝ)) = m := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, excess]
    field_simp
    ring
  refine ⟨fun k ↦ d k + excess / (K : ℝ), ?_, ?_, ?_, ?_⟩
  · intro k
    exact add_nonneg (le_max_left 0 (qos - p k)) (div_nonneg hexcess hKpos.le)
  · rw [satisfiesCommonDecoding_iff_sum_le_minCommonRate h wCommon wPrivate a noiseVar _ hK]
    exact hsum.le
  · intro k
    have hdk : qos - p k ≤ d k := le_max_right 0 (qos - p k)
    have hdiv : 0 ≤ excess / (K : ℝ) := div_nonneg hexcess hKpos.le
    change qos ≤ d k + excess / (K : ℝ) + p k
    linarith
  · rw [aggregateRate_def, Finset.sum_add_distrib, hsum]

/-- Setting the common precoder and common rate allocation to zero reduces RSMA to SDMA, where
common decoding holds trivially and the aggregate rate equals the sum of private rates. -/
theorem rsma_reduces_to_sdma {N K : ℕ} (h : Fin K → EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin K → ℝ)
    (hNoise : ∀ k : Fin K, 0 ≤ noiseVar k) :
    SatisfiesCommonDecoding h 0 wPrivate a noiseVar 0 ∧
      aggregateRate h wPrivate a noiseVar 0 = ∑ k : Fin K, privateRate h wPrivate a noiseVar k := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesCommonDecoding_iff]
    intro k
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact commonRate_nonneg h 0 wPrivate a noiseVar k (hNoise k)
  · rw [aggregateRate_def]
    simp only [Pi.zero_apply, zero_add]

/-- Two-user RSMA embeds two-user NOMA with successive interference cancellation (SIC): placing the
weak user's stream in the common message (`wCommon := wWeak`, `wPrivate := ![0, wStrong]`) and
assigning the weak user's rate to `rCommon 0` preserves per-LED dynamic range, satisfies common
decoding whenever user 1 decodes user 0's message at least as well as user 0, and achieves the
exact NOMA-SIC sum rate. -/
theorem rsma_embeds_twoUser_noma {N : ℕ} (h : Fin 2 → EuclideanSpace ℝ (Fin N))
    (wWeak wStrong : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (noiseVar : Fin 2 → ℝ)
    (iDC iLow iHigh : ℝ)
    (hOrder :
      Real.logb 2 (1 + (effectiveChannelInner (h 0) a wWeak) ^ 2 /
        ((effectiveChannelInner (h 0) a wStrong) ^ 2 + noiseVar 0)) ≤
      Real.logb 2 (1 + (effectiveChannelInner (h 1) a wWeak) ^ 2 /
        ((effectiveChannelInner (h 1) a wStrong) ^ 2 + noiseVar 1))) :
    let wCommon : EuclideanSpace ℝ (Fin N) := wWeak
    let wPrivate : Fin 2 → EuclideanSpace ℝ (Fin N) := ![0, wStrong]
    let rWeak0 := Real.logb 2 (1 + (effectiveChannelInner (h 0) a wWeak) ^ 2 /
      ((effectiveChannelInner (h 0) a wStrong) ^ 2 + noiseVar 0))
    let rStrongSIC := Real.logb 2 (1 + (effectiveChannelInner (h 1) a wStrong) ^ 2 / noiseVar 1)
    let rCommon : Fin 2 → ℝ := ![rWeak0, 0]
    (SatisfiesDynamicRange wCommon wPrivate iDC iLow iHigh ↔
      SatisfiesDynamicRange wWeak ![wStrong] iDC iLow iHigh) ∧
    SatisfiesCommonDecoding h wCommon wPrivate a noiseVar rCommon ∧
    aggregateRate h wPrivate a noiseVar rCommon = rWeak0 + rStrongSIC := by
  intro wCommon wPrivate rWeak0 rStrongSIC rCommon
  have hCommon0 : commonRate h wCommon wPrivate a noiseVar 0 = rWeak0 := by
    rw [commonRate_def, commonSinr_def]
    simp only [wCommon, wPrivate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      effectiveChannelInner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, rWeak0]
  have hCommon1 : commonRate h wCommon wPrivate a noiseVar 1 =
      Real.logb 2 (1 + (effectiveChannelInner (h 1) a wWeak) ^ 2 /
        ((effectiveChannelInner (h 1) a wStrong) ^ 2 + noiseVar 1)) := by
    rw [commonRate_def, commonSinr_def]
    simp only [wCommon, wPrivate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      effectiveChannelInner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [satisfiesDynamicRange_iff, wCommon, wPrivate]
    refine forall_congr' fun n ↦ ?_
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply, abs_zero, zero_add]
  · rw [satisfiesCommonDecoding_iff, Fin.forall_fin_two]
    have hSumR : ∑ j : Fin 2, rCommon j = rWeak0 := by
      simp only [rCommon, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    rw [hSumR, hCommon0, hCommon1]
    exact ⟨le_rfl, hOrder⟩
  · have hPriv0 : privateRate h wPrivate a noiseVar 0 = 0 := by
      rw [privateRate_def, privateSinr_def]
      simp only [wPrivate, Matrix.cons_val_zero, effectiveChannelInner_zero_right, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, Real.logb_one]
    have hPriv1 : privateRate h wPrivate a noiseVar 1 = rStrongSIC := by
      rw [privateRate_def, privateSinr_def]
      have hErase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      rw [hErase, Finset.sum_singleton]
      simp only [wPrivate, Matrix.cons_val_zero, Matrix.cons_val_one,
        effectiveChannelInner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, rStrongSIC]
    rw [aggregateRate_def, Fin.sum_univ_two]
    simp only [rCommon, Matrix.cons_val_zero, Matrix.cons_val_one, hPriv0, hPriv1, add_zero,
      zero_add]

/-! ### Section II-E: SLIPT Energy Harvesting and Total Optical Power -/

/-- Nonlinear SLIPT DC harvested power `P_k^Har` at user `k` under fill factor `tau`, thermal
voltage `Vt`, dark saturation current `Is`, uniform DC bias `iDC`, channel vector `h k`, and
binary LED selection `a`. -/
noncomputable def harvestedPower {N K : ℕ} (tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (k : Fin K) : ℝ :=
  ∑ n : Fin N, tau * (if a n then 1 else 0) * Vt * h k n * iDC *
    Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is)

/-- Definitional unfolding of `harvestedPower`. -/
theorem harvestedPower_def {N K : ℕ} (tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (k : Fin K) :
    harvestedPower tau Vt Is iDC h a k =
      ∑ n : Fin N, tau * (if a n then 1 else 0) * Vt * h k n * iDC *
        Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is) :=
  rfl

/-- Factored form of `harvestedPower` pulling `tau`, `Vt`, `iDC`, and the logarithmic factor out of
the sum over active LEDs. -/
theorem harvestedPower_eq_mul_log {N K : ℕ} (tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (k : Fin K) :
    harvestedPower tau Vt Is iDC h a k =
      tau * Vt * iDC * (∑ n : Fin N, (if a n then 1 else 0) * h k n) *
        Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is) := by
  rw [harvestedPower_def]
  have hterm : ∀ n : Fin N,
      tau * (if a n then (1 : ℝ) else 0) * Vt * h k n * iDC *
        Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is) =
      (tau * Vt * iDC * Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is)) *
        ((if a n then (1 : ℝ) else 0) * h k n) := fun n ↦ by ring
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum]
  ring

/-- Total DC power `P^DC = phi * N_a * iDC` consumed by active LEDs under conversion
factor `phi`. -/
def totalDCPower {N : ℕ} (phi : ℝ) (a : Fin N → Bool) (iDC : ℝ) : ℝ :=
  phi * (activeLedCount a : ℝ) * iDC

/-- Definitional unfolding of `totalDCPower`. -/
theorem totalDCPower_def {N : ℕ} (phi : ℝ) (a : Fin N → Bool) (iDC : ℝ) :
    totalDCPower phi a iDC = phi * (activeLedCount a : ℝ) * iDC :=
  rfl

/-- Total system optical power consumption `P^tot` combining amplifier-scaled AC precoder power,
active-LED DC power, and subtracted SLIPT harvested power across all `K` users. -/
noncomputable def totalPower {N K : ℕ} (zeta phi tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) : ℝ :=
  zeta * ∑ n : Fin N, (if a n then 1 else 0) * (wCommon n + ∑ k : Fin K, wPrivate k n) +
    totalDCPower phi a iDC - ∑ k : Fin K, harvestedPower tau Vt Is iDC h a k

/-- Definitional unfolding of `totalPower`. -/
theorem totalPower_def {N K : ℕ} (zeta phi tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) :
    totalPower zeta phi tau Vt Is iDC h wCommon wPrivate a =
      zeta * ∑ n : Fin N, (if a n then 1 else 0) * (wCommon n + ∑ k : Fin K, wPrivate k n) +
        totalDCPower phi a iDC - ∑ k : Fin K, harvestedPower tau Vt Is iDC h a k :=
  rfl

/-- System energy efficiency defined as the ratio `rAgg / pTot` of aggregate system data rate to
total system power consumption. -/
noncomputable def systemEnergyEfficiency (rAgg pTot : ℝ) : ℝ := rAgg / pTot

/-- Definitional unfolding of `systemEnergyEfficiency`. -/
theorem systemEnergyEfficiency_def (rAgg pTot : ℝ) :
    systemEnergyEfficiency rAgg pTot = rAgg / pTot :=
  rfl

/-- Under nonnegative fill factor, thermal voltage, DC bias, channel gains, and strictly positive
dark saturation current, the harvested power `harvestedPower` is nonnegative. -/
theorem harvestedPower_nonneg {N K : ℕ} (tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (k : Fin K)
    (htau : 0 ≤ tau) (hVt : 0 ≤ Vt) (hIs : 0 < Is) (hiDC : 0 ≤ iDC)
    (hh : ∀ n : Fin N, 0 ≤ h k n) :
    0 ≤ harvestedPower tau Vt Is iDC h a k := by
  rw [harvestedPower_eq_mul_log]
  have hAct : 0 ≤ ∑ n : Fin N, (if a n then (1 : ℝ) else 0) * h k n := by
    refine Finset.sum_nonneg fun n _ ↦ mul_nonneg ?_ (hh n)
    split_ifs <;> norm_num
  have hLog : 0 ≤ Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is) := by
    refine Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ?_ hIs.le))
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hh m) hiDC
  positivity

/-- The harvested power at user `k` is monotonically nondecreasing in the DC bias current `iDC`
for `0 ≤ iDC₁ ≤ iDC₂`. -/
theorem harvestedPower_mono_iDC {N K : ℕ} (tau Vt Is iDC₁ iDC₂ : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (k : Fin K)
    (htau : 0 ≤ tau) (hVt : 0 ≤ Vt) (hIs : 0 < Is) (hh : ∀ n : Fin N, 0 ≤ h k n)
    (hiDC₁ : 0 ≤ iDC₁) (hle : iDC₁ ≤ iDC₂) :
    harvestedPower tau Vt Is iDC₁ h a k ≤ harvestedPower tau Vt Is iDC₂ h a k := by
  rw [harvestedPower_eq_mul_log, harvestedPower_eq_mul_log]
  have hAct : 0 ≤ ∑ n : Fin N, (if a n then (1 : ℝ) else 0) * h k n := by
    refine Finset.sum_nonneg fun n _ ↦ mul_nonneg ?_ (hh n)
    split_ifs <;> norm_num
  have hFrontNonneg :
      0 ≤ tau * Vt * iDC₁ * ∑ n : Fin N, (if a n then (1 : ℝ) else 0) * h k n := by
    positivity
  have hFrontLe :
      tau * Vt * iDC₁ * ∑ n : Fin N, (if a n then (1 : ℝ) else 0) * h k n ≤
      tau * Vt * iDC₂ * ∑ n : Fin N, (if a n then (1 : ℝ) else 0) * h k n := by
    refine mul_le_mul_of_nonneg_right ?_ hAct
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg htau hVt)
  have hSum1Nonneg : 0 ≤ ∑ m : Fin N, h k m * iDC₁ :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hh m) hiDC₁
  have hLog1Nonneg : 0 ≤ Real.log (1 + (∑ m : Fin N, h k m * iDC₁) / Is) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hSum1Nonneg hIs.le))
  have hArg1Pos : 0 < 1 + (∑ m : Fin N, h k m * iDC₁) / Is := by positivity
  have hArgLe : 1 + (∑ m : Fin N, h k m * iDC₁) / Is ≤
      1 + (∑ m : Fin N, h k m * iDC₂) / Is := by
    have hSumLe : ∑ m : Fin N, h k m * iDC₁ ≤ ∑ m : Fin N, h k m * iDC₂ :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left hle (hh m)
    gcongr
  exact mul_le_mul hFrontLe (Real.log_le_log hArg1Pos hArgLe) hLog1Nonneg
    (hFrontNonneg.trans hFrontLe)

/-- Activating additional LEDs (`∀ n, a₁ n = true → a₂ n = true`) does not decrease the harvested
power at user `k`. -/
theorem harvestedPower_mono_active {N K : ℕ} (tau Vt Is iDC : ℝ)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (a₁ a₂ : Fin N → Bool) (k : Fin K)
    (htau : 0 ≤ tau) (hVt : 0 ≤ Vt) (hIs : 0 < Is) (hiDC : 0 ≤ iDC)
    (hh : ∀ n : Fin N, 0 ≤ h k n) (ha : ∀ n : Fin N, a₁ n = true → a₂ n = true) :
    harvestedPower tau Vt Is iDC h a₁ k ≤ harvestedPower tau Vt Is iDC h a₂ k := by
  rw [harvestedPower_eq_mul_log, harvestedPower_eq_mul_log]
  have hFrontNonneg : 0 ≤ tau * Vt * iDC := by positivity
  have hSumLe : ∑ n : Fin N, (if a₁ n then (1 : ℝ) else 0) * h k n ≤
      ∑ n : Fin N, (if a₂ n then (1 : ℝ) else 0) * h k n := by
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (hh n)
    cases ha1 : a₁ n <;> cases ha2 : a₂ n
    · norm_num
    · norm_num
    · have hContr := ha n ha1
      rw [ha2] at hContr
      cases hContr
    · norm_num
  have hLogNonneg : 0 ≤ Real.log (1 + (∑ m : Fin N, h k m * iDC) / Is) := by
    refine Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ?_ hIs.le))
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hh m) hiDC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSumLe hFrontNonneg) hLogNonneg

/-- When `1 ≤ N`, `1 / (2 * (N : ℝ)) ≤ eta`, and the active LED count matches `jdActiveLedTarget`,
evaluating `totalDCPower` at `jdBiasCurrent` simplifies to the target dimming DC power. -/
theorem totalDCPower_jd_eq {N : ℕ} (phi eta : ℝ) (a : Fin N → Bool) (iLow iHigh : ℝ)
    (hN : 1 ≤ N) (heta : 1 / (2 * (N : ℝ)) ≤ eta)
    (ha : (activeLedCount a : ℝ) = (jdActiveLedTarget eta N : ℝ)) :
    totalDCPower phi a (jdBiasCurrent eta N iLow iHigh) =
      phi * (eta * N * (jdReferenceBias iLow iHigh - iLow) +
        (jdActiveLedTarget eta N : ℝ) * iLow) := by
  have hNaNe : (jdActiveLedTarget eta N : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt (jdActiveLedTarget_pos hN heta))
  rw [totalDCPower_def, ha, jdBiasCurrent_def]
  field_simp

/-- The system energy efficiency is strictly positive whenever both the aggregate data rate and the
total power consumption are strictly positive. -/
theorem systemEnergyEfficiency_pos {rAgg pTot : ℝ} (hr : 0 < rAgg) (hp : 0 < pTot) :
    0 < systemEnergyEfficiency rAgg pTot := by
  rw [systemEnergyEfficiency_def]
  exact div_pos hr hp

end Papers.arxiv_2402_16629
