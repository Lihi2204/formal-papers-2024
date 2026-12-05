module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.Defs
public import TauCeti.Probability.Renewal.Exponential.Basic
public import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Canonical Product-Space Construction of the Uniform Catastrophe Model

This module constructs a concrete, canonical probability space `(CatastropheOmega,
catastropheMeasure alpha lam mu)` carrying two independent Poisson processes `ν₁, ν₂`, the strictly
increasing nonexplosive jump times `τ_k` of `ν₂`, and the mutually independent table of uniform
catastrophe jumps `ζ_k(m)`, and proves that it satisfies all axioms of `UniformCatastropheModel`
(`cimart.tex:48-71, 299-310`).

## Main definitions and results

- `CatastropheOmega`: the canonical product sample space
  `(ℕ → ℝ≥0) × (ℕ → ℝ≥0) × (ℕ → ℕ → ℤ)`.
- `catastropheEntryMeasure`: the uniform probability distribution on `{1, ..., m} ⊆ ℤ` for `m ≥ 1`
  and `Measure.dirac (-1)` for `m = 0`.
- `catastropheMeasure`: the product probability measure on `CatastropheOmega` for rates
  `alpha, lam, mu`.
- `canonicalCatastropheModel`: realization of `UniformCatastropheModel` on
  `(CatastropheOmega, catastropheMeasure alpha lam mu)`.
- `exists_uniformCatastropheModel`: non-vacuity and existence of a `UniformCatastropheModel` for
  all `alpha > 0, lam > 0, mu > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Canonical Sample Space and Single-Entry Catastrophe Measure -/

/-- Canonical product sample space `(ℕ → ℝ≥0) × (ℕ → ℝ≥0) × (ℕ → ℕ → ℤ)` carrying the interarrival
sequences of `ν₁` and `ν₂` together with the infinite table of catastrophe jumps `ζ_k(m)`. -/
abbrev CatastropheOmega : Type :=
  (ℕ → ℝ≥0) × (ℕ → ℝ≥0) × (ℕ → ℕ → ℤ)

/-- Single-entry catastrophe law on `ℤ` at population level `m : ℕ`: `Measure.dirac (-1)` when
`m = 0`, and the discrete uniform measure on `Finset.Icc (1 : ℤ) (m : ℤ)` when `m ≥ 1`
(`cimart.tex:307-309`). -/
def catastropheEntryMeasure (m : ℕ) : Measure ℤ :=
  if m = 0 then
    Measure.dirac (-1 : ℤ)
  else
    ∑ r ∈ Finset.Icc (1 : ℤ) (m : ℤ), ((m : ℝ≥0∞)⁻¹) • Measure.dirac r

/-- Unapplied definitional equality for `catastropheEntryMeasure`. -/
theorem catastropheEntryMeasure_def (m : ℕ) :
    catastropheEntryMeasure m =
      if m = 0 then
        Measure.dirac (-1 : ℤ)
      else
        ∑ r ∈ Finset.Icc (1 : ℤ) (m : ℤ), ((m : ℝ≥0∞)⁻¹) • Measure.dirac r := by
  rfl

@[simp]
theorem catastropheEntryMeasure_zero :
    catastropheEntryMeasure 0 = Measure.dirac (-1 : ℤ) := by
  simp [catastropheEntryMeasure]

theorem catastropheEntryMeasure_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    catastropheEntryMeasure m =
      ∑ r ∈ Finset.Icc (1 : ℤ) (m : ℤ), ((m : ℝ≥0∞)⁻¹) • Measure.dirac r := by
  simp [catastropheEntryMeasure, hm]

private theorem finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (μ : α → Measure β) (A : Set β) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Evaluation of `catastropheEntryMeasure m` on any measurable set `s ⊆ ℤ` for `m ≠ 0`. -/
private theorem catastropheEntryMeasure_apply_of_ne_zero {m : ℕ} (hm : m ≠ 0)
    {s : Set ℤ} (hs : MeasurableSet s) :
    catastropheEntryMeasure m s =
      ∑ x ∈ Finset.Icc (1 : ℤ) (m : ℤ), (m : ℝ≥0∞)⁻¹ * s.indicator 1 x := by
  rw [catastropheEntryMeasure_of_ne_zero hm, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' x hs, smul_eq_mul]

/-- For every `m : ℕ`, `catastropheEntryMeasure m` is a probability measure on `ℤ`. -/
instance isProbabilityMeasure_catastropheEntryMeasure (m : ℕ) :
    IsProbabilityMeasure (catastropheEntryMeasure m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [catastropheEntryMeasure_zero]
    infer_instance
  · refine ⟨?_⟩
    rw [catastropheEntryMeasure_apply_of_ne_zero hm MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Int.card_Icc]
    have hcard : ((m : ℤ) + 1 - 1).toNat = m := by omega
    rw [hcard, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)

/-- For `1 ≤ r ≤ m`, `catastropheEntryMeasure m` assigns mass `ENNReal.ofReal (1 / m)` to `{r}`. -/
theorem catastropheEntryMeasure_singleton {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    catastropheEntryMeasure m {(r : ℤ)} = ENNReal.ofReal (1 / (m : ℝ)) := by
  have hm : m ≠ 0 := by omega
  have hmem : (r : ℤ) ∈ Finset.Icc (1 : ℤ) (m : ℤ) := by
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast hr1, by exact_mod_cast hrm⟩
  rw [catastropheEntryMeasure_apply_of_ne_zero hm (measurableSet_singleton (r : ℤ))]
  have hsum :
      ∑ x ∈ Finset.Icc (1 : ℤ) (m : ℤ),
        (m : ℝ≥0∞)⁻¹ * ({(r : ℤ)} : Set ℤ).indicator 1 x =
      ∑ x ∈ Finset.Icc (1 : ℤ) (m : ℤ), if x = (r : ℤ) then (m : ℝ≥0∞)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxr : x = (r : ℤ)
    · subst hxr
      simp
    · simp [hxr]
  rw [hsum, Finset.sum_ite_eq' _ _ (fun _ ↦ (m : ℝ≥0∞)⁻¹), ite_eq_left hmem,
    one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)),
    ENNReal.ofReal_natCast]

/-- For `m ≥ 1`, `catastropheEntryMeasure m` assigns total mass `1` to `Icc 1 m`. -/
theorem catastropheEntryMeasure_Icc {m : ℕ} (hm : 0 < m) :
    catastropheEntryMeasure m (Icc (1 : ℤ) (m : ℤ)) = 1 := by
  have hne : m ≠ 0 := hm.ne'
  rw [catastropheEntryMeasure_apply_of_ne_zero hne .of_discrete]
  have hsum :
      ∑ x ∈ Finset.Icc (1 : ℤ) (m : ℤ),
        (m : ℝ≥0∞)⁻¹ * (Icc (1 : ℤ) (m : ℤ)).indicator 1 x =
      ∑ _x ∈ Finset.Icc (1 : ℤ) (m : ℤ), (m : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x ∈ Icc (1 : ℤ) (m : ℤ) := Finset.mem_Icc.mp hx
    simp [Set.indicator_of_mem hx']
  rw [hsum, Finset.sum_const, Int.card_Icc]
  have hcard : ((m : ℤ) + 1 - 1).toNat = m := by omega
  rw [hcard, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top m)

/-! ### Canonical Product Probability Measure -/

/-- Infinite-product measure on `ℕ → ℕ → ℤ` for the catastrophe jump table `ζ_k(m)`. -/
def catastropheTableMeasure : Measure (ℕ → ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun m : ℕ ↦ catastropheEntryMeasure m))

instance isProbabilityMeasure_catastropheTableMeasure :
    IsProbabilityMeasure catastropheTableMeasure := by
  unfold catastropheTableMeasure
  infer_instance

/-- Canonical product measure on `CatastropheOmega` for rates `alpha, lam, mu : ℝ`. -/
def catastropheMeasure (alpha lam mu : ℝ) : Measure CatastropheOmega :=
  (Measure.infinitePi (fun _ : ℕ ↦
      TauCeti.Probability.nnrealExpMeasure (alpha * lam / (lam + mu)))).prod
    ((Measure.infinitePi (fun _ : ℕ ↦
        TauCeti.Probability.nnrealExpMeasure (alpha * mu / (lam + mu)))).prod
      catastropheTableMeasure)

/-- Unapplied definitional equality for `catastropheMeasure`. -/
theorem catastropheMeasure_def (alpha lam mu : ℝ) :
    catastropheMeasure alpha lam mu =
      (Measure.infinitePi (fun _ : ℕ ↦
          TauCeti.Probability.nnrealExpMeasure (alpha * lam / (lam + mu)))).prod
        ((Measure.infinitePi (fun _ : ℕ ↦
            TauCeti.Probability.nnrealExpMeasure (alpha * mu / (lam + mu)))).prod
          catastropheTableMeasure) := by
  rfl

private theorem isProbabilityMeasure_exp_lam {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) :
    IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (alpha * lam / (lam + mu))) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by positivity)

private theorem isProbabilityMeasure_exp_mu {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) :
    IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (alpha * mu / (lam + mu))) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by positivity)

/-- When `alpha > 0, lam > 0, mu > 0`, `catastropheMeasure alpha lam mu` is a probability
measure on `CatastropheOmega`. -/
theorem isProbabilityMeasure_catastropheMeasure {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) :
    IsProbabilityMeasure (catastropheMeasure alpha lam mu) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  unfold catastropheMeasure
  infer_instance

/-! ### Pathwise Sanitized Interarrival Sequences and Jump Table -/

/-- Coordinate projection `w ↦ w n` on `ℕ → ℝ≥0`. -/
private def rawGap (n : ℕ) (w : ℕ → ℝ≥0) : ℝ≥0 :=
  w n

/-- Nonexplosive strictly positive gap sequences `w : ℕ → ℝ≥0`. -/
private def goodGapSeq (w : ℕ → ℝ≥0) : Prop :=
  (∀ n, 0 < w n) ∧ Tendsto (fun n ↦ TauCeti.Probability.arrival rawGap n w) atTop atTop

/-- Sanitized interarrival sequence agreeing with `w` on `goodGapSeq` and defaulting to unit gaps
on the null exceptional set. -/
private def cleanGap (n : ℕ) (w : ℕ → ℝ≥0) : ℝ≥0 := by
  classical
  exact if goodGapSeq w then w n else 1

private theorem cleanGap_pos (n : ℕ) (w : ℕ → ℝ≥0) : 0 < cleanGap n w := by
  dsimp [cleanGap]
  split_ifs with h
  · exact h.1 n
  · exact zero_lt_one

private theorem arrival_cleanGap_of_good {w : ℕ → ℝ≥0} (hw : goodGapSeq w) (n : ℕ) :
    TauCeti.Probability.arrival cleanGap n w = TauCeti.Probability.arrival rawGap n w := by
  simp [TauCeti.Probability.arrival_def, cleanGap, rawGap, hw]

private theorem arrival_cleanGap_of_not_good {w : ℕ → ℝ≥0} (hw : ¬ goodGapSeq w) (n : ℕ) :
    TauCeti.Probability.arrival cleanGap n w = n := by
  simp [TauCeti.Probability.arrival_def, cleanGap, hw]

private theorem tendsto_arrival_cleanGap (w : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ TauCeti.Probability.arrival cleanGap n w) atTop atTop := by
  by_cases hw : goodGapSeq w
  · simpa [arrival_cleanGap_of_good hw] using hw.2
  · simpa [arrival_cleanGap_of_not_good hw] using tendsto_natCast_atTop_atTop (R := ℝ≥0)

private theorem strictMono_arrival_cleanGap (w : ℕ → ℝ≥0) :
    StrictMono (fun n ↦ TauCeti.Probability.arrival cleanGap n w) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [TauCeti.Probability.arrival_succ]
  exact lt_add_of_pos_right _ (cleanGap_pos n w)

private theorem renewalCountNat_cleanGap_zero (w : ℕ → ℝ≥0) :
    TauCeti.Probability.renewalCountNat cleanGap 0 w = 0 := by
  by_contra hne
  have h1 : 1 ≤ TauCeti.Probability.renewalCountNat cleanGap 0 w := Nat.pos_of_ne_zero hne
  have harr : TauCeti.Probability.arrival cleanGap 1 w ≤ 0 :=
    (TauCeti.Probability.le_renewalCountNat_iff (tendsto_arrival_cleanGap w)).mp h1
  have hpos : 0 < TauCeti.Probability.arrival cleanGap 1 w := by
    rw [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero, zero_add]
    exact cleanGap_pos 0 w
  exact not_lt_of_ge harr hpos

private theorem renewalCountNat_cleanGap_eq_of_good {w : ℕ → ℝ≥0} (hw : goodGapSeq w) (t : ℝ≥0) :
    TauCeti.Probability.renewalCountNat cleanGap t w =
      TauCeti.Probability.renewalCountNat rawGap t w := by
  have hrc : TauCeti.Probability.renewalCount cleanGap t w =
      TauCeti.Probability.renewalCount rawGap t w := by
    simp only [TauCeti.Probability.renewalCount_def, arrival_cleanGap_of_good hw]
  rw [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCountNat_def,
    funext (arrival_cleanGap_of_good hw), hrc]

private theorem measurableSet_goodGapSeq : MeasurableSet {w : ℕ → ℝ≥0 | goodGapSeq w} := by
  have h1 : MeasurableSet {w : ℕ → ℝ≥0 | ∀ n, 0 < w n} := by
    have hset : {w : ℕ → ℝ≥0 | ∀ n, 0 < w n} =
        ⋂ n : ℕ, (fun w : ℕ → ℝ≥0 ↦ w n) ⁻¹' Ioi (0 : ℝ≥0) := by
      ext w
      simp
    rw [hset]
    exact MeasurableSet.iInter fun n ↦ (measurable_pi_apply n) measurableSet_Ioi
  have h2 : MeasurableSet
      {w : ℕ → ℝ≥0 | Tendsto (fun n ↦ TauCeti.Probability.arrival rawGap n w) atTop atTop} :=
    measurableSet_tendsto atTop
      (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n))
  exact h1.inter h2

private theorem measurable_cleanGap (n : ℕ) : Measurable (cleanGap n) :=
  Measurable.ite measurableSet_goodGapSeq (measurable_pi_apply n) measurable_const

/-- Sanitized single-entry catastrophe jump at population level `m : ℕ`. -/
private def cleanEntry (m : ℕ) (z : ℤ) : ℤ :=
  if m = 0 then -1
  else if 1 ≤ z ∧ z ≤ (m : ℤ) then z else 1

@[simp]
private theorem cleanEntry_zero (z : ℤ) : cleanEntry 0 z = -1 := by
  rfl

private theorem cleanEntry_mem_Icc {m : ℕ} (hm : 0 < m) (z : ℤ) :
    1 ≤ cleanEntry m z ∧ cleanEntry m z ≤ (m : ℤ) := by
  dsimp [cleanEntry]
  rw [ite_eq_right hm.ne']
  split_ifs with h
  · exact h
  · exact ⟨le_rfl, by exact_mod_cast hm⟩

private theorem cleanEntry_eq_self {m : ℕ} (hm : m ≠ 0) {z : ℤ}
    (hz : z ∈ Finset.Icc (1 : ℤ) (m : ℤ)) :
    cleanEntry m z = z := by
  have hz' := Finset.mem_Icc.mp hz
  simp [cleanEntry, hm, hz'.1, hz'.2]

private theorem catastropheEntryMeasure_cleanEntry_eq {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    catastropheEntryMeasure m {z : ℤ | cleanEntry m z = (r : ℤ)} =
      ENNReal.ofReal (1 / (m : ℝ)) := by
  have hm : m ≠ 0 := by omega
  rw [← catastropheEntryMeasure_singleton hr1 hrm,
    catastropheEntryMeasure_apply_of_ne_zero hm .of_discrete,
    catastropheEntryMeasure_apply_of_ne_zero hm (measurableSet_singleton (r : ℤ))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hclean : cleanEntry m x = x := cleanEntry_eq_self hm hx
  have hmem : x ∈ {z : ℤ | cleanEntry m z = (r : ℤ)} ↔ x ∈ ({(r : ℤ)} : Set ℤ) := by
    simp [hclean]
  by_cases hxr : x ∈ ({(r : ℤ)} : Set ℤ)
  · rw [Set.indicator_of_mem (hmem.mpr hxr), Set.indicator_of_mem hxr]
  · rw [Set.indicator_of_notMem (mt hmem.mp hxr), Set.indicator_of_notMem hxr]

/-! ### Canonical Process Components on `CatastropheOmega` -/

/-- Regular growth counting process `ν₁(t)` on `CatastropheOmega`. -/
def canonicalNu1 (t : ℝ) (ω : CatastropheOmega) : ℕ :=
  TauCeti.Probability.renewalCountNat cleanGap t.toNNReal ω.1

/-- Catastrophe counting process `ν₂(t)` on `CatastropheOmega`. -/
def canonicalNu2 (t : ℝ) (ω : CatastropheOmega) : ℕ :=
  TauCeti.Probability.renewalCountNat cleanGap t.toNNReal ω.2.1

/-- Catastrophe jump times `τ_k` on `CatastropheOmega`. -/
def canonicalTau (k : ℕ) (ω : CatastropheOmega) : ℝ :=
  (TauCeti.Probability.arrival cleanGap k ω.2.1 : ℝ)

/-- Catastrophe jump sizes `ζ_k(m)` on `CatastropheOmega`. -/
def canonicalZeta : ℕ → ℕ → CatastropheOmega → ℤ
  | 0, _, _ => 0
  | k + 1, m, ω => cleanEntry m (ω.2.2 k m)

theorem canonicalNu1_of_nonpos (ω : CatastropheOmega) {t : ℝ} (ht : t ≤ 0) :
    canonicalNu1 t ω = 0 := by
  simp [canonicalNu1, Real.toNNReal_of_nonpos ht, renewalCountNat_cleanGap_zero]

theorem canonicalNu1_mono (ω : CatastropheOmega) :
    Monotone (fun t : ℝ ↦ canonicalNu1 t ω) :=
  fun _ _ hst ↦ TauCeti.Probability.monotone_renewalCountNat cleanGap ω.1 (Real.toNNReal_mono hst)

theorem canonicalNu1_rightContinuous (ω : CatastropheOmega) (t : ℝ) :
    ∃ δ > 0, ∀ s ∈ Icc t (t + δ), canonicalNu1 s ω = canonicalNu1 t ω := by
  set k := canonicalNu1 t ω
  have hlt : t < (TauCeti.Probability.arrival cleanGap (k + 1) ω.1 : ℝ) := by
    by_contra hle
    have hle' : (TauCeti.Probability.arrival cleanGap (k + 1) ω.1 : ℝ) ≤ t := not_lt.mp hle
    have ht0 : 0 ≤ t := (NNReal.coe_nonneg _).trans hle'
    have hle_nn : TauCeti.Probability.arrival cleanGap (k + 1) ω.1 ≤ t.toNNReal :=
      (Real.le_toNNReal_iff_coe_le ht0).mpr hle'
    have hk1 : k + 1 ≤ k :=
      (TauCeti.Probability.le_renewalCountNat_iff (tendsto_arrival_cleanGap ω.1)).mpr hle_nn
    omega
  refine ⟨((TauCeti.Probability.arrival cleanGap (k + 1) ω.1 : ℝ) - t) / 2, by linarith,
    fun s hs ↦ ?_⟩
  have hge : k ≤ canonicalNu1 s ω := canonicalNu1_mono ω hs.1
  have hlt_s : s < (TauCeti.Probability.arrival cleanGap (k + 1) ω.1 : ℝ) := by
    linarith [hs.2]
  have hnot : ¬ (k + 1 ≤ canonicalNu1 s ω) := by
    intro hk1
    have harr := (TauCeti.Probability.le_renewalCountNat_iff
      (tendsto_arrival_cleanGap ω.1)).mp hk1
    have hcoe : (TauCeti.Probability.arrival cleanGap (k + 1) ω.1 : ℝ) ≤ max s 0 := by
      simpa [Real.coe_toNNReal'] using (NNReal.coe_le_coe.mpr harr)
    rcases le_total s 0 with hs0 | hs0
    · rw [max_eq_right hs0] at hcoe
      have hpos : (0 : ℝ) < (TauCeti.Probability.arrival cleanGap (k + 1) ω.1 : ℝ) := by
        have h0 : TauCeti.Probability.arrival cleanGap 0 ω.1 <
            TauCeti.Probability.arrival cleanGap (k + 1) ω.1 :=
          strictMono_arrival_cleanGap ω.1 (Nat.succ_pos k)
        simpa using (NNReal.coe_lt_coe.mpr h0)
      linarith
    · rw [max_eq_left hs0] at hcoe
      linarith
  omega

theorem canonicalNu2_of_nonpos (ω : CatastropheOmega) {t : ℝ} (ht : t ≤ 0) :
    canonicalNu2 t ω = 0 := by
  simp [canonicalNu2, Real.toNNReal_of_nonpos ht, renewalCountNat_cleanGap_zero]

theorem canonicalNu2_mono (ω : CatastropheOmega) :
    Monotone (fun t : ℝ ↦ canonicalNu2 t ω) :=
  fun _ _ hst ↦
    TauCeti.Probability.monotone_renewalCountNat cleanGap ω.2.1 (Real.toNNReal_mono hst)

@[simp]
theorem canonicalTau_zero (ω : CatastropheOmega) : canonicalTau 0 ω = 0 := by
  simp [canonicalTau]

theorem canonicalTau_strictMono (ω : CatastropheOmega) :
    StrictMono (fun k : ℕ ↦ canonicalTau k ω) :=
  fun _ _ h ↦ NNReal.coe_lt_coe.mpr (strictMono_arrival_cleanGap ω.2.1 h)

theorem canonicalTau_tendsto_atTop (ω : CatastropheOmega) :
    Tendsto (fun k : ℕ ↦ canonicalTau k ω) atTop atTop :=
  NNReal.tendsto_coe_atTop.2 (tendsto_arrival_cleanGap ω.2.1)

theorem canonicalTau_le_iff_le_canonicalNu2 (ω : CatastropheOmega) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    canonicalTau k ω ≤ t ↔ k ≤ canonicalNu2 t ω := by
  dsimp [canonicalTau, canonicalNu2]
  rw [← Real.le_toNNReal_iff_coe_le ht,
    (TauCeti.Probability.le_renewalCountNat_iff (tendsto_arrival_cleanGap ω.2.1)).symm]

@[simp]
theorem canonicalZeta_zero (m : ℕ) (ω : CatastropheOmega) :
    canonicalZeta 0 m ω = 0 := by
  rfl

theorem canonicalZeta_at_zero {k : ℕ} (hk : 0 < k) (ω : CatastropheOmega) :
    canonicalZeta k 0 ω = -1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  rfl

theorem canonicalZeta_mem_Icc {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (ω : CatastropheOmega) :
    1 ≤ canonicalZeta k m ω ∧ canonicalZeta k m ω ≤ (m : ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  exact cleanEntry_mem_Icc hm (ω.2.2 j m)

theorem measurable_canonicalNu1 (t : ℝ) : Measurable (canonicalNu1 t) :=
  (TauCeti.Probability.measurable_renewalCountNat measurable_cleanGap t.toNNReal).comp
    measurable_fst

theorem measurable_canonicalNu2 (t : ℝ) : Measurable (canonicalNu2 t) :=
  (TauCeti.Probability.measurable_renewalCountNat measurable_cleanGap t.toNNReal).comp
    (measurable_fst.comp measurable_snd)

theorem measurable_canonicalTau (k : ℕ) : Measurable (canonicalTau k) :=
  measurable_coe_nnreal_real.comp
    ((TauCeti.Probability.measurable_arrival measurable_cleanGap k).comp
      (measurable_fst.comp measurable_snd))

theorem measurable_canonicalZeta (k m : ℕ) : Measurable (canonicalZeta k m) := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    exact (Measurable.of_discrete (f := cleanEntry m)).comp
      ((measurable_pi_apply m).comp
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))

/-! ### Distributional and Independence Laws on `(CatastropheOmega, catastropheMeasure)` -/

private abbrev expSeqMeasure (r : ℝ) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure r)

private theorem hasLaw_coe_nnrealExpMeasure {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : ℝ≥0 ↦ (x : ℝ)) (expMeasure (Real.toNNReal r))
      (TauCeti.Probability.nnrealExpMeasure r) := by
  refine ⟨measurable_coe_nnreal_real.aemeasurable, ?_⟩
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal,
    Real.coe_toNNReal r hr.le]
  have hae : ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private theorem hasLaw_rawGap_expSeqMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    HasLaw (fun w : ℕ → ℝ≥0 ↦ (rawGap n w : ℝ)) (expMeasure (Real.toNNReal r))
      (expSeqMeasure r) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have heval : HasLaw (rawGap n) (TauCeti.Probability.nnrealExpMeasure r) (expSeqMeasure r) :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure r) n).hasLaw
  exact (hasLaw_coe_nnrealExpMeasure hr).comp heval

private theorem iIndepFun_rawGap_expSeqMeasure {r : ℝ} (hr : 0 < r) :
    iIndepFun rawGap (expSeqMeasure r) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure r)
    (X := fun _ (x : ℝ≥0) ↦ x) (fun _ ↦ measurable_id)

private theorem ae_goodGapSeq_expSeqMeasure {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂expSeqMeasure r, goodGapSeq w := by
  have hindep := iIndepFun_rawGap_expSeqMeasure hr
  have hlaw := hasLaw_rawGap_expSeqMeasure hr
  have hpos : ∀ᵐ w ∂expSeqMeasure r, ∀ n, 0 < w n := by
    rw [ae_all_iff]
    intro n
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw n)] with w hw
    exact_mod_cast hw
  filter_upwards [hpos,
    TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with w hw1 hw2
  exact ⟨hw1, hw2⟩

private theorem hasLaw_cleanGap_sub_expSeqMeasure {r : ℝ} (hr : 0 < r) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw
      (fun w : ℕ → ℝ≥0 ↦
        TauCeti.Probability.renewalCountNat cleanGap t.toNNReal w -
          TauCeti.Probability.renewalCountNat cleanGap s.toNNReal w)
      (poissonMeasure (Real.toNNReal (r * (t - s)))) (expSeqMeasure r) := by
  have hraw := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure (T := rawGap)
    (fun n ↦ measurable_pi_apply n) (iIndepFun_rawGap_expSeqMeasure hr)
    (hasLaw_rawGap_expSeqMeasure hr) s.toNNReal (t - s).toNNReal
  have hmul : Real.toNNReal r * Real.toNNReal (t - s) = Real.toNNReal (r * (t - s)) :=
    (Real.toNNReal_mul hr.le).symm
  have hadd : s.toNNReal + (t - s).toNNReal = t.toNNReal := by
    rw [← Real.toNNReal_add hs (sub_nonneg.mpr hst), add_sub_cancel]
  rw [hmul, hadd] at hraw
  refine hraw.congr ?_
  filter_upwards [ae_goodGapSeq_expSeqMeasure hr] with w hw
  rw [renewalCountNat_cleanGap_eq_of_good hw t.toNNReal,
    renewalCountNat_cleanGap_eq_of_good hw s.toNNReal]

theorem hasLaw_canonicalNu1_sub {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω : CatastropheOmega ↦ canonicalNu1 t ω - canonicalNu1 s ω)
      (poissonMeasure (Real.toNNReal (alpha * lam / (lam + mu) * (t - s))))
      (catastropheMeasure alpha lam mu) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  exact (hasLaw_cleanGap_sub_expSeqMeasure (by positivity) hs hst).comp
    measurePreserving_fst.hasLaw

theorem hasLaw_canonicalNu2_sub {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω : CatastropheOmega ↦ canonicalNu2 t ω - canonicalNu2 s ω)
      (poissonMeasure (Real.toNNReal (alpha * mu / (lam + mu) * (t - s))))
      (catastropheMeasure alpha lam mu) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  exact (hasLaw_cleanGap_sub_expSeqMeasure (by positivity) hs hst).comp
    (measurePreserving_fst.comp measurePreserving_snd).hasLaw

theorem indepFun_canonicalNu1_sub_canonicalNu2_sub {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu)
    {s t : ℝ} :
    IndepFun (fun ω : CatastropheOmega ↦ canonicalNu1 t ω - canonicalNu1 s ω)
      (fun ω : CatastropheOmega ↦ canonicalNu2 t ω - canonicalNu2 s ω)
      (catastropheMeasure alpha lam mu) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  have hm : Measurable (fun u : ℕ → ℝ≥0 ↦
      TauCeti.Probability.renewalCountNat cleanGap t.toNNReal u -
        TauCeti.Probability.renewalCountNat cleanGap s.toNNReal u) :=
    (TauCeti.Probability.measurable_renewalCountNat measurable_cleanGap t.toNNReal).sub
      (TauCeti.Probability.measurable_renewalCountNat measurable_cleanGap s.toNNReal)
  exact indepFun_prod hm (hm.comp measurable_fst)

theorem canonicalZeta_uniform {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu)
    {k m r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    catastropheMeasure alpha lam mu {ω | canonicalZeta k m ω = (r : ℤ)} =
      ENNReal.ofReal (1 / (m : ℝ)) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  have hlaw : HasLaw (fun ω : CatastropheOmega ↦ ω.2.2 j m)
      (catastropheEntryMeasure m) (catastropheMeasure alpha lam mu) :=
    ((measurePreserving_eval_infinitePi _ m).comp
      ((measurePreserving_eval_infinitePi _ j).comp
        (measurePreserving_snd.comp measurePreserving_snd))).hasLaw
  rw [← catastropheEntryMeasure_cleanEntry_eq hr1 hrm]
  exact hlaw.measure_eq (p := fun z : ℤ ↦ cleanEntry m z = (r : ℤ)) .of_discrete

private theorem iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {g : Ω → Ω'} (hg : MeasurePreserving g P Q)
    {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) (hindep : iIndepFun f Q) :
    iIndepFun (fun i ω ↦ f i (g ω)) P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω ↦ f i (g ω))
    (fun i ↦ (hf i).comp hg.measurable)]
  have hcomp : (fun ω i ↦ f i (g ω)) = (fun y i ↦ f i y) ∘ g := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hf) hg.measurable, hg.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hf).mp hindep]
  congr 1
  funext i
  rw [← Function.comp_def, ← Measure.map_map (hf i) hg.measurable, hg.map_eq]

theorem iIndepFun_canonicalZeta_row {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (m : ℕ) :
    iIndepFun (fun k : ℕ ↦ fun ω : CatastropheOmega ↦ canonicalZeta (k + 1) m ω)
      (catastropheMeasure alpha lam mu) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  have : IsProbabilityMeasure (catastropheMeasure alpha lam mu) :=
    isProbabilityMeasure_catastropheMeasure halpha hlam hmu
  have hrow : iIndepFun (fun k : ℕ ↦ fun z : ℕ → ℕ → ℤ ↦ cleanEntry m (z k m))
      catastropheTableMeasure :=
    iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ Measure.infinitePi (fun m' : ℕ ↦ catastropheEntryMeasure m'))
      (X := fun _ (row : ℕ → ℤ) ↦ cleanEntry m (row m))
      (fun _ ↦ (Measurable.of_discrete (f := cleanEntry m)).comp (measurable_pi_apply m))
  exact iIndepFun_comp_measurePreserving
    (measurePreserving_snd.comp measurePreserving_snd)
    (fun k ↦ (Measurable.of_discrete (f := cleanEntry m)).comp
      ((measurable_pi_apply m).comp (measurable_pi_apply k)))
    hrow

private theorem indepFun_snd_prod {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Ω₂ → α} {B : Ω₂ → β} (hA : Measurable A) (hB : Measurable B)
    (hAB : IndepFun A B ν) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ A p.2) (fun p : Ω₁ × Ω₂ ↦ (p.1, B p.2)) (μ.prod ν) := by
  have : IsProbabilityMeasure (ν.map A) :=
    ⟨by rw [Measure.map_apply hA MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map B) :=
    ⟨by rw [Measure.map_apply hB MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hBA_mp : MeasurePreserving (fun y ↦ (B y, A y)) ν ((ν.map B).prod (ν.map A)) :=
    ⟨hB.prodMk hA, hAB.symm.map_prod_eq_prod_map_map hB.aemeasurable hA.aemeasurable⟩
  have hA_law : HasLaw (fun p : Ω₁ × Ω₂ ↦ A p.2) (ν.map A) (μ.prod ν) :=
    (MeasurePreserving.mk hA rfl).comp_hasLaw measurePreserving_snd.hasLaw
  have hB_law : HasLaw (fun p : Ω₁ × Ω₂ ↦ (p.1, B p.2)) (μ.prod (ν.map B)) (μ.prod ν) :=
    ((MeasurePreserving.id μ).prod (MeasurePreserving.mk hB rfl)).hasLaw
  have hpair : HasLaw (fun p : Ω₁ × Ω₂ ↦ ((p.1, B p.2), A p.2))
      ((μ.prod (ν.map B)).prod (ν.map A)) (μ.prod ν) :=
    ((measurePreserving_prodAssoc μ (ν.map B) (ν.map A)).symm.comp
      ((MeasurePreserving.id μ).prod hBA_mp)).hasLaw
  exact ((indepFun_iff_hasLaw_prodMk_prod hB_law hA_law).mpr hpair).symm

private def historyZeta (k : ℕ) (rows : Fin k → ℕ → ℤ) (j : Fin (k + 1)) (m' : ℕ) : ℤ :=
  if h : j.1 = 0 then 0
  else cleanEntry m' (rows ⟨j.1 - 1, by omega⟩ m')

private theorem historyZeta_eq (k : ℕ) (ω : CatastropheOmega) (j : Fin (k + 1)) (m' : ℕ) :
    historyZeta k (fun i : Fin k ↦ ω.2.2 i.1) j m' = canonicalZeta j.1 m' ω := by
  dsimp [historyZeta]
  rcases j with ⟨_ | i, hi⟩
  · rfl
  · simp [canonicalZeta]

private theorem measurable_historyZeta (k : ℕ) :
    Measurable (historyZeta k) := by
  rw [measurable_pi_iff]
  intro j
  rw [measurable_pi_iff]
  intro m'
  dsimp [historyZeta]
  split_ifs with h
  · exact measurable_const
  · let idx : Fin k := ⟨j.1 - 1, by omega⟩
    exact (Measurable.of_discrete (f := cleanEntry m')).comp
      ((measurable_pi_apply m').comp (measurable_pi_apply idx))

theorem indepFun_canonicalZeta_history {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (k m : ℕ) :
    IndepFun (fun ω : CatastropheOmega ↦ canonicalZeta (k + 1) m ω)
      (fun ω : CatastropheOmega ↦
        ((fun t : ℝ ↦ (canonicalNu1 t ω, canonicalNu2 t ω)),
         (fun j : ℕ ↦ canonicalTau j ω,
          fun (j : Fin (k + 1)) (m' : ℕ) ↦ canonicalZeta j.1 m' ω)))
      (catastropheMeasure alpha lam mu) := by
  have := isProbabilityMeasure_exp_lam halpha hlam hmu
  have := isProbabilityMeasure_exp_mu halpha hlam hmu
  have hrows : iIndepFun (fun n : ℕ ↦ fun z : ℕ → ℕ → ℤ ↦ z n) catastropheTableMeasure :=
    iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ Measure.infinitePi (fun m' : ℕ ↦ catastropheEntryMeasure m'))
      (X := fun _ (row : ℕ → ℤ) ↦ row) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({k} : Set ℕ) (Iio k) := by simp
  have hset := hrows.indepFun_set ({k} : Set ℕ) (Iio k) hdisj (fun n ↦ measurable_pi_apply n)
  let k_mem : ({k} : Set ℕ) := ⟨k, rfl⟩
  let i_mem (i : Fin k) : (Iio k : Set ℕ) := ⟨i.1, i.2⟩
  have htable : IndepFun (fun z : ℕ → ℕ → ℤ ↦ z k)
      (fun z : ℕ → ℕ → ℤ ↦ fun i : Fin k ↦ z i.1) catastropheTableMeasure :=
    hset.comp
      (measurable_pi_apply k_mem)
      (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply (i_mem i))
  have hmA : Measurable (fun z : ℕ → ℕ → ℤ ↦ z k) := measurable_pi_apply k
  have hmB : Measurable (fun z : ℕ → ℕ → ℤ ↦ fun i : Fin k ↦ z i.1) :=
    measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.1
  have hstep1 := indepFun_snd_prod (μ := expSeqMeasure (alpha * mu / (lam + mu)))
    hmA hmB htable
  have hstep2 := indepFun_snd_prod (μ := expSeqMeasure (alpha * lam / (lam + mu)))
    (hmA.comp measurable_snd) (measurable_fst.prodMk (hmB.comp measurable_snd)) hstep1
  let φ : (ℕ → ℤ) → ℤ := fun row ↦ cleanEntry m (row m)
  let ψ : (ℕ → ℝ≥0) × ((ℕ → ℝ≥0) × (Fin k → ℕ → ℤ)) →
      (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) :=
    fun q ↦
      ((fun t : ℝ ↦
        (TauCeti.Probability.renewalCountNat cleanGap t.toNNReal q.1,
         TauCeti.Probability.renewalCountNat cleanGap t.toNNReal q.2.1)),
       (fun j : ℕ ↦ (TauCeti.Probability.arrival cleanGap j q.2.1 : ℝ),
        historyZeta k q.2.2))
  have hφ : Measurable φ :=
    (Measurable.of_discrete (f := cleanEntry m)).comp (measurable_pi_apply m)
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · rw [measurable_pi_iff]
      intro t
      exact ((TauCeti.Probability.measurable_renewalCountNat
          measurable_cleanGap t.toNNReal).comp measurable_fst).prodMk
        ((TauCeti.Probability.measurable_renewalCountNat
          measurable_cleanGap t.toNNReal).comp (measurable_fst.comp measurable_snd))
    · rw [measurable_pi_iff]
      intro j
      exact measurable_coe_nnreal_real.comp
        ((TauCeti.Probability.measurable_arrival measurable_cleanGap j).comp
          (measurable_fst.comp measurable_snd))
    · exact (measurable_historyZeta k).comp (measurable_snd.comp measurable_snd)
  have hcomp := hstep2.comp hφ hψ
  refine hcomp.congr (Eventually.of_forall fun ω ↦ rfl) (Eventually.of_forall fun ω ↦ ?_)
  ext <;> simp [ψ, canonicalNu1, canonicalNu2, canonicalTau, historyZeta_eq]

/-! ### Canonical Uniform Catastrophe Model and Existence Theorem -/

/-- Canonical realization of `UniformCatastropheModel` on
`(CatastropheOmega, catastropheMeasure alpha lam mu)` for any `alpha > 0, lam > 0, mu > 0`
(`cimart.tex:48-71, 299-310`). -/
def canonicalCatastropheModel {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) :
    UniformCatastropheModel CatastropheOmega (catastropheMeasure alpha lam mu) alpha lam mu where
  alpha_pos := halpha
  lam_pos := hlam
  mu_pos := hmu
  isProbabilityMeasure := isProbabilityMeasure_catastropheMeasure halpha hlam hmu
  ν₁ := canonicalNu1
  ν₂ := canonicalNu2
  τ := canonicalTau
  ζ := canonicalZeta
  ν₁_of_nonpos := fun ω _ ht ↦ canonicalNu1_of_nonpos ω ht
  ν₁_mono := canonicalNu1_mono
  ν₁_rightContinuous := canonicalNu1_rightContinuous
  ν₂_of_nonpos := fun ω _ ht ↦ canonicalNu2_of_nonpos ω ht
  ν₂_mono := canonicalNu2_mono
  τ_zero := canonicalTau_zero
  τ_strictMono := canonicalTau_strictMono
  τ_tendsto_atTop := canonicalTau_tendsto_atTop
  τ_le_iff_le_ν₂ := fun ω _ ht k ↦ canonicalTau_le_iff_le_canonicalNu2 ω ht k
  ζ_zero := canonicalZeta_zero
  ζ_at_zero := fun _ hk ω ↦ canonicalZeta_at_zero hk ω
  ζ_mem_Icc := fun _ _ hk hm ω ↦ canonicalZeta_mem_Icc hk hm ω
  measurable_ν₁ := measurable_canonicalNu1
  measurable_ν₂ := measurable_canonicalNu2
  measurable_τ := measurable_canonicalTau
  measurable_ζ := measurable_canonicalZeta
  hasLaw_ν₁_sub := fun _ _ hs hst ↦ hasLaw_canonicalNu1_sub halpha hlam hmu hs hst
  hasLaw_ν₂_sub := fun _ _ hs hst ↦ hasLaw_canonicalNu2_sub halpha hlam hmu hs hst
  indepFun_ν₁_sub_ν₂_sub := fun _ _ _ _ ↦
    indepFun_canonicalNu1_sub_canonicalNu2_sub halpha hlam hmu
  ζ_uniform := fun _ _ _ hk hr1 hrm ↦ canonicalZeta_uniform halpha hlam hmu hk hr1 hrm
  iIndepFun_ζ_row := iIndepFun_canonicalZeta_row halpha hlam hmu
  indepFun_ζ_history := indepFun_canonicalZeta_history halpha hlam hmu

/-- For every choice of positive rate parameters `alpha > 0, lam > 0, mu > 0`, there exists a
probability space `(Ω, P)` carrying a `UniformCatastropheModel Ω P alpha lam mu`. -/
theorem exists_uniformCatastropheModel {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      Nonempty (UniformCatastropheModel Ω P alpha lam mu) :=
  ⟨CatastropheOmega, inferInstance, catastropheMeasure alpha lam mu,
    ⟨canonicalCatastropheModel halpha hlam hmu⟩⟩

end Papers.arxiv_2411_19255
