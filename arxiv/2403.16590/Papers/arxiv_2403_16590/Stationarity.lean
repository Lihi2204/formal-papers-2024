module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2403_16590.Defs

import PaperLib.Probability.Distributions.Frechet
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Causal Solution, Stationarity, and Innovation Scale of Max-ARMA(p, q) Processes

Explicit infinite moving-maximum causal construction for `Max-ARMA(p, q)` processes with Fréchet
innovations, almost-sure Borel–Cantelli convergence, joint finite-set cumulative distribution
formulas, and marginal Fréchet law.

## Main declarations

* `Papers.«arxiv-2403.16590».causalMaxArma`: explicit causal solution
  `⨆ τ : ℕ, gammaSeq hp α β τ * Z (t - τ) ω`.
* `Papers.«arxiv-2403.16590».blockThreshWeight`,
  `Papers.«arxiv-2403.16590».measureReal_forall_causalMaxArma_le`: exact finite-dimensional
  joint CDF of `causalMaxArma` on arbitrary time coordinates and positive thresholds.
* `Papers.«arxiv-2403.16590».hasLaw_causalMaxArma`,
  `Papers.«arxiv-2403.16590».hasLaw_causalMaxArma_of_gammaParam`: Fréchet marginal law of the
  causal construction.

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/marginal.tex` (`\label{Max-ARMA:rmk::gamma}`, `\label{Max-ARMA:eq::gamma}`):
  `causalMaxArma`, `measureReal_forall_causalMaxArma_le`, `hasLaw_causalMaxArma`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Causal Construction and Measurability -/

section CausalDef

/-- Explicit infinite moving-maximum causal candidate for a `Max-ARMA(p, q)` process:
`X_t(ω) = ⨆ τ : ℕ, gammaSeq hp α β τ * Z (t - τ) ω`. -/
noncomputable def causalMaxArma {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (Z : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ⨆ τ : ℕ, gammaSeq hp α β τ * Z (t - τ) ω

/-- Definitional unfolding of `causalMaxArma`. -/
theorem causalMaxArma_def {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (Z : ℤ → Ω → ℝ) :
    causalMaxArma hp α β Z = fun t ω ↦ ⨆ τ : ℕ, gammaSeq hp α β τ * Z (t - τ) ω := by rfl

/-- Pointwise evaluation of `causalMaxArma`. -/
theorem causalMaxArma_apply {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (Z : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    causalMaxArma hp α β Z t ω = ⨆ τ : ℕ, gammaSeq hp α β τ * Z (t - τ) ω := by rfl

private lemma measurable_ciSup_nat {δ : Type*} [MeasurableSpace δ] (f : ℕ → δ → ℝ)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x ↦ ⨆ n : ℕ, f n x) := by
  refine measurable_of_Iic fun a ↦ ?_
  let B : Set δ := ⋃ M : ℕ, ⋂ n : ℕ, {x | f n x ≤ (M : ℝ)}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ (hf n) measurableSet_Iic
  have hB_mem : ∀ x, x ∈ B ↔ BddAbove (Set.range fun n : ℕ ↦ f n x) := fun x ↦ by
    simp only [B, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, BddAbove, Set.Nonempty,
      upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, hM⟩, fun ⟨b, hb⟩ ↦ ⟨⌈b⌉₊, fun n ↦ (hb n).trans (Nat.le_ceil b)⟩⟩
  have hset : (fun x ↦ ⨆ n : ℕ, f n x) ⁻¹' Set.Iic a =
      (B ∩ ⋂ n : ℕ, {x | f n x ≤ a}) ∪ (Bᶜ ∩ {x | (0 : ℝ) ≤ a}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases hx : x ∈ B
    · have hbdd : BddAbove (Set.range fun n : ℕ ↦ f n x) := (hB_mem x).mp hx
      simp [hx, ciSup_le_iff hbdd]
    · have hnbdd : ¬ BddAbove (Set.range fun n : ℕ ↦ f n x) := fun h ↦ hx ((hB_mem x).mpr h)
      have h0 : (⨆ n : ℕ, f n x) = 0 := Real.sSup_of_not_bddAbove hnbdd
      simp [hx, h0]
  rw [hset]
  exact (hB_meas.inter (MeasurableSet.iInter fun n ↦ (hf n) measurableSet_Iic)).union
    (hB_meas.compl.inter (MeasurableSet.const _))

/-- Measurability of `causalMaxArma` when every innovation coordinate `Z t` is measurable. -/
theorem measurable_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (hp : 1 ≤ p)
    (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Z : ℤ → Ω → ℝ}
    (hZ : ∀ t : ℤ, Measurable (Z t)) (t : ℤ) :
    Measurable (causalMaxArma hp α β Z t) :=
  measurable_ciSup_nat _ fun τ ↦ measurable_const.mul (hZ (t - τ))

/-- Almost-everywhere congruence of `causalMaxArma` under a.e.-equal innovations. -/
theorem causalMaxArma_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Z Z' : ℤ → Ω → ℝ}
    (hZ : ∀ s : ℤ, Z s =ᵐ[P] Z' s) (t : ℤ) :
    causalMaxArma hp α β Z t =ᵐ[P] causalMaxArma hp α β Z' t := by
  have hall : ∀ᵐ ω ∂P, ∀ τ : ℕ, Z (t - τ) ω = Z' (t - τ) ω := ae_all_iff.mpr fun τ ↦ hZ (t - τ)
  filter_upwards [hall] with ω hω
  simp only [causalMaxArma_apply]
  congr 1
  ext τ
  rw [hω τ]

/-- Almost-everywhere measurability of `causalMaxArma` when every `Z s` is `AEMeasurable`. -/
theorem aemeasurable_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Z : ℤ → Ω → ℝ}
    (hZ : ∀ s : ℤ, AEMeasurable (Z s) P) (t : ℤ) :
    AEMeasurable (causalMaxArma hp α β Z t) P := by
  let Zmk : ℤ → Ω → ℝ := fun s ↦ (hZ s).mk (Z s)
  have hm : Measurable (causalMaxArma hp α β Zmk t) :=
    measurable_causalMaxArma hp α β (fun s ↦ (hZ s).measurable_mk) t
  have hae : causalMaxArma hp α β Zmk t =ᵐ[P] causalMaxArma hp α β Z t :=
    causalMaxArma_ae_eq hp α β (fun s ↦ (hZ s).ae_eq_mk.symm) t
  exact hm.aemeasurable.congr hae

end CausalDef

/-! ### 2. Borel–Cantelli Convergence and Joint CDF Formula -/

section CausalCDF

private lemma one_sub_exp_neg_le {y : ℝ} : 1 - Real.exp (-y) ≤ y := by
  linarith [Real.add_one_le_exp (-y)]

private lemma measureReal_frechet_mul_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {γ c ε : ℝ}
    (hγ : 0 < γ) (hc : 0 ≤ c) (hε : 0 < ε) (hZ : HasLaw Z (frechetScaleMeasure 1 γ) P) :
    P.real {ω | ε ≤ c * Z ω} ≤ (γ / ε) * c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hempty : {ω | ε ≤ (0 : ℝ) * Z ω} = ∅ := by
      ext ω; simp [hε.not_ge]
    rw [hempty, measureReal_empty, mul_zero]
  · have hset : {ω | ε ≤ c * Z ω} = {ω | ε / c ≤ Z ω} := by
      ext ω
      simp [div_le_iff₀' hc_pos]
    have hle : {ω | ε / c ≤ Z ω} =ᵐ[P] {ω | ε / c < Z ω} := by
      have hnull_real : P.real {ω | Z ω = ε / c} = 0 := by
        rw [hZ.measureReal_eq (p := fun y ↦ y = ε / c) (measurableSet_singleton _)]
        simp [measureReal_def, measure_singleton]
      have hnull : P {ω | Z ω = ε / c} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top P _)).mp hnull_real
      have hne_ae : ∀ᵐ ω ∂P, Z ω ≠ ε / c :=
        ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull)
      filter_upwards [hne_ae] with ω hω
      exact ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hω), le_of_lt⟩
    rw [hset, measureReal_congr hle]
    have hcompl : {ω | ε / c < Z ω} = {ω | Z ω ≤ ε / c}ᶜ := by ext ω; simp
    have hnullm : NullMeasurableSet {ω | Z ω ≤ ε / c} P :=
      hZ.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
    have hIic_eq : (frechetScaleMeasure 1 γ).real {y | y ≤ ε / c} =
        cdf (frechetScaleMeasure 1 γ) (ε / c) := by
      let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
        isProbabilityMeasure_frechetScaleMeasure one_pos hγ
      rw [cdf_eq_real]; rfl
    rw [hcompl, measureReal_compl₀ hnullm, probReal_univ,
      hZ.measureReal_eq (p := fun y ↦ y ≤ ε / c) measurableSet_Iic, hIic_eq,
      cdf_frechetScaleMeasure_of_pos one_pos hγ (div_pos hε hc_pos)]
    have hpow : ((ε / c) / γ) ^ (-(1 : ℝ)) = γ * c / ε := by
      rw [Real.rpow_neg_one]
      field_simp [hγ.ne', hε.ne', hc_pos.ne']
    rw [hpow]
    calc 1 - Real.exp (-(γ * c / ε))
        ≤ γ * c / ε := one_sub_exp_neg_le
      _ = (γ / ε) * c := by ring

private lemma ae_pos_of_hasLaw_frechet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {γ : ℝ}
    (hZ : HasLaw Z (frechetScaleMeasure 1 γ) P) : ∀ᵐ ω ∂P, 0 < Z ω := by
  have hr : P.real {ω | Z ω ≤ 0} = 0 := by
    rw [hZ.measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
    change (frechetScaleMeasure 1 γ).real (Iic 0) = 0
    rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]
  have hz : P {ω | ¬ 0 < Z ω} = 0 := by
    simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hr
  exact ae_iff.mpr hz

/-- Almost surely, the causal series terms `γ_τ * Z (t - τ)` converge to `0` as `τ → ∞`. -/
theorem ae_tendsto_causalMaxArma_terms_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) (t : ℤ) :
    ∀ᵐ ω ∂P, Tendsto (fun τ : ℕ ↦ gammaSeq hp α β τ * Z (t - τ) ω) atTop (𝓝 0) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hpos : ∀ᵐ ω ∂P, ∀ τ : ℕ, 0 < Z (t - τ) ω :=
    ae_all_iff.mpr fun τ ↦ ae_pos_of_hasLaw_frechet (hZ (t - τ))
  have hbc : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ τ in atTop,
      gammaSeq hp α β τ * Z (t - τ) ω < 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    let C : ℝ := γ / (1 / ((k : ℝ) + 1))
    have hC_nn : 0 ≤ C := by positivity
    have hsum : ∑' τ : ℕ, P {ω | 1 / ((k : ℝ) + 1) ≤ gammaSeq hp α β τ * Z (t - τ) ω} ≠ ⊤ := by
      have hbound : ∀ τ : ℕ,
          P {ω | 1 / ((k : ℝ) + 1) ≤ gammaSeq hp α β τ * Z (t - τ) ω} ≤
            ENNReal.ofReal (C * gammaSeq hp α β τ) := fun τ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal
          (measureReal_frechet_mul_ge_le hγ (gammaSeq_nonneg hc τ) hε (hZ (t - τ)))
      have hsumm : Summable fun τ : ℕ ↦ C * gammaSeq hp α β τ :=
        (summable_gammaSeq h).mul_left C
      have htop : (∑' τ : ℕ, ENNReal.ofReal (C * gammaSeq hp α β τ)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ ↦ mul_nonneg hC_nn (gammaSeq_nonneg hc τ)) hsumm]
        exact ENNReal.ofReal_ne_top
      exact ((tsum_le_tsum hbound).trans_lt htop.lt_top).ne
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with ω hω
    simpa [not_le] using hω
  filter_upwards [hpos, ae_all_iff.mpr hbc] with ω hω_pos hω_bc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_bc k)
  refine ⟨N, fun τ hτ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (gammaSeq_nonneg hc τ) (hω_pos τ).le)]
  exact (hN τ hτ).trans hk

/-- Almost surely, `(τ ↦ γ_τ * Z (t - τ) ω)` is bounded above. -/
theorem ae_bddAbove_causalMaxArma_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) (t : ℤ) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (t - τ) ω) := by
  filter_upwards [ae_tendsto_causalMaxArma_terms_zero h hγ hZ t] with ω hω
  exact hω.bddAbove_range

/-- Almost surely, `0 < causalMaxArma hp α β Z t ω`. -/
theorem ae_pos_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) (t : ℤ) :
    ∀ᵐ ω ∂P, 0 < causalMaxArma hp α β Z t ω := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hz0 : ∀ᵐ ω ∂P, 0 < Z t ω := ae_pos_of_hasLaw_frechet (hZ t)
  filter_upwards [ae_bddAbove_causalMaxArma_terms h hγ hZ t, hz0] with ω hbdd hzt
  have hle : gammaSeq hp α β 0 * Z (t - (0 : ℕ)) ω ≤ causalMaxArma hp α β Z t ω :=
    le_ciSup hbdd 0
  rw [gammaSeq_zero, hc.beta_zero, one_mul, Nat.cast_zero, sub_zero] at hle
  exact lt_of_lt_of_le hzt hle

/-- Weight of innovation `Z s` in the finite-coordinate event
`∀ i : Fin n, causalMaxArma (k i) ≤ u i`:
`w(s) = max(0, max_{i : s ≤ k i} γ_{(k i - s).toNat} / u i)`. -/
noncomputable def blockThreshWeight {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (k : Fin n → ℤ) (u : Fin n → ℝ) (s : ℤ) : ℝ :=
  ((Finset.univ.image fun i : Fin n ↦
    if s ≤ k i then gammaSeq hp α β (k i - s).toNat / u i else 0) ∪ {0}).max'
    (by simp)

/-- Definitional unfolding of `blockThreshWeight`. -/
theorem blockThreshWeight_def {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (k : Fin n → ℤ) (u : Fin n → ℝ) (s : ℤ) :
    blockThreshWeight hp α β k u s =
      ((Finset.univ.image fun i : Fin n ↦
        if s ≤ k i then gammaSeq hp α β (k i - s).toNat / u i else 0) ∪ {0}).max'
        (by simp) := by rfl

/-- `blockThreshWeight` is always nonnegative. -/
theorem blockThreshWeight_nonneg {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (k : Fin n → ℤ) (u : Fin n → ℝ) (s : ℤ) :
    0 ≤ blockThreshWeight hp α β k u s :=
  Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self 0))

/-- Individual coordinate upper bound for `blockThreshWeight`. -/
theorem div_le_blockThreshWeight {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (k : Fin n → ℤ) (u : Fin n → ℝ) {s : ℤ} {i : Fin n} (hi : s ≤ k i) :
    gammaSeq hp α β (k i - s).toNat / u i ≤ blockThreshWeight hp α β k u s := by
  refine Finset.le_max' _ _ (Finset.mem_union_left _ ?_)
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
  simp [hi]

/-- Characterization of `blockThreshWeight hp α β k u s ≤ c` for `0 ≤ c`. -/
theorem blockThreshWeight_le_iff {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (k : Fin n → ℤ) (u : Fin n → ℝ) (s : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    blockThreshWeight hp α β k u s ≤ c ↔
      ∀ i : Fin n, s ≤ k i → gammaSeq hp α β (k i - s).toNat / u i ≤ c := by
  constructor
  · intro h i hi
    exact (div_le_blockThreshWeight hp α β k u hi).trans h
  · intro h
    rw [blockThreshWeight_def, Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      split_ifs with hi
      · exact h i hi
      · exact hc
    · rw [Finset.mem_singleton] at hy
      exact hy ▸ hc

/-- Summability of `blockThreshWeight hp α β k u : ℤ → ℝ` under stationarity and positive
thresholds. -/
theorem summable_blockThreshWeight {n p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (k : Fin n → ℤ)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    Summable (blockThreshWeight hp α β k u) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hsingle : ∀ i : Fin n,
      Summable (fun s : ℤ ↦ if s ≤ k i then gammaSeq hp α β (k i - s).toNat / u i else 0) := by
    intro i
    have hnat : Summable (fun τ : ℕ ↦ gammaSeq hp α β τ / u i) :=
      (summable_gammaSeq h).div_const (u i)
    let f : ℕ → ℤ := fun τ ↦ k i - (τ : ℤ)
    have hf_inj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
    have hcomp : Summable ((fun s : ℤ ↦ gammaSeq hp α β (k i - s).toNat / u i) ∘
        (Subtype.val : Set.range f → ℤ)) := by
      refine (Equiv.ofInjective f hf_inj).summable_iff.mp ?_
      refine hnat.congr fun τ ↦ ?_
      have hnat_eq : (k i - (k i - (τ : ℤ))).toNat = τ := by omega
      simp [f]
    have hdom := summable_subtype_iff_indicator.mp hcomp
    refine hdom.congr fun s ↦ ?_
    by_cases hs : s ∈ Set.range f
    · obtain ⟨τ, rfl⟩ := hs
      have hle : k i - (τ : ℤ) ≤ k i := by omega
      simp [f, hle]
    · have hnot : ¬ s ≤ k i := fun hle ↦ hs ⟨(k i - s).toNat, by dsimp [f]; omega⟩
      simp [Set.indicator_of_notMem hs, hnot]
  have hsum_maj : Summable (fun s : ℤ ↦
      ∑ i : Fin n, if s ≤ k i then gammaSeq hp α β (k i - s).toNat / u i else 0) :=
    summable_sum fun i _ ↦ hsingle i
  refine Summable.of_nonneg_of_le (blockThreshWeight_nonneg hp α β k u) (fun s ↦ ?_) hsum_maj
  rw [blockThreshWeight_le_iff hp α β k u s
    (Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact div_nonneg (gammaSeq_nonneg hc _) (hu i).le
      · exact le_rfl)]
  intro i hi
  have hterm := Finset.single_le_sum
    (f := fun j : Fin n ↦ if s ≤ k j then gammaSeq hp α β (k j - s).toNat / u j else 0)
    (fun j _ ↦ by split_ifs <;> [exact div_nonneg (gammaSeq_nonneg hc _) (hu j).le; exact le_rfl])
    (Finset.mem_univ i)
  simpa [hi] using hterm

private lemma measureReal_mul_frechet_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {γ w : ℝ} (hγ : 0 < γ) (hw : 0 ≤ w)
    (hZ : HasLaw Z (frechetScaleMeasure 1 γ) P) :
    P.real {ω | w * Z ω ≤ 1} = Real.exp (-γ * w) := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp
  · have hset : {ω | w * Z ω ≤ 1} = {ω | Z ω ≤ w⁻¹} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by nlinarith [inv_pos.mpr hw_pos, mul_inv_cancel₀ hw_pos.ne'],
        fun h ↦ by nlinarith [mul_inv_cancel₀ hw_pos.ne']⟩
    have hIic : (frechetScaleMeasure 1 γ).real {y | y ≤ w⁻¹} =
        cdf (frechetScaleMeasure 1 γ) w⁻¹ := by
      let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
        isProbabilityMeasure_frechetScaleMeasure one_pos hγ
      rw [cdf_eq_real]
      rfl
    rw [hset, hZ.measureReal_eq (p := fun y ↦ y ≤ w⁻¹) measurableSet_Iic, hIic,
      cdf_frechetScaleMeasure_of_pos one_pos hγ (inv_pos.mpr hw_pos)]
    congr 1
    rw [div_eq_mul_inv, Real.rpow_neg_one, mul_inv, inv_inv, inv_inv]
    ring

private lemma tendsto_sum_Icc_neg_atTop {f : ℤ → ℝ} (hf_nn : ∀ s, 0 ≤ f s) (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f s) atTop (𝓝 (∑' s : ℤ, f s)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨F₀, hF₀⟩ := eventually_atTop.mp (hf.hasSum (Ioi_mem_nhds ha))
    rw [eventually_atTop]
    refine ⟨F₀.sup Int.natAbs, fun N hN ↦ lt_of_lt_of_le (hF₀ F₀ Subset.rfl) ?_⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun _ _ _ ↦ hf_nn _)
    rw [Finset.mem_Icc]
    have hle : s.natAbs ≤ F₀.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hs
    omega
  · exact Eventually.of_forall fun N ↦
      (hf.sum_le_tsum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun s _ ↦ hf_nn s).trans_lt hb

/-- Exact joint finite-dimensional cumulative distribution formula for `causalMaxArma`:
for any finite tuple of integer times `k : Fin n → ℤ` and strictly positive thresholds
`u : Fin n → ℝ`,
`P.real {ω | ∀ i : Fin n, causalMaxArma hp α β Z (k i) ω ≤ u i} = exp (-γ * ∑' s : ℤ, w s)`. -/
theorem measureReal_forall_causalMaxArma_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hind : iIndepFun Z P) (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P)
    {n : ℕ} (k : Fin n → ℤ) {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    P.real {ω | ∀ i : Fin n, causalMaxArma hp α β Z (k i) ω ≤ u i} =
      Real.exp (-γ * ∑' s : ℤ, blockThreshWeight hp α β k u s) := by
  let w := blockThreshWeight hp α β k u
  let Zmk : ℤ → Ω → ℝ := fun s ↦ (hZ s).aemeasurable.mk (Z s)
  have hZmk_ae : ∀ s : ℤ, Z s =ᵐ[P] Zmk s := fun s ↦ (hZ s).aemeasurable.ae_eq_mk
  have hZmk_meas : ∀ s : ℤ, Measurable (Zmk s) := fun s ↦ (hZ s).aemeasurable.measurable_mk
  have hZmk_ind : iIndepFun Zmk P := (iIndepFun_congr hZmk_ae).mp hind
  have hZmk_law : ∀ s : ℤ, HasLaw (Zmk s) (frechetScaleMeasure 1 γ) P :=
    fun s ↦ (hZ s).congr (hZmk_ae s).symm
  have hpos_mk : ∀ᵐ ω ∂P, ∀ s : ℤ, 0 < Zmk s ω :=
    ae_all_iff.mpr fun s ↦ ae_pos_of_hasLaw_frechet (hZmk_law s)
  have hbdd_mk : ∀ᵐ ω ∂P, ∀ i : Fin n,
      BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Zmk (k i - τ) ω) :=
    ae_all_iff.mpr fun i ↦ ae_bddAbove_causalMaxArma_terms h hγ hZmk_law (k i)
  have hc_ae : ∀ i : Fin n, causalMaxArma hp α β Z (k i) =ᵐ[P] causalMaxArma hp α β Zmk (k i) :=
    fun i ↦ causalMaxArma_ae_eq hp α β hZmk_ae (k i)
  have hc_all : ∀ᵐ ω ∂P, ∀ i : Fin n,
      causalMaxArma hp α β Z (k i) ω = causalMaxArma hp α β Zmk (k i) ω :=
    ae_all_iff.mpr hc_ae
  have hev_eq : {ω | ∀ i : Fin n, causalMaxArma hp α β Z (k i) ω ≤ u i} =ᵐ[P]
      ⋂ N : ℕ, {ω | ∀ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w s * Zmk s ω ≤ 1} := by
    filter_upwards [hc_all, hpos_mk, hbdd_mk] with ω hω_eq hω_pos hω_bdd
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hle N s _
      rw [← le_div_iff₀ (hω_pos s),
        blockThreshWeight_le_iff hp α β k u s (div_nonneg one_pos.le (hω_pos s).le)]
      intro i hi
      rw [div_le_div_iff₀ (hu i) (hω_pos s), one_mul]
      have hksub : k i - ((k i - s).toNat : ℤ) = s := by omega
      have hterm : gammaSeq hp α β (k i - s).toNat * Zmk s ω ≤
          causalMaxArma hp α β Zmk (k i) ω := by
        rw [causalMaxArma_apply]
        have hle' := le_ciSup (hω_bdd i) (k i - s).toNat
        rwa [hksub] at hle'
      exact hterm.trans ((hω_eq i) ▸ hle i)
    · intro hN i
      rw [hω_eq i, causalMaxArma_apply, ciSup_le_iff (hω_bdd i)]
      intro τ
      let s : ℤ := k i - (τ : ℤ)
      obtain ⟨N, hNs⟩ : ∃ N : ℕ, s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
        ⟨s.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hws : w s * Zmk s ω ≤ 1 := hN N s hNs
      have hdiv : gammaSeq hp α β τ / u i ≤ w s := by
        have hsle : s ≤ k i := by dsimp [s]; omega
        have hnat : (k i - s).toNat = τ := by dsimp [s]; omega
        simpa [hnat] using div_le_blockThreshWeight hp α β k u hsle
      have hmul := mul_le_mul_of_nonneg_right hdiv (hω_pos s).le
      have hle1 : (gammaSeq hp α β τ / u i) * Zmk s ω ≤ 1 := hmul.trans hws
      rwa [div_mul_eq_mul_div, div_le_one (hu i)] at hle1
  rw [measureReal_congr hev_eq]
  let A : ℕ → Set Ω := fun N ↦ {ω | ∀ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w s * Zmk s ω ≤ 1}
  have hA_meas : ∀ N : ℕ, NullMeasurableSet (A N) P := fun N ↦ by
    have hset : A N = ⋂ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Zmk s ⁻¹' {y | w s * y ≤ 1} := by
      ext ω; simp [A]
    rw [hset]
    refine (MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc (-(N : ℤ)) (N : ℤ)))
      fun s _ ↦ ?_).nullMeasurableSet
    exact ((measurable_const.mul measurable_id) measurableSet_Iic).preimage (hZmk_meas s)
  have hA_anti : Antitone A := fun m n hmn ω hω s hs ↦
    hω s (Finset.Icc_subset_Icc (by omega) (by omega) hs)
  have htend_enn : Tendsto (fun N ↦ P (A N)) atTop (𝓝 (P (⋂ N, A N))) :=
    tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
  have htend_real : Tendsto (fun N ↦ P.real (A N)) atTop (𝓝 (P.real (⋂ N, A N))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp htend_enn
  have hAN_eq : ∀ N : ℕ,
      P.real (A N) = Real.exp (-γ * ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w s) := fun N ↦ by
    have hset : A N = ⋂ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Zmk s ⁻¹' {y | w s * y ≤ 1} := by
      ext ω; simp [A]
    have hbi := hZmk_ind.meas_biInter (S := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (s := fun s ↦ Zmk s ⁻¹' {y | w s * y ≤ 1})
      fun s _ ↦ ⟨{y | w s * y ≤ 1}, (measurable_const.mul measurable_id) measurableSet_Iic, rfl⟩
    rw [measureReal_def, hset, hbi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    have hprod_eq :
        (∏ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), P.real (Zmk s ⁻¹' {y | w s * y ≤ 1})) =
          ∏ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-γ * w s) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      exact measureReal_mul_frechet_le_one hγ (blockThreshWeight_nonneg hp α β k u s)
        (hZmk_law s)
    rw [hprod_eq, ← Real.exp_sum, ← Finset.mul_sum]
  have htend_exp :
      Tendsto (fun N ↦ P.real (A N)) atTop
        (𝓝 (Real.exp (-γ * ∑' s : ℤ, w s))) := by
    simp_rw [hAN_eq]
    have hsum := tendsto_sum_Icc_neg_atTop (blockThreshWeight_nonneg hp α β k u)
      (summable_blockThreshWeight h k hu)
    exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hsum)
  exact tendsto_nhds_unique htend_real htend_exp

/-- Single-coordinate marginal Fréchet law of `causalMaxArma`:
if `Z s ~ frechetScaleMeasure 1 γ`, then
`causalMaxArma hp α β Z t ~ frechetScaleMeasure 1 (γ * ∑' τ, γ_τ)`. -/
theorem hasLaw_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hind : iIndepFun Z P) (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) (t : ℤ) :
    HasLaw (causalMaxArma hp α β Z t)
      (frechetScaleMeasure 1 (γ * ∑' τ : ℕ, gammaSeq hp α β τ)) P := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hm : AEMeasurable (causalMaxArma hp α β Z t) P :=
    aemeasurable_causalMaxArma hp α β (fun s ↦ (hZ s).aemeasurable) t
  have hs_pos : 0 < γ * ∑' τ : ℕ, gammaSeq hp α β τ :=
    mul_pos hγ (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq h))
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 (γ * ∑' τ : ℕ, gammaSeq hp α β τ)) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hs_pos
  let _ : IsProbabilityMeasure (P.map (causalMaxArma hp α β Z t)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine ⟨hm, Measure.eq_of_cdf _ _ <| by
    ext x
    rw [Measure.cdf_map P _ hm]
    change P.real {ω | causalMaxArma hp α β Z t ω ≤ x} = _
    rcases le_or_gt x 0 with hx | hx
    · rw [cdf_frechetScaleMeasure_of_nonpos one_pos hs_pos hx]
      have hnull : P {ω | causalMaxArma hp α β Z t ω ≤ x} = 0 := by
        have hpos := ae_pos_causalMaxArma h hγ hZ t
        rw [ae_iff] at hpos
        exact measure_mono_null (fun ω (hω : causalMaxArma hp α β Z t ω ≤ x) ↦
          not_lt.mpr (le_trans hω hx)) hpos
      simp [Measure.real, hnull]
    · rw [cdf_frechetScaleMeasure_of_pos one_pos hs_pos hx]
      have hset : {ω | causalMaxArma hp α β Z t ω ≤ x} =
          {ω | ∀ i : Fin 1, causalMaxArma hp α β Z ((fun _ ↦ t) i) ω ≤ (fun _ ↦ x) i} := by
        ext ω; simp
      rw [hset, measureReal_forall_causalMaxArma_le h hγ hind hZ (fun _ ↦ t) (fun _ ↦ hx)]
      have hw : ∀ s : ℤ, blockThreshWeight hp α β (fun _ : Fin 1 ↦ t) (fun _ ↦ x) s =
          if s ≤ t then gammaSeq hp α β (t - s).toNat / x else 0 := fun s ↦ by
        refine le_antisymm ?_ ?_
        · rw [blockThreshWeight_le_iff hp α β (fun _ : Fin 1 ↦ t) (fun _ ↦ x) s
            (by split_ifs <;> [exact div_nonneg (gammaSeq_nonneg hc _) hx.le; exact le_rfl])]
          intro _ hi
          simp [hi]
        · split_ifs with hst
          · exact div_le_blockThreshWeight hp α β (fun _ : Fin 1 ↦ t) (fun _ ↦ x) (i := 0) hst
          · exact blockThreshWeight_nonneg hp α β _ _ _
      have hsum : (∑' s : ℤ, blockThreshWeight hp α β (fun _ : Fin 1 ↦ t) (fun _ ↦ x) s) =
          (∑' τ : ℕ, gammaSeq hp α β τ) / x := by
        simp_rw [hw]
        let f : ℕ → ℤ := fun τ ↦ t - (τ : ℤ)
        have hf_inj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
        have hts := ((Equiv.ofInjective f hf_inj).tsum_eq
          (fun s : Set.range f ↦ gammaSeq hp α β (t - s.1).toNat / x)).symm
        have hcongr :
            (fun τ : ℕ ↦ gammaSeq hp α β (t - ((Equiv.ofInjective f hf_inj) τ).1).toNat / x) =
            fun τ : ℕ ↦ gammaSeq hp α β τ / x := by
          ext τ
          simp [Equiv.ofInjective_apply, f]
        rw [hcongr, tsum_subtype (Set.range f) (fun s ↦ gammaSeq hp α β (t - s).toNat / x)] at hts
        have hind_eq : (fun s : ℤ ↦ if s ≤ t then gammaSeq hp α β (t - s).toNat / x else 0) =
            (Set.range f).indicator (fun s ↦ gammaSeq hp α β (t - s).toNat / x) := by
          ext s
          by_cases hs : s ∈ Set.range f
          · obtain ⟨τ, rfl⟩ := hs
            have hle : t - (τ : ℤ) ≤ t := by omega
            simp [f, hle]
          · have hnot : ¬ s ≤ t := fun hle ↦ hs ⟨(t - s).toNat, by dsimp [f]; omega⟩
            simp [Set.indicator_of_notMem hs, hnot]
        rw [hind_eq, hts, tsum_div_const]
      rw [hsum, Real.rpow_neg_one, inv_div]
      congr 1
      ring⟩

/-- When `γ = gammaParam hp α β σ`, `causalMaxArma` has exact marginal distribution
`frechetScaleMeasure 1 σ`. -/
theorem hasLaw_causalMaxArma_of_gammaParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P) (t : ℤ) :
    HasLaw (causalMaxArma hp α β Z t) (frechetScaleMeasure 1 σ) P := by
  have hl := hasLaw_causalMaxArma h (gammaParam_pos h hσ) hind hZ t
  rwa [gammaParam_mul_tsum h σ] at hl

end CausalCDF

end Papers.arxiv_2403_16590
