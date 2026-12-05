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

public import Papers.arxiv_2403_16590.ExtremalDependence
public import Papers.arxiv_2403_16590.ExtremalIndex
public import Papers.arxiv_2403_16590.Identifiability
public import TauCeti.Probability.Distributions.Gumbel.Basic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Simulation of Stationary Max-ARMA(p, q) Processes

Formalization of `Sections/sim.tex` (L1–9, 31–43) and the Gumbel scale in
`Sections/illustration.tex` (L3): `hasLaw_log_of_hasLaw_frechet_unit`, `log_eq_add_log_of_mul`,
`approxGammaParam` and `gammaSeq_eq_sup'_zero_support`, exact `Max-ARMA(1, 0)` simulation
(`forwardMaxArmaOneZero`), general burn-in convergence (`forwardMaxArma`,
`tendsto_burnin_forwardMaxArma_joint_cdf`), and the `m = q - min(p, q)` erratum counterexample
(`counterexample_burnin_min_formula`). See `Papers/arxiv-2403.16590/SimulationExamples.lean` for
Table 1 Series 1–4.

## Source correspondence & errata
* `arXiv:2403.16590v1`: `Sections/sim.tex`,
  `Sections/illustration.tex`.
* Erratum: `sim.tex` L9 (`m ≥ q - min(p, q)` insufficient); see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Gumbel Marginal Scale and Linear Decay -/

section GumbelScale

private lemma ae_pos_frechet_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {γ : ℝ}
    (hX : HasLaw X (frechetScaleMeasure 1 γ) P) : ∀ᵐ ω ∂P, 0 < X ω := by
  have hr : P.real {ω | X ω ≤ 0} = 0 := by
    rw [hX.measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
    change (frechetScaleMeasure 1 γ).real (Iic 0) = 0
    rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]
  exact ae_iff.mpr
    (by simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hr)

/-- If `X` has unit Fréchet law, then `fun ω ↦ Real.log (X ω)` has Gumbel law `(0, 1)`. -/
theorem hasLaw_log_of_hasLaw_frechet_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (frechetScaleMeasure 1 1) P) :
    HasLaw (fun ω ↦ Real.log (X ω)) (TauCeti.Probability.gumbelMeasure 0 1) P := by
  have hm := Real.measurable_log.comp_aemeasurable hX.aemeasurable
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 1) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (P.map fun ω ↦ Real.log (X ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine ⟨hm, Measure.eq_of_cdf _ _ <| by
    ext x
    change cdf (Measure.map (Real.log ∘ X) P) x = cdf (TauCeti.Probability.gumbelMeasure 0 1) x
    rw [Measure.cdf_map P _ hm, TauCeti.Probability.cdf_gumbelMeasure_eq one_pos 0 x]
    have hae : {ω | Real.log (X ω) ≤ x} =ᵐ[P] {ω | X ω ≤ Real.exp x} :=
      (ae_pos_frechet_of_hasLaw hX).mono fun ω hω ↦ Real.log_le_iff_le_exp hω
    change P.real {ω | Real.log (X ω) ≤ x} = _
    rw [measureReal_congr hae, hX.measureReal_eq (p := fun y ↦ y ≤ Real.exp x) measurableSet_Iic]
    change (frechetScaleMeasure 1 1).real (Set.Iic (Real.exp x)) = _
    rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos one_pos (Real.exp_pos x),
      div_one, Real.rpow_neg_one, ← Real.exp_neg, sub_zero, div_one]⟩

/-- Multiplication by a positive decay `a` becomes `+ Real.log a` on Gumbel scale. -/
theorem log_eq_add_log_of_mul {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log (a * x) = Real.log x + Real.log a := by
  rw [Real.log_mul ha.ne' hx.ne', add_comm]

end GumbelScale

/-! ### 2. Truncated Gamma Approximation and Positive-Support Index Restriction -/

section TruncatedGamma

/-- Finite truncation approximation `γ^(N) = σ * (∑_{τ=0}^N γ_τ)⁻¹` (`Sections/sim.tex` L5). -/
noncomputable def approxGammaParam {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (σ : ℝ) (N : ℕ) : ℝ := σ * (partialGammaSum hp α β N)⁻¹

/-- Definitional unfolding of `approxGammaParam`. -/
theorem approxGammaParam_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (σ : ℝ) (N : ℕ) : approxGammaParam hp α β σ N = σ * (partialGammaSum hp α β N)⁻¹ := by rfl

/-- Under `IsMaxArmaCoeffs`, every partial sum `partialGammaSum hp α β N` is at least `1`. -/
theorem one_le_partialGammaSum {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) (N : ℕ) : 1 ≤ partialGammaSum hp α β N := by
  rw [partialGammaSum_def]
  have h0 := Finset.single_le_sum (fun τ _ ↦ gammaSeq_nonneg hc τ)
    (Finset.mem_range.mpr (Nat.succ_pos N))
  rwa [gammaSeq_zero, hc.beta_zero] at h0

/-- Under `IsMaxArmaCoeffs` and `0 < σ`, `approxGammaParam hp α β σ N` is strictly positive. -/
theorem approxGammaParam_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    0 < approxGammaParam hp α β σ N :=
  (approxGammaParam_def hp α β σ N).symm ▸
    mul_pos hσ (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_partialGammaSum hc N)))

/-- Convergence of `approxGammaParam hp α β σ N` to `gammaParam hp α β σ` as `N → ∞`. -/
theorem tendsto_approxGammaParam {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (σ : ℝ) :
    Tendsto (approxGammaParam hp α β σ) atTop (𝓝 (gammaParam hp α β σ)) := by
  have hsum : Tendsto (partialGammaSum hp α β) atTop (𝓝 (∑' τ : ℕ, gammaSeq hp α β τ)) := by
    simp_rw [funext (partialGammaSum_def hp α β)]
    exact (summable_gammaSeq h).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [show approxGammaParam hp α β σ = fun N ↦ σ * (partialGammaSum hp α β N)⁻¹ from
    funext (approxGammaParam_def hp α β σ), gammaParam_def]
  exact (hsum.inv₀ (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq h)).ne').const_mul σ

private lemma tsum_pow_div_nat_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun k : ℕ ↦ r ^ (k / p)) ∧ ∑' k : ℕ, r ^ (k / p) = (p : ℝ) / (1 - r) := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (N * p), r ^ (k / p) =
      (p : ℝ) * ∑ m ∈ Finset.range N, r ^ m := fun N ↦ by
    induction N with
    | zero => simp
    | succ n ihn =>
      rw [Nat.succ_mul, Finset.sum_range_add, ihn, Finset.sum_range_succ]
      have hc : ∑ j ∈ Finset.range p, r ^ ((n * p + j) / p) = ∑ _ ∈ Finset.range p, r ^ n :=
        Finset.sum_congr rfl fun j hj ↦ by rw [show (n * p + j) / p = n from by
          rw [Nat.mul_comm n p, Nat.mul_add_div hp,
            Nat.div_eq_of_lt (Finset.mem_range.mp hj), add_zero]]
      rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hsum : Summable (fun k : ℕ ↦ r ^ (k / p)) := summable_of_sum_range_le
    (fun _ ↦ pow_nonneg hr0 _) (c := (p : ℝ) * ∑' m : ℕ, r ^ m) fun N ↦
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_right N hp))
        fun _ _ _ ↦ pow_nonneg hr0 _).trans_eq (hpart N)).trans (mul_le_mul_of_nonneg_left
        (hgeo.sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hr0 _) (Nat.cast_nonneg p))
  have ht1 := hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_right n hp)⟩)
  simp only [Function.comp_def, hpart] at ht1
  exact ⟨hsum, tendsto_nhds_unique ht1 (by simpa [tsum_geometric_of_lt_one hr0 hr1,
    ← div_eq_mul_inv] using hgeo.hasSum.tendsto_sum_nat.const_mul (p : ℝ))⟩

/-- Quantitative geometric tail bound on `∑' τ, γ_τ - partialGammaSum` for `q ≤ N + 1`. -/
theorem tsum_gammaSeq_sub_partialGammaSum_le {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {N : ℕ} (hNq : q ≤ N + 1) :
    (∑' τ : ℕ, gammaSeq hp α β τ) - partialGammaSum hp α β N ≤
      betaMax β * ((p : ℝ) / (1 - alphaMax hp α)) * (alphaMax hp α) ^ ((N + 1 - q) / p) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1; set r := alphaMax hp α
  obtain ⟨hpow_sum, hpow_tsum⟩ := tsum_pow_div_nat_eq r hc.alphaMax_pos.le h.alphaMax_lt_one hp
  have hsplit := (summable_gammaSeq h).sum_add_tsum_nat_add (N + 1)
  rw [show (∑' τ : ℕ, gammaSeq hp α β τ) - partialGammaSum hp α β N =
      ∑' k : ℕ, gammaSeq hp α β (k + (N + 1)) from by rw [partialGammaSum_def]; linarith]
  refine (((summable_gammaSeq h).comp_injective (add_left_injective (N + 1))).tsum_le_tsum
    (fun k ↦ ?_) (hpow_sum.mul_left (betaMax β * r ^ ((N + 1 - q) / p)))).trans_eq
    (by rw [tsum_mul_left, hpow_tsum]; ring)
  have hdiv : (N + 1 - q) / p + k / p ≤ (k + (N + 1) - q) / p := (Nat.le_div_iff_mul_le hp).mpr
    (by have := Nat.div_mul_le_self (N + 1 - q) p; have := Nat.div_mul_le_self k p
        rw [Nat.add_mul]; omega)
  exact (gammaSeq_le_betaMax_mul_pow h _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hc.alphaMax_pos.le h.alphaMax_lt_one.le hdiv) hc.betaMax_pos.le).trans_eq
    (by rw [pow_add]; ring))

/-- Subset of `maxArmaIndexSet p q τ` with `a_i = 0` whenever `α_i = 0` (`sim.tex` L7). -/
noncomputable def maxArmaPosSupportSet {p : ℕ} (α : Fin p → ℝ) (q τ : ℕ) :
    Finset (Fin (q + 1) × (Fin p → Fin (τ + 1))) := by
  classical exact (maxArmaIndexSet p q τ).filter (fun ja ↦ ∀ i : Fin p, α i = 0 → (ja.2 i).1 = 0)

/-- Membership criterion for `maxArmaPosSupportSet`. -/
@[simp] theorem mem_maxArmaPosSupportSet {p q τ : ℕ} {α : Fin p → ℝ}
    {ja : Fin (q + 1) × (Fin p → Fin (τ + 1))} :
    ja ∈ maxArmaPosSupportSet α q τ ↔
      ja ∈ maxArmaIndexSet p q τ ∧ ∀ i : Fin p, α i = 0 → (ja.2 i).1 = 0 := by
  classical simp [maxArmaPosSupportSet]

/-- On `maxArmaPosSupportSet`, the product over `Fin p` equals that over `{i | α i ≠ 0}`. -/
theorem prod_eq_prod_filter_ne_zero_of_mem {p q τ : ℕ} {α : Fin p → ℝ}
    {ja : Fin (q + 1) × (Fin p → Fin (τ + 1))} (hja : ja ∈ maxArmaPosSupportSet α q τ)
    [DecidablePred fun i : Fin p ↦ α i ≠ 0] :
    (∏ i : Fin p, α i ^ (ja.2 i).1) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ α i ≠ 0), α i ^ (ja.2 i).1 := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin p ↦ α i ≠ 0)
    (fun i ↦ α i ^ (ja.2 i).1),
    Finset.prod_eq_one (s := Finset.univ.filter fun i : Fin p ↦ ¬ α i ≠ 0) fun i hi ↦ by
      rw [(mem_maxArmaPosSupportSet.mp hja).2 i (not_ne_iff.mp (Finset.mem_filter.mp hi).2),
        pow_zero], mul_one]

/-- When `maxArmaPosSupportSet` is nonempty, restricting `gammaSeq` to it preserves the sup. -/
theorem gammaSeq_eq_sup'_zero_support {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (τ : ℕ)
    (hne : (maxArmaPosSupportSet α q τ).Nonempty) :
    gammaSeq hp α β τ = (maxArmaPosSupportSet α q τ).sup' hne
      (fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun ja hja ↦
    le_gammaSeq_of_mem hp α β (mem_maxArmaPosSupportSet.mp hja).1)
  rw [gammaSeq_def, Finset.sup'_le_iff]; intro ja hja
  by_cases hsup : ∀ i : Fin p, α i = 0 → (ja.2 i).1 = 0
  · exact Finset.le_sup' (f := fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1)
      (mem_maxArmaPosSupportSet.mpr ⟨hja, hsup⟩)
  · push Not at hsup; obtain ⟨i, hi0, hine⟩ := hsup; obtain ⟨ja₀, hja₀⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi0, zero_pow hine]), mul_zero]
    exact (mul_nonneg (hc.beta_nonneg ja₀.1)
      (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hc.alpha_nonneg k) _)).trans
      (Finset.le_sup' (f := fun ja ↦ β ja.1 * ∏ k : Fin p, α k ^ (ja.2 k).1) hja₀)

/-- Positive-support restriction identity handling both nonempty and empty feasible sets. -/
theorem gammaSeq_eq_ite_sup'_zero_support {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (τ : ℕ) :
    gammaSeq hp α β τ =
      if hne : (maxArmaPosSupportSet α q τ).Nonempty then
        (maxArmaPosSupportSet α q τ).sup' hne (fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1)
      else 0 := by
  split_ifs with hne
  · exact gammaSeq_eq_sup'_zero_support hc τ hne
  · refine le_antisymm ?_ (gammaSeq_nonneg hc τ)
    rw [gammaSeq_def, Finset.sup'_le_iff]; intro ja hja
    have hnot : ¬ ∀ i : Fin p, α i = 0 → (ja.2 i).1 = 0 :=
      fun hsup ↦ hne ⟨ja, mem_maxArmaPosSupportSet.mpr ⟨hja, hsup⟩⟩
    push Not at hnot; obtain ⟨i, hi0, hine⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi0, zero_pow hine]), mul_zero]

/-- Whenever `0 < α_1`, `maxArmaPosSupportSet α q τ` is nonempty for every lag `τ`. -/
theorem maxArmaPosSupportSet_nonempty_of_alpha_fst_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    (hα0 : 0 < α ⟨0, hp⟩) (τ : ℕ) : (maxArmaPosSupportSet α q τ).Nonempty := by
  let a0 : Fin p → Fin (τ + 1) := fun i ↦ if i.1 = 0 then ⟨τ, Nat.lt_succ_self τ⟩ else 0
  have hsum : ∑ i : Fin p, (i.1 + 1) * (a0 i).1 = τ := by
    rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
    · simp [a0]
    · exact fun i _ hi ↦ by simp [a0, show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine ⟨(0, a0), mem_maxArmaPosSupportSet.mpr
    ⟨mem_maxArmaIndexSet.mpr (by simpa using hsum), fun i hi0 ↦ ?_⟩⟩
  by_cases h0 : i.1 = 0
  · exact absurd ((Fin.ext h0 : i = ⟨0, hp⟩) ▸ hi0) hα0.ne'
  · simp [a0, h0]

end TruncatedGamma

/-! ### 3. Exact Simulation of Stationary Max-ARMA(1, 0) Processes -/

section ExactOneZero

private lemma measureReal_frechet_le_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w)
    (hY : HasLaw Y (frechetScaleMeasure 1 γ) P) : P.real {ω | Y ω ≤ w⁻¹} = Real.exp (-γ * w) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hγ
  rw [hY.measureReal_eq (p := fun y ↦ y ≤ w⁻¹) measurableSet_Iic]
  change (frechetScaleMeasure 1 γ).real (Set.Iic w⁻¹) = _
  rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos hγ (inv_pos.mpr hw),
    Real.rpow_neg_one, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]; congr 1; ring

private lemma measureReal_iInter_Iic_frechet {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    {γ w : ι → ℝ} (hγ : ∀ i, 0 < γ i) (hw : ∀ i, 0 < w i)
    (hY : ∀ i, HasLaw (Y i) (frechetScaleMeasure 1 (γ i)) P) :
    P.real (⋂ i : ι, Y i ⁻¹' Set.Iic (w i)⁻¹) = Real.exp (-∑ i : ι, γ i * w i) := by
  let Ymk : ι → Ω → ℝ := fun i ↦ (hY i).aemeasurable.mk (Y i)
  have hae : ∀ i, Y i =ᵐ[P] Ymk i := fun i ↦ (hY i).aemeasurable.ae_eq_mk
  have hset : (⋂ i : ι, Y i ⁻¹' Set.Iic (w i)⁻¹) =ᵐ[P] ⋂ i : ι, Ymk i ⁻¹' Set.Iic (w i)⁻¹ :=
    (ae_all_iff.mpr hae).mono fun ω hω ↦ by
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      exact forall_congr' fun i ↦ by rw [hω i]
  have hinter := ((iIndepFun_congr hae).mp hind).meas_biInter (S := Finset.univ)
    (s := fun i : ι ↦ Ymk i ⁻¹' Set.Iic (w i)⁻¹) fun i _ ↦
      ⟨Set.Iic (w i)⁻¹, measurableSet_Iic, rfl⟩
  rw [measureReal_congr hset, measureReal_def,
    show P (⋂ i : ι, Ymk i ⁻¹' Set.Iic (w i)⁻¹) = ∏ i : ι, P (Ymk i ⁻¹' Set.Iic (w i)⁻¹) by
      simpa using hinter, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, show ∀ i : ι, P.real (Ymk i ⁻¹' Set.Iic (w i)⁻¹) =
      Real.exp (-γ i * w i) from fun i ↦
    measureReal_frechet_le_inv (hγ i) (hw i) ((hY i).congr (hae i).symm),
    ← Real.exp_sum, neg_mul, Finset.sum_neg_distrib]

/-- Forward `Max-ARMA(1, 0)` simulation (`sim.tex` L1): `X_0 = X₁`,
`X_{n+1} = max (α * X_n) (Z_{n+1})`. -/
def forwardMaxArmaOneZero {Ω : Type*} (α : ℝ) (X₁ : Ω → ℝ) (Z : ℤ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => X₁
  | n + 1 => fun ω ↦ max (α * forwardMaxArmaOneZero α X₁ Z n ω) (Z (n + 1 : ℤ) ω)

/-- Evaluation of `forwardMaxArmaOneZero` at `0`. -/
@[simp] theorem forwardMaxArmaOneZero_zero {Ω : Type*} (α : ℝ) (X₁ : Ω → ℝ)
    (Z : ℤ → Ω → ℝ) : forwardMaxArmaOneZero α X₁ Z 0 = X₁ := by rfl

/-- Recursive step of `forwardMaxArmaOneZero` at `n + 1`. -/
theorem forwardMaxArmaOneZero_succ {Ω : Type*} (α : ℝ) (X₁ : Ω → ℝ) (Z : ℤ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : forwardMaxArmaOneZero α X₁ Z (n + 1) ω =
      max (α * forwardMaxArmaOneZero α X₁ Z n ω) (Z (n + 1 : ℤ) ω) := by rfl

/-- Measurability of `forwardMaxArmaOneZero` when `X₁` and `Z` are measurable. -/
theorem measurable_forwardMaxArmaOneZero {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    {X₁ : Ω → ℝ} {Z : ℤ → Ω → ℝ} (hX₁ : Measurable X₁) (hZ : ∀ s : ℤ, Measurable (Z s))
    (n : ℕ) : Measurable (forwardMaxArmaOneZero α X₁ Z n) := by
  induction n with
  | zero => exact hX₁
  | succ n ih => exact (measurable_const.mul ih).max (hZ (n + 1 : ℤ))

/-- Congruence of `forwardMaxArmaOneZero` under a.e.-equal inputs. -/
theorem forwardMaxArmaOneZero_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (α : ℝ)
    {X₁ X₁' : Ω → ℝ} {Z Z' : ℤ → Ω → ℝ} (hX₁ : X₁ =ᵐ[P] X₁')
    (hZ : ∀ s : ℤ, Z s =ᵐ[P] Z' s) (n : ℕ) :
    forwardMaxArmaOneZero α X₁ Z n =ᵐ[P] forwardMaxArmaOneZero α X₁' Z' n := by
  induction n with
  | zero => exact hX₁
  | succ n ih => filter_upwards [ih, hZ (n + 1 : ℤ)] with ω h1 h2; simp [h1, h2,
      forwardMaxArmaOneZero_succ]

/-- `AEMeasurable` regularity of `forwardMaxArmaOneZero`. -/
theorem aemeasurable_forwardMaxArmaOneZero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℝ) {X₁ : Ω → ℝ} {Z : ℤ → Ω → ℝ} (hX₁ : AEMeasurable X₁ P)
    (hZ : ∀ k : ℕ, 1 ≤ k → AEMeasurable (Z (k : ℤ)) P) (n : ℕ) :
    AEMeasurable (forwardMaxArmaOneZero α X₁ Z n) P := by
  induction n with
  | zero => exact hX₁
  | succ n ih => exact (aemeasurable_const.mul ih).max (hZ (n + 1) (Nat.succ_pos n))

private lemma pow_mul_coord_le_forwardMaxArmaOneZero {Ω : Type*} {α : ℝ} (hα : 0 ≤ α)
    (X₁ : Ω → ℝ) (Z : ℤ → Ω → ℝ) (ω : Ω) {k i : ℕ} (hki : k ≤ i) :
    α ^ (i - k) * (if k = 0 then X₁ ω else Z (k : ℤ) ω) ≤
      forwardMaxArmaOneZero α X₁ Z i ω := by
  induction i with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hki with rfl | hlt
    · simp [forwardMaxArmaOneZero_succ]
    · rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ', mul_assoc,
        forwardMaxArmaOneZero_succ]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (ih (Nat.lt_succ_iff.mp hlt)) hα)

private lemma forwardMaxArmaOneZero_le_of_bound {Ω : Type*} {α : ℝ} (hα : 0 ≤ α)
    (X₁ : Ω → ℝ) (Z : ℤ → Ω → ℝ) (ω : Ω) (m : ℕ) (u : Fin (m + 1) → ℝ)
    (hb : ∀ k i : Fin (m + 1), k.1 ≤ i.1 →
      α ^ (i.1 - k.1) * (if k.1 = 0 then X₁ ω else Z (k.1 : ℤ) ω) ≤ u i) :
    ∀ i : Fin (m + 1), forwardMaxArmaOneZero α X₁ Z i.1 ω ≤ u i := by
  have hstrong : ∀ r : Fin (m + 1), ∀ j : ℕ, j ≤ r.1 →
      α ^ (r.1 - j) * forwardMaxArmaOneZero α X₁ Z j ω ≤ u r := fun r j hj ↦ by
    induction j with
    | zero => simpa using hb ⟨0, Nat.succ_pos m⟩ r (Nat.zero_le r.1)
    | succ j ih =>
      rw [forwardMaxArmaOneZero_succ, mul_max_of_nonneg _ _ (pow_nonneg hα _)]
      refine max_le ?_ (hb ⟨j + 1, lt_of_le_of_lt hj r.2⟩ r hj)
      rw [← mul_assoc, ← pow_succ, show r.1 - (j + 1) + 1 = r.1 - j by omega]
      exact ih (Nat.le_of_succ_le hj)
  intro i; simpa using hstrong i i.1 le_rfl

private lemma isStationary_one_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStationaryMaxArmaCoeffs (le_refl 1) ![α] ![1] :=
  (isStationaryMaxArmaCoeffs_iff _ _ _).mpr ⟨(isMaxArmaCoeffs_iff _ _ _).mpr
    ⟨fun i ↦ by fin_cases i; exact hα0.le, hα0, rfl, fun j ↦ by fin_cases j; exact zero_le_one,
      one_pos⟩, fun i ↦ by fin_cases i; exact hα1⟩

/-- **Exact `Max-ARMA(1, 0)` simulation (`Sections/sim.tex` L1)**: starting from
`X₁ ~ frechetScaleMeasure 1 1` independent of i.i.d. `Z_k ~ frechetScaleMeasure 1 (1 - α)`
(`k ≥ 1`), `forwardMaxArmaOneZero` realizes the exact stationary joint CDF. -/
theorem measureReal_forall_forwardMaxArmaOneZero_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X₁ : Ω → ℝ} {Z : ℤ → Ω → ℝ} (hX₁ : HasLaw X₁ (frechetScaleMeasure 1 1) P)
    (hind : iIndepFun (fun k : ℕ ↦ if k = 0 then X₁ else Z (k : ℤ)) P)
    (hZ : ∀ k : ℕ, 1 ≤ k → HasLaw (Z (k : ℤ)) (frechetScaleMeasure 1 (1 - α)) P)
    (m : ℕ) {u : Fin (m + 1) → ℝ} (hu : ∀ i, 0 < u i) :
    P.real {ω | ∀ i : Fin (m + 1), forwardMaxArmaOneZero α X₁ Z i.1 ω ≤ u i} =
      Real.exp (-gammaParam (le_refl 1) ![α] ![1] 1 *
        ∑' s : ℤ, blockThreshWeight (le_refl 1) ![α] ![1]
          (fun i : Fin (m + 1) ↦ (i.1 : ℤ)) u s) := by
  let W : ℕ → Ω → ℝ := fun k ↦ if k = 0 then X₁ else Z (k : ℤ)
  have hW_law : ∀ k : ℕ, HasLaw (W k) (frechetScaleMeasure 1 (if k = 0 then 1 else 1 - α)) P :=
    fun k ↦ by rcases Nat.eq_zero_or_pos k with rfl | hk <;>
      [simpa [W] using hX₁; simpa [W, hk.ne'] using hZ k hk]
  let w₁ : Fin (m + 1) → ℝ := fun k ↦
    (Finset.univ.filter (fun i : Fin (m + 1) ↦ k.1 ≤ i.1)).sup'
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ (fun i ↦ α ^ (i.1 - k.1) / u i)
  have hw₁_pos : ∀ k : Fin (m + 1), 0 < w₁ k := fun k ↦ by
    have hs := Finset.le_sup' (f := fun i : Fin (m + 1) ↦ α ^ (i.1 - k.1) / u i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩)
    rw [Nat.sub_self, pow_zero, one_div] at hs; exact lt_of_lt_of_le (inv_pos.mpr (hu k)) hs
  have hset : {ω | ∀ i : Fin (m + 1), forwardMaxArmaOneZero α X₁ Z i.1 ω ≤ u i} =
      ⋂ k : Fin (m + 1), W k.1 ⁻¹' Set.Iic (w₁ k)⁻¹ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    have hW_eval (k : ℕ) : W k ω = if k = 0 then X₁ ω else Z (k : ℤ) ω := by
      dsimp only [W]; split_ifs <;> rfl
    refine ⟨fun h i ↦ ?_, fun h ↦
      forwardMaxArmaOneZero_le_of_bound hα0.le X₁ Z ω m u fun k i hki ↦ ?_⟩
    · rw [← one_div, le_div_iff₀ (hw₁_pos i), mul_comm]
      rcases le_or_gt (W i.1 ω) 0 with hW0 | hWpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (hw₁_pos i).le hW0).trans zero_le_one
      · refine (le_div_iff₀ hWpos).mp (Finset.sup'_le _ _ fun j hj ↦ ?_)
        rw [le_div_iff₀ hWpos, div_mul_eq_mul_div, div_le_one (hu j), hW_eval]
        exact (pow_mul_coord_le_forwardMaxArmaOneZero hα0.le X₁ Z ω
          (Finset.mem_filter.mp hj).2).trans (h j)
    · have hdiv : α ^ (i.1 - k.1) / u i ≤ w₁ k := Finset.le_sup'
        (f := fun j : Fin (m + 1) ↦ α ^ (j.1 - k.1) / u j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩)
      rw [← hW_eval]
      rcases le_or_gt (W k.1 ω) 0 with hW0 | hWpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hα0.le _) hW0).trans (hu i).le
      · have hmul := mul_le_mul hdiv (h k) hWpos.le (hw₁_pos k).le
        rwa [mul_inv_cancel₀ (hw₁_pos k).ne', div_mul_eq_mul_div, div_le_one (hu i)] at hmul
  have hprob : P.real {ω | ∀ i : Fin (m + 1), forwardMaxArmaOneZero α X₁ Z i.1 ω ≤ u i} =
      Real.exp (-(w₁ 0 + (1 - α) * ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), w₁ k)) := by
    rw [hset, measureReal_iInter_Iic_frechet (hind.precomp Fin.val_injective)
      (fun _ ↦ by split_ifs <;> linarith) hw₁_pos (fun k ↦ hW_law k.1),
      ← Finset.add_sum_erase Finset.univ (fun k : Fin (m + 1) ↦
        (if k.1 = 0 then (1 : ℝ) else 1 - α) * w₁ k) (Finset.mem_univ 0),
      show ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (if k.1 = 0 then (1 : ℝ) else 1 - α) * w₁ k =
          (1 - α) * ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), w₁ k from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
          simp [show k.1 ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)]]
    simp only [Fin.val_zero, ↓reduceIte, one_mul]
  have hstat := isStationary_one_zero hα0 hα1
  let wt := blockThreshWeight (le_refl 1) ![α] ![1] (fun i : Fin (m + 1) ↦ (i.1 : ℤ)) u
  have hwt_pos : ∀ k : Fin (m + 1), wt (k.1 : ℤ) = w₁ k := fun k ↦ le_antisymm
    ((blockThreshWeight_le_iff _ _ _ _ _ _ (hw₁_pos k).le).mpr fun i hi ↦ by
      rw [show gammaSeq (le_refl 1) ![α] ![1] ((i.1 : ℤ) - (k.1 : ℤ)).toNat = α ^ (i.1 - k.1) by
        rw [gammaSeq_one_zero rfl]; congr 2; omega]
      exact Finset.le_sup' (f := fun j : Fin (m + 1) ↦ α ^ (j.1 - k.1) / u j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩))
    (Finset.sup'_le _ _ fun i hi ↦ by
      have hle := div_le_blockThreshWeight (le_refl 1) ![α] ![1]
        (fun j : Fin (m + 1) ↦ (j.1 : ℤ)) u (Int.ofNat_le.mpr (Finset.mem_filter.mp hi).2)
      rwa [gammaSeq_one_zero rfl, show ((i.1 : ℤ) - (k.1 : ℤ)).toNat = i.1 - k.1 by omega] at hle)
  have hwt_neg : ∀ r : ℕ, wt (-((r : ℤ) + 1)) = α ^ (r + 1) * w₁ 0 := fun r ↦ by
    have hidx : ∀ i : Fin (m + 1), gammaSeq (le_refl 1) ![α] ![1]
        ((i.1 : ℤ) - -((r : ℤ) + 1)).toNat = α ^ (r + 1) * α ^ (i.1 - (0 : Fin (m + 1)).1) :=
      fun i ↦ by rw [gammaSeq_one_zero rfl, ← pow_add]; congr 2; simp; omega
    refine le_antisymm ((blockThreshWeight_le_iff _ _ _ _ _ _
      (mul_nonneg (pow_nonneg hα0.le _) (hw₁_pos 0).le)).mpr fun i _ ↦ by
        rw [hidx i, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (Finset.le_sup'
          (f := fun j : Fin (m + 1) ↦ α ^ (j.1 - (0 : Fin (m + 1)).1) / u j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.zero_le _⟩)) (pow_nonneg hα0.le _)) (by
      rw [mul_comm, ← le_div_iff₀ (pow_pos hα0 (r + 1))]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [le_div_iff₀ (pow_pos hα0 (r + 1)), div_mul_eq_mul_div, mul_comm (α ^ _), ← hidx i]
      exact div_le_blockThreshWeight (le_refl 1) ![α] ![1]
        (fun j : Fin (m + 1) ↦ (j.1 : ℤ)) u (show -((r : ℤ) + 1) ≤ (i.1 : ℤ) by omega))
  have hwt_zero : ∀ k : ℕ, k ∉ Finset.range (m + 1) → wt (k : ℤ) = 0 := fun k hk ↦
    le_antisymm ((blockThreshWeight_le_iff _ _ _ _ _ _ le_rfl).mpr fun i hi ↦ by
      have := i.2; have hk' : m + 1 ≤ k := by simpa [Finset.mem_range, not_lt] using hk
      omega) (blockThreshWeight_nonneg _ _ _ _ _ _)
  have hsum_int : ∑' s : ℤ, wt s =
      (1 - α)⁻¹ * α * w₁ 0 + w₁ 0 + ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), w₁ k := by
    rw [tsum_of_nat_of_neg_add_one (summable_of_ne_finset_zero hwt_zero)
      ((summable_blockThreshWeight hstat _ hu).comp_injective fun _ _ hab ↦ by omega),
      tsum_eq_sum hwt_zero, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ wt (k : ℤ))]
    simp_rw [hwt_pos, hwt_neg, pow_succ', mul_assoc]
    rw [← Finset.add_sum_erase Finset.univ w₁ (Finset.mem_univ 0), tsum_mul_left, tsum_mul_right,
      tsum_geometric_of_lt_one hα0.le hα1]; ring
  rw [hprob, gammaParam_one_zero hstat, Matrix.cons_val_zero, hsum_int]
  congr 1; field_simp [show (1 - α) ≠ 0 by linarith]; ring

/-- Companion equality relating `forwardMaxArmaOneZero` directly to `causalMaxArma`. -/
theorem measureReal_forall_forwardMaxArmaOneZero_le_eq_causal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X₁ : Ω → ℝ} {Z : ℤ → Ω → ℝ} (hX₁ : HasLaw X₁ (frechetScaleMeasure 1 1) P)
    (hind : iIndepFun (fun k : ℕ ↦ if k = 0 then X₁ else Z (k : ℤ)) P)
    (hZ : ∀ k : ℕ, 1 ≤ k → HasLaw (Z (k : ℤ)) (frechetScaleMeasure 1 (1 - α)) P)
    {Z' : ℤ → Ω' → ℝ} (hind' : iIndepFun Z' P')
    (hZ' : ∀ s : ℤ, HasLaw (Z' s) (frechetScaleMeasure 1 (1 - α)) P')
    (m : ℕ) {u : Fin (m + 1) → ℝ} (hu : ∀ i, 0 < u i) :
    P.real {ω | ∀ i : Fin (m + 1), forwardMaxArmaOneZero α X₁ Z i.1 ω ≤ u i} =
      P'.real {ω' | ∀ i : Fin (m + 1),
        causalMaxArma (le_refl 1) ![α] ![1] Z' (i.1 : ℤ) ω' ≤ u i} := by
  have hstat := isStationary_one_zero hα0 hα1
  rw [measureReal_forall_forwardMaxArmaOneZero_le hα0 hα1 hX₁ hind hZ m hu,
    gammaParam_one_zero hstat, Matrix.cons_val_zero,
    measureReal_forall_causalMaxArma_le hstat (by linarith : 0 < 1 - α) hind' hZ' _ hu]

private lemma tendsto_measureReal_iUnion_le_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (f : Fin (n + 1) → Ω → ℝ) (x : ℝ) :
    Tendsto (fun k : ℕ ↦
        P.real {ω | ∀ i : Fin (n + 1), f i ω ≤ if i.1 = n then x else (k : ℝ) + 1})
      atTop (𝓝 (P.real {ω | f ⟨n, Nat.lt_succ_self n⟩ ω ≤ x})) := by
  have hU : (⋃ k : ℕ, {ω | ∀ i : Fin (n + 1), f i ω ≤ if i.1 = n then x else (k : ℝ) + 1}) =
      {ω | f ⟨n, Nat.lt_succ_self n⟩ ω ≤ x} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ by simpa using hk ⟨n, Nat.lt_succ_self n⟩, fun hω ↦ ?_⟩
    let M := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin (n + 1) ↦ f i ω)
    refine ⟨⌈max M 0⌉₊, fun i ↦ ?_⟩
    split_ifs with hi
    · rwa [show i = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hi]
    · linarith [Finset.le_sup' (f := fun j : Fin (n + 1) ↦ f j ω) (Finset.mem_univ i),
        le_max_left M 0, Nat.le_ceil (max M 0)]
  have hmono : Monotone fun k : ℕ ↦
      {ω | ∀ i : Fin (n + 1), f i ω ≤ if i.1 = n then x else (k : ℝ) + 1} :=
    fun _ _ hk _ hω i ↦ (hω i).trans (by split_ifs <;> [exact le_rfl; gcongr])
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at ht; exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht

/-- Every coordinate `forwardMaxArmaOneZero α X₁ Z n` has unit Fréchet marginal law. -/
theorem hasLaw_forwardMaxArmaOneZero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X₁ : Ω → ℝ} {Z : ℤ → Ω → ℝ} (hX₁ : HasLaw X₁ (frechetScaleMeasure 1 1) P)
    (hind : iIndepFun (fun k : ℕ ↦ if k = 0 then X₁ else Z (k : ℤ)) P)
    (hZ : ∀ k : ℕ, 1 ≤ k → HasLaw (Z (k : ℤ)) (frechetScaleMeasure 1 (1 - α)) P) (n : ℕ) :
    HasLaw (forwardMaxArmaOneZero α X₁ Z n) (frechetScaleMeasure 1 1) P := by
  have hm := aemeasurable_forwardMaxArmaOneZero α hX₁.aemeasurable
    (fun k hk ↦ (hZ k hk).aemeasurable) n
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 1) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 (1 - α)) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos (by linarith)
  let _ : IsProbabilityMeasure (P.map (forwardMaxArmaOneZero α X₁ Z n)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine ⟨hm, Measure.eq_of_cdf _ _ <| by
    ext x; rw [Measure.cdf_map P _ hm]
    change P.real {ω | forwardMaxArmaOneZero α X₁ Z n ω ≤ x} = _
    rcases le_or_gt x 0 with hx | hx
    · rw [cdf_frechetScaleMeasure_of_nonpos one_pos one_pos hx]
      have hpos : ∀ᵐ ω ∂P, 0 < forwardMaxArmaOneZero α X₁ Z n ω := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ae_pos_frechet_of_hasLaw hX₁
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          exact (ae_pos_frechet_of_hasLaw (hZ (m + 1) (Nat.succ_pos m))).mono fun ω hω ↦
            lt_of_lt_of_le hω (le_max_right _ _)
      have hnull : P {ω | forwardMaxArmaOneZero α X₁ Z n ω ≤ x} = 0 :=
        measure_mono_null (fun ω (hω : forwardMaxArmaOneZero α X₁ Z n ω ≤ x) ↦
          (not_lt.mpr (hω.trans hx) : ω ∈ {a | ¬ 0 < forwardMaxArmaOneZero α X₁ Z n a}))
          (ae_iff.mp hpos)
      simp [measureReal_def, hnull]
    · let P' : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ frechetScaleMeasure 1 (1 - α)
      let Z' : ℤ → (ℤ → ℝ) → ℝ := fun s ω' ↦ ω' s
      have hind' := TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℤ ↦ frechetScaleMeasure 1 (1 - α))
      have hZ' : ∀ s : ℤ, HasLaw (Z' s) (frechetScaleMeasure 1 (1 - α)) P' := fun s ↦
        ⟨(measurable_pi_apply s).aemeasurable,
          Measure.infinitePi_map_eval (fun _ : ℤ ↦ frechetScaleMeasure 1 (1 - α)) s⟩
      have hstat := isStationary_one_zero hα0 hα1
      have hC_law := hasLaw_causalMaxArma_of_gammaParam hstat one_pos hind'
        (by simpa [gammaParam_one_zero hstat] using hZ') (n : ℤ)
      have hC_cdf : P'.real {ω' | causalMaxArma (le_refl 1) ![α] ![1] Z' (n : ℤ) ω' ≤ x} =
          cdf (frechetScaleMeasure 1 1) x := by
        rw [hC_law.measureReal_eq (p := fun y ↦ y ≤ x) measurableSet_Iic]
        change (frechetScaleMeasure 1 1).real (Set.Iic x) = _; rw [← cdf_eq_real]
      have ht1 := tendsto_measureReal_iUnion_le_coord (P := P)
        (fun i : Fin (n + 1) ↦ forwardMaxArmaOneZero α X₁ Z i.1) x
      have ht2 := tendsto_measureReal_iUnion_le_coord (P := P')
        (fun i : Fin (n + 1) ↦ causalMaxArma (le_refl 1) ![α] ![1] Z' (i.1 : ℤ)) x
      rw [show (fun k : ℕ ↦ P.real {ω | ∀ i : Fin (n + 1),
          forwardMaxArmaOneZero α X₁ Z i.1 ω ≤ if i.1 = n then x else (k : ℝ) + 1}) =
          fun k : ℕ ↦ P'.real {ω' | ∀ i : Fin (n + 1),
          causalMaxArma (le_refl 1) ![α] ![1] Z' (i.1 : ℤ) ω' ≤
            if i.1 = n then x else (k : ℝ) + 1} from funext fun k ↦
        measureReal_forall_forwardMaxArmaOneZero_le_eq_causal hα0 hα1 hX₁ hind hZ hind' hZ' n
          fun i ↦ by split_ifs <;> [exact hx; positivity]] at ht1
      exact (tendsto_nhds_unique ht1 ht2).trans hC_cdf⟩

end ExactOneZero

/-! ### 4. General Max-ARMA(p, q) Forward Simulation and Burn-In Convergence -/

section GeneralSimulation

/-- Forward simulation of a `Max-ARMA(p, q)` process (`Sections/sim.tex` L3, L9). -/
noncomputable def forwardMaxArma {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (Xinit : Fin p → Ω → ℝ) (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : n < p then Xinit ⟨n, hn⟩ ω
  else max
    (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦
      α i * forwardMaxArma hp α β Xinit Z (n - (i.1 + 1)) ω)
    (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦
      β j * Z ((n : ℤ) - (j.1 : ℤ)) ω)
termination_by n
decreasing_by have _ : p ≤ n := Nat.le_of_not_lt hn; omega

/-- Evaluation of `forwardMaxArma` on initial coordinates `n < p`. -/
theorem forwardMaxArma_of_lt {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (Xinit : Fin p → Ω → ℝ) (Z : ℤ → Ω → ℝ) {n : ℕ} (hn : n < p)
    (ω : Ω) : forwardMaxArma hp α β Xinit Z n ω = Xinit ⟨n, hn⟩ ω := by
  rw [forwardMaxArma]; exact dite_eq_left hn

/-- Recursive step of `forwardMaxArma` for `p ≤ n`. -/
theorem forwardMaxArma_of_ge {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (Xinit : Fin p → Ω → ℝ) (Z : ℤ → Ω → ℝ) {n : ℕ} (hn : p ≤ n)
    (ω : Ω) : forwardMaxArma hp α β Xinit Z n ω =
      max (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦
            α i * forwardMaxArma hp α β Xinit Z (n - (i.1 + 1)) ω)
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦
            β j * Z ((n : ℤ) - (j.1 : ℤ)) ω) := by
  rw [forwardMaxArma]; exact dite_eq_right (not_lt.mpr hn)

private lemma measurable_finset_sup' {δ ι : Type*} [MeasurableSpace δ] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → δ → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from
        funext fun x ↦ Finset.sup'_insert ht (f := fun i ↦ f i x)]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

/-- Measurability of `forwardMaxArma` when initial values and innovations are measurable. -/
theorem measurable_forwardMaxArma {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (hp : 1 ≤ p)
    (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Xinit : Fin p → Ω → ℝ} {Z : ℤ → Ω → ℝ}
    (hXinit : ∀ k : Fin p, Measurable (Xinit k)) (hZ : ∀ s : ℤ, Measurable (Z s)) (n : ℕ) :
    Measurable (forwardMaxArma hp α β Xinit Z n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · rw [show forwardMaxArma hp α β Xinit Z n = Xinit ⟨n, hn⟩ from
        funext fun ω ↦ forwardMaxArma_of_lt hp α β Xinit Z hn ω]; exact hXinit ⟨n, hn⟩
    · have hge : p ≤ n := Nat.le_of_not_lt hn
      rw [show forwardMaxArma hp α β Xinit Z n = fun ω ↦
          max (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦
                α i * forwardMaxArma hp α β Xinit Z (n - (i.1 + 1)) ω)
              (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦
                β j * Z ((n : ℤ) - (j.1 : ℤ)) ω) from
        funext fun ω ↦ forwardMaxArma_of_ge hp α β Xinit Z hge ω]
      exact (measurable_finset_sup' _ _ fun i _ ↦ measurable_const.mul (ih _ (by omega))).max
        (measurable_finset_sup' _ _ fun j _ ↦ measurable_const.mul (hZ _))

/-- Almost-everywhere congruence of `forwardMaxArma` under a.e.-equal inputs. -/
theorem forwardMaxArma_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Xinit Xinit' : Fin p → Ω → ℝ}
    {Z Z' : ℤ → Ω → ℝ} (hXinit : ∀ k : Fin p, Xinit k =ᵐ[P] Xinit' k)
    (hZ : ∀ s : ℤ, Z s =ᵐ[P] Z' s) (n : ℕ) :
    forwardMaxArma hp α β Xinit Z n =ᵐ[P] forwardMaxArma hp α β Xinit' Z' n := by
  filter_upwards [ae_all_iff.mpr hXinit, ae_all_iff.mpr hZ] with ω hωX hωZ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · rw [forwardMaxArma_of_lt _ _ _ _ _ hn, forwardMaxArma_of_lt _ _ _ _ _ hn, hωX]
    · have hge : p ≤ n := Nat.le_of_not_lt hn
      rw [forwardMaxArma_of_ge _ _ _ _ _ hge, forwardMaxArma_of_ge _ _ _ _ _ hge]
      congr 1 <;> exact Finset.sup'_congr _ rfl fun k _ ↦ by first | rw [ih _ (by omega)] | rw [hωZ]

/-- Almost-everywhere measurability of `forwardMaxArma`. -/
theorem aemeasurable_forwardMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Xinit : Fin p → Ω → ℝ}
    {Z : ℤ → Ω → ℝ} (hXinit : ∀ k : Fin p, AEMeasurable (Xinit k) P)
    (hZ : ∀ s : ℤ, AEMeasurable (Z s) P) (n : ℕ) :
    AEMeasurable (forwardMaxArma hp α β Xinit Z n) P :=
  (measurable_forwardMaxArma hp α β (fun k ↦ (hXinit k).measurable_mk)
    (fun s ↦ (hZ s).measurable_mk) n).aemeasurable.congr
    (forwardMaxArma_ae_eq hp α β (fun k ↦ (hXinit k).ae_eq_mk.symm)
      (fun s ↦ (hZ s).ae_eq_mk.symm) n)

private lemma abs_max_sub_max_le_left (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rw [abs_le]; constructor <;> rcases max_cases a c with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases b c with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma abs_sup'_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℝ) {M : ℝ} (hM : ∀ i ∈ s, |f i - g i| ≤ M) : |s.sup' hs f - s.sup' hs g| ≤ M :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (Finset.sup'_le hs f fun i hi ↦ by
        linarith [(abs_sub_le_iff.mp (hM i hi)).1, Finset.le_sup' g hi]),
     sub_le_iff_le_add'.mpr (Finset.sup'_le hs g fun i hi ↦ by
        linarith [(abs_sub_le_iff.mp (hM i hi)).2, Finset.le_sup' f hi])⟩

/-- Pathwise coupling bound: `|forwardMaxArma n - causalMaxArma n| ≤ alphaMax^(n/p) * D`. -/
theorem abs_forwardMaxArma_sub_causalMaxArma_le {Ω : Type*} {p q : ℕ} {hp : 1 ≤ p}
    {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    (Xinit : Fin p → Ω → ℝ) (Z : ℤ → Ω → ℝ) {ω : Ω}
    (hrec : ∀ n : ℕ, p ≤ n →
      causalMaxArma hp α β Z (n : ℤ) ω = max
        (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦
          α i * causalMaxArma hp α β Z ((n : ℤ) - (i.1 + 1)) ω)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦
          β j * Z ((n : ℤ) - (j.1 : ℤ)) ω)) (n : ℕ) :
    |forwardMaxArma hp α β Xinit Z n ω - causalMaxArma hp α β Z (n : ℤ) ω| ≤
      alphaMax hp α ^ (n / p) *
        (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun k : Fin p ↦
          |Xinit k ω - causalMaxArma hp α β Z (k.1 : ℤ) ω|) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1; set r := alphaMax hp α
  set D : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun k : Fin p ↦
    |Xinit k ω - causalMaxArma hp α β Z (k.1 : ℤ) ω|
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (Finset.le_sup'
    (f := fun k : Fin p ↦ |Xinit k ω - causalMaxArma hp α β Z (k.1 : ℤ) ω|)
    (Finset.mem_univ ⟨0, hp⟩))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · rw [forwardMaxArma_of_lt hp α β Xinit Z hn, Nat.div_eq_of_lt hn, pow_zero, one_mul]
      exact Finset.le_sup'
        (f := fun k : Fin p ↦ |Xinit k ω - causalMaxArma hp α β Z (k.1 : ℤ) ω|)
        (Finset.mem_univ ⟨n, hn⟩)
    · have hge : p ≤ n := Nat.le_of_not_lt hn
      rw [forwardMaxArma_of_ge hp α β Xinit Z hge, hrec n hge]
      refine (abs_max_sub_max_le_left _ _ _).trans (abs_sup'_sub_sup'_le _ _ _ fun i _ ↦ ?_)
      have hcast : (n : ℤ) - (i.1 + 1) = ((n - (i.1 + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : i.1 + 1 ≤ n)]; push_cast; ring
      have hdiv_eq : n / p = (n - p) / p + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.add_div_right _ hp]
      rw [hcast, ← mul_sub, abs_mul, abs_of_nonneg (hc.alpha_nonneg i)]
      calc α i * |forwardMaxArma hp α β Xinit Z (n - (i.1 + 1)) ω -
              causalMaxArma hp α β Z ((n - (i.1 + 1) : ℕ) : ℤ) ω|
          ≤ r * (r ^ ((n - (i.1 + 1)) / p) * D) := mul_le_mul (le_alphaMax hp α i)
            (ih _ (by omega)) (abs_nonneg _) hc.alphaMax_pos.le
        _ ≤ r * (r ^ ((n - p) / p) * D) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hc.alphaMax_pos.le h.alphaMax_lt_one.le
              (Nat.div_le_div_right (by omega))) hD_nn) hc.alphaMax_pos.le
        _ = r ^ (n / p) * D := by rw [hdiv_eq, pow_succ']; ring

/-- Almost-sure convergence of `|forwardMaxArma ... n ω - causalMaxArma ... n ω| → 0`. -/
theorem ae_tendsto_forwardMaxArma_sub_causalMaxArma_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (Xinit : Fin p → Ω → ℝ)
    {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      |forwardMaxArma hp α β Xinit Z n ω - causalMaxArma hp α β Z (n : ℤ) ω|) atTop (𝓝 0) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hrec := (isMaxArmaRecursion_iff P (causalMaxArma hp α β Z) Z hp α β).mp
    (isMaxArmaRecursion_causalMaxArma h hγ hZ)
  have hpow : Tendsto (fun n : ℕ ↦ alphaMax hp α ^ (n / p)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.alphaMax_pos.le h.alphaMax_lt_one).comp
      (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b * p, fun n hn ↦ (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hn)⟩)
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (hrec (n : ℤ)).mono fun _ hω (_ : p ≤ n) ↦ hω]
    with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hpow.mul_const (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun k : Fin p ↦
      |Xinit k ω - causalMaxArma hp α β Z (k.1 : ℤ) ω|)) (fun _ ↦ abs_nonneg _)
    (fun n ↦ abs_forwardMaxArma_sub_causalMaxArma_le h Xinit Z hω n)

private lemma blockThreshWeight_antitone {n p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (k : Fin n → ℤ)
    {u₁ u₂ : Fin n → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hle : ∀ i, u₁ i ≤ u₂ i) (s : ℤ) :
    blockThreshWeight hp α β k u₂ s ≤ blockThreshWeight hp α β k u₁ s :=
  (blockThreshWeight_le_iff _ _ _ _ _ _ (blockThreshWeight_nonneg _ _ _ _ _ _)).mpr fun i hi ↦
    (div_le_div_of_nonneg_left (gammaSeq_nonneg hc _) (hu₁ i) (hle i)).trans
      (div_le_blockThreshWeight hp α β k u₁ hi)

private lemma blockThreshWeight_const_mul {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (k : Fin n → ℤ) {c : ℝ} (hc : 0 < c) (u : Fin n → ℝ) (s : ℤ) :
    blockThreshWeight hp α β k (fun i ↦ c * u i) s = c⁻¹ * blockThreshWeight hp α β k u s := by
  refine le_antisymm ((blockThreshWeight_le_iff _ _ _ _ _ _
    (mul_nonneg (inv_nonneg.mpr hc.le) (blockThreshWeight_nonneg _ _ _ _ _ _))).mpr fun i hi ↦ by
      rw [div_mul_eq_div_div_swap, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (div_le_blockThreshWeight hp α β k u hi) hc.le) (by
    rw [mul_comm c⁻¹ _, ← div_eq_mul_inv, div_le_iff₀ hc]
    refine (blockThreshWeight_le_iff _ _ _ _ _ _
      (mul_nonneg (blockThreshWeight_nonneg _ _ _ _ _ _) hc.le)).mpr fun i hi ↦ ?_
    have hle := div_le_blockThreshWeight hp α β k (fun i ↦ c * u i) hi
    rwa [div_mul_eq_div_div_swap, div_le_iff₀ hc] at hle)

private lemma exp_neg_tsum_blockThreshWeight_mono {r p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (k0 : Fin r → ℤ)
    {a b : Fin r → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    Real.exp (-gammaParam hp α β 1 * ∑' s : ℤ, blockThreshWeight hp α β k0 a s) ≤
      Real.exp (-gammaParam hp α β 1 * ∑' s : ℤ, blockThreshWeight hp α β k0 b s) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  rw [Real.exp_le_exp, neg_mul (gammaParam hp α β 1), neg_mul (gammaParam hp α β 1),
    neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left ((summable_blockThreshWeight h k0 fun i ↦
    (ha i).trans_le (hab i)).tsum_le_tsum (blockThreshWeight_antitone hc k0 ha hab)
    (summable_blockThreshWeight h k0 ha)) (gammaParam_pos h one_pos).le

private lemma tsum_blockThreshWeight_shift {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (k : Fin n → ℤ) (v : Fin n → ℝ) (m : ℕ) :
    ∑' s : ℤ, blockThreshWeight hp α β (fun i ↦ (m : ℤ) + k i) v s =
      ∑' s : ℤ, blockThreshWeight hp α β k v s := by
  have hsh : ∀ s : ℤ, blockThreshWeight hp α β (fun i ↦ (m : ℤ) + k i) v s =
      blockThreshWeight hp α β k v ((Equiv.subRight (m : ℤ)) s) := fun s ↦ by
    rw [Equiv.subRight_apply]
    refine le_antisymm
      ((blockThreshWeight_le_iff _ _ _ _ _ _ (blockThreshWeight_nonneg _ _ _ _ _ _)).mpr
        fun i hi ↦ by
          have hle := div_le_blockThreshWeight hp α β k v (show s - m ≤ k i by omega)
          rwa [show k i - (s - (m : ℤ)) = (m : ℤ) + k i - s by ring] at hle)
      ((blockThreshWeight_le_iff _ _ _ _ _ _ (blockThreshWeight_nonneg _ _ _ _ _ _)).mpr
        fun i hi ↦ by
          have hle := div_le_blockThreshWeight hp α β (fun j ↦ (m : ℤ) + k j) v
            (show s ≤ (m : ℤ) + k i by omega)
          rwa [show (m : ℤ) + k i - s = k i - (s - (m : ℤ)) by ring] at hle)
  simp_rw [hsh]; exact (Equiv.subRight (m : ℤ)).tsum_eq (blockThreshWeight hp α β k v)

/-- **General `Max-ARMA(p, q)` Burn-In Convergence (`Sections/sim.tex` L3, L9)**:
finite-dimensional joint CDFs of `forwardMaxArma` converge to the stationary joint CDF. -/
theorem tendsto_burnin_forwardMaxArma_joint_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    {Xinit : Fin p → Ω → ℝ} (hXinit : ∀ k : Fin p, AEMeasurable (Xinit k) P)
    {Z : ℤ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β 1)) P)
    (r : ℕ) {u : Fin r → ℝ} (hu : ∀ i, 0 < u i) :
    Tendsto (fun m : ℕ ↦
      P.real {ω | ∀ i : Fin r, forwardMaxArma hp α β Xinit Z (m + i.1) ω ≤ u i}) atTop
      (𝓝 (Real.exp (-gammaParam hp α β 1 *
        ∑' s : ℤ, blockThreshWeight hp α β (fun i : Fin r ↦ (i.1 : ℤ)) u s))) := by
  have hγ : 0 < gammaParam hp α β 1 := gammaParam_pos h one_pos
  let k0 : Fin r → ℤ := fun i ↦ (i.1 : ℤ)
  let L : ℝ := Real.exp (-gammaParam hp α β 1 * ∑' s : ℤ, blockThreshWeight hp α β k0 u s)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hw0 : ∀ s : ℤ, blockThreshWeight hp α β k0 u s = 0 := fun s ↦ le_antisymm
      ((blockThreshWeight_le_iff _ _ _ _ _ _ le_rfl).mpr fun i _ ↦ Fin.elim0 i)
      (blockThreshWeight_nonneg _ _ _ _ _ _)
    simp only [Set.ofPred_true, probReal_univ, k0, hw0, tsum_zero, mul_zero, Real.exp_zero,
      IsEmpty.forall_iff]; exact tendsto_const_nhds
  · have hF_ae : ∀ n, AEMeasurable (forwardMaxArma hp α β Xinit Z n) P :=
      fun n ↦ aemeasurable_forwardMaxArma hp α β hXinit (fun s ↦ (hZ s).aemeasurable) n
    have hC_ae : ∀ t, AEMeasurable (causalMaxArma hp α β Z t) P :=
      fun t ↦ aemeasurable_causalMaxArma hp α β (fun s ↦ (hZ s).aemeasurable) t
    let m₀ : ℝ := Finset.univ.inf' ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ u
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hu i
    have hm₀_le : ∀ i : Fin r, m₀ ≤ u i := fun i ↦ Finset.inf'_le u (Finset.mem_univ i)
    have hstat_shift : ∀ (m : ℕ) (v : Fin r → ℝ), (∀ i, 0 < v i) →
        P.real {ω | ∀ i : Fin r, causalMaxArma hp α β Z ((m + i.1 : ℕ) : ℤ) ω ≤ v i} =
          Real.exp (-gammaParam hp α β 1 * ∑' s : ℤ, blockThreshWeight hp α β k0 v s) :=
      fun m v hv ↦ by rw [measureReal_forall_causalMaxArma_le h hγ hind hZ _ hv,
        show (fun i : Fin r ↦ ((m + i.1 : ℕ) : ℤ)) = fun i ↦ (m : ℤ) + k0 i from
          funext fun i ↦ by simp [k0], tsum_blockThreshWeight_shift]
    let S₀ : ℝ := ∑' s : ℤ, blockThreshWeight hp α β k0 u s
    have hcont : ∀ c : ℝ, Tendsto (fun ε : ℝ ↦
        Real.exp (-gammaParam hp α β 1 * ((1 + c * ε)⁻¹ * S₀))) (𝓝[>] 0) (𝓝 L) := by
      intro c
      have h1c : Tendsto (fun ε : ℝ ↦ 1 + c * ε) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul c)
      have harg : Tendsto (fun ε : ℝ ↦ -gammaParam hp α β 1 * ((1 + c * ε)⁻¹ * S₀))
          (𝓝[>] 0) (𝓝 (-gammaParam hp α β 1 * S₀)) := by
        simpa using tendsto_const_nhds.mul ((h1c.inv₀ one_ne_zero).mul_const S₀)
      exact (Real.continuous_exp.tendsto _).comp harg
    rw [Metric.tendsto_atTop]; intro η hη
    have hε1 : ∀ᶠ ε in 𝓝[>] 0, ε < m₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm₀_pos)
    have hε2 : ∀ᶠ ε in 𝓝[>] 0,
        Real.exp (-gammaParam hp α β 1 * ((1 + m₀⁻¹ * ε)⁻¹ * S₀)) ∈ Metric.ball L (η / 2) :=
      (hcont m₀⁻¹).eventually (Metric.ball_mem_nhds L (half_pos hη))
    have hε3 : ∀ᶠ ε in 𝓝[>] 0,
        Real.exp (-gammaParam hp α β 1 * ((1 + (-m₀⁻¹) * ε)⁻¹ * S₀)) ∈ Metric.ball L (η / 2) :=
      (hcont (-m₀⁻¹)).eventually (Metric.ball_mem_nhds L (half_pos hη))
    obtain ⟨ε, ⟨hε_lt, hε_up, hε_lo⟩, hε_pos⟩ :=
      ((hε1.and (hε2.and hε3)).and self_mem_nhdsWithin).exists
    let B : ℕ → Set Ω := fun M ↦ {ω | ∀ n ≥ M,
      |forwardMaxArma hp α β Xinit Z n ω - causalMaxArma hp α β Z (n : ℤ) ω| ≤ ε}
    have hB_union : (⋃ M : ℕ, B M) =ᵐ[P] Set.univ :=
      (ae_tendsto_forwardMaxArma_sub_causalMaxArma_zero h Xinit hγ hZ).mono fun ω hω ↦ by
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B]
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hω.eventually (Metric.closedBall_mem_nhds 0 hε_pos))
        exact ⟨M, fun n hn ↦ by simpa [Real.dist_eq] using hM n hn⟩
    have htend_B : Tendsto (fun M : ℕ ↦ P.real (B M)) atTop (𝓝 1) := by
      have ht := tendsto_measure_iUnion_atTop (μ := P)
        (fun _ _ hM _ hω n hn ↦ hω n (hM.trans hn) : Monotone B)
      rw [measure_congr hB_union, measure_univ] at ht
      simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_B :
        Tendsto (fun M ↦ 1 - P.real (B M)) atTop (𝓝 0)).eventually
        (Iio_mem_nhds (half_pos hη)))
    have hBM_c : P.real (B M)ᶜ < η / 2 := by
      have hB_null : NullMeasurableSet (B M) P := by
        rw [show B M = ⋂ n : {n : ℕ // M ≤ n}, {ω | |forwardMaxArma hp α β Xinit Z n.1 ω -
            causalMaxArma hp α β Z (n.1 : ℤ) ω| ≤ ε} by ext ω; simp [B]]
        exact NullMeasurableSet.iInter fun n ↦ (continuous_abs.measurable.comp_aemeasurable
          ((hF_ae n.1).sub (hC_ae (n.1 : ℤ)))).nullMeasurableSet_preimage measurableSet_Iic
      rw [measureReal_compl₀ hB_null, probReal_univ]; exact hM M le_rfl
    refine ⟨M, fun m hm ↦ ?_⟩
    have hBm (ω) (hω : ω ∈ B M) (i : Fin r) := hω (m + i.1) (hm.trans (Nat.le_add_right m i.1))
    have hupper : P.real {ω | ∀ i : Fin r, forwardMaxArma hp α β Xinit Z (m + i.1) ω ≤ u i} ≤
        P.real {ω | ∀ i : Fin r, causalMaxArma hp α β Z ((m + i.1 : ℕ) : ℤ) ω ≤ u i + ε} +
          P.real (B M)ᶜ := (measureReal_mono fun ω hω ↦ by
      by_cases hωB : ω ∈ B M
      · exact Or.inl fun i ↦ by linarith [(abs_sub_le_iff.mp (hBm ω hωB i)).2, hω i]
      · exact Or.inr hωB).trans (measureReal_union_le (μ := P) _ _)
    have hlower : P.real {ω | ∀ i : Fin r,
          causalMaxArma hp α β Z ((m + i.1 : ℕ) : ℤ) ω ≤ u i - ε} - P.real (B M)ᶜ ≤
        P.real {ω | ∀ i : Fin r, forwardMaxArma hp α β Xinit Z (m + i.1) ω ≤ u i} := by
      have hsub : {ω | ∀ i : Fin r, causalMaxArma hp α β Z ((m + i.1 : ℕ) : ℤ) ω ≤ u i - ε} ⊆
          {ω | ∀ i : Fin r, forwardMaxArma hp α β Xinit Z (m + i.1) ω ≤ u i} ∪ (B M)ᶜ := by
        intro ω hω; by_cases hωB : ω ∈ B M
        · exact Or.inl fun i ↦ by linarith [(abs_sub_le_iff.mp (hBm ω hωB i)).1, hω i]
        · exact Or.inr hωB
      linarith [(measureReal_mono hsub).trans (measureReal_union_le (μ := P) _ _)]
    have hratio : ∀ i : Fin r, ε ≤ m₀⁻¹ * ε * u i := fun i ↦ by
      rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hm₀_pos]
      exact mul_le_mul_of_nonneg_left (hm₀_le i) hε_pos.le
    have hcm_pos : 0 < 1 + (-m₀⁻¹) * ε := by
      have : m₀⁻¹ * ε < 1 := by rw [inv_mul_eq_div, div_lt_one hm₀_pos]; exact hε_lt
      linarith
    have hu_plus : ∀ i, 0 < u i + ε := fun i ↦ add_pos (hu i) hε_pos
    have hu_minus : ∀ i, 0 < u i - ε := fun i ↦ sub_pos.mpr (hε_lt.trans_le (hm₀_le i))
    have hscale_plus := exp_neg_tsum_blockThreshWeight_mono h k0 hu_plus
      (fun i ↦ by linarith [hratio i] : ∀ i, u i + ε ≤ (1 + m₀⁻¹ * ε) * u i)
    have hscale_minus := exp_neg_tsum_blockThreshWeight_mono h k0
      (fun i ↦ mul_pos hcm_pos (hu i))
      (fun i ↦ by linarith [hratio i] : ∀ i, (1 + (-m₀⁻¹) * ε) * u i ≤ u i - ε)
    have hcp_pos : 0 < 1 + m₀⁻¹ * ε := by positivity
    simp_rw [blockThreshWeight_const_mul hp α β k0 hcp_pos u, tsum_mul_left] at hscale_plus
    simp_rw [blockThreshWeight_const_mul hp α β k0 hcm_pos u, tsum_mul_left] at hscale_minus
    rw [hstat_shift m (fun i ↦ u i + ε) hu_plus] at hupper
    rw [hstat_shift m (fun i ↦ u i - ε) hu_minus] at hlower
    rw [Metric.mem_ball, Real.dist_eq] at hε_lo hε_up
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hε_lo).1], by linarith [(abs_lt.mp hε_up).2]⟩

end GeneralSimulation

/-! ### 5. Erratum Counterexample for Burn-In Length `m = q - min(p, q)` -/

section BurnInErratum

private lemma gammaSeq_two_zero_half_quarter (τ : ℕ) :
    gammaSeq (by omega : 1 ≤ 2) (![1 / 2, 1 / 4] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) τ =
      (1 / 2 : ℝ) ^ τ := by
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 4]; let β : Fin 1 → ℝ := ![1]
  refine le_antisymm ?_ ?_
  · rw [gammaSeq_def, Finset.sup'_le_iff]; intro ja hja
    rw [mem_maxArmaIndexSet, Fin.sum_univ_two] at hja
    have hj0 : ja.1 = 0 := Fin.eq_zero ja.1
    have hsum : (ja.2 0).1 + 2 * (ja.2 1).1 = τ := by simpa [hj0] using hja
    rw [hj0, show (![1] : Fin 1 → ℝ) 0 = 1 from rfl, one_mul, Fin.prod_univ_two]
    change (1 / 2 : ℝ) ^ (ja.2 0).1 * (1 / 4 : ℝ) ^ (ja.2 1).1 ≤ (1 / 2 : ℝ) ^ τ
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, hsum]
  · let a : Fin 2 → Fin (τ + 1) := fun i ↦ if i.1 = 0 then ⟨τ, Nat.lt_succ_self τ⟩ else 0
    simpa [a, β, α, Fin.prod_univ_two] using le_gammaSeq_of_mem (by omega : 1 ≤ 2) α β
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_two, a]) : ((0 : Fin 1), a) ∈ _)

/-- **Erratum Counterexample (`Sections/sim.tex` L9)**:
For `Max-ARMA(2, 0)` (`α = ![1/2, 1/4], β = ![1]`), burn-in `m = q - min p q = 0` yields wrong
joint CDF `exp (-2) ≠ exp (-3/2)` and non-unit-Fréchet marginal at step `2` (`exp (-5/4)`). -/
theorem counterexample_burnin_min_formula :
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let β : Fin 1 → ℝ := ![1]
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β ∧
      gammaParam (by omega : 1 ≤ 2) α β 1 = 1 / 2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Xinit : Fin 2 → Ω → ℝ) (Z : ℤ → Ω → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun (Sum.elim Xinit Z) P ∧
        (∀ k : Fin 2, HasLaw (Xinit k) (frechetScaleMeasure 1 1) P) ∧
        (∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam (by omega) α β 1)) P) ∧
        P.real {ω | forwardMaxArma (by omega) α β Xinit Z 0 ω ≤ 1 ∧
          forwardMaxArma (by omega) α β Xinit Z 1 ω ≤ 1} = Real.exp (-2) ∧
        P.real {ω | causalMaxArma (by omega) α β Z 0 ω ≤ 1 ∧
          causalMaxArma (by omega) α β Z 1 ω ≤ 1} = Real.exp (-(2 - chiParam (by omega) α β 1)) ∧
        Real.exp (-(2 - chiParam (by omega) α β 1)) = Real.exp (-3 / 2) ∧
        Real.exp (-2) ≠ Real.exp (-3 / 2) ∧
        P.real {ω | forwardMaxArma (by omega) α β Xinit Z 2 ω ≤ 1} = Real.exp (-(5 / 4)) ∧
        Real.exp (-(5 / 4)) ≠ Real.exp (-1) := by
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 4]; let β : Fin 1 → ℝ := ![1]
  have hstat : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β :=
    (isStationaryMaxArmaCoeffs_iff _ _ _).mpr ⟨(isMaxArmaCoeffs_iff _ _ _).mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [α], by norm_num [α], by norm_num [β],
        fun j ↦ by fin_cases j; norm_num [β], by norm_num [β]⟩,
      fun i ↦ by fin_cases i <;> norm_num [α]⟩
  have hγ : gammaParam (by omega : 1 ≤ 2) α β 1 = 1 / 2 := by
    have hsum : ∑' τ : ℕ, gammaSeq (by omega : 1 ≤ 2) α β τ = 2 := by
      dsimp only [α, β]; simp_rw [gammaSeq_two_zero_half_quarter]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [gammaParam_def, one_mul, hsum]; norm_num
  have hχ1 : chiParam (by omega : 1 ≤ 2) α β 1 = 1 / 2 := by
    have hmin : ∀ δ : ℕ,
        min (gammaSeq (by omega : 1 ≤ 2) α β δ) (gammaSeq (by omega : 1 ≤ 2) α β (δ + 1)) =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ δ := fun δ ↦ by
      dsimp only [α, β]; rw [gammaSeq_two_zero_half_quarter, gammaSeq_two_zero_half_quarter,
        pow_succ']
      exact min_eq_right (mul_le_of_le_one_left (pow_nonneg (by norm_num) _) (by norm_num))
    rw [chiParam_def, hγ, Int.natAbs_one]; simp_rw [hmin]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  let μ : ℤ → Measure ℝ := fun n ↦
    if n % 2 = 0 then frechetScaleMeasure 1 (1 / 2) else frechetScaleMeasure 1 1
  have _hμ : ∀ n : ℤ, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp [μ]; split_ifs <;> exact isProbabilityMeasure_frechetScaleMeasure one_pos (by norm_num)
  let Ω := ℤ → ℝ; let P : Measure Ω := Measure.infinitePi μ
  let Xinit : Fin 2 → Ω → ℝ := fun k ω ↦ ω (2 * (k.1 : ℤ) + 1)
  let Z : ℤ → Ω → ℝ := fun s ω ↦ ω (2 * s)
  have hidx_inj : Function.Injective (Sum.elim (fun k : Fin 2 ↦ 2 * (k.1 : ℤ) + 1)
      (fun s : ℤ ↦ 2 * s)) := by
    rintro (k₁ | s₁) (k₂ | s₂) heq <;> dsimp at heq
    · congr 1; exact Fin.ext (by omega)
    · omega
    · omega
    · congr 1; omega
  have hind_all : iIndepFun (Sum.elim Xinit Z) P := by
    convert (TauCeti.Probability.iIndepFun_eval_infinitePi μ).precomp hidx_inj using 2 with r ω
    cases r <;> rfl
  have hXinit_law : ∀ k : Fin 2, HasLaw (Xinit k) (frechetScaleMeasure 1 1) P := fun k ↦
    ⟨(measurable_pi_apply _).aemeasurable, by
      rw [Measure.infinitePi_map_eval μ (2 * (k.1 : ℤ) + 1)]; dsimp [μ]
      rw [ite_eq_right (by omega)]⟩
  have hZ_law : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam (by omega) α β 1)) P :=
    fun s ↦ by rw [hγ]; exact ⟨(measurable_pi_apply _).aemeasurable, by
      rw [Measure.infinitePi_map_eval μ (2 * s)]; dsimp [μ]; rw [ite_eq_left (by omega)]⟩
  have hfwd01 : P.real {ω | forwardMaxArma (by omega) α β Xinit Z 0 ω ≤ 1 ∧
      forwardMaxArma (by omega) α β Xinit Z 1 ω ≤ 1} = Real.exp (-2) := by
    have hset : {ω | forwardMaxArma (by omega) α β Xinit Z 0 ω ≤ 1 ∧
          forwardMaxArma (by omega) α β Xinit Z 1 ω ≤ 1} =
        ⋂ k : Fin 2, Xinit k ⁻¹' Set.Iic (1 : ℝ)⁻¹ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
        inv_one, Fin.forall_fin_two]
      rw [forwardMaxArma_of_lt _ _ _ _ _ (by omega : 0 < 2),
        forwardMaxArma_of_lt _ _ _ _ _ (by omega : 1 < 2)]; rfl
    have hindX : iIndepFun Xinit P := hind_all.precomp Sum.inl_injective
    rw [hset, measureReal_iInter_Iic_frechet hindX (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      hXinit_law]; simp
  have hstat01 : P.real {ω | causalMaxArma (by omega) α β Z 0 ω ≤ 1 ∧
      causalMaxArma (by omega) α β Z 1 ω ≤ 1} =
      Real.exp (-(2 - chiParam (by omega) α β 1)) := by
    simpa using measureReal_causalMaxArma_pair_le hstat one_pos
      (hind_all.precomp Sum.inr_injective) hZ_law 0 1 one_pos
  have hfwd2 : P.real {ω | forwardMaxArma (by omega) α β Xinit Z 2 ω ≤ 1} =
      Real.exp (-(5 / 4)) := by
    let idx3 : Fin 3 → Fin 2 ⊕ ℤ := ![Sum.inl 0, Sum.inl 1, Sum.inr 2]
    have hidx3_inj : Function.Injective idx3 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [idx3]
    let Y3 : Fin 3 → Ω → ℝ := fun r ω ↦ (Sum.elim Xinit Z) (idx3 r) ω
    let th : Fin 3 → ℝ := ![4, 2, 1]
    have hY3_law : ∀ r : Fin 3, HasLaw (Y3 r)
        (frechetScaleMeasure 1 (if r = 2 then 1 / 2 else 1)) P := fun r ↦ by
      fin_cases r <;> [exact hXinit_law 0; exact hXinit_law 1;
        simpa [Y3, idx3, hγ] using hZ_law 2]
    have hsup2 : ∀ f : Fin 2 → ℝ,
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f = max (f 0) (f 1) := fun f ↦
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
        (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
    have hsup1 : ∀ f : Fin 1 → ℝ, Finset.univ.sup' Finset.univ_nonempty f = f 0 := fun f ↦
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [Fin.eq_zero i])
        (Finset.le_sup' f (Finset.mem_univ 0))
    have hset : {ω | forwardMaxArma (by omega) α β Xinit Z 2 ω ≤ 1} =
        ⋂ r : Fin 3, Y3 r ⁻¹' Set.Iic ((th r)⁻¹)⁻¹ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, inv_inv]
      rw [forwardMaxArma_of_ge (by omega : 1 ≤ 2) α β Xinit Z (le_refl 2) ω, hsup2, hsup1,
        show (2 - ((0 : Fin 2).1 + 1)) = 1 by decide,
        show (2 - ((1 : Fin 2).1 + 1)) = 0 by decide,
        forwardMaxArma_of_lt _ _ _ _ _ (by omega : 1 < 2) ω,
        forwardMaxArma_of_lt _ _ _ _ _ (by omega : 0 < 2) ω]
      change max (max ((1 / 2 : ℝ) * Xinit 1 ω) ((1 / 4 : ℝ) * Xinit 0 ω))
        ((1 : ℝ) * Z 2 ω) ≤ 1 ↔ ∀ r : Fin 3, Y3 r ω ≤ th r
      refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
      · rcases max_le_iff.mp h with ⟨h12, h3⟩; rcases max_le_iff.mp h12 with ⟨h1, h2⟩
        fin_cases r <;> dsimp [Y3, idx3, th] <;> linarith
      · have h0 : Xinit 0 ω ≤ 4 := h 0; have h1 : Xinit 1 ω ≤ 2 := h 1; have h2 : Z 2 ω ≤ 1 := h 2
        exact max_le (max_le (by linarith) (by linarith)) (by linarith)
    rw [hset, measureReal_iInter_Iic_frechet (hind_all.precomp hidx3_inj)
      (fun r ↦ by split_ifs <;> norm_num) (fun r ↦ by fin_cases r <;> norm_num [th]) hY3_law]
    congr 1; simp [Fin.sum_univ_three, th]; norm_num
  exact ⟨hstat, hγ, Ω, inferInstance, P, Xinit, Z, inferInstance, hind_all, hXinit_law, hZ_law,
    hfwd01, hstat01, by rw [hχ1]; norm_num,
    fun heq ↦ by have := Real.exp_injective heq; norm_num at this,
    hfwd2, fun heq ↦ by have := Real.exp_injective heq; norm_num at this⟩

end BurnInErratum

end Papers.arxiv_2403_16590
