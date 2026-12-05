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

public import Papers.arxiv_2403_16590.StationarityUniqueness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Extremal Dependence Coefficient `χ_κ`, Extremogram, and Discussion Erratum

Exact extremal dependence coefficient `χ_κ` for stationary `Max-ARMA(p, q)` processes under
standard Lean axioms: two-coordinate joint Fréchet CDF, proof of Proposition 3 via inclusion–
exclusion and boundary differentiation, specialization to the extremogram, Remarks 5 and 6
(geometric decay and strict-anti simplification), `Max-ARMA(1, 0)`, positive condition
`0 < α₁ → 0 < χ_κ`, and counterexample to the Discussion claim that `χ_τ > 0` for all `τ ≥ 1`.

## Main declarations

* `Papers.«arxiv-2403.16590».chiParam`: theoretical extremal dependence coefficient `χ_κ`.
* `Papers.«arxiv-2403.16590».measureReal_causalMaxArma_pair_le`,
  `Papers.«arxiv-2403.16590».tendsto_chi_causalMaxArma`,
  `Papers.«arxiv-2403.16590».tendsto_chi_of_isMaxArmaProcess`: Proposition 3.
* `Papers.«arxiv-2403.16590».tendsto_extremogram_of_isMaxArmaProcess`: extremogram specialization.
* `Papers.«arxiv-2403.16590».chiParam_le_mul_pow`,
  `Papers.«arxiv-2403.16590».tendsto_chiParam_atTop_zero`: Remark 5 geometric decay and limit `0`.
* `Papers.«arxiv-2403.16590».strictAnti_gammaSeq_of_strictAnti`,
  `Papers.«arxiv-2403.16590».chiParam_eq_one_sub_partialGammaSum`: Remark 6.
* `Papers.«arxiv-2403.16590».chiParam_one_zero`: `Max-ARMA(1, 0)` specialization `α₁^{|κ|}`.
* `Papers.«arxiv-2403.16590».chiParam_pos_of_alpha_fst_pos`,
  `Papers.«arxiv-2403.16590».counterexample_discuss_all_lags_chi_pos`: positivity condition and
  `Max-ARMA(2, 0)` counterexample (`α = (0, 1/2), β = (1)` gives `χ₁ = 0`).

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/chi.tex` (`\label{Max-ARMA:eqn:ChiTau}`, `\label{Max-ARMA:prop::chi}`,
  `\label{Max-ARMA:eq:chi}`, `\label{Max-ARMA:rmk:simplify_chi}`) and `Sections/proofs.tex`:
  `chiParam` through `chiParam_one_zero`.
* `Sections/discuss.tex`: `counterexample_discuss_all_lags_chi_pos`,
  `chiParam_pos_of_alpha_fst_pos`.

## Formalization notes

* `Sections/discuss.tex`: the claim that every stationary `Max-ARMA(p, q)` process satisfies
  `χ_τ > 0` for all `τ ≥ 1` is refuted by `counterexample_discuss_all_lags_chi_pos` (`p = 2`,
  `q = 0`, `α = ![0, 1/2]`, `β = ![1]`, where `χ_κ = 0` at every odd lag `κ`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Theoretical Extremal Dependence Coefficient `χ_κ` -/

section ChiParam

/-- Theoretical extremal dependence coefficient `χ_κ = γ * ∑_{δ=0}^∞ min(γ_δ, γ_{δ + |κ|})`
(normalized with `γ = gammaParam hp α β 1`). -/
noncomputable def chiParam {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (κ : ℤ) : ℝ :=
  gammaParam hp α β 1 * ∑' δ : ℕ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ.natAbs))

/-- Definitional unfolding of `chiParam`. -/
theorem chiParam_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (κ : ℤ) :
    chiParam hp α β κ =
      gammaParam hp α β 1 *
        ∑' δ : ℕ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ.natAbs)) := by rfl

/-- Lag symmetry `χ_{-κ} = χ_κ`. -/
@[simp] theorem chiParam_neg {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (κ : ℤ) :
    chiParam hp α β (-κ) = chiParam hp α β κ := by
  rw [chiParam_def, chiParam_def, Int.natAbs_neg]

/-- Summability of `δ ↦ min (γ_δ) (γ_{δ + |κ|})` under stationarity. -/
theorem summable_min_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (κ : ℤ) :
    Summable (fun δ : ℕ ↦ min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ.natAbs))) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  exact Summable.of_nonneg_of_le
    (fun δ ↦ le_min (gammaSeq_nonneg hc δ) (gammaSeq_nonneg hc (δ + κ.natAbs)))
    (fun δ ↦ min_le_left _ _) (summable_gammaSeq h)

/-- At lag `0`, `χ_0 = 1` under stationarity. -/
theorem chiParam_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) :
    chiParam hp α β 0 = 1 := by
  rw [chiParam_def, Int.natAbs_zero]
  simp_rw [add_zero, min_self]
  exact gammaParam_mul_tsum h 1

/-- Nonnegativity `0 ≤ χ_κ` under stationarity. -/
theorem chiParam_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (κ : ℤ) :
    0 ≤ chiParam hp α β κ := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  rw [chiParam_def]
  exact mul_nonneg (gammaParam_pos h one_pos).le
    (tsum_nonneg fun δ ↦ le_min (gammaSeq_nonneg hc δ) (gammaSeq_nonneg hc (δ + κ.natAbs)))

/-- Upper bound `χ_κ ≤ 1` under stationarity. -/
theorem chiParam_le_one {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (κ : ℤ) :
    chiParam hp α β κ ≤ 1 := by
  have htsum : ∑' δ : ℕ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ.natAbs)) ≤
      ∑' δ : ℕ, gammaSeq hp α β δ :=
    (summable_min_gammaSeq h κ).tsum_le_tsum (fun δ ↦ min_le_left _ _) (summable_gammaSeq h)
  rw [chiParam_def]
  exact (mul_le_mul_of_nonneg_left htsum (gammaParam_pos h one_pos).le).trans_eq
    (gammaParam_mul_tsum h 1)

end ChiParam

/-! ### 2. Proposition 3 and Extremogram Specialization -/

section Prop3

private lemma summable_and_tsum_shift_nat {g : ℕ → ℝ} (hg : Summable g) (t : ℤ) :
    Summable (fun s : ℤ ↦ if s ≤ t then g (t - s).toNat else 0) ∧
      (∑' s : ℤ, if s ≤ t then g (t - s).toNat else 0) = ∑' τ : ℕ, g τ := by
  let f : ℕ → ℤ := fun τ ↦ t - (τ : ℤ)
  have hf : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
  have hcomp : Summable ((fun s : ℤ ↦ g (t - s).toNat) ∘ (Subtype.val : Set.range f → ℤ)) :=
    (Equiv.ofInjective f hf).summable_iff.mp (hg.congr fun τ ↦ by simp [f])
  have hind : (fun s : ℤ ↦ if s ≤ t then g (t - s).toNat else 0) =
      (Set.range f).indicator (fun s ↦ g (t - s).toNat) := by
    ext s
    by_cases hs : s ∈ Set.range f
    · obtain ⟨τ, rfl⟩ := hs; simp [f, show t - (τ : ℤ) ≤ t by omega]
    · have hnot : ¬ s ≤ t := fun hle ↦ hs ⟨(t - s).toNat, by dsimp [f]; omega⟩
      simp [Set.indicator_of_notMem hs, hnot]
  refine ⟨(summable_subtype_iff_indicator.mp hcomp).congr (congrFun hind.symm), ?_⟩
  rw [hind, ← tsum_subtype (Set.range f) (fun s ↦ g (t - s).toNat)]
  have hts := ((Equiv.ofInjective f hf).tsum_eq (fun s : Set.range f ↦ g (t - s.1).toNat)).symm
  rwa [show (fun τ : ℕ ↦ g (t - ((Equiv.ofInjective f hf) τ).1).toNat) = g from
    funext fun τ ↦ by simp [Equiv.ofInjective_apply, f]] at hts

private lemma measureReal_causalMaxArma_pair_nat_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P)
    (t : ℤ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | causalMaxArma hp α β Z t ω ≤ u ∧
        causalMaxArma hp α β Z (t + (m : ℤ)) ω ≤ u} =
      Real.exp (-(σ * (2 - chiParam hp α β m)) / u) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  let k : Fin 2 → ℤ := ![t, t + (m : ℤ)]
  let uvec : Fin 2 → ℝ := fun _ ↦ u
  have hset : {ω | causalMaxArma hp α β Z t ω ≤ u ∧
        causalMaxArma hp α β Z (t + (m : ℤ)) ω ≤ u} =
      {ω | ∀ i : Fin 2, causalMaxArma hp α β Z (k i) ω ≤ uvec i} := by
    ext ω; simp [Fin.forall_fin_two, k, uvec]
  rw [hset, measureReal_forall_causalMaxArma_le h (gammaParam_pos h hσ) hind hZ k (fun _ ↦ hu)]
  have hw_eq : ∀ s : ℤ, blockThreshWeight hp α β k uvec s =
      (if s ≤ t then gammaSeq hp α β (t - s).toNat / u else 0) +
      (if s ≤ t + (m : ℤ) then gammaSeq hp α β (t + (m : ℤ) - s).toNat / u else 0) -
      (if s ≤ t then
        min (gammaSeq hp α β (t - s).toNat) (gammaSeq hp α β ((t - s).toNat + m)) / u else 0) :=
    fun s ↦ by
    by_cases hst : s ≤ t
    · have hstm : s ≤ t + (m : ℤ) := by omega
      have htoNat : (t + (m : ℤ) - s).toNat = (t - s).toNat + m := by omega
      have hw_max : blockThreshWeight hp α β k uvec s =
          max (gammaSeq hp α β (t - s).toNat) (gammaSeq hp α β ((t - s).toNat + m)) / u := by
        refine le_antisymm ?_ ?_
        · rw [blockThreshWeight_le_iff hp α β k uvec s
            (div_nonneg (le_max_of_le_left (gammaSeq_nonneg hc _)) hu.le)]
          intro i _; fin_cases i
          · exact div_le_div_of_nonneg_right (le_max_left _ _) hu.le
          · simpa [k, uvec, htoNat] using div_le_div_of_nonneg_right (le_max_right _ _) hu.le
        · have h0 := div_le_blockThreshWeight hp α β k uvec (i := 0) (by simpa [k] using hst)
          have h1 := div_le_blockThreshWeight hp α β k uvec (i := 1) (by simpa [k] using hstm)
          simp only [k, uvec, Matrix.cons_val_zero, Matrix.cons_val_one, htoNat] at h0 h1
          exact (div_le_iff₀ hu).mpr (max_le ((div_le_iff₀ hu).mp h0) ((div_le_iff₀ hu).mp h1))
      have hdiv := congrArg (· / u)
        (max_add_min (gammaSeq hp α β (t - s).toNat) (gammaSeq hp α β ((t - s).toNat + m)))
      simp only [add_div] at hdiv
      simp only [hst, hstm, ↓reduceIte, hw_max, htoNat]; linarith
    · by_cases hstm : s ≤ t + (m : ℤ)
      · have hw_mid : blockThreshWeight hp α β k uvec s =
            gammaSeq hp α β (t + (m : ℤ) - s).toNat / u := by
          refine le_antisymm ?_ (by simpa [k, uvec] using
            div_le_blockThreshWeight hp α β k uvec (i := 1) (by simpa [k] using hstm))
          rw [blockThreshWeight_le_iff hp α β k uvec s (div_nonneg (gammaSeq_nonneg hc _) hu.le)]
          intro i hi; fin_cases i
          · exact absurd hi (by simpa [k] using hst)
          · simp [k, uvec]
        simp only [hst, hstm, ↓reduceIte, hw_mid]; ring
      · have hw_zero : blockThreshWeight hp α β k uvec s = 0 := by
          refine le_antisymm ?_ (blockThreshWeight_nonneg hp α β k uvec s)
          rw [blockThreshWeight_le_iff hp α β k uvec s le_rfl]
          intro i hi; fin_cases i
          · exact absurd hi (by simpa [k] using hst)
          · exact absurd hi (by simpa [k] using hstm)
        simp only [hst, hstm, ↓reduceIte, hw_zero]; ring
  have hsum1 := summable_and_tsum_shift_nat ((summable_gammaSeq h).div_const u) t
  have hsum2 := summable_and_tsum_shift_nat ((summable_gammaSeq h).div_const u) (t + (m : ℤ))
  have hsum3 := summable_and_tsum_shift_nat ((summable_min_gammaSeq h (m : ℤ)).div_const u) t
  simp only [Int.natAbs_natCast] at hsum3
  rw [tsum_congr hw_eq, (hsum1.1.add hsum2.1).tsum_sub hsum3.1, hsum1.1.tsum_add hsum2.1,
    hsum1.2, hsum2.2, hsum3.2]
  simp only [tsum_div_const]; congr 1
  have h1 := gammaParam_mul_tsum h σ
  have h2 : gammaParam hp α β σ *
      ∑' δ : ℕ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + m)) = σ * chiParam hp α β m := by
    rw [chiParam_def, gammaParam_def, gammaParam_def, one_mul, Int.natAbs_natCast]; ring
  rw [show -gammaParam hp α β σ * ((∑' τ, gammaSeq hp α β τ) / u + (∑' τ, gammaSeq hp α β τ) / u -
        (∑' δ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + m))) / u) =
      -(2 * (gammaParam hp α β σ * ∑' τ, gammaSeq hp α β τ) - gammaParam hp α β σ *
        ∑' δ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + m))) / u by ring, h1, h2]
  ring

/-- Exact two-coordinate joint CDF formula for `causalMaxArma` at lag `κ : ℤ` and positive
threshold `u`: `P {X_t ≤ u, X_{t + κ} ≤ u} = exp (-σ (2 - χ_κ) / u)`. -/
theorem measureReal_causalMaxArma_pair_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P)
    (t κ : ℤ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | causalMaxArma hp α β Z t ω ≤ u ∧ causalMaxArma hp α β Z (t + κ) ω ≤ u} =
      Real.exp (-(σ * (2 - chiParam hp α β κ)) / u) := by
  rcases le_or_gt 0 κ with hκ | hκ
  · have hm : (κ.natAbs : ℤ) = κ := Int.natAbs_of_nonneg hκ
    simpa [hm] using measureReal_causalMaxArma_pair_nat_le h hσ hind hZ t κ.natAbs hu
  · have hm : (t + κ) + (κ.natAbs : ℤ) = t := by omega
    have hcomm : {ω | causalMaxArma hp α β Z t ω ≤ u ∧ causalMaxArma hp α β Z (t + κ) ω ≤ u} =
        {ω | causalMaxArma hp α β Z (t + κ) ω ≤ u ∧
          causalMaxArma hp α β Z ((t + κ) + (κ.natAbs : ℤ)) ω ≤ u} := by
      ext ω; simp only [Set.mem_ofPred_eq, hm, and_comm]
    have hnat := measureReal_causalMaxArma_pair_nat_le h hσ hind hZ (t + κ) κ.natAbs hu
    rw [show chiParam hp α β (κ.natAbs : ℤ) = chiParam hp α β κ by
      rw [chiParam_def, chiParam_def, Int.natAbs_natCast]] at hnat
    rwa [hcomm]

private lemma measureReal_le_of_hasLaw_frechet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hY : HasLaw Y (frechetScaleMeasure 1 σ) P)
    {u : ℝ} (hu : 0 < u) :
    P.real {ω | Y ω ≤ u} = Real.exp (-(σ / u)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 σ) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hσ
  rw [hY.measureReal_eq (p := fun y ↦ y ≤ u) measurableSet_Iic]
  change (frechetScaleMeasure 1 σ).real (Set.Iic u) = _
  rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos hσ hu, Real.rpow_neg_one, inv_div]

private lemma measureReal_compl_inter_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) :
    P.real (Bᶜ ∩ Aᶜ) = 1 - P.real A - P.real B + P.real (A ∩ B) := by
  have hcompl : Bᶜ ∩ Aᶜ = (A ∪ B)ᶜ := by ext ω; simp [and_comm]
  rw [hcompl, measureReal_compl₀ (hA.union hB), probReal_univ]
  have hreal := congrArg ENNReal.toReal (measure_union_add_inter₀ A hB (μ := P))
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
  simp only [← measureReal_def] at hreal; linarith

private lemma tendsto_exp_mul_sub_one_div (c : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.exp (c * x) - 1) / x) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field]

/-- **Proposition 3** (`Sections/chi.tex`) for the causal moving-maximum `causalMaxArma`:
`lim_{u → ∞} P(X_{t + κ} > u | X_t > u) = χ_κ`. -/
theorem tendsto_chi_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P)
    (t κ : ℤ) :
    Tendsto (fun u : ℝ ↦
        P.real {ω | u < causalMaxArma hp α β Z (t + κ) ω ∧ u < causalMaxArma hp α β Z t ω} /
          P.real {ω | u < causalMaxArma hp α β Z t ω})
      atTop (𝓝 (chiParam hp α β κ)) := by
  let χ := chiParam hp α β κ
  have hlaw : ∀ s : ℤ, HasLaw (causalMaxArma hp α β Z s) (frechetScaleMeasure 1 σ) P :=
    fun s ↦ hasLaw_causalMaxArma_of_gammaParam h hσ hind hZ s
  have heq : ∀ u : ℝ, 0 < u →
      P.real {ω | u < causalMaxArma hp α β Z (t + κ) ω ∧ u < causalMaxArma hp α β Z t ω} /
        P.real {ω | u < causalMaxArma hp α β Z t ω} =
      (1 - 2 * Real.exp (-(σ / u)) + Real.exp (-(2 - χ) * (σ / u))) /
        (1 - Real.exp (-(σ / u))) := fun u hu ↦ by
    let A : Set Ω := {ω | causalMaxArma hp α β Z t ω ≤ u}
    let B : Set Ω := {ω | causalMaxArma hp α β Z (t + κ) ω ≤ u}
    have hAm : NullMeasurableSet A P :=
      (hlaw t).aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
    have hBm : NullMeasurableSet B P :=
      (hlaw (t + κ)).aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
    have hPAB : P.real (A ∩ B) = Real.exp (-(2 - χ) * (σ / u)) := by
      have hpair := measureReal_causalMaxArma_pair_le h hσ hind hZ t κ hu
      change P.real (A ∩ B) = _ at hpair; rw [hpair]; congr 1; ring
    rw [show {ω | u < causalMaxArma hp α β Z (t + κ) ω ∧ u < causalMaxArma hp α β Z t ω} =
        Bᶜ ∩ Aᶜ by ext ω; simp [A, B],
      show {ω | u < causalMaxArma hp α β Z t ω} = Aᶜ by ext ω; simp [A],
      measureReal_compl_inter_compl hAm hBm, measureReal_compl₀ hAm, probReal_univ,
      measureReal_le_of_hasLaw_frechet hσ (hlaw t) hu,
      measureReal_le_of_hasLaw_frechet hσ (hlaw (t + κ)) hu, hPAB]
    ring_nf
  have hratio : Tendsto
      (fun x : ℝ ↦ (1 - 2 * Real.exp (-x) + Real.exp (-(2 - χ) * x)) / (1 - Real.exp (-x)))
      (𝓝[≠] 0) (𝓝 χ) := by
    have hlim : Tendsto
        (fun x : ℝ ↦ ((Real.exp (-(2 - χ) * x) - 1) / x - 2 * ((Real.exp (-1 * x) - 1) / x)) /
          (-((Real.exp (-1 * x) - 1) / x))) (𝓝[≠] 0) (𝓝 ((-(2 - χ) - 2 * (-1)) / (-(-1)))) :=
      ((tendsto_exp_mul_sub_one_div (-(2 - χ))).sub
        ((tendsto_exp_mul_sub_one_div (-1)).const_mul 2)).div
        (tendsto_exp_mul_sub_one_div (-1)).neg (by norm_num)
    rw [show ((-(2 - χ) - 2 * (-1)) / (-(-1)) : ℝ) = χ by ring] at hlim
    refine hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      rw [show ((Real.exp (-(2 - χ) * x) - 1) / x - 2 * ((Real.exp (-1 * x) - 1) / x)) /
          (-((Real.exp (-1 * x) - 1) / x)) =
          ((Real.exp (-(2 - χ) * x) - 1 - 2 * (Real.exp (-x) - 1)) / x) /
            ((1 - Real.exp (-x)) / x) by simp only [neg_one_mul]; ring,
        div_div_div_cancel_right₀ hx]
      congr 1; ring)
  have hσu : Tendsto (fun u : ℝ ↦ σ / u) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu; exact (div_pos hσ hu).ne'⟩
  refine (hratio.comp hσu).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu; exact (heq u hu).symm

/-- **Proposition 3** (`Sections/chi.tex`) transferred to an arbitrary stationary
`Max-ARMA(p, q)` process `X` with `frechetScaleMeasure 1 σ` marginals. -/
theorem tendsto_chi_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {γ σ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X)
    (hσ : 0 < σ) (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) (t κ : ℤ) :
    Tendsto (fun u : ℝ ↦
        P.real {ω | u < X (t + κ) ω ∧ u < X t ω} / P.real {ω | u < X t ω})
      atTop (𝓝 (chiParam hp α β κ)) := by
  obtain ⟨hstat, hγ_eq, hae⟩ :=
    isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ hX0
  have hX' := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hX'.1
  have hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P := fun s ↦ by
    simpa [hγ_eq] using hX'.2.2.2.2.1 s
  refine (tendsto_chi_causalMaxArma hstat hσ hX'.2.2.2.1 hZ t κ).congr' ?_
  filter_upwards with u
  rw [measureReal_congr (by filter_upwards [hae (t + κ), hae t] with ω h1 h2; simp only [h1, h2] :
      {ω | u < causalMaxArma hp α β Z (t + κ) ω ∧ u < causalMaxArma hp α β Z t ω} =ᵐ[P]
        {ω | u < X (t + κ) ω ∧ u < X t ω}),
    measureReal_congr (by filter_upwards [hae t] with ω h2; simp only [h2] :
      {ω | u < causalMaxArma hp α β Z t ω} =ᵐ[P] {ω | u < X t ω})]

/-- **Extremogram specialization** (`Sections/chi.tex`): for a stationary `Max-ARMA(p, q)`
process with `frechetScaleMeasure 1 σ` marginals, `c n = σ * n` satisfies
`n * P(|X_t| > c_n) → 1` and `ρ_{(1,∞),(1,∞)}(κ) = χ_κ`. -/
theorem tendsto_extremogram_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {γ σ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X)
    (hσ : 0 < σ) (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) (t κ : ℤ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | σ * (n : ℝ) < |X t ω|}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
          P.real {ω | X t ω / (σ * (n : ℝ)) ∈ Set.Ioi (1 : ℝ) ∧
            X (t + κ) ω / (σ * (n : ℝ)) ∈ Set.Ioi (1 : ℝ)} /
          P.real {ω | X (t + κ) ω / (σ * (n : ℝ)) ∈ Set.Ioi (1 : ℝ)})
        atTop (𝓝 (chiParam hp α β κ)) := by
  let _ : IsProbabilityMeasure P := ((isTwoSidedStationary_iff P X).mp hstat_X).1
  have hXt : HasLaw (X t) (frechetScaleMeasure 1 σ) P := hstat_X.hasLaw_eq hX0 t
  have hXtk : HasLaw (X (t + κ)) (frechetScaleMeasure 1 σ) P := hstat_X.hasLaw_eq hX0 (t + κ)
  constructor
  · have hpos : ∀ᵐ ω ∂P, 0 < X t ω := by
      have hr : P.real {ω | X t ω ≤ 0} = 0 := by
        rw [hXt.measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
        change (frechetScaleMeasure 1 σ).real (Set.Iic 0) = 0
        rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]
      exact ae_iff.mpr (by
        simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hr)
    have hsl : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_exp_mul_sub_one_div (-1)).neg.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x _; simp only [neg_one_mul]; ring)
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        by filter_upwards [Ici_mem_atTop (1 : ℕ)] with n hn
           exact inv_ne_zero (Nat.cast_ne_zero.mpr (by have : 1 ≤ n := hn; omega))⟩
    refine (hsl.comp hinv).congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have : 1 ≤ n := hn; omega)
    have hnullm : NullMeasurableSet {ω | X t ω ≤ σ * (n : ℝ)} P :=
      hXt.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
    have hprob := measureReal_le_of_hasLaw_frechet hσ hXt (mul_pos hσ hn_pos)
    rw [show σ / (σ * (n : ℝ)) = (n : ℝ)⁻¹ by field_simp [hσ.ne', hn_pos.ne']] at hprob
    rw [measureReal_congr (by filter_upwards [hpos] with ω hω; simp only [abs_of_pos hω] :
        {ω | σ * (n : ℝ) < |X t ω|} =ᵐ[P] {ω | σ * (n : ℝ) < X t ω}),
      show {ω | σ * (n : ℝ) < X t ω} = {ω | X t ω ≤ σ * (n : ℝ)}ᶜ by ext ω; simp,
      measureReal_compl₀ hnullm, probReal_univ, hprob]
    simp only [Function.comp_apply, div_eq_mul_inv, inv_inv, mul_comm]
  · have hcn : Tendsto (fun n : ℕ ↦ σ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hσ
    refine ((tendsto_chi_of_isMaxArmaProcess hX hstat_X hσ hX0 t κ).comp hcn).congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℕ)] with n hn
    have hcn_pos : 0 < σ * (n : ℝ) := mul_pos hσ (Nat.cast_pos.mpr (by have : 1 ≤ n := hn; omega))
    simp only [Function.comp_apply]
    rw [show {ω | X t ω / (σ * (n : ℝ)) ∈ Set.Ioi (1 : ℝ) ∧
          X (t + κ) ω / (σ * (n : ℝ)) ∈ Set.Ioi (1 : ℝ)} =
        {ω | σ * (n : ℝ) < X (t + κ) ω ∧ σ * (n : ℝ) < X t ω} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, one_lt_div hcn_pos, and_comm],
      show {ω | X (t + κ) ω / (σ * (n : ℝ)) ∈ Set.Ioi (1 : ℝ)} =
        {ω | σ * (n : ℝ) < X (t + κ) ω} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, one_lt_div hcn_pos],
      hXtk.measureReal_eq (p := fun y ↦ σ * (n : ℝ) < y) measurableSet_Ioi,
      hXt.measureReal_eq (p := fun y ↦ σ * (n : ℝ) < y) measurableSet_Ioi]

end Prop3

/-! ### 3. Remarks 5 and 6, and Max-ARMA(1, 0) -/

section RemarksAndOneZero

private lemma tsum_pow_div_nat (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun δ : ℕ ↦ r ^ (δ / p)) ∧ ∑' δ : ℕ, r ^ (δ / p) = (p : ℝ) / (1 - r) := by
  have hpart : ∀ N : ℕ, ∑ δ ∈ Finset.range (N * p), r ^ (δ / p) =
      (p : ℝ) * ∑ m ∈ Finset.range N, r ^ m := fun N ↦ by
    induction N with
    | zero => simp
    | succ n ihn =>
      rw [Nat.succ_mul, Finset.sum_range_add, ihn, Finset.sum_range_succ]
      have hc : ∑ j ∈ Finset.range p, r ^ ((n * p + j) / p) = ∑ _j ∈ Finset.range p, r ^ n :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [show (n * p + j) / p = n from by
            rw [Nat.mul_comm n p, Nat.mul_add_div hp, Nat.div_eq_of_lt (Finset.mem_range.mp hj),
              add_zero]]
      rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hsum : Summable (fun δ : ℕ ↦ r ^ (δ / p)) := by
    refine summable_of_sum_range_le (fun δ ↦ pow_nonneg hr0 _)
      (c := (p : ℝ) * ∑' m : ℕ, r ^ m) fun N ↦ ?_
    calc ∑ δ ∈ Finset.range N, r ^ (δ / p)
        ≤ ∑ δ ∈ Finset.range (N * p), r ^ (δ / p) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_right N hp)) (fun _ _ _ ↦ pow_nonneg hr0 _)
      _ = (p : ℝ) * ∑ m ∈ Finset.range N, r ^ m := hpart N
      _ ≤ (p : ℝ) * ∑' m : ℕ, r ^ m := mul_le_mul_of_nonneg_left
          (hgeo.sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hr0 _) (Nat.cast_nonneg p)
  have hmul : Tendsto (fun N : ℕ ↦ N * p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_right n hp)⟩
  have ht1 := hsum.hasSum.tendsto_sum_nat.comp hmul
  simp only [Function.comp_def, hpart] at ht1
  have ht2 : Tendsto (fun N : ℕ ↦ (p : ℝ) * ∑ m ∈ Finset.range N, r ^ m) atTop
      (𝓝 ((p : ℝ) / (1 - r))) := by
    have h := hgeo.hasSum.tendsto_sum_nat.const_mul (p : ℝ)
    rwa [tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at h
  exact ⟨hsum, tendsto_nhds_unique ht1 ht2⟩

/-- **Remark 5 (geometric decay bound)** (`Sections/chi.tex`): under stationarity, `χ_κ`
decays geometrically as `O((alphaMax hp α) ^ ((κ - q) / p))`. -/
theorem chiParam_le_mul_pow {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (κ : ℕ) :
    chiParam hp α β κ ≤
      gammaParam hp α β 1 * betaMax β * ((q : ℝ) + (p : ℝ) / (1 - alphaMax hp α)) *
        (alphaMax hp α) ^ ((κ - q) / p) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  set r := alphaMax hp α
  have hr_pos : 0 < r := hc.alphaMax_pos
  have hr_lt : r < 1 := h.alphaMax_lt_one
  obtain ⟨hpow_sum, hpow_tsum⟩ := tsum_pow_div_nat r hr_pos.le hr_lt hp
  have hβ_nn : 0 ≤ betaMax β := hc.betaMax_pos.le
  have hγ_nn : 0 ≤ gammaParam hp α β 1 := (gammaParam_pos h one_pos).le
  by_cases hκ : q ≤ κ
  · have hbound : ∀ δ : ℕ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ)) ≤
        (betaMax β * r ^ ((κ - q) / p)) * r ^ (δ / p) := fun δ ↦ by
      have hdiv : (κ - q) / p + δ / p ≤ (δ + κ - q) / p := (Nat.le_div_iff_mul_le hp).mpr (by
        have := Nat.div_mul_le_self (κ - q) p; have := Nat.div_mul_le_self δ p
        rw [Nat.add_mul]; omega)
      calc min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ))
          ≤ gammaSeq hp α β (δ + κ) := min_le_right _ _
        _ ≤ betaMax β * r ^ ((δ + κ - q) / p) := gammaSeq_le_betaMax_mul_pow h (δ + κ)
        _ ≤ betaMax β * r ^ ((κ - q) / p + δ / p) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_lt.le hdiv) hβ_nn
        _ = (betaMax β * r ^ ((κ - q) / p)) * r ^ (δ / p) := by rw [pow_add]; ring
    have htsum_le := (summable_min_gammaSeq h κ).tsum_le_tsum hbound
      (hpow_sum.mul_left (betaMax β * r ^ ((κ - q) / p)))
    rw [tsum_mul_left, hpow_tsum] at htsum_le
    have hq_le : (p : ℝ) / (1 - r) ≤ (q : ℝ) + (p : ℝ) / (1 - r) :=
      le_add_of_nonneg_left (Nat.cast_nonneg q)
    rw [chiParam_def, Int.natAbs_natCast]
    nlinarith [mul_le_mul_of_nonneg_left htsum_le hγ_nn,
      mul_nonneg hγ_nn (mul_nonneg hβ_nn (pow_nonneg hr_pos.le ((κ - q) / p)))]
  · have hmaj : Summable (fun τ : ℕ ↦ betaMax β * r ^ ((τ - q) / p)) :=
      (summable_nat_add_iff q).mp ((hpow_sum.mul_left (betaMax β)).congr fun δ ↦ by simp)
    have h1 := (summable_gammaSeq h).tsum_le_tsum (gammaSeq_le_betaMax_mul_pow h) hmaj
    have hsplit := hmaj.sum_add_tsum_nat_add q
    have hcongr : ∑ τ ∈ Finset.range q, betaMax β * r ^ ((τ - q) / p) =
        ∑ _τ ∈ Finset.range q, betaMax β := Finset.sum_congr rfl fun τ hτ ↦ by
      simp [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hτ).le]
    have hhead : ∑ τ ∈ Finset.range q, betaMax β * r ^ ((τ - q) / p) = (q : ℝ) * betaMax β := by
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htail : ∑' δ : ℕ, betaMax β * r ^ ((δ + q - q) / p) = betaMax β * ((p : ℝ) / (1 - r)) := by
      simp_rw [Nat.add_sub_cancel, tsum_mul_left, hpow_tsum]
    rw [hhead, htail] at hsplit
    have hone : (1 : ℝ) ≤ gammaParam hp α β 1 * betaMax β * ((q : ℝ) + (p : ℝ) / (1 - r)) := by
      nlinarith [gammaParam_mul_tsum h 1]
    simpa [Nat.sub_eq_zero_of_le (not_le.mp hκ).le] using (chiParam_le_one h κ).trans hone

/-- **Remark 5** (`Sections/chi.tex`): `lim_{κ → ∞} χ_κ = 0` under stationarity. -/
theorem tendsto_chiParam_atTop_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) :
    Tendsto (fun κ : ℕ ↦ chiParam hp α β κ) atTop (𝓝 0) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hdiv : Tendsto (fun κ : ℕ ↦ (κ - q) / p) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨b * p + q, fun κ hκ ↦ (Nat.le_div_iff_mul_le hp).mpr (by omega)⟩
  have hpow :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.alphaMax_pos.le h.alphaMax_lt_one).comp hdiv
  have hrhs : Tendsto (fun κ : ℕ ↦ gammaParam hp α β 1 * betaMax β *
      ((q : ℝ) + (p : ℝ) / (1 - alphaMax hp α)) * (alphaMax hp α) ^ ((κ - q) / p))
      atTop (𝓝 0) := by
    simpa using hpow.const_mul
      (gammaParam hp α β 1 * betaMax β * ((q : ℝ) + (p : ℝ) / (1 - alphaMax hp α)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun κ ↦ chiParam_nonneg h κ) (fun κ ↦ chiParam_le_mul_pow h κ)

/-- **Remark 6 (Part 1)** (`Sections/chi.tex`): if `1 > α₁ > ... > α_p > 0` and
`1 = β₀ > β₁ > ... > β_q > 0`, then `τ ↦ γ_τ` is strictly decreasing on `ℕ`. -/
theorem strictAnti_gammaSeq_of_strictAnti {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    (hα_pos : ∀ i : Fin p, 0 < α i)
    (hα_dec : ∀ i : Fin p, ∀ hi : i.1 + 1 < p, α ⟨i.1 + 1, hi⟩ < α i)
    (hβ_pos : ∀ j : Fin (q + 1), 0 < β j)
    (hβ_dec : ∀ j : Fin (q + 1), ∀ hj : j.1 + 1 < q + 1, β ⟨j.1 + 1, hj⟩ < β j) :
    StrictAnti (gammaSeq hp α β) := by
  refine strictAnti_nat_of_succ_lt fun τ ↦ ?_
  obtain ⟨ja, hja, hval⟩ := exists_mem_eq_gammaSeq hp α β (τ + 1)
  rw [← hval]; rw [mem_maxArmaIndexSet] at hja
  by_cases ha0 : ∃ i : Fin p, 1 ≤ (ja.2 i).1
  · obtain ⟨i, hi⟩ := ha0
    have hi_term : 1 ≤ (i.1 + 1) * (ja.2 i).1 := Nat.mul_pos (Nat.succ_pos i.1) hi
    have hsi : (ja.2 i).1 - 1 < τ + 1 := by
      have := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
    have hsk : ∀ k ≠ i, (ja.2 k).1 < τ + 1 := fun k hk ↦ by
      have : (ja.2 k).1 ≤ (k.1 + 1) * (ja.2 k).1 := by nlinarith
      have := Finset.add_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) hk.symm
      omega
    by_cases hi0 : i.1 = 0
    · let b : Fin p → Fin (τ + 1) := fun k ↦
        if hk : k = i then ⟨(ja.2 i).1 - 1, hsi⟩ else ⟨(ja.2 k).1, hsk k hk⟩
      have hbi : (b i).1 + 1 = (ja.2 i).1 := by simp [b]; omega
      have her_sum : ∑ k ∈ Finset.univ.erase i, (k.1 + 1) * (b k).1 =
          ∑ k ∈ Finset.univ.erase i, (k.1 + 1) * (ja.2 k).1 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [b, (Finset.mem_erase.mp hk).1]
      have hsum_b : ∑ k : Fin p, (k.1 + 1) * (b k).1 + 1 =
          ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (k.1 + 1) * (b k).1) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ (k.1 + 1) * (ja.2 k).1) (Finset.mem_univ i),
          her_sum, hi0]
        simp only [zero_add, one_mul]; omega
      have hmem : (ja.1, b) ∈ maxArmaIndexSet p q τ := by
        rw [mem_maxArmaIndexSet]; dsimp only; omega
      have her_prod : ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 =
          ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 :=
        Finset.prod_congr rfl fun k hk ↦ by simp [b, (Finset.mem_erase.mp hk).1]
      have hprod : ∏ k : Fin p, α k ^ (ja.2 k).1 = α i * ∏ k : Fin p, α k ^ (b k).1 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (ja.2 k).1) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (b k).1) (Finset.mem_univ i),
          her_prod, ← hbi, pow_succ']; ring
      have hlt : α i * (β ja.1 * ∏ k : Fin p, α k ^ (b k).1) <
          β ja.1 * ∏ k : Fin p, α k ^ (b k).1 := by
        simpa using mul_lt_mul_of_pos_right (h.alpha_lt_one i)
          (mul_pos (hβ_pos ja.1) (Finset.prod_pos fun k _ ↦ pow_pos (hα_pos k) _))
      rw [show β ja.1 * ∏ k : Fin p, α k ^ (ja.2 k).1 =
        α i * (β ja.1 * ∏ k : Fin p, α k ^ (b k).1) by rw [hprod]; ring]
      exact hlt.trans_le (le_gammaSeq_of_mem hp α β hmem)
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      let i' : Fin p := ⟨i.1 - 1, by omega⟩
      have hi'_ne : i' ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
      have hsi' : (ja.2 i').1 + 1 < τ + 1 := by
        have := Finset.add_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i') hi'_ne.symm
        have hi'_eq : i'.1 = i.1 - 1 := rfl
        nlinarith
      let b : Fin p → Fin (τ + 1) := fun k ↦
        if hk : k = i then ⟨(ja.2 i).1 - 1, hsi⟩
        else if hk' : k = i' then ⟨(ja.2 i').1 + 1, hsi'⟩ else ⟨(ja.2 k).1, hsk k hk⟩
      have hbi : (b i).1 + 1 = (ja.2 i).1 := by simp [b]; omega
      have hbi' : (b i').1 = (ja.2 i').1 + 1 := by simp [b, hi'_ne]
      let S := (Finset.univ.erase i).erase i'
      have hi'_mem : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi'_ne, Finset.mem_univ i'⟩
      have hsum_b : ∑ k : Fin p, (k.1 + 1) * (b k).1 + 1 =
          ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (k.1 + 1) * (b k).1) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (k.1 + 1) * (b k).1) hi'_mem,
          ← Finset.add_sum_erase Finset.univ (fun k ↦ (k.1 + 1) * (ja.2 k).1) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (k.1 + 1) * (ja.2 k).1) hi'_mem]
        have her : ∑ k ∈ S, (k.1 + 1) * (b k).1 = ∑ k ∈ S, (k.1 + 1) * (ja.2 k).1 :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [b, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
        have hi_eq : i.1 = i'.1 + 1 := by dsimp [i']; omega
        change (i.1 + 1) * (b i).1 + ((i'.1 + 1) * (b i').1 + ∑ k ∈ S, (k.1 + 1) * (b k).1) + 1 =
          (i.1 + 1) * (ja.2 i).1 + ((i'.1 + 1) * (ja.2 i').1 + ∑ k ∈ S, (k.1 + 1) * (ja.2 k).1)
        rw [her, ← hbi, hbi', hi_eq]; ring
      have hmem : (ja.1, b) ∈ maxArmaIndexSet p q τ := by
        rw [mem_maxArmaIndexSet]; dsimp only; omega
      have hprod_a : ∏ k : Fin p, α k ^ (ja.2 k).1 =
          α i ^ (ja.2 i).1 * (α i' ^ (ja.2 i').1 * ∏ k ∈ S, α k ^ (ja.2 k).1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (ja.2 k).1) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ α k ^ (ja.2 k).1) hi'_mem]
      have herase : ∏ k ∈ S, α k ^ (b k).1 = ∏ k ∈ S, α k ^ (ja.2 k).1 :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [b, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
      have hprod_b : ∏ k : Fin p, α k ^ (b k).1 =
          α i ^ (b i).1 * (α i' ^ (b i').1 * ∏ k ∈ S, α k ^ (ja.2 k).1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (b k).1) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ α k ^ (b k).1) hi'_mem, herase]
      have hα_lt : α i < α i' := by
        simpa [show (⟨i'.1 + 1, by dsimp [i']; omega⟩ : Fin p) = i from
          Fin.ext (by dsimp [i']; omega)] using hα_dec i' (by dsimp [i']; omega)
      have hrem_pos : 0 < β ja.1 * (α i ^ (b i).1 * α i' ^ (ja.2 i').1 *
          ∏ k ∈ S, α k ^ (ja.2 k).1) := mul_pos (hβ_pos ja.1) (mul_pos
        (mul_pos (pow_pos (hα_pos i) _) (pow_pos (hα_pos i') _))
        (Finset.prod_pos fun k _ ↦ pow_pos (hα_pos k) _))
      have hlt := mul_lt_mul_of_pos_right hα_lt hrem_pos
      rw [show α i * (β ja.1 * (α i ^ (b i).1 * α i' ^ (ja.2 i').1 *
            ∏ k ∈ S, α k ^ (ja.2 k).1)) = β ja.1 * ∏ k : Fin p, α k ^ (ja.2 k).1 by
          rw [hprod_a, ← hbi, pow_succ']; ring,
        show α i' * (β ja.1 * (α i ^ (b i).1 * α i' ^ (ja.2 i').1 *
            ∏ k ∈ S, α k ^ (ja.2 k).1)) = β ja.1 * ∏ k : Fin p, α k ^ (b k).1 by
          rw [hprod_b, hbi', pow_succ']; ring] at hlt
      exact hlt.trans_le (le_gammaSeq_of_mem hp α β hmem)
  · push Not at ha0
    have haz : ∀ i : Fin p, (ja.2 i).1 = 0 := fun i ↦ Nat.lt_one_iff.mp (ha0 i)
    have hj_eq : ja.1.1 = τ + 1 := by
      have : ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [haz i]
      omega
    have hj_le : τ + 1 ≤ q := hj_eq ▸ Nat.lt_succ_iff.mp ja.1.2
    let j' : Fin (q + 1) := ⟨τ, by omega⟩; let b : Fin p → Fin (τ + 1) := fun _ ↦ 0
    have hβ_lt : β ja.1 < β j' := by
      simpa [show (⟨j'.1 + 1, by dsimp [j']; omega⟩ : Fin (q + 1)) = ja.1 from
        Fin.ext (by dsimp [j']; omega)] using hβ_dec j' (by dsimp [j']; omega)
    have hle_b := le_gammaSeq_of_mem hp α β (by simp [mem_maxArmaIndexSet, j', b] :
      (j', b) ∈ maxArmaIndexSet p q τ)
    simp only [b, Fin.val_zero, pow_zero, Finset.prod_const_one, mul_one] at hle_b
    rw [Finset.prod_eq_one (fun i _ ↦ by simp [haz i]), mul_one]
    exact hβ_lt.trans_le hle_b

/-- **Remark 6 (Part 2)** (`Sections/chi.tex`): when `γ_τ` is antitone (in particular under the
strictly decreasing hypotheses of `strictAnti_gammaSeq_of_strictAnti`),
`χ_κ = 1 - γ * ∑_{τ < κ} γ_τ` for every `κ : ℕ`. -/
theorem chiParam_eq_one_sub_sum_range {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    (hanti : Antitone (gammaSeq hp α β)) (κ : ℕ) :
    chiParam hp α β κ = 1 - gammaParam hp α β 1 * ∑ τ ∈ Finset.range κ, gammaSeq hp α β τ := by
  have hmin : ∀ δ : ℕ, min (gammaSeq hp α β δ) (gammaSeq hp α β (δ + κ)) =
      gammaSeq hp α β (δ + κ) := fun δ ↦ min_eq_right (hanti (Nat.le_add_right δ κ))
  rw [chiParam_def]; simp only [Int.natAbs_natCast, hmin]
  have hsplit := (summable_gammaSeq h).sum_add_tsum_nat_add κ
  rw [show ∑' δ : ℕ, gammaSeq hp α β (δ + κ) =
      (∑' τ : ℕ, gammaSeq hp α β τ) - ∑ τ ∈ Finset.range κ, gammaSeq hp α β τ by linarith,
    mul_sub, gammaParam_mul_tsum h 1]

/-- **Remark 6 (Part 2, `partialGammaSum` form)** (`Sections/chi.tex`): for `1 ≤ κ`,
`χ_κ = 1 - γ * partialGammaSum hp α β (κ - 1)`. -/
theorem chiParam_eq_one_sub_partialGammaSum {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    (hanti : Antitone (gammaSeq hp α β)) {κ : ℕ} (hκ : 1 ≤ κ) :
    chiParam hp α β κ = 1 - gammaParam hp α β 1 * partialGammaSum hp α β (κ - 1) := by
  rw [chiParam_eq_one_sub_sum_range h hanti κ, partialGammaSum_def, Nat.sub_add_cancel hκ]

private lemma one_sub_mul_geom_sum (x : ℝ) (n : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ihn => rw [Finset.sum_range_succ, mul_add, ihn, pow_succ]; ring

/-- **Max-ARMA(1, 0) specialization** (`Sections/chi.tex`): `χ_κ = α₁^{|κ|}`. -/
theorem chiParam_one_zero {α : Fin 1 → ℝ} {β : Fin 1 → ℝ}
    (h : IsStationaryMaxArmaCoeffs (le_refl 1) α β) (κ : ℤ) :
    chiParam (le_refl 1) α β κ = α 0 ^ κ.natAbs := by
  have hc : IsMaxArmaCoeffs (le_refl 1) α β :=
    ((isStationaryMaxArmaCoeffs_iff (le_refl 1) α β).mp h).1
  have hanti : Antitone (gammaSeq (le_refl 1) α β) := fun m n hmn ↦ by
    rw [gammaSeq_one_zero hc.beta_zero m, gammaSeq_one_zero hc.beta_zero n]
    exact pow_le_pow_of_le_one (hc.alpha_nonneg 0) (h.alpha_lt_one 0).le hmn
  have hsum : ∑ τ ∈ Finset.range κ.natAbs, gammaSeq (le_refl 1) α β τ =
      ∑ τ ∈ Finset.range κ.natAbs, α 0 ^ τ :=
    Finset.sum_congr rfl fun τ _ ↦ gammaSeq_one_zero hc.beta_zero τ
  rw [show chiParam (le_refl 1) α β κ = chiParam (le_refl 1) α β (κ.natAbs : ℤ) by
      rw [chiParam_def, chiParam_def, Int.natAbs_natCast],
    chiParam_eq_one_sub_sum_range h hanti κ.natAbs, gammaParam_one_zero h, hsum,
    one_sub_mul_geom_sum]
  ring

end RemarksAndOneZero

/-! ### 4. Positivity Criterion and Discussion Erratum Counterexample -/

section DiscussionErratum

/-- If `0 < α₁`, then every impulse-response weight `γ_τ` is strictly positive. -/
theorem gammaSeq_pos_of_alpha_fst_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (hα0 : 0 < α ⟨0, hp⟩) (τ : ℕ) :
    0 < gammaSeq hp α β τ := by
  induction τ with
  | zero => rw [gammaSeq_zero, hc.beta_zero]; exact one_pos
  | succ τ ih =>
    simpa using (mul_pos hα0 ih).trans_le (alpha_mul_gammaSeq_le hp α β ⟨0, hp⟩ τ)

/-- Sufficient condition for positive extremal dependence at all lags (`Sections/discuss.tex`):
if `0 < α₁`, then `0 < χ_κ` for every `κ : ℤ`. -/
theorem chiParam_pos_of_alpha_fst_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (hα0 : 0 < α ⟨0, hp⟩)
    (κ : ℤ) :
    0 < chiParam hp α β κ := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hmin_pos := lt_min (gammaSeq_pos_of_alpha_fst_pos hc hα0 0)
    (gammaSeq_pos_of_alpha_fst_pos hc hα0 (0 + κ.natAbs))
  have hle := (summable_min_gammaSeq h κ).le_tsum 0 fun δ _ ↦
    le_min (gammaSeq_nonneg hc δ) (gammaSeq_nonneg hc (δ + κ.natAbs))
  rw [chiParam_def]
  exact mul_pos (gammaParam_pos h one_pos) (hmin_pos.trans_le hle)

private lemma gammaSeq_two_zero_odd_eq_zero (τ : ℕ) (hτ : Odd τ) :
    gammaSeq (by omega : 1 ≤ 2) (![0, 1 / 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) τ = 0 := by
  let α : Fin 2 → ℝ := ![0, 1 / 2]; let β : Fin 1 → ℝ := ![1]
  rw [gammaSeq_def]; refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro ja hja; rw [mem_maxArmaIndexSet] at hja
    have hsum : (ja.2 0).1 + 2 * (ja.2 1).1 = τ := by
      simpa [Nat.lt_one_iff.mp ja.1.2, Fin.sum_univ_two] using hja
    have ha0 : (ja.2 0).1 ≠ 0 := fun hz ↦
      (Nat.not_even_iff_odd.mpr hτ) ⟨(ja.2 1).1, by omega⟩
    rw [Fin.prod_univ_two, show α 0 ^ (ja.2 0).1 = 0 by simp [α, zero_pow ha0], zero_mul, mul_zero]
  · obtain ⟨ja, hja⟩ := maxArmaIndexSet_nonempty (by omega : 1 ≤ 2) 0 τ
    have h0 : (0 : ℝ) ≤ β ja.1 * ∏ i : Fin 2, α i ^ (ja.2 i).1 :=
      mul_nonneg (by rw [Fin.eq_zero ja.1]; norm_num [β])
        (Finset.prod_nonneg fun i _ ↦ by fin_cases i <;> norm_num [α])
    exact h0.trans (Finset.le_sup' (f := fun ja ↦ β ja.1 * ∏ i : Fin 2, α i ^ (ja.2 i).1) hja)

/-- For `p = 2, q = 0, α = ![0, 1/2], β = ![1]`, the coefficients are stationary and `χ_κ = 0` at
every odd lag `κ`. -/
theorem chiParam_two_zero_odd_eq_zero :
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) (![0, 1 / 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) ∧
      ∀ κ : ℤ, Odd κ.natAbs →
        chiParam (by omega : 1 ≤ 2) (![0, 1 / 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) κ = 0 := by
  set α : Fin 2 → ℝ := ![0, 1 / 2]; set β : Fin 1 → ℝ := ![1]
  have hstat : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β := by
    rw [isStationaryMaxArmaCoeffs_iff, isMaxArmaCoeffs_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [α], by norm_num [α], by norm_num [β],
      fun j ↦ by fin_cases j; norm_num [β], by norm_num [β]⟩,
      fun i ↦ by fin_cases i <;> norm_num [α]⟩
  have hc : IsMaxArmaCoeffs (by omega : 1 ≤ 2) α β :=
    ((isStationaryMaxArmaCoeffs_iff _ α β).mp hstat).1
  refine ⟨hstat, fun κ hκ ↦ ?_⟩
  rw [chiParam_def]
  have hmin0 : ∀ δ : ℕ,
      min (gammaSeq (by omega : 1 ≤ 2) α β δ) (gammaSeq (by omega : 1 ≤ 2) α β (δ + κ.natAbs)) =
        0 := fun δ ↦ by
    by_cases hδ : Odd δ
    · rw [gammaSeq_two_zero_odd_eq_zero δ hδ, min_eq_left (gammaSeq_nonneg hc _)]
    · rw [gammaSeq_two_zero_odd_eq_zero (δ + κ.natAbs) ((Nat.not_odd_iff_even.mp hδ).add_odd hκ),
        min_eq_right (gammaSeq_nonneg hc _)]
  simp_rw [hmin0]; simp

/-- **Discussion erratum counterexample** (`Sections/discuss.tex`):
The Discussion claims that every stationary `Max-ARMA(p, q)` process is asymptotically dependent at
all lags (`χ_τ > 0` for all `τ ≥ 1`). For `p = 2, q = 0, α = ![0, 1/2], β = ![1]`, the coefficients
satisfy `IsStationaryMaxArmaCoeffs`, yet `χ_1 = 0` and there exists a stationary `Max-ARMA(2, 0)`
process with unit Fréchet marginals whose lag-1 extremal dependence limit equals `0`. -/
theorem counterexample_discuss_all_lags_chi_pos :
    let α : Fin 2 → ℝ := ![0, 1 / 2]
    let β : Fin 1 → ℝ := ![1]
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β ∧
      chiParam (by omega : 1 ≤ 2) α β 1 = 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
        IsMaxArmaProcess P X Z (by omega : 1 ≤ 2) α β (gammaParam (by omega) α β 1) ∧
        IsTwoSidedStationary P X ∧
        (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 1) P) ∧
        Tendsto (fun u : ℝ ↦ P.real {ω | u < X (0 + 1) ω ∧ u < X 0 ω} /
            P.real {ω | u < X 0 ω})
          atTop (𝓝 0) := by
  let α : Fin 2 → ℝ := ![0, 1 / 2]; let β : Fin 1 → ℝ := ![1]
  obtain ⟨hstat, hodd⟩ := chiParam_two_zero_odd_eq_zero
  have hchi1 : chiParam (by omega : 1 ≤ 2) α β 1 = 0 := hodd 1 (by decide)
  obtain ⟨Ω, instM, P, X, Z, hX, hstatX, hmarg⟩ :=
    exists_stationary_maxArmaProcess (by omega : 1 ≤ 2) α β hstat one_pos
  have hlim := tendsto_chi_of_isMaxArmaProcess hX hstatX one_pos (hmarg 0) 0 1
  rw [hchi1] at hlim
  exact ⟨hstat, hchi1, Ω, instM, P, X, Z, hX, hstatX, hmarg, hlim⟩

end DiscussionErratum

end Papers.arxiv_2403_16590
