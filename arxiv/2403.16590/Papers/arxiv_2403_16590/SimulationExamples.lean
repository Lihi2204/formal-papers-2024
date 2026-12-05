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

/-!
# Table 1 Verification for Simulated Stationary Max-ARMA(p, q) Series

Formalization of Table 1 and Series 1–4 (`Sections/sim.tex`,
lines 11–29, `arXiv:2403.16590v1`): stationarity, identifiability (including the Series 3
erratum showing `β_2, β_3` unidentifiable), exact rational values and Table 1 interval bounds for
`γ`, `θ`, and `χ_1, χ_2, χ_3` (noting exact Series 1 `χ_1 = 116/131 ≈ 0.8855 ∈ (0.88, 0.89)` vs
printed `0.88`), and stationary process existence witnesses.

## Source correspondence & errata
* `arXiv:2403.16590v1`: `Sections/sim.tex` (L11–29, Table 1).
* Erratum: `Sections/sim.tex` L11 claims Series 3 has all parameters chosen to ensure
  identifiability, whereas `β_2 = 1` and `β_3 = 0.9` are not identifiable
  (`series3_beta_unidentifiable`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2403_16590

section Table1Series

/-- Autoregressive parameter vector `α = (0.85, 0.77, 0.7)` for Table 1 Series 1. -/
def series1Alpha : Fin 3 → ℝ := ![0.85, 0.77, 0.7]
/-- Moving-average parameter vector `β = (1)` (`q = 0`) for Table 1 Series 1. -/
def series1Beta : Fin 1 → ℝ := ![1]
/-- Autoregressive parameter vector `α = (0.3, 0, 0.1)` for Table 1 Series 2. -/
def series2Alpha : Fin 3 → ℝ := ![0.3, 0, 0.1]
/-- Moving-average parameter vector `β = (1)` (`q = 0`) for Table 1 Series 2. -/
def series2Beta : Fin 1 → ℝ := ![1]
/-- Autoregressive parameter vector `α = (0.85, 0.77, 0.7)` for Table 1 Series 3. -/
def series3Alpha : Fin 3 → ℝ := ![0.85, 0.77, 0.7]
/-- Moving-average parameter vector `β = (1, 2, 1, 0.9)` (`q = 3`) for Table 1 Series 3. -/
def series3Beta : Fin 4 → ℝ := ![1, 2, 1, 0.9]
/-- Autoregressive parameter vector `α = (0.85, 0.77, 0.7)` for Table 1 Series 4. -/
def series4Alpha : Fin 3 → ℝ := ![0.85, 0.77, 0.7]
/-- Moving-average parameter vector `β = (1, 50, 10, 5)` (`q = 3`) for Table 1 Series 4. -/
def series4Beta : Fin 4 → ℝ := ![1, 50, 10, 5]

/-- Definitional unfolding of `series1Alpha`. -/
theorem series1Alpha_def : series1Alpha = ![0.85, 0.77, 0.7] := by rfl
/-- Definitional unfolding of `series1Beta`. -/
theorem series1Beta_def : series1Beta = ![1] := by rfl
/-- Definitional unfolding of `series2Alpha`. -/
theorem series2Alpha_def : series2Alpha = ![0.3, 0, 0.1] := by rfl
/-- Definitional unfolding of `series2Beta`. -/
theorem series2Beta_def : series2Beta = ![1] := by rfl
/-- Definitional unfolding of `series3Alpha`. -/
theorem series3Alpha_def : series3Alpha = ![0.85, 0.77, 0.7] := by rfl
/-- Definitional unfolding of `series3Beta`. -/
theorem series3Beta_def : series3Beta = ![1, 2, 1, 0.9] := by rfl
/-- Definitional unfolding of `series4Alpha`. -/
theorem series4Alpha_def : series4Alpha = ![0.85, 0.77, 0.7] := by rfl
/-- Definitional unfolding of `series4Beta`. -/
theorem series4Beta_def : series4Beta = ![1, 50, 10, 5] := by rfl

private lemma isStationary_three {q : ℕ} {α : Fin 3 → ℝ} {β : Fin (q + 1) → ℝ}
    (hα : 0 ≤ α 0 ∧ α 0 < 1 ∧ 0 ≤ α 1 ∧ α 1 < 1 ∧ 0 < α 2 ∧ α 2 < 1)
    (hb : β 0 = 1 ∧ (∀ j, 0 ≤ β j) ∧ 0 < β ⟨q, Nat.lt_succ_self q⟩) :
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) α β :=
  (isStationaryMaxArmaCoeffs_iff _ α β).mpr ⟨(isMaxArmaCoeffs_iff _ α β).mpr
    ⟨fun i ↦ by fin_cases i <;> [exact hα.1; exact hα.2.2.1; exact hα.2.2.2.2.1.le],
      hα.2.2.2.2.1, hb.1, hb.2.1, hb.2.2⟩,
    fun i ↦ by fin_cases i <;> [exact hα.2.1; exact hα.2.2.2.1; exact hα.2.2.2.2.2]⟩

/-- Series 1 coefficients satisfy `IsStationaryMaxArmaCoeffs`. -/
theorem series1_isStationary :
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) series1Alpha series1Beta := by
  rw [series1Alpha_def, series1Beta_def]
  exact isStationary_three (by norm_num) ⟨rfl, fun j ↦ by fin_cases j; norm_num, by norm_num⟩
/-- Series 2 coefficients satisfy `IsStationaryMaxArmaCoeffs`. -/
theorem series2_isStationary :
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) series2Alpha series2Beta := by
  rw [series2Alpha_def, series2Beta_def]
  exact isStationary_three (by norm_num) ⟨rfl, fun j ↦ by fin_cases j; norm_num, by norm_num⟩
/-- Series 3 coefficients satisfy `IsStationaryMaxArmaCoeffs`. -/
theorem series3_isStationary :
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) series3Alpha series3Beta := by
  rw [series3Alpha_def, series3Beta_def]
  exact isStationary_three (by norm_num) ⟨rfl, fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩
/-- Series 4 coefficients satisfy `IsStationaryMaxArmaCoeffs`. -/
theorem series4_isStationary :
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) series4Alpha series4Beta := by
  rw [series4Alpha_def, series4Beta_def]
  exact isStationary_three (by norm_num) ⟨rfl, fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩

/-- Series 1 has all three autoregressive coefficients identifiable via Proposition 1. -/
theorem series1_identifiable :
    ∀ i : Fin 3, IsArCoeffIdentifiable (by omega : 1 ≤ 3) series1Alpha series1Beta i := by
  refine isArCoeffIdentifiable_pureAR_of_pair_bounds series1_isStationary
    (by rw [series1Alpha_def]; norm_num) fun k hk ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · have hp2 : pairArMax series1Alpha 2 ≤ 0.85 * 0.85 :=
      (pairArMax_le_iff series1Alpha (by omega)).mpr fun j hj ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; interval_cases j
        rw [arCoeff_def, series1Alpha_def]; norm_num
    rw [arCoeff_def, series1Alpha_def]; norm_num; rw [series1Alpha_def] at hp2; linarith
  · have hp3 : pairArMax series1Alpha 3 ≤ 0.85 * 0.77 :=
      (pairArMax_le_iff series1Alpha (by omega)).mpr fun j hj ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; interval_cases j
        rw [arCoeff_def, series1Alpha_def]; norm_num
    rw [arCoeff_def, series1Alpha_def]; norm_num; rw [series1Alpha_def] at hp3; linarith

/-- Series 2 identifiability: `α_1` and `α_3` are identifiable whereas `α_2 = 0` is not. -/
theorem series2_identifiability :
    IsArCoeffIdentifiable (by omega : 1 ≤ 3) series2Alpha series2Beta 0 ∧
      ¬ IsArCoeffIdentifiable (by omega : 1 ≤ 3) series2Alpha series2Beta 1 ∧
      IsArCoeffIdentifiable (by omega : 1 ≤ 3) series2Alpha series2Beta 2 := by
  have hc := ((isStationaryMaxArmaCoeffs_iff _ _ _).mp series2_isStationary).1
  refine ⟨?_, not_isArCoeffIdentifiable_of_eq_zero (by omega) _ _
    (by rw [series2Alpha_def]; norm_num), ?_⟩
  · rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 0]; refine ⟨1, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update series2Alpha 0 0) series2Beta 1 <
        0.3 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]; rintro ⟨j, a⟩ hja
      rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja
      rw [Fin.eq_zero j, series2Beta_def, show (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 from rfl, one_mul,
        Fin.prod_univ_three]
      have ha0 : (a 0).1 = 1 := by simp at hja; omega
      rw [ha0, Function.update_self]; norm_num
    let a : Fin 3 → Fin 2 := ![1, 0, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) series2Alpha series2Beta
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((0 : Fin 1), a) ∈ _)
    have hval : series2Beta 0 * ∏ k : Fin 3, series2Alpha k ^ (a k).1 = 0.3 := by
      rw [Fin.prod_univ_three, series2Alpha_def, series2Beta_def]; norm_num [a]
    dsimp only at hle; linarith
  · rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 2]; refine ⟨3, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update series2Alpha 2 0) series2Beta 3 <
        0.1 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]; rintro ⟨j, a⟩ hja
      rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja
      rw [Fin.eq_zero j, series2Beta_def, show (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 from rfl, one_mul,
        Fin.prod_univ_three]
      by_cases ha2 : (a 2).1 = 0
      · by_cases ha1 : (a 1).1 = 0
        · have ha0 : (a 0).1 = 3 := by simp at hja; omega
          rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
            series2Alpha_def, ha0, ha1, ha2]; norm_num
        · rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), series2Alpha_def,
            show (![0.3, 0, 0.1] : Fin 3 → ℝ) 1 = 0 from rfl, zero_pow ha1, mul_zero, zero_mul]
          norm_num
      · rw [Function.update_self, zero_pow ha2, mul_zero]; norm_num
    let a : Fin 3 → Fin 4 := ![0, 0, 1]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) series2Alpha series2Beta
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((0 : Fin 1), a) ∈ _)
    have hval : series2Beta 0 * ∏ k : Fin 3, series2Alpha k ^ (a k).1 = 0.1 := by
      rw [Fin.prod_univ_three, series2Alpha_def, series2Beta_def]; norm_num [a]
    dsimp only at hle; linarith

private lemma not_maIdent_series3_of {j : Fin 4} {T : ℕ} (a : Fin 3 → Fin (T + 1))
    (ha : 1 + ∑ k : Fin 3, (k.1 + 1) * (a k).1 = T) (hj : j.1 = T)
    (hbd : series3Beta j <
      Function.update series3Beta j 0 1 * ∏ k : Fin 3, series3Alpha k ^ (a k).1) :
    ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) series3Alpha series3Beta j := by
  have hc := ((isStationaryMaxArmaCoeffs_iff _ _ _).mp series3_isStationary).1
  rw [isMaCoeffIdentifiable_iff_lt_beta hc j]; push Not
  have hmem : ((1 : Fin 4), a) ∈ maxArmaIndexSet 3 3 T :=
    mem_maxArmaIndexSet.mpr (by simpa [Fin.sum_univ_three] using ha)
  have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) series3Alpha (Function.update series3Beta j 0)
    hmem
  dsimp only at hle
  have hle' : Function.update series3Beta j 0 1 * ∏ k : Fin 3, series3Alpha k ^ (a k).1 ≤
      gammaSeq (by omega : 1 ≤ 3) series3Alpha (Function.update series3Beta j 0) j.1 :=
    hj ▸ hle
  linarith

/-- In Series 3 (`p = 3, q = 3`), `β_0 = 1` and `β_1 = 2` are identifiable, whereas `β_2 = 1` and
`β_3 = 0.9` are unidentifiable (contra `Sections/sim.tex` L11). -/
theorem series3_beta_unidentifiable :
    IsMaCoeffIdentifiable (by omega : 1 ≤ 3) series3Alpha series3Beta 0 ∧
      IsMaCoeffIdentifiable (by omega : 1 ≤ 3) series3Alpha series3Beta 1 ∧
      ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) series3Alpha series3Beta 2 ∧
      ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) series3Alpha series3Beta 3 := by
  have hc := ((isStationaryMaxArmaCoeffs_iff _ _ _).mp series3_isStationary).1
  refine ⟨isMaCoeffIdentifiable_zero hc,
    (isMaCoeffIdentifiable_one_iff (by omega : 1 ≤ 3) hc).mpr
      (by rw [series3Alpha_def, series3Beta_def]; norm_num),
    not_maIdent_series3_of (![1, 0, 0] : Fin 3 → Fin 3) (by simp [Fin.sum_univ_three]) rfl (by
      rw [Function.update_of_ne (by decide), Fin.prod_univ_three, series3Alpha_def, series3Beta_def]
      norm_num),
    not_maIdent_series3_of (![0, 1, 0] : Fin 3 → Fin 4) (by simp [Fin.sum_univ_three]) rfl (by
      rw [Function.update_of_ne (by decide), Fin.prod_univ_three, series3Alpha_def, series3Beta_def]
      norm_num)⟩

private lemma gammaSeq_three_dp_eq {q : ℕ} {α : Fin 3 → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs (by omega : 1 ≤ 3) α β) {τ : ℕ} (hτ : 1 ≤ τ) :
    gammaSeq (by omega : 1 ≤ 3) α β τ =
      max (maCoeff β τ) (max (α 0 * gammaSeq (by omega : 1 ≤ 3) α β (τ - 1))
        (max (if 2 ≤ τ then α 1 * gammaSeq (by omega : 1 ≤ 3) α β (τ - 2) else 0)
             (if 3 ≤ τ then α 2 * gammaSeq (by omega : 1 ≤ 3) α β (τ - 3) else 0))) := by
  rw [gammaSeq_eq_max_dp hc hτ]; congr 1
  set S := Finset.univ.filter (fun i : Fin 3 ↦ i.1 + 1 ≤ τ)
  have h0S : (0 : Fin 3) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hτ⟩
  let f : Fin 3 → ℝ := fun i ↦ α i * gammaSeq (by omega : 1 ≤ 3) α β (τ - (i.1 + 1))
  have hnn : 0 ≤ S.sup' ⟨0, h0S⟩ f :=
    (mul_nonneg (hc.alpha_nonneg 0) (gammaSeq_nonneg hc _)).trans (Finset.le_sup' f h0S)
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (max_le (Finset.le_sup' f h0S) (max_le
    (by split_ifs with h2
        · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simpa using h2⟩)
        · exact hnn)
    (by split_ifs with h3
        · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by simpa using h3⟩)
        · exact hnn)))
  have hi_le : i.1 + 1 ≤ τ := (Finset.mem_filter.mp hi).2
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (by rw [ite_eq_left (by simpa using hi_le)]; exact le_max_left _ _)
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [ite_eq_left (by simpa using hi_le)]; rfl

private lemma gammaSeq_three_tail_mul {q : ℕ} {α : Fin 3 → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs (by omega : 1 ≤ 3) α β) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {M : ℕ} (hM : q + 1 ≤ M)
    (hstep : ∀ k ∈ Finset.Ico M (M + 3),
      gammaSeq (by omega : 1 ≤ 3) α β (k + 3) = r₀ * gammaSeq (by omega : 1 ≤ 3) α β k) :
    ∀ k : ℕ, M ≤ k →
      gammaSeq (by omega : 1 ≤ 3) α β (k + 3) = r₀ * gammaSeq (by omega : 1 ≤ 3) α β k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; by_cases hk3 : k < M + 3
    · exact hstep k (Finset.mem_Ico.mpr ⟨hk, hk3⟩)
    · have hk3_dp := gammaSeq_three_dp_eq hc (by omega : 1 ≤ k + 3)
      have hk_dp := gammaSeq_three_dp_eq hc (by omega : 1 ≤ k)
      simp only [maCoeff_of_gt β (by omega : q < k + 3), maCoeff_of_gt β (by omega : q < k),
        show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega, show 2 ≤ k by omega,
        show 3 ≤ k by omega, ↓reduceIte] at hk3_dp hk_dp
      rw [max_eq_right (le_max_of_le_left (mul_nonneg (hc.alpha_nonneg 0)
        (gammaSeq_nonneg hc _)))] at hk3_dp hk_dp
      have ih1 := ih (k - 1) (by omega) (by omega)
      have ih2 := ih (k - 2) (by omega) (by omega)
      have ih3 := ih (k - 3) (by omega) (by omega)
      rw [show (k - 1) + 3 = k + 3 - 1 by omega] at ih1
      rw [show (k - 2) + 3 = k + 3 - 2 by omega] at ih2
      rw [show (k - 3) + 3 = k + 3 - 3 by omega] at ih3
      rw [hk3_dp, hk_dp, ih1, ih2, ih3, mul_max_of_nonneg _ _ hr₀, mul_max_of_nonneg _ _ hr₀]
      congr 1; · ring
      · congr 1 <;> ring

private lemma tsum_of_shift_three_eq {f : ℕ → ℝ} (hf : Summable f) {M : ℕ} {r₀ : ℝ}
    (hr₀ : r₀ ≠ 1) (hstep : ∀ k : ℕ, M ≤ k → f (k + 3) = r₀ * f k) :
    ∑' k : ℕ, f k =
      (∑ k ∈ Finset.range M, f k) + (f M + f (M + 1) + f (M + 2)) / (1 - r₀) := by
  have h1 := hf.sum_add_tsum_nat_add M
  have h2 := (hf.comp_injective (add_left_injective M)).sum_add_tsum_nat_add 3
  dsimp only [Function.comp_apply] at h2
  have hsum3 : ∑ i ∈ Finset.range 3, f (i + M) = f M + f (M + 1) + f (M + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add]; rw [add_comm 1 M, add_comm 2 M]
  have htail : ∑' k : ℕ, f (k + 3 + M) = r₀ * ∑' k : ℕ, f (k + M) := by
    simp_rw [show ∀ k : ℕ, f (k + 3 + M) = r₀ * f (k + M) from fun k ↦ by
      rw [show k + 3 + M = (k + M) + 3 by omega]; exact hstep (k + M) (Nat.le_add_left M k),
      tsum_mul_left]
  rw [hsum3, htail] at h2
  have hS : ∑' k : ℕ, f (k + M) = (f M + f (M + 1) + f (M + 2)) / (1 - r₀) := by
    have h1r : 1 - r₀ ≠ 0 := sub_ne_zero.mpr hr₀.symm; field_simp [h1r]; linarith
  linarith

private lemma table1_eval_three {q : ℕ} {α : Fin 3 → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) α β) {r₀ : ℝ} (hr₀0 : 0 ≤ r₀)
    (hr₀1 : r₀ < 1) {M : ℕ} (hM : q + 1 ≤ M)
    (hstep : ∀ k ∈ Finset.Ico M (M + 3),
      gammaSeq (by omega : 1 ≤ 3) α β (k + 3) = r₀ * gammaSeq (by omega : 1 ≤ 3) α β k) :
    let g := gammaSeq (by omega : 1 ≤ 3) α β
    let S := (∑ τ ∈ Finset.range M, g τ) + (g M + g (M + 1) + g (M + 2)) / (1 - r₀)
    gammaParam (by omega : 1 ≤ 3) α β 1 = S⁻¹ ∧
      extremalIndexParam (by omega : 1 ≤ 3) α β = S⁻¹ * betaMax β ∧
      ∀ κ : ℕ, chiParam (by omega : 1 ≤ 3) α β κ = S⁻¹ *
        ((∑ δ ∈ Finset.range M, min (g δ) (g (δ + κ))) +
          (min (g M) (g (M + κ)) + min (g (M + 1)) (g (M + 1 + κ)) +
            min (g (M + 2)) (g (M + 2 + κ))) / (1 - r₀)) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff _ _ _).mp h).1
  have htail := gammaSeq_three_tail_mul hc hr₀0 hM hstep
  have htsum := tsum_of_shift_three_eq (summable_gammaSeq h) hr₀1.ne htail
  have hmin : ∀ κ : ℕ, ∑' δ : ℕ, min (gammaSeq (by omega : 1 ≤ 3) α β δ)
      (gammaSeq (by omega : 1 ≤ 3) α β (δ + κ)) = _ := fun κ ↦
    tsum_of_shift_three_eq (by simpa using summable_min_gammaSeq h κ) hr₀1.ne fun δ hδ ↦ by
      rw [htail δ hδ, show δ + 3 + κ = (δ + κ) + 3 by omega, htail (δ + κ) (by omega),
        ← mul_min_of_nonneg _ _ hr₀0]
  exact ⟨by rw [gammaParam_def, one_mul, htsum],
    by rw [extremalIndexParam_def, gammaParam_def, one_mul, htsum],
    fun κ ↦ by rw [chiParam_def, gammaParam_def, one_mul, htsum, Int.natAbs_natCast, hmin κ]⟩

private lemma table1_eval_three_zero {α : Fin 3 → ℝ} {β : Fin 1 → ℝ}
    (h : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) α β) {a₀ a₁ a₂ g1 g2 g3 r₀ : ℝ}
    (hα : α 0 = a₀ ∧ α 1 = a₁ ∧ α 2 = a₂) (hb : β 0 = 1) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
    (hg1 : max 0 (max (a₀ * 1) (max 0 0)) = g1)
    (hg2 : max 0 (max (a₀ * g1) (max (a₁ * 1) 0)) = g2)
    (hg3 : max 0 (max (a₀ * g2) (max (a₁ * g1) (a₂ * 1))) = g3)
    (hg4 : max 0 (max (a₀ * g3) (max (a₁ * g2) (a₂ * g1))) = r₀ * g1)
    (hg5 : max 0 (max (a₀ * (r₀ * g1)) (max (a₁ * g3) (a₂ * g2))) = r₀ * g2)
    (hg6 : max 0 (max (a₀ * (r₀ * g2)) (max (a₁ * (r₀ * g1)) (a₂ * g3))) = r₀ * g3) :
    let S := 1 + (g1 + g2 + g3) / (1 - r₀)
    gammaParam (by omega : 1 ≤ 3) α β 1 = S⁻¹ ∧ extremalIndexParam (by omega : 1 ≤ 3) α β = S⁻¹ ∧
      chiParam (by omega : 1 ≤ 3) α β 1 =
        S⁻¹ * (min 1 g1 + (min g1 g2 + min g2 g3 + min g3 (r₀ * g1)) / (1 - r₀)) ∧
      chiParam (by omega : 1 ≤ 3) α β 2 =
        S⁻¹ * (min 1 g2 + (min g1 g3 + min g2 (r₀ * g1) + min g3 (r₀ * g2)) / (1 - r₀)) ∧
      chiParam (by omega : 1 ≤ 3) α β 3 = S⁻¹ *
        (min 1 g3 + (min g1 (r₀ * g1) + min g2 (r₀ * g2) + min g3 (r₀ * g3)) / (1 - r₀)) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff _ _ _).mp h).1
  have step : ∀ τ, 1 ≤ τ → gammaSeq (by omega : 1 ≤ 3) α β τ = max 0
      (max (a₀ * gammaSeq (by omega : 1 ≤ 3) α β (τ - 1))
        (max (if 2 ≤ τ then a₁ * gammaSeq (by omega : 1 ≤ 3) α β (τ - 2) else 0)
             (if 3 ≤ τ then a₂ * gammaSeq (by omega : 1 ≤ 3) α β (τ - 3) else 0))) :=
    fun τ hτ ↦ by rw [gammaSeq_three_dp_eq hc hτ, hα.1, hα.2.1, hα.2.2, maCoeff_of_gt β hτ]
  have g0 : gammaSeq (by omega : 1 ≤ 3) α β 0 = 1 := by rw [gammaSeq_zero, hb]
  have q1 : gammaSeq (by omega : 1 ≤ 3) α β 1 = g1 := by
    rw [step 1 (by decide), g0]; simpa using hg1
  have q2 : gammaSeq (by omega : 1 ≤ 3) α β 2 = g2 := by
    rw [step 2 (by decide), q1, g0]; simpa using hg2
  have q3 : gammaSeq (by omega : 1 ≤ 3) α β 3 = g3 := by
    rw [step 3 (by decide), q2, q1, g0]; simpa using hg3
  have q4 : gammaSeq (by omega : 1 ≤ 3) α β 4 = r₀ * g1 := by
    rw [step 4 (by decide), q3, q2, q1]; simpa using hg4
  have q5 : gammaSeq (by omega : 1 ≤ 3) α β 5 = r₀ * g2 := by
    rw [step 5 (by decide), q4, q3, q2]; simpa using hg5
  have q6 : gammaSeq (by omega : 1 ≤ 3) α β 6 = r₀ * g3 := by
    rw [step 6 (by decide), q5, q4, q3]; simpa using hg6
  obtain ⟨hγ, hθ, hχ⟩ := table1_eval_three h hr₀0 hr₀1 (by omega : 0 + 1 ≤ 1) fun k hk ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk
    interval_cases k <;> [rw [q4, q1]; rw [q5, q2]; rw [q6, q3]]
  have hbm : betaMax β = 1 := by
    rw [betaMax_def]; exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [Fin.eq_zero j, hb])
      ((le_of_eq hb.symm).trans (Finset.le_sup' β (Finset.mem_univ 0)))
  simp only [Finset.sum_range_one, g0, q1, q2, q3] at hγ hθ; rw [hbm, mul_one] at hθ
  have hχ1 := hχ 1; have hχ2 := hχ 2; have hχ3 := hχ 3
  simp only [Finset.sum_range_one, g0, q1, q2, q3, q4, q5, q6] at hχ1 hχ2 hχ3
  exact ⟨hγ, hθ, hχ1, hχ2, hχ3⟩

private lemma table1_eval_three_three {α : Fin 3 → ℝ} {β : Fin 4 → ℝ}
    (h : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) α β)
    {a₀ a₁ a₂ b₁ b₂ b₃ bm g1 g2 g3 g4 g5 g6 r₀ : ℝ} (hα : α 0 = a₀ ∧ α 1 = a₁ ∧ α 2 = a₂)
    (hb0 : β 0 = 1) (hb1 : β ⟨1, by decide⟩ = b₁) (hb2 : β ⟨2, by decide⟩ = b₂)
    (hb3 : β ⟨3, by decide⟩ = b₃) (hbm : betaMax β = bm) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
    (hg1 : max b₁ (max (a₀ * 1) (max 0 0)) = g1)
    (hg2 : max b₂ (max (a₀ * g1) (max (a₁ * 1) 0)) = g2)
    (hg3 : max b₃ (max (a₀ * g2) (max (a₁ * g1) (a₂ * 1))) = g3)
    (hg4 : max 0 (max (a₀ * g3) (max (a₁ * g2) (a₂ * g1))) = g4)
    (hg5 : max 0 (max (a₀ * g4) (max (a₁ * g3) (a₂ * g2))) = g5)
    (hg6 : max 0 (max (a₀ * g5) (max (a₁ * g4) (a₂ * g3))) = g6)
    (hg7 : max 0 (max (a₀ * g6) (max (a₁ * g5) (a₂ * g4))) = r₀ * g4)
    (hg8 : max 0 (max (a₀ * (r₀ * g4)) (max (a₁ * g6) (a₂ * g5))) = r₀ * g5)
    (hg9 : max 0 (max (a₀ * (r₀ * g5)) (max (a₁ * (r₀ * g4)) (a₂ * g6))) = r₀ * g6) :
    let S := (1 + g1 + g2 + g3) + (g4 + g5 + g6) / (1 - r₀)
    gammaParam (by omega : 1 ≤ 3) α β 1 = S⁻¹ ∧ extremalIndexParam (by omega : 1 ≤ 3) α β =
      S⁻¹ * bm ∧ chiParam (by omega : 1 ≤ 3) α β 1 = S⁻¹ *
        ((min 1 g1 + min g1 g2 + min g2 g3 + min g3 g4) +
          (min g4 g5 + min g5 g6 + min g6 (r₀ * g4)) / (1 - r₀)) ∧
      chiParam (by omega : 1 ≤ 3) α β 2 = S⁻¹ *
        ((min 1 g2 + min g1 g3 + min g2 g4 + min g3 g5) +
          (min g4 g6 + min g5 (r₀ * g4) + min g6 (r₀ * g5)) / (1 - r₀)) ∧
      chiParam (by omega : 1 ≤ 3) α β 3 = S⁻¹ *
        ((min 1 g3 + min g1 g4 + min g2 g5 + min g3 g6) +
          (min g4 (r₀ * g4) + min g5 (r₀ * g5) + min g6 (r₀ * g6)) / (1 - r₀)) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff _ _ _).mp h).1
  have step : ∀ τ, 1 ≤ τ → gammaSeq (by omega : 1 ≤ 3) α β τ = max (maCoeff β τ)
      (max (a₀ * gammaSeq (by omega : 1 ≤ 3) α β (τ - 1))
        (max (if 2 ≤ τ then a₁ * gammaSeq (by omega : 1 ≤ 3) α β (τ - 2) else 0)
             (if 3 ≤ τ then a₂ * gammaSeq (by omega : 1 ≤ 3) α β (τ - 3) else 0))) :=
    fun τ hτ ↦ by rw [gammaSeq_three_dp_eq hc hτ, hα.1, hα.2.1, hα.2.2]
  have g0 : gammaSeq (by omega : 1 ≤ 3) α β 0 = 1 := by rw [gammaSeq_zero, hb0]
  have q1 : gammaSeq (by omega : 1 ≤ 3) α β 1 = g1 := by
    rw [step 1 (by decide), maCoeff_of_le _ (by decide : 1 ≤ 3), hb1, g0]; simpa using hg1
  have q2 : gammaSeq (by omega : 1 ≤ 3) α β 2 = g2 := by
    rw [step 2 (by decide), maCoeff_of_le _ (by decide : 2 ≤ 3), hb2, q1, g0]; simpa using hg2
  have q3 : gammaSeq (by omega : 1 ≤ 3) α β 3 = g3 := by
    rw [step 3 (by decide), maCoeff_of_le _ (by decide : 3 ≤ 3), hb3, q2, q1, g0]; simpa using hg3
  have q4 : gammaSeq (by omega : 1 ≤ 3) α β 4 = g4 := by
    rw [step 4 (by decide), maCoeff_of_gt _ (by decide : 3 < 4), q3, q2, q1]; simpa using hg4
  have q5 : gammaSeq (by omega : 1 ≤ 3) α β 5 = g5 := by
    rw [step 5 (by decide), maCoeff_of_gt _ (by decide : 3 < 5), q4, q3, q2]; simpa using hg5
  have q6 : gammaSeq (by omega : 1 ≤ 3) α β 6 = g6 := by
    rw [step 6 (by decide), maCoeff_of_gt _ (by decide : 3 < 6), q5, q4, q3]; simpa using hg6
  have q7 : gammaSeq (by omega : 1 ≤ 3) α β 7 = r₀ * g4 := by
    rw [step 7 (by decide), maCoeff_of_gt _ (by decide : 3 < 7), q6, q5, q4]; simpa using hg7
  have q8 : gammaSeq (by omega : 1 ≤ 3) α β 8 = r₀ * g5 := by
    rw [step 8 (by decide), maCoeff_of_gt _ (by decide : 3 < 8), q7, q6, q5]; simpa using hg8
  have q9 : gammaSeq (by omega : 1 ≤ 3) α β 9 = r₀ * g6 := by
    rw [step 9 (by decide), maCoeff_of_gt _ (by decide : 3 < 9), q8, q7, q6]; simpa using hg9
  obtain ⟨hγ, hθ, hχ⟩ := table1_eval_three h hr₀0 hr₀1 (by omega : 3 + 1 ≤ 4) fun k hk ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk
    interval_cases k <;> [rw [q7, q4]; rw [q8, q5]; rw [q9, q6]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    g0, q1, q2, q3, q4, q5, q6] at hγ hθ; rw [hbm] at hθ
  have hχ1 := hχ 1; have hχ2 := hχ 2; have hχ3 := hχ 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    g0, q1, q2, q3, q4, q5, q6, q7, q8, q9] at hχ1 hχ2 hχ3
  exact ⟨hγ, hθ, hχ1, hχ2, hχ3⟩

private lemma betaMax_fin4_max1 {b₁ b₂ b₃ : ℝ} (h1 : 1 ≤ b₁) (h2 : b₂ ≤ b₁) (h3 : b₃ ≤ b₁) :
    betaMax (![1, b₁, b₂, b₃] : Fin 4 → ℝ) = b₁ := by
  rw [betaMax_def]; exact le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [h1, h2, h3])
    (Finset.le_sup' (f := ![1, b₁, b₂, b₃]) (Finset.mem_univ 1))

/-- Exact values and Table 1 bounds for Series 1 (`(3, 0)`). -/
theorem series1_table1_values :
    gammaParam (by omega : 1 ≤ 3) series1Alpha series1Beta 1 = 15 / 131 ∧
      extremalIndexParam (by omega : 1 ≤ 3) series1Alpha series1Beta = 15 / 131 ∧
      chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 1 = 116 / 131 ∧
      chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 2 = 413 / 524 ∧
      chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 3 = 7 / 10 ∧
      (0.11 < gammaParam (by omega : 1 ≤ 3) series1Alpha series1Beta 1 ∧
        gammaParam (by omega : 1 ≤ 3) series1Alpha series1Beta 1 < 0.12) ∧
      (0.88 < chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 1 ∧
        chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 1 < 0.89) ∧
      (0.78 < chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 2 ∧
        chiParam (by omega : 1 ≤ 3) series1Alpha series1Beta 2 < 0.79) := by
  obtain ⟨hγ, hθ, hχ1, hχ2, hχ3⟩ := table1_eval_three_zero series1_isStationary
    (a₀ := 0.85) (a₁ := 0.77) (a₂ := 0.7) (g1 := 0.85) (g2 := 0.77) (g3 := 0.7) (r₀ := 0.7)
    (by simp [series1Alpha_def]) (by simp [series1Beta_def]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hγ hθ hχ1 hχ2 hχ3
  simp only [hγ, hθ, hχ1, hχ2, hχ3]; norm_num

/-- Exact values and Table 1 bounds for Series 2 (`(3, 0)`). -/
theorem series2_table1_values :
    gammaParam (by omega : 1 ≤ 3) series2Alpha series2Beta 1 = 90 / 139 ∧
      extremalIndexParam (by omega : 1 ≤ 3) series2Alpha series2Beta = 90 / 139 ∧
      chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 1 = 48 / 139 ∧
      chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 2 = 22 / 139 ∧
      chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 3 = 1 / 10 ∧
      (0.64 < gammaParam (by omega : 1 ≤ 3) series2Alpha series2Beta 1 ∧
        gammaParam (by omega : 1 ≤ 3) series2Alpha series2Beta 1 < 0.65) ∧
      (0.34 < chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 1 ∧
        chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 1 < 0.35) ∧
      (0.15 < chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 2 ∧
        chiParam (by omega : 1 ≤ 3) series2Alpha series2Beta 2 < 0.16) := by
  obtain ⟨hγ, hθ, hχ1, hχ2, hχ3⟩ := table1_eval_three_zero series2_isStationary
    (a₀ := 0.3) (a₁ := 0) (a₂ := 0.1) (g1 := 0.3) (g2 := 0.09) (g3 := 0.1) (r₀ := 0.1)
    (by simp [series2Alpha_def]) (by simp [series2Beta_def]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hγ hθ hχ1 hχ2 hχ3
  simp only [hγ, hθ, hχ1, hχ2, hχ3]; norm_num

/-- Exact values and Table 1 bounds for Series 3 (`(3, 3)`). -/
theorem series3_table1_values :
    gammaParam (by omega : 1 ≤ 3) series3Alpha series3Beta 1 = 15 / 277 ∧
      extremalIndexParam (by omega : 1 ≤ 3) series3Alpha series3Beta = 30 / 277 ∧
      chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 1 = 247 / 277 ∧
      chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 2 = 443 / 554 ∧
      chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 3 = 992 / 1385 ∧
      (0.05 < gammaParam (by omega : 1 ≤ 3) series3Alpha series3Beta 1 ∧
        gammaParam (by omega : 1 ≤ 3) series3Alpha series3Beta 1 < 0.06) ∧
      (0.10 < extremalIndexParam (by omega : 1 ≤ 3) series3Alpha series3Beta ∧
        extremalIndexParam (by omega : 1 ≤ 3) series3Alpha series3Beta < 0.11) ∧
      (0.89 < chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 1 ∧
        chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 1 < 0.90) ∧
      (0.79 < chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 2 ∧
        chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 2 < 0.80) ∧
      (0.71 < chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 3 ∧
        chiParam (by omega : 1 ≤ 3) series3Alpha series3Beta 3 < 0.72) := by
  have hbm : betaMax series3Beta = 2 := by
    rw [series3Beta_def]; exact betaMax_fin4_max1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hγ, hθ, hχ1, hχ2, hχ3⟩ := table1_eval_three_three series3_isStationary
    (a₀ := 0.85) (a₁ := 0.77) (a₂ := 0.7) (b₁ := 2) (b₂ := 1) (b₃ := 0.9) (bm := 2)
    (g1 := 2) (g2 := 1.7) (g3 := 1.54) (g4 := 1.4) (g5 := 1.19) (g6 := 1.078) (r₀ := 0.7)
    (by simp [series3Alpha_def]) (by simp [series3Beta_def]) (by simp [series3Beta_def])
    (by simp [series3Beta_def]) (by simp [series3Beta_def]) hbm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hγ hθ hχ1 hχ2 hχ3
  simp only [hγ, hθ, hχ1, hχ2, hχ3]; norm_num

/-- Exact values and Table 1 bounds for Series 4 (`(3, 3)`). -/
theorem series4_table1_values :
    gammaParam (by omega : 1 ≤ 3) series4Alpha series4Beta 1 = 3 / 1313 ∧
      extremalIndexParam (by omega : 1 ≤ 3) series4Alpha series4Beta = 150 / 1313 ∧
      chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 1 = 1163 / 1313 ∧
      chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 2 = 2071 / 2626 ∧
      chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 3 = 920 / 1313 ∧
      (0.002 < gammaParam (by omega : 1 ≤ 3) series4Alpha series4Beta 1 ∧
        gammaParam (by omega : 1 ≤ 3) series4Alpha series4Beta 1 < 0.003) ∧
      (0.11 < extremalIndexParam (by omega : 1 ≤ 3) series4Alpha series4Beta ∧
        extremalIndexParam (by omega : 1 ≤ 3) series4Alpha series4Beta < 0.12) ∧
      (0.88 < chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 1 ∧
        chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 1 < 0.89) ∧
      (0.78 < chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 2 ∧
        chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 2 < 0.79) ∧
      (0.70 < chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 3 ∧
        chiParam (by omega : 1 ≤ 3) series4Alpha series4Beta 3 < 0.71) := by
  have hbm : betaMax series4Beta = 50 := by
    rw [series4Beta_def]; exact betaMax_fin4_max1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hγ, hθ, hχ1, hχ2, hχ3⟩ := table1_eval_three_three series4_isStationary
    (a₀ := 0.85) (a₁ := 0.77) (a₂ := 0.7) (b₁ := 50) (b₂ := 10) (b₃ := 5) (bm := 50)
    (g1 := 50) (g2 := 42.5) (g3 := 38.5) (g4 := 35) (g5 := 29.75) (g6 := 26.95) (r₀ := 0.7)
    (by simp [series4Alpha_def]) (by simp [series4Beta_def]) (by simp [series4Beta_def])
    (by simp [series4Beta_def]) (by simp [series4Beta_def]) hbm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hγ hθ hχ1 hχ2 hχ3
  simp only [hγ, hθ, hχ1, hχ2, hχ3]; norm_num

/-- Existence witness for a stationary `Max-ARMA(3, 0)` process realizing Table 1 Series 1. -/
theorem exists_stationary_series1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
      IsMaxArmaProcess P X Z (by omega : 1 ≤ 3) series1Alpha series1Beta
        (gammaParam (by omega) series1Alpha series1Beta 1) ∧
      IsTwoSidedStationary P X ∧
      (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 1) P) :=
  exists_stationary_maxArmaProcess (by omega : 1 ≤ 3) series1Alpha series1Beta
    series1_isStationary one_pos

/-- Existence witness for a stationary `Max-ARMA(3, 3)` process realizing Table 1 Series 3. -/
theorem exists_stationary_series3 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
      IsMaxArmaProcess P X Z (by omega : 1 ≤ 3) series3Alpha series3Beta
        (gammaParam (by omega) series3Alpha series3Beta 1) ∧
      IsTwoSidedStationary P X ∧
      (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 1) P) :=
  exists_stationary_maxArmaProcess (by omega : 1 ≤ 3) series3Alpha series3Beta
    series3_isStationary one_pos

end Table1Series

end Papers.arxiv_2403_16590
