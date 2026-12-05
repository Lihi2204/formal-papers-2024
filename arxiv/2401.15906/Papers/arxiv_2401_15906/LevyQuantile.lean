module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v1),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15906.Algorithms
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

/-!
# Private Mean Estimation Algorithms: Levy and Quantile

This module formalizes Section III.D–E (`alg.tex`, lines 181–285) of
*Mean Estimation with User-Level Privacy for Spatio-Temporal IoT Datasets* (`arXiv:2401.15906v1`):

1. **Levy (`alg.tex:181-262`)**: `intervalProj`, `levyQuery`,
   `levyFixedMechanism`, Definition III.1 (`IsConcentratedOn`, `IsConcentrated`), product-space
   sub-Gaussian bound Eq. `(7)`, Algorithm 3 (`PrivateInterval` via
   `privateIntervalGridProbs` / `privateIntervalMeasure`), composed `UserLevelDP` for
   `levyMechanism`, Eq. `(8)`, and Eq. `(9)`.
2. **Quantile (`alg.tex:264-285`)**: `quantileQuery`, `quantileFixedMechanism`, continuous
   rank-score exponential quantile mechanism `privateQuantileMeasure`, composed `UserLevelDP` for
   `quantileComposedMechanism`, `fixedQuantileMechanism` (`1/10, 9/10`), and
   `optimizedQuantileMechanism` (`(⌈2/ε⌉)/Kbar`).

## Source notes

- `alg.tex:234-235` writes `U/τ` (discretized via `max 1 ⌈U/τ⌉₊`) and `min_{x ∈ T} |Ā_i - x|`
  (intended `argmin`; separated via `nearestGridPoint` and `not_min_dist_eq_nearestGridPoint`).
- `alg.tex:253` writes `Δ_{f_{Levy}}(m) = min{3τ/Kbar, U/Kbar}` unconditionally, whereas boundary
  grid estimates yield strictly smaller width (`exists_levyIntervalSens_lt_min`).
- `alg.tex:284` writes `⌊2/ε⌋`-th smallest alongside `(⌈2/ε⌉/Kbar, 1 - ⌈2/ε⌉/Kbar)`; for
  `ε = 0.8`, `⌊2/0.8⌋ = 2 ≠ 3 = ⌈2/0.8⌉` (`nat_floor_two_div_ne_ceil`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

section LevyProjectionAndConcentration

/-- Interval projection operator `min b (max a x)`. -/
def intervalProj (a b x : ℝ) : ℝ := min b (max a x)

lemma intervalProj_def (a b x : ℝ) : intervalProj a b x = min b (max a x) := rfl

lemma intervalProj_eq_projIcc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b x = (Set.projIcc a b hab x : ℝ) := by
  rw [intervalProj_def, Set.coe_projIcc]
  (rcases le_total x a with h1 | h1 <;> rcases le_total x b with h2 | h2 <;> simp [*]); linarith

lemma intervalProj_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : intervalProj a b x ∈ Set.Icc a b := by
  rw [intervalProj_eq_projIcc hab]; exact (Set.projIcc a b hab x).2

lemma abs_intervalProj_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |intervalProj a b x - intervalProj a b y| ≤ b - a := by
  have hx := intervalProj_mem_Icc hab x; have hy := intervalProj_mem_Icc hab y
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma abs_intervalProj_sub_le_abs {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |intervalProj a b x - intervalProj a b y| ≤ |x - y| := by
  rw [intervalProj_eq_projIcc hab, intervalProj_eq_projIcc hab]
  exact Set.abs_projIcc_sub_projIcc hab

@[fun_prop]
lemma measurable_intervalProj :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ intervalProj p.1.1 p.1.2 p.2 :=
  (measurable_snd.comp measurable_fst).min ((measurable_fst.comp measurable_fst).max measurable_snd)

/-- Clipped-mean query `Kbar⁻¹ * ∑ i, Π_{[a, b]}(Ā_i)` under `BestFit`. -/
noncomputable def levyQuery {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (a b : ℝ)
    (D : UserDatabase m) : ℝ :=
  (∑ i : Fin (bestFitArrayCount D mUB), intervalProj a b (arrayMean (bestFitArrays D mUB i))) /
    (bestFitArrayCount D mUB : ℝ)

lemma levyQuery_def {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (a b : ℝ) (D : UserDatabase m) :
    levyQuery mUB a b D =
      (∑ i : Fin (bestFitArrayCount D mUB), intervalProj a b (arrayMean (bestFitArrays D mUB i))) /
        (bestFitArrayCount D mUB : ℝ) := rfl

private lemma abs_levyQuery_sub_le {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) {a b : ℝ} (hab : a ≤ b)
    {D₁ D₂ : UserDatabase m} (h1 : InBoundedRange U D₁) (h2 : InBoundedRange U D₂)
    (hnbr : UserLevelNeighbors D₁ D₂) :
    |levyQuery mUB a b D₁ - levyQuery mUB a b D₂| ≤ (b - a) / (bestFitCount m mUB : ℝ) := by
  rw [levyQuery_def, levyQuery_def]
  exact bestFitAvg_abs_sub_le hL hm hU hmUB (intervalProj a b) (b - a) (sub_nonneg.mpr hab)
    (fun x y _ _ ↦ abs_intervalProj_sub_le hab x y) h1 h2 hnbr

/-- Exact user-level sensitivity of `levyQuery`: `(b - a) / Kbar` when `0 ≤ a ≤ b ≤ U`. -/
theorem userLevelSensitivity_levyQuery {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbU : b ≤ U) :
    userLevelSensitivity U (levyQuery (m := m) mUB a b) = (b - a) / (bestFitCount m mUB : ℝ) :=
  bestFitAvg_sensitivity_eq hL hm hU hmUB hle (intervalProj a b) (levyQuery mUB a b)
    (fun D ↦ levyQuery_def mUB a b D) a b ha0 hab hbU
    (fun x y _ _ ↦ abs_intervalProj_sub_le hab x y)
    (by rw [intervalProj_def, max_self, min_eq_right hab])
    (by rw [intervalProj_def, max_eq_right hab, min_self])

/-- Fixed-interval mechanism adding `Lap(2 * ((b - a) / Kbar) / ε)` to `levyQuery`. -/
noncomputable def levyFixedMechanism {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (a b ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  laplaceMechanism (levyQuery mUB a b) ((b - a) / (bestFitCount m mUB : ℝ)) (ε / 2) D

/-- For fixed `[a, b]` with `a < b`, `U ≥ 0`, and `ε > 0`, `levyFixedMechanism` is user-level
`(ε / 2)`-DP. -/
theorem isUserLevelDP_levyFixedMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) :
    UserLevelDP U (levyFixedMechanism (m := m) mUB a b ε) (ε / 2) :=
  isUserLevelDP_laplaceMechanism_of_le U (levyQuery mUB a b)
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB))) (half_pos hε)
    fun _ _ h1 h2 hnbr ↦ abs_levyQuery_sub_le hL hm hU hmUB hab.le h1 h2 hnbr

/-- `(τ, γ)`-concentration on `[0, M]`. -/
def IsConcentratedOn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (M : ℝ)
    (X : Fin n → Ω → ℝ) (P : Measure Ω) (τ γ : ℝ) : Prop :=
  (∀ i : Fin n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 M) ∧
    ∃ x₀ ∈ Set.Icc 0 M, 1 - γ ≤ P.real {ω : Ω | ∀ i : Fin n, |X i ω - x₀| ≤ τ}

lemma isConcentratedOn_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (M : ℝ)
    (X : Fin n → Ω → ℝ) (P : Measure Ω) (τ γ : ℝ) :
    IsConcentratedOn M X P τ γ =
      ((∀ i : Fin n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 M) ∧
        ∃ x₀ ∈ Set.Icc 0 M, 1 - γ ≤ P.real {ω : Ω | ∀ i : Fin n, |X i ω - x₀| ≤ τ}) := rfl

/-- Unbounded `(τ, γ)`-concentration predicate. -/
def IsConcentrated {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Fin n → Ω → ℝ)
    (P : Measure Ω) (τ γ : ℝ) : Prop :=
  ∃ x₀ : ℝ, 1 - γ ≤ P.real {ω : Ω | ∀ i : Fin n, |X i ω - x₀| ≤ τ}

lemma IsConcentratedOn.isConcentrated {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {M : ℝ}
    {X : Fin n → Ω → ℝ} {P : Measure Ω} {τ γ : ℝ} (h : IsConcentratedOn M X P τ γ) :
    IsConcentrated X P τ γ := ⟨h.2.choose, h.2.choose_spec.2⟩

/-- Concentration radius `U * √(log (2 * K / γ) / (2 * mUB))`. -/
noncomputable def levyRadius (U : ℝ) (K mUB : ℕ) (γ : ℝ) : ℝ :=
  U * √(Real.log (2 * (K : ℝ) / γ) / (2 * (mUB : ℝ)))

lemma levyRadius_def (U : ℝ) (K mUB : ℕ) (γ : ℝ) :
    levyRadius U K mUB γ = U * √(Real.log (2 * (K : ℝ) / γ) / (2 * (mUB : ℝ))) := rfl

lemma levyRadius_nonneg {U : ℝ} (hU : 0 ≤ U) (K mUB : ℕ) (γ : ℝ) : 0 ≤ levyRadius U K mUB γ :=
  mul_nonneg hU (Real.sqrt_nonneg _)

lemma levyRadius_pos {U : ℝ} (hU : 0 < U) {K mUB : ℕ} (hK : 0 < K) (hmUB : 0 < mUB)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : 0 < levyRadius U K mUB γ := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact mul_pos hU (Real.sqrt_pos.mpr (div_pos
    (Real.log_pos ((one_lt_div hγ0).mpr (by linarith))) (by positivity)))

/-- Array sample mean on the i.i.d. product space `Fin K × Fin mUB → ℝ`. -/
noncomputable def arrayMeanPi (K mUB : ℕ) (i : Fin K) (ω : Fin K × Fin mUB → ℝ) : ℝ :=
  (∑ j : Fin mUB, ω (i, j)) / (mUB : ℝ)

private noncomputable def meanSubGVar (U : ℝ) (mUB : ℕ) : ℝ≥0 :=
  ⟨(U / 2) ^ 2 / (mUB : ℝ), by positivity⟩

private lemma meanSubGVar_coe (U : ℝ) (mUB : ℕ) :
    (meanSubGVar U mUB : ℝ) = U ^ 2 / (4 * (mUB : ℝ)) := by
  change (U / 2) ^ 2 / (mUB : ℝ) = _; ring

private lemma hasSubgaussianMGF_arrayMeanPi {K mUB : ℕ} (hmUB : 0 < mUB) {U : ℝ} (hU : 0 ≤ U)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 U) (i : Fin K) :
    HasSubgaussianMGF (fun ω ↦ arrayMeanPi K mUB i ω - ∫ x, x ∂ν)
      (meanSubGVar U mUB) (Measure.pi fun _ ↦ ν) := by
  let P : Measure (Fin K × Fin mUB → ℝ) := Measure.pi fun _ ↦ ν
  let μ : ℝ := ∫ x, x ∂ν
  have hindep0 : iIndepFun (fun (j : Fin mUB) (ω : Fin K × Fin mUB → ℝ) ↦ ω (i, j)) P :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable).precomp
      (g := fun j : Fin mUB ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hindep : iIndepFun (fun (j : Fin mUB) (ω : Fin K × Fin mUB → ℝ) ↦ ω (i, j) - μ) P :=
    hindep0.comp (fun (_ : Fin mUB) (x : ℝ) ↦ x - μ) fun _ ↦ measurable_id.sub_const μ
  have hsubG_coord : ∀ j : Fin mUB,
      HasSubgaussianMGF (fun ω ↦ ω (i, j) - μ) ((‖U - 0‖₊ / 2) ^ 2) P := fun j ↦ by
    have hint : μ = P[fun ω ↦ ω (i, j)] := by
      have hm : AEMeasurable (fun ω : Fin K × Fin mUB → ℝ ↦ ω (i, j)) P :=
        (measurable_pi_apply (i, j)).aemeasurable
      have hmap : Measure.map (fun ω : Fin K × Fin mUB → ℝ ↦ ω (i, j)) P = ν :=
        (measurePreserving_eval (fun _ ↦ ν) (i, j)).map_eq
      change ∫ x, x ∂ν = ∫ ω, ω (i, j) ∂P
      rw [← hmap]
      exact integral_map hm aestronglyMeasurable_id
    rw [hint]
    exact hasSubgaussianMGF_of_mem_Icc (measurable_pi_apply (i, j)).aemeasurable
      ((measurePreserving_eval _ (i, j)).quasiMeasurePreserving.ae hν)
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun hindep
    (s := Finset.univ) (fun j _ ↦ hsubG_coord j)).const_mul ((mUB : ℝ)⁻¹)
  have hmUB_ne : (mUB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmUB.ne'
  have hfun_eq : (fun ω : Fin K × Fin mUB → ℝ ↦ (mUB : ℝ)⁻¹ * ∑ j : Fin mUB, (ω (i, j) - μ)) =
      fun ω ↦ arrayMeanPi K mUB i ω - μ := by
    ext ω; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, arrayMeanPi]; field_simp [hmUB_ne]
  rw [hfun_eq] at hscaled
  convert hscaled using 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
  apply NNReal.eq
  rw [meanSubGVar_coe]
  erw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat, coe_nnNorm]
  change U ^ 2 / (4 * (mUB : ℝ)) = (mUB : ℝ)⁻¹ ^ 2 * ((mUB : ℝ) * (‖U‖ / 2) ^ 2)
  rw [Real.norm_of_nonneg hU]
  field_simp [hmUB_ne]; ring

/-- Sub-Gaussian MGF bound for each product-space array mean. -/
theorem arrayMeanPi_mgf_le {K mUB : ℕ} (hmUB : 0 < mUB) {U : ℝ} (hU : 0 ≤ U)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 U) (i : Fin K)
    (t : ℝ) :
    let P : Measure (Fin K × Fin mUB → ℝ) := Measure.pi fun _ ↦ ν
    let μ : ℝ := ∫ x, x ∂ν
    Integrable (fun ω ↦ Real.exp (t * (arrayMeanPi K mUB i ω - μ))) P ∧
      mgf (fun ω ↦ arrayMeanPi K mUB i ω - μ) P t ≤
        Real.exp ((U ^ 2 / (4 * (mUB : ℝ))) * t ^ 2 / 2) :=
  let h := hasSubgaussianMGF_arrayMeanPi (K := K) hmUB hU ν hν i
  ⟨h.integrable_exp_mul t, by simpa [meanSubGVar_coe] using h.mgf_le t⟩

private lemma fin_avg_mem_Icc_pi {n : ℕ} (hn : 0 < n) {U : ℝ} (f : Fin n → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc 0 U) : (∑ i : Fin n, f i) / (n : ℝ) ∈ Set.Icc 0 U := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hf i).1) hn_pos.le,
    (div_le_iff₀ hn_pos).mpr ((Finset.sum_le_sum fun i _ ↦ (hf i).2).trans_eq (by simp [mul_comm]))⟩

/-- Product-space concentration theorem: `K` array means of `mUB` i.i.d. `[0, U]`-bounded samples
are `(levyRadius U K mUB γ, γ)`-concentrated on `[0, U]` around `∫ x, x ∂ν`. -/
theorem arrayMeans_isConcentrated_pi {K mUB : ℕ} (hK : 0 < K) (hmUB : 0 < mUB)
    {U : ℝ} (hU : 0 ≤ U) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 U) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsConcentratedOn U (arrayMeanPi K mUB) (Measure.pi fun _ : Fin K × Fin mUB ↦ ν)
      (levyRadius U K mUB γ) γ := by
  let P : Measure (Fin K × Fin mUB → ℝ) := Measure.pi fun _ ↦ ν
  let μ : ℝ := ∫ x, x ∂ν
  let τ : ℝ := levyRadius U K mUB γ
  have hae_mean : ∀ i : Fin K, ∀ᵐ ω ∂P, arrayMeanPi K mUB i ω ∈ Set.Icc 0 U := fun i ↦
    (ae_all_iff.mpr fun j ↦
      (measurePreserving_eval _ (i, j)).quasiMeasurePreserving.ae hν).mono fun ω hω ↦
      fin_avg_mem_Icc_pi hmUB (fun j ↦ ω (i, j)) hω
  have hμ_mem : μ ∈ Set.Icc 0 U := by
    have hint := Integrable.of_mem_Icc 0 U aemeasurable_id hν
    exact ⟨by simpa using integral_mono_ae (integrable_const 0) hint (hν.mono fun _ h ↦ h.1),
      by simpa using integral_mono_ae hint (integrable_const U) (hν.mono fun _ h ↦ h.2)⟩
  have hmeas_i : ∀ i : Fin K,
      Measurable fun ω : Fin K × Fin mUB → ℝ ↦ |arrayMeanPi K mUB i ω - μ| := fun i ↦
    continuous_abs.measurable.comp
      (((Finset.measurable_sum Finset.univ
        fun j _ ↦ measurable_pi_apply (i, j)).div_const _).sub_const _)
  refine ⟨hae_mean, μ, hμ_mem, ?_⟩
  rcases eq_or_lt_of_le hU with rfl | hU_pos
  · have hμ0 : μ = 0 := by linarith [hμ_mem.1, hμ_mem.2]
    have hall_zero : ∀ᵐ ω ∂P, ∀ i : Fin K, |arrayMeanPi K mUB i ω - μ| ≤ τ :=
      (ae_all_iff.mpr hae_mean).mono fun ω hω i ↦ by
        simp [le_antisymm (hω i).2 (hω i).1, hμ0, τ, levyRadius_def]
    have hs_meas : MeasurableSet {ω : Fin K × Fin mUB → ℝ |
        ∀ i : Fin K, |arrayMeanPi K mUB i ω - μ| ≤ τ} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le (hmeas_i i) measurable_const
    have hp1 : P {ω | ∀ i : Fin K, |arrayMeanPi K mUB i ω - μ| ≤ τ} = 1 :=
      (prob_compl_eq_zero_iff hs_meas).mp (ae_iff.mp hall_zero)
    rw [measureReal_def, hp1, ENNReal.toReal_one]; linarith
  · have hτ_nn := levyRadius_nonneg hU K mUB γ
    have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have htail_i : ∀ i : Fin K, P.real {ω | τ < |arrayMeanPi K mUB i ω - μ|} ≤ γ / (K : ℝ) := by
      intro i
      have hsubG := hasSubgaussianMGF_arrayMeanPi (K := K) hmUB hU ν hν i
      have hexp : Real.exp (-τ ^ 2 / (2 * (U ^ 2 / (4 * (mUB : ℝ))))) = γ / (2 * (K : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log (2 * (K : ℝ) / γ) / (2 * (mUB : ℝ)) :=
          div_nonneg (Real.log_nonneg ((one_le_div hγ0).mpr (by linarith))) (by positivity)
        have hsq : τ ^ 2 = U ^ 2 * (Real.log (2 * (K : ℝ) / γ) / (2 * (mUB : ℝ))) := by
          dsimp [τ]; rw [levyRadius_def, mul_pow, Real.sq_sqrt hlog_nn]
        rw [show -τ ^ 2 / (2 * (U ^ 2 / (4 * (mUB : ℝ)))) = -Real.log (2 * (K : ℝ) / γ) by
          rw [hsq]; field_simp [hU_pos.ne', hmUB_pos.ne']; ring]
        rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos two_pos hK_pos) hγ0), inv_div]
      have hsub : {ω : Fin K × Fin mUB → ℝ | τ < |arrayMeanPi K mUB i ω - μ|} ⊆
          {ω | τ ≤ arrayMeanPi K mUB i ω - μ} ∪ {ω | τ ≤ -(arrayMeanPi K mUB i ω - μ)} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs] at hω ⊢
        exact hω.imp le_of_lt le_of_lt
      have hb1 := hsubG.measure_ge_le hτ_nn; have hb2 := hsubG.neg.measure_ge_le hτ_nn
      rw [meanSubGVar_coe] at hb1 hb2
      calc
        P.real {ω | τ < |arrayMeanPi K mUB i ω - μ|}
            ≤ P.real ({ω | τ ≤ arrayMeanPi K mUB i ω - μ} ∪
                {ω | τ ≤ -(arrayMeanPi K mUB i ω - μ)}) := measureReal_mono hsub
        _ ≤ P.real {ω | τ ≤ arrayMeanPi K mUB i ω - μ} +
              P.real {ω | τ ≤ -(arrayMeanPi K mUB i ω - μ)} := measureReal_union_le _ _
        _ ≤ Real.exp (-τ ^ 2 / (2 * (U ^ 2 / (4 * (mUB : ℝ))))) +
              Real.exp (-τ ^ 2 / (2 * (U ^ 2 / (4 * (mUB : ℝ))))) := add_le_add hb1 hb2
        _ = γ / (K : ℝ) := by rw [hexp]; ring
    have hunion_le : P.real (⋃ i : Fin K, {ω | τ < |arrayMeanPi K mUB i ω - μ|}) ≤ γ :=
      (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ ↦ htail_i i).trans_eq
        (by simp [mul_div_cancel₀ _ hK_pos.ne']))
    have hcompl : {ω : Fin K × Fin mUB → ℝ | ∀ i : Fin K, |arrayMeanPi K mUB i ω - μ| ≤ τ} =
        (⋃ i : Fin K, {ω | τ < |arrayMeanPi K mUB i ω - μ|})ᶜ := by ext ω; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub
      (MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hmeas_i i))]
    linarith

end LevyProjectionAndConcentration

section PrivateIntervalAndLevyMechanism

/-- Number of bins `max 1 ⌈U / τ⌉₊` in the grid discretization of `[0, U]`. -/
noncomputable def intervalGridSize (U τ : ℝ) : ℕ := max 1 (Nat.ceil (U / τ))

lemma intervalGridSize_pos (U τ : ℝ) : 0 < intervalGridSize U τ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

local instance instNeZeroIntervalGridSize (U τ : ℝ) : NeZero (intervalGridSize U τ) :=
  ⟨(intervalGridSize_pos U τ).ne'⟩

/-- Grid midpoints lying inside `[0, U]` when `0 ≤ U` and `0 ≤ τ`. -/
noncomputable def intervalGridPoints (U τ : ℝ) : Fin (intervalGridSize U τ) → ℝ :=
  fun k ↦ min U ((k.1 : ℝ) * τ + τ / 2)

lemma intervalGridPoints_mem_Icc {U τ : ℝ} (hU : 0 ≤ U) (hτ : 0 ≤ τ)
    (k : Fin (intervalGridSize U τ)) : intervalGridPoints U τ k ∈ Set.Icc 0 U :=
  ⟨le_min hU (by positivity), min_le_left _ _⟩

/-- Exact grid alignment (`alg.tex:234`): when `τ` divides `U` (`U = M * τ` with `0 < M` and
`0 < τ`), there are `M` bins and every midpoint `(k + 1/2) * τ` lies strictly inside `(0, U)`
without clipping. -/
theorem intervalGrid_exact_of_mul {U τ : ℝ} (hτ : 0 < τ) {M : ℕ} (hM : 0 < M)
    (hdiv : U = (M : ℝ) * τ) :
    intervalGridSize U τ = M ∧
    ∀ k : Fin (intervalGridSize U τ),
      intervalGridPoints U τ k = (k.1 : ℝ) * τ + τ / 2 := by
  have hdiv_eq : U / τ = (M : ℝ) := by rw [hdiv, mul_div_cancel_right₀ _ hτ.ne']
  have hceil : Nat.ceil (U / τ) = M := by rw [hdiv_eq, Nat.ceil_natCast]
  have hsize : intervalGridSize U τ = M := by rw [intervalGridSize, hceil, max_eq_right hM]
  refine ⟨hsize, fun k ↦ ?_⟩
  rw [intervalGridPoints, min_eq_right]
  have hk_lt : (k.1 : ℝ) ≤ (M : ℝ) - 1 := by
    have hk1 : k.1 + 1 ≤ M := by rw [← hsize]; exact k.isLt
    have hk1R : (k.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk1
    linarith
  nlinarith

/-- Index realizing `argmin_k |y - T k|` on a nonempty finite grid `T`. -/
noncomputable def nearestGridIdx {M : ℕ} [NeZero M] (T : Fin M → ℝ) (y : ℝ) : Fin M :=
  let dMin := Finset.univ.inf' Finset.univ_nonempty fun k : Fin M ↦ |y - T k|
  (Finset.univ.filter fun k : Fin M ↦ |y - T k| = dMin).min' (by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k : Fin M ↦ |y - T k|
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩)

/-- Nearest grid point `T (nearestGridIdx T y)`. -/
noncomputable def nearestGridPoint {M : ℕ} [NeZero M] (T : Fin M → ℝ) (y : ℝ) : ℝ :=
  T (nearestGridIdx T y)

lemma nearestGridPoint_mem_Icc {M : ℕ} [NeZero M] {T : Fin M → ℝ} {U : ℝ}
    (hT : ∀ k, T k ∈ Set.Icc 0 U) (y : ℝ) : nearestGridPoint T y ∈ Set.Icc 0 U :=
  hT (nearestGridIdx T y)

/-- Counterexample distinguishing minimum distance `min_{x ∈ T} |y - x|` from the nearest grid
point `nearestGridPoint T y` at `T = ![3, 5]` and `y = 3`. -/
theorem not_min_dist_eq_nearestGridPoint :
    let T : Fin 2 → ℝ := ![3, 5]
    (Finset.univ.inf' Finset.univ_nonempty fun k : Fin 2 ↦ |(3 : ℝ) - T k|) ≠
      nearestGridPoint T 3 := by
  intro T
  have hmin : (Finset.univ.inf' Finset.univ_nonempty fun k : Fin 2 ↦ |(3 : ℝ) - T k|) = 0 :=
    le_antisymm ((Finset.inf'_le (fun k : Fin 2 ↦ |(3 : ℝ) - T k|) (Finset.mem_univ 0)).trans_eq
      (by norm_num [T])) ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ abs_nonneg _)
  have hidx : nearestGridIdx T 3 = 0 := le_antisymm (Finset.min'_le _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmin]; norm_num [T]⟩)) (Fin.zero_le _)
  rw [hmin, nearestGridPoint, hidx]; norm_num [T]

/-- Cost function `max(|{i : μ_i < x}|, |{i : μ_i > x}|)` of the private interval subroutine. -/
noncomputable def privateIntervalCost {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (D : UserDatabase m) (k : Fin M) : ℕ :=
  let mu : Fin (bestFitArrayCount D mUB) → ℝ :=
    fun i ↦ nearestGridPoint T (arrayMean (bestFitArrays D mUB i))
  max (Finset.univ.filter fun i ↦ mu i < T k).card
      (Finset.univ.filter fun i ↦ T k < mu i).card

/-- Quality score `-privateIntervalCost` for the exponential mechanism over the grid `T`. -/
noncomputable def privateIntervalScore {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (D : UserDatabase m) (k : Fin M) : ℝ :=
  -(privateIntervalCost mUB T D k : ℝ)

/-- User-level sensitivity `1` of `privateIntervalScore`. -/
theorem hasSensitivity_privateIntervalScore {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) :
    HasSensitivity (UserLevelNeighbors (m := m)) (privateIntervalScore mUB T) 1 := by
  rw [hasSensitivity_iff]
  intro D₁ D₂ ⟨ℓ₀, _, huser⟩ k
  obtain ⟨hlt12, hlt21⟩ := bestFit_finset_card_sub_le mUB D₁ D₂ ℓ₀ huser
    (fun A ↦ nearestGridPoint T (arrayMean A)) (· < T k)
  obtain ⟨hgt12, hgt21⟩ := bestFit_finset_card_sub_le mUB D₁ D₂ ℓ₀ huser
    (fun A ↦ nearestGridPoint T (arrayMean A)) (T k < ·)
  rw [privateIntervalScore, privateIntervalScore, abs_sub_comm]
  change |-(privateIntervalCost mUB T D₂ k : ℝ) - -(privateIntervalCost mUB T D₁ k : ℝ)| ≤ 1
  rw [neg_sub_neg, abs_le]
  have h1_le : (privateIntervalCost mUB T D₁ k : ℝ) ≤ (privateIntervalCost mUB T D₂ k : ℝ) + 1 := by
    exact_mod_cast (max_le (hlt12.trans (Nat.add_le_add_right (le_max_left _ _) 1))
      (hgt12.trans (Nat.add_le_add_right (le_max_right _ _) 1)) :
      privateIntervalCost mUB T D₁ k ≤ privateIntervalCost mUB T D₂ k + 1)
  have h2_le : (privateIntervalCost mUB T D₂ k : ℝ) ≤ (privateIntervalCost mUB T D₁ k : ℝ) + 1 := by
    exact_mod_cast (max_le (hlt21.trans (Nat.add_le_add_right (le_max_left _ _) 1))
      (hgt21.trans (Nat.add_le_add_right (le_max_right _ _) 1)) :
      privateIntervalCost mUB T D₂ k ≤ privateIntervalCost mUB T D₁ k + 1)
  constructor <;> linarith

/-- Exponential-mechanism probability distribution over grid `T` using privacy budget `ε / 2`. -/
noncomputable def privateIntervalGridProbs {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (ε : ℝ) (D : UserDatabase m) (k : Fin M) : ℝ :=
  expMechanism (privateIntervalScore mUB T) 1 (ε / 2) D k

lemma privateIntervalGridProbs_isDiscreteMarkovKernel {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (ε : ℝ) :
    IsDiscreteMarkovKernel (privateIntervalGridProbs (m := m) mUB T ε) :=
  expMechanism_isDiscreteMarkovKernel (privateIntervalScore mUB T) 1 (ε / 2)

/-- Pure `(ε / 2)`-DP of `privateIntervalGridProbs`. -/
theorem isPureDP_privateIntervalGridProbs {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDP (UserLevelNeighbors (m := m)) (privateIntervalGridProbs mUB T ε) (ε / 2) :=
  isPureDP_expMechanism (hasSensitivity_privateIntervalScore mUB T) zero_lt_one (by linarith)

/-- Probability measure on `Fin M` generated by `privateIntervalGridProbs`. -/
noncomputable def privateIntervalGridMeasure {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (ε : ℝ) (D : UserDatabase m) : Measure (Fin M) :=
  (privateIntervalGridProbs_isDiscreteMarkovKernel mUB T ε).toMeasure D

lemma isProbabilityMeasure_privateIntervalGridMeasure {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (ε : ℝ) (D : UserDatabase m) :
    IsProbabilityMeasure (privateIntervalGridMeasure mUB T ε D) :=
  (privateIntervalGridProbs_isDiscreteMarkovKernel mUB T ε).toMeasure_isProbabilityMeasure D

private lemma isApproxIndistinguishable_of_isPureDP {D Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hK : IsDiscreteMarkovKernel M) (hDP : IsPureDP Adj M ε) (hSymm : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {x y : D} (hxy : Adj x y) :
    IsApproxIndistinguishable ε 0 (hK.toMeasure x) (hK.toMeasure y) := by
  have _ := hK.toMeasure_isProbabilityMeasure x; have _ := hK.toMeasure_isProbabilityMeasure y
  rw [isApproxIndistinguishable_iff_forall]; intro E _; classical
  let S : Finset Y := Finset.univ.filter (· ∈ E)
  rw [show E = (S : Set Y) by ext z; simp [S], hK.measureReal_toMeasure_finset x S,
    hK.measureReal_toMeasure_finset y S, approxIndistinguishableReal_iff, add_zero, add_zero]
  rw [isPureDP_iff, isApproxDP_iff] at hDP
  exact ⟨by simpa using hDP hxy S, by simpa using hDP (hSymm hxy) S⟩

/-- Interval endpoints `(max 0 (μ̂ - 3τ/2), min (μ̂ + 3τ/2) U)`. -/
noncomputable def privateIntervalBounds (U τ μhat : ℝ) : ℝ × ℝ :=
  (max 0 (μhat - 3 * τ / 2), min (μhat + 3 * τ / 2) U)

lemma privateIntervalBounds_mem_and_lt {U τ μhat : ℝ} (hU : 0 < U) (hτ : 0 < τ)
    (hμ : μhat ∈ Set.Icc 0 U) :
    let ab := privateIntervalBounds U τ μhat
    0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ U :=
  ⟨le_max_left _ _, lt_min_iff.mpr ⟨max_lt (by linarith [hμ.1]) (by linarith),
    max_lt hU (by linarith [hμ.2])⟩, min_le_right _ _⟩

/-- Private interval distribution over `(a, b) : ℝ × ℝ` produced by the grid subroutine. -/
noncomputable def privateIntervalMeasure {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (U : ℝ) (mUB : ℕ) (τ : ℝ) (T : Fin M → ℝ) (ε : ℝ) (D : UserDatabase m) : Measure (ℝ × ℝ) :=
  (privateIntervalGridMeasure mUB T ε D).map fun k ↦ privateIntervalBounds U τ (T k)

lemma isProbabilityMeasure_privateIntervalMeasure {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (U : ℝ) (mUB : ℕ) (τ : ℝ) (T : Fin M → ℝ) (ε : ℝ) (D : UserDatabase m) :
    IsProbabilityMeasure (privateIntervalMeasure U mUB τ T ε D) := by
  have _ := isProbabilityMeasure_privateIntervalGridMeasure mUB T ε D
  rw [privateIntervalMeasure]; infer_instance

/-- `(ε / 2)`-indistinguishability of `privateIntervalMeasure` under `UserLevelNeighbors`. -/
theorem isApproxIndistinguishable_privateIntervalMeasure {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (U : ℝ) (mUB : ℕ) (τ : ℝ) (T : Fin M → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {D₁ D₂ : UserDatabase m} (hnbr : UserLevelNeighbors D₁ D₂) :
    IsApproxIndistinguishable (ε / 2) 0
      (privateIntervalMeasure U mUB τ T ε D₁) (privateIntervalMeasure U mUB τ T ε D₂) :=
  (isApproxIndistinguishable_of_isPureDP (privateIntervalGridProbs_isDiscreteMarkovKernel mUB T ε)
    (isPureDP_privateIntervalGridProbs mUB T hε) (fun _ _ h ↦ h.symm) hnbr).map
    (measurable_of_finite _)

private lemma isApproxIndistinguishable_bind_bind {S Θ : Type*} [MeasurableSpace S]
    [MeasurableSpace Θ] {α₁ α₂ : ℝ} {ν₁ ν₂ : Measure S}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {P₁ P₂ : S → Measure Θ}
    (hν : IsApproxIndistinguishable α₁ 0 ν₁ ν₂) (hPm₁ : Measurable P₁) (hPm₂ : Measurable P₂)
    (hProb₁ : ∀ᵐ s ∂ν₁, IsProbabilityMeasure (P₁ s))
    (hProb₂ : ∀ᵐ s ∂ν₁, IsProbabilityMeasure (P₂ s))
    (hP : ∀ᵐ s ∂ν₁, IsApproxIndistinguishable α₂ 0 (P₁ s) (P₂ s)) :
    IsApproxIndistinguishable (α₁ + α₂) 0 (ν₁.bind P₁) (ν₂.bind P₂) := by
  have hProb₂' : ∀ᵐ s ∂ν₂, IsProbabilityMeasure (P₂ s) := hν.symm.absolutelyContinuous hProb₂
  have _ := isProbabilityMeasure_bind hPm₁.aemeasurable hProb₁
  have _ := isProbabilityMeasure_bind hPm₂.aemeasurable hProb₂
  have _ := isProbabilityMeasure_bind hPm₂.aemeasurable hProb₂'
  have hleft := IsApproxIndistinguishable.bind_of_isProbabilityMeasure
    hPm₁.aemeasurable hPm₂.aemeasurable hProb₁ hProb₂ hP
  have h_one : ∀ {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      (∀ᵐ s ∂μ₂, IsProbabilityMeasure (P₂ s)) → IsApproxIndistinguishable α₁ 0 μ₁ μ₂ →
      ∀ E : Set Θ, MeasurableSet E → (μ₁.bind P₂).real E ≤ Real.exp α₁ * (μ₂.bind P₂).real E := by
    intro μ₁ μ₂ _ _ hPm₂' hμ E hE
    have _ := isProbabilityMeasure_bind hPm₂.aemeasurable hPm₂'
    have hle : (μ₁.bind P₂) E ≤ ENNReal.ofReal (Real.exp α₁) * (μ₂.bind P₂) E := by
      rw [Measure.bind_apply hE hPm₂.aemeasurable, Measure.bind_apply hE hPm₂.aemeasurable]
      exact (lintegral_mono' hμ.le_smul le_rfl).trans_eq
        (by rw [lintegral_smul_measure, smul_eq_mul])
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg α₁)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)) hle
  have hright : IsApproxIndistinguishable α₁ 0 (ν₁.bind P₂) (ν₂.bind P₂) := by
    rw [isApproxIndistinguishable_iff_forall]; intro E hE
    rw [approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨h_one hProb₂' hν E hE, h_one hProb₂ hν.symm E hE⟩
  rw [add_comm]; exact hleft.trans_zero hright

private lemma isApproxIndistinguishable_laplace_bind {S : Type*} [MeasurableSpace S]
    {L : ℕ} {m : Fin L → ℕ} {ε : ℝ} (hε : 0 < ε) {ν₁ ν₂ : Measure S}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν : IsApproxIndistinguishable (ε / 2) 0 ν₁ ν₂) (q : S → UserDatabase m → ℝ) (w : S → ℝ)
    (D₁ D₂ : UserDatabase m)
    (hm₁ : Measurable fun s ↦ TauCeti.Probability.laplaceMeasure (q s D₁) (2 * w s / ε))
    (hm₂ : Measurable fun s ↦ TauCeti.Probability.laplaceMeasure (q s D₂) (2 * w s / ε))
    (hw_pos : ∀ᵐ s ∂ν₁, 0 < w s) (hdiff : ∀ᵐ s ∂ν₁, |q s D₁ - q s D₂| ≤ w s) :
    IsApproxIndistinguishable ε 0
      (ν₁.bind fun s ↦ TauCeti.Probability.laplaceMeasure (q s D₁) (2 * w s / ε))
      (ν₂.bind fun s ↦ TauCeti.Probability.laplaceMeasure (q s D₂) (2 * w s / ε)) := by
  have hProb : ∀ D : UserDatabase m, ∀ᵐ s ∂ν₁,
      IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (q s D) (2 * w s / ε)) := fun _ ↦
    hw_pos.mono fun s hs ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
      (div_pos (mul_pos two_pos hs) hε) _
  have hP : ∀ᵐ s ∂ν₁, IsApproxIndistinguishable (ε / 2) 0
      (TauCeti.Probability.laplaceMeasure (q s D₁) (2 * w s / ε))
      (TauCeti.Probability.laplaceMeasure (q s D₂) (2 * w s / ε)) := by
    filter_upwards [hw_pos, hdiff] with s hs hd
    have hb : 0 < 2 * w s / ε := div_pos (mul_pos two_pos hs) hε
    exact (isApproxIndistinguishable_laplaceMeasure hb _ _).mono
      ((div_le_iff₀ hb).mpr (hd.trans_eq (by field_simp [hε.ne']))) le_rfl
  simpa [add_halves] using isApproxIndistinguishable_bind_bind hν hm₁ hm₂ (hProb D₁) (hProb D₂) hP

private lemma measurable_levyKernel {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (ε : ℝ)
    (D : UserDatabase m) :
    Measurable fun ab : ℝ × ℝ ↦
      TauCeti.Probability.laplaceMeasure (levyQuery mUB ab.1 ab.2 D)
        (2 * ((ab.2 - ab.1) / (bestFitCount m mUB : ℝ)) / ε) := by
  have hq : Measurable fun ab : ℝ × ℝ ↦ levyQuery mUB ab.1 ab.2 D := by
    simp only [levyQuery]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_intervalProj.comp (measurable_id.prodMk measurable_const)).div_const _
  exact TauCeti.Probability.measurable_laplaceMeasure.comp
    (hq.prodMk ((((measurable_snd.sub measurable_fst).div_const _).const_mul 2).div_const ε))

/-- Full composed `Levy` mechanism combining `PrivateInterval` (`ε/2`) and projected `Laplace`
mean estimation (`ε/2`). -/
noncomputable def levyMechanism {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ) (τ ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  (privateIntervalMeasure U mUB τ (intervalGridPoints U τ) ε D).bind fun ab ↦
    TauCeti.Probability.laplaceMeasure (levyQuery mUB ab.1 ab.2 D)
      (2 * ((ab.2 - ab.1) / (bestFitCount m mUB : ℝ)) / ε)

private lemma ae_privateIntervalMeasure_bounds {L : ℕ} {m : Fin L → ℕ}
    {U τ : ℝ} (hU : 0 < U) (hτ : 0 < τ) (mUB : ℕ) (ε : ℝ) (D : UserDatabase m) :
    ∀ᵐ ab ∂(privateIntervalMeasure U mUB τ (intervalGridPoints U τ) ε D),
      0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ U := by
  have hmeas : MeasurableSet {ab : ℝ × ℝ | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ U} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have _ := isProbabilityMeasure_privateIntervalGridMeasure mUB (intervalGridPoints U τ) ε D
  rw [privateIntervalMeasure, ae_map_iff (measurable_of_finite _).aemeasurable hmeas]
  exact ae_of_all _ fun k ↦ privateIntervalBounds_mem_and_lt hU hτ
    (intervalGridPoints_mem_Icc hU.le hτ.le k)

/-- Under positive parameters, `levyMechanism` outputs a probability measure. -/
lemma isProbabilityMeasure_levyMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U τ ε : ℝ} (hU : 0 < U) (hτ : 0 < τ) (hε : 0 < ε)
    {mUB : ℕ} (hmUB : 0 < mUB) (D : UserDatabase m) :
    IsProbabilityMeasure (levyMechanism U mUB τ ε D) := by
  have _ := isProbabilityMeasure_privateIntervalMeasure U mUB τ (intervalGridPoints U τ) ε D
  have hK_pos : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  refine isProbabilityMeasure_bind (measurable_levyKernel mUB ε D).aemeasurable ?_
  filter_upwards [ae_privateIntervalMeasure_bounds hU hτ mUB ε D] with ab hab
  exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
    (div_pos (mul_pos two_pos (div_pos (sub_pos.mpr hab.2.1) hK_pos)) hε) _

/-- User-level `ε`-DP of `levyMechanism` via sequential composition (`ε / 2 + ε / 2 = ε`). -/
theorem isUserLevelDP_levyMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U τ ε : ℝ} (hU : 0 < U) (hτ : 0 < τ) (hε : 0 < ε)
    {mUB : ℕ} (hmUB : 0 < mUB) :
    UserLevelDP U (levyMechanism (m := m) U mUB τ ε) ε := by
  intro D₁ D₂ h1 h2 hnbr
  have _ := isProbabilityMeasure_privateIntervalMeasure U mUB τ (intervalGridPoints U τ) ε D₁
  have _ := isProbabilityMeasure_privateIntervalMeasure U mUB τ (intervalGridPoints U τ) ε D₂
  have hK_pos : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  have hae := ae_privateIntervalMeasure_bounds hU hτ mUB ε D₁
  exact isApproxIndistinguishable_laplace_bind hε
    (isApproxIndistinguishable_privateIntervalMeasure U mUB τ (intervalGridPoints U τ) hε.le hnbr)
    (fun ab D ↦ levyQuery mUB ab.1 ab.2 D)
    (fun ab ↦ (ab.2 - ab.1) / (bestFitCount m mUB : ℝ)) D₁ D₂
    (measurable_levyKernel mUB ε D₁) (measurable_levyKernel mUB ε D₂)
    (hae.mono fun ab hab ↦ div_pos (sub_pos.mpr hab.2.1) hK_pos)
    (hae.mono fun ab hab ↦ abs_levyQuery_sub_le hL hm hU.le hmUB hab.2.1.le h1 h2 hnbr)

/-- General upper bound on the sensitivity of `levyQuery` over `privateIntervalBounds`:
`(b - a) / Kbar ≤ min (3τ / Kbar) (U / Kbar)`. -/
theorem levyIntervalSens_le {U τ μhat : ℝ} {Kbar : ℕ} (hK : 0 < Kbar) :
    let ab := privateIntervalBounds U τ μhat
    (ab.2 - ab.1) / (Kbar : ℝ) ≤ min (3 * τ / (Kbar : ℝ)) (U / (Kbar : ℝ)) := by
  have hK_pos : (0 : ℝ) < Kbar := Nat.cast_pos.mpr hK
  dsimp only [privateIntervalBounds]
  have h1 : min (μhat + 3 * τ / 2) U - max 0 (μhat - 3 * τ / 2) ≤ 3 * τ := by
    linarith [min_le_left (μhat + 3 * τ / 2) U, le_max_right 0 (μhat - 3 * τ / 2)]
  have h2 : min (μhat + 3 * τ / 2) U - max 0 (μhat - 3 * τ / 2) ≤ U := by
    linarith [min_le_right (μhat + 3 * τ / 2) U, le_max_left 0 (μhat - 3 * τ / 2)]
  exact le_min (div_le_div_of_nonneg_right h1 hK_pos.le) (div_le_div_of_nonneg_right h2 hK_pos.le)

/-- Exact equality `(b - a) / Kbar = min (3τ / Kbar) (U / Kbar)` in the interior regime. -/
theorem levyIntervalSens_eq_of_interior {U τ μhat : ℝ} (h3 : 3 * τ ≤ U)
    (hlo : 3 * τ / 2 ≤ μhat) (hhi : μhat + 3 * τ / 2 ≤ U) {Kbar : ℕ} (hK : 0 < Kbar) :
    let ab := privateIntervalBounds U τ μhat
    (ab.2 - ab.1) / (Kbar : ℝ) = min (3 * τ / (Kbar : ℝ)) (U / (Kbar : ℝ)) := by
  have hK_pos : (0 : ℝ) < Kbar := Nat.cast_pos.mpr hK
  dsimp only [privateIntervalBounds]
  rw [max_eq_right (by linarith), min_eq_left hhi,
    min_eq_left (div_le_div_of_nonneg_right h3 hK_pos.le)]
  ring_nf

/-- Exact equality `(b - a) / Kbar = min (3τ / Kbar) (U / Kbar)` when `U ≤ 3τ` and both endpoints
saturate. -/
theorem levyIntervalSens_eq_of_wide {U τ μhat : ℝ} (hwide : U ≤ 3 * τ)
    (hlo : μhat - 3 * τ / 2 ≤ 0) (hhi : U ≤ μhat + 3 * τ / 2) {Kbar : ℕ} (hK : 0 < Kbar) :
    let ab := privateIntervalBounds U τ μhat
    (ab.2 - ab.1) / (Kbar : ℝ) = min (3 * τ / (Kbar : ℝ)) (U / (Kbar : ℝ)) := by
  have hK_pos : (0 : ℝ) < Kbar := Nat.cast_pos.mpr hK
  dsimp only [privateIntervalBounds]
  rw [max_eq_left hlo, min_eq_right hhi, sub_zero,
    min_eq_right (div_le_div_of_nonneg_right hwide hK_pos.le)]

/-- Counterexample showing strict inequality at the boundary grid point `μ̂ = τ / 2`: when
`0 < τ` and `3τ ≤ U`, `(b - a) / Kbar < min (3τ / Kbar) (U / Kbar)`. -/
theorem exists_levyIntervalSens_lt_min {U τ : ℝ} (hτ : 0 < τ) (h3 : 3 * τ ≤ U)
    {Kbar : ℕ} (hK : 0 < Kbar) :
    let μhat := intervalGridPoints U τ ⟨0, intervalGridSize_pos U τ⟩
    let ab := privateIntervalBounds U τ μhat
    (ab.2 - ab.1) / (Kbar : ℝ) < min (3 * τ / (Kbar : ℝ)) (U / (Kbar : ℝ)) := by
  have hK_pos : (0 : ℝ) < Kbar := Nat.cast_pos.mpr hK
  have hgrid0 : intervalGridPoints U τ ⟨0, intervalGridSize_pos U τ⟩ = τ / 2 := by
    simp only [intervalGridPoints, Nat.cast_zero, zero_mul, zero_add]
    exact min_eq_right (by linarith)
  dsimp only [privateIntervalBounds]
  rw [hgrid0, max_eq_left (by linarith), min_eq_left (by linarith), sub_zero,
    min_eq_left (div_le_div_of_nonneg_right h3 hK_pos.le)]
  exact div_lt_div_of_pos_right (by linarith) hK_pos

/-- Heuristic optimization objective `∑ min(m_ℓ, mUB) / √mUB`. -/
noncomputable def levyObj {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : ℝ :=
  (clippedSampleSum m mUB : ℝ) / Real.sqrt (mUB : ℝ)

lemma levyObj_def {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    levyObj m mUB = (clippedSampleSum m mUB : ℝ) / Real.sqrt (mUB : ℝ) := rfl

/-- Predicate asserting that `mUB ∈ [m_⋆, m^★]` maximizes `levyObj m`. -/
def IsUbOptimLevy {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : Prop :=
  minUserSamples m ≤ mUB ∧ mUB ≤ maxUserSamples m ∧
    ∀ m' : ℕ, minUserSamples m ≤ m' → m' ≤ maxUserSamples m → levyObj m m' ≤ levyObj m mUB

lemma exists_isUbOptimLevy {L : ℕ} (m : Fin L → ℕ) : ∃ mUB : ℕ, IsUbOptimLevy m mUB := by
  obtain ⟨mUB, hmUB, hmax⟩ := Finset.exists_max_image _ (levyObj m)
    ⟨minUserSamples m, Finset.mem_Icc.mpr ⟨le_rfl, minUserSamples_le_maxUserSamples m⟩⟩
  rw [Finset.mem_Icc] at hmUB
  exact ⟨mUB, hmUB.1, hmUB.2, fun m' h1 h2 ↦ hmax m' (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩

/-- Chosen array-size parameter `mUB` maximizing `levyObj m` over `[m_⋆, m^★]`. -/
noncomputable def ubOptimLevy {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  Classical.choose (exists_isUbOptimLevy m)

lemma ubOptimLevy_spec {L : ℕ} (m : Fin L → ℕ) : IsUbOptimLevy m (ubOptimLevy m) :=
  Classical.choose_spec (exists_isUbOptimLevy m)

end PrivateIntervalAndLevyMechanism

section QuantileAlgorithm

/-- Projected-mean query `f_Quantile(D) = Kbar⁻¹ * ∑ i, Π_{[a', b']}(Ā_i)` under `BestFit`. -/
noncomputable def quantileQuery {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (a' b' : ℝ)
    (D : UserDatabase m) : ℝ :=
  levyQuery mUB a' b' D

lemma quantileQuery_eq_levyQuery {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (a' b' : ℝ)
    (D : UserDatabase m) : quantileQuery mUB a' b' D = levyQuery mUB a' b' D := rfl

/-- Exact user-level sensitivity `(b' - a') / Kbar` of `quantileQuery` when `0 ≤ a' ≤ b' ≤ U`. -/
theorem userLevelSensitivity_quantileQuery {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) {a' b' : ℝ} (ha0 : 0 ≤ a') (hab : a' ≤ b') (hbU : b' ≤ U) :
    userLevelSensitivity U (quantileQuery (m := m) mUB a' b') =
      (b' - a') / (bestFitCount m mUB : ℝ) :=
  userLevelSensitivity_levyQuery hL hm hU hmUB hle ha0 hab hbU

/-- Fixed-interval `Quantile` Laplace step `f_Quantile(D) + Lap(2 * ((b' - a') / Kbar) / ε)`. -/
noncomputable def quantileFixedMechanism {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (a' b' ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  levyFixedMechanism mUB a' b' ε D

/-- User-level `(ε / 2)`-DP of `quantileFixedMechanism` for fixed `a' < b'`. -/
theorem isUserLevelDP_quantileFixedMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) {a' b' ε : ℝ}
    (hab : a' < b') (hε : 0 < ε) :
    UserLevelDP U (quantileFixedMechanism (m := m) mUB a' b' ε) (ε / 2) :=
  isUserLevelDP_levyFixedMechanism hL hm hU hmUB hab hε

/-- Continuous rank-cost weight `exp(-ε₀ * |#{i : Ā_i < x} - q * Kbar| / 2)` on `[0, U]`
for Smith's continuous quantile exponential mechanism without discretizing `[0, U]`. -/
noncomputable def privateQuantileWeight {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (q ε₀ : ℝ)
    (D : UserDatabase m) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ε₀ *
    |((Finset.univ.filter fun i : Fin (bestFitArrayCount D mUB) ↦
        arrayMean (bestFitArrays D mUB i) < x).card : ℝ) -
      q * (bestFitArrayCount D mUB : ℝ)| / 2))

private lemma privateQuantileWeight_eq_sum {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (q ε₀ : ℝ)
    (D : UserDatabase m) (x : ℝ) :
    privateQuantileWeight mUB q ε₀ D x =
      ENNReal.ofReal (Real.exp (-ε₀ *
        |(∑ i : Fin (bestFitArrayCount D mUB),
            if arrayMean (bestFitArrays D mUB i) < x then (1 : ℝ) else 0) -
          q * (bestFitArrayCount D mUB : ℝ)| / 2)) := by
  simp only [privateQuantileWeight, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

@[fun_prop]
private lemma measurable_privateQuantileWeight {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (q ε₀ : ℝ)
    (D : UserDatabase m) : Measurable (privateQuantileWeight mUB q ε₀ D) := by
  have hfun : privateQuantileWeight mUB q ε₀ D = fun x ↦ ENNReal.ofReal (Real.exp (-ε₀ *
      |(∑ i : Fin (bestFitArrayCount D mUB),
          if arrayMean (bestFitArrays D mUB i) < x then (1 : ℝ) else 0) -
        q * (bestFitArrayCount D mUB : ℝ)| / 2)) :=
    funext (privateQuantileWeight_eq_sum mUB q ε₀ D)
  rw [hfun]
  have hsum : Measurable fun x : ℝ ↦ ∑ i : Fin (bestFitArrayCount D mUB),
      if arrayMean (bestFitArrays D mUB i) < x then (1 : ℝ) else 0 :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const
  exact (((((continuous_abs.measurable.comp (hsum.sub measurable_const)).const_mul
    (-ε₀)).div_const 2)).exp).ennreal_ofReal

/-- Unnormalized measure `(volume.restrict (Icc 0 U)).withDensity (privateQuantileWeight ...)`. -/
noncomputable def privateQuantileUnnorm {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ) (q ε₀ : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 U)).withDensity (privateQuantileWeight mUB q ε₀ D)

/-- Continuous exponential quantile distribution on `[0, U]` with privacy parameter `ε₀`. -/
noncomputable def privateQuantileMeasure {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ) (q ε₀ : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  (privateQuantileUnnorm U mUB q ε₀ D Set.univ)⁻¹ • privateQuantileUnnorm U mUB q ε₀ D

private lemma privateQuantileUnnorm_univ_bounds {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U)
    (mUB : ℕ) (q : ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (D : UserDatabase m) :
    0 < privateQuantileUnnorm U mUB q ε₀ D Set.univ ∧
      privateQuantileUnnorm U mUB q ε₀ D Set.univ < ⊤ := by
  have hZ_eq : privateQuantileUnnorm U mUB q ε₀ D Set.univ =
      ∫⁻ x in Set.Icc 0 U, privateQuantileWeight mUB q ε₀ D x := by
    rw [privateQuantileUnnorm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let c : ℝ := Real.exp (-ε₀ *
    ((bestFitArrayCount D mUB : ℝ) + |q * (bestFitArrayCount D mUB : ℝ)|) / 2)
  have hlow : ∀ x : ℝ, ENNReal.ofReal c ≤ privateQuantileWeight mUB q ε₀ D x := fun x ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcard : ((Finset.univ.filter fun i : Fin (bestFitArrayCount D mUB) ↦
        arrayMean (bestFitArrays D mUB i) < x).card : ℝ) ≤ (bestFitArrayCount D mUB : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have habs : |((Finset.univ.filter fun i : Fin (bestFitArrayCount D mUB) ↦
        arrayMean (bestFitArrays D mUB i) < x).card : ℝ) - q * (bestFitArrayCount D mUB : ℝ)| ≤
        (bestFitArrayCount D mUB : ℝ) + |q * (bestFitArrayCount D mUB : ℝ)| :=
      (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg (Nat.cast_nonneg _)]) le_rfl)
    nlinarith
  have hhigh : ∀ x : ℝ, privateQuantileWeight mUB q ε₀ D x ≤ 1 := fun x ↦
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε₀) (abs_nonneg _)) (by norm_num)))
  have hvol : volume (Set.Icc (0 : ℝ) U) = ENNReal.ofReal U := by rw [Real.volume_Icc, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hZ_eq]
    have h1 : ENNReal.ofReal c * ENNReal.ofReal U ≤
        ∫⁻ x in Set.Icc 0 U, privateQuantileWeight mUB q ε₀ D x := calc
      ENNReal.ofReal c * ENNReal.ofReal U
          = ENNReal.ofReal c * volume (Set.Icc (0 : ℝ) U) := by rw [hvol]
      _ = ∫⁻ _ in Set.Icc (0 : ℝ) U, ENNReal.ofReal c := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun x _ ↦ hlow x
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr hU).ne') h1
  · rw [hZ_eq]
    exact (setLIntegral_mono' measurableSet_Icc fun x _ ↦ hhigh x).trans_lt (by
      simp [hvol])

lemma isProbabilityMeasure_privateQuantileMeasure {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U)
    (mUB : ℕ) (q : ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (D : UserDatabase m) :
    IsProbabilityMeasure (privateQuantileMeasure U mUB q ε₀ D) := by
  obtain ⟨hZ0, hZtop⟩ := privateQuantileUnnorm_univ_bounds hU mUB q hε₀ D
  exact ⟨by rw [privateQuantileMeasure, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hZ0.ne' hZtop.ne]⟩

lemma privateQuantileMeasure_singleton_eq_zero {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ)
    (q ε₀ : ℝ) (D : UserDatabase m) (x : ℝ) :
    privateQuantileMeasure U mUB q ε₀ D {x} = 0 := by
  have hsing : (volume.restrict (Set.Icc 0 U)) {x} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
  have hu : privateQuantileUnnorm U mUB q ε₀ D {x} = 0 := by
    rw [privateQuantileUnnorm, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr hsing, lintegral_zero_measure]
  simp [privateQuantileMeasure, hu]

lemma privateQuantileMeasure_ae_mem_Icc {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ)
    (q ε₀ : ℝ) (D : UserDatabase m) :
    ∀ᵐ x ∂(privateQuantileMeasure U mUB q ε₀ D), x ∈ Set.Icc 0 U := by
  rw [ae_iff]
  have hcompl : (volume.restrict (Set.Icc 0 U)) (Set.Icc 0 U)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have hu : privateQuantileUnnorm U mUB q ε₀ D (Set.Icc 0 U)ᶜ = 0 := by
    rw [privateQuantileUnnorm, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_eq_zero.mpr hcompl, lintegral_zero_measure]
  change privateQuantileMeasure U mUB q ε₀ D (Set.Icc 0 U)ᶜ = 0
  simp [privateQuantileMeasure, hu]

/-- Pure `ε₀`-DP of `privateQuantileMeasure` under `UserLevelNeighbors`. -/
theorem isUserLevelDP_privateQuantileMeasure {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U)
    (mUB : ℕ) (q : ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    UserLevelDP U (privateQuantileMeasure (m := m) U mUB q ε₀) ε₀ := by
  intro D₁ D₂ _ _ hnbr
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB q hε₀ D₁
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB q hε₀ D₂
  have h_unnorm : ∀ ⦃A B : UserDatabase m⦄, UserLevelNeighbors A B → ∀ E : Set ℝ, MeasurableSet E →
      privateQuantileUnnorm U mUB q ε₀ A E ≤
        ENNReal.ofReal (Real.exp (ε₀ / 2)) * privateQuantileUnnorm U mUB q ε₀ B E := by
    intro A B ⟨ℓ₀, _, huser⟩ E hE
    have hKeq := (bestFit_structure_independent_of_data A B mUB ℓ₀ huser).2
    rw [privateQuantileUnnorm, privateQuantileUnnorm, withDensity_apply _ hE,
      withDensity_apply _ hE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hE fun x _ ↦ ?_
    rw [privateQuantileWeight, privateQuantileWeight,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    obtain ⟨h12, h21⟩ := bestFit_finset_card_sub_le mUB A B ℓ₀ huser arrayMean (· < x)
    let cA : ℝ := ((Finset.univ.filter fun i ↦ arrayMean (bestFitArrays A mUB i) < x).card : ℝ)
    let cB : ℝ := ((Finset.univ.filter fun i ↦ arrayMean (bestFitArrays B mUB i) < x).card : ℝ)
    have h12' : cA ≤ cB + 1 := by dsimp only [cA, cB]; exact_mod_cast h12
    have h21' : cB ≤ cA + 1 := by dsimp only [cA, cB]; exact_mod_cast h21
    have hdiff : |cA - cB| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hKeqR : (bestFitArrayCount B mUB : ℝ) = (bestFitArrayCount A mUB : ℝ) :=
      congrArg Nat.cast hKeq.symm
    let K : ℝ := (bestFitArrayCount A mUB : ℝ)
    have hcost : |cB - q * (bestFitArrayCount B mUB : ℝ)| -
        |cA - q * (bestFitArrayCount A mUB : ℝ)| ≤ 1 := by
      rw [hKeqR]
      have h1 : |cB - q * K| - |cA - q * K| ≤ |(cB - q * K) - (cA - q * K)| :=
        abs_sub_abs_le_abs_sub (cB - q * K) (cA - q * K)
      rw [show (cB - q * K) - (cA - q * K) = -(cA - cB) by ring, abs_neg] at h1
      exact h1.trans hdiff
    have hmul : ε₀ * (|cB - q * (bestFitArrayCount B mUB : ℝ)| -
        |cA - q * (bestFitArrayCount A mUB : ℝ)|) ≤ ε₀ * 1 :=
      mul_le_mul_of_nonneg_left hcost hε₀
    rw [mul_sub, mul_one] at hmul
    dsimp only [cA, cB] at hmul
    simp only [neg_mul]
    linarith
  have h_one : ∀ ⦃A B : UserDatabase m⦄, UserLevelNeighbors A B → ∀ E : Set ℝ, MeasurableSet E →
      (privateQuantileMeasure U mUB q ε₀ A).real E ≤
        Real.exp ε₀ * (privateQuantileMeasure U mUB q ε₀ B).real E := by
    intro A B hAB E hE
    have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB q hε₀ B
    obtain ⟨hZA0, hZAtop⟩ := privateQuantileUnnorm_univ_bounds hU mUB q hε₀ A
    obtain ⟨hZB0, hZBtop⟩ := privateQuantileUnnorm_univ_bounds hU mUB q hε₀ B
    let C := ENNReal.ofReal (Real.exp (ε₀ / 2))
    have hinv : (privateQuantileUnnorm U mUB q ε₀ A Set.univ)⁻¹ ≤
        C * (privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹ := calc
      (privateQuantileUnnorm U mUB q ε₀ A Set.univ)⁻¹
          = (privateQuantileUnnorm U mUB q ε₀ B Set.univ *
              (privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹) *
              (privateQuantileUnnorm U mUB q ε₀ A Set.univ)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hZB0.ne' hZBtop.ne, one_mul]
      _ ≤ (C * privateQuantileUnnorm U mUB q ε₀ A Set.univ) *
            (privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹ *
            (privateQuantileUnnorm U mUB q ε₀ A Set.univ)⁻¹ := by
          gcongr; exact h_unnorm hAB.symm Set.univ MeasurableSet.univ
      _ = C * (privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹ *
            (privateQuantileUnnorm U mUB q ε₀ A Set.univ *
              (privateQuantileUnnorm U mUB q ε₀ A Set.univ)⁻¹) := by ring
      _ = C * (privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hZA0.ne' hZAtop.ne, mul_one]
    have hmeas : privateQuantileMeasure U mUB q ε₀ A E ≤
        ENNReal.ofReal (Real.exp ε₀) * privateQuantileMeasure U mUB q ε₀ B E := calc
      privateQuantileMeasure U mUB q ε₀ A E
          = (privateQuantileUnnorm U mUB q ε₀ A Set.univ)⁻¹ *
              privateQuantileUnnorm U mUB q ε₀ A E := by simp [privateQuantileMeasure]
      _ ≤ (C * (privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹) *
            (C * privateQuantileUnnorm U mUB q ε₀ B E) := mul_le_mul' hinv (h_unnorm hAB E hE)
      _ = (C * C) * ((privateQuantileUnnorm U mUB q ε₀ B Set.univ)⁻¹ *
            privateQuantileUnnorm U mUB q ε₀ B E) := by ring
      _ = ENNReal.ofReal (Real.exp ε₀) * privateQuantileMeasure U mUB q ε₀ B E := by
        simp only [C, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_halves,
          privateQuantileMeasure, smul_apply, smul_eq_mul]
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε₀)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)) hmeas
  rw [isApproxIndistinguishable_iff_forall]; intro E hE
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨h_one hnbr E hE, h_one hnbr.symm E hE⟩

private lemma measurable_quantileKernel {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (ε : ℝ)
    (D : UserDatabase m) :
    Measurable fun p : ℝ × ℝ ↦
      TauCeti.Probability.laplaceMeasure (quantileQuery mUB (min p.1 p.2) (max p.1 p.2) D)
        (2 * ((max p.1 p.2 - min p.1 p.2) / (bestFitCount m mUB : ℝ)) / ε) := by
  have hq : Measurable fun p : ℝ × ℝ ↦ quantileQuery mUB (min p.1 p.2) (max p.1 p.2) D := by
    simp only [quantileQuery, levyQuery]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_intervalProj.comp
      (((measurable_fst.min measurable_snd).prodMk
        (measurable_fst.max measurable_snd)).prodMk measurable_const)).div_const _
  have hs : Measurable fun p : ℝ × ℝ ↦
      2 * ((max p.1 p.2 - min p.1 p.2) / (bestFitCount m mUB : ℝ)) / ε :=
    ((((measurable_fst.max measurable_snd).sub
      (measurable_fst.min measurable_snd)).div_const _).const_mul 2).div_const ε
  exact TauCeti.Probability.measurable_laplaceMeasure.comp (hq.prodMk hs)

/-- Composed `Quantile` mechanism drawing lower/upper quantiles via `privateQuantileMeasure`
with budget `ε / 4` each (`ε / 2` total), ordering `[min a' b', max a' b']`, and adding Laplace
noise calibrated to `(max a' b' - min a' b') / Kbar` with budget `ε / 2`. -/
noncomputable def quantileComposedMechanism {L : ℕ} {m : Fin L → ℕ}
    (U : ℝ) (mUB : ℕ) (qLow qHigh ε : ℝ) (D : UserDatabase m) : Measure ℝ :=
  ((privateQuantileMeasure U mUB qLow (ε / 4) D).prod
    (privateQuantileMeasure U mUB qHigh (ε / 4) D)).bind fun p ↦
      TauCeti.Probability.laplaceMeasure (quantileQuery mUB (min p.1 p.2) (max p.1 p.2) D)
        (2 * ((max p.1 p.2 - min p.1 p.2) / (bestFitCount m mUB : ℝ)) / ε)

private lemma ae_quantileProd_lt {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U) (mUB : ℕ)
    (qLow qHigh : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (D : UserDatabase m) :
    ∀ᵐ p ∂((privateQuantileMeasure U mUB qLow (ε / 4) D).prod
      (privateQuantileMeasure U mUB qHigh (ε / 4) D)), min p.1 p.2 < max p.1 p.2 := by
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qLow (ε₀ := ε / 4) (by linarith) D
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qHigh (ε₀ := ε / 4) (by linarith) D
  have hpre (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  have hdiag : ((privateQuantileMeasure U mUB qLow (ε / 4) D).prod
      (privateQuantileMeasure U mUB qHigh (ε / 4) D)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp_rw [hpre, privateQuantileMeasure_singleton_eq_zero, lintegral_zero]
  have hae_ne : ∀ᵐ p ∂((privateQuantileMeasure U mUB qLow (ε / 4) D).prod
      (privateQuantileMeasure U mUB qHigh (ε / 4) D)), p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa [not_ne_iff] using hdiag)
  filter_upwards [hae_ne] with p hp
  rcases lt_or_gt_of_ne hp with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using h
  · simpa [min_eq_right h.le, max_eq_left h.le] using h

/-- Under positive parameters, `quantileComposedMechanism` outputs a probability measure. -/
lemma isProbabilityMeasure_quantileComposedMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (qLow qHigh : ℝ) (D : UserDatabase m) :
    IsProbabilityMeasure (quantileComposedMechanism U mUB qLow qHigh ε D) := by
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qLow (ε₀ := ε / 4) (by linarith) D
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qHigh (ε₀ := ε / 4) (by linarith) D
  have hK_pos : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  refine isProbabilityMeasure_bind (measurable_quantileKernel mUB ε D).aemeasurable ?_
  filter_upwards [ae_quantileProd_lt hU mUB qLow qHigh hε.le D] with p hp
  exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
    (div_pos (mul_pos two_pos (div_pos (sub_pos.mpr hp) hK_pos)) hε) _

/-- User-level `ε`-DP of `quantileComposedMechanism` via sequential and parallel composition
(`ε / 4 + ε / 4 + ε / 2 = ε`). -/
theorem isUserLevelDP_quantileComposedMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (qLow qHigh : ℝ) :
    UserLevelDP U (quantileComposedMechanism (m := m) U mUB qLow qHigh ε) ε := by
  intro D₁ D₂ h1 h2 hnbr
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qLow (ε₀ := ε / 4) (by linarith) D₁
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qHigh (ε₀ := ε / 4) (by linarith) D₁
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qLow (ε₀ := ε / 4) (by linarith) D₂
  have _ := isProbabilityMeasure_privateQuantileMeasure hU mUB qHigh (ε₀ := ε / 4) (by linarith) D₂
  have hK_pos : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  have hae := ae_quantileProd_lt hU mUB qLow qHigh hε.le D₁
  have hprod := (isUserLevelDP_privateQuantileMeasure hU mUB qLow (ε₀ := ε / 4)
      (by linarith) h1 h2 hnbr).prod
    (isUserLevelDP_privateQuantileMeasure hU mUB qHigh (ε₀ := ε / 4) (by linarith) h1 h2 hnbr)
  rw [show ε / 4 + ε / 4 = ε / 2 by ring] at hprod
  simpa [quantileComposedMechanism, add_halves] using isApproxIndistinguishable_laplace_bind hε
    (by simpa [add_halves] using hprod)
    (fun p D ↦ quantileQuery mUB (min p.1 p.2) (max p.1 p.2) D)
    (fun p ↦ (max p.1 p.2 - min p.1 p.2) / (bestFitCount m mUB : ℝ)) D₁ D₂
    (measurable_quantileKernel mUB ε D₁) (measurable_quantileKernel mUB ε D₂)
    (hae.mono fun p hp ↦ div_pos (sub_pos.mpr hp) hK_pos)
    (hae.mono fun p hp ↦ by
      rw [quantileQuery_eq_levyQuery, quantileQuery_eq_levyQuery]
      exact abs_levyQuery_sub_le hL hm hU.le hmUB hp.le h1 h2 hnbr)

/-- `FixedQuantile` mechanism privately estimating the `(1 / 10, 9 / 10)` interquantile interval. -/
noncomputable def fixedQuantileMechanism {L : ℕ} {m : Fin L → ℕ}
    (U : ℝ) (mUB : ℕ) (ε : ℝ) (D : UserDatabase m) : Measure ℝ :=
  quantileComposedMechanism U mUB (1 / 10) (9 / 10) ε D

lemma isProbabilityMeasure_fixedQuantileMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (D : UserDatabase m) : IsProbabilityMeasure (fixedQuantileMechanism U mUB ε D) :=
  isProbabilityMeasure_quantileComposedMechanism hL hm hU hε hmUB (1 / 10) (9 / 10) D

/-- User-level `ε`-DP of `fixedQuantileMechanism`. -/
theorem isUserLevelDP_fixedQuantileMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB) :
    UserLevelDP U (fixedQuantileMechanism (m := m) U mUB ε) ε :=
  isUserLevelDP_quantileComposedMechanism hL hm hU hε hmUB (1 / 10) (9 / 10)

/-- Symmetric quantile level `⌈2 / ε⌉₊ / Kbar` used by `OptimizedQuantile`. -/
noncomputable def optimizedQuantileLevel {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) (ε : ℝ) : ℝ :=
  (Nat.ceil (2 / ε) : ℝ) / (bestFitCount m mUB : ℝ)

/-- `OptimizedQuantile` mechanism privately estimating the `(q, 1 - q)` interquantile interval
with `q = ⌈2 / ε⌉₊ / Kbar`. -/
noncomputable def optimizedQuantileMechanism {L : ℕ} {m : Fin L → ℕ}
    (U : ℝ) (mUB : ℕ) (ε : ℝ) (D : UserDatabase m) : Measure ℝ :=
  let q := optimizedQuantileLevel m mUB ε
  quantileComposedMechanism U mUB q (1 - q) ε D

lemma isProbabilityMeasure_optimizedQuantileMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (D : UserDatabase m) : IsProbabilityMeasure (optimizedQuantileMechanism U mUB ε D) :=
  isProbabilityMeasure_quantileComposedMechanism hL hm hU hε hmUB _ _ D

/-- User-level `ε`-DP of `optimizedQuantileMechanism`. -/
theorem isUserLevelDP_optimizedQuantileMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB) :
    UserLevelDP U (optimizedQuantileMechanism (m := m) U mUB ε) ε :=
  isUserLevelDP_quantileComposedMechanism hL hm hU hε hmUB _ _

/-- Counterexample witnessing `⌊2 / ε⌋₊ ≠ ⌈2 / ε⌉₊` for `ε = 4 / 5` (`0.8`). -/
theorem nat_floor_two_div_ne_ceil :
    Nat.floor (2 / (4 / 5 : ℝ)) ≠ Nat.ceil (2 / (4 / 5 : ℝ)) := by
  rw [show (2 : ℝ) / (4 / 5) = 5 / 2 by norm_num]
  have hf : Nat.floor (5 / 2 : ℝ) = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hc : Nat.ceil (5 / 2 : ℝ) = 3 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  omega

/-- Exact identity motivating Eq. `(9)` (`\label{eq:uboptim}`, `alg.tex:257-261`):
under full arrays `\overline{K} = (∑ min(m_ℓ, mUB)) / mUB`, the heuristic concentration numerator
satisfies `(3 * levyRadius U Kbar mUB γ) / Kbar = 3 * U * √(log (2 * Kbar / γ) / 2) /
levyObj m mUB`, so minimizing over `mUB` (with slowly varying log numerator fixed) corresponds to
maximizing `levyObj m mUB = (∑ min(m_ℓ, mUB)) / √mUB`. -/
theorem three_mul_levyRadius_div_kbar_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (U γ : ℝ) {mUB : ℕ} (hmUB : 0 < mUB) :
    let KbarReal : ℝ := (clippedSampleSum m mUB : ℝ) / (mUB : ℝ)
    3 * (U * √(Real.log (2 * KbarReal / γ) / (2 * (mUB : ℝ)))) / KbarReal =
      3 * U * √(Real.log (2 * KbarReal / γ) / 2) / levyObj m mUB := by
  intro KbarReal
  have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
  have hsum_pos : (0 : ℝ) < clippedSampleSum m mUB := by
    exact_mod_cast Finset.sum_pos (fun ℓ _ ↦ lt_min (hm ℓ) hmUB) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hsq_pos : 0 < √(mUB : ℝ) := Real.sqrt_pos.mpr hmUB_pos
  have hdiv : Real.log (2 * KbarReal / γ) / (2 * (mUB : ℝ)) =
      (Real.log (2 * KbarReal / γ) / 2) / (mUB : ℝ) := by ring
  rw [hdiv, Real.sqrt_div' _ hmUB_pos.le, levyObj_def]
  have hmUB_sq : √(mUB : ℝ) ^ 2 = (mUB : ℝ) := Real.sq_sqrt hmUB_pos.le
  dsimp only [KbarReal]
  field_simp [hsum_pos.ne', hmUB_pos.ne', hsq_pos.ne']
  rw [hmUB_sq]
  ring

/-- Ordering property of `optimizedQuantileLevel` (`alg.tex:284`): whenever
`2 * ⌈2 / ε⌉₊ ≤ bestFitCount m mUB` (so lower and upper quantile ranks do not cross),
`0 < optimizedQuantileLevel m mUB ε ≤ 1 / 2` and hence
`optimizedQuantileLevel m mUB ε ≤ 1 - optimizedQuantileLevel m mUB`. -/
theorem optimizedQuantileLevel_pos_and_le_one_sub {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {mUB : ℕ} (hmUB : 0 < mUB) {ε : ℝ} (hε : 0 < ε)
    (hsep : 2 * Nat.ceil (2 / ε) ≤ bestFitCount m mUB) :
    let q := optimizedQuantileLevel m mUB ε
    0 < q ∧ q ≤ 1 / 2 ∧ q ≤ 1 - q := by
  intro q
  have hK_pos : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  have hceil_pos : (0 : ℝ) < Nat.ceil (2 / ε) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hq_pos : 0 < q := div_pos hceil_pos hK_pos
  have hq_half : q ≤ 1 / 2 := by
    dsimp only [q, optimizedQuantileLevel]
    rw [div_le_div_iff₀ hK_pos two_pos, one_mul]
    exact_mod_cast (by omega : Nat.ceil (2 / ε) * 2 ≤ bestFitCount m mUB)
  exact ⟨hq_pos, hq_half, by linarith⟩

end QuantileAlgorithm

end Papers.arxiv_2401_15906
