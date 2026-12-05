module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Bousquet
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.WarrenVC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2402_08288.Spectral
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# VC Relative Deviation, Warren's Lemma, and Median-of-Means Estimation on `E`

Formalization of Section 5.2 of Pedro Abdalla and Shahar Mendelson, *Covariance estimation with
direction dependence accuracy* (`arXiv:2402.08288`):

* Theorem `thm:mendelson_VC` (`mendelson_vc_relative_deviation`): relative-deviation VC
  inequality proved via dyadic variance peeling, symmetrization, Massart's finite-class lemma on
  Sauer–Shelah traces, and Bousquet's empirical concentration inequality.
* Lemma `lem:Warrenslemma` (`warren_vc_dim_polynomials`, `warren_vc_dim_quadratic`): VC
  dimension bounds for real polynomial threshold classes via Warren's sign-pattern theorem.
* Proposition `prop:estimation_E_Eperp` Part (2) (`momVarianceEst`, `estL2Norm`,
  `estimation_on_E_blocks`, `estimation_on_E`): uniform relative variance estimation on an
  `r`-dimensional subspace `E` via the Median-of-Means estimator.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2402_08288

/-! ### 1. Mendelson's VC Relative Deviation Theorem (`thm:mendelson_VC`) -/

section MendelsonVC

variable {α : Type*} [MeasurableSpace α]

/-- Elementary algebraic solver for `e^2 ≤ 8 L (a + e)` (`L, a ≥ 0`): `e ≤ 8 L + √(8 L a)`. -/
private lemma le_of_sq_le_eight_mul {e L a : ℝ} (_he : 0 ≤ e) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (h : e ^ 2 ≤ 8 * L * (a + e)) : e ≤ 8 * L + √(8 * L * a) := by
  have hsq : (e - 4 * L) ^ 2 ≤ (4 * L + √(8 * L * a)) ^ 2 := by
    have h8 : 0 ≤ 8 * L * a := by positivity
    have hsq_eq : (4 * L + √(8 * L * a)) ^ 2 = 16 * L ^ 2 + 8 * L * √(8 * L * a) + 8 * L * a := by
      nlinarith [Real.sq_sqrt h8]
    nlinarith [mul_nonneg hL (Real.sqrt_nonneg (8 * L * a))]
  have habs : |e - 4 * L| ≤ 4 * L + √(8 * L * a) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * L + √(8 * L * a))]
    exact Real.sqrt_le_sqrt hsq
  linarith [(abs_le.mp habs).2]

/-- Pullback integral along any measure-preserving map `f` for a measurable integrand `g`. -/
private lemma integral_comp_measurePreserving {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure β} {ν : Measure γ} {f : β → γ} (hf : MeasurePreserving f μ ν)
    {g : γ → ℝ} (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map (μ := μ) hf.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hf.map_eq] at h; exact h.symm

omit [MeasurableSpace α] in
/-- Massart + Sauer–Shelah pointwise Rademacher complexity bound on a nonempty VC subclass `𝒟`
in terms of its empirical maximum `M x = ⨆ C : 𝒟, ∑ i, 1_C(x i)`. -/
private lemma mul_empiricalRademacher_indicatorClass_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {𝒟 : Set (Set α)} (h𝒟 : 𝒟.Nonempty) (hvc : HasVCDimLe 𝒟 s) (x : Fin n → α) :
    (n : ℝ) * empiricalRademacherComplexity (indicatorClass 𝒟) x ≤
      √(⨆ C : 𝒟, ∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)) *
        √(2 * ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nonempty 𝒟 := h𝒟.to_subtype
  let vecOf : Finset (Fin n) → (Fin n → ℝ) := fun t i ↦ if i ∈ t then 1 else 0
  have hinj : Function.Injective vecOf := fun t₁ t₂ h ↦ by
    ext i
    have hi := congrFun h i
    by_cases h1 : i ∈ t₁ <;> by_cases h2 : i ∈ t₂ <;> simp_all [vecOf]
  let A : Finset (Fin n → ℝ) := (tupleTrace 𝒟 x).map ⟨vecOf, hinj⟩
  have hA : A.Nonempty := (tupleTrace_nonempty_iff.mpr h𝒟).map
  have hA_eq : (fun f : α → ℝ ↦ fun i : Fin n ↦ f (x i)) '' indicatorClass 𝒟 =
      (A : Set (Fin n → ℝ)) := by
    ext v
    simp only [Set.mem_image, mem_indicatorClass_iff, Finset.mem_coe, A, Finset.mem_map,
      mem_tupleTrace_iff, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ x i ∈ C), ⟨C, hC, fun i ↦ by simp⟩, ?_⟩
      ext i; by_cases hi : x i ∈ C <;> simp [vecOf, hi]
    · rintro ⟨t, ⟨C, hC, hCt⟩, rfl⟩
      refine ⟨C.indicator (1 : α → ℝ), ⟨C, hC, rfl⟩, ?_⟩
      ext i; by_cases hi : i ∈ t
      · simp [vecOf, hi, (hCt i).mp hi]
      · simp [vecOf, hi, mt (hCt i).mpr hi]
  set M : ℝ := ⨆ C : 𝒟, ∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)
  have hM_bdd : BddAbove (range fun C : 𝒟 ↦ ∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨C, rfl⟩
    calc ∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          by_cases h : x i ∈ C.1 <;> simp [h]
      _ = n := by simp
  have hM_nn : 0 ≤ M := by
    obtain ⟨C₀, hC₀⟩ := h𝒟
    have h0 : 0 ≤ ∑ i : Fin n, C₀.indicator (1 : α → ℝ) (x i) :=
      Finset.sum_nonneg fun i _ ↦ by by_cases h : x i ∈ C₀ <;> simp [h]
    exact h0.trans (le_ciSup hM_bdd ⟨C₀, hC₀⟩)
  have hrad_eq : (n : ℝ) * empiricalRademacherComplexity (indicatorClass 𝒟) x =
      𝔼 ε : Fin n → ℤˣ, A.sup' hA (fun a ↦ ∑ i, ((ε i : ℤ) : ℝ) * a i) := by
    rw [empiricalRademacherComplexity_eq_rademacherComplexity, hA_eq,
      rademacherComplexity_coe_finset A hA, Finset.mul_expect]
    refine Finset.expect_congr (by ext; simp) fun ε _ ↦ ?_
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [Fintype.card_fin]
    have hmul : (n : ℝ) * A.sup' hA (fun v ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i) =
        A.sup' hA (fun v ↦ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i)) := by
      refine le_antisymm ?_ (Finset.sup'_le hA _ fun v hv ↦
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun w ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * w i) hv) hn_r.le)
      obtain ⟨v₀, hv₀, heq⟩ := Finset.exists_mem_eq_sup' hA
        (fun v ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i)
      rw [heq]
      exact Finset.le_sup' (fun v ↦ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i)) hv₀
    rw [hmul]
    refine Finset.sup'_congr hA rfl fun v _ ↦ by rw [mul_inv_cancel_left₀ hn_r.ne']
  have hmass := expect_sup'_sum_rademacher_le hA (R := √M) (Real.sqrt_nonneg M) fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨C, hC, hCt⟩ := mem_tupleTrace_iff.mp ht
    refine Real.sqrt_le_sqrt ?_
    dsimp only [Function.Embedding.coeFn_mk]
    have hsum : ∑ i : Fin n, (vecOf t i) ^ 2 = ∑ i : Fin n, C.indicator (1 : α → ℝ) (x i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ t
        · simp [vecOf, hi, (hCt i).mp hi]
        · simp [vecOf, hi, mt (hCt i).mpr hi]
    rw [hsum]; exact le_ciSup hM_bdd ⟨C, hC⟩
  have hcard : (A.card : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
    rw [Finset.card_map]
    exact (Nat.cast_le.mpr (hvc.card_tupleTrace_fin_le_sum_choose n x)).trans
      (by simpa [Nat.cast_sum] using sum_choose_le_exp_mul_div_pow hs hsn)
  have hlog : Real.log (A.card : ℝ) ≤ (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) :=
    (Real.log_le_log (Nat.cast_pos.mpr hA.card_pos) hcard).trans_eq (Real.log_pow _ _)
  rw [hrad_eq]
  exact hmass.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog zero_le_two)) (Real.sqrt_nonneg M))

/-- On a variance shell `𝒟 ⊆ 𝒞` (`∀ C ∈ 𝒟, P.real C ≤ p`), the expected empirical supremum
satisfies `E_𝒟 ≤ 8 L + √(8 L n p)` where `L = s log(e n / s)`. -/
private lemma integral_iSup_centered_indicator_le (P : Measure α) [IsProbabilityMeasure P]
    {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {𝒟 : Set (Set α)} (h𝒟 : 𝒟.Nonempty)
    (hcount : 𝒟.Countable) (hmeas : ∀ C ∈ 𝒟, MeasurableSet C) (hvc : HasVCDimLe 𝒟 s)
    {p : ℝ} (hp : 0 ≤ p) (hP : ∀ C ∈ 𝒟, P.real C ≤ p) :
    let μ := Measure.pi (fun _ : Fin n ↦ P)
    let L := (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))
    let Z : (Fin n → α) → ℝ := fun x ↦
      ⨆ C : 𝒟, ∑ i : Fin n, (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1)
    ∫ x, Z x ∂μ ≤ 8 * L + √(8 * L * (n : ℝ) * p) := by
  intro μ L Z
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nonempty 𝒟 := h𝒟.to_subtype
  have : Countable 𝒟 := hcount.to_subtype
  have hL_nn : 0 ≤ L := by
    have hge : (1 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hs_pos, one_mul]
      have hsn_r : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
      nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    exact mul_nonneg (Nat.cast_nonneg s) (Real.log_nonneg hge)
  let M : (Fin n → α) → ℝ := fun x ↦ ⨆ C : 𝒟, ∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)
  have hM_bdd : ∀ x : Fin n → α,
      BddAbove (range fun C : 𝒟 ↦ ∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)) := fun x ↦ ⟨n, by
    rintro _ ⟨C, rfl⟩
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
      by_cases h : x i ∈ C.1 <;> simp [h]).trans_eq (by simp)⟩
  have hM_nn : ∀ x, 0 ≤ M x := fun x ↦ by
    obtain ⟨C₀, hC₀⟩ := h𝒟
    exact (Finset.sum_nonneg fun i _ ↦ by by_cases h : x i ∈ C₀ <;> simp [h]).trans
      (le_ciSup (hM_bdd x) ⟨C₀, hC₀⟩)
  have hM_le_n : ∀ x, M x ≤ n := fun x ↦ ciSup_le fun C ↦
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
      by_cases h : x i ∈ C.1 <;> simp [h]).trans_eq (by simp)
  have hM_meas : Measurable M := Measurable.iSup fun C ↦ Finset.measurable_sum _ fun i _ ↦
    (measurable_one.indicator (hmeas C.1 C.2)).comp (measurable_pi_apply i)
  have hM_int : Integrable M μ := Integrable.of_bound hM_meas.aestronglyMeasurable n
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hM_nn x)]; exact hM_le_n x)
  have hZ_eq : ∀ x, Z x = (n : ℝ) * empiricalSupExcess P (indicatorClass 𝒟) x := fun x ↦ by
    rw [empiricalSupExcess_def]
    have himg : ((fun f : α → ℝ ↦ empiricalExpectation x f - ∫ a, f a ∂P) '' indicatorClass 𝒟) =
        range (fun C : 𝒟 ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1)) := by
      ext y; simp only [Set.mem_image, mem_indicatorClass_iff, Set.mem_range, Subtype.exists]
      have heq : ∀ C ∈ 𝒟, empiricalExpectation x (C.indicator (1 : α → ℝ)) -
          ∫ a, C.indicator (1 : α → ℝ) a ∂P =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (C.indicator (1 : α → ℝ) (x i) - P.real C) := fun C hC ↦ by
        rw [empiricalExpectation_def, Fintype.card_fin, integral_indicator_one (hmeas C hC),
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_r.ne']
      exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hy⟩ ↦ ⟨C, hC, by rw [← hy, heq C hC]⟩,
        fun ⟨C, hC, hy⟩ ↦ ⟨C.indicator 1, ⟨C, hC, rfl⟩, by rw [← hy, heq C hC]⟩⟩
    rw [himg, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hn_r.le]
    have hsmul : (n : ℝ) • range (fun C : 𝒟 ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1)) =
        range (fun C : 𝒟 ↦ ∑ i : Fin n, (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1)) := by
      ext y; simp only [Set.mem_smul_set, Set.mem_range, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨C, rfl⟩, hy⟩ ↦ ⟨C, by rw [← hy, mul_inv_cancel_left₀ hn_r.ne']⟩,
        fun ⟨C, hy⟩ ↦ ⟨_, ⟨C, rfl⟩, by rw [mul_inv_cancel_left₀ hn_r.ne', hy]⟩⟩
    rw [hsmul]; rfl
  have hZ_bdd : ∀ x : Fin n → α, BddAbove (range fun C : 𝒟 ↦
      ∑ i : Fin n, (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1)) := fun x ↦ ⟨n, by
    rintro _ ⟨C, rfl⟩
    calc ∑ i : Fin n, (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : C.1.indicator (1 : α → ℝ) (x i) ≤ 1 := by
            by_cases h : x i ∈ C.1 <;> simp [h]
          linarith [measureReal_nonneg (μ := P) (s := C.1)]
      _ = n := by simp⟩
  have hZ_int : Integrable Z μ := by
    have h := (integrable_empiricalSupExcess_of_bdd (κ := Fin n) P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).const_mul (n : ℝ)
    exact h.congr (ae_of_all _ fun x ↦ (hZ_eq x).symm)
  have hZ_nn : 0 ≤ ∫ x, Z x ∂μ := by
    have hX : ∀ i : Fin n, Measurable (fun x : Fin n → α ↦ x i) := measurable_pi_apply
    have hf : ∀ C : 𝒟, Measurable (fun a : α ↦ C.1.indicator (1 : α → ℝ) a - P.real C.1) :=
      fun C ↦ (measurable_one.indicator (hmeas C.1 C.2)).sub measurable_const
    have hbd : ∀ C : 𝒟, ∀ a : α, |C.1.indicator (1 : α → ℝ) a - P.real C.1| ≤ 1 := fun C a ↦ by
      have h1 : 0 ≤ C.1.indicator (1 : α → ℝ) a ∧ C.1.indicator (1 : α → ℝ) a ≤ 1 := by
        by_cases h : a ∈ C.1 <;> simp [h]
      have h2 : 0 ≤ P.real C.1 ∧ P.real C.1 ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : ∀ C : 𝒟, ∀ i : Fin n,
        ∫ x, (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1) ∂μ = 0 := fun C i ↦ by
      rw [integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) i) (hf C),
        integral_sub (f := C.1.indicator (1 : α → ℝ)) (g := fun _ ↦ P.real C.1)
          ((integrable_const (1 : ℝ)).indicator (hmeas C.1 C.2)) (integrable_const _),
        integral_indicator_one (hmeas C.1 C.2), integral_const, probReal_univ, one_smul, sub_self]
    exact (integral_iSup_sum_nonneg_and_var_nonneg (μ := μ) hX hf hbd hm).1
  have hM_le_npZ : ∀ x, M x ≤ (n : ℝ) * p + Z x := fun x ↦ ciSup_le fun C ↦ by
    have hC := le_ciSup (hZ_bdd x) C
    have hP_C : P.real C.1 ≤ p := hP C.1 C.2
    have hsum : ∑ i : Fin n, (C.1.indicator (1 : α → ℝ) (x i) - P.real C.1) =
        (∑ i : Fin n, C.1.indicator (1 : α → ℝ) (x i)) - (n : ℝ) * P.real C.1 := by
      simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at hC; nlinarith [hn_r]
  have hEM_le : ∫ x, M x ∂μ ≤ (n : ℝ) * p + ∫ x, Z x ∂μ :=
    (integral_mono hM_int ((integrable_const _).add hZ_int) hM_le_npZ).trans_eq (by
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hZ_int, integral_const, probReal_univ, one_smul])
  have hsym : ∫ x, Z x ∂μ ≤
      2 * ∫ x, ((n : ℝ) * empiricalRademacherComplexity (indicatorClass 𝒟) x) ∂μ := by
    have h1 := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
    rw [populationRademacherComplexity_def] at h1
    have h2 : ∫ x, Z x ∂μ = (n : ℝ) * ∫ x, empiricalSupExcess P (indicatorClass 𝒟) x ∂μ := by
      simp_rw [hZ_eq, integral_const_mul]
    rw [h2, integral_const_mul]; nlinarith
  have hrad_int : Integrable (fun x ↦ (n : ℝ) * empiricalRademacherComplexity (indicatorClass 𝒟) x)
      μ :=
    (integrable_empiricalRademacherComplexity_of_bdd (κ := Fin n) P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).const_mul (n : ℝ)
  have hsqrtM_int : Integrable (fun x ↦ √(M x)) μ :=
    Integrable.of_bound hM_meas.sqrt.aestronglyMeasurable √(n : ℝ) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hM_le_n x))
  have hrad_le : ∫ x, ((n : ℝ) * empiricalRademacherComplexity (indicatorClass 𝒟) x) ∂μ ≤
      √(2 * L) * ∫ x, √(M x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hrad_int (hsqrtM_int.const_mul _) fun x ↦ ?_
    rw [mul_comm (√(2 * L)) (√(M x))]
    exact mul_empiricalRademacher_indicatorClass_le hs hsn h𝒟 hvc x
  have hjensen : (∫ x, √(M x) ∂μ) ^ 2 ≤ ∫ x, M x ∂μ := by
    have hcs : ∀ c : ℝ, 0 ≤ ∫ x, (√(M x) - c) ^ 2 ∂μ := fun c ↦
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ c : ℝ, ∫ x, (√(M x) - c) ^ 2 ∂μ =
        (∫ x, M x ∂μ) - 2 * c * (∫ x, √(M x) ∂μ) + c ^ 2 := fun c ↦ by
      have hfun : (fun x ↦ (√(M x) - c) ^ 2) = fun x ↦ (M x - 2 * c * √(M x)) + c ^ 2 := by
        ext x; nlinarith [Real.sq_sqrt (hM_nn x)]
      rw [hfun,
        integral_add (f := fun x ↦ M x - 2 * c * √(M x)) (g := fun _ ↦ c ^ 2)
          (hM_int.sub (hsqrtM_int.const_mul _)) (integrable_const _),
        integral_sub hM_int (hsqrtM_int.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    have h0 := hcs (∫ x, √(M x) ∂μ); rw [hexp] at h0; linarith
  have hEZ_sq : (∫ x, Z x ∂μ) ^ 2 ≤ 8 * L * ((n : ℝ) * p + ∫ x, Z x ∂μ) := by
    have hEZ_le : ∫ x, Z x ∂μ ≤ 2 * √(2 * L) * ∫ x, √(M x) ∂μ := by linarith
    have hsq1 : (∫ x, Z x ∂μ) ^ 2 ≤ (2 * √(2 * L) * ∫ x, √(M x) ∂μ) ^ 2 :=
      pow_le_pow_left₀ hZ_nn hEZ_le 2
    have hsq2 : (2 * √(2 * L) * ∫ x, √(M x) ∂μ) ^ 2 = 8 * L * (∫ x, √(M x) ∂μ) ^ 2 := by
      have h2L : 0 ≤ 2 * L := by positivity
      calc (2 * √(2 * L) * ∫ x, √(M x) ∂μ) ^ 2
          = 4 * (√(2 * L)) ^ 2 * (∫ x, √(M x) ∂μ) ^ 2 := by ring
        _ = 4 * (2 * L) * (∫ x, √(M x) ∂μ) ^ 2 := by rw [Real.sq_sqrt h2L]
        _ = 8 * L * (∫ x, √(M x) ∂μ) ^ 2 := by ring
    rw [hsq2] at hsq1
    exact hsq1.trans (mul_le_mul_of_nonneg_left (hjensen.trans hEM_le) (by positivity))
  have hres := le_of_sq_le_eight_mul hZ_nn hL_nn (mul_nonneg hn_r.le hp) hEZ_sq
  simpa [mul_assoc] using hres

/-- Single-shell Bousquet tail bound: on a variance shell `𝒟 ⊆ 𝒞` with `∀ C ∈ 𝒟, P.real C ≤ p`,
if `2048 * L ≤ p * n` (where `L = s log(e n / s)`), then the probability that some `C ∈ 𝒟`
exceeds its mean by at least `(1/4) p n` is at most `exp (-(1/192) p n)`. -/
private lemma vc_shell_tail_le (P : Measure α) [IsProbabilityMeasure P]
    {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {𝒟 : Set (Set α)} (hcount : 𝒟.Countable)
    (hmeas : ∀ C ∈ 𝒟, MeasurableSet C) (hvc : HasVCDimLe 𝒟 s) {p : ℝ} (hp : 0 < p)
    (hP : ∀ C ∈ 𝒟, P.real C ≤ p)
    (hL_le : 2048 * ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) ≤ p * (n : ℝ)) :
    let μ := Measure.pi (fun _ : Fin n ↦ P)
    μ.real {x : Fin n → α | ∃ C ∈ 𝒟,
      (1 / 4 : ℝ) * p * (n : ℝ) < ∑ i : Fin n, (C.indicator (1 : α → ℝ) (x i) - P.real C)} ≤
      Real.exp (-(1 / 192 : ℝ) * p * (n : ℝ)) := by
  intro μ
  rcases 𝒟.eq_empty_or_nonempty with rfl | h𝒟
  · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      measureReal_empty]
    exact (Real.exp_pos _).le
  have : Nonempty 𝒟 := h𝒟.to_subtype
  have : Countable 𝒟 := hcount.to_subtype
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set L : ℝ := (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))
  have hL_nn : 0 ≤ L := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge : (1 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos, one_mul]
      have hsn_r : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
      nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    exact mul_nonneg (Nat.cast_nonneg s) (Real.log_nonneg hge)
  let f : 𝒟 → α → ℝ := fun C a ↦ C.1.indicator (1 : α → ℝ) a - P.real C.1
  let Z : (Fin n → α) → ℝ := fun x ↦ ⨆ C : 𝒟, ∑ i : Fin n, f C (x i)
  let σsq : ℝ := ⨆ C : 𝒟, ∑ i : Fin n, ∫ x, (f C (x i)) ^ 2 ∂μ
  have hX : ∀ i : Fin n, Measurable (fun x : Fin n → α ↦ x i) := measurable_pi_apply
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → α) ↦ x i) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hf_meas : ∀ C : 𝒟, Measurable (f C) := fun C ↦
    (measurable_one.indicator (hmeas C.1 C.2)).sub measurable_const
  have hf_bdd : ∀ C : 𝒟, ∀ a : α, |f C a| ≤ 1 := fun C a ↦ by
    have h1 : 0 ≤ C.1.indicator (1 : α → ℝ) a ∧ C.1.indicator (1 : α → ℝ) a ≤ 1 := by
      by_cases h : a ∈ C.1 <;> simp [h]
    have h2 : 0 ≤ P.real C.1 ∧ P.real C.1 ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmp_eval : ∀ i : Fin n, MeasurePreserving (Function.eval i) μ P :=
    fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hf_mean : ∀ C : 𝒟, ∀ i : Fin n, ∫ x, f C (x i) ∂μ = 0 := fun C i ↦ by
    rw [integral_comp_measurePreserving (hmp_eval i) (hf_meas C)]
    dsimp only [f]
    rw [integral_sub (f := C.1.indicator (1 : α → ℝ)) (g := fun _ ↦ P.real C.1)
      ((integrable_const (1 : ℝ)).indicator (hmeas C.1 C.2)) (integrable_const _),
      integral_indicator_one (hmeas C.1 C.2), integral_const, probReal_univ, one_smul, sub_self]
  have hE_le : ∫ x, Z x ∂μ ≤ (1 / 8 : ℝ) * p * (n : ℝ) := by
    have h1 := integral_iSup_centered_indicator_le P hs hsn h𝒟 hcount hmeas hvc hp.le hP
    have hsqrt : √(8 * L * (n : ℝ) * p) ≤ (1 / 16 : ℝ) * p * (n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h8L : 8 * L ≤ (1 / 256 : ℝ) * p * (n : ℝ) := by linarith
    dsimp only [Z, f, μ, L] at h1 ⊢; linarith
  have hE_nn : 0 ≤ ∫ x, Z x ∂μ :=
    (integral_iSup_sum_nonneg_and_var_nonneg (μ := μ) hX hf_meas hf_bdd hf_mean).1
  have hσ_le : σsq ≤ p * (n : ℝ) := by
    refine ciSup_le fun C ↦ ?_
    have hterm : ∀ i : Fin n, ∫ x, (f C (x i)) ^ 2 ∂μ ≤ p := fun i ↦ by
      rw [integral_comp_measurePreserving (hmp_eval i) ((hf_meas C).pow_const 2)]
      have hsq : ∀ a : α, (f C a) ^ 2 =
          (1 - 2 * P.real C.1) * C.1.indicator (1 : α → ℝ) a + (P.real C.1) ^ 2 := fun a ↦ by
        dsimp only [f]; by_cases ha : a ∈ C.1 <;> simp [ha]; ring
      simp_rw [hsq]
      rw [integral_add (f := fun a ↦ (1 - 2 * P.real C.1) * C.1.indicator (1 : α → ℝ) a)
          (g := fun _ ↦ (P.real C.1) ^ 2)
          (((integrable_const (1 : ℝ)).indicator (hmeas C.1 C.2)).const_mul _) (integrable_const _),
        integral_const_mul, integral_indicator_one (hmeas C.1 C.2),
        integral_const, probReal_univ, one_smul]
      nlinarith [hP C.1 C.2, measureReal_nonneg (μ := P) (s := C.1)]
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [mul_comm])
  have hσ_nn : 0 ≤ σsq :=
    (integral_iSup_sum_nonneg_and_var_nonneg (μ := μ) hX hf_meas hf_bdd hf_mean).2
  set t : ℝ := (1 / 8 : ℝ) * p * (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have hsub : {x : Fin n → α | ∃ C ∈ 𝒟, (1 / 4 : ℝ) * p * (n : ℝ) <
        ∑ i : Fin n, (C.indicator (1 : α → ℝ) (x i) - P.real C)} ⊆
      {x : Fin n → α | ∫ y, Z y ∂μ + t ≤ Z x} := by
    rintro x ⟨C, hC, hgt⟩
    have hbdd : BddAbove (range fun D : 𝒟 ↦ ∑ i : Fin n, f D (x i)) := ⟨n, by
      rintro _ ⟨D, rfl⟩
      exact (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hf_bdd D (x i))).trans_eq (by simp)⟩
    have hle : ∑ i : Fin n, f ⟨C, hC⟩ (x i) ≤ Z x := le_ciSup hbdd ⟨C, hC⟩
    change ∫ y, Z y ∂μ + t ≤ Z x
    dsimp only [f] at hle
    have hE' : ∫ y, Z y ∂μ ≤ (1 / 8 : ℝ) * p * (n : ℝ) := hE_le
    dsimp only [t]; linarith
  have hbous := measureReal_iSup_sum_ge_le_bousquet (μ := μ) hX hind hf_meas zero_le_one hf_bdd
    hf_mean ht_pos.le
  refine (measureReal_mono hsub).trans (hbous.trans (Real.exp_le_exp.mpr ?_))
  have hden_pos : 0 < 2 * (σsq + 2 * 1 * ∫ y, Z y ∂μ) + 2 / 3 * 1 * t := by positivity
  have hden_le : 2 * (σsq + 2 * 1 * ∫ y, Z y ∂μ) + 2 / 3 * 1 * t ≤ 3 * (p * (n : ℝ)) := by
    have hE' : ∫ y, Z y ∂μ ≤ (1 / 8 : ℝ) * p * (n : ℝ) := hE_le
    dsimp only [t]; linarith
  have hfrac : (1 / 192 : ℝ) * p * (n : ℝ) ≤
      t ^ 2 / (2 * (σsq + 2 * 1 * ∫ y, Z y ∂μ) + 2 / 3 * 1 * t) := by
    rw [le_div_iff₀ hden_pos]; dsimp only [t]; nlinarith [mul_pos hp hn_r]
  linarith

/-- **Mendelson's VC relative deviation theorem** (`exp(1) * n / s` logarithmic form, valid for all
`1 ≤ s ≤ n`): if `𝒞` is a countable measurable VC class with `HasVCDimLe 𝒞 s` and
`1024 * (s / n) * log (e * n / s) ≤ Δ ≤ 1 / 2`, then with probability at least
`1 - exp (-(1 / 192) * Δ * n)`, every `C ∈ 𝒞` satisfies `P_n(1_C) ≤ (3 / 2) * P(C) + 2 * Δ`. -/
theorem mendelson_vc_relative_deviation_of_exp_log (P : Measure α) [IsProbabilityMeasure P]
    {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (hvc : HasVCDimLe 𝒞 s) {Δ : ℝ}
    (hΔ_lo : 1024 * ((s : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ Δ)
    (hΔ_hi : Δ ≤ 1 / 2) :
    let μ := Measure.pi (fun _ : Fin n ↦ P)
    1 - Real.exp (-(1 / 192 : ℝ) * Δ * (n : ℝ)) ≤
      μ.real {x : Fin n → α | ∀ C ∈ 𝒞,
        empiricalExpectation x (C.indicator (1 : α → ℝ)) ≤ (3 / 2 : ℝ) * P.real C + 2 * Δ} := by
  intro μ
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
        refine Real.log_le_log (Real.exp_pos 1) ?_
        rw [le_div_iff₀ (by positivity)]
        have hsn_r : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
        nlinarith [Real.exp_pos 1]
  set L : ℝ := (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))
  have hL_ge1 : 1 ≤ L := by nlinarith
  have hΔn_ge : 1024 * L ≤ Δ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hΔ_lo hn_r.le
    have h1 : 1024 * ((s : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) * (n : ℝ) =
        1024 * L := by dsimp only [L]; field_simp [hn_r.ne']
    linarith
  have hΔ_pos : 0 < Δ := pos_of_mul_pos_left (by linarith : 0 < Δ * (n : ℝ)) hn_r.le
  -- Dyadic variance shells: shell 0 has `P(C) < 2 Δ`, shell `k + 1` has `[2^{k+1} Δ, 2^{k+2} Δ)`.
  let shell : ℕ → Set (Set α)
    | 0 => {C ∈ 𝒞 | P.real C < 2 * Δ}
    | k + 1 => {C ∈ 𝒞 | (2 : ℝ) ^ (k + 1) * Δ ≤ P.real C ∧ P.real C < (2 : ℝ) ^ (k + 2) * Δ}
  let bad : ℕ → Set (Fin n → α) := fun k ↦
    {x : Fin n → α | ∃ C ∈ shell k,
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) * Δ) * (n : ℝ) <
        ∑ i : Fin n, (C.indicator (1 : α → ℝ) (x i) - P.real C)}
  let good : Set (Fin n → α) :=
    {x : Fin n → α | ∀ C ∈ 𝒞,
      empiricalExpectation x (C.indicator (1 : α → ℝ)) ≤ (3 / 2 : ℝ) * P.real C + 2 * Δ}
  have hcompl_sub : goodᶜ ⊆ ⋃ k : ℕ, bad k := by
    intro x hx
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨C, hC, hgt⟩ := hx
    have hsum_gt : (1 / 2 : ℝ) * P.real C * (n : ℝ) + 2 * Δ * (n : ℝ) <
        ∑ i : Fin n, (C.indicator (1 : α → ℝ) (x i) - P.real C) := by
      rw [empiricalExpectation_def, Fintype.card_fin] at hgt
      have hmul := mul_lt_mul_of_pos_left hgt hn_r
      rw [mul_inv_cancel_left₀ hn_r.ne'] at hmul
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    by_cases h0 : P.real C < 2 * Δ
    · refine Set.mem_iUnion.mpr ⟨0, C, ⟨hC, h0⟩, ?_⟩
      rw [zero_add, pow_one]
      have hP_nn : 0 ≤ P.real C := measureReal_nonneg
      nlinarith
    · push Not at h0
      have hex : ∃ m : ℕ, P.real C < (2 : ℝ) ^ (m + 1) * Δ := by
        obtain ⟨m, hm⟩ := exists_nat_gt (P.real C / Δ)
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
          have : m < 2 ^ (m + 1) := lt_trans Nat.lt_two_pow_self
            (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))
          exact_mod_cast this
        have hlt : P.real C / Δ < (2 : ℝ) ^ (m + 1) := lt_trans hm h2m
        exact (div_lt_iff₀ hΔ_pos).mp hlt
      let k0 := Nat.find hex
      have hk0_spec : P.real C < (2 : ℝ) ^ (k0 + 1) * Δ := Nat.find_spec hex
      have hk0_pos : 1 ≤ k0 := by
        by_contra hlt
        have hk00 : k0 = 0 := by omega
        rw [hk00, zero_add, pow_one] at hk0_spec
        linarith
      obtain ⟨k, hk0_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k0 ≠ 0)
      have hmin : (2 : ℝ) ^ (k + 1) * Δ ≤ P.real C :=
        not_lt.mp (Nat.find_min hex (by omega : k < k0))
      have hk_spec : P.real C < (2 : ℝ) ^ (k + 2) * Δ := by
        simpa [hk0_eq] using hk0_spec
      refine Set.mem_iUnion.mpr ⟨k + 1, C, ⟨hC, hmin, hk_spec⟩, ?_⟩
      have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
      rw [hpow]
      nlinarith
  have hbad_le : ∀ k : ℕ,
      μ.real (bad k) ≤ Real.exp (-(1 / 96 : ℝ) * (2 : ℝ) ^ k * Δ * (n : ℝ)) := fun k ↦ by
    have hsub_C : shell k ⊆ 𝒞 := by cases k <;> exact fun _ h ↦ h.1
    have hp_pos : 0 < (2 : ℝ) ^ (k + 1) * Δ := by positivity
    have hP_shell : ∀ C ∈ shell k, P.real C ≤ (2 : ℝ) ^ (k + 1) * Δ := fun C hC ↦ by
      cases k with
      | zero => simpa using hC.2.le
      | succ k => exact hC.2.2.le
    have hL_shell : 2048 * L ≤ ((2 : ℝ) ^ (k + 1) * Δ) * (n : ℝ) := by
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      nlinarith
    have h := vc_shell_tail_le P hs hsn (hcount.mono hsub_C) (fun C hC ↦ hmeas C (hsub_C hC))
      (hvc.mono_left hsub_C) hp_pos hP_shell hL_shell
    refine h.trans_eq ?_
    congr 1; rw [pow_succ]; ring
  -- Geometric series upper bound: `∑_k exp(-(1/96) 2^k Δ n) ≤ exp(-(1/192) Δ n)`.
  set r : ℝ := Real.exp (-(1 / 96 : ℝ) * Δ * (n : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_half : r ≤ 1 / 2 := by
    have harg : -(1 / 96 : ℝ) * Δ * (n : ℝ) ≤ -Real.log 2 := by
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith
    calc r ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr harg
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le_half (by norm_num)
  have hterm_le : ∀ k : ℕ, Real.exp (-(1 / 96 : ℝ) * (2 : ℝ) ^ k * Δ * (n : ℝ)) ≤ r * r ^ k :=
    fun k ↦ by
      rw [← pow_succ', ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        have : k + 1 ≤ 2 ^ k := by
          induction k with
          | zero => norm_num
          | succ m ih =>
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            rw [pow_succ]; omega
        exact_mod_cast this
      nlinarith
  have hsum_le : ∑' k : ℕ, μ.real (bad k) ≤ Real.exp (-(1 / 192 : ℝ) * Δ * (n : ℝ)) := by
    have hsumm_r : Summable (fun k : ℕ ↦ r * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r
    have hsumm_bad : Summable (fun k : ℕ ↦ μ.real (bad k)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ (hbad_le k).trans (hterm_le k)) hsumm_r
    calc ∑' k : ℕ, μ.real (bad k)
        ≤ ∑' k : ℕ, r * r ^ k :=
          hsumm_bad.tsum_le_tsum (fun k ↦ (hbad_le k).trans (hterm_le k)) hsumm_r
      _ = r / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]
      _ ≤ 2 * r := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
      _ ≤ Real.exp (-(1 / 192 : ℝ) * Δ * (n : ℝ)) := by
          rw [show (2 : ℝ) * r = Real.exp (Real.log 2 + (-(1 / 96 : ℝ) * Δ * (n : ℝ))) by
            rw [Real.exp_add, Real.exp_log two_pos]]
          refine Real.exp_le_exp.mpr ?_
          have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
          linarith
  have hgood_meas : MeasurableSet good := by
    have heq : good = ⋂ C : 𝒞, {x : Fin n → α |
        empiricalExpectation x (C.1.indicator (1 : α → ℝ)) ≤ (3 / 2 : ℝ) * P.real C.1 + 2 * Δ} := by
      ext x; simp [good]
    have : Countable 𝒞 := hcount.to_subtype
    rw [heq]
    exact MeasurableSet.iInter fun C ↦ measurableSet_le
      (measurable_empiricalExpectation (measurable_one.indicator (hmeas C.1 C.2))) measurable_const
  have hunion : μ.real goodᶜ ≤ ∑' k : ℕ, μ.real (bad k) := by
    have h1 : μ goodᶜ ≤ ∑' k : ℕ, μ (bad k) :=
      (measure_mono hcompl_sub).trans (measure_iUnion_le bad)
    have hsumm_bad : Summable (fun k : ℕ ↦ μ.real (bad k)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ (hbad_le k).trans (hterm_le k))
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r)
    have h2 : (∑' k : ℕ, μ (bad k)).toReal = ∑' k : ℕ, μ.real (bad k) := by
      rw [ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ _)]
      rfl
    have htop : ∑' k : ℕ, μ (bad k) ≠ ⊤ := by
      have hfin : ∑' k : ℕ, ENNReal.ofReal (μ.real (bad k)) < ⊤ :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_bad).symm ▸
          ENNReal.ofReal_lt_top
      have heq : (fun k : ℕ ↦ μ (bad k)) = fun k ↦ ENNReal.ofReal (μ.real (bad k)) :=
        funext fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      rw [heq]
      exact hfin.ne
    rw [measureReal_def, ← h2]
    exact ENNReal.toReal_mono htop h1
  have hcompl_eq : μ.real good = 1 - μ.real goodᶜ := by
    rw [measureReal_compl hgood_meas, probReal_univ]; ring
  linarith [hunion.trans hsum_le]

/-- **Theorem `thm:mendelson_VC`** (`main.tex:963-970`): for absolute constants
`c₁ = 3072` and `c₂ = 1 / 192`, any countable measurable VC class `𝒞` with `HasVCDimLe 𝒞 s`,
`1 ≤ s`, `2 * s ≤ n`, and `3072 * (s / n) * log (n / s) ≤ Δ ≤ 1 / 2` satisfies
`P(∀ C ∈ 𝒞, P_n(1_C) ≤ (3/2) P(C) + 2 Δ) ≥ 1 - exp (-c₂ Δ n)`. -/
theorem mendelson_vc_relative_deviation (P : Measure α) [IsProbabilityMeasure P]
    {n s : ℕ} (hs : 1 ≤ s) (h2sn : 2 * s ≤ n) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (hvc : HasVCDimLe 𝒞 s) {Δ : ℝ}
    (hΔ_lo : 3072 * ((s : ℝ) / (n : ℝ)) * Real.log ((n : ℝ) / (s : ℝ)) ≤ Δ)
    (hΔ_hi : Δ ≤ 1 / 2) :
    let μ := Measure.pi (fun _ : Fin n ↦ P)
    1 - Real.exp (-(1 / 192 : ℝ) * Δ * (n : ℝ)) ≤
      μ.real {x : Fin n → α | ∀ C ∈ 𝒞,
        empiricalExpectation x (C.indicator (1 : α → ℝ)) ≤ (3 / 2 : ℝ) * P.real C + 2 * Δ} := by
  have hsn : s ≤ n := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (2 : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]; exact_mod_cast h2sn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) / (s : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log two_pos hratio)
  have hlog_exp : Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ 3 * Real.log ((n : ℝ) / (s : ℝ)) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_ne_zero 1) (div_pos hn_pos hs_pos).ne', Real.log_exp]
    linarith
  have hΔ_exp : 1024 * ((s : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ Δ := by
    have h1 : 1024 * ((s : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤
        3072 * ((s : ℝ) / (n : ℝ)) * Real.log ((n : ℝ) / (s : ℝ)) := by
      have hsn_nn : 0 ≤ (s : ℝ) / (n : ℝ) := by positivity
      nlinarith
    exact h1.trans hΔ_lo
  exact mendelson_vc_relative_deviation_of_exp_log P hs hsn hcount hmeas hvc hΔ_exp hΔ_hi

end MendelsonVC

/-! ### 2. Proposition `prop:estimation_E_Eperp` Part (2): Variance Estimation on `E` -/

section EstimationOnE

/-- Index of the `i`-th sample in block `j` among `n` disjoint blocks of size `m` (`n * m ≤ N`). -/
def varBlockIdx {N n m : ℕ} (hnm : n * m ≤ N) (j : Fin n) (i : Fin m) : Fin N :=
  ⟨j.1 * m + i.1, by
    have h1 : j.1 * m + i.1 < j.1 * m + m := Nat.add_lt_add_left i.2 _
    have h2 : j.1 * m + m = (j.1 + 1) * m := by ring
    have h3 : (j.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m j.2
    omega⟩

lemma varBlockIdx_val {N n m : ℕ} (hnm : n * m ≤ N) (j : Fin n) (i : Fin m) :
    (varBlockIdx hnm j i).1 = j.1 * m + i.1 := rfl

private lemma varBlockIdx_injective {N n m : ℕ} (hnm : n * m ≤ N) :
    Function.Injective (fun p : (_ : Fin n) × Fin m ↦ varBlockIdx hnm p.1 p.2) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have hval : m * j₁.1 + i₁.1 = m * j₂.1 + i₂.1 := by
    have := congrArg Fin.val h; dsimp only [varBlockIdx] at this; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i₁)
  have hj : j₁.1 = j₂.1 := by
    have hdiv := congrArg (· / m) hval
    rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt i₁.2, Nat.div_eq_of_lt i₂.2,
      add_zero, add_zero] at hdiv
    exact hdiv
  have hi : i₁.1 = i₂.1 := by rw [hj] at hval; omega
  exact Sigma.ext (Fin.ext hj) (heq_of_eq (Fin.ext hi))

/-- Median-of-means directional variance estimator `ν̂(u)` (`main.tex:972-975`) computed from `n`
disjoint blocks of size `m` (`n * m ≤ N`). -/
noncomputable def momVarianceEst {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  medianOfMeans (fun j : Fin n ↦ fun i : Fin m ↦ ⟪x (varBlockIdx hnm j i), u⟫ ^ 2)

lemma momVarianceEst_def {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    momVarianceEst hnm x u =
      medianOfMeans (fun j : Fin n ↦ fun i : Fin m ↦ ⟪x (varBlockIdx hnm j i), u⟫ ^ 2) := rfl

lemma momVarianceEst_nonneg {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ momVarianceEst hnm x u := by
  rw [momVarianceEst_def]
  cases m with
  | zero => rw [medianOfMeans_zero_right]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    exact le_medianOfMeans_of_forall_le fun _ _ ↦ sq_nonneg _

lemma momVarianceEst_smul {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    momVarianceEst hnm x (c • u) = c ^ 2 * momVarianceEst hnm x u := by
  rw [momVarianceEst_def, momVarianceEst_def]
  have heq : (fun (j : Fin n) (i : Fin m) ↦ ⟪x (varBlockIdx hnm j i), c • u⟫ ^ 2) =
      fun j i ↦ c ^ 2 * ⟪x (varBlockIdx hnm j i), u⟫ ^ 2 := by
    ext j i; rw [inner_smul_right, mul_pow]
  rw [heq]
  exact medianOfMeans_smul (sq_nonneg c) _

@[simp]
lemma momVarianceEst_zero {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    momVarianceEst hnm x 0 = 0 := by
  have := momVarianceEst_smul hnm x 0 0; simpa using this

/-- Data-dependent `L₂` seminorm proxy `σ̂(u) = √(momVarianceEst hnm x u)`. -/
noncomputable def estL2Norm {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (momVarianceEst hnm x u)

lemma estL2Norm_def {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    estL2Norm hnm x u = Real.sqrt (momVarianceEst hnm x u) := rfl

lemma estL2Norm_nonneg {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ estL2Norm hnm x u := Real.sqrt_nonneg _

@[simp]
lemma estL2Norm_sq {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    estL2Norm hnm x u ^ 2 = momVarianceEst hnm x u :=
  Real.sq_sqrt (momVarianceEst_nonneg hnm x u)

lemma estL2Norm_smul {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    estL2Norm hnm x (c • u) = |c| * estL2Norm hnm x u := by
  rw [estL2Norm_def, estL2Norm_def, momVarianceEst_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Generic second-moment identity and integrability for the sample mean of `m` i.i.d. centered
`L²(μ)` variables (kept generic over `α` to avoid `EuclideanSpace` `BorelSpace` unfolding). -/
private lemma sampleMean_sq_expect_and_int {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {w : α → ℝ}
    (hmeas : Measurable w) (hmem2 : MemLp w 2 μ) (hmean : ∫ x, w x ∂μ = 0) :
    let P_m : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
    Integrable (fun y : Fin m → α ↦ (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2) P_m ∧
    ∫ y : Fin m → α, (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 ∂P_m =
      (m : ℝ)⁻¹ * ∫ x, (w x) ^ 2 ∂μ := by
  intro P_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmp_eval : ∀ i : Fin m, MeasurePreserving (Function.eval i) P_m μ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin m ↦ μ) i
  have hint : Integrable (fun y : Fin m → α ↦ (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2) P_m := by
    have hsum : ∀ s : Finset (Fin m),
        MemLp (fun y : Fin m → α ↦ ∑ i ∈ s, w (y i)) 2 P_m := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 : MemLp (fun y : Fin m → α ↦ w (y a)) 2 P_m :=
          hmem2.comp_measurePreserving (hmp_eval a)
        have h2 : MemLp (fun y : Fin m → α ↦ w (y a) + ∑ i ∈ s, w (y i)) 2 P_m := h1.add ih
        simpa only [Finset.sum_insert ha] using h2
    have hsm_mem2 : MemLp (fun y : Fin m → α ↦ sampleMean (fun i : Fin m ↦ w (y i))) 2 P_m := by
      simpa [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul] using
        (hsum Finset.univ).const_mul ((m : ℝ)⁻¹)
    exact hsm_mem2.integrable_sq
  refine ⟨hint, ?_⟩
  have hrew : ∀ y : Fin m → α,
      (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 =
        ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, w (y i) * w (y j) := fun y ↦ by
    rw [sampleMean_apply, div_pow, div_eq_inv_mul, sq (∑ i : Fin m, w (y i)),
      Finset.sum_mul_sum, Fintype.card_fin]
  simp_rw [hrew, integral_const_mul]
  have hprod_int : ∀ i j : Fin m, Integrable (fun y : Fin m → α ↦ w (y i) * w (y j)) P_m :=
    fun i j ↦ (hmem2.comp_measurePreserving (hmp_eval i)).integrable_mul
      (hmem2.comp_measurePreserving (hmp_eval j))
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  have hterm : ∀ i j : Fin m,
      ∫ y : Fin m → α, w (y i) * w (y j) ∂P_m = if i = j then ∫ x, (w x) ^ 2 ∂μ else 0 :=
    fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [ite_true, ← sq]
      exact integral_comp_measurePreserving (hmp_eval i) (hmeas.pow_const 2)
    · simp only [hij, ite_false]
      have hind : IndepFun (fun y : Fin m → α ↦ w (y i)) (fun y : Fin m → α ↦ w (y j)) P_m :=
        ((iIndepFun_pi (μ := fun _ : Fin m ↦ μ) (X := fun _ a ↦ a)
          (fun _ ↦ aemeasurable_id)).indepFun hij).comp hmeas hmeas
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        (hmeas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hmeas.comp (measurable_pi_apply j)).aestronglyMeasurable,
        integral_comp_measurePreserving (hmp_eval i) hmeas, hmean, zero_mul]
  have hsum_eq : ∑ i : Fin m, ∫ y : Fin m → α, (∑ j : Fin m, w (y i) * w (y j)) ∂P_m =
      (m : ℝ) * ∫ x, (w x) ^ 2 ∂μ := by
    calc _ = ∑ i : Fin m, ∑ j : Fin m, ∫ y : Fin m → α, w (y i) * w (y j) ∂P_m :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hprod_int i j
      _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then ∫ x, (w x) ^ 2 ∂μ else 0) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (m : ℝ) * ∫ x, (w x) ^ 2 ∂μ := by simp
  rw [hsum_eq]; field_simp [hm_pos.ne']

/-- Block-mean Chebyshev bound (`main.tex:1020`): under `SatisfiesL4L2Equiv μ κ` and `m ≥ 1`,
`P(|(1/m) ∑_i ⟪X_i, u⟫^2 - σ²(u)| > √8 κ² σ²(u) / √m) ≤ 1 / 8`. -/
private lemma block_var_deviation_prob_le {d m : ℕ} (hm : 1 ≤ m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (u : EuclideanSpace ℝ (Fin d)) :
    let P_m := Measure.pi (fun _ : Fin m ↦ μ)
    P_m.real {y : Fin m → EuclideanSpace ℝ (Fin d) |
      Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ) <
        |sampleMean (fun i : Fin m ↦ ⟪y i, u⟫ ^ 2) - marginalVar μ u|} ≤ 1 / 8 := by
  intro P_m
  have : IsProbabilityMeasure μ := hL4.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin4 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) 4 μ := by
    simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' hL4.2.1
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
      rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]; norm_num
    exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩
  have hsq_mem2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 2) 2 μ := by
    simpa [sq] using hlin4.fun_mul hlin4
  rcases (marginalVar_nonneg μ u).eq_or_lt with hzero | hpos
  · have hae0 : ∀ᵐ x ∂μ, ⟪x, u⟫ ^ 2 = 0 := by
      have h0 : ∫ x, ⟪x, u⟫ ^ 2 ∂μ = 0 := by rw [← marginalVar_def, ← hzero]
      exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hsq_mem2.integrable one_le_two)).mp h0
    have hae_pi : ∀ᵐ y ∂P_m, ∀ i : Fin m, ⟪y i, u⟫ ^ 2 = 0 := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae hae0
    have hmeas0 : P_m {y : Fin m → EuclideanSpace ℝ (Fin d) |
        Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ) <
          |sampleMean (fun i : Fin m ↦ ⟪y i, u⟫ ^ 2) - marginalVar μ u|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_pi] with y hy
      simp [← hzero, sampleMean_apply, hy]
    rw [measureReal_def, hmeas0]; norm_num
  · have hκ1 : 1 ≤ κ := one_le_of_satisfiesL4L2Equiv hL4 hpos
    set t : ℝ := Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ)
    have ht_pos : 0 < t := by positivity
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪x, u⟫ ^ 2 - marginalVar μ u
    have hw_meas : Measurable w :=
      ((continuous_id.inner continuous_const).pow 2).measurable.sub measurable_const
    have hw_mem2 : MemLp w 2 μ := hsq_mem2.sub (memLp_const _)
    have hw_mean : ∫ x, w x ∂μ = 0 := by
      dsimp only [w]
      rw [integral_sub (hsq_mem2.integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, ← marginalVar_def, sub_self]
    have hw_var : ∫ x, (w x) ^ 2 ∂μ ≤ κ ^ 4 * (marginalVar μ u) ^ 2 := by
      have hint4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 4) μ :=
        hsq_mem2.integrable_sq.congr (ae_of_all _ fun x ↦ by ring)
      have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 2) μ :=
        hsq_mem2.integrable one_le_two
      have hexp : ∫ x, (w x) ^ 2 ∂μ = (∫ x, ⟪x, u⟫ ^ 4 ∂μ) - (marginalVar μ u) ^ 2 := by
        have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ (w x) ^ 2) = fun x ↦
            (⟪x, u⟫ ^ 4 - 2 * marginalVar μ u * ⟪x, u⟫ ^ 2) + (marginalVar μ u) ^ 2 := by
          ext x; dsimp only [w]; ring
        have hsub_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ⟪x, u⟫ ^ 4 - 2 * marginalVar μ u * ⟪x, u⟫ ^ 2) μ := hint4.sub (hint2.const_mul _)
        rw [h1, integral_add hsub_int (integrable_const _),
          integral_sub hint4 (hint2.const_mul _), integral_const_mul, integral_const,
          probReal_univ, one_smul, ← marginalVar_def]; ring
      nlinarith [hL4.fourth_moment_le u, sq_nonneg (marginalVar μ u)]
    obtain ⟨hsm_int, hsm_sq⟩ := sampleMean_sq_expect_and_int μ hm hw_meas hw_mem2 hw_mean
    have hsub : {y : Fin m → EuclideanSpace ℝ (Fin d) |
        t < |sampleMean (fun i : Fin m ↦ ⟪y i, u⟫ ^ 2) - marginalVar μ u|} ⊆
        {y | t ^ 2 ≤ (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2} := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have hlin : sampleMean (fun i : Fin m ↦ ⟪y i, u⟫ ^ 2) - marginalVar μ u =
          sampleMean (fun i : Fin m ↦ w (y i)) := by
        simp only [sampleMean_apply, Fintype.card_fin, w, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]; field_simp [hm_pos.ne']
      rw [hlin] at hy
      have h1 := pow_le_pow_left₀ ht_pos.le hy.le 2; rwa [sq_abs] at h1
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P_m fun y ↦ sq_nonneg (sampleMean (fun i : Fin m ↦ w (y i)))) hsm_int (t ^ 2)
    have htsq : t ^ 2 = 8 * κ ^ 4 * (marginalVar μ u) ^ 2 / (m : ℝ) := by
      dsimp only [t]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm_pos.le]; ring
    have hmul_le : t ^ 2 * P_m.real {y : Fin m → EuclideanSpace ℝ (Fin d) |
        t < |sampleMean (fun i : Fin m ↦ ⟪y i, u⟫ ^ 2) - marginalVar μ u|} ≤
        t ^ 2 * (1 / 8 : ℝ) := by
      calc _ ≤ t ^ 2 * P_m.real {y | t ^ 2 ≤ (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P_m _)) (sq_nonneg t)
        _ ≤ ∫ y, (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 ∂P_m := by
            simpa [measureReal_def] using hmarkov
        _ = (m : ℝ)⁻¹ * ∫ x, (w x) ^ 2 ∂μ := hsm_sq
        _ ≤ (m : ℝ)⁻¹ * (κ ^ 4 * (marginalVar μ u) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_var (by positivity)
        _ = t ^ 2 * (1 / 8 : ℝ) := by rw [htsq]; ring
    exact le_of_mul_le_mul_left hmul_le (sq_pos_of_pos ht_pos)

/-- Block-level version of **Proposition `prop:estimation_E_Eperp` Part (2)**
(`main.tex:972-1044`): for any subspace `E` of dimension `r = Module.finrank ℝ E` and `n` disjoint
blocks of size `m ≥ 1` (`n * m ≤ N`) satisfying `9 * r ≤ n` and
`65536 * (9 * r / n) * log (e * n / (9 * r)) ≤ 1` (for `r ≥ 1`), with probability at least
`1 - 2 * exp (-(n : ℝ) / 12288)`, simultaneously for EVERY `u ∈ E`,
`|momVarianceEst hnm x u - marginalVar μ u| ≤ √8 * κ^2 * marginalVar μ u / √m`. -/
theorem estimation_on_E_blocks {d N n m : ℕ} [NeZero n] (hm : 1 ≤ m) (hnm : n * m ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hrn : 9 * Module.finrank ℝ E ≤ n)
    (hlog_cond : Module.finrank ℝ E = 0 ∨
      65536 * ((9 * Module.finrank ℝ E : ℝ) / (n : ℝ)) *
        Real.log (Real.exp 1 * (n : ℝ) / (9 * Module.finrank ℝ E : ℝ)) ≤ 1) :
    1 - 2 * Real.exp (-(n : ℝ) / 12288) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ E,
          |momVarianceEst hnm x u - marginalVar μ u| ≤
            Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ)} := by
  classical
  have : IsProbabilityMeasure μ := hL4.1
  set r : ℕ := Module.finrank ℝ E
  by_cases hr0 : r = 0
  · have hEbot : E = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ E,
        |momVarianceEst hnm x u - marginalVar μ u| ≤
          Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ)} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro u hu; rw [hEbot, Submodule.mem_bot] at hu; subst hu; simp [marginalVar_def]
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-(n : ℝ) / 12288)]
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hlog : 65536 * ((9 * r : ℝ) / (n : ℝ)) *
      Real.log (Real.exp 1 * (n : ℝ) / (9 * r : ℝ)) ≤ 1 := hlog_cond.resolve_left hr0
  let b : Module.Basis (Fin r) ℝ E := Module.finBasis ℝ E
  let v : Fin r → EuclideanSpace ℝ (Fin d) := fun k ↦ (b k : EuclideanSpace ℝ (Fin d))
  let linComb : (Fin r → ℝ) → EuclideanSpace ℝ (Fin d) := fun a ↦ ∑ k : Fin r, a k • v k
  let D_E : Set (EuclideanSpace ℝ (Fin d)) :=
    Set.range (fun q : Fin r → ℚ ↦ linComb (fun k ↦ (q k : ℝ)))
  have hD_count : D_E.Countable := Set.countable_range _
  let P_m : Measure (Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin m ↦ μ
  let ν : Measure (Fin n → Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ P_m
  let toB : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun x j i ↦ x (varBlockIdx hnm j i)
  have hmp_toB : MeasurePreserving toB (Measure.pi fun _ : Fin N ↦ μ) ν := by
    let emb : (_ : Fin n) × Fin m ↪ Fin N :=
      ⟨fun p ↦ varBlockIdx hnm p.1 p.2, varBlockIdx_injective hnm⟩
    exact (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ μ)).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ) emb)
  set c : ℝ := Real.sqrt 8 * κ ^ 2 / Real.sqrt (m : ℝ)
  let Csign (s : ℝ) (u : EuclideanSpace ℝ (Fin d)) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {y | c * marginalVar μ u < s * (sampleMean (fun i : Fin m ↦ ⟪y i, u⟫ ^ 2) - marginalVar μ u)}
  let 𝒞sign (s : ℝ) : Set (Set (Fin m → EuclideanSpace ℝ (Fin d))) := Csign s '' D_E
  let covM : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix μ
  let linPoly (y : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin r) ℝ :=
    ∑ k : Fin r, MvPolynomial.C ⟪y, v k⟫ * MvPolynomial.X k
  let quadSigma : MvPolynomial (Fin r) ℝ :=
    ∑ k : Fin r, ∑ l : Fin r,
      MvPolynomial.C ⟪v l, covM.toEuclideanLin (v k)⟫ * MvPolynomial.X k * MvPolynomial.X l
  let Psign (s : ℝ) (y : Fin m → EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin r) ℝ :=
    MvPolynomial.C s * (MvPolynomial.C ((m : ℝ)⁻¹) * (∑ i : Fin m, (linPoly (y i)) ^ 2)) -
      MvPolynomial.C (s + c) * quadSigma
  have hdeg_lin : ∀ y, (linPoly y).totalDegree ≤ 1 := fun y ↦
    totalDegree_finset_sum_le Finset.univ _ fun k _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hdeg_sumSq : ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
      (MvPolynomial.C ((m : ℝ)⁻¹) * ∑ i : Fin m, (linPoly (y i)) ^ 2).totalDegree ≤ 2 := fun y ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ ?_
      rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (hdeg_lin _) (hdeg_lin _)))
  have hdeg_sig : quadSigma.totalDegree ≤ 2 :=
    totalDegree_finset_sum_le Finset.univ _ fun k _ ↦
      totalDegree_finset_sum_le Finset.univ _ fun l _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (b := 1) (d := 1)
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))
          (by simp [MvPolynomial.totalDegree_X]))
  have hdeg_sign : ∀ (s : ℝ) (y : Fin m → EuclideanSpace ℝ (Fin d)),
      (Psign s y).totalDegree ≤ 2 := fun s y ↦ by
    dsimp only [Psign]; rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hdeg_sumSq y))
      ((totalDegree_neg_le _).trans ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hdeg_sig))))
  have heval_lin : ∀ (a : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin d)),
      MvPolynomial.eval a (linPoly y) = ⟪y, linComb a⟫ := fun a y ↦ by
    simp [linPoly, linComb, map_sum, inner_sum, inner_smul_right, mul_comm]
  have heval_sig : ∀ a : Fin r → ℝ,
      MvPolynomial.eval a quadSigma = marginalVar μ (linComb a) := fun a ↦ by
    rw [marginalVar_eq_quadForm_covMatrix hL4.memLp_two hL4.2.2.1, quadForm_def]
    simp only [quadSigma, linComb, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      inner_sum, sum_inner, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [covM]; ring
  have hvc_sign : ∀ s : ℝ, HasVCDimLe (𝒞sign s) (9 * r) := fun s ↦ by
    refine (warren_vc_dim_quadratic hr_pos (Psign s) (hdeg_sign s)).2.mono_left ?_
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨fun k ↦ (q k : ℝ), ?_⟩
    ext y
    simp only [Csign, Set.mem_ofPred_eq, Psign, map_sub, map_mul, MvPolynomial.eval_C, map_sum,
      map_pow, heval_lin, heval_sig, sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
    constructor <;> intro h <;> linarith
  have hmeas_sign : ∀ (s : ℝ), ∀ C ∈ 𝒞sign s, MeasurableSet C := by
    rintro s _ ⟨u, _, rfl⟩
    exact measurableSet_lt measurable_const (measurable_const.mul ((measurable_sampleMean_fin.comp
      (Measurable.of_eval fun i ↦
        ((continuous_id.inner continuous_const).pow 2).measurable.comp
          (measurable_pi_apply i))).sub measurable_const))
  let oneBlk : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ := 1
  let Gsign (s : ℝ) : Set (Fin n → Fin m → EuclideanSpace ℝ (Fin d)) :=
    {Y | ∀ C ∈ 𝒞sign s, empiricalExpectation Y (C.indicator oneBlk) ≤
      (3 / 2 : ℝ) * P_m.real C + 2 * (1 / 64 : ℝ)}
  have hG_meas : ∀ s : ℝ, MeasurableSet (Gsign s) := fun s ↦ by
    have heq : Gsign s = ⋂ C : 𝒞sign s, {Y : Fin n → Fin m → EuclideanSpace ℝ (Fin d) |
        empiricalExpectation Y (C.1.indicator oneBlk) ≤
          (3 / 2 : ℝ) * P_m.real C.1 + 2 * (1 / 64 : ℝ)} := by ext Y; simp [Gsign]
    have : Countable (𝒞sign s) := (hD_count.image _).to_subtype
    rw [heq]
    exact MeasurableSet.iInter fun C ↦ measurableSet_le
      (measurable_empiricalExpectation (measurable_one.indicator (hmeas_sign s C.1 C.2)))
      measurable_const
  have hG_compl : ∀ s : ℝ, ν.real (Gsign s)ᶜ ≤ Real.exp (-(n : ℝ) / 12288) := fun s ↦ by
    have hΔ_lo : 1024 * ((9 * r : ℝ) / (n : ℝ)) *
        Real.log (Real.exp 1 * (n : ℝ) / (9 * r : ℝ)) ≤ 1 / 64 := by linarith
    have hvc := mendelson_vc_relative_deviation_of_exp_log P_m (by omega : 1 ≤ 9 * r) hrn
      (hD_count.image _) (hmeas_sign s) (hvc_sign s) (Δ := 1 / 64)
      (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hΔ_lo) (by norm_num)
    rw [measureReal_compl (hG_meas s), probReal_univ]
    have h1 : -(1 / 192 : ℝ) * (1 / 64 : ℝ) * (n : ℝ) = -(n : ℝ) / 12288 := by ring
    dsimp only [Gsign, oneBlk] at hvc ⊢; rw [h1] at hvc; linarith
  have hinter_sub : Gsign 1 ∩ Gsign (-1) ⊆
      {Y | ∀ u ∈ E, |medianOfMeans (fun j i ↦ ⟪Y j i, u⟫ ^ 2) - marginalVar μ u| ≤
        c * marginalVar μ u} := by
    intro Y ⟨hGp, hGn⟩ u huE
    by_contra hlt; push Not at hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hcard_u := lt_abs_medianOfMeans_sub_imp_card_le (fun j i ↦ ⟪Y j i, u⟫ ^ 2)
      (marginalVar μ u) (c * marginalVar μ u) hlt
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      c * marginalVar μ u < |sampleMean (fun i : Fin m ↦ ⟪Y j i, u⟫ ^ 2) - marginalVar μ u|
    let a₀ : Fin r → ℝ := fun k ↦ b.repr ⟨u, huE⟩ k
    have ha₀_eq : linComb a₀ = u := by
      have hrep := congrArg (Subtype.val : E → EuclideanSpace ℝ (Fin d)) (b.sum_repr ⟨u, huE⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hrep
      exact hrep
    have hopen : IsOpen {a : Fin r → ℝ | ∀ j ∈ J,
        c * marginalVar μ (linComb a) <
          |sampleMean (fun i : Fin m ↦ ⟪Y j i, linComb a⟫ ^ 2) - marginalVar μ (linComb a)|} := by
      have heq : {a : Fin r → ℝ | ∀ j ∈ J,
          c * marginalVar μ (linComb a) <
            |sampleMean (fun i : Fin m ↦ ⟪Y j i, linComb a⟫ ^ 2) - marginalVar μ (linComb a)|} =
          ⋂ j ∈ J, {a : Fin r → ℝ | c * marginalVar μ (linComb a) <
            |sampleMean (fun i : Fin m ↦ ⟪Y j i, linComb a⟫ ^ 2) -
              marginalVar μ (linComb a)|} := by ext a; simp
      rw [heq]; refine isOpen_biInter_finset fun j _ ↦ ?_
      have hcont_lin : Continuous linComb := by
        dsimp only [linComb]; fun_prop
      have hcont_var : Continuous (fun a : Fin r → ℝ ↦ marginalVar μ (linComb a)) := by
        have hrew : (fun a : Fin r → ℝ ↦ marginalVar μ (linComb a)) =
            fun a ↦ ⟪linComb a, covM.toEuclideanLin (linComb a)⟫ := funext fun a ↦ by
          rw [marginalVar_eq_quadForm_covMatrix hL4.memLp_two hL4.2.2.1, quadForm_def]
        rw [hrew]
        exact hcont_lin.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) covM).continuous.comp hcont_lin)
      have hcont_sm : Continuous (fun a : Fin r → ℝ ↦
          sampleMean (fun i : Fin m ↦ ⟪Y j i, linComb a⟫ ^ 2)) := by
        simp_rw [sampleMean_apply, Fintype.card_fin]; fun_prop
      exact isOpen_lt (continuous_const.mul hcont_var) (hcont_sm.sub hcont_var).abs
    have hdense : DenseRange (fun (q : Fin r → ℚ) (k : Fin r) ↦ (q k : ℝ)) := by
      have h1 : DenseRange (Rat.cast : ℚ → ℝ) := Rat.denseRange_cast
      rw [denseRange_iff_closure_range] at h1 ⊢
      have heq : Set.range (fun (q : Fin r → ℚ) (k : Fin r) ↦ (q k : ℝ)) =
          Set.univ.pi (fun _ : Fin r ↦ Set.range (Rat.cast : ℚ → ℝ)) := by
        ext a; simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
        exact ⟨fun ⟨q, hq⟩ k ↦ ⟨q k, congrFun hq k⟩,
          fun h ↦ by choose q hq using h; exact ⟨q, funext hq⟩⟩
      rw [heq, closure_pi_set]; simp [h1]
    obtain ⟨q, hq_mem⟩ := hdense.exists_mem_open hopen ⟨a₀, fun j hj ↦ by
      rw [ha₀_eq]; exact (Finset.mem_filter.mp hj).2⟩
    let u' : EuclideanSpace ℝ (Fin d) := linComb (fun k ↦ (q k : ℝ))
    have hcard_sign : ∀ (s : ℝ), |s| = 1 →
        (∀ C ∈ 𝒞sign s, empiricalExpectation Y (C.indicator oneBlk) ≤
          (3 / 2 : ℝ) * P_m.real C + 2 * (1 / 64 : ℝ)) →
        ((Finset.univ.filter fun j : Fin n ↦ Y j ∈ Csign s u').card : ℝ) ≤
          (7 / 32 : ℝ) * (n : ℝ) := fun s hs hG ↦ by
      have hPm : P_m.real (Csign s u') ≤ 1 / 8 := by
        refine (measureReal_mono ?_ (measure_ne_top P_m _)).trans
          (block_var_deviation_prob_le hm hL4 u')
        intro y hy; simp only [Csign, Set.mem_ofPred_eq] at hy ⊢
        have hc_eq : c * marginalVar μ u' =
            Real.sqrt 8 * κ ^ 2 * marginalVar μ u' / Real.sqrt (m : ℝ) := by dsimp only [c]; ring
        rw [← hc_eq]
        exact lt_of_lt_of_le hy ((le_abs_self _).trans_eq (by rw [abs_mul, hs, one_mul]))
      have h1 := hG (Csign s u') ⟨u', ⟨q, rfl⟩, rfl⟩
      rw [empiricalExpectation_def, Fintype.card_fin] at h1
      have hsum : ∑ j : Fin n, (Csign s u').indicator oneBlk (Y j) =
          ((Finset.univ.filter fun j : Fin n ↦ Y j ∈ Csign s u').card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : Y j ∈ Csign s u' <;> simp [hj, oneBlk]
      rw [hsum, inv_mul_eq_div, div_le_iff₀ hn_pos] at h1
      nlinarith
    have hJ_sub : J ⊆ (Finset.univ.filter fun j ↦ Y j ∈ Csign 1 u') ∪
        (Finset.univ.filter fun j ↦ Y j ∈ Csign (-1) u') := fun j hj ↦ by
      have hgt : c * marginalVar μ u' <
          |sampleMean (fun i : Fin m ↦ ⟪Y j i, u'⟫ ^ 2) - marginalVar μ u'| := hq_mem j hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases lt_abs.mp hgt with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ j, by simpa [Csign] using h1⟩
      · exact Or.inr ⟨Finset.mem_univ j, by simp only [Csign, Set.mem_ofPred_eq]; linarith⟩
    have hJp := hcard_sign 1 (by norm_num) hGp
    have hJn := hcard_sign (-1) (by norm_num) hGn
    have hJ_card : (J.card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin n ↦ Y j ∈ Csign 1 u').card : ℝ) +
        ((Finset.univ.filter fun j : Fin n ↦ Y j ∈ Csign (-1) u').card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hJ_sub).trans (Finset.card_union_le _ _)
    linarith
  have hinter_prob : 1 - 2 * Real.exp (-(n : ℝ) / 12288) ≤ ν.real (Gsign 1 ∩ Gsign (-1)) := by
    have hcomp_eq : ν.real (Gsign 1 ∩ Gsign (-1)) = 1 - ν.real (Gsign 1 ∩ Gsign (-1))ᶜ := by
      rw [measureReal_compl ((hG_meas 1).inter (hG_meas (-1))), probReal_univ]; ring
    have hcu : ν.real (Gsign 1 ∩ Gsign (-1))ᶜ ≤ ν.real (Gsign 1)ᶜ + ν.real (Gsign (-1))ᶜ := by
      rw [Set.compl_inter]; exact measureReal_union_le _ _
    linarith [hG_compl 1, hG_compl (-1)]
  have hpre_sub : toB ⁻¹' (Gsign 1 ∩ Gsign (-1)) ⊆
      {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ E,
        |momVarianceEst hnm x u - marginalVar μ u| ≤
          Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ)} := fun x hx u hu ↦ by
    have hc : c * marginalVar μ u = Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ) := by
      dsimp only [c]; ring
    rw [momVarianceEst_def, ← hc]; exact hinter_sub hx u hu
  calc 1 - 2 * Real.exp (-(n : ℝ) / 12288)
      ≤ ν.real (Gsign 1 ∩ Gsign (-1)) := hinter_prob
    _ = (Measure.pi fun _ : Fin N ↦ μ).real (toB ⁻¹' (Gsign 1 ∩ Gsign (-1))) :=
        (hmp_toB.measureReal_preimage ((hG_meas 1).inter (hG_meas (-1))).nullMeasurableSet).symm
    _ ≤ _ := measureReal_mono hpre_sub (measure_ne_top _ _)

/-- **Proposition `prop:estimation_E_Eperp` Part (2)** (`main.tex:1045-1048`):
rescaling the block count to `n_blocks = 24576 * n` (for `n ≥ 1`, `24576 * n ≤ N`), with
`m = N / (24576 * n)`, whenever `Module.finrank ℝ E ≤ n / 4000000000`, with probability at least
`1 - exp (-n)`, simultaneously for every `u ∈ E` (and in particular every
`u ∈ subspaceUnitSphere E`),
`|momVarianceEst hnm x u - marginalVar μ u| ≤ (628 * κ ^ 2) * marginalVar μ u * √(n / N)`. -/
theorem estimation_on_E {d N n : ℕ} (hn : 1 ≤ n) (hN : 24576 * n ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hr_small : (Module.finrank ℝ E : ℝ) ≤ (n : ℝ) / 4000000000) :
    have : NeZero (24576 * n) := ⟨by omega⟩
    let hnm : (24576 * n) * (N / (24576 * n)) ≤ N := Nat.mul_div_le N (24576 * n)
    1 - Real.exp (-(n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ E,
          |momVarianceEst hnm x u - marginalVar μ u| ≤
            (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N : ℝ))} := by
  intro _ hnm_le
  have : IsProbabilityMeasure μ := hL4.1
  set nb : ℕ := 24576 * n
  set m : ℕ := N / nb
  have hm : 1 ≤ m := Nat.div_pos hN (by omega)
  have hN_le2 : N ≤ 2 * (nb * m) := by
    have hrem : N % nb < nb := Nat.mod_lt N (by omega)
    have hdiv : nb * m + N % nb = N := by dsimp only [m]; exact Nat.div_add_mod N nb
    have hnb_le : nb ≤ nb * m := Nat.le_mul_of_pos_right nb (by omega)
    omega
  set r : ℕ := Module.finrank ℝ E
  have hrn : 9 * r ≤ nb := by
    have : r ≤ n := by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (r : ℝ) ≤ (n : ℝ))
    omega
  have hlog_cond : r = 0 ∨
      65536 * ((9 * r : ℝ) / (nb : ℝ)) *
        Real.log (Real.exp 1 * (nb : ℝ) / (9 * r : ℝ)) ≤ 1 := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      set t : ℝ := (9 * r : ℝ) / (nb : ℝ)
      have ht_pos : 0 < t := by
        have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        have : (0 : ℝ) < (nb : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have ht_le : t ≤ (1 / 262144 : ℝ) ^ 2 := by
        have hnb_eq : (nb : ℝ) = 24576 * (n : ℝ) := by dsimp only [nb]; push_cast; ring
        have hnb_pos : (0 : ℝ) < 24576 * (n : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
        rw [show t = (9 * (r : ℝ)) / (24576 * (n : ℝ)) by dsimp only [t]; rw [hnb_eq],
          div_le_iff₀ hnb_pos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog_sqrt : Real.log (Real.exp 1 / t) ≤ 2 * Real.sqrt (Real.exp 1 / t) := by
        have hsq : Real.exp 1 / t = (Real.sqrt (Real.exp 1 / t)) ^ (2 : ℕ) :=
          (Real.sq_sqrt (by positivity)).symm
        conv_lhs => rw [hsq, Real.log_pow]
        push_cast
        have h1 := Real.log_le_sub_one_of_pos
          (Real.sqrt_pos.mpr (by positivity : 0 < Real.exp 1 / t))
        linarith
      have harg : Real.exp 1 * (nb : ℝ) / (9 * r : ℝ) = Real.exp 1 / t := by
        dsimp only [t]; field_simp [ht_pos.ne']
      rw [harg]
      have hsqrt_e : Real.sqrt (Real.exp 1) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.exp_one_lt_d9]
      have hsqrt_t : Real.sqrt t ≤ 1 / 262144 := by
        rw [Real.sqrt_le_left (by norm_num)]; exact ht_le
      have hprod : t * Real.sqrt (Real.exp 1 / t) = Real.sqrt (Real.exp 1) * Real.sqrt t := by
        have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        rw [Real.sqrt_div (Real.exp_pos 1).le, mul_div_assoc',
          div_eq_iff hst.ne']
        calc t * Real.sqrt (Real.exp 1) = (Real.sqrt t * Real.sqrt t) * Real.sqrt (Real.exp 1) := by
              rw [Real.mul_self_sqrt ht_pos.le]
          _ = Real.sqrt (Real.exp 1) * Real.sqrt t * Real.sqrt t := by ring
      have h65 : 65536 * t * Real.log (Real.exp 1 / t) ≤
          65536 * (2 * (Real.sqrt (Real.exp 1) * Real.sqrt t)) := by
        have := mul_le_mul_of_nonneg_left hlog_sqrt (by positivity : 0 ≤ 65536 * t)
        linarith [hprod]
      nlinarith [Real.sqrt_nonneg (Real.exp 1), Real.sqrt_nonneg t]
  have hblocks := estimation_on_E_blocks hm hnm_le hL4 E hrn hlog_cond
  have hprob : 1 - Real.exp (-(n : ℝ)) ≤ 1 - 2 * Real.exp (-(nb : ℝ) / 12288) := by
    have hnb_div : -(nb : ℝ) / 12288 = -(n : ℝ) + -(n : ℝ) := by
      dsimp only [nb]; push_cast; ring
    rw [hnb_div, Real.exp_add]
    have h2e : (2 : ℝ) * Real.exp (-(n : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by exact_mod_cast hn))
    nlinarith [Real.exp_pos (-(n : ℝ))]
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ E,
        |momVarianceEst hnm_le x u - marginalVar μ u| ≤
          Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ)} ⊆
      {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ E,
        |momVarianceEst hnm_le x u - marginalVar μ u| ≤
          (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N : ℝ))} := by
    intro x hx u hu
    refine (hx u hu).trans ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : Real.sqrt 8 / Real.sqrt (m : ℝ) ≤ 628 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
      have h1 : (Real.sqrt 8 / Real.sqrt (m : ℝ)) ^ 2 ≤
          (628 * Real.sqrt ((n : ℝ) / (N : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm_pos.le,
          Real.sq_sqrt (by positivity), div_le_iff₀ hm_pos]
        have hN2 : (N : ℝ) ≤ 49152 * ((n : ℝ) * (m : ℝ)) := by
          have h1 : (N : ℝ) ≤ 2 * ((nb : ℝ) * (m : ℝ)) := by exact_mod_cast hN_le2
          have hnb_eq : (nb : ℝ) = 24576 * (n : ℝ) := by dsimp only [nb]; push_cast; ring
          have h2 : 2 * ((nb : ℝ) * (m : ℝ)) = 49152 * ((n : ℝ) * (m : ℝ)) := by
            rw [hnb_eq]; ring
          linarith
        have h8N : 8 * (N : ℝ) ≤ 628 ^ 2 * (n : ℝ) * (m : ℝ) := by
          have hnm_nn : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
          have h3 : 628 ^ 2 * (n : ℝ) * (m : ℝ) = 394384 * ((n : ℝ) * (m : ℝ)) := by ring
          linarith
        have hdiv : 8 ≤ 628 ^ 2 * (n : ℝ) * (m : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr h8N
        linarith [show 628 ^ 2 * ((n : ℝ) / (N : ℝ)) * (m : ℝ) =
          628 ^ 2 * (n : ℝ) * (m : ℝ) / (N : ℝ) by ring]
      nlinarith [sq_nonneg (Real.sqrt 8 / Real.sqrt (m : ℝ) - 628 * Real.sqrt ((n : ℝ) / (N : ℝ))),
        div_nonneg (Real.sqrt_nonneg 8) (Real.sqrt_nonneg (m : ℝ)),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 628) (Real.sqrt_nonneg ((n : ℝ) / (N : ℝ)))]
    have hnn : 0 ≤ κ ^ 2 * marginalVar μ u := mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ u)
    calc Real.sqrt 8 * κ ^ 2 * marginalVar μ u / Real.sqrt (m : ℝ)
        = (Real.sqrt 8 / Real.sqrt (m : ℝ)) * (κ ^ 2 * marginalVar μ u) := by ring
      _ ≤ (628 * Real.sqrt ((n : ℝ) / (N : ℝ))) * (κ ^ 2 * marginalVar μ u) :=
          mul_le_mul_of_nonneg_right hratio hnn
      _ = (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N : ℝ)) := by ring
  exact hprob.trans (hblocks.trans (measureReal_mono hsub (measure_ne_top _ _)))

end EstimationOnE

end Papers.arxiv_2402_08288
