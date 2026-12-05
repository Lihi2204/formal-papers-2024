module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.Robustness
public import Papers.arxiv_2410_13697.MuNuDichotomy

/-!
# Joint Non-Degenerate Two-Dimensional Hyperbolic Cocycle Witness

Constructs an explicit non-degenerate two-dimensional hyperbolic linear NRDS `Φ` and a distinct
perturbed linear NRDS `Ψ ≠ Φ` on `ℝ × ℝ` over an ergodic two-point probability dynamical system
`(Bool, θ, μ_meas)` with nontrivial stable image and nontrivial unstable kernel, jointly realizing
all main theorems across Sections 3, 4, and 5 of `arXiv:2410.13697` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.joint_2d_hyperbolic_witness`: non-degenerate two-dimensional
  hyperbolic cocycle `Φ` and distinct perturbed cocycle `Ψ ≠ Φ` on `ℝ × ℝ` jointly witnessing
  `muDichotomy_implies_admissible`, `hasMuDichotomy_of_admissible`, `muDichotomy_robustness`, and
  `hasStrongRandomMuNuDichotomy_iff_muDichotomy`.

## Source correspondence

- `main.tex`, Sections 2--5:
  `joint_2d_hyperbolic_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

private def boolFlipAction (n : ℤ) (b : Bool) : Bool :=
  if n % 2 = 0 then b else !b

private noncomputable def boolUnifMeasure : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac false + (2⁻¹ : ENNReal) • Measure.dirac true

private lemma isMetricDynamicalSystem_boolFlip :
    IsMetricDynamicalSystem boolFlipAction boolUnifMeasure := by
  have hprob : IsProbabilityMeasure boolUnifMeasure := ⟨by
    simp [boolUnifMeasure, ENNReal.inv_two_add_inv_two]⟩
  refine isMetricDynamicalSystem_iff.mpr ⟨isMeasurePreservingZAction_iff.mpr
    ⟨measurable_of_countable _, fun n ↦ ?_, funext fun b ↦ by simp [boolFlipAction],
     fun m n ↦ funext fun b ↦ ?_⟩, hprob⟩
  · rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
    · have heq : boolFlipAction n = id := funext fun b ↦ by simp [boolFlipAction, hn0]
      rw [heq]; exact MeasurePreserving.id boolUnifMeasure
    · have hn_ne : n % 2 ≠ 0 := by omega
      have heq : boolFlipAction n = Bool.not := funext fun b ↦ by simp [boolFlipAction, hn_ne]
      rw [heq]
      refine ⟨measurable_of_countable _, Measure.ext fun s _ ↦ ?_⟩
      rw [Measure.map_apply (measurable_of_countable _) (.of_discrete)]
      simp only [boolUnifMeasure, add_apply, smul_apply,
        Measure.dirac_apply' _ (.of_discrete)]
      exact add_comm _ _
  · rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · have hmn : (m + n) % 2 = 0 := by omega
      simp [boolFlipAction, hm, hn, hmn]
    · have hmn : (m + n) % 2 ≠ 0 := by omega
      have hn' : n % 2 ≠ 0 := by omega
      cases b <;> simp [boolFlipAction, hm, hn', hmn]
    · have hmn : (m + n) % 2 ≠ 0 := by omega
      have hm' : m % 2 ≠ 0 := by omega
      cases b <;> simp [boolFlipAction, hm', hn, hmn]
    · have hmn : (m + n) % 2 = 0 := by omega
      have hm' : m % 2 ≠ 0 := by omega
      have hn' : n % 2 ≠ 0 := by omega
      cases b <;> simp [boolFlipAction, hm', hn', hmn]

private lemma mem_of_boolUnifMeasure_compl_eq_zero {s : Set Bool}
    (hnull : boolUnifMeasure sᶜ = 0) (b : Bool) : b ∈ s := by
  by_contra hb
  have hle : boolUnifMeasure {b} ≤ boolUnifMeasure sᶜ :=
    measure_mono (Set.singleton_subset_iff.mpr hb)
  have hb0 : boolUnifMeasure {b} = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hnull)
  have hhalf_ne : (2⁻¹ : ENNReal) ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  cases b
  · simp [boolUnifMeasure, hhalf_ne] at hb0
  · simp [boolUnifMeasure, hhalf_ne] at hb0

private lemma hasGrowthWindow_discreteExpRate :
    HasGrowthWindow discreteExpRate (fun n ↦ n + 1) 2 4 := by
  refine hasGrowthWindow_iff.mpr ⟨by norm_num, by norm_num, fun n ↦ ⟨le_rfl, ?_, ?_⟩⟩
  · have hdiv : discreteExpRate (n + 1) / discreteExpRate n = Real.exp 1 := by
      rw [discreteExpRate_apply, discreteExpRate_apply, ← Real.exp_sub]; push_cast; ring_nf
    rw [hdiv]
    linarith [Real.add_one_le_exp 1]
  · have hdiv : discreteExpRate (n + 1) / discreteExpRate n = Real.exp 1 := by
      rw [discreteExpRate_apply, discreteExpRate_apply, ← Real.exp_sub]; push_cast; ring_nf
    rw [hdiv]
    have hm : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have hm2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
            mul_le_mul hm hm (by norm_num) (Real.exp_nonneg _)
        _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have h4 := mul_le_mul_of_nonneg_right hm2 (Real.exp_nonneg 1)
    rw [← Real.exp_add] at h4
    norm_num at h4
    linarith

/-- Explicit non-degenerate two-dimensional hyperbolic cocycle `Φ` and genuinely distinct perturbed
cocycle `Ψ ≠ Φ` on `ℝ × ℝ` over an ergodic two-point probability dynamical system `(Bool, θ,
μ_meas)` with coordinate projection `P(x, y) = (x, 0)` (nontrivial stable image and nontrivial
unstable kernel) and `μ_rate = ν_rate = discreteExpRate`, jointly witnessing admissibility,
converse dichotomy, perturbation robustness within the radius `c`, and strong random nonuniform
`(μ, ν)`-dichotomy. -/
theorem joint_2d_hyperbolic_witness :
    ∃ (θ : ℤ → Bool → Bool) (μ_meas : Measure Bool)
      (Φ Ψ : ℕ → ℕ → Bool → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (N : RandomNorm ℝ Bool (ℝ × ℝ)),
      IsMetricDynamicalSystem θ μ_meas ∧ θ 1 false ≠ false ∧
      IsLinearNRDS θ Φ ∧ IsLinearNRDS θ Ψ ∧ Ψ ≠ Φ ∧
      IsGrowthRate discreteExpRate ∧ HasGrowthWindow discreteExpRate (fun n ↦ n + 1) 2 4 ∧
      (∀ n : ℕ, 1 ≤ discreteExpRate n) ∧
      IsIdempotentElem P ∧ ((1, 0) ≠ (0 : ℝ × ℝ) ∧ P (1, 0) = (1, 0)) ∧
      ((0, 1) ≠ (0 : ℝ × ℝ) ∧ P (0, 1) = 0) ∧
      HasMuDichotomy θ μ_meas Φ discreteExpRate N ∧
      (∃ (s₁ : Set Bool) (hs₁ : IsZActionInvariant θ s₁) (_ : μ_meas s₁ᶜ = 0)
         (P₁ : ℕ → ↥s₁ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (C₁ : ℕ → ↥s₁ → ℝ)
         (hC₁ : ∀ (ℓ : ℕ) (ω : ↥s₁), 0 < C₁ ℓ ω),
         IsSkewShiftRV hs₁ C₁ ∧ IsAdmissible hs₁ Φ discreteExpRate N P₁ C₁ hC₁ ∧
         ∃ lam_bg₁ M₁ : ℕ → ↥s₁ → ℝ, HasBoundedGrowthOn hs₁ Φ discreteExpRate N lam_bg₁ M₁) ∧
      (∃ (s : Set Bool) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
        ∃ c : ℕ → ↥s → ℝ, IsSkewShiftRV hs c ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < c ℓ ω) ∧
          (∀ (ℓ : ℕ) (ω : ↥s) (v : ℝ × ℝ),
            N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
              (c ℓ ω / growthRatio discreteExpRate (ℓ + 1)) * N ℓ ω.1 v) ∧
          HasMuDichotomy θ μ_meas Ψ discreteExpRate N) ∧
      HasStrongRandomMuNuDichotomy θ μ_meas Φ discreteExpRate discreteExpRate ∧
      HasStrongRandomMuNuDichotomy θ μ_meas Ψ discreteExpRate discreteExpRate := by
  let θ := boolFlipAction
  let μ_meas := boolUnifMeasure
  have hMDS : IsMetricDynamicalSystem θ μ_meas := isMetricDynamicalSystem_boolFlip
  have hθ := hMDS.zAction
  let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  have hP : IsIdempotentElem P := ContinuousLinearMap.ext fun p ↦ by ext <;> simp [P]
  have hP10 : P (1, 0) = (1, 0) := by ext <;> simp [P]
  have hμ : IsGrowthRate discreteExpRate := isGrowthRateWith_discreteExpRate.isGrowthRate
  have hw : HasGrowthWindow discreteExpRate (fun n ↦ n + 1) 2 4 := hasGrowthWindow_discreteExpRate
  have hexp_ge (n : ℕ) : 1 ≤ discreteExpRate n := by
    rw [discreteExpRate_apply]; exact Real.one_le_exp (Nat.cast_nonneg n)
  let hs_u : IsZActionInvariant θ univ := .univ
  have huniv_null : μ_meas univᶜ = 0 := by rw [compl_univ]; exact measure_empty
  let K1 : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hK1_meas : Measurable (Function.uncurry K1) := measurable_const
  have hK1_ge : ∀ (ℓ : ℕ) (ω : Bool), 1 ≤ K1 ℓ ω := fun _ _ ↦ le_rfl
  let N : RandomNorm ℝ Bool (ℝ × ℝ) := scaledRandomNorm (X := ℝ × ℝ) hK1_meas hK1_ge
  let lam1 : ℕ → ↥(univ : Set Bool) → ℝ := fun _ _ ↦ 1
  have hlam1_rv : IsSkewShiftRV hs_u lam1 := IsSkewShiftRV.const hs_u 1
  have hlam1_pos : ∀ (ℓ : ℕ) (ω : ↥(univ : Set Bool)), 0 < lam1 ℓ ω := fun _ _ ↦ zero_lt_one
  let Φ := prescribedCocycle θ discreteExpRate K1 lam1 P
  have hΦ : IsLinearNRDS θ Φ := isLinearNRDS_prescribedCocycle hθ hμ hK1_meas hK1_ge hlam1_rv hP
  have hd_Φ : HasMuDichotomy θ μ_meas Φ discreteExpRate N :=
    hasMuDichotomy_prescribedCocycle hMDS hμ hK1_meas hK1_ge hlam1_rv hlam1_pos hP
  let Mc : ℝ := max 1 (‖P‖ + ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - P‖)
  have hbg_u : HasBoundedGrowthOn hs_u Φ discreteExpRate N lam1 (fun _ _ ↦ Mc) := by
    refine hasBoundedGrowthOn_iff.mpr ⟨hlam1_rv, hlam1_pos, IsSkewShiftRV.const hs_u Mc,
      fun _ _ ↦ le_max_left 1 _, fun n ℓ ω v ↦ ?_⟩
    rw [scaledRandomNorm_apply, scaledRandomNorm_apply, one_mul, one_mul, prescribedCocycle_apply]
    simp only [K1, lam1, div_self one_ne_zero, one_mul]
    set r_s := (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ (-1 : ℝ)
    set r_u := (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ (1 : ℝ)
    have hru0 : 0 ≤ r_u := Real.rpow_nonneg (hμ.div_pos _ _).le _
    have hrs : r_s ≤ r_u := Real.rpow_le_rpow_of_exponent_le
      (hμ.one_le_div_of_le (Nat.le_add_right ℓ n)) (by norm_num)
    calc ‖r_s • P v + r_u • (v - P v)‖
        ≤ r_s * ‖P v‖ + r_u * ‖(ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) v‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos _ _).le _),
            Real.norm_of_nonneg hru0]; rfl
      _ ≤ r_u * (‖P‖ * ‖v‖) + r_u * (‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - P‖ * ‖v‖) :=
          add_le_add (mul_le_mul hrs (P.le_opNorm v) (norm_nonneg _) hru0)
            (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P).le_opNorm v) hru0)
      _ = (‖P‖ + ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - P‖) * r_u * ‖v‖ := by ring
      _ ≤ Mc * r_u * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) hru0) (norm_nonneg v)
  have hΦ_step_le : ∀ (ℓ : ℕ) (b : Bool) (v : ℝ × ℝ), ‖Φ 1 ℓ b v‖ ≤ Mc * Real.exp 1 * ‖v‖ := by
    intro ℓ b v
    have hb := (hasBoundedGrowthOn_iff.mp hbg_u).2.2.2.2 1 ℓ ⟨b, mem_univ b⟩ v
    have hdiv : discreteExpRate (ℓ + 1) / discreteExpRate ℓ = Real.exp 1 := by
      rw [discreteExpRate_apply, discreteExpRate_apply, Nat.cast_add, Nat.cast_one, Real.exp_add,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    rw [scaledRandomNorm_apply, scaledRandomNorm_apply, hdiv, Real.rpow_one] at hb
    simpa [N, K1, lam1] using hb
  obtain ⟨s₁, hs₁, hfull₁, P₁, _, _, _, C₁, hC₁, hC₁_rv, hadm₁⟩ :=
    muDichotomy_implies_admissible hMDS hΦ hμ hd_Φ
  have hbg₁ := hbg_u.restrict (hs₁ := hs₁) (subset_univ s₁)
  have hd_Φ_conv : HasMuDichotomy θ μ_meas Φ discreteExpRate N :=
    hasMuDichotomy_of_admissible hMDS hΦ hμ hw hfull₁ hC₁_rv hadm₁ hbg₁
  obtain ⟨s, hs, hs_null, c, hc_rv, hc_pos, hrob⟩ :=
    muDichotomy_robustness hMDS hΦ hμ hw hd_Φ_conv huniv_null hbg_u
  have hf_mem : false ∈ s := mem_of_boolUnifMeasure_compl_eq_zero hs_null false
  have ht_mem : true ∈ s := mem_of_boolUnifMeasure_compl_eq_zero hs_null true
  let c_min : ℝ := min (c 0 ⟨false, hf_mem⟩) (c 0 ⟨true, ht_mem⟩)
  have hc_min_pos : 0 < c_min := lt_min (hc_pos 0 ⟨false, hf_mem⟩) (hc_pos 0 ⟨true, ht_mem⟩)
  have hc_ge : ∀ (ℓ : ℕ) (ω : ↥s), c_min ≤ c ℓ ω := fun ℓ ω ↦ by
    rw [hc_rv.invariant.eq_zero_pullback hθ ℓ ω]
    set z := zActionRestrict hs (-(ℓ : ℤ)) ω
    rcases Bool.dichotomy z.1 with hzf | hzt
    · have hz_eq : z = ⟨false, hf_mem⟩ := Subtype.ext hzf
      rw [hz_eq]; exact min_le_left _ _
    · have hz_eq : z = ⟨true, ht_mem⟩ := Subtype.ext hzt
      rw [hz_eq]; exact min_le_right _ _
  have he1_sub_pos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hMc_pos : 0 < Mc := zero_lt_one.trans_le (le_max_left 1 _)
  let δ : ℝ := min (1 / 2) (c_min * (Real.exp 1 - 1) / (2 * (Mc * Real.exp 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    (div_pos (mul_pos hc_min_pos he1_sub_pos)
      (mul_pos zero_lt_two (mul_pos hMc_pos (Real.exp_pos 1))))
  let Ψ : ℕ → ℕ → Bool → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    fun n ℓ ω ↦ Real.exp (-δ * (n : ℝ)) • Φ n ℓ ω
  have hΨ : IsLinearNRDS θ Ψ := isLinearNRDS_iff.mpr
    ⟨fun ℓ v ↦ (((measurable_from_top : Measurable fun n : ℕ ↦ Real.exp (-δ * (n : ℝ))).comp
        measurable_fst).stronglyMeasurable).smul (hΦ.stronglyMeasurable_prod ℓ v),
     fun ℓ ω ↦ ContinuousLinearMap.ext fun v ↦ by simp [Ψ, hΦ.zero_apply],
     fun m n ℓ ω ↦ ContinuousLinearMap.ext fun v ↦ by
       simp only [Ψ, smul_apply, ContinuousLinearMap.comp_apply,
         map_smul, smul_smul, ← hΦ.add_apply, ← Real.exp_add]
       congr 2; push_cast; ring⟩
  have hΨ_ne_Φ : Ψ ≠ Φ := fun hEq ↦ by
    have hval := congrArg Prod.fst
      (DFunLike.congr_fun (congrFun (congrFun (congrFun hEq 1) 0) false) (1, 0))
    simp only [Ψ, Φ, prescribedCocycle_apply, smul_apply, K1, lam1, hP10, sub_self, smul_zero,
      add_zero, Prod.smul_mk, smul_eq_mul, mul_one, Nat.zero_add, discreteExpRate_apply,
      Nat.cast_one, Nat.cast_zero, Real.exp_zero, div_one, div_self one_ne_zero, one_mul,
      Real.rpow_neg_one] at hval
    have hexp_ne : Real.exp (-δ) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
    have hval' : Real.exp (-δ) * (Real.exp 1)⁻¹ = 1 * (Real.exp 1)⁻¹ := by
      simpa [one_mul] using hval
    exact hexp_ne (mul_right_cancel₀ (inv_ne_zero (Real.exp_pos 1).ne') hval')
  have hpert_Ψ : ∀ (ℓ : ℕ) (ω : ↥s) (v : ℝ × ℝ),
      N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
        (c ℓ ω / growthRatio discreteExpRate (ℓ + 1)) * N ℓ ω.1 v := by
    intro ℓ ω v
    have hgrat : growthRatio discreteExpRate (ℓ + 1) = (Real.exp 1 - 1)⁻¹ := by
      rw [growthRatio_def, growthDiff_apply, discreteExpRate_apply, discreteExpRate_apply]
      have h1 : ((ℓ + 1 + 1 : ℕ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2 : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
      rw [h1, h2, Real.exp_add, Real.exp_add]
      have hsub : Real.exp ((ℓ : ℝ) + 1) * Real.exp 1 - Real.exp (ℓ : ℝ) * Real.exp 1 =
          Real.exp (ℓ : ℝ) * Real.exp 1 * (Real.exp 1 - 1) := by
        rw [Real.exp_add]; ring
      rw [hsub, div_mul_eq_div_div, div_self (mul_pos (Real.exp_pos _) (Real.exp_pos 1)).ne',
        one_div]
    have hdiff_v : (Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v = (1 - Real.exp (-δ)) • Φ 1 ℓ ω.1 v := by
      simp [Ψ, sub_smul]
    have h1_sub_nn : 0 ≤ 1 - Real.exp (-δ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h1_sub_le : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
    have hδ_bound : δ * (Mc * Real.exp 1) ≤ c_min * (Real.exp 1 - 1) := by
      have hle : δ ≤ c_min * (Real.exp 1 - 1) / (2 * (Mc * Real.exp 1)) := min_le_right _ _
      have hpos : 0 < Mc * Real.exp 1 := mul_pos hMc_pos (Real.exp_pos 1)
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      have hsimp : c_min * (Real.exp 1 - 1) / (2 * (Mc * Real.exp 1)) * (Mc * Real.exp 1) =
          c_min * (Real.exp 1 - 1) / 2 := by field_simp [hpos.ne']
      rw [hsimp] at hmul
      linarith [mul_pos hc_min_pos he1_sub_pos]
    rw [scaledRandomNorm_apply, scaledRandomNorm_apply]
    simp only [K1, one_mul, hdiff_v, norm_smul, Real.norm_of_nonneg h1_sub_nn, hgrat,
      div_inv_eq_mul]
    calc (1 - Real.exp (-δ)) * ‖Φ 1 ℓ ω.1 v‖
        ≤ δ * (Mc * Real.exp 1 * ‖v‖) :=
          mul_le_mul h1_sub_le (hΦ_step_le ℓ ω.1 v) (norm_nonneg _) hδ_pos.le
      _ = (δ * (Mc * Real.exp 1)) * ‖v‖ := by ring
      _ ≤ (c_min * (Real.exp 1 - 1)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hδ_bound (norm_nonneg v)
      _ ≤ (c ℓ ω * (Real.exp 1 - 1)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hc_ge ℓ ω) he1_sub_pos.le) (norm_nonneg v)
  have hd_Ψ : HasMuDichotomy θ μ_meas Ψ discreteExpRate N := hrob Ψ hΨ hpert_Ψ
  have hN_temp : ∃ barK barEps : ℕ → ↥(univ : Set Bool) → ℝ,
      IsSkewShiftRV hs_u barK ∧ (∀ ℓ ω, 0 < barK ℓ ω) ∧
      IsSkewShiftRV hs_u barEps ∧ (∀ ℓ ω, 0 < barEps ℓ ω) ∧
      ∀ (ℓ : ℕ) (ω : ↥(univ : Set Bool)) (v : ℝ × ℝ),
        ‖v‖ ≤ N ℓ ω.1 v ∧ N ℓ ω.1 v ≤ barK ℓ ω * (discreteExpRate ℓ) ^ (barEps ℓ ω) * ‖v‖ :=
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, IsSkewShiftRV.const hs_u 1, fun _ _ ↦ zero_lt_one,
     IsSkewShiftRV.const hs_u 1, fun _ _ ↦ zero_lt_one, fun ℓ _ v ↦ by
       simp only [N, K1, scaledRandomNorm_apply, one_mul, Real.rpow_one]
       exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg v) (hexp_ge ℓ)⟩⟩
  have hStrong_Φ : HasStrongRandomMuNuDichotomy θ μ_meas Φ discreteExpRate discreteExpRate :=
    (hasStrongRandomMuNuDichotomy_iff_muDichotomy hMDS hΦ hμ hμ hexp_ge).mpr
      ⟨N, hd_Φ_conv, univ, hs_u, huniv_null, hN_temp, ⟨lam1, fun _ _ ↦ Mc, hbg_u⟩⟩
  have hbg_Ψ_u : HasBoundedGrowthOn hs_u Ψ discreteExpRate N lam1 (fun _ _ ↦ Mc) := by
    refine hasBoundedGrowthOn_iff.mpr ⟨hlam1_rv, hlam1_pos, IsSkewShiftRV.const hs_u Mc,
      fun _ _ ↦ le_max_left 1 _, fun n ℓ ω v ↦ ?_⟩
    have hexp_le1 : Real.exp (-δ * (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n))
    have hnorm_Ψ : N (ℓ + n) (zActionRestrict hs_u (n : ℤ) ω).1 (Ψ n ℓ ω.1 v) ≤
        N (ℓ + n) (zActionRestrict hs_u (n : ℤ) ω).1 (Φ n ℓ ω.1 v) := by
      simp only [Ψ, N, K1, scaledRandomNorm_apply, one_mul, smul_apply,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp_le1
    exact hnorm_Ψ.trans ((hasBoundedGrowthOn_iff.mp hbg_u).2.2.2.2 n ℓ ω v)
  have hStrong_Ψ : HasStrongRandomMuNuDichotomy θ μ_meas Ψ discreteExpRate discreteExpRate :=
    (hasStrongRandomMuNuDichotomy_iff_muDichotomy hMDS hΨ hμ hμ hexp_ge).mpr
      ⟨N, hd_Ψ, univ, hs_u, huniv_null, hN_temp, ⟨lam1, fun _ _ ↦ Mc, hbg_Ψ_u⟩⟩
  exact ⟨θ, μ_meas, Φ, Ψ, P, N, hMDS, by decide, hΦ, hΨ, hΨ_ne_Φ, hμ, hw, hexp_ge,
    hP, ⟨by simp, hP10⟩, ⟨by simp, by ext <;> simp [P]⟩, hd_Φ_conv,
    ⟨s₁, hs₁, hfull₁, P₁, C₁, hC₁, hC₁_rv, hadm₁, _, _, hbg₁⟩,
    ⟨s, hs, hs_null, c, hc_rv, hc_pos, hpert_Ψ, hd_Ψ⟩,
    hStrong_Φ, hStrong_Ψ⟩

end Papers.arxiv_2410_13697
