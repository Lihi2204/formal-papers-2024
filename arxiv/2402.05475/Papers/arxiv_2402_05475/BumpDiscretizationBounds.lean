module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.DiscreteWidthLowerBounds
public import Papers.arxiv_2402_05475.BumpJacksonApproximation

import Mathlib.Analysis.MeanInequalities

/-!
# Bump-Synthesis Discretization Lower Bounds for Periodic Multiplier Classes

Push-forward Kolmogorov width lower bounds for `multiplierClassHaar lam β r₁ r₂` (`1 < r₁, r₂ < ∞`)
supporting Section 3 of Alexander Kushpel, *"Optimal linear approximation and isometric
extensions"* (`arXiv:2402.05475v1`), proved under standard Lean axioms:

1. `pairedVec` and `pairedBumpCoordCLM`: anti-paired bump coefficient vector with zero mean and
   explicit continuous linear coordinate extraction `CircleHaarLp r₂ →L[ℝ] PiLp s (Fin K)`.
2. `exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_of_le`: Gluskin–Maiorov discretization
   lower bound for `1 < r₁ ≤ r₂ < ∞` at `K = ⌈4 * n ^ (max r₂ 2 / 2)⌉`.
3. `exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_freqLinear`: Schläfli sign-pattern
   discretization lower bound `c * lam (C₀ * n) ≤ kolmogorovWidth ℝ (multiplierClassHaar ...) n`
   for all `1 < r₁, r₂ < ∞`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

local instance instFactPosTwoPiBumpDisc : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Anti-Paired Bump Vectors and Moment Identities -/

section PairedBumpVectors

/-- Anti-paired bump vector sending `2 * i ↦ d i` and `2 * i + 1 ↦ -d i`, ensuring zero mean
for `AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)`. -/
def pairedVec {K : ℕ} (d : Fin K → ℝ) : Fin (2 * K) → ℝ :=
  fun j ↦ if j.1 % 2 = 0 then d ⟨j.1 / 2, by omega⟩ else -d ⟨j.1 / 2, by omega⟩

@[simp]
theorem pairedVec_two_mul {K : ℕ} (d : Fin K → ℝ) (i : Fin K) :
    pairedVec d ⟨2 * i.1, by omega⟩ = d i := by
  simp [pairedVec]

@[simp]
theorem pairedVec_two_mul_add_one {K : ℕ} (d : Fin K → ℝ) (i : Fin K) :
    pairedVec d ⟨2 * i.1 + 1, by omega⟩ = -d i := by
  have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
  have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
  simp [pairedVec, hmod, hdiv]

private def finProdTwoEquiv (K : ℕ) : Fin K × Fin 2 ≃ Fin (2 * K) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun j := (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
  left_inv p := by
    ext
    · change (2 * p.1.1 + p.2.1) / 2 = p.1.1; omega
    · change (2 * p.1.1 + p.2.1) % 2 = p.2.1; omega
  right_inv j := by ext; simp only; omega

/-- Exact `ℓ^r` norm formula for `pairedVec d` (`1 ≤ r ≤ ∞`). -/
theorem norm_toLp_pairedVec {K : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] (d : Fin K → ℝ) :
    ‖WithLp.toLp r (pairedVec d)‖ =
      (if r = ∞ then 1 else (2 : ℝ) ^ (1 / r.toReal)) * ‖WithLp.toLp r d‖ := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : WithLp.toLp r (pairedVec d) = 0 := by ext j; exact Fin.elim0 j
    have h2 : WithLp.toLp r d = 0 := by ext i; exact Fin.elim0 i
    rw [h1, h2, norm_zero, mul_zero]
  · let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    let _ : Nonempty (Fin (2 * K)) := ⟨⟨0, by omega⟩⟩
    rcases eq_or_ne r ∞ with rfl | hr_top
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, PiLp.norm_eq_ciSup,
        PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun i ↦ ?_)
      · by_cases hj : j.1 % 2 = 0
        · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨j.1 / 2, by omega⟩ ?_
          simp [pairedVec, hj]
        · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨j.1 / 2, by omega⟩ ?_
          simp [pairedVec, hj]
      · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨2 * i.1, by omega⟩ ?_
        simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_top]
      have hr_pos : 0 < r.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr_top
      rw [PiLp.norm_eq_sum hr_pos, PiLp.norm_eq_sum hr_pos]
      have hsum : ∑ j : Fin (2 * K), ‖pairedVec d j‖ ^ r.toReal =
          2 * ∑ i : Fin K, ‖d i‖ ^ r.toReal := by
        rw [← (finProdTwoEquiv K).sum_comp]
        simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, finProdTwoEquiv]
        simp only [Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one, pairedVec_two_mul,
          pairedVec_two_mul_add_one, norm_neg, ← two_mul, Finset.mul_sum]
      rw [hsum, Real.mul_rpow zero_le_two
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

/-- Haar `rpow`-moment identity for `AddCircle.periodicBump M j` (`1 ≤ M`, `1 ≤ p`). -/
theorem integral_periodicBump_rpow {M : ℕ} (hM : 1 ≤ M) (j : Fin M) {p : ℝ≥0} (hp : 1 ≤ p) :
    ∫ x : AddCircle (2 * Real.pi),
        (AddCircle.periodicBump M j x) ^ (p : ℝ) ∂AddCircle.haarAddCircle =
      AddCircle.unitBumpMoment p * (M : ℝ)⁻¹ := by
  let c : Fin M → ℝ := Pi.single j 1
  have hc_norm : ‖WithLp.toLp (p : ℝ≥0∞) c‖ = 1 := by
    let _ : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
    rw [show WithLp.toLp (p : ℝ≥0∞) c = PiLp.single (p : ℝ≥0∞) j (1 : ℝ) from rfl,
      PiLp.norm_single, norm_one]
  have hsyn : AddCircle.periodicBumpSynthesis M c = AddCircle.periodicBump M j := by
    ext x
    rw [AddCircle.periodicBumpSynthesis_apply, Finset.sum_eq_single j]
    · simp [c]
    · intro k _ hkj; simp [c, Pi.single_eq_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hel := AddCircle.eLpNorm_periodicBumpSynthesis hM hp c
  rw [hsyn, hc_norm, mul_one] at hel
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  have hmem : MemLp (AddCircle.periodicBump M j) (p : ℝ≥0∞) AddCircle.haarAddCircle :=
    (AddCircle.continuous_periodicBump M j).memLp_of_hasCompactSupport (.of_compactSpace _)
  have htoReal : (eLpNorm (AddCircle.periodicBump M j) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal =
      AddCircle.unitBumpMoment p ^ (1 / (p : ℝ)) * (M : ℝ) ^ (-(1 : ℝ) / p) := by
    rw [hel, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg
      (lt_of_lt_of_le (by norm_num) (AddCircle.quarter_le_unitBumpMoment hp)).le _)
      (Real.rpow_nonneg (Nat.cast_nonneg M) _))]
  have heval : (eLpNorm (AddCircle.periodicBump M j) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal ^
      (p : ℝ) =
      ∫ x : AddCircle (2 * Real.pi),
        (AddCircle.periodicBump M j x) ^ (p : ℝ) ∂AddCircle.haarAddCircle := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (AddCircle.periodicBump_nonneg M j x)]
  rw [← heval, htoReal]
  have hmom_nn : 0 ≤ AddCircle.unitBumpMoment p :=
    (lt_of_lt_of_le (by norm_num) (AddCircle.quarter_le_unitBumpMoment hp)).le
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Real.mul_rpow (Real.rpow_nonneg hmom_nn _) (Real.rpow_nonneg hMp.le _),
    ← Real.rpow_mul hmom_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hMp.le, neg_div, neg_mul, one_div_mul_cancel hp_pos.ne', Real.rpow_neg_one]

/-- Exact Haar integral of a single periodic bump `AddCircle.periodicBump M j` (`1 ≤ M`). -/
theorem integral_periodicBump {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    ∫ x : AddCircle (2 * Real.pi),
        AddCircle.periodicBump M j x ∂AddCircle.haarAddCircle =
      AddCircle.unitBumpMoment 1 * (M : ℝ)⁻¹ := by
  simpa using integral_periodicBump_rpow hM j (p := 1) le_rfl

/-- Exact Haar $L^2$-squared integral of `AddCircle.periodicBump M j` (`1 ≤ M`). -/
theorem integral_periodicBump_sq {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    ∫ x : AddCircle (2 * Real.pi),
        (AddCircle.periodicBump M j x) ^ 2 ∂AddCircle.haarAddCircle =
      AddCircle.unitBumpMoment 2 * (M : ℝ)⁻¹ := by
  have h := integral_periodicBump_rpow hM j (p := 2) (by norm_num)
  simpa using h

/-- The zeroth real cosine Fourier coefficient of `AddCircle.periodicBumpSynthesis (2 * K)
(pairedVec d)` vanishes for every `d : Fin K → ℝ`. -/
theorem realCosCoeff_periodicBumpSynthesis_pairedVec_zero {K : ℕ} (d : Fin K → ℝ) :
    AddCircle.realCosCoeff (AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)) 0 = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hsyn0 : AddCircle.periodicBumpSynthesis (2 * 0) (pairedVec d) = 0 := by
      ext x; simp
    rw [hsyn0, AddCircle.realCosCoeff_zero_fun]
  · have hcos0 : AddCircle.realFourierCos (2 * Real.pi) 0 = 1 := by
      ext x; simp [AddCircle.realFourierCos_apply]
    have hcont : Continuous (AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)) :=
      AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)
    rw [realCosCoeff_eq_two_mul_integral
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)) 0, hcos0]
    simp only [ContinuousMap.coe_one, Pi.one_apply, mul_one,
      AddCircle.periodicBumpSynthesis_def]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((AddCircle.continuous_periodicBump (2 * K) j).const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)]
    have hsum0 : ∑ j : Fin (2 * K), pairedVec d j = 0 := by
      rw [← (finProdTwoEquiv K).sum_comp]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, finProdTwoEquiv]
      simp
    simp_rw [integral_const_mul, integral_periodicBump (by omega : 1 ≤ 2 * K), ← Finset.sum_mul,
      hsum0, zero_mul, mul_zero]

end PairedBumpVectors

/-! ### 2. Continuous Linear Coordinate Extraction `CircleHaarLp r₂ →L[ℝ] PiLp s (Fin K)` -/

section PairedBumpCoord

/-- Anti-paired bump test function `b_{2i} - b_{2i+1}` on `AddCircle (2 * Real.pi)`. -/
def pairedBumpDiff {K : ℕ} (i : Fin K) (x : AddCircle (2 * Real.pi)) : ℝ :=
  AddCircle.periodicBump (2 * K) ⟨2 * i.1, by omega⟩ x -
    AddCircle.periodicBump (2 * K) ⟨2 * i.1 + 1, by omega⟩ x

@[fun_prop]
theorem continuous_pairedBumpDiff {K : ℕ} (i : Fin K) : Continuous (pairedBumpDiff i) :=
  (AddCircle.continuous_periodicBump (2 * K) _).sub
    (AddCircle.continuous_periodicBump (2 * K) _)

private lemma abs_pairedBumpDiff {K : ℕ} (i : Fin K) (x : AddCircle (2 * Real.pi)) :
    |pairedBumpDiff i x| =
      AddCircle.periodicBump (2 * K) ⟨2 * i.1, by omega⟩ x +
        AddCircle.periodicBump (2 * K) ⟨2 * i.1 + 1, by omega⟩ x := by
  have hdisj := AddCircle.periodicBump_disjoint (2 * K)
    (j₁ := ⟨2 * i.1, by omega⟩) (j₂ := ⟨2 * i.1 + 1, by omega⟩)
    (by simp [Fin.ext_iff]) x
  have h1 := AddCircle.periodicBump_nonneg (2 * K) ⟨2 * i.1, by omega⟩ x
  have h2 := AddCircle.periodicBump_nonneg (2 * K) ⟨2 * i.1 + 1, by omega⟩ x
  rcases mul_eq_zero.mp hdisj with ha | hb
  · rw [pairedBumpDiff, ha, zero_sub, abs_neg, abs_of_nonneg h2, zero_add]
  · rw [pairedBumpDiff, hb, sub_zero, abs_of_nonneg h1, add_zero]

private lemma abs_pairedBumpDiff_le_one {K : ℕ} (i : Fin K) (x : AddCircle (2 * Real.pi)) :
    |pairedBumpDiff i x| ≤ 1 := by
  rw [abs_pairedBumpDiff]
  have hdisj := AddCircle.periodicBump_disjoint (2 * K)
    (j₁ := ⟨2 * i.1, by omega⟩) (j₂ := ⟨2 * i.1 + 1, by omega⟩)
    (by simp [Fin.ext_iff]) x
  rcases mul_eq_zero.mp hdisj with ha | hb
  · rw [ha, zero_add]; exact AddCircle.periodicBump_le_one _ _ _
  · rw [hb, add_zero]; exact AddCircle.periodicBump_le_one _ _ _

private lemma sum_abs_pairedBumpDiff_le_one {K : ℕ} (x : AddCircle (2 * Real.pi)) :
    ∑ i : Fin K, |pairedBumpDiff i x| ≤ 1 := by
  have hsum : ∑ i : Fin K, |pairedBumpDiff i x| =
      ∑ j : Fin (2 * K), AddCircle.periodicBump (2 * K) j x := by
    simp_rw [abs_pairedBumpDiff]
    rw [← (finProdTwoEquiv K).sum_comp]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, finProdTwoEquiv]
    rfl
  rw [hsum]
  by_cases hex : ∃ j₀ : Fin (2 * K), AddCircle.periodicBump (2 * K) j₀ x ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    have hother (j : Fin (2 * K)) (hjj₀ : j ≠ j₀) :
        AddCircle.periodicBump (2 * K) j x = 0 :=
      (mul_eq_zero.mp (AddCircle.periodicBump_disjoint (2 * K) hjj₀ x)).resolve_right hj₀
    rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ hother j hjj₀)
      (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]
    exact AddCircle.periodicBump_le_one _ _ _
  · push Not at hex
    simp [hex]

private lemma integral_abs_pairedBumpDiff_le {K : ℕ} (hK : 1 ≤ K) (i : Fin K) :
    ∫ x : AddCircle (2 * Real.pi), |pairedBumpDiff i x| ∂AddCircle.haarAddCircle ≤ (K : ℝ)⁻¹ := by
  simp_rw [abs_pairedBumpDiff]
  rw [integral_add
    ((AddCircle.continuous_periodicBump (2 * K) _).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((AddCircle.continuous_periodicBump (2 * K) _).integrable_of_hasCompactSupport
      (.of_compactSpace _)),
    integral_periodicBump (by omega : 1 ≤ 2 * K),
    integral_periodicBump (by omega : 1 ≤ 2 * K)]
  have hmom : AddCircle.unitBumpMoment 1 ≤ 1 / 2 := AddCircle.unitBumpMoment_le_half le_rfl
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have heq : AddCircle.unitBumpMoment 1 * ((2 * K : ℕ) : ℝ)⁻¹ +
      AddCircle.unitBumpMoment 1 * ((2 * K : ℕ) : ℝ)⁻¹ =
      AddCircle.unitBumpMoment 1 * (K : ℝ)⁻¹ := by
    push_cast; field_simp [hKp.ne']; ring
  rw [heq]
  calc AddCircle.unitBumpMoment 1 * (K : ℝ)⁻¹
      ≤ (1 / 2 : ℝ) * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hmom (by positivity)
    _ ≤ 1 * (K : ℝ)⁻¹ := by gcongr; norm_num
    _ = (K : ℝ)⁻¹ := one_mul _

private lemma pairedBumpCoord_raw_L1_bound (K : ℕ) (hK : 1 ≤ K) {r₂ : ℝ≥0∞}
    [hr₂ : Fact (1 ≤ r₂)] (f : CircleHaarLp r₂) :
    ∑ i : Fin K, |((K : ℝ) / AddCircle.unitBumpMoment 2) *
        ∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ≤
      4 * (K : ℝ) * ‖f‖ := by
  have hmom_pos : (0 : ℝ) < AddCircle.unitBumpMoment 2 :=
    lt_of_lt_of_le (by norm_num) (AddCircle.quarter_le_unitBumpMoment (by norm_num))
  have hmom_ge : (1 / 4 : ℝ) ≤ AddCircle.unitBumpMoment 2 :=
    AddCircle.quarter_le_unitBumpMoment (by norm_num)
  have hf_int : Integrable (f : AddCircle (2 * Real.pi) → ℝ) AddCircle.haarAddCircle :=
    (Lp.memLp f).integrable hr₂.out
  have hterm (i : Fin K) :
      |∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ≤
        ∫ x : AddCircle (2 * Real.pi), |f x| * |pairedBumpDiff i x| ∂AddCircle.haarAddCircle := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
  have hsum_le :
      ∑ i : Fin K, |∫ x : AddCircle (2 * Real.pi),
          f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ≤
        ∫ x : AddCircle (2 * Real.pi), |f x| ∂AddCircle.haarAddCircle := by
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      hf_int.abs.mul_bdd (continuous_pairedBumpDiff i).abs.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_pairedBumpDiff_le_one i x)]
    refine integral_mono ?_ hf_int.abs fun x ↦ ?_
    · exact (integrable_finsetSum _ fun i _ ↦
        hf_int.abs.mul_bdd (continuous_pairedBumpDiff i).abs.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_pairedBumpDiff_le_one i y))
    · simp only [← Finset.mul_sum]
      exact mul_le_of_le_one_right (abs_nonneg _) (sum_abs_pairedBumpDiff_le_one x)
  have hf_L1 : ∫ x : AddCircle (2 * Real.pi), |f x| ∂AddCircle.haarAddCircle ≤ ‖f‖ := by
    have he := eLpNorm_le_eLpNorm_of_exponent_le (f := (f : AddCircle (2 * Real.pi) → ℝ))
      (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) hr₂.out
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf_int] at he
    have htoReal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) he
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at htoReal
    simpa [Real.norm_eq_abs] using htoReal
  have hcoeff : (K : ℝ) / AddCircle.unitBumpMoment 2 ≤ 4 * (K : ℝ) := by
    rw [div_le_iff₀ hmom_pos]; nlinarith [hmom_ge, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  calc ∑ i : Fin K, |((K : ℝ) / AddCircle.unitBumpMoment 2) *
          ∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle|
      = ((K : ℝ) / AddCircle.unitBumpMoment 2) * ∑ i : Fin K,
          |∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| := by
        simp_rw [abs_mul, abs_of_pos (div_pos (Nat.cast_pos.mpr hK) hmom_pos), ← Finset.mul_sum]
    _ ≤ (4 * (K : ℝ)) * ‖f‖ :=
        mul_le_mul hcoeff (hsum_le.trans hf_L1)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)

/-- Continuous linear coordinate extractor `CircleHaarLp r₂ →L[ℝ] PiLp s (fun _ : Fin K ↦ ℝ)`
left-inverting anti-paired periodic bump syntheses
`d ↦ periodicBumpSynthesis (2 * K) (pairedVec d)`. -/
def pairedBumpCoordCLM (K : ℕ) (hK : 1 ≤ K) (r₂ s : ℝ≥0∞) [hr₂ : Fact (1 ≤ r₂)]
    [hs : Fact (1 ≤ s)] : CircleHaarLp r₂ →L[ℝ] PiLp s (fun _ : Fin K ↦ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp s fun i : Fin K ↦
        ((K : ℝ) / AddCircle.unitBumpMoment 2) *
          ∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle
      map_add' := fun f g ↦ by
        ext i
        have hf_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ f x * pairedBumpDiff i x)
            AddCircle.haarAddCircle :=
          ((Lp.memLp f).integrable hr₂.out).mul_bdd
            (continuous_pairedBumpDiff i).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_pairedBumpDiff_le_one i x)
        have hg_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ g x * pairedBumpDiff i x)
            AddCircle.haarAddCircle :=
          ((Lp.memLp g).integrable hr₂.out).mul_bdd
            (continuous_pairedBumpDiff i).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_pairedBumpDiff_le_one i x)
        have hae : (fun x : AddCircle (2 * Real.pi) ↦ (f + g) x * pairedBumpDiff i x) =ᵐ[
            AddCircle.haarAddCircle]
            fun x ↦ f x * pairedBumpDiff i x + g x * pairedBumpDiff i x := by
          filter_upwards [Lp.coeFn_add f g] with x hx
          rw [hx, Pi.add_apply, add_mul]
        simp only [PiLp.add_apply]
        rw [integral_congr_ae hae, integral_add hf_int hg_int, mul_add]
      map_smul' := fun c f ↦ by
        ext i
        have hae : (fun x : AddCircle (2 * Real.pi) ↦ (c • f) x * pairedBumpDiff i x) =ᵐ[
            AddCircle.haarAddCircle]
            fun x ↦ c * (f x * pairedBumpDiff i x) := by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul]; ring }
    (4 * (K : ℝ)) fun f ↦ by
      let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      let v : Fin K → ℝ := fun i ↦
        ((K : ℝ) / AddCircle.unitBumpMoment 2) *
          ∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle
      have hid : PiLp.idCLM ℝ (Fin K) 1 s (WithLp.toLp 1 v) = WithLp.toLp s v := by
        ext j; rw [PiLp.idCLM_apply]
      have hv : ‖WithLp.toLp s v‖ ≤ ‖WithLp.toLp 1 v‖ := by
        rw [← hid]
        exact ((PiLp.idCLM ℝ (Fin K) 1 s).le_opNorm (WithLp.toLp 1 v)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (by rw [PiLp.norm_idCLM_of_le hs.out]))
      refine hv.trans ?_
      rw [PiLp.norm_eq_of_L1]
      simpa only [Real.norm_eq_abs, v] using pairedBumpCoord_raw_L1_bound K hK f

/-- Unapplied coordinate evaluation formula for `pairedBumpCoordCLM`. -/
@[simp]
theorem pairedBumpCoordCLM_apply (K : ℕ) (hK : 1 ≤ K) (r₂ s : ℝ≥0∞) [Fact (1 ≤ r₂)]
    [Fact (1 ≤ s)] (f : CircleHaarLp r₂) (i : Fin K) :
    pairedBumpCoordCLM K hK r₂ s f i =
      ((K : ℝ) / AddCircle.unitBumpMoment 2) *
        ∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle := by
  simp [pairedBumpCoordCLM]

/-- Left-inverse property: `pairedBumpCoordCLM K hK r₂ s` recovers `WithLp.toLp s d` from the
anti-paired periodic bump synthesis `periodicBumpSynthesis (2 * K) (pairedVec d)`. -/
theorem pairedBumpCoordCLM_periodicBumpSynthesis_pairedVec {K : ℕ} (hK : 1 ≤ K)
    (r₂ s : ℝ≥0∞) [Fact (1 ≤ r₂)] [Fact (1 ≤ s)] (d : Fin K → ℝ) :
    pairedBumpCoordCLM K hK r₂ s
        (ContinuousMap.toLp r₂ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
          ⟨AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d),
            AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩) =
      WithLp.toLp s d := by
  ext i
  rw [pairedBumpCoordCLM_apply, PiLp.toLp_apply]
  let g : AddCircle (2 * Real.pi) → ℝ := AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)
  have hae : (fun x : AddCircle (2 * Real.pi) ↦
      (ContinuousMap.toLp r₂ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩) x *
        pairedBumpDiff i x) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ g x * pairedBumpDiff i x := by
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₂) AddCircle.haarAddCircle
      ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩] with x hx
    rw [hx]; rfl
  rw [integral_congr_ae hae]
  let j₀ : Fin (2 * K) := ⟨2 * i.1, by omega⟩
  let j₁ : Fin (2 * K) := ⟨2 * i.1 + 1, by omega⟩
  have hprod (x : AddCircle (2 * Real.pi)) :
      g x * pairedBumpDiff i x =
        d i * (AddCircle.periodicBump (2 * K) j₀ x) ^ 2 +
          d i * (AddCircle.periodicBump (2 * K) j₁ x) ^ 2 := by
    have hsum1 : g x * AddCircle.periodicBump (2 * K) j₀ x =
        d i * (AddCircle.periodicBump (2 * K) j₀ x) ^ 2 := by
      rw [show g x = ∑ j : Fin (2 * K), pairedVec d j * AddCircle.periodicBump (2 * K) j x from
        AddCircle.periodicBumpSynthesis_apply _ _ _, Finset.sum_mul, Finset.sum_eq_single j₀]
      · simp [j₀, sq]; ring
      · intro j _ hjj₀
        rw [mul_assoc, AddCircle.periodicBump_disjoint (2 * K) hjj₀ x, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    have hsum2 : g x * AddCircle.periodicBump (2 * K) j₁ x =
        (-d i) * (AddCircle.periodicBump (2 * K) j₁ x) ^ 2 := by
      rw [show g x = ∑ j : Fin (2 * K), pairedVec d j * AddCircle.periodicBump (2 * K) j x from
        AddCircle.periodicBumpSynthesis_apply _ _ _, Finset.sum_mul, Finset.sum_eq_single j₁]
      · simp [j₁, sq]; ring
      · intro j _ hjj₁
        rw [mul_assoc, AddCircle.periodicBump_disjoint (2 * K) hjj₁ x, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ j₁))
    change g x * (AddCircle.periodicBump (2 * K) j₀ x - AddCircle.periodicBump (2 * K) j₁ x) = _
    rw [mul_sub, hsum1, hsum2]; ring
  simp_rw [hprod]
  have hint0 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      d i * (AddCircle.periodicBump (2 * K) j₀ x) ^ 2) AddCircle.haarAddCircle :=
    (continuous_const.mul ((AddCircle.continuous_periodicBump (2 * K) j₀).pow 2))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      d i * (AddCircle.periodicBump (2 * K) j₁ x) ^ 2) AddCircle.haarAddCircle :=
    (continuous_const.mul ((AddCircle.continuous_periodicBump (2 * K) j₁).pow 2))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add hint0 hint1, integral_const_mul, integral_const_mul,
    integral_periodicBump_sq (by omega : 1 ≤ 2 * K) j₀,
    integral_periodicBump_sq (by omega : 1 ≤ 2 * K) j₁]
  have hmom_ne : AddCircle.unitBumpMoment 2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (AddCircle.quarter_le_unitBumpMoment (by norm_num))).ne'
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  push_cast; field_simp [hmom_ne, hK_ne]; ring

/-- Operator-norm bound `‖pairedBumpCoordCLM K hK r₂ 1‖ ≤ 4 * K` for all `1 ≤ r₂ ≤ ∞`. -/
theorem norm_pairedBumpCoordCLM_one_le {K : ℕ} (hK : 1 ≤ K) (r₂ : ℝ≥0∞) [Fact (1 ≤ r₂)] :
    ‖pairedBumpCoordCLM K hK r₂ 1‖ ≤ 4 * (K : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Operator-norm bound `‖pairedBumpCoordCLM K hK r₂ r₂‖ ≤ 4 * K ^ (1 / r₂)` for `1 ≤ r₂ < ∞`. -/
theorem norm_pairedBumpCoordCLM_self_le {K : ℕ} (hK : 1 ≤ K) (r₂ : ℝ≥0∞)
    [hr₂ : Fact (1 ≤ r₂)] (hr₂_top : r₂ ≠ ∞) :
    ‖pairedBumpCoordCLM K hK r₂ r₂‖ ≤ 4 * (K : ℝ) ^ (1 / r₂.toReal) := by
  rcases eq_or_lt_of_le hr₂.out with rfl | hr₂_gt
  · simpa using norm_pairedBumpCoordCLM_one_le hK 1
  · have hp1 : 1 < r₂.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr₂_top).mpr hr₂_gt
    have hp_pos : 0 < r₂.toReal := zero_lt_one.trans hp1
    have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hmom_pos : 0 < AddCircle.unitBumpMoment 2 :=
      lt_of_lt_of_le (by norm_num) (AddCircle.quarter_le_unitBumpMoment (by norm_num))
    have hmom_ge : (1 / 4 : ℝ) ≤ AddCircle.unitBumpMoment 2 :=
      AddCircle.quarter_le_unitBumpMoment (by norm_num)
    let q : ℝ := r₂.toReal / (r₂.toReal - 1)
    have hconj : r₂.toReal.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp [q]; field_simp [sub_ne_zero.mpr hp1.ne', hp_pos.ne']; ring⟩
    have hq_pos : 0 < q := hconj.symm.pos
    have hp_eq : ENNReal.ofReal r₂.toReal = r₂ := ENNReal.ofReal_toReal hr₂_top
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hf_int_pow : Integrable (fun x : AddCircle (2 * Real.pi) ↦ |f x| ^ r₂.toReal)
        AddCircle.haarAddCircle := by
      simpa only [Real.norm_eq_abs] using
        (Lp.memLp f).integrable_norm_rpow (zero_lt_one.trans hr₂_gt).ne' hr₂_top
    have hf_norm_pow :
        ∫ x : AddCircle (2 * Real.pi), |f x| ^ r₂.toReal ∂AddCircle.haarAddCircle =
          ‖f‖ ^ r₂.toReal := by
      have hp_ne : r₂ ≠ 0 := (zero_lt_one.trans hr₂_gt).ne'
      have h1 : ‖f‖ =
          (eLpNorm (f : AddCircle (2 * Real.pi) → ℝ) r₂ AddCircle.haarAddCircle).toReal :=
        Lp.norm_def f
      rw [(Lp.memLp f).eLpNorm_eq_integral_rpow_norm hp_ne hr₂_top] at h1
      have hint_nn :
          0 ≤ ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ^ r₂.toReal ∂AddCircle.haarAddCircle :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)] at h1
      have h2 := congrArg (fun z : ℝ ↦ z ^ r₂.toReal) h1
      rw [← Real.rpow_mul hint_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at h2
      simpa only [Real.norm_eq_abs] using h2.symm
    have hcoord_pow (i : Fin K) :
        |∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ^
            r₂.toReal ≤
          (∫ x : AddCircle (2 * Real.pi), |f x| ^ r₂.toReal * |pairedBumpDiff i x|
              ∂AddCircle.haarAddCircle) *
            ((K : ℝ)⁻¹) ^ (r₂.toReal - 1) := by
      let F : AddCircle (2 * Real.pi) → ℝ :=
        fun x ↦ |f x| * |pairedBumpDiff i x| ^ (1 / r₂.toReal)
      let G : AddCircle (2 * Real.pi) → ℝ := fun x ↦ |pairedBumpDiff i x| ^ (1 / q)
      have hFG (x : AddCircle (2 * Real.pi)) : |f x| * |pairedBumpDiff i x| = F x * G x := by
        by_cases hx : |pairedBumpDiff i x| = 0
        · simp [F, G, hx, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
        · have hx_pos : 0 < |pairedBumpDiff i x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
          dsimp [F, G]
          rw [mul_assoc, ← Real.rpow_add hx_pos, one_div, one_div, hconj.inv_add_inv_eq_one,
            Real.rpow_one]
      have hF_meas : AEStronglyMeasurable F AddCircle.haarAddCircle :=
        (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
          (((continuous_pairedBumpDiff i).abs).rpow_const fun _ ↦
            Or.inr (one_div_pos.mpr hp_pos).le).aestronglyMeasurable
      have hF_mem : MemLp F (ENNReal.ofReal r₂.toReal) AddCircle.haarAddCircle := by
        rw [hp_eq]
        refine (Lp.memLp f).mono hF_meas (Eventually.of_forall fun x ↦ ?_)
        change ‖F x‖ ≤ ‖f x‖
        dsimp [F]
        simp only [abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (Real.rpow_le_one (abs_nonneg _) (abs_pairedBumpDiff_le_one i x) (by positivity))
      have hG_mem : MemLp G (ENNReal.ofReal q) AddCircle.haarAddCircle :=
        (((continuous_pairedBumpDiff i).abs).rpow_const fun _ ↦
          Or.inr (one_div_pos.mpr hq_pos).le).memLp_of_hasCompactSupport (.of_compactSpace _)
      have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (abs_nonneg _) _))
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hF_mem hG_mem
      have hFp :
          (fun x : AddCircle (2 * Real.pi) ↦ F x ^ r₂.toReal) =
            fun x ↦ |f x| ^ r₂.toReal * |pairedBumpDiff i x| := funext fun x ↦ by
        dsimp [F]
        rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hGq :
          (fun x : AddCircle (2 * Real.pi) ↦ G x ^ q) =
            fun x ↦ |pairedBumpDiff i x| := funext fun x ↦ by
        dsimp [G]
        rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hint_abs :
          |∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ≤
            (∫ x : AddCircle (2 * Real.pi), |f x| ^ r₂.toReal * |pairedBumpDiff i x|
                ∂AddCircle.haarAddCircle) ^ (1 / r₂.toReal) *
              (∫ x : AddCircle (2 * Real.pi), |pairedBumpDiff i x|
                ∂AddCircle.haarAddCircle) ^ (1 / q) := by
        calc |∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle|
            = ‖∫ x : AddCircle (2 * Real.pi), f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ x : AddCircle (2 * Real.pi), ‖f x * pairedBumpDiff i x‖
                ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
          _ = ∫ x : AddCircle (2 * Real.pi), F x * G x ∂AddCircle.haarAddCircle := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only; rw [Real.norm_eq_abs, abs_mul, hFG x]
          _ ≤ (∫ x : AddCircle (2 * Real.pi), F x ^ r₂.toReal ∂AddCircle.haarAddCircle) ^
                (1 / r₂.toReal) *
              (∫ x : AddCircle (2 * Real.pi), G x ^ q ∂AddCircle.haarAddCircle) ^ (1 / q) :=
              hhold
          _ = (∫ x : AddCircle (2 * Real.pi), |f x| ^ r₂.toReal * |pairedBumpDiff i x|
                ∂AddCircle.haarAddCircle) ^ (1 / r₂.toReal) *
              (∫ x : AddCircle (2 * Real.pi), |pairedBumpDiff i x|
                ∂AddCircle.haarAddCircle) ^ (1 / q) := by rw [hFp, hGq]
      have hrpow := Real.rpow_le_rpow (abs_nonneg _) hint_abs hp_pos.le
      have hInt1_nn :
          0 ≤ ∫ x : AddCircle (2 * Real.pi), |f x| ^ r₂.toReal * |pairedBumpDiff i x|
            ∂AddCircle.haarAddCircle :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
      have hInt2_nn : 0 ≤ ∫ x : AddCircle (2 * Real.pi), |pairedBumpDiff i x|
          ∂AddCircle.haarAddCircle :=
        integral_nonneg fun _ ↦ abs_nonneg _
      rw [Real.mul_rpow (Real.rpow_nonneg hInt1_nn _) (Real.rpow_nonneg hInt2_nn _),
        ← Real.rpow_mul hInt1_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hInt2_nn,
        show (1 / q) * r₂.toReal = r₂.toReal - 1 by
          have := hconj.inv_add_inv_eq_one
          rw [one_div]
          have hqp : q⁻¹ = 1 - r₂.toReal⁻¹ := by linarith
          rw [hqp, sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne']] at hrpow
      refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ hInt1_nn)
      exact Real.rpow_le_rpow hInt2_nn (integral_abs_pairedBumpDiff_le hK i) (sub_nonneg.mpr hp1.le)
    have hsum_pow :
        ∑ i : Fin K, |∫ x : AddCircle (2 * Real.pi),
            f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ^ r₂.toReal ≤
          ‖f‖ ^ r₂.toReal * ((K : ℝ)⁻¹) ^ (r₂.toReal - 1) := by
      calc ∑ i : Fin K, |∫ x : AddCircle (2 * Real.pi),
              f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ^ r₂.toReal
          ≤ ∑ i : Fin K, (∫ x : AddCircle (2 * Real.pi), |f x| ^ r₂.toReal * |pairedBumpDiff i x|
              ∂AddCircle.haarAddCircle) * ((K : ℝ)⁻¹) ^ (r₂.toReal - 1) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_pow i
        _ = (∑ i : Fin K, ∫ x : AddCircle (2 * Real.pi),
              |f x| ^ r₂.toReal * |pairedBumpDiff i x| ∂AddCircle.haarAddCircle) *
              ((K : ℝ)⁻¹) ^ (r₂.toReal - 1) := by
            rw [← Finset.sum_mul]
        _ ≤ ‖f‖ ^ r₂.toReal * ((K : ℝ)⁻¹) ^ (r₂.toReal - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
            rw [← integral_finsetSum Finset.univ fun i _ ↦
              hf_int_pow.mul_bdd (continuous_pairedBumpDiff i).abs.aestronglyMeasurable
                (ae_of_all _ fun x ↦ by
                  rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_pairedBumpDiff_le_one i x),
              ← hf_norm_pow]
            refine integral_mono ?_ hf_int_pow fun x ↦ ?_
            · exact (integrable_finsetSum _ fun i _ ↦
                hf_int_pow.mul_bdd (continuous_pairedBumpDiff i).abs.aestronglyMeasurable
                  (ae_of_all _ fun y ↦ by
                    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_pairedBumpDiff_le_one i y))
            · simp only [← Finset.mul_sum]
              exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
                (sum_abs_pairedBumpDiff_le_one x)
    have hsum_rpow :
        (∑ i : Fin K, |∫ x : AddCircle (2 * Real.pi),
            f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ^ r₂.toReal) ^ (1 / r₂.toReal) ≤
          (K : ℝ) ^ (-(1 - 1 / r₂.toReal)) * ‖f‖ := by
      have h1 := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_pow
        (one_div_pos.mpr hp_pos).le
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity),
        show (r₂.toReal - 1) * (1 / r₂.toReal) = 1 - 1 / r₂.toReal by field_simp [hp_pos.ne'],
        Real.inv_rpow hKp.le, ← Real.rpow_neg hKp.le, mul_comm ‖f‖] at h1
      exact h1
    have hcoeff : (K : ℝ) / AddCircle.unitBumpMoment 2 ≤ 4 * (K : ℝ) := by
      rw [div_le_iff₀ hmom_pos]; nlinarith [hmom_ge, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hnorm_eq : ‖pairedBumpCoordCLM K hK r₂ r₂ f‖ =
        ((K : ℝ) / AddCircle.unitBumpMoment 2) *
          (∑ i : Fin K, |∫ x : AddCircle (2 * Real.pi),
            f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ^ r₂.toReal) ^ (1 / r₂.toReal) := by
      rw [PiLp.norm_eq_sum hp_pos]
      have hc_nn : 0 ≤ (K : ℝ) / AddCircle.unitBumpMoment 2 := by positivity
      simp_rw [pairedBumpCoordCLM_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn,
        Real.mul_rpow hc_nn (abs_nonneg _), ← Finset.mul_sum,
        Real.mul_rpow (Real.rpow_nonneg hc_nn _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hc_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [hnorm_eq]
    calc ((K : ℝ) / AddCircle.unitBumpMoment 2) *
            (∑ i : Fin K, |∫ x : AddCircle (2 * Real.pi),
              f x * pairedBumpDiff i x ∂AddCircle.haarAddCircle| ^ r₂.toReal) ^ (1 / r₂.toReal)
        ≤ (4 * (K : ℝ)) * ((K : ℝ) ^ (-(1 - 1 / r₂.toReal)) * ‖f‖) :=
          mul_le_mul hcoeff hsum_rpow (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity)
      _ = 4 * ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-(1 - 1 / r₂.toReal))) * ‖f‖ := by
          rw [Real.rpow_one]; ring
      _ = 4 * (K : ℝ) ^ (1 / r₂.toReal) * ‖f‖ := by
          rw [← Real.rpow_add hKp, show (1 : ℝ) + -(1 - 1 / r₂.toReal) = 1 / r₂.toReal by ring]

end PairedBumpCoord

/-! ### 3. Push-Forward Discretization Lower Bounds for `multiplierClassHaar` -/

section PairedBumpPushForward

private lemma eLpNorm_periodicBumpSynthesis_pairedVec_toReal_le
    {K : ℕ} (hK : 1 ≤ K) {r : ℝ≥0∞} [hr : Fact (1 ≤ r)] (hr_top : r ≠ ∞) (d : Fin K → ℝ) :
    (eLpNorm (AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d))
        r AddCircle.haarAddCircle).toReal ≤
      (K : ℝ) ^ (-(1 / r.toReal)) * ‖WithLp.toLp r d‖ := by
  let p : ℝ≥0 := r.toNNReal
  have hp_eq : (p : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr_top
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, hp_eq]
    exact hr.out
  have hp_real : (p : ℝ) = r.toReal := by
    rw [← ENNReal.coe_toReal, hp_eq]
  let g := AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)
  have hg_mem : MemLp g r AddCircle.haarAddCircle :=
    (AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hb := (AddCircle.eLpNorm_periodicBumpSynthesis_bounds (M := 2 * K) (by omega) hp1
    (pairedVec d)).2
  rw [hp_eq] at hb
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hnn : 0 ≤ ((2 * K : ℕ) : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) *
      ‖WithLp.toLp r (pairedVec d)‖ :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)
  rw [ENNReal.toReal_ofReal hnn, hp_real, norm_toLp_pairedVec r d,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr_top)] at htoReal
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpow : ((2 * K : ℕ) : ℝ) ^ (-(1 : ℝ) / r.toReal) * ((2 : ℝ) ^ (1 / r.toReal) *
      ‖WithLp.toLp r d‖) = (K : ℝ) ^ (-(1 / r.toReal)) * ‖WithLp.toLp r d‖ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, neg_div,
      Real.mul_rpow (by norm_num) hKp.le, mul_assoc, mul_left_comm ((K : ℝ) ^ (-(1 / r.toReal))),
      ← mul_assoc ((2 : ℝ) ^ (-(1 / r.toReal))), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      neg_add_cancel, Real.rpow_zero, one_mul]
  exact htoReal.trans_eq hpow

private lemma exists_const_jackson_pairedBump_mem_multiplierClassHaar
    {r₁ r₂ : ℝ≥0∞} [hr₁ : Fact (1 ≤ r₁)] [hr₂ : Fact (1 ≤ r₂)]
    (hr₁1 : 1 < r₁) (hr₁_top : r₁ ≠ ∞) (hr₂1 : 1 < r₂) (hr₂_top : r₂ ≠ ∞) :
    ∃ C_M > 0, ∃ C_J > 0, ∀ {K m : ℕ}, 1 ≤ K → 2 ≤ m →
      C_J * (2 * (K : ℝ) / (m : ℝ)) ≤ 1 →
      ∀ {lam : ℕ → ℝ} (β : ℝ), (∀ k, 1 ≤ k → 0 < lam k) → AntitoneOn lam (Set.Ici 1) →
      ∀ {B₁ : ℝ}, 0 < B₁ → ∀ d : Fin K → ℝ, ‖WithLp.toLp r₁ d‖ ≤ B₁ →
      ∃ g_J : C(AddCircle (2 * Real.pi), ℝ),
        let g := AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)
        let g_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ
          ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩
        let g_J_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ g_J
        let α : ℝ := lam (2 * m - 2) * (K : ℝ) ^ (1 / r₁.toReal) / (C_M * B₁)
        0 < α ∧
          α • g_J_Lp ∈ multiplierClassHaar lam β r₁ r₂ ∧
          ‖g_J_Lp - g_Lp‖ ≤ C_J * (2 * (K : ℝ) / (m : ℝ)) *
            ((K : ℝ) ^ (-(1 / r₂.toReal)) * ‖WithLp.toLp r₂ d‖) := by
  obtain ⟨C_J, hCJ_pos, hJ⟩ := exists_jackson_bump_approx
  obtain ⟨C_ps, hCps_pos, hps⟩ :=
    AddCircle.exists_norm_phaseShiftLp_le (2 * Real.pi) r₁ hr₁1 hr₁_top
  obtain ⟨C_1, hC1_pos, h1⟩ :=
    AddCircle.exists_norm_sum_Icc_smul_harmBlockLp_le (2 * Real.pi) r₁ hr₁1 hr₁_top
  let C_M : ℝ := 4 * C_ps * C_1
  have hCM_pos : 0 < C_M := by positivity
  refine ⟨C_M, hCM_pos, C_J, hCJ_pos, fun {K m} hK hm hKm {lam} β hpos hanti {B₁} hB₁ d hd ↦ ?_⟩
  let p₁ : ℝ≥0 := r₁.toNNReal
  have hp₁_eq : (p₁ : ℝ≥0∞) = r₁ := ENNReal.coe_toNNReal hr₁_top
  have hp₁1 : 1 ≤ p₁ := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, hp₁_eq]; exact hr₁1.le
  let p₂ : ℝ≥0 := r₂.toNNReal
  have hp₂_eq : (p₂ : ℝ≥0∞) = r₂ := ENNReal.coe_toNNReal hr₂_top
  have hp₂1 : 1 ≤ p₂ := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, hp₂_eq]; exact hr₂1.le
  obtain ⟨hgJ_cont, hgJ_high, hgJ_zero_imp, hJ1_norm⟩ :=
    hJ (M := 2 * K) (m := m) (by omega) (by omega) hp₁1 (pairedVec d)
  obtain ⟨-, -, -, hJ2_norm⟩ :=
    hJ (M := 2 * K) (m := m) (by omega) (by omega) hp₂1 (pairedVec d)
  let g : AddCircle (2 * Real.pi) → ℝ := AddCircle.periodicBumpSynthesis (2 * K) (pairedVec d)
  let g_J_fun : AddCircle (2 * Real.pi) → ℝ :=
    realCircleConv (fun y ↦ (AddCircle.circleJacksonKernel m y).re) g
  let g_J : C(AddCircle (2 * Real.pi), ℝ) := ⟨g_J_fun, hgJ_cont⟩
  let g_r₁ : CircleHaarLp r₁ := ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
    ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩
  let g_J_r₁ : CircleHaarLp r₁ := ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ g_J
  let g_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ
    ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩
  let g_J_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ g_J
  have hgJ_zero : AddCircle.realCosCoeff g_J_fun 0 = 0 :=
    hgJ_zero_imp (realCosCoeff_periodicBumpSynthesis_pairedVec_zero d)
  have hKm_nn : 0 ≤ C_J * (2 * (K : ℝ) / (m : ℝ)) := by positivity
  have hcast2K : ((2 * K : ℕ) : ℝ) / (m : ℝ) = 2 * (K : ℝ) / (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hg_mem₁ : MemLp g r₁ AddCircle.haarAddCircle :=
    (AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hg_mem₂ : MemLp g r₂ AddCircle.haarAddCircle :=
    (AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hdiff_r₁_norm : ‖g_J_r₁ - g_r₁‖ ≤ ‖g_r₁‖ := by
    have hae : ((g_J_r₁ - g_r₁ : CircleHaarLp r₁) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[
        AddCircle.haarAddCircle] fun x ↦ g_J_fun x - g x := by
      filter_upwards [Lp.coeFn_sub g_J_r₁ g_r₁,
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₁) AddCircle.haarAddCircle g_J,
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₁) AddCircle.haarAddCircle
          ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩] with
        x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]; rfl
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae,
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₁) AddCircle.haarAddCircle
        ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩)]
    rw [hp₁_eq, hcast2K] at hJ1_norm
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_mem₁.eLpNorm_ne_top)
      hJ1_norm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKm_nn] at h1
    exact h1.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg hKm)
  have hg_r₁_norm : ‖g_r₁‖ ≤ (K : ℝ) ^ (-(1 / r₁.toReal)) * B₁ := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₁) AddCircle.haarAddCircle
        ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩)]
    exact (eLpNorm_periodicBumpSynthesis_pairedVec_toReal_le hK hr₁_top d).trans
      (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hgJ_r₁_norm : ‖g_J_r₁‖ ≤ 2 * ((K : ℝ) ^ (-(1 / r₁.toReal)) * B₁) := by
    calc ‖g_J_r₁‖ = ‖(g_J_r₁ - g_r₁) + g_r₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖g_J_r₁ - g_r₁‖ + ‖g_r₁‖ := norm_add_le _ _
      _ ≤ ‖g_r₁‖ + ‖g_r₁‖ := add_le_add hdiff_r₁_norm le_rfl
      _ = 2 * ‖g_r₁‖ := (two_mul _).symm
      _ ≤ 2 * ((K : ℝ) ^ (-(1 / r₁.toReal)) * B₁) := by gcongr
  let M_deg : ℕ := 2 * m - 2
  have hM_deg : 1 ≤ M_deg := by omega
  let μ : ℕ → ℝ := fun k ↦ (lam k)⁻¹
  have hμ_nn : ∀ k ∈ Finset.Icc 1 M_deg, 0 ≤ μ k := fun k hk ↦
    inv_nonneg.mpr (hpos k (Finset.mem_Icc.mp hk).1).le
  have hμ_mono : MonotoneOn μ (Set.Icc 1 M_deg) := fun j hj k hk hjk ↦
    inv_anti₀ (hpos k hk.1) (hanti hj.1 hk.1 hjk)
  let ψ : CircleHaarLp r₁ := ∑ k ∈ Finset.Icc 1 M_deg, μ k • AddCircle.harmBlockLp k g_J_r₁
  let φ₀ : CircleHaarLp r₁ := AddCircle.phaseShiftLp (2 * Real.pi) r₁ hr₁1 hr₁_top (-β) ψ
  have hψ_norm : ‖ψ‖ ≤ 2 * C_1 * μ M_deg * ‖g_J_r₁‖ :=
    h1 (A := 1) (B := M_deg) le_rfl hM_deg hμ_nn hμ_mono g_J_r₁
  have hφ₀_norm : ‖φ₀‖ ≤ C_ps * ‖ψ‖ :=
    ((AddCircle.phaseShiftLp (2 * Real.pi) r₁ hr₁1 hr₁_top (-β)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right (hps (-β)) (norm_nonneg ψ))
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let α : ℝ := lam M_deg * (K : ℝ) ^ (1 / r₁.toReal) / (C_M * B₁)
  have hlam_M : 0 < lam M_deg := hpos M_deg hM_deg
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hαφ₀_norm : ‖α • φ₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hbound : ‖φ₀‖ ≤ C_M * μ M_deg * (K : ℝ) ^ (-(1 / r₁.toReal)) * B₁ := by
      calc ‖φ₀‖ ≤ C_ps * (2 * C_1 * μ M_deg * ‖g_J_r₁‖) :=
            hφ₀_norm.trans (mul_le_mul_of_nonneg_left hψ_norm hCps_pos.le)
        _ ≤ C_ps * (2 * C_1 * μ M_deg * (2 * ((K : ℝ) ^ (-(1 / r₁.toReal)) * B₁))) := by
            gcongr
        _ = C_M * μ M_deg * (K : ℝ) ^ (-(1 / r₁.toReal)) * B₁ := by dsimp [C_M]; ring
    calc α * ‖φ₀‖ ≤ α * (C_M * μ M_deg * (K : ℝ) ^ (-(1 / r₁.toReal)) * B₁) :=
          mul_le_mul_of_nonneg_left hbound hα_pos.le
      _ = 1 := by
          dsimp [α, μ]
          rw [Real.rpow_neg hKp.le]
          field_simp [hlam_M.ne', (Real.rpow_pos_of_pos hKp _).ne', hCM_pos.ne', hB₁.ne']
  have hψ_cos (j : ℕ) (hj : 1 ≤ j) :
      AddCircle.realCosCoeff ψ j =
        if j ≤ M_deg then μ j * AddCircle.realCosCoeff g_J_fun j else 0 := by
    have hψ_clm : ψ = ∑ k ∈ Finset.Icc 1 M_deg, μ k • harmBlockLpCLM k r₁ r₁ g_J_r₁ := by
      dsimp [ψ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [harmBlockLpCLM_self_eq (Finset.mem_Icc.mp hk).1 r₁ g_J_r₁]
    rw [← realCosCoeffCLM_apply j r₁, hψ_clm, map_sum]
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M_deg) :
        realCosCoeffCLM j r₁ (μ k • harmBlockLpCLM k r₁ r₁ g_J_r₁) =
          if j = k then μ k * AddCircle.realCosCoeff g_J_fun k else 0 := by
      rw [map_smul, smul_eq_mul, realCosCoeffCLM_apply,
        realCosCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 r₁ r₁ g_J_r₁ j,
        AddCircle.realCosCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₁) AddCircle.haarAddCircle g_J)]
      split_ifs <;> simp [g_J]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hjM
    · exact (Finset.sum_eq_single j
        (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hj, hjM⟩) h)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · exact Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (Finset.mem_Icc.mp hk).2) hjM
  have hψ_sin (j : ℕ) (hj : 1 ≤ j) :
      AddCircle.realSinCoeff ψ j =
        if j ≤ M_deg then μ j * AddCircle.realSinCoeff g_J_fun j else 0 := by
    have hψ_clm : ψ = ∑ k ∈ Finset.Icc 1 M_deg, μ k • harmBlockLpCLM k r₁ r₁ g_J_r₁ := by
      dsimp [ψ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [harmBlockLpCLM_self_eq (Finset.mem_Icc.mp hk).1 r₁ g_J_r₁]
    rw [← realSinCoeffCLM_apply j r₁, hψ_clm, map_sum]
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M_deg) :
        realSinCoeffCLM j r₁ (μ k • harmBlockLpCLM k r₁ r₁ g_J_r₁) =
          if j = k then μ k * AddCircle.realSinCoeff g_J_fun k else 0 := by
      rw [map_smul, smul_eq_mul, realSinCoeffCLM_apply,
        realSinCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 r₁ r₁ g_J_r₁ j,
        AddCircle.realSinCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₁) AddCircle.haarAddCircle g_J)]
      split_ifs <;> simp [g_J]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hjM
    · exact (Finset.sum_eq_single j
        (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hj, hjM⟩) h)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · exact Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (Finset.mem_Icc.mp hk).2) hjM
  have hmult₀ : IsShiftedMultiplierOf lam β φ₀ g_J_Lp := by
    refine isShiftedMultiplierOf_iff.mpr ⟨?_, fun j hj ↦ ?_⟩
    · rw [AddCircle.realCosCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₂) AddCircle.haarAddCircle g_J)]
      exact hgJ_zero
    · have hrot_c :
          AddCircle.realCosCoeff φ₀ j * Real.cos (β * Real.pi / 2) -
            AddCircle.realSinCoeff φ₀ j * Real.sin (β * Real.pi / 2) =
          AddCircle.realCosCoeff ψ j := by
        rw [realCosCoeff_phaseShiftLp r₁ hr₁1 hr₁_top (-β) ψ hj,
          realSinCoeff_phaseShiftLp r₁ hr₁1 hr₁_top (-β) ψ hj]
        simp only [neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
        have h1 :
            (AddCircle.realCosCoeff ψ j * Real.cos (β * Real.pi / 2) -
                AddCircle.realSinCoeff ψ j * -Real.sin (β * Real.pi / 2)) *
                Real.cos (β * Real.pi / 2) -
              (AddCircle.realCosCoeff ψ j * -Real.sin (β * Real.pi / 2) +
                AddCircle.realSinCoeff ψ j * Real.cos (β * Real.pi / 2)) *
                Real.sin (β * Real.pi / 2) =
              AddCircle.realCosCoeff ψ j *
                (Real.cos (β * Real.pi / 2) ^ 2 + Real.sin (β * Real.pi / 2) ^ 2) := by ring
        rw [h1, Real.cos_sq_add_sin_sq, mul_one]
      have hrot_s :
          AddCircle.realCosCoeff φ₀ j * Real.sin (β * Real.pi / 2) +
            AddCircle.realSinCoeff φ₀ j * Real.cos (β * Real.pi / 2) =
          AddCircle.realSinCoeff ψ j := by
        rw [realCosCoeff_phaseShiftLp r₁ hr₁1 hr₁_top (-β) ψ hj,
          realSinCoeff_phaseShiftLp r₁ hr₁1 hr₁_top (-β) ψ hj]
        simp only [neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
        have h1 :
            (AddCircle.realCosCoeff ψ j * Real.cos (β * Real.pi / 2) -
                AddCircle.realSinCoeff ψ j * -Real.sin (β * Real.pi / 2)) *
                Real.sin (β * Real.pi / 2) +
              (AddCircle.realCosCoeff ψ j * -Real.sin (β * Real.pi / 2) +
                AddCircle.realSinCoeff ψ j * Real.cos (β * Real.pi / 2)) *
                Real.cos (β * Real.pi / 2) =
              AddCircle.realSinCoeff ψ j *
                (Real.cos (β * Real.pi / 2) ^ 2 + Real.sin (β * Real.pi / 2) ^ 2) := by ring
        rw [h1, Real.cos_sq_add_sin_sq, mul_one]
      rw [hrot_c, hrot_s, hψ_cos j hj, hψ_sin j hj,
        AddCircle.realCosCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₂) AddCircle.haarAddCircle g_J),
        AddCircle.realSinCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₂) AddCircle.haarAddCircle g_J)]
      change AddCircle.realCosCoeff g_J_fun j = _ ∧ AddCircle.realSinCoeff g_J_fun j = _
      by_cases hjM : j ≤ M_deg
      · simp only [hjM, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · dsimp [μ]; rw [mul_inv_cancel_left₀ (hpos j hj).ne']
        · dsimp [μ]; rw [mul_inv_cancel_left₀ (hpos j hj).ne']
      · simp only [hjM, ↓reduceIte, mul_zero]
        dsimp only [g_J_fun, g]
        exact hgJ_high j (by omega)
  have hmem : α • g_J_Lp ∈ multiplierClassHaar lam β r₁ r₂ := by
    rw [mem_multiplierClassHaar_iff]
    refine ⟨α • φ₀, hαφ₀_norm, ?_⟩
    exact (hmult₀.smul α).congr_ae (Lp.coeFn_smul α φ₀).symm (Lp.coeFn_smul α g_J_Lp).symm
  have hdiff_r₂ : ‖g_J_Lp - g_Lp‖ ≤
      C_J * (2 * (K : ℝ) / (m : ℝ)) *
        ((K : ℝ) ^ (-(1 / r₂.toReal)) * ‖WithLp.toLp r₂ d‖) := by
    have hae : ((g_J_Lp - g_Lp : CircleHaarLp r₂) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[
        AddCircle.haarAddCircle] fun x ↦ g_J_fun x - g x := by
      filter_upwards [Lp.coeFn_sub g_J_Lp g_Lp,
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₂) AddCircle.haarAddCircle g_J,
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r₂) AddCircle.haarAddCircle
          ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec d)⟩] with
        x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]; rfl
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    rw [hp₂_eq, hcast2K] at hJ2_norm
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_mem₂.eLpNorm_ne_top)
      hJ2_norm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKm_nn] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (eLpNorm_periodicBumpSynthesis_pairedVec_toReal_le hK hr₂_top d) hKm_nn)
  exact ⟨g_J, hα_pos, hmem, hdiff_r₂⟩

private lemma push_forward_pairedBump_kolmogorovWidth_le
    {r₁ r₂ s t : ℝ≥0∞} [Fact (1 ≤ r₂)] [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    {lam : ℕ → ℝ} {β : ℝ} (hbdd : Bornology.IsBounded (multiplierClassHaar lam β r₁ r₂))
    {K n : ℕ} (Q : CircleHaarLp r₂ →L[ℝ] PiLp s (fun _ : Fin K ↦ ℝ))
    {C_Q α₀ w₀ η : ℝ} (hCQ : 0 < C_Q) (hQ : ‖Q‖ ≤ C_Q) (hα₀ : 0 < α₀)
    (hw₀ : w₀ ≤
      Metric.kolmogorovWidth ℝ
        ((PiLp.idCLM ℝ (Fin K) t s) '' Metric.closedBall 0 1) n)
    (happrox : ∀ x ∈ Metric.closedBall (0 : PiLp t (fun _ : Fin K ↦ ℝ)) 1,
      ∃ g_J : CircleHaarLp r₂,
        α₀ • g_J ∈ multiplierClassHaar lam β r₁ r₂ ∧
        ‖PiLp.idCLM ℝ (Fin K) t s x - Q g_J‖ ≤ η) :
    (w₀ - η) * (α₀ / C_Q) ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n := by
  rw [Metric.le_kolmogorovWidth_iff hbdd]
  intro V hV
  let U := PiLp.idCLM ℝ (Fin K) t s
  let W : Submodule ℝ (PiLp s (fun _ : Fin K ↦ ℝ)) := V.map Q.toLinearMap
  have hW : Module.rank ℝ W ≤ n := by
    have h := (lift_rank_map_le Q.toLinearMap V).trans (Cardinal.lift_le.mpr hV)
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using h
  have hU_bdd : Bornology.IsBounded (U '' Metric.closedBall 0 1) :=
    U.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hU_ne : (U '' Metric.closedBall (0 : PiLp t (fun _ : Fin K ↦ ℝ)) 1).Nonempty :=
    ⟨U 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hW_err : w₀ ≤ Metric.worstApproxError (U '' Metric.closedBall 0 1) W :=
    hw₀.trans ((Metric.le_kolmogorovWidth_iff hU_bdd).mp le_rfl W hW)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ * (C_Q / α₀)
  have hε : 0 < ε := by positivity
  have hnot_le : ¬ Metric.worstApproxError (U '' Metric.closedBall 0 1) W ≤ w₀ - ε :=
    not_le_of_gt (lt_of_lt_of_le (sub_lt_self w₀ hε) hW_err)
  rw [Metric.worstApproxError_le_iff hU_ne (Metric.bddAbove_image_infDist_of_isBounded hU_bdd W)]
    at hnot_le
  push Not at hnot_le
  obtain ⟨_, ⟨x, hx, rfl⟩, hx_dist⟩ := hnot_le
  obtain ⟨g_J, hgJ_mem, hgJ_err⟩ := happrox x hx
  have hdist_le : (w₀ - ε - η) / (C_Q / α₀) ≤ Metric.infDist (α₀ • g_J) (V : Set _) := by
    rw [Metric.le_infDist ⟨0, V.zero_mem⟩]
    intro v hv
    rw [div_le_iff₀' (div_pos hCQ hα₀)]
    let v' : CircleHaarLp r₂ := α₀⁻¹ • v
    have hv'W : Q v' ∈ W := ⟨v', V.smul_mem α₀⁻¹ hv, rfl⟩
    have htri : w₀ - ε < ‖U x - Q g_J‖ + ‖Q (g_J - v')‖ := by
      have h1 : w₀ - ε < dist (U x) (Q v') :=
        hx_dist.trans_le (Metric.infDist_le_dist_of_mem hv'W)
      have h2 : dist (U x) (Q v') ≤ dist (U x) (Q g_J) + dist (Q g_J) (Q v') :=
        dist_triangle _ _ _
      rw [dist_eq_norm (U x) (Q v'), dist_eq_norm (U x) (Q g_J),
        dist_eq_norm (Q g_J) (Q v'), ← map_sub Q] at h2
      rw [dist_eq_norm] at h1
      exact h1.trans_le h2
    have hQv' : ‖Q (g_J - v')‖ ≤ (C_Q / α₀) * dist (α₀ • g_J) v := by
      have hQ1 : ‖Q (g_J - v')‖ ≤ C_Q * ‖g_J - v'‖ :=
        (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
      have hsm : α₀ • (g_J - v') = α₀ • g_J - v := by
        dsimp [v']; rw [smul_sub, smul_inv_smul₀ hα₀.ne']
      have hnorm_sm : ‖α₀ • g_J - v‖ = α₀ * ‖g_J - v'‖ := by
        rw [← hsm, norm_smul, Real.norm_of_nonneg hα₀.le]
      rw [dist_eq_norm, hnorm_sm]
      calc ‖Q (g_J - v')‖ ≤ C_Q * ‖g_J - v'‖ := hQ1
        _ = (C_Q / α₀) * (α₀ * ‖g_J - v'‖) := by field_simp [hα₀.ne']
    linarith [htri, hgJ_err, hQv']
  have hinf_err :
      Metric.infDist (α₀ • g_J) (V : Set _) ≤
        Metric.worstApproxError (multiplierClassHaar lam β r₁ r₂) V :=
    Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded hbdd V) hgJ_mem
  have hid : (w₀ - ε - η) / (C_Q / α₀) = (w₀ - η) * (α₀ / C_Q) - δ := by
    dsimp [ε]; field_simp [hCQ.ne', hα₀.ne']; ring
  linarith [hdist_le.trans hinf_err, hid]

/-- **Gluskin–Maiorov periodic discretization lower bound (`1 < r₁ ≤ r₂ < ∞`)**:
there exist constants `c > 0` and `C₀ : ℕ` (`1 ≤ C₀`, depending only on `r₁, r₂`) such that for
every positive antitone multiplier sequence `lam` on `Set.Ici 1` with bounded
`multiplierClassHaar lam β r₁ r₂` and every `1 ≤ n`, letting
`K := Nat.ceil (4 * (n : ℝ) ^ (max r₂.toReal 2 / 2))`,
`c * lam (C₀ * K) * (K : ℝ) ^ (1 / r₁.toReal - 1 / r₂.toReal) ≤
  Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n`. -/
theorem exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_of_le
    {r₁ r₂ : ℝ≥0∞} [hr₁ : Fact (1 ≤ r₁)] [hr₂ : Fact (1 ≤ r₂)]
    (hr₁1 : 1 < r₁) (hr₁_top : r₁ ≠ ∞) (hr₂_top : r₂ ≠ ∞) (hr₁₂ : r₁ ≤ r₂) :
    ∃ c > 0, ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ {lam : ℕ → ℝ} {β : ℝ},
      (∀ k, 1 ≤ k → 0 < lam k) → AntitoneOn lam (Set.Ici 1) →
      Bornology.IsBounded (multiplierClassHaar lam β r₁ r₂) →
      ∀ {n : ℕ}, 1 ≤ n →
        let K : ℕ := Nat.ceil (4 * (n : ℝ) ^ (max r₂.toReal 2 / 2))
        c * lam (C₀ * K) * (K : ℝ) ^ (1 / r₁.toReal - 1 / r₂.toReal) ≤
          Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n := by
  have hr₂1 : 1 < r₂ := hr₁1.trans_le hr₁₂
  obtain ⟨C_M, hCM_pos, C_J, hCJ_pos, hbump⟩ :=
    exists_const_jackson_pairedBump_mem_multiplierClassHaar hr₁1 hr₁_top hr₂1 hr₂_top
  let c : ℝ := 1 / (32 * C_M)
  let C₀ : ℕ := max 1 (Nat.ceil (2 * (64 * C_J + 3)))
  refine ⟨c, by positivity, C₀, le_max_left _ _, fun {lam} {β} hpos hanti hbdd {n} hn ↦ ?_⟩
  intro K
  obtain ⟨hK1, -, hK_low⟩ := exists_M_lt_kolmogorovWidth_piLp_idCLM_of_le (r₁ := r₁) hr₂_top hn
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hK1_real : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
  let m : ℕ := max 2 (Nat.ceil (64 * C_J * (K : ℝ)))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_ge : 64 * C_J * (K : ℝ) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (64 * C_J * (K : ℝ))))
  have hm_pos : (0 : ℝ) < m := by positivity
  have h8CJK : 8 * C_J * (K : ℝ) / (m : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hm_pos]; linarith
  have hKm : C_J * (2 * (K : ℝ) / (m : ℝ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hm_pos]
    nlinarith [hm_ge, hCJ_pos, hKp]
  let Q : CircleHaarLp r₂ →L[ℝ] PiLp r₂ (fun _ : Fin K ↦ ℝ) := pairedBumpCoordCLM K hK1 r₂ r₂
  let C_Q : ℝ := 4 * (K : ℝ) ^ (1 / r₂.toReal)
  have hCQ_pos : 0 < C_Q := by positivity
  have hQ_norm : ‖Q‖ ≤ C_Q := norm_pairedBumpCoordCLM_self_le hK1 r₂ hr₂_top
  let α₀ : ℝ := lam (2 * m - 2) * (K : ℝ) ^ (1 / r₁.toReal) / (C_M * 1)
  have hα₀_pos : 0 < α₀ := by
    have hlam : 0 < lam (2 * m - 2) := hpos (2 * m - 2) (by omega)
    dsimp [α₀]; positivity
  have happrox : ∀ x ∈ Metric.closedBall (0 : PiLp r₁ (fun _ : Fin K ↦ ℝ)) 1,
      ∃ g_J : CircleHaarLp r₂,
        α₀ • g_J ∈ multiplierClassHaar lam β r₁ r₂ ∧
        ‖PiLp.idCLM ℝ (Fin K) r₁ r₂ x - Q g_J‖ ≤ 1 / 8 := by
    intro x hx
    have hx1 : ‖WithLp.toLp r₁ x.ofLp‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨g_J, -, hgJ_mem, hgJ_diff⟩ :=
      hbump hK1 hm2 hKm β hpos hanti zero_lt_one x.ofLp hx1
    let g := AddCircle.periodicBumpSynthesis (2 * K) (pairedVec x.ofLp)
    let g_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ
      ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec x.ofLp)⟩
    let g_J_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ g_J
    have hx2 : ‖WithLp.toLp r₂ x.ofLp‖ ≤ 1 := by
      have hid_x : PiLp.idCLM ℝ (Fin K) r₁ r₂ x = WithLp.toLp r₂ x.ofLp := by
        ext i; rw [PiLp.idCLM_apply]
      rw [← hid_x]
      let _ : Nonempty (Fin K) := ⟨⟨0, hK1⟩⟩
      exact ((PiLp.idCLM ℝ (Fin K) r₁ r₂).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right (by rw [PiLp.norm_idCLM_of_le hr₁₂])
          (norm_nonneg x)).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))
    have hQ_gLp : Q g_Lp = PiLp.idCLM ℝ (Fin K) r₁ r₂ x := by
      have hid_x : PiLp.idCLM ℝ (Fin K) r₁ r₂ x = WithLp.toLp r₂ x.ofLp := by
        ext i; rw [PiLp.idCLM_apply]
      rw [hid_x]
      exact pairedBumpCoordCLM_periodicBumpSynthesis_pairedVec hK1 r₂ r₂ x.ofLp
    have hdiff_le :
        ‖g_J_Lp - g_Lp‖ ≤ C_J * (2 * (K : ℝ) / (m : ℝ)) * (K : ℝ) ^ (-(1 / r₂.toReal)) :=
      hgJ_diff.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg hKp.le _) hx2) (by positivity))
    have hQ_err : ‖PiLp.idCLM ℝ (Fin K) r₁ r₂ x - Q g_J_Lp‖ ≤ 1 / 8 := by
      rw [← hQ_gLp, ← map_sub]
      calc ‖Q (g_Lp - g_J_Lp)‖ ≤ C_Q * ‖g_Lp - g_J_Lp‖ :=
            (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _))
        _ = C_Q * ‖g_J_Lp - g_Lp‖ := by rw [norm_sub_rev]
        _ ≤ (4 * (K : ℝ) ^ (1 / r₂.toReal)) *
              (C_J * (2 * (K : ℝ) / (m : ℝ)) * (K : ℝ) ^ (-(1 / r₂.toReal))) :=
            mul_le_mul_of_nonneg_left hdiff_le hCQ_pos.le
        _ = (8 * C_J * (K : ℝ) / (m : ℝ)) *
              ((K : ℝ) ^ (1 / r₂.toReal) * (K : ℝ) ^ (-(1 / r₂.toReal))) := by ring
        _ = 8 * C_J * (K : ℝ) / (m : ℝ) := by
            rw [← Real.rpow_add hKp, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ 1 / 8 := h8CJK
    exact ⟨g_J_Lp, hgJ_mem, hQ_err⟩
  have hpf := push_forward_pairedBump_kolmogorovWidth_le hbdd Q hCQ_pos hQ_norm hα₀_pos
    hK_low.le happrox
  have hm_le_C0K : 2 * m - 2 ≤ C₀ * K := by
    have hceil_lt : (Nat.ceil (64 * C_J * (K : ℝ)) : ℝ) < 64 * C_J * (K : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm_real : (m : ℝ) ≤ (64 * C_J + 2) * (K : ℝ) := by
      dsimp [m]
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le (by nlinarith [hCJ_pos, hK1_real]) ?_
      nlinarith [hceil_lt, hK1_real]
    have hC₀_ge : 2 * (64 * C_J + 3) ≤ (C₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * (64 * C_J + 3))))
    have hreal : ((2 * m - 2 : ℕ) : ℝ) ≤ ((C₀ * K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
      nlinarith [hm_real, hC₀_ge, hK1_real]
    exact_mod_cast hreal
  have hlam_anti : lam (C₀ * K) ≤ lam (2 * m - 2) :=
    hanti (by omega : 1 ≤ 2 * m - 2) (by
      have h1 : 1 ≤ C₀ := le_max_left _ _
      exact Nat.mul_pos h1 hK1) hm_le_C0K
  have hcoef : (1 / 4 - 1 / 8 : ℝ) * (α₀ / C_Q) =
      c * lam (2 * m - 2) * (K : ℝ) ^ (1 / r₁.toReal - 1 / r₂.toReal) := by
    dsimp [α₀, C_Q, c]
    rw [Real.rpow_sub hKp]
    ring
  rw [hcoef] at hpf
  refine le_trans ?_ hpf
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlam_anti (by positivity))
    (Real.rpow_nonneg hKp.le _)

/-- **Schläfli frequency-linear discretization lower bound (`1 < r₁, r₂ < ∞`)**:
there exist constants `c > 0` and `C₀ : ℕ` (`1 ≤ C₀`, depending only on `r₁, r₂`) such that for
every positive antitone multiplier sequence `lam` on `Set.Ici 1` with bounded
`multiplierClassHaar lam β r₁ r₂` and every `1 ≤ n`,
`c * lam (C₀ * n) ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n`. -/
theorem exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_freqLinear
    {r₁ r₂ : ℝ≥0∞} [hr₁ : Fact (1 ≤ r₁)] [hr₂ : Fact (1 ≤ r₂)]
    (hr₁1 : 1 < r₁) (hr₁_top : r₁ ≠ ∞) (hr₂1 : 1 < r₂) (hr₂_top : r₂ ≠ ∞) :
    ∃ c > 0, ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ {lam : ℕ → ℝ} {β : ℝ},
      (∀ k, 1 ≤ k → 0 < lam k) → AntitoneOn lam (Set.Ici 1) →
      Bornology.IsBounded (multiplierClassHaar lam β r₁ r₂) →
      ∀ {n : ℕ}, 1 ≤ n →
        c * lam (C₀ * n) ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n := by
  obtain ⟨C_M, hCM_pos, C_J, hCJ_pos, hbump⟩ :=
    exists_const_jackson_pairedBump_mem_multiplierClassHaar hr₁1 hr₁_top hr₂1 hr₂_top
  let c : ℝ := 1 / (128 * C_M)
  let C₀ : ℕ := max 1 (Nat.ceil (2 * (4096 * C_J + 3)))
  refine ⟨c, by positivity, C₀, le_max_left _ _, fun {lam} {β} hpos hanti hbdd {n} hn ↦ ?_⟩
  let K : ℕ := 16 * n
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hK_eq : (K : ℝ) = 16 * (n : ℝ) := by dsimp [K]; push_cast; ring
  let m : ℕ := max 2 (Nat.ceil (4096 * C_J * (n : ℝ)))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_ge : 4096 * C_J * (n : ℝ) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (4096 * C_J * (n : ℝ))))
  have hm_pos : (0 : ℝ) < m := by positivity
  have h2048 : 2048 * C_J * (n : ℝ) * (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / 2 := by
    rw [div_le_iff₀ hm_pos]
    nlinarith [hm_ge, hn_pos]
  have hKm : C_J * (2 * (K : ℝ) / (m : ℝ)) ≤ 1 := by
    rw [hK_eq, mul_div_assoc', div_le_one hm_pos]
    nlinarith [hm_ge, hn_pos, hCJ_pos]
  let Q : CircleHaarLp r₂ →L[ℝ] PiLp 1 (fun _ : Fin K ↦ ℝ) := pairedBumpCoordCLM K hK1 r₂ 1
  let C_Q : ℝ := 4 * (K : ℝ)
  have hCQ_pos : 0 < C_Q := by positivity
  have hQ_norm : ‖Q‖ ≤ C_Q := norm_pairedBumpCoordCLM_one_le hK1 r₂
  let B₁ : ℝ := (K : ℝ) ^ (1 / r₁.toReal)
  have hB₁_pos : 0 < B₁ := by positivity
  let α₀ : ℝ := lam (2 * m - 2) * (K : ℝ) ^ (1 / r₁.toReal) / (C_M * B₁)
  have hlam_M : 0 < lam (2 * m - 2) := hpos (2 * m - 2) (by omega)
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; positivity
  have hpiLp_norm (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr_top : r ≠ ∞)
      (x : PiLp ⊤ (fun _ : Fin K ↦ ℝ)) (hx : ‖x‖ ≤ 1) :
      ‖WithLp.toLp r x.ofLp‖ ≤ (K : ℝ) ^ (1 / r.toReal) := by
    have hid_x : PiLp.idCLM ℝ (Fin K) ⊤ r x = WithLp.toLp r x.ofLp := by
      ext i; rw [PiLp.idCLM_apply]
    rw [← hid_x]
    let _ : Nonempty (Fin K) := ⟨⟨0, hK1⟩⟩
    have hn_id : ‖PiLp.idCLM ℝ (Fin K) ⊤ r‖ = (K : ℝ) ^ (1 / r.toReal) := by
      rw [PiLp.norm_idCLM_of_lt (lt_top_iff_ne_top.mpr hr_top), Fintype.card_fin,
        ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, one_div]
    exact ((PiLp.idCLM ℝ (Fin K) ⊤ r).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right hn_id.le (norm_nonneg x)).trans
        (mul_le_of_le_one_right (Real.rpow_nonneg hKp.le _) hx))
  have happrox : ∀ x ∈ Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin K ↦ ℝ)) 1,
      ∃ g_J : CircleHaarLp r₂,
        α₀ • g_J ∈ multiplierClassHaar lam β r₁ r₂ ∧
        ‖PiLp.idCLM ℝ (Fin K) ⊤ 1 x - Q g_J‖ ≤ (n : ℝ) / 2 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx1 : ‖WithLp.toLp r₁ x.ofLp‖ ≤ B₁ := hpiLp_norm r₁ hr₁_top x hx_norm
    have hx2 : ‖WithLp.toLp r₂ x.ofLp‖ ≤ (K : ℝ) ^ (1 / r₂.toReal) :=
      hpiLp_norm r₂ hr₂_top x hx_norm
    obtain ⟨g_J, -, hgJ_mem, hgJ_diff⟩ :=
      hbump hK1 hm2 hKm β hpos hanti hB₁_pos x.ofLp hx1
    let g := AddCircle.periodicBumpSynthesis (2 * K) (pairedVec x.ofLp)
    let g_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ
      ⟨g, AddCircle.continuous_periodicBumpSynthesis (2 * K) (pairedVec x.ofLp)⟩
    let g_J_Lp : CircleHaarLp r₂ := ContinuousMap.toLp r₂ AddCircle.haarAddCircle ℝ g_J
    have hQ_gLp : Q g_Lp = PiLp.idCLM ℝ (Fin K) ⊤ 1 x := by
      have hid_x : PiLp.idCLM ℝ (Fin K) ⊤ 1 x = WithLp.toLp 1 x.ofLp := by
        ext i; rw [PiLp.idCLM_apply]
      rw [hid_x]
      exact pairedBumpCoordCLM_periodicBumpSynthesis_pairedVec hK1 r₂ 1 x.ofLp
    have hprod2 : (K : ℝ) ^ (-(1 / r₂.toReal)) * ‖WithLp.toLp r₂ x.ofLp‖ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hKp.le _)).trans_eq ?_
      rw [← Real.rpow_add hKp, neg_add_cancel, Real.rpow_zero]
    have hdiff_le : ‖g_J_Lp - g_Lp‖ ≤ C_J * (2 * (K : ℝ) / (m : ℝ)) :=
      hgJ_diff.trans (mul_le_of_le_one_right (by positivity) hprod2)
    have hQ_err : ‖PiLp.idCLM ℝ (Fin K) ⊤ 1 x - Q g_J_Lp‖ ≤ (n : ℝ) / 2 := by
      rw [← hQ_gLp, ← map_sub]
      calc ‖Q (g_Lp - g_J_Lp)‖ ≤ C_Q * ‖g_Lp - g_J_Lp‖ :=
            (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _))
        _ = C_Q * ‖g_J_Lp - g_Lp‖ := by rw [norm_sub_rev]
        _ ≤ (4 * (K : ℝ)) * (C_J * (2 * (K : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_le hCQ_pos.le
        _ = 2048 * C_J * (n : ℝ) * (n : ℝ) / (m : ℝ) := by rw [hK_eq]; ring
        _ ≤ (n : ℝ) / 2 := h2048
    exact ⟨g_J_Lp, hgJ_mem, hQ_err⟩
  have hpf := push_forward_pairedBump_kolmogorovWidth_le hbdd Q hCQ_pos hQ_norm hα₀_pos
    (le_kolmogorovWidth_piLp_idCLM_infty_one hn) happrox
  have hm_le_C0n : 2 * m - 2 ≤ C₀ * n := by
    have hceil_lt : (Nat.ceil (4096 * C_J * (n : ℝ)) : ℝ) < 4096 * C_J * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm_real : (m : ℝ) ≤ (4096 * C_J + 2) * (n : ℝ) := by
      dsimp [m]
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le (by nlinarith [hCJ_pos, hn1]) ?_
      nlinarith [hceil_lt, hn1]
    have hC₀_ge : 2 * (4096 * C_J + 3) ≤ (C₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * (4096 * C_J + 3))))
    have hreal : ((2 * m - 2 : ℕ) : ℝ) ≤ ((C₀ * n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
      nlinarith [hm_real, hC₀_ge, hn1]
    exact_mod_cast hreal
  have hlam_anti : lam (C₀ * n) ≤ lam (2 * m - 2) :=
    hanti (by omega : 1 ≤ 2 * m - 2) (by
      have h1 : 1 ≤ C₀ := le_max_left _ _
      exact Nat.mul_pos h1 hn) hm_le_C0n
  have hcoef : ((n : ℝ) - (n : ℝ) / 2) * (α₀ / C_Q) = c * lam (2 * m - 2) := by
    dsimp [α₀, B₁, C_Q, c]
    rw [hK_eq]
    field_simp [(Real.rpow_pos_of_pos hKp _).ne', hCM_pos.ne', hn_pos.ne']
    ring
  rw [hcoef] at hpf
  exact (mul_le_mul_of_nonneg_left hlam_anti (by positivity)).trans hpf

end PairedBumpPushForward

end Papers.arxiv_2402_05475
