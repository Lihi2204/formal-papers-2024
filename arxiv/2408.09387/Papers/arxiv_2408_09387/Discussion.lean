module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.BeitHillelShammai
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Aggregate vs. Individual Average Share of Girls (`arXiv:2408.09387v1`, Section 3)

This module formalizes Section 3 (`\section{Discussion}`, lines 584–611) of the paper:
1. Aggregate girl share `g_S(p) = G_S(p) / F_S(p) = 1 - p` for the Beit Shammai `(2, 0, p)` rule
   (`shammaiAggregateGirlShare`).
2. Within-family girl share `G_{T_{2,0}} / T_{2,0}` and its expectation (`\bar{g}_S(p)`,
   `shammaiAverageGirlShare`):
   * Series formula `\bar{g}_S(p) = ∑_{ℓ=1}^∞ ℓ ((ℓ - 1)/(ℓ + 1)) p^2 (1 - p)^{ℓ - 1}`.
   * Closed form `\bar{g}_S(p) = 1 - 2 (p / (1 - p)) (1 + (p / (1 - p)) ln p)`.
   * Equal-probability value `\bar{g}_S(1/2) = 2 ln 2 - 1 < 1/2 = g_S(1/2)`.
   * Strict inequality `\bar{g}_S(p) < g_S(p) = 1 - p` for all `p ∈ (0, 1)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section DiscussionDefinitions

variable {Ω : Type*}

/-- Within-family share of girls `G_{T_{n,k}} / T_{n,k}` at stopping time `T_{n,k}`. -/
noncomputable def withinFamilyGirlShare (ξ : ℕ → Ω → Bool) (n k : ℕ) (ω : Ω) : ℝ :=
  (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) /
    ((familyStoppingTime ξ n k ω).toNat : ℝ)

theorem withinFamilyGirlShare_def (ξ : ℕ → Ω → Bool) (n k : ℕ) (ω : Ω) :
    withinFamilyGirlShare ξ n k ω =
      (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) /
        ((familyStoppingTime ξ n k ω).toNat : ℝ) := by
  unfold withinFamilyGirlShare
  rfl

/-- Expected within-family share of girls `𝔼[G_{T_{n,k}} / T_{n,k}]`. -/
noncomputable def expectedWithinFamilyGirlShare {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) : ℝ :=
  ∫ ω, withinFamilyGirlShare ξ n k ω ∂μ

theorem expectedWithinFamilyGirlShare_def {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) :
    expectedWithinFamilyGirlShare μ ξ n k = ∫ ω, withinFamilyGirlShare ξ n k ω ∂μ := by
  unfold expectedWithinFamilyGirlShare
  rfl

/-- Aggregate girl share `g_S(p) = G_S(p) / F_S(p)` for Beit Shammai `(2, 0, p)` (line 588). -/
noncomputable def shammaiAggregateGirlShare {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  shammaiGirls μ ξ / shammaiFamilySize μ ξ

theorem shammaiAggregateGirlShare_def {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    shammaiAggregateGirlShare μ ξ = shammaiGirls μ ξ / shammaiFamilySize μ ξ := by
  unfold shammaiAggregateGirlShare
  rfl

/-- Average within-family girl share `\bar{g}_S(p)` for Beit Shammai `(2, 0, p)` (line 592). -/
noncomputable def shammaiAverageGirlShare {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedWithinFamilyGirlShare μ ξ 2 0

theorem shammaiAverageGirlShare_def {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    shammaiAverageGirlShare μ ξ = expectedWithinFamilyGirlShare μ ξ 2 0 := by
  unfold shammaiAverageGirlShare
  rfl

end DiscussionDefinitions

section DiscussionTheorems

/-- Aggregate share identity `g_S(p) = G_S(p) / F_S(p) = 1 - p` in Section 3 (line 588). -/
theorem IsBirthProcess.shammaiAggregateGirlShare_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiAggregateGirlShare μ ξ = 1 - p := by
  rw [shammaiAggregateGirlShare_def, h.shammaiGirls_eq, h.shammaiFamilySize_eq]
  have hp0 : p ≠ 0 := h.pos.ne'
  field_simp [hp0]

/-- Series formula for `\bar{g}_S(p)` in Section 3 (line 592):
`\bar{g}_S(p) = ∑_{ℓ=1}^∞ ℓ ((ℓ - 1)/(ℓ + 1)) p^2 (1 - p)^{ℓ - 1}`
(written in `0`-indexed `m : ℕ` as `∑' m, (m + 1) * (m / (m + 2)) * p^2 * (1 - p)^m`). -/
theorem IsBirthProcess.shammaiAverageGirlShare_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiAverageGirlShare μ ξ =
      ∑' m : ℕ, ((m + 1 : ℝ) * ((m : ℝ) / (m + 2 : ℝ)) * p ^ 2 * (1 - p) ^ m) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hmeas_seq : Measurable (fun ω i ↦ ξ i ω) := measurable_pi_iff.mpr h.measurable
  have hmeas_can : ∀ i : ℕ, Measurable (canonicalBirthSeq i) := fun i ↦ by
    have : canonicalBirthSeq i = fun f : ℕ → Bool ↦ f i := by ext f; simp
    rw [this]; exact measurable_pi_apply i
  have hmeas_share_can : Measurable (withinFamilyGirlShare canonicalBirthSeq 2 0) := by
    unfold withinFamilyGirlShare
    refine Measurable.div ?_ ?_
    · refine measurable_from_top.comp (measurable_to_countable' fun c ↦ ?_)
      have hpre : (fun ω ↦ girlsCount canonicalBirthSeq
          (familyStoppingTime canonicalBirthSeq 2 0 ω).toNat ω) ⁻¹' {c} =
          ⋃ t : ℕ, ((fun ω ↦ (familyStoppingTime canonicalBirthSeq 2 0 ω).toNat) ⁻¹' {t} ∩
            (girlsCount canonicalBirthSeq t) ⁻¹' {c}) := by
        ext ω; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun t ↦
        ((measurable_familyStoppingTime_toNat canonicalBirthSeq hmeas_can 2 0)
          (measurableSet_singleton t)).inter
          ((measurable_girlsCount canonicalBirthSeq hmeas_can t) (measurableSet_singleton c))
    · exact measurable_from_top.comp
        (measurable_familyStoppingTime_toNat canonicalBirthSeq hmeas_can 2 0)
  have hcomp : ∀ ω : Ω,
      withinFamilyGirlShare ξ 2 0 ω =
        withinFamilyGirlShare canonicalBirthSeq 2 0 (fun i ↦ ξ i ω) := by
    intro ω
    simp [withinFamilyGirlShare_def, familyStoppingTime_def, boysCount_def, girlsCount_def,
      canonicalBirthSeq_apply]
  have hpush : shammaiAverageGirlShare μ ξ =
      shammaiAverageGirlShare (canonicalBirthMeasure p h.pos.le h.lt_one.le)
        canonicalBirthSeq := by
    rw [shammaiAverageGirlShare_def, expectedWithinFamilyGirlShare_def,
      shammaiAverageGirlShare_def, expectedWithinFamilyGirlShare_def]
    simp_rw [hcomp]
    rw [← integral_map hmeas_seq.aemeasurable hmeas_share_can.aestronglyMeasurable,
      h.map_seq_eq_canonical]
  rw [hpush]
  let μ₀ := canonicalBirthMeasure p h.pos.le h.lt_one.le
  have hcan := isBirthProcess_canonical h.pos h.lt_one
  let E : ℕ → Set (ℕ → Bool) :=
    fun ℓ ↦ {ω | familyStoppingTime canonicalBirthSeq 2 0 ω = ((ℓ + 1 : ℕ) : ℕ∞)}
  have hmeasE : ∀ ℓ : ℕ, MeasurableSet (E ℓ) := fun ℓ ↦
    (birthFiltration canonicalBirthSeq hmeas_can).le (ℓ + 1) _
      ((isStoppingTime_familyStoppingTime canonicalBirthSeq
        hmeas_can 2 0).measurableSet_eq_of_countable (ℓ + 1))
  have hdisj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (E ℓ₁) (E ℓ₂) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hsucc : ℓ₁ + 1 = ℓ₂ + 1 := ENat.natCast_inj.mp (h1.symm.trans h2)
    omega
  have hcompl : (⋃ ℓ : ℕ, E ℓ)ᶜ =
      {ω : ℕ → Bool | familyStoppingTime canonicalBirthSeq 2 0 ω = ⊤} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, E, Set.mem_ofPred_eq]
    cases hT : familyStoppingTime canonicalBirthSeq 2 0 ω with
    | top => exact ⟨fun _ ↦ rfl, fun _ ⟨i, hi⟩ ↦ ENat.top_ne_natCast (i + 1) hi⟩
    | coe m =>
      have hm0 : m ≠ 0 := by
        intro hm; subst hm
        have hbg := boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hT
        simp at hbg
      simp only [ENat.natCast_ne_top, iff_false, not_not]
      refine ⟨m - 1, ?_⟩
      congr 1; omega
  have hnull : μ₀ (⋃ ℓ : ℕ, E ℓ)ᶜ = 0 := by
    rw [hcompl]
    have hae := hcan.ae_familyStoppingTime_ne_top 2 0
    simp only [ae_iff, not_not] at hae
    exact hae
  have hint : Integrable (withinFamilyGirlShare canonicalBirthSeq 2 0) μ₀ := by
    refine Integrable.of_bound hmeas_share_can.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by
      unfold withinFamilyGirlShare; positivity)]
    unfold withinFamilyGirlShare
    have hle : girlsCount canonicalBirthSeq (familyStoppingTime canonicalBirthSeq 2 0 ω).toNat ω ≤
        (familyStoppingTime canonicalBirthSeq 2 0 ω).toNat := by
      have htot := boysCount_add_girlsCount canonicalBirthSeq
        (familyStoppingTime canonicalBirthSeq 2 0 ω).toNat ω
      omega
    by_cases ht0 : (familyStoppingTime canonicalBirthSeq 2 0 ω).toNat = 0
    · simp [ht0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0))]
      exact_mod_cast hle
  rw [shammaiAverageGirlShare_def, expectedWithinFamilyGirlShare_def,
    ← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hnull),
    integral_iUnion hmeasE hdisj hint.integrableOn]
  have h0_int : (∫ ω in E 0, withinFamilyGirlShare canonicalBirthSeq 2 0 ω ∂μ₀) = 0 := by
    have hμ0 : μ₀ (E 0) = 0 := by
      have hr := hcan.measureReal_familyStoppingTime_eq_succ 2 0 0
      rw [stoppingTimePmf_eq_zero_of_lt (by omega)] at hr
      exact (measureReal_eq_zero_iff).mp hr
    exact setIntegral_measure_zero _ hμ0
  have hsumm_int : Summable (fun ℓ : ℕ ↦
      ∫ ω in E ℓ, withinFamilyGirlShare canonicalBirthSeq 2 0 ω ∂μ₀) :=
    (hasSum_integral_iUnion hmeasE hdisj hint.integrableOn).summable
  rw [hsumm_int.tsum_eq_zero_add, h0_int, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hconst : Set.EqOn (withinFamilyGirlShare canonicalBirthSeq 2 0)
      (fun _ ↦ ((m : ℝ) / (m + 2 : ℝ))) (E (m + 1)) := by
    intro ω hω
    dsimp [E] at hω
    have hsat := boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hω
    have htot := boysCount_add_girlsCount canonicalBirthSeq (m + 1 + 1) ω
    have hB2 : boysCount canonicalBirthSeq (m + 1 + 1) ω = 2 := by
      by_contra hne
      have hge3 : 3 ≤ boysCount canonicalBirthSeq (m + 1 + 1) ω := by omega
      rw [boysCount_succ] at hge3
      have hge2 : 2 ≤ boysCount canonicalBirthSeq (m + 1) ω := by
        split_ifs at hge3 <;> omega
      have hle1 : familyStoppingTime canonicalBirthSeq 2 0 ω ≤ ((m + 1 : ℕ) : ℕ∞) :=
        (familyStoppingTime_le_coe_iff _ _ _ _ _).mpr ⟨hge2, Nat.zero_le _⟩
      rw [hω] at hle1
      have : m + 1 + 1 ≤ m + 1 := Nat.cast_le.mp hle1
      omega
    have hGm : girlsCount canonicalBirthSeq (m + 1 + 1) ω = m := by omega
    unfold withinFamilyGirlShare
    rw [hω, ENat.toNat_natCast]
    have hsucc2 : m + 1 + 1 = m + 2 := by omega
    rw [hsucc2, hGm]
    push_cast
    ring
  rw [setIntegral_congr_fun (hmeasE (m + 1)) hconst, setIntegral_const, smul_eq_mul,
    hcan.measureReal_familyStoppingTime_eq_succ 2 0 (m + 1), stoppingTimePmf_def]
  have hc1 : 1 ≤ 2 ∧ 2 - 1 + 0 ≤ m + 1 := by omega
  have hc2 : ¬ (1 ≤ 0 ∧ 2 + (0 - 1) ≤ m + 1) := by omega
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot),
    ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2), add_zero]
  have hch : ((m + 1).choose (2 - 1) : ℝ) = (m + 1 : ℝ) := by simp [Nat.choose_one_right]
  have hexp : m + 1 + 1 - 2 = m := by omega
  rw [hch, hexp]
  ring

/-- Closed form for `\bar{g}_S(p)` in Section 3 (line 596):
`\bar{g}_S(p) = 1 - 2 (p / (1 - p)) (1 + (p / (1 - p)) ln p)`. -/
theorem IsBirthProcess.shammaiAverageGirlShare_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiAverageGirlShare μ ξ =
      1 - 2 * (p / (1 - p)) * (1 + (p / (1 - p)) * Real.log p) := by
  rw [h.shammaiAverageGirlShare_eq_tsum]
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr h.lt_one
  have hq1 : q < 1 := sub_lt_self 1 h.pos
  have hq_abs : |q| < 1 := abs_lt.mpr ⟨by linarith, hq1⟩
  have hp0 : p ≠ 0 := h.pos.ne'
  have hq_ne : q ≠ 0 := hq0.ne'
  have h1q : 1 - q = p := by dsimp [q]; ring
  have hs_lin : Summable (fun m : ℕ ↦ (m : ℝ) * q ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs]; exact hq_abs)).summable
  have hs_geom : Summable (fun m : ℕ ↦ q ^ m) :=
    (hasSum_geometric_of_abs_lt_one hq_abs).summable
  have hs_log_all : HasSum (fun n : ℕ ↦ q ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log p) := by
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hq_abs
    rw [h1q] at hlog
    push_cast
    exact hlog
  have hs_log_tail : (∑' m : ℕ, q ^ (m + 2) / (m + 2 : ℝ)) = -Real.log p - q := by
    have hsplit := hs_log_all.summable.tsum_eq_zero_add
    rw [hs_log_all.tsum_eq] at hsplit
    simp only [zero_add, pow_one, Nat.cast_one, div_one] at hsplit
    have hcongr : (∑' m : ℕ, q ^ (m + 1 + 1) / ((m + 1 + 1 : ℕ) : ℝ)) =
        ∑' m : ℕ, q ^ (m + 2) / (m + 2 : ℝ) := by
      refine tsum_congr fun m ↦ ?_
      push_cast; ring
    rw [hcongr] at hsplit
    linarith
  have hs_part1 : Summable (fun m : ℕ ↦ p ^ 2 * ((m : ℝ) * q ^ m - q ^ m)) :=
    (hs_lin.sub hs_geom).mul_left (p ^ 2)
  have hs_part2 : Summable (fun m : ℕ ↦ (2 * p ^ 2 / q ^ 2) * (q ^ (m + 2) / (m + 2 : ℝ))) := by
    have htail : Summable (fun m : ℕ ↦ q ^ (m + 2) / (m + 2 : ℝ)) := by
      have h1 := (summable_nat_add_iff 1).mpr hs_log_all.summable
      refine h1.congr fun m ↦ ?_
      push_cast; ring
    exact htail.mul_left (2 * p ^ 2 / q ^ 2)
  have hterm : ∀ m : ℕ,
      ((m + 1 : ℝ) * ((m : ℝ) / (m + 2 : ℝ)) * p ^ 2 * q ^ m) =
        p ^ 2 * ((m : ℝ) * q ^ m - q ^ m) +
        (2 * p ^ 2 / q ^ 2) * (q ^ (m + 2) / (m + 2 : ℝ)) := by
    intro m
    have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
    have hpow2 : q ^ (m + 2) = q ^ m * q ^ 2 := by rw [pow_add]
    rw [hpow2]
    field_simp [hq_ne, hm2]
    ring
  change (∑' m : ℕ, ((m + 1 : ℝ) * ((m : ℝ) / (m + 2 : ℝ)) * p ^ 2 * q ^ m)) = _
  simp_rw [hterm]
  rw [hs_part1.tsum_add hs_part2, tsum_mul_left, tsum_mul_left,
    hs_lin.tsum_sub hs_geom,
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs]; exact hq_abs)).tsum_eq,
    (hasSum_geometric_of_abs_lt_one hq_abs).tsum_eq,
    hs_log_tail, h1q]
  dsimp [q]
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  field_simp [hp0, h1p]
  ring

/-- Equal-probability value `\bar{g}_S(1/2) = 2 ln 2 - 1` in Section 3 (line 600). -/
theorem IsBirthProcess.shammaiAverageGirlShare_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    shammaiAverageGirlShare μ ξ = 2 * Real.log 2 - 1 := by
  rw [h.shammaiAverageGirlShare_eq]
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  norm_num
  ring

/-- Strict inequality `\bar{g}_S(1/2) < g_S(1/2) = 1/2` in Section 3 (line 604). -/
theorem IsBirthProcess.shammaiAverageGirlShare_half_lt
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    shammaiAverageGirlShare μ ξ < shammaiAggregateGirlShare μ ξ := by
  rw [h.shammaiAverageGirlShare_half, h.shammaiAggregateGirlShare_eq]
  have hlog2 : Real.log 2 < 3 / 4 := by
    have hdecomp : (2 : ℝ) = (7 / 6 : ℝ) ^ 4 * (2592 / 2401 : ℝ) := by norm_num
    have h1 : Real.log (7 / 6 : ℝ) ≤ 1 / 6 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)]
    have h2 : Real.log (2592 / 2401 : ℝ) ≤ 191 / 2401 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2592 / 2401 by norm_num)]
    rw [hdecomp, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    linarith
  linarith

/-- Strict inequality `\bar{g}_S(p) < g_S(p) = 1 - p` for all `p ∈ (0, 1)` in Section 3
(line 608): the within-family average girl share is strictly smaller than the aggregate share
for every boy birth probability `p ∈ (0, 1)`. -/
theorem IsBirthProcess.shammaiAverageGirlShare_lt_aggregate
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiAverageGirlShare μ ξ < shammaiAggregateGirlShare μ ξ := by
  rw [h.shammaiAverageGirlShare_eq, h.shammaiAggregateGirlShare_eq]
  have hp0 : 0 < p := h.pos
  have hp1 : p < 1 := h.lt_one
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  let f : ℝ → ℝ := fun x ↦ x⁻¹ - x + 2 * Real.log x
  have hf_anti : StrictAntiOn f (Set.Ioc 0 1) := by
    dsimp only [f]
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
    · refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_id.inv₀ fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1.ne').sub
          continuousOn_id
      · exact continuousOn_const.mul
          (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1.ne')
    · intro x hx
      rw [interior_Ioc] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hd : HasDerivAt (fun x : ℝ ↦ x⁻¹ - x + 2 * Real.log x)
          (-(x ^ 2)⁻¹ - 1 + 2 * x⁻¹) x := by
        convert ((hasDerivAt_inv hx0).sub (hasDerivAt_id x)).add
          ((Real.hasDerivAt_log hx0).const_mul 2) using 1
        ext y; simp [Pi.sub_apply, Pi.add_apply]
      rw [hd.deriv]
      have hneg : -(x ^ 2)⁻¹ - 1 + 2 * x⁻¹ = -((1 - x) ^ 2 / x ^ 2) := by
        field_simp [hx0]; ring
      rw [hneg]
      have hpos : 0 < (1 - x) ^ 2 / x ^ 2 := div_pos (sq_pos_of_pos (sub_pos.mpr hx.2))
        (sq_pos_of_pos hx.1)
      linarith
  have hfp : f 1 < f p := hf_anti ⟨hp0, hp1.le⟩ ⟨zero_lt_one, le_rfl⟩ hp1
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hfp
  have hmul : 0 < p * f p := mul_pos hp0 hfp
  have hident : p * f p = 1 - p ^ 2 + 2 * p * Real.log p := by
    dsimp [f]
    field_simp [hp0.ne']
  rw [hident] at hmul
  have hdiff : (1 - p) - (1 - 2 * (p / (1 - p)) * (1 + (p / (1 - p)) * Real.log p)) =
      (p / (1 - p) ^ 2) * (1 - p ^ 2 + 2 * p * Real.log p) := by
    field_simp [h1p0.ne']
    ring
  have hpos_diff : 0 < (1 - p) - (1 - 2 * (p / (1 - p)) * (1 + (p / (1 - p)) * Real.log p)) := by
    rw [hdiff]
    exact mul_pos (div_pos hp0 (sq_pos_of_pos h1p0)) hmul
  linarith

end DiscussionTheorems

end Papers.arxiv_2408_09387
