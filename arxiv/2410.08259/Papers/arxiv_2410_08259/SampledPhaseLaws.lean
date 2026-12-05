module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08259.RisingEdgesAndPhases

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Genuine Sampled-Phase Laws, Clock-Cycle Independence, and Two-Oscillator Witness

Direct stochastic laws for the actual sampled phase `sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k`
(`= Φ₁(T_k)`), one-cycle phase increment `Φ₁(T_{k+1}) - Φ₁(T_k)`, sampled bit
`sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k`, and clock-cycle independence from Theorem 1 and
Corollary 1 of David Lubicz and Maciej Skorski, *Quantifying Jitter Transfer for Differential
Measurement: Enhancing Security of Oscillator-Based TRNGs* (`arXiv:2410.08259v1`):

* **Singleton hitting time and measurability**: `risingEdgeTime_eq_hittingAfter_singleton`,
  `measurable_comap_risingEdgeTimeReal`, `measurable_sampledPhase`, and `measurable_sampledBit`.
* **Clock-cycle independence (`main.tex`, line 723)**:
  `indep_clockPeriodReal_stoppedMeasurableSpace`,
  `indepFun_clockPeriodReal_risingEdgeTimeReal`, and `iIndepFun_clockPeriodReal`.
* **Theorem 1 laws on `(W₀, W₁)` (`thm:main`, Eqs. (4)–(8))**:
  `map_risingEdgeTimeReal_prod_sampledPhase`, `hasLaw_sampledPhase`, `hasLaw_sampledPhase_sub`,
  `hasLaw_sampledPhase_sub_nigMeasure`, and `hasLaw_sampledBit`.
* **Corollary 1 on `sampledPhase` (`cor:mean_variance`, lines 176–184)**:
  `integral_sampledPhase_eq_add_mul_integral`, `integral_sampledPhase`,
  `variance_sampledPhase_eq_add`, and `variance_sampledPhase`.
* **Two-oscillator Wiener-space witness**: `exists_twoOscillator_wiener_witness` on
  `levyCiesielskiStdMeasure.prod levyCiesielskiStdMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_08259

/-! ### Section 1: Singleton Hitting Time and Comap / Process Measurability -/

/-- **Rising-edge singleton hitting identity** (`main.tex`, Eq. (3), line 105): on a continuous
path starting at `W₀ 0 ω = 0` with `ϕ₀ ≤ k`, hitting `[k, ∞)` coincides with hitting `{k}`. -/
theorem risingEdgeTime_eq_hittingAfter_singleton {Ω : Type*} {ϕ₀ f₀ σ₀ k : ℝ}
    {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0)
    (hk : ϕ₀ ≤ k) :
    risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω = hittingAfter (oscillatorPhase ϕ₀ f₀ σ₀ W₀) {k} 0 ω := by
  let Φ := oscillatorPhase ϕ₀ f₀ σ₀ W₀
  have hΦ : Continuous (Φ · ω) := continuous_oscillatorPhase ϕ₀ f₀ σ₀ hcont
  have hle_iff (t : ℝ≥0) :
      risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω ≤ t ↔ hittingAfter Φ {k} 0 ω ≤ t := by
    rw [risingEdgeTime_def, levelPassageTime_def, isClosed_Ici.hittingAfter_le_iff hΦ,
      isClosed_singleton.hittingAfter_le_iff hΦ]
    constructor
    · rintro ⟨u, ⟨hu0, hut⟩, huk⟩
      have hmem : k ∈ Icc (Φ 0 ω) (Φ u ω) := ⟨(oscillatorPhase_zero ϕ₀ f₀ σ₀ h0).trans_le hk, huk⟩
      obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hu0 hΦ.continuousOn hmem
      exact ⟨v, ⟨hv_mem.1, hv_mem.2.trans hut⟩, hv_eq⟩
    · rintro ⟨u, hu, hu_eq⟩
      exact ⟨u, hu, le_of_eq hu_eq.symm⟩
  cases ha : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω with
  | top =>
    cases hb : hittingAfter Φ {k} 0 ω with
    | top => rfl
    | coe t =>
      have hbad : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω ≤ t := (hle_iff t).mpr (by rw [hb])
      rw [ha] at hbad
      exact False.elim (WithTop.not_top_le_coe t hbad)
  | coe t =>
    have hb_le : hittingAfter Φ {k} 0 ω ≤ t := (hle_iff t).mp (by rw [ha])
    cases hb : hittingAfter Φ {k} 0 ω with
    | top => rw [hb] at hb_le; exact False.elim (WithTop.not_top_le_coe t hb_le)
    | coe s =>
      have ha_le : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω ≤ s := (hle_iff s).mpr (by rw [hb])
      rw [ha, WithTop.coe_le_coe] at ha_le
      rw [hb, WithTop.coe_le_coe] at hb_le
      exact congrArg WithTop.some (le_antisymm ha_le hb_le)

private lemma measurable_squareWave_aux (α : ℝ) : Measurable (squareWave α) := by
  have hfun : squareWave α = fun x ↦ if Int.fract x < α then (1 : ℝ) else 0 :=
    funext (squareWave_def α)
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

private lemma measurable_levelPassageTime_of_eval {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω))
    (a : ℝ) :
    Measurable (levelPassageTime X a) := by
  refine measurable_of_Iic fun u ↦ ?_
  cases u with
  | top =>
    have hpre : levelPassageTime X a ⁻¹' Iic ⊤ = univ := by ext ω; simp
    rw [hpre]
    exact MeasurableSet.univ
  | coe u =>
    let grid : (n : ℕ) → Fin (n + 2) → ℝ≥0 := fun n j ↦ ((j : ℝ≥0) / (n + 1 : ℝ≥0)) * u
    have hgrid_mem (n : ℕ) (j : Fin (n + 2)) : grid n j ∈ Icc 0 u := by
      refine ⟨bot_le, ?_⟩
      have hj : (j : ℝ≥0) ≤ (n + 1 : ℝ≥0) := by
        exact_mod_cast Nat.le_of_lt_succ j.isLt
      exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hj bot_le) bot_le).trans_eq (one_mul u)
    have hpre :
        levelPassageTime X a ⁻¹' Iic (u : WithTop ℝ≥0) =
          ⋂ m : ℕ, ⋃ n : ℕ, ⋃ j : Fin (n + 2),
            {ω | a - ((m : ℝ) + 1)⁻¹ ≤ X (grid n j) ω} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro hle m
        rw [levelPassageTime_def, isClosed_Ici.hittingAfter_le_iff (hcont ω)] at hle
        rcases hle with ⟨t, ⟨ht0, htu⟩, hat⟩
        rw [mem_Ici] at hat
        have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp ((hcont ω).continuousAt (x := t)) _
          hm_pos
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
        · have ht0' : t = 0 := le_antisymm htu ht0
          refine ⟨0, 0, ?_⟩
          have h0_eq : grid 0 0 = t := by simp [grid, ht0']
          rw [h0_eq]
          linarith
        · have hu_coe : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr hu_pos
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ hu_coe)
          have hn' : (u : ℝ) / ((n : ℝ) + 1) < δ := calc
            (u : ℝ) / ((n : ℝ) + 1) = (1 / ((n : ℝ) + 1)) * (u : ℝ) := by ring
            _ < (δ / (u : ℝ)) * (u : ℝ) := mul_lt_mul_of_pos_right hn hu_coe
            _ = δ := div_mul_cancel₀ δ hu_coe.ne'
          have hrat_nonneg : 0 ≤ (t : ℝ) / (u : ℝ) * ((n : ℝ) + 1) := by positivity
          have hrat_le : (t : ℝ) / (u : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
            have htu1 : (t : ℝ) / (u : ℝ) ≤ 1 :=
              (div_le_one hu_coe).mpr (NNReal.coe_le_coe.mpr htu)
            nlinarith
          let k : ℕ := ⌊(t : ℝ) / (u : ℝ) * ((n : ℝ) + 1)⌋₊
          have hk_le : k ≤ n + 1 := Nat.floor_le_of_le (by exact_mod_cast hrat_le)
          let j : Fin (n + 2) := ⟨k, Nat.lt_succ_of_le hk_le⟩
          have hk1 : (k : ℝ) ≤ (t : ℝ) / (u : ℝ) * ((n : ℝ) + 1) := Nat.floor_le hrat_nonneg
          have hk2 : (t : ℝ) / (u : ℝ) * ((n : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hgrid_coe : (grid n j : ℝ) = (k : ℝ) / ((n : ℝ) + 1) * (u : ℝ) := by
            simp [grid, j]
          have hdiff : dist (grid n j) t < δ := by
            rw [NNReal.dist_eq, hgrid_coe, abs_sub_lt_iff]
            have hstep : (t : ℝ) - (u : ℝ) / ((n : ℝ) + 1) < (k : ℝ) / ((n : ℝ) + 1) * (u : ℝ) := by
              have hdiv_lt : (t : ℝ) / (u : ℝ) - 1 / ((n : ℝ) + 1) < (k : ℝ) / ((n : ℝ) + 1) := by
                have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn1]
                linarith
              calc
                (t : ℝ) - (u : ℝ) / ((n : ℝ) + 1)
                    = ((t : ℝ) / (u : ℝ) - 1 / ((n : ℝ) + 1)) * (u : ℝ) := by
                      field_simp [hu_coe.ne']
                _ < (k : ℝ) / ((n : ℝ) + 1) * (u : ℝ) :=
                      mul_lt_mul_of_pos_right hdiv_lt hu_coe
            have hstep2 : (k : ℝ) / ((n : ℝ) + 1) * (u : ℝ) ≤ (t : ℝ) := by
              have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              calc
                (k : ℝ) / ((n : ℝ) + 1) * (u : ℝ)
                    ≤ ((t : ℝ) / (u : ℝ) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) * (u : ℝ) := by gcongr
                _ = (t : ℝ) := by field_simp [hu_coe.ne', hn1.ne']
            constructor <;> linarith
          have hX_dist : |X (grid n j) ω - X t ω| < ((m : ℝ) + 1)⁻¹ := by
            simpa only [Real.dist_eq] using hdist hdiff
          refine ⟨n, j, ?_⟩
          linarith [(abs_sub_lt_iff.mp hX_dist).2]
      · intro hm
        rw [levelPassageTime_le_iff_le_processRunningMax (hcont ω) u a]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
        obtain ⟨n, j, hmj⟩ := hm m
        have hsup := le_processRunningMax_of_mem_Icc (hcont ω) (hgrid_mem n j)
        have hinv : ((m : ℝ) + 1)⁻¹ < ε := by simpa only [one_div] using hm_lt
        linarith
    rw [hpre]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun j ↦ ?_
    exact measurableSet_le measurable_const (hX (grid n j))

private lemma measurable_comap_levelPassageTime {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (X · ω)) (a : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance] (levelPassageTime X a) := by
  have hpi : Measurable[MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance]
      (fun ω t ↦ X t ω) := Measurable.of_comap_le le_rfl
  exact @measurable_levelPassageTime_of_eval Ω
    (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance)
    X (fun t ↦ (measurable_pi_apply t).comp hpi) hcont a

private lemma comap_affineProcess_le {Ω : Type*} (a b c : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ a + (b * (t : ℝ) + c * W t ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ W t ω) inferInstance := by
  refine @Measurable.comap_le _ _ (MeasurableSpace.comap (fun ω t ↦ W t ω) inferInstance) _ _ ?_
  refine (@measurable_pi_iff Ω ℝ≥0 (fun _ ↦ ℝ)
    (MeasurableSpace.comap (fun ω t ↦ W t ω) inferInstance) _).mpr fun t ↦ ?_
  have hpi : Measurable[MeasurableSpace.comap (fun ω s ↦ W s ω) inferInstance]
      (fun ω s ↦ W s ω) := Measurable.of_comap_le le_rfl
  have hWt : Measurable[MeasurableSpace.comap (fun ω s ↦ W s ω) inferInstance]
      (fun ω ↦ W t ω) := (measurable_pi_apply t).comp hpi
  exact (((hWt.const_mul (m := MeasurableSpace.comap (fun ω s ↦ W s ω) inferInstance) c).const_add
    (m := MeasurableSpace.comap (fun ω s ↦ W s ω) inferInstance) (b * (t : ℝ))).const_add
    (m := MeasurableSpace.comap (fun ω s ↦ W s ω) inferInstance) a)

/-- `risingEdgeTime ϕ₀ f₀ σ₀ W₀ k` is measurable with respect to the $\sigma$-algebra generated
by the sample paths of `W₀`. -/
theorem measurable_comap_risingEdgeTime {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ)
    {W₀ : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W₀ · ω)) (k : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω t ↦ W₀ t ω) inferInstance]
      (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k) := by
  have hm_le := comap_affineProcess_le ϕ₀ f₀ σ₀ W₀
  exact (measurable_comap_levelPassageTime
    (fun ω ↦ continuous_oscillatorPhase ϕ₀ f₀ σ₀ (hcont ω)) k).mono hm_le le_rfl

/-- `risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k` is measurable with respect to the $\sigma$-algebra generated
by the sample paths of `W₀` (`main.tex`, Eq. (3) & Appendix A.1). -/
theorem measurable_comap_risingEdgeTimeReal {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ)
    {W₀ : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W₀ · ω)) (k : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω t ↦ W₀ t ω) inferInstance]
      (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) :=
  NNReal.continuous_coe.measurable.comp
    (@Measurable.untopD ℝ≥0 _ _ _ _ _ Ω
      (MeasurableSpace.comap (fun ω t ↦ W₀ t ω) inferInstance) 0 _
      (measurable_comap_risingEdgeTime ϕ₀ f₀ σ₀ hcont k))

private def dyadPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma dyadPoint_strictMono (n : ℕ) : StrictMono (dyadPoint n) := fun _ _ hab ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma dyadicCeilTime_mem_range_of_ne_top (n : ℕ) {u : WithTop ℝ≥0} (hu : u ≠ ⊤) :
    ∃ k : ℕ, dyadicCeilTime n u = (dyadPoint n k : WithTop ℝ≥0) := by
  cases u with
  | top => exact absurd rfl hu
  | coe r => exact ⟨⌈r * 2 ^ n⌉₊, dyadicCeilTime_coe n r⟩

private lemma dyadicCeilTime_untopD_tendsto (u : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (dyadicCeilTime n u).untopD 0) atTop (𝓝 (u.untopD 0)) := by
  cases u with
  | top => simp
  | coe r =>
    have htend := tendsto_dyadicCeilTime (r : WithTop ℝ≥0)
    have hcont : ContinuousAt (WithTop.untopD 0) (r : WithTop ℝ≥0) := by
      have heq : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
        filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
        cases x with
        | top => exact absurd rfl hx
        | coe _ => rfl
      exact (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' heq.symm
    exact hcont.tendsto.comp htend

private lemma measurable_dyadicCeilTime (n : ℕ) :
    Measurable (dyadicCeilTime n : WithTop ℝ≥0 → WithTop ℝ≥0) := by
  refine measurable_of_Iic fun u ↦ ?_
  cases u with
  | top =>
    have hpre : dyadicCeilTime n ⁻¹' Iic ⊤ = univ := by ext x; simp
    rw [hpre]
    exact MeasurableSet.univ
  | coe u =>
    have hpre : dyadicCeilTime n ⁻¹' Iic (u : WithTop ℝ≥0) =
        Iic (↑((⌊(u : ℝ≥0) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0) := by
      ext x
      exact dyadicCeilTime_le_coe_iff n x u
    rw [hpre]
    exact measurableSet_Iic

private lemma measurableSet_dyadicCell {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (n k : ℕ) :
    MeasurableSet {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)} := by
  cases k with
  | zero =>
    have hEq : {ω | dyadicCeilTime n (τ ω) = (dyadPoint n 0 : WithTop ℝ≥0)} = {ω | τ ω = 0} := by
      ext ω
      simp [dyadPoint, dyadicCeilTime_eq_zero_iff]
    rw [hEq]
    exact hτ (measurableSet_singleton 0)
  | succ k =>
    have hEq : {ω | dyadicCeilTime n (τ ω) = (dyadPoint n (k + 1) : WithTop ℝ≥0)} =
        {ω | τ ω ≤ (↑((⌊dyadPoint n (k + 1) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0)} \
          {ω | τ ω ≤ (↑((⌊dyadPoint n k * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_sdiff, ← dyadicCeilTime_le_coe_iff, not_le]
      constructor
      · intro h
        rw [h]
        exact ⟨le_rfl, WithTop.coe_lt_coe.mpr (dyadPoint_strictMono n (Nat.lt_succ_self k))⟩
      · rintro ⟨hle, hgt⟩
        have hne : τ ω ≠ ⊤ := fun htop ↦ by
          rw [htop, dyadicCeilTime_top] at hle
          exact WithTop.not_top_le_coe _ hle
        obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
        rw [hj] at hle hgt ⊢
        have hj1 : j ≤ k + 1 := (dyadPoint_strictMono n).le_iff_le.mp (WithTop.coe_le_coe.mp hle)
        have hj0 : k < j := (dyadPoint_strictMono n).lt_iff_lt.mp (WithTop.coe_lt_coe.mp hgt)
        have hjk : j = k + 1 := by omega
        rw [hjk]
    rw [hEq]
    exact (measurableSet_le hτ measurable_const).diff (measurableSet_le hτ measurable_const)

private lemma measurable_of_countable_disjoint_cover {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable ι] {E : ι → Set Ω} (hE_meas : ∀ k, MeasurableSet (E k))
    (g : ι → Ω → α) (hg : ∀ k, Measurable (g k)) (g₀ : Ω → α) (hg₀ : Measurable g₀)
    (f : Ω → α) (hf_mem : ∀ k ω, ω ∈ E k → f ω = g k ω)
    (hf_compl : ∀ ω, ω ∉ ⋃ k, E k → f ω = g₀ ω) :
    Measurable f := by
  intro s hs
  have hEq : f ⁻¹' s = ((⋃ k, E k)ᶜ ∩ g₀ ⁻¹' s) ∪ ⋃ k, (E k ∩ g k ⁻¹' s) := by
    ext ω
    by_cases hmem : ω ∈ ⋃ k, E k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_true_eq_false,
        false_and, false_or, mem_iUnion]
      exact ⟨fun hfs ↦ ⟨k, hk, by rwa [← hf_mem k ω hk]⟩, fun ⟨j, hj, hgj⟩ ↦ by rwa [hf_mem j ω hj]⟩
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_false_eq_true,
        true_and, mem_iUnion]
      have hnone : ¬ ∃ j, ω ∈ E j ∧ g j ω ∈ s := fun ⟨j, hj, _⟩ ↦ hmem (mem_iUnion.mpr ⟨j, hj⟩)
      simp only [hnone, or_false, hf_compl ω hmem]
  rw [hEq]
  exact ((MeasurableSet.iUnion hE_meas).compl.inter (hg₀ hs)).union
    (MeasurableSet.iUnion fun k ↦ (hE_meas k).inter (hg k hs))

private lemma measurable_eval_dyadicCeil_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {W₁ : ℝ≥0 → Ω → ℝ} (hW₁ : ∀ t, Measurable (W₁ t)) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) (n : ℕ) :
    Measurable (fun ω ↦ W₁ ((dyadicCeilTime n (τ ω)).untopD 0) ω) := by
  refine measurable_of_countable_disjoint_cover (fun k ↦ measurableSet_dyadicCell hτ n k)
    (fun k ω ↦ W₁ (dyadPoint n k) ω) (fun k ↦ hW₁ (dyadPoint n k))
    (W₁ 0) (hW₁ 0) _ (fun k ω hk ↦ ?_) (fun ω hnot ↦ ?_)
  · have hEq : dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0) := hk
    rw [hEq]; rfl
  · have htop : τ ω = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
      exact hnot (mem_iUnion.mpr ⟨k, hk⟩)
    simp [htop]

/-- Borel measurability of the genuine sampled phase `sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k`
when `W₀, W₁` have measurable coordinates and everywhere-continuous sample paths. -/
@[fun_prop]
theorem measurable_sampledPhase {Ω : Type*} [MeasurableSpace Ω] (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    {W₀ W₁ : ℝ≥0 → Ω → ℝ} (hW₀ : ∀ t, Measurable (W₀ t)) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (hW₁ : ∀ t, Measurable (W₁ t)) (hcont₁ : ∀ ω, Continuous (W₁ · ω)) (k : ℝ) :
    Measurable (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) := by
  let τ := risingEdgeTime ϕ₀ f₀ σ₀ W₀ k
  have hτ_meas : Measurable τ := measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀ hcont₀ k
  have hW₁_eval : Measurable (fun ω ↦ W₁ ((τ ω).untopD 0) ω) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n ω ↦ W₁ ((dyadicCeilTime n (τ ω)).untopD 0) ω)
      (fun n ↦ measurable_eval_dyadicCeil_of_measurable hW₁ hτ_meas n) ?_
    rw [tendsto_pi_nhds]
    intro ω
    exact ((hcont₁ ω).tendsto _).comp (dyadicCeilTime_untopD_tendsto (τ ω))
  have hreal : Measurable (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) :=
    measurable_risingEdgeTimeReal ϕ₀ f₀ σ₀ hW₀ hcont₀ k
  have heq : sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k =
      fun ω ↦ ϕ₁ + f₁ * risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω + σ₁ * W₁ ((τ ω).untopD 0) ω := by
    ext ω; simp [sampledPhase_def, oscillatorPhase_apply, risingEdgeTimeReal_def, τ]; ring
  rw [heq]
  exact ((hreal.const_mul f₁).const_add ϕ₁).add (hW₁_eval.const_mul σ₁)

/-- Borel measurability of the genuine sampled bit `sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k`
when `W₀, W₁` have measurable coordinates and everywhere-continuous sample paths. -/
@[fun_prop]
theorem measurable_sampledBit {Ω : Type*} [MeasurableSpace Ω] (α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    {W₀ W₁ : ℝ≥0 → Ω → ℝ} (hW₀ : ∀ t, Measurable (W₀ t)) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (hW₁ : ∀ t, Measurable (W₁ t)) (hcont₁ : ∀ ω, Continuous (W₁ · ω)) (k : ℝ) :
    Measurable (sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) :=
  (measurable_squareWave_aux α).comp
    (measurable_sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ hW₀ hcont₀ hW₁ hcont₁ k)

/-! ### Section 2: Independence of Clock Periods (`main.tex:723`) -/

private lemma indep_comap_of_ae_eq {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {X Y : Ω → α} (hXY : X =ᵐ[P] Y)
    (hind : Indep (.comap Y inferInstance) hτ.measurableSpace P) :
    Indep (.comap X inferInstance) hτ.measurableSpace P := by
  rw [Indep_iff] at hind ⊢
  rintro _ B ⟨A, hA, rfl⟩ hB
  have hpre : X ⁻¹' A =ᵐ[P] Y ⁻¹' A := hXY.mono fun ω hω ↦ by simp [hω]
  have hinter : (X ⁻¹' A ∩ B) =ᵐ[P] (Y ⁻¹' A ∩ B) := hpre.mono fun ω hω ↦ by simp [hω]
  rw [measure_congr hinter, measure_congr hpre]
  exact hind (Y ⁻¹' A) B ⟨A, hA, rfl⟩ hB

private lemma measurable_comap_driftedBrownian_levelPassageTime {Ω : Type*}
    (μ a : ℝ) {W' : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W' · ω)) :
    Measurable[MeasurableSpace.comap (fun ω t ↦ W' t ω) inferInstance]
      (fun ω ↦ (((levelPassageTime (driftedBrownian μ 1 W') a ω).untopD 0 : ℝ≥0) : ℝ)) := by
  have hm_le :
      MeasurableSpace.comap (fun ω t ↦ driftedBrownian μ 1 W' t ω) inferInstance ≤
        MeasurableSpace.comap (fun ω t ↦ W' t ω) inferInstance := by
    have hm' := comap_affineProcess_le 0 μ 1 W'
    have hfun : (fun ω (t : ℝ≥0) ↦ driftedBrownian μ 1 W' t ω) =
        fun ω (t : ℝ≥0) ↦ 0 + (μ * (t : ℝ) + 1 * W' t ω) := by
      ext ω t; simp [driftedBrownian_apply]
    simpa only [hfun] using hm'
  have hcont' (ω : Ω) : Continuous (driftedBrownian μ 1 W' · ω) :=
    continuous_driftedBrownian μ 1 (hcont ω)
  have hlp : Measurable[MeasurableSpace.comap (fun ω t ↦ W' t ω) inferInstance]
      (levelPassageTime (driftedBrownian μ 1 W') a) :=
    (measurable_comap_levelPassageTime hcont' a).mono hm_le le_rfl
  exact NNReal.continuous_coe.measurable.comp
    (@Measurable.untopD ℝ≥0 _ _ _ _ _ Ω
      (MeasurableSpace.comap (fun ω t ↦ W' t ω) inferInstance) 0 _ hlp)

/-- **Strong-Markov independence of the `k`-th clock period from `ℱ_{T_k}`** (`main.tex`,
Appendix A.1, line 723): for `0 < f₀`, `0 < σ₀`, and `ϕ₀ ≤ k`, `T_{k+1} - T_k` is independent of
the stopped $\sigma$-algebra `(isStoppingTime_risingEdgeTime ... k).measurableSpace`. -/
theorem indep_clockPeriodReal_stoppedMeasurableSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    Indep (.comap (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) inferInstance)
      (isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont k).measurableSpace P := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  let τk := risingEdgeTime ϕ₀ f₀ σ₀ W₀ k
  let W'k := shiftedBrownian W₀ τk
  have hW₀_meas : ∀ t, Measurable (W₀ t) := fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl
  have hτ_st : IsStoppingTime ℱ τk := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont k
  have hτ_meas : Measurable τk := measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀_meas hcont k
  have hτ_lt : ∀ᵐ ω ∂P, τk ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont h0 hf₀.le hσ₀ hk)
  have hτ_fin : ∀ᵐ ω ∂P, τk ω ≠ ⊤ := hτ_lt.mono fun _ h ↦ h.ne
  have hτ1_meas : Measurable (risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1)) :=
    measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀_meas hcont (k + 1)
  have hτ1_fin : ∀ᵐ ω ∂P, risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1) ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ1_meas measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont h0 hf₀.le hσ₀ (by linarith))
  have hcont' (ω : Ω) : Continuous (W'k · ω) :=
    ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  let Zk : Ω → ℝ := fun ω ↦
    (((levelPassageTime (driftedBrownian (f₀ / σ₀) 1 W'k) (1 / σ₀) ω).untopD 0 : ℝ≥0) : ℝ)
  have hZ_meas : Measurable[.comap (fun ω t ↦ W'k t ω) inferInstance] Zk :=
    measurable_comap_driftedBrownian_levelPassageTime (f₀ / σ₀) (1 / σ₀) hcont'
  have hind_Z : Indep (.comap Zk inferInstance) hτ_st.measurableSpace P :=
    indep_of_indep_of_le_left
      (indep_shiftedBrownian_stoppedMeasurableSpace hW₀ hcont hτ_st hτ_fin) hZ_meas.comap_le
  have hae_eq : clockPeriodReal ϕ₀ f₀ σ₀ W₀ k =ᵐ[P] Zk := by
    filter_upwards [hτ1_fin] with ω hω
    exact clockPeriodReal_eq_levelPassageTime_shiftedBrownian (hcont ω) (h0 ω) hk hσ₀ hω
  exact indep_comap_of_ae_eq hτ_st hae_eq hind_Z

/-- The `k`-th clock period `T_{k+1} - T_k` is independent of the `k`-th rising-edge time `T_k`. -/
theorem indepFun_clockPeriodReal_risingEdgeTimeReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    IndepFun (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) P := by
  rw [IndepFun_iff_Indep]
  let hτ_st := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont k
  have hT_meas : Measurable[hτ_st.measurableSpace] (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) :=
    NNReal.continuous_coe.measurable.comp
      (@Measurable.untopD ℝ≥0 _ _ _ _ _ Ω hτ_st.measurableSpace 0 _ hτ_st.measurable)
  exact indep_of_indep_of_le_right
    (indep_clockPeriodReal_stoppedMeasurableSpace hW₀ hcont h0 hf₀ hσ₀ hk) hT_meas.comap_le

/-- **Mutual independence of clock cycles** (`main.tex`, Theorem 1 proof, line 723): for
`ϕ₀ ≤ k₀`, the sequence of clock periods `(T_{k₀+j+1} - T_{k₀+j})_{j ∈ ℕ}` is mutually
independent under `P`. -/
theorem iIndepFun_clockPeriodReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk₀ : ϕ₀ ≤ k₀) :
    iIndepFun (fun j : ℕ ↦ clockPeriodReal ϕ₀ f₀ σ₀ W₀ (k₀ + j)) P := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  let C : ℕ → Ω → ℝ := fun j ω ↦ clockPeriodReal ϕ₀ f₀ σ₀ W₀ (k₀ + j) ω
  have hC_le_stopped (n : ℕ) {j : ℕ} (hj : j < n) :
      Measurable[(isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont (k₀ +
        n)).measurableSpace]
        (C j) := by
    let hτj := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont (k₀ + j)
    let hτj1 := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont (k₀ + j + 1)
    let hτn := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont (k₀ + n)
    have hle1 : ∀ ω, risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k₀ + j) ω ≤
        risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k₀ + n) ω := fun ω ↦
      risingEdgeTime_mono (hcont ω)
        (by have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj.le; linarith)
    have hle2 : ∀ ω, risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k₀ + j + 1) ω ≤
        risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k₀ + n) ω := fun ω ↦
      risingEdgeTime_mono (hcont ω) (by
        have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
        linarith)
    have hTj : Measurable[hτn.measurableSpace] (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ (k₀ + j)) :=
      (NNReal.continuous_coe.measurable.comp
        (@Measurable.untopD ℝ≥0 _ _ _ _ _ Ω hτj.measurableSpace 0 _ hτj.measurable)).mono
        (hτj.measurableSpace_mono hτn hle1) le_rfl
    have hTj1 : Measurable[hτn.measurableSpace]
        (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ (k₀ + j + 1)) :=
      (NNReal.continuous_coe.measurable.comp
        (@Measurable.untopD ℝ≥0 _ _ _ _ _ Ω hτj1.measurableSpace 0 _ hτj1.measurable)).mono
        (hτj1.measurableSpace_mono hτn hle2) le_rfl
    exact @Measurable.sub ℝ Ω _ _ hτn.measurableSpace _ _ _ hTj1 hTj
  have hrange : ∀ (N : ℕ) {f' : ℕ → Set Ω},
      (∀ i < N, MeasurableSet[.comap (C i) inferInstance] (f' i)) →
      P (⋂ i ∈ Finset.range N, f' i) = ∏ i ∈ Finset.range N, P (f' i) := by
    intro N
    induction N with
    | zero => intro f' _; simp
    | succ N ih =>
      intro f' hf'
      rw [Finset.prod_range_succ, Finset.range_add_one, Finset.set_biInter_insert]
      let hτN := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont (k₀ + N)
      have hindN : Indep (.comap (C N) inferInstance) hτN.measurableSpace P :=
        indep_clockPeriodReal_stoppedMeasurableSpace hW₀ hcont h0 hf₀ hσ₀
          (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have hinter_meas : MeasurableSet[hτN.measurableSpace] (⋂ i ∈ Finset.range N, f' i) := by
        refine @MeasurableSet.biInter _ _ hτN.measurableSpace _ _
          (Finset.finite_toSet (Finset.range N)).countable fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        exact (hC_le_stopped N hiN).comap_le _ (hf' i (Nat.lt_succ_of_lt hiN))
      have hfactor : P (f' N ∩ ⋂ i ∈ Finset.range N, f' i) =
          P (f' N) * P (⋂ i ∈ Finset.range N, f' i) :=
        (Indep_iff _ _ P).mp hindN _ _ (hf' N (Nat.lt_succ_self N)) hinter_meas
      rw [hfactor, ih fun i hi ↦ hf' i (Nat.lt_succ_of_lt hi), mul_comm]
  rw [iIndepFun_iff]
  intro s f' hf'
  let N : ℕ := (s.sup id) + 1
  let g' : ℕ → Set Ω := fun i ↦ if i ∈ s then f' i else univ
  have hg'_meas (i : ℕ) (_ : i < N) : MeasurableSet[.comap (C i) inferInstance] (g' i) := by
    by_cases his : i ∈ s
    · simpa [g', his] using hf' i his
    · simp [g', his, MeasurableSet.univ]
  have hsub : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hinter_eq : (⋂ i ∈ s, f' i) = ⋂ i ∈ Finset.range N, g' i := by
    ext ω
    simp only [mem_iInter, Finset.mem_range, g']
    constructor
    · intro h i _; split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi; simpa [hi] using h i (hsub i hi)
  have hprod_eq : (∏ i ∈ s, P (f' i)) = ∏ i ∈ Finset.range N, P (g' i) := by
    rw [← Finset.prod_subset (Finset.subset_iff.mpr fun i hi ↦ Finset.mem_range.mpr (hsub i hi))]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [g', hi]
    · intro i _ his; simp [g', his, measure_univ]
  rw [hinter_eq, hprod_eq, hrange N hg'_meas]

/-! ### Section 3: Genuine Sampled-Phase and Bit Laws on `(W₀, W₁)` (Theorem 1) -/

private lemma normalVarianceMeanKernel_eq_map_max (α β γ t : ℝ) :
    normalVarianceMeanKernel α β γ t =
      (gaussianReal 0 1).map (fun z : ℝ ↦ α + β * t + γ * √(max t 0) * z) := by
  have hcomp : (fun z : ℝ ↦ α + β * t + γ * √(max t 0) * z) =
      (fun y : ℝ ↦ (α + β * t) + y) ∘ (fun z : ℝ ↦ (γ * √(max t 0)) * z) := by ext z; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one, normalVarianceMeanKernel_def]
  congr 1
  apply NNReal.coe_injective
  have hmax : Real.toNNReal (γ ^ 2 * t) = Real.toNNReal (γ ^ 2 * max t 0) := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, mul_zero, Real.toNNReal_zero,
        Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) ht)]
    · rw [max_eq_left ht]
  rw [NNReal.coe_mk, hmax, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg γ) (le_max_right t 0)),
    mul_pow, Real.sq_sqrt (le_max_right t 0)]

private lemma continuous_integral_normalVarianceMeanKernel (α β γ : ℝ) (g : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun t : ℝ ↦ ∫ y, g (t, y) ∂normalVarianceMeanKernel α β γ t) := by
  have heq (t : ℝ) : (∫ y, g (t, y) ∂normalVarianceMeanKernel α β γ t) =
      ∫ z, g (t, α + β * t + γ * √(max t 0) * z) ∂gaussianReal 0 1 := by
    rw [normalVarianceMeanKernel_eq_map_max]
    exact integral_map
      (by fun_prop : Measurable fun z : ℝ ↦ α + β * t + γ * √(max t 0) * z).aemeasurable
      (g.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  simp_rw [heq]
  refine continuous_of_dominated
    (fun t ↦ (g.continuous.comp (by continuity)).measurable.aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall fun z ↦ g.norm_coe_le_norm _)
    (integrable_const ‖g‖) (Eventually.of_forall fun z ↦ g.continuous.comp (by continuity))

private lemma aemeasurable_of_countable_disjoint_cover {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable ι] {P : Measure Ω} {E : ι → Set Ω}
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE_disj : Pairwise (Function.onFun Disjoint E))
    (g : ι → Ω → α) (hg : ∀ k, AEMeasurable (g k) P) [Nonempty α]
    (f : Ω → α) (hf_mem : ∀ k ω, ω ∈ E k → f ω = g k ω)
    (hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k) :
    AEMeasurable f P := by
  classical
  let g' : ι → Ω → α := fun k ↦ (hg k).mk (g k)
  have hgg' : ∀ᵐ ω ∂P, ∀ k, g k ω = g' k ω := ae_all_iff.mpr fun k ↦ (hg k).ae_eq_mk
  let d₀ : α := Classical.arbitrary α
  let f' : Ω → α := fun ω ↦ if h : ∃ k, ω ∈ E k then g' h.choose ω else d₀
  have hf'_mem (k : ι) (ω : Ω) (hω : ω ∈ E k) : f' ω = g' k ω := by
    dsimp only [f']
    split_ifs with hex
    · have hch : hex.choose = k := by
        by_contra hne
        exact (Set.disjoint_left.mp (hE_disj hne)) hex.choose_spec hω
      rw [hch]
    · exact False.elim (hex ⟨k, hω⟩)
  have hf'_meas : Measurable f' :=
    measurable_of_countable_disjoint_cover hE_meas g' (fun k ↦ (hg k).measurable_mk)
      (fun _ ↦ d₀) measurable_const f' hf'_mem fun ω hnot ↦ by
        dsimp only [f']
        split_ifs with hex
        · exact False.elim (hnot (mem_iUnion.mpr hex))
        · rfl
  refine hf'_meas.aemeasurable.congr ?_
  filter_upwards [hcover, hgg'] with ω hωcov hωg
  obtain ⟨k, hk⟩ := mem_iUnion.mp hωcov
  rw [hf'_mem k ω hk, ← hωg k, hf_mem k ω hk]

private lemma aemeasurable_eval_stopping {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W₁ : ℝ≥0 → Ω → ℝ} (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ρ : Ω → WithTop ℝ≥0} (hρ : Measurable ρ) (hρ_fin : ∀ᵐ ω ∂P, ρ ω < ⊤) :
    AEMeasurable (fun ω ↦ W₁ ((ρ ω).untopD 0) ω) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ ?_)
    (Eventually.of_forall fun ω ↦ ((hcont₁ ω).tendsto _).comp (dyadicCeilTime_untopD_tendsto (ρ ω)))
  refine aemeasurable_of_countable_disjoint_cover
    (fun j ↦ measurableSet_dyadicCell hρ n j)
    (fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      exact hij ((dyadPoint_strictMono n).injective (WithTop.coe_injective (hi.symm.trans hj))))
    (fun j ω ↦ W₁ (dyadPoint n j) ω) (fun j ↦ hW₁.aemeasurable _)
    (fun ω ↦ W₁ ((dyadicCeilTime n (ρ ω)).untopD 0) ω)
    (fun j ω hj ↦ by rw [hj]; rfl) ?_
  filter_upwards [hρ_fin] with ω hω
  obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hω.ne
  exact mem_iUnion.mpr ⟨j, hj⟩

private lemma map_restrict_eq_of_indep {Ω β₁ β₂ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β₁] [MeasurableSpace β₂] {P : Measure Ω} {Z₁ : Ω → β₁} {Z₂ : Ω → β₂}
    (hind : Indep (.comap Z₁ inferInstance) (.comap Z₂ inferInstance) P)
    {E : Set Ω} (hE : MeasurableSet[.comap Z₁ inferInstance] E) {X : Ω → ℝ}
    (hX_m2 : Measurable[.comap Z₂ inferInstance] X) (hX : AEMeasurable X P) :
    (P.restrict E).map X = P E • P.map X := by
  refine Measure.ext fun S hS ↦ ?_
  have hX_E : AEMeasurable X (P.restrict E) := hX.mono_measure Measure.restrict_le_self
  rw [Measure.map_apply_of_aemeasurable hX_E hS, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hX hS,
    Measure.restrict_apply₀ (hX_E.nullMeasurable hS), inter_comm]
  exact (Indep_iff _ _ P).mp hind E (X ⁻¹' S) hE (hX_m2 hS)

private lemma map_sub_time_prod_affine_brownian_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ W₁ : ℝ≥0 → Ω → ℝ} (hW₀_meas : ∀ t, Measurable (W₀ t))
    (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    (hind : Indep (.comap (fun ω t ↦ W₀ t ω) inferInstance)
      (.comap (fun ω t ↦ W₁ t ω) inferInstance) P)
    {σ τ : Ω → WithTop ℝ≥0}
    (hσ : Measurable[.comap (fun ω t ↦ W₀ t ω) inferInstance] σ)
    (hτ : Measurable[.comap (fun ω t ↦ W₀ t ω) inferInstance] τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) (hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (α β γ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hΔT : HasLaw (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ)) ν P) :
    P.map (fun ω ↦
        ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ),
          α + β * ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ)) +
            γ * (W₁ ((τ ω).untopD 0) ω - W₁ ((σ ω).untopD 0) ω))) =
      ν.compProd (Kernel.mk (normalVarianceMeanKernel α β γ)
        (measurable_normalVarianceMeanKernel α β γ)) := by
  let κ : Kernel ℝ ℝ :=
    Kernel.mk (normalVarianceMeanKernel α β γ) (measurable_normalVarianceMeanKernel α β γ)
  have _ : IsMarkovKernel κ :=
    IsMarkovKernel.mk fun v ↦ isProbabilityMeasure_normalVarianceMeanKernel α β γ v
  have hm₀ : MeasurableSpace.comap (fun ω t ↦ W₀ t ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hW₀_meas).comap_le
  let ΔT : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ)
  let ΔW : Ω → ℝ := fun ω ↦ W₁ ((τ ω).untopD 0) ω - W₁ ((σ ω).untopD 0) ω
  let X : Ω → ℝ × ℝ := fun ω ↦ (ΔT ω, α + β * ΔT ω + γ * ΔW ω)
  let σn (n : ℕ) (ω : Ω) : ℝ≥0 := (dyadicCeilTime n (σ ω)).untopD 0
  let τn (n : ℕ) (ω : Ω) : ℝ≥0 := (dyadicCeilTime n (τ ω)).untopD 0
  let ΔTn (n : ℕ) (ω : Ω) : ℝ := (τn n ω : ℝ) - (σn n ω : ℝ)
  let ΔWn (n : ℕ) (ω : Ω) : ℝ := W₁ (τn n ω) ω - W₁ (σn n ω) ω
  let Xn (n : ℕ) (ω : Ω) : ℝ × ℝ := (ΔTn n ω, α + β * ΔTn n ω + γ * ΔWn n ω)
  have hσ_mΩ : Measurable σ := hσ.mono hm₀ le_rfl
  have hτ_mΩ : Measurable τ := hτ.mono hm₀ le_rfl
  have hΔTn_meas (n : ℕ) : Measurable (ΔTn n) := by
    have hτn : Measurable (τn n) := ((measurable_dyadicCeilTime n).comp hτ_mΩ).untopD 0
    have hσn : Measurable (σn n) := ((measurable_dyadicCeilTime n).comp hσ_mΩ).untopD 0
    exact (NNReal.continuous_coe.measurable.comp hτn).sub
      (NNReal.continuous_coe.measurable.comp hσn)
  have hcell_m0 (n : ℕ) (p : ℕ × ℕ) :
      MeasurableSet[.comap (fun ω t ↦ W₀ t ω) inferInstance]
        {ω | dyadicCeilTime n (σ ω) = (dyadPoint n p.1 : WithTop ℝ≥0) ∧
          dyadicCeilTime n (τ ω) = (dyadPoint n p.2 : WithTop ℝ≥0)} :=
    (@measurableSet_dyadicCell Ω _ σ hσ n p.1).inter (@measurableSet_dyadicCell Ω _ τ hτ n p.2)
  have hΔWn_aemeas (n : ℕ) : AEMeasurable (ΔWn n) P := by
    let E : ℕ × ℕ → Set Ω := fun p ↦
      {ω | dyadicCeilTime n (σ ω) = (dyadPoint n p.1 : WithTop ℝ≥0) ∧
        dyadicCeilTime n (τ ω) = (dyadPoint n p.2 : WithTop ℝ≥0)}
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun p q hpq ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
      apply hpq; ext
      · exact (dyadPoint_strictMono n).injective (WithTop.coe_injective (hp1.symm.trans hq1))
      · exact (dyadPoint_strictMono n).injective (WithTop.coe_injective (hp2.symm.trans hq2))
    have hcov : ∀ᵐ ω ∂P, ω ∈ ⋃ p : ℕ × ℕ, E p := by
      filter_upwards [hτ_fin] with ω hωτ
      have hωσ : σ ω < ⊤ := (hστ ω).trans_lt hωτ
      obtain ⟨i, hi⟩ := dyadicCeilTime_mem_range_of_ne_top n hωσ.ne
      obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hωτ.ne
      exact mem_iUnion.mpr ⟨(i, j), ⟨hi, hj⟩⟩
    refine aemeasurable_of_countable_disjoint_cover
      (fun p ↦ hm₀ _ (hcell_m0 n p)) hE_disj
      (fun p ω ↦ W₁ (dyadPoint n p.2) ω - W₁ (dyadPoint n p.1) ω)
      (fun p ↦ (hW₁.aemeasurable _).sub (hW₁.aemeasurable _))
      (ΔWn n) (fun p ω ⟨h1, h2⟩ ↦ by dsimp only [ΔWn, σn, τn]; rw [h1, h2]; rfl) hcov
  have hXn_aemeas (n : ℕ) : AEMeasurable (Xn n) P :=
    (hΔTn_meas n).aemeasurable.prodMk
      ((measurable_const.add ((hΔTn_meas n).const_mul β)).aemeasurable.add
        ((hΔWn_aemeas n).const_mul γ))
  have hX_tend : ∀ ω, Tendsto (fun n ↦ Xn n ω) atTop (𝓝 (X ω)) := fun ω ↦ by
    have hσt := dyadicCeilTime_untopD_tendsto (σ ω)
    have hτt := dyadicCeilTime_untopD_tendsto (τ ω)
    have hΔTt : Tendsto (fun n ↦ ΔTn n ω) atTop (𝓝 (ΔT ω)) :=
      ((NNReal.continuous_coe.tendsto _).comp hτt).sub
        ((NNReal.continuous_coe.tendsto _).comp hσt)
    have hΔWt : Tendsto (fun n ↦ ΔWn n ω) atTop (𝓝 (ΔW ω)) :=
      (((hcont₁ ω).tendsto _).comp hτt).sub (((hcont₁ ω).tendsto _).comp hσt)
    rw [nhds_prod_eq]
    exact hΔTt.prodMk ((tendsto_const_nhds.add (tendsto_const_nhds.mul hΔTt)).add
      (tendsto_const_nhds.mul hΔWt))
  have hX_aemeas : AEMeasurable X P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hXn_aemeas (Eventually.of_forall hX_tend)
  have hint_eq (g : (ℝ × ℝ) →ᵇ ℝ) :
      ∫ p, g p ∂(P.map X) = ∫ p, g p ∂(ν.compProd κ) := by
    let F : ℝ → ℝ := fun t ↦ ∫ y, g (t, y) ∂normalVarianceMeanKernel α β γ t
    have hF_cont : Continuous F := continuous_integral_normalVarianceMeanKernel α β γ g
    have hF_bound (t : ℝ) : ‖F t‖ ≤ ‖g‖ := by
      calc
        ‖F t‖ ≤ ∫ y, ‖g (t, y)‖ ∂normalVarianceMeanKernel α β γ t :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _y, ‖g‖ ∂normalVarianceMeanKernel α β γ t :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const ‖g‖) (Eventually.of_forall fun y ↦ g.norm_coe_le_norm (t, y))
        _ = ‖g‖ := by simp
    have hstep (n : ℕ) : ∫ ω, g (Xn n ω) ∂P = ∫ ω, F (ΔTn n ω) ∂P := by
      let E : ℕ × ℕ → Set Ω := fun p ↦
        {ω | dyadicCeilTime n (σ ω) = (dyadPoint n p.1 : WithTop ℝ≥0) ∧
          dyadicCeilTime n (τ ω) = (dyadPoint n p.2 : WithTop ℝ≥0)}
      have hE_meas (p : ℕ × ℕ) : MeasurableSet (E p) := hm₀ _ (hcell_m0 n p)
      have hE_disj : Pairwise (Function.onFun Disjoint E) := fun p q hpq ↦ by
        rw [Function.onFun, Set.disjoint_left]
        rintro ω ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
        apply hpq; ext
        · exact (dyadPoint_strictMono n).injective (WithTop.coe_injective (hp1.symm.trans hq1))
        · exact (dyadPoint_strictMono n).injective (WithTop.coe_injective (hp2.symm.trans hq2))
      have huniv_ae : (univ : Set Ω) =ᵐ[P] ⋃ p : ℕ × ℕ, E p := by
        filter_upwards [hτ_fin] with ω hωτ
        have hωσ : σ ω < ⊤ := (hστ ω).trans_lt hωτ
        obtain ⟨i, hi⟩ := dyadicCeilTime_mem_range_of_ne_top n hωσ.ne
        obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hωτ.ne
        have hmem : ω ∈ ⋃ p : ℕ × ℕ, E p := mem_iUnion.mpr ⟨(i, j), And.intro hi hj⟩
        exact ⟨fun _ ↦ hmem, fun _ ↦ mem_univ ω⟩
      have hg_int : Integrable (fun ω ↦ g (Xn n ω)) P :=
        Integrable.of_bound (g.continuous.aestronglyMeasurable.comp_aemeasurable (hXn_aemeas n)) ‖g‖
          (Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
      have hF_int : Integrable (fun ω ↦ F (ΔTn n ω)) P :=
        Integrable.of_bound (hF_cont.measurable.comp (hΔTn_meas n)).aestronglyMeasurable ‖g‖
          (Eventually.of_forall fun ω ↦ hF_bound _)
      have hcell_eq (p : ℕ × ℕ) :
          ∫ ω in E p, g (Xn n ω) ∂P = ∫ ω in E p, F (ΔTn n ω) ∂P := by
        by_cases hp : p.1 ≤ p.2
        · let u : ℝ≥0 := dyadPoint n p.2 - dyadPoint n p.1
          have hle_pt : dyadPoint n p.1 ≤ dyadPoint n p.2 := (dyadPoint_strictMono n).monotone hp
          have hu_real : (dyadPoint n p.2 : ℝ) - (dyadPoint n p.1 : ℝ) = (u : ℝ) :=
            (NNReal.coe_sub hle_pt).symm
          have hcongr_lhs : EqOn (fun ω ↦ g (Xn n ω))
              (fun ω ↦ g ((u : ℝ), α + β * (u : ℝ) +
                γ * (W₁ (dyadPoint n p.2) ω - W₁ (dyadPoint n p.1) ω))) (E p) := by
            intro ω ⟨h1, h2⟩
            have hΔT_val : ΔTn n ω = (u : ℝ) := by
              dsimp only [ΔTn, σn, τn]; rw [h1, h2]; exact hu_real
            have hΔW_val : ΔWn n ω = W₁ (dyadPoint n p.2) ω - W₁ (dyadPoint n p.1) ω := by
              dsimp only [ΔWn, σn, τn]; rw [h1, h2]; rfl
            dsimp only [Xn]
            rw [hΔT_val, hΔW_val]
          have hcongr_rhs : EqOn (fun ω ↦ F (ΔTn n ω)) (fun _ ↦ F (u : ℝ)) (E p) := by
            intro ω ⟨h1, h2⟩
            dsimp only [ΔTn, σn, τn]; rw [h1, h2]; exact congrArg F hu_real
          rw [setIntegral_congr_fun (hE_meas p) hcongr_lhs,
            setIntegral_congr_fun (hE_meas p) hcongr_rhs]
          let ΔWp : Ω → ℝ := fun ω ↦ W₁ (dyadPoint n p.2) ω - W₁ (dyadPoint n p.1) ω
          have hpi₁ : Measurable[.comap (fun ω t ↦ W₁ t ω) inferInstance]
              (fun ω t ↦ W₁ t ω) := Measurable.of_comap_le le_rfl
          have hΔWp_m1 : Measurable[.comap (fun ω t ↦ W₁ t ω) inferInstance] ΔWp :=
            @Measurable.sub ℝ Ω _ _ (.comap (fun ω t ↦ W₁ t ω) inferInstance) _ _ _
              ((measurable_pi_apply (dyadPoint n p.2)).comp hpi₁)
              ((measurable_pi_apply (dyadPoint n p.1)).comp hpi₁)
          have hΔWp_law := hW₁.hasLaw_sub_of_le hle_pt
          have hmap_Ep : (P.restrict (E p)).map ΔWp = P (E p) • gaussianReal 0 u := by
            rw [map_restrict_eq_of_indep hind (hcell_m0 n p) hΔWp_m1 hΔWp_law.aemeasurable]
            have hΔWp_eq : ΔWp = W₁ (dyadPoint n p.2) - W₁ (dyadPoint n p.1) := rfl
            rw [hΔWp_eq, hΔWp_law.map_eq]
          have hΔWp_ae : AEMeasurable ΔWp (P.restrict (E p)) :=
            hΔWp_law.aemeasurable.mono_measure Measure.restrict_le_self
          let hφ : ℝ → ℝ := fun z ↦ g ((u : ℝ), α + β * (u : ℝ) + γ * z)
          have hφ_cont : Continuous hφ := g.continuous.comp (by continuity)
          rw [← integral_map hΔWp_ae hφ_cont.aestronglyMeasurable, hmap_Ep,
            integral_smul_measure, setIntegral_const, smul_eq_mul, smul_eq_mul]
          congr 1
          have hmap_aff : (gaussianReal 0 u).map (fun z : ℝ ↦ α + β * (u : ℝ) + γ * z) =
              normalVarianceMeanKernel α β γ (u : ℝ) := by
            have hcomp : (fun z : ℝ ↦ α + β * (u : ℝ) + γ * z) =
                (fun y : ℝ ↦ (α + β * (u : ℝ)) + y) ∘ (fun z : ℝ ↦ γ * z) := by ext z; simp
            rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
              gaussianReal_map_const_add, mul_zero, zero_add, normalVarianceMeanKernel_def]
            congr 1
            apply NNReal.coe_injective
            rw [NNReal.coe_mul, NNReal.coe_mk,
              Real.coe_toNNReal _ (mul_nonneg (sq_nonneg γ) u.coe_nonneg)]
          dsimp only [F, hφ]
          symm
          rw [← hmap_aff]
          exact integral_map
            (by fun_prop : Measurable fun z : ℝ ↦ α + β * (u : ℝ) + γ * z).aemeasurable
            (g.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · have hEp_empty : E p = ∅ := by
            ext ω
            simp only [mem_empty_iff_false, iff_false, E, mem_ofPred_eq]
            rintro ⟨h1, h2⟩
            have hmono := monotone_dyadicCeilTime n (hστ ω)
            rw [h1, h2, WithTop.coe_le_coe] at hmono
            exact hp ((dyadPoint_strictMono n).le_iff_le.mp hmono)
          simp [hEp_empty]
      rw [← setIntegral_univ, setIntegral_congr_set huniv_ae,
        integral_iUnion hE_meas hE_disj hg_int.integrableOn]
      symm
      rw [← setIntegral_univ, setIntegral_congr_set huniv_ae,
        integral_iUnion hE_meas hE_disj hF_int.integrableOn]
      exact tsum_congr fun p ↦ (hcell_eq p).symm
    have hlim_lhs : Tendsto (fun n ↦ ∫ ω, g (Xn n ω) ∂P) atTop (𝓝 (∫ ω, g (X ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ g.continuous.aestronglyMeasurable.comp_aemeasurable (hXn_aemeas n))
        (integrable_const ‖g‖) (fun n ↦ Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
        (Eventually.of_forall fun ω ↦ (g.continuous.tendsto _).comp (hX_tend ω))
    have hlim_rhs : Tendsto (fun n ↦ ∫ ω, F (ΔTn n ω) ∂P) atTop (𝓝 (∫ ω, F (ΔT ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (hF_cont.measurable.comp (hΔTn_meas n)).aestronglyMeasurable)
        (integrable_const ‖g‖) (fun n ↦ Eventually.of_forall fun ω ↦ hF_bound _)
        (Eventually.of_forall fun ω ↦ (hF_cont.tendsto _).comp ?_)
      exact ((NNReal.continuous_coe.tendsto _).comp (dyadicCeilTime_untopD_tendsto (τ ω))).sub
        ((NNReal.continuous_coe.tendsto _).comp (dyadicCeilTime_untopD_tendsto (σ ω)))
    have hlim_rhs' : Tendsto (fun n ↦ ∫ ω, g (Xn n ω) ∂P) atTop (𝓝 (∫ ω, F (ΔT ω) ∂P)) := by
      simpa only [hstep] using hlim_rhs
    have hP_eq : ∫ ω, g (X ω) ∂P = ∫ ω, F (ΔT ω) ∂P := tendsto_nhds_unique hlim_lhs hlim_rhs'
    have hg_comp_int : Integrable g (ν.compProd κ) :=
      Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun p ↦ g.norm_coe_le_norm p)
    have hF_comp : ∫ ω, F (ΔT ω) ∂P = ∫ t, F t ∂ν := by
      change P[F ∘ ΔT] = ∫ t, F t ∂ν
      exact hΔT.integral_comp hF_cont.aestronglyMeasurable
    rw [integral_map hX_aemeas g.continuous.aestronglyMeasurable, hP_eq, hF_comp,
      Measure.integral_compProd hg_comp_int]
    rfl
  have _ : IsFiniteMeasure (P.map X) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hX_aemeas MeasurableSet.univ]
      exact measure_lt_top _ _⟩
  have _ : IsFiniteMeasure (ν.compProd κ) :=
    ⟨by rw [Measure.compProd_apply_univ]; exact measure_lt_top _ _⟩
  exact MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure hint_eq

/-- **Theorem 1 Eq. (4) conditional Gaussian joint law** (`thm:main`, lines 146–155):
the joint law of `(T_k, Φ₁(T_k))` equals the `compProd` of `IG((k - ϕ₀) / f₀, (k - ϕ₀)² / σ₀²)`
with the conditional normal variance-mean kernel `normalVarianceMeanKernel ϕ₁ f₁ σ₁`. -/
theorem map_risingEdgeTimeReal_prod_sampledPhase {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    P.map (fun ω ↦ (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω,
        sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω)) =
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)).compProd
        (Kernel.mk (normalVarianceMeanKernel ϕ₁ f₁ σ₁)
          (measurable_normalVarianceMeanKernel ϕ₁ f₁ σ₁)) := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have _ : IsProbabilityMeasure
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (div_pos hsub hf₀)
      (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀))
  have hW₀_meas : ∀ t, Measurable (W₀ t) := fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl
  have hm₀ : MeasurableSpace.comap (fun ω t ↦ W₀ t ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hW₀_meas).comap_le
  have hind : Indep (.comap (fun ω t ↦ W₀ t ω) inferInstance)
      (.comap (fun ω t ↦ W₁ t ω) inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp hindepW
  let τ := risingEdgeTime ϕ₀ f₀ σ₀ W₀ k
  have hτ_m0 : Measurable[.comap (fun ω t ↦ W₀ t ω) inferInstance] τ :=
    measurable_comap_risingEdgeTime ϕ₀ f₀ σ₀ hcont₀ k
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt (hτ_m0.mono hm₀ le_rfl) measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont₀ h0₀ hf₀.le hσ₀ hk.le)
  have hlaw_T : HasLaw (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ) -
      ((((0 : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ))
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) P := by
    have hfun : (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ) -
        ((((0 : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) =
        risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k := by
      ext ω; simp [risingEdgeTimeReal_def, τ]
    rw [hfun]
    exact hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hW₀ hcont₀ h0₀ hf₀ hσ₀ hk
  have hmain := map_sub_time_prod_affine_brownian_sub hW₀_meas hW₁ hcont₁ hind measurable_const
    hτ_m0 (fun _ ↦ bot_le) hτ_fin ϕ₁ f₁ σ₁ hlaw_T
  have hW₁_zero : ∀ᵐ ω ∂P, W₁ 0 ω = 0 := by
    have hz := hW₁.hasLaw_eval 0
    have hmap : P.map (W₁ 0) = Measure.dirac 0 := by
      simpa only [NNReal.coe_zero, gaussianReal_zero_var] using hz.map_eq
    have hzero : P (W₁ 0 ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hz.aemeasurable
        (measurableSet_singleton (0 : ℝ)).compl, hmap,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
      simp
    exact ae_iff.mpr hzero
  have hcongr :
      (fun ω ↦ (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω,
        sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω)) =ᵐ[P]
      (fun ω ↦ ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - ((((0 : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ),
        ϕ₁ + f₁ * ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - ((((0 : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) +
          σ₁ * (W₁ ((τ ω).untopD 0) ω - W₁ ((0 : WithTop ℝ≥0).untopD 0) ω))) := by
    filter_upwards [hW₁_zero] with ω hω0
    simp only [WithTop.untopD_zero, NNReal.coe_zero, sub_zero, hω0, risingEdgeTimeReal_def,
      sampledPhase_def, oscillatorPhase_apply, τ]
    ring_nf
  rw [Measure.map_congr hcongr]
  exact hmain

/-- **Theorem 1 Part 3, genuine sampled phase (`thm:main`, Eqs. (4)–(5), lines 146–155)**:
for independent Brownian motions `W₀, W₁`, `0 < f₀`, `0 < σ₀`, and `ϕ₀ < k`, the actual
sampled phase `sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k` has law
`sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k`. -/
theorem hasLaw_sampledPhase {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    HasLaw (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k)
      (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) P := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have _ : IsProbabilityMeasure
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (div_pos hsub hf₀)
      (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀))
  let κ : Kernel ℝ ℝ :=
    Kernel.mk (normalVarianceMeanKernel ϕ₁ f₁ σ₁) (measurable_normalVarianceMeanKernel ϕ₁ f₁ σ₁)
  have _ : IsMarkovKernel κ :=
    IsMarkovKernel.mk fun v ↦ isProbabilityMeasure_normalVarianceMeanKernel ϕ₁ f₁ σ₁ v
  let τ := risingEdgeTime ϕ₀ f₀ σ₀ W₀ k
  have hW₀_meas : ∀ t, Measurable (W₀ t) := fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl
  have hτ_meas : Measurable τ := measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀_meas hcont₀ k
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont₀ h0₀ hf₀.le hσ₀ hk.le)
  have hW₁_eval_ae : AEMeasurable (fun ω ↦ W₁ ((τ ω).untopD 0) ω) P :=
    aemeasurable_eval_stopping hW₁ hcont₁ hτ_meas hτ_fin
  have hS_ae : AEMeasurable (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) P := by
    have heq : sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k =
        fun ω ↦ ϕ₁ + f₁ * risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω + σ₁ * W₁ ((τ ω).untopD 0) ω := by
      ext ω; simp [sampledPhase_def, oscillatorPhase_apply, risingEdgeTimeReal_def, τ]; ring
    rw [heq]
    exact (((measurable_risingEdgeTimeReal ϕ₀ f₀ σ₀ hW₀_meas hcont₀ k).const_mul f₁).const_add
      ϕ₁).aemeasurable.add (hW₁_eval_ae.const_mul σ₁)
  have hprod_ae : AEMeasurable (fun ω ↦ (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω,
      sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω)) P :=
    (measurable_risingEdgeTimeReal ϕ₀ f₀ σ₀ hW₀_meas hcont₀ k).aemeasurable.prodMk hS_ae
  refine ⟨hS_ae, ?_⟩
  have hsnd := congrArg Measure.snd (map_risingEdgeTimeReal_prod_sampledPhase hindepW hW₀ hcont₀ h0₀
    hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk)
  change (P.map (fun ω ↦ (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω,
    sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω))).snd =
      ((inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)).compProd κ).snd at hsnd
  rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hprod_ae,
    Measure.snd_compProd] at hsnd
  change P.map (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) =
    (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)).bind
      (normalVarianceMeanKernel ϕ₁ f₁ σ₁) at hsnd
  rw [← normalVarianceMeanMixture_def, ← sampledPhaseLaw_def] at hsnd
  exact hsnd

/-- **Theorem 1 Part 4, genuine one-cycle phase increment (`thm:main`, Eq. (7), line 162)**:
for independent Brownian motions `W₀, W₁`, `0 < f₀`, `0 < σ₀`, and `ϕ₀ ≤ k`, the one-cycle
phase increment `Φ₁(T_{k+1}) - Φ₁(T_k)` has law `phaseIncrementLaw f₀ σ₀ f₁ σ₁`. -/
theorem hasLaw_sampledPhase_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ ≤ k) :
    HasLaw (fun ω ↦ sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ (k + 1) ω -
        sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω)
      (phaseIncrementLaw f₀ σ₀ f₁ σ₁) P := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  have _ : IsProbabilityMeasure (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (one_div_pos.mpr hf₀)
      (one_div_pos.mpr (sq_pos_of_pos hσ₀))
  let κ : Kernel ℝ ℝ :=
    Kernel.mk (normalVarianceMeanKernel 0 f₁ σ₁) (measurable_normalVarianceMeanKernel 0 f₁ σ₁)
  have _ : IsMarkovKernel κ :=
    IsMarkovKernel.mk fun v ↦ isProbabilityMeasure_normalVarianceMeanKernel 0 f₁ σ₁ v
  have hW₀_meas : ∀ t, Measurable (W₀ t) := fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl
  have hm₀ : MeasurableSpace.comap (fun ω t ↦ W₀ t ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hW₀_meas).comap_le
  have hind : Indep (.comap (fun ω t ↦ W₀ t ω) inferInstance)
      (.comap (fun ω t ↦ W₁ t ω) inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp hindepW
  let σ := risingEdgeTime ϕ₀ f₀ σ₀ W₀ k
  let τ := risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1)
  have hσ_m0 : Measurable[.comap (fun ω t ↦ W₀ t ω) inferInstance] σ :=
    measurable_comap_risingEdgeTime ϕ₀ f₀ σ₀ hcont₀ k
  have hτ_m0 : Measurable[.comap (fun ω t ↦ W₀ t ω) inferInstance] τ :=
    measurable_comap_risingEdgeTime ϕ₀ f₀ σ₀ hcont₀ (k + 1)
  have hστ : ∀ ω, σ ω ≤ τ ω := fun ω ↦ risingEdgeTime_mono (hcont₀ ω) (by linarith)
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt (hτ_m0.mono hm₀ le_rfl) measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont₀ h0₀ hf₀.le hσ₀ (by linarith))
  have hlaw_C := hasLaw_clockPeriodReal_inverseGaussianMeasure hW₀ hcont₀ h0₀ hf₀ hσ₀ hk
  have hmain := map_sub_time_prod_affine_brownian_sub hW₀_meas hW₁ hcont₁ hind hσ_m0 hτ_m0 hστ
    hτ_fin 0 f₁ σ₁ hlaw_C
  let Y : Ω → ℝ := fun ω ↦ sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ (k + 1) ω -
    sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω
  have hY_eq : Y = fun ω ↦
      0 + f₁ * ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ)) +
        σ₁ * (W₁ ((τ ω).untopD 0) ω - W₁ ((σ ω).untopD 0) ω) := by
    ext ω
    simp only [Y, sampledPhase_def, oscillatorPhase_apply, σ, τ]
    ring
  have hτ_meas : Measurable τ := hτ_m0.mono hm₀ le_rfl
  have hσ_meas : Measurable σ := hσ_m0.mono hm₀ le_rfl
  have hσ_fin : ∀ᵐ ω ∂P, σ ω < ⊤ := hτ_fin.mono fun ω hω ↦ (hστ ω).trans_lt hω
  have hY_ae : AEMeasurable Y P := by
    rw [hY_eq]
    exact ((hlaw_C.aemeasurable.const_mul f₁).const_add 0).add
      (((aemeasurable_eval_stopping hW₁ hcont₁ hτ_meas hτ_fin).sub
        (aemeasurable_eval_stopping hW₁ hcont₁ hσ_meas hσ_fin)).const_mul σ₁)
  have hprod_ae : AEMeasurable (fun ω ↦ (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω, Y ω)) P :=
    hlaw_C.aemeasurable.prodMk hY_ae
  refine ⟨hY_ae, ?_⟩
  have hsnd := congrArg Measure.snd hmain
  have hpair_eq : (fun ω ↦
      ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ),
        0 + f₁ * ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ)) +
          σ₁ * (W₁ ((τ ω).untopD 0) ω - W₁ ((σ ω).untopD 0) ω))) =
      fun ω ↦ (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω, Y ω) := by
    ext ω
    · simp [clockPeriodReal_def, risingEdgeTimeReal_def, σ, τ]
    · exact (congrFun hY_eq ω).symm
  change (P.map (fun ω ↦ ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ),
      0 + f₁ * ((((τ ω).untopD 0 : ℝ≥0) : ℝ) - (((σ ω).untopD 0 : ℝ≥0) : ℝ)) +
        σ₁ * (W₁ ((τ ω).untopD 0) ω - W₁ ((σ ω).untopD 0) ω)))).snd =
      ((inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)).compProd κ).snd at hsnd
  rw [hpair_eq, Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    hprod_ae, Measure.snd_compProd] at hsnd
  change P.map Y =
    (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)).bind (normalVarianceMeanKernel 0 f₁ σ₁) at hsnd
  rw [← normalVarianceMeanMixture_def, ← phaseIncrementLaw_def] at hsnd
  exact hsnd

/-- **Theorem 1 Part 4, genuine NIG law (`thm:main`, Eq. (8), lines 165–172)**:
for independent Brownian motions `W₀, W₁`, `0 < f₀, σ₀, f₁, σ₁`, and `ϕ₀ ≤ k`, the one-cycle
phase increment `Φ₁(T_{k+1}) - Φ₁(T_k)` has the Normal-Inverse Gaussian distribution
`nigMeasure (nigAlpha f₀ σ₀ f₁ σ₁) (nigBeta f₁ σ₁) 0 (nigDelta σ₀ σ₁)`. -/
theorem hasLaw_sampledPhase_sub_nigMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ : ℝ) {f₁ σ₁ : ℝ}
    (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁) {k : ℝ} (hk : ϕ₀ ≤ k) :
    HasLaw (fun ω ↦ sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ (k + 1) ω -
        sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω)
      (nigMeasure (nigAlpha f₀ σ₀ f₁ σ₁) (nigBeta f₁ σ₁) 0 (nigDelta σ₀ σ₁)) P := by
  rw [← phaseIncrementLaw_eq_nigMeasure hf₀ hσ₀ hf₁ hσ₁]
  exact hasLaw_sampledPhase_sub hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk

/-- **Exact law of the sampled bit `b_k = w(Φ₁(T_k))`** (`main.tex`, Eq. (3) & Theorem 1):
for independent Brownian motions `W₀, W₁`, `0 < f₀`, `0 < σ₀`, and `ϕ₀ < k`, `sampledBit` has the
pushforward law `(sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k).map (squareWave α)`. -/
theorem hasLaw_sampledBit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    (α : ℝ) {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ)
    {k : ℝ} (hk : ϕ₀ < k) :
    HasLaw (sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k)
      ((sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k).map (squareWave α)) P := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  exact ⟨(measurable_squareWave_aux α).comp_aemeasurable hS.aemeasurable, by
    have hcomp : sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k =
        squareWave α ∘ sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_squareWave_aux α).aemeasurable
      hS.aemeasurable, hS.map_eq]⟩

/-! ### Section 4: Genuine Corollary 1 (`cor:mean_variance`) on `sampledPhase` -/

/-- **Corollary 1 mean decomposition on `sampledPhase` (`cor:mean_variance`, line 180)**:
`E[Φ₁(T_k)] = ϕ₁ + f₁ E[T_k]`. -/
theorem integral_sampledPhase_eq_add_mul_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    ∫ ω, sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω ∂P =
      ϕ₁ + f₁ * ∫ ω, risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω ∂P := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  have hT := hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hW₀ hcont₀ h0₀ hf₀ hσ₀ hk
  rw [hS.integral_eq, hT.integral_eq]
  exact integral_id_sampledPhaseLaw_eq_add_mul_integral ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hk

/-- **Corollary 1 closed-form mean on `sampledPhase` (`cor:mean_variance`, line 180)**:
`E[Φ₁(T_k)] = ϕ₁ + (k - ϕ₀) * (f₁ / f₀)`. -/
theorem integral_sampledPhase {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    ∫ ω, sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω ∂P = ϕ₁ + (k - ϕ₀) * (f₁ / f₀) := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  rw [hS.integral_eq]
  exact integral_id_sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hk

/-- **Corollary 1 variance decomposition on `sampledPhase` (`cor:mean_variance`, line 181)**:
`Var[Φ₁(T_k)] = f₁² Var[T_k] + σ₁² E[T_k]`. -/
theorem variance_sampledPhase_eq_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    variance (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) P =
      f₁ ^ 2 * variance (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) P +
        σ₁ ^ 2 * ∫ ω, risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω ∂P := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  have hT := hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hW₀ hcont₀ h0₀ hf₀ hσ₀ hk
  rw [hS.variance_eq, hT.variance_eq, hT.integral_eq]
  exact variance_id_sampledPhaseLaw_eq_add ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hk

/-- **Corollary 1 closed-form variance on `sampledPhase` (`cor:mean_variance`, line 181)**:
`Var[Φ₁(T_k)] = (f₁² / f₀³) (k - ϕ₀) σ₀² + (k - ϕ₀) (σ₁² / f₀)`. -/
theorem variance_sampledPhase {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    variance (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) P =
      (f₁ ^ 2 / f₀ ^ 3) * (k - ϕ₀) * σ₀ ^ 2 + (k - ϕ₀) * (σ₁ ^ 2 / f₀) := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  rw [hS.variance_eq]
  exact variance_id_sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hk

/-! ### Section 5: Concrete Two-Oscillator Product Wiener Witness -/

private lemma isPreBrownianReal_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → Ω'} (hmp : MeasurePreserving f P P') {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P') :
    IsPreBrownianReal (fun t ω ↦ B t (f ω)) P :=
  ⟨fun I ↦ (hB.hasLaw I).comp ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩⟩

/-- **Concrete two-oscillator product Wiener witness** on
`levyCiesielskiStdMeasure.prod levyCiesielskiStdMeasure` with independent driving Brownian
motions `W₀ t ω := gluedWienerProcess t ω.1` and `W₁ t ω := gluedWienerProcess t ω.2`, verifying
`IndepFun`, genuine `sampledPhase`, one-cycle increment `Φ₁(T_{k+1}) - Φ₁(T_k)`, `sampledBit`,
and `iIndepFun_clockPeriodReal` at the Figure 1 oscillator parameters (`main.tex`, line 115). -/
theorem exists_twoOscillator_wiener_witness :
    let P₂ := levyCiesielskiStdMeasure.prod levyCiesielskiStdMeasure
    let W₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t ω ↦ gluedWienerProcess t ω.1
    let W₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t ω ↦ gluedWienerProcess t ω.2
    Nontrivial ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ∧
      IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P₂ ∧
      HasLaw (sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1)
        (sampledPhaseLaw 0 5 (1 / 50) 0 7 (1 / 50) 1) P₂ ∧
      (∫ ω, sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1 ω ∂P₂) = 7 / 5 ∧
      variance (sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1) P₂ =
        (7 ^ 2 / 5 ^ 3) * 1 * (1 / 50) ^ 2 + 1 * ((1 / 50) ^ 2 / 5) ∧
      HasLaw (fun ω ↦ sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ (1 + 1) ω -
          sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1 ω)
        (phaseIncrementLaw 5 (1 / 50) 7 (1 / 50)) P₂ ∧
      HasLaw (fun ω ↦ sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ (1 + 1) ω -
          sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1 ω)
        (nigMeasure (nigAlpha 5 (1 / 50) 7 (1 / 50)) (nigBeta 7 (1 / 50)) 0
          (nigDelta (1 / 50) (1 / 50))) P₂ ∧
      HasLaw (sampledBit (1 / 2) 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1)
        ((sampledPhaseLaw 0 5 (1 / 50) 0 7 (1 / 50) 1).map (squareWave (1 / 2))) P₂ ∧
      iIndepFun (fun j : ℕ ↦ clockPeriodReal 0 5 (1 / 50) W₀ (1 + j)) P₂ := by
  intro P₂ W₀ W₁
  have := isProbabilityMeasure_levyCiesielskiStdMeasure
  have hpi_meas : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) t ↦ gluedWienerProcess t ω) :=
    measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t
  have hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P₂ :=
    indepFun_prod hpi_meas hpi_meas
  have hW₀_pre : IsPreBrownianReal W₀ P₂ :=
    isPreBrownianReal_comp_measurePreserving measurePreserving_fst
      isPreBrownianReal_gluedWienerProcess_levyCiesielski
  have hW₁_pre : IsPreBrownianReal W₁ P₂ :=
    isPreBrownianReal_comp_measurePreserving measurePreserving_snd
      isPreBrownianReal_gluedWienerProcess_levyCiesielski
  have hW₀_smeas : ∀ t, StronglyMeasurable (W₀ t) :=
    fun t ↦ ((measurable_gluedWienerProcess t).comp measurable_fst).stronglyMeasurable
  have hW₀_filt := hW₀_pre.isFilteredPreBrownianReal_natural hW₀_smeas
  have hcont₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ continuous_gluedWienerProcess ω.1
  have hcont₁ : ∀ ω, Continuous (W₁ · ω) := fun ω ↦ continuous_gluedWienerProcess ω.2
  have h0₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ gluedWienerProcess_zero ω.1
  have hf₀ : (0 : ℝ) < 5 := by norm_num
  have hσ₀ : (0 : ℝ) < 1 / 50 := by norm_num
  have hf₁ : (0 : ℝ) < 7 := by norm_num
  have hk : (0 : ℝ) < 1 := by norm_num
  refine ⟨inferInstance, hindepW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasLaw_sampledPhase hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁ hf₀ hσ₀ 0 7 (1 / 50) hk
  · rw [integral_sampledPhase hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁ hf₀ hσ₀ 0 7 (1 / 50) hk]
    norm_num
  · rw [variance_sampledPhase hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁ hf₀ hσ₀ 0 7 (1 / 50) hk]
    norm_num
  · exact hasLaw_sampledPhase_sub hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁
      hf₀ hσ₀ 0 7 (1 / 50) hk.le
  · exact hasLaw_sampledPhase_sub_nigMeasure hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁
      hf₀ hσ₀ 0 hf₁ hσ₀ hk.le
  · exact hasLaw_sampledBit hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁
      (1 / 2) hf₀ hσ₀ 0 7 (1 / 50) hk
  · exact iIndepFun_clockPeriodReal hW₀_filt hcont₀ h0₀ hf₀ hσ₀ hk.le

end Papers.arxiv_2410_08259

end
