module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.ConvergingInitTightness

import Papers.arxiv_2406_12493.ConvergingInitLDP
import Papers.arxiv_2406_12493.LargeDeviations

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Data.EReal.Operations

/-!
# Localized Main PDMP LDP for $N$-Dependent Converging Initial Conditions

Formalizes `Lemma Main LDP` and `Theorem Main LDP` (`arXiv:2406.12493v1`, Section 1 lines
335–342 and Section 4) for $N$-dependent deterministic initial conditions
$(\hat{x}_0^N, \hat{u}_0^N) \to (\hat{x}_0, \hat{u}_0)$ on `PdmpAmbientPath M d m` without
a global positive-rate assumption:

1. **Localized bounds via rate clamping (`AmbientRateLocalization`)**:
   - `pdmpAmbientLaw_upper_bound_of_posRate_on`: localized closed-set LDP upper bound.
   - `pdmpAmbientLaw_lower_bound_of_posRate_on`: localized open-set LDP lower bound.
2. **`Lemma Main LDP` and `Theorem Main LDP` (`ConvergingInitMainLDP`)**:
   - `lemma_main_ldp_of_tendsto_init` and `theorem_main_ldp_of_tendsto_init` under Eq. (23)
     with converging $N$-dependent deterministic initial conditions.
   - `exists_nonvacuous_theorem_main_ldp_of_tendsto_init`: non-degenerate non-vacuity witness with
     strictly $N$-dependent initial conditions.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Rate-Clamping Localization on `PdmpAmbientPath` -/

section AmbientRateLocalization

private lemma pdmpTrajectory_agreeOn_of_flux_agreeOn_amb {M d m : ℕ} (sys : PdmpSystem M d m)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0)
    (ω : PdmpTrajectory sys) (ω' : PdmpTrajectory (clampRateSystem sys hε))
    (hflux : ∀ α, ∀ s ≤ T, ω'.flux α s = ω.flux α s) :
    (∀ s ≤ T, ω'.conc s = ω.conc s) ∧ (∀ s ≤ T, ω'.slow s = ω.slow s) := by
  let ω₂ : PdmpTrajectory sys := (clampCastTraj sys hε).symm ω'
  have hflux₂ : ∀ α, ∀ s ≤ T, ω₂.flux α s = ω.flux α s := fun α s hs ↦ hflux α s hs
  have hconc : ∀ s ≤ T, ω'.conc s = ω.conc s := fun s hs ↦ by
    ext i
    rw [ω'.conc_eq s i, ω.conc_eq s i]
    simp only [clampRateSystem_initConc, clampRateSystem_stoich]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hflux α s hs]
  have hslow : ∀ s ≤ T, ω'.slow s = ω.slow s := fun s hs ↦ by
    have hgron := pdmpTrajectory_slow_gronwall_bound sys ω₂ ω (T := (T : ℝ)) (δ := 0) le_rfl
      (fun α r hr ↦ by rw [hflux₂ α r (NNReal.coe_le_coe.mp hr), sub_self, abs_zero])
      (NNReal.coe_le_coe.mpr hs)
    simp only [mul_zero, gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hgron
    exact hgron
  exact ⟨hconc, hslow⟩

private lemma exists_seq_common_continuousAt_ge_amb {M : ℕ}
    (z₁ z₂ : Fin M → MonotoneCadlagHalfLine) (α : Fin M) {s T : ℝ≥0} (hsT : s < T) :
    ∃ seq : ℕ → ℝ≥0,
      (∀ k : ℕ, ContinuousAt (z₁ α).toSkorokhod (seq k) ∧
        ContinuousAt (z₂ α).toSkorokhod (seq k) ∧ s ≤ seq k ∧ seq k < T) ∧
      Tendsto seq atTop (𝓝 s) := by
  let D : Set ℝ≥0 :=
    { r : ℝ≥0 | ¬ ContinuousAt (z₁ α).toSkorokhod r } ∪
      { r : ℝ≥0 | ¬ ContinuousAt (z₂ α).toSkorokhod r }
  have hDc : D.Countable :=
    (countable_not_continuousAt_of_isCadlag (z₁ α).toSkorokhod.isCadlag).union
      (countable_not_continuousAt_of_isCadlag (z₂ α).toSkorokhod.isCadlag)
  have hmem : ∀ k : ℕ, (Set.Ioo s (min T (s + 1 / ((k : ℝ≥0) + 1))) \ D).Nonempty := by
    intro k
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    let b : ℝ≥0 := min T (s + 1 / ((k : ℝ≥0) + 1))
    have hsub : Set.Ioo (s : ℝ) (b : ℝ) ⊆ (fun r : ℝ≥0 ↦ (r : ℝ)) '' D := by
      rintro r ⟨hr1, hr2⟩
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr1.le
      refine ⟨Real.toNNReal r, hempty ⟨?_, ?_⟩, Real.coe_toNNReal r hr0⟩ <;>
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
    have hvol0 := measure_mono_null hsub ((hDc.image _).measure_zero volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith [NNReal.coe_lt_coe.mpr
      (lt_min hsT (lt_add_of_pos_right s (by positivity)) : s < b)]
  choose seq hseq using hmem
  refine ⟨seq, fun k ↦ ⟨?_, ?_, (hseq k).1.1.le, (hseq k).1.2.trans_le (min_le_left _ _)⟩, ?_⟩
  · by_contra hdisc; exact (hseq k).2 (Or.inl hdisc)
  · by_contra hdisc; exact (hseq k).2 (Or.inr hdisc)
  · rw [← NNReal.tendsto_coe]
    have hlim0 : Tendsto (fun k : ℕ ↦ (s : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (s : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun k ↦ NNReal.coe_le_coe.mpr (hseq k).1.1.le) fun k ↦ ?_
    have hlt := NNReal.coe_lt_coe.mpr ((hseq k).1.2.trans_le (min_le_right _ _))
    push_cast at hlt
    exact hlt.le

private lemma exists_horizon_nhds_ambient {M d m : ℕ}
    {W : Set (PdmpAmbientPath M d m)} (hW : IsOpen W)
    {p₀ : PdmpAmbientPath M d m} (hp₀ : p₀ ∈ W) :
    ∃ (T : ℝ≥0) (V : Set (PdmpAmbientPath M d m)),
      V ∈ 𝓝 p₀ ∧ V ⊆ W ∧
      ∀ p₁ ∈ V, ∀ p₂ : PdmpAmbientPath M d m,
        (∀ α, ∀ s ≤ T, p₂.flux α s = p₁.flux α s) →
        (∀ s ≤ T, p₂.conc s = p₁.conc s) →
        (∀ s ≤ T, p₂.slow s = p₁.slow s) →
        p₂ ∈ V := by
  have hmem : W ∈ 𝓝 p₀ := hW.mem_nhds hp₀
  rw [PdmpAmbientPath.isInducing_toTuple.nhds_eq_comap, mem_comap,
    PdmpAmbientPath.toTuple_def] at hmem
  obtain ⟨P, hP_nhds, hP_sub⟩ := hmem
  rw [nhds_prod_eq, nhds_prod_eq] at hP_nhds
  obtain ⟨U_z, hU_z, U_xu, hU_xu, hU_prod⟩ := Filter.mem_prod_iff.mp hP_nhds
  obtain ⟨U_x, hU_x, U_u, hU_u, hU_xu_prod⟩ := Filter.mem_prod_iff.mp hU_xu
  rw [nhds_pi] at hU_z
  obtain ⟨I, t_z, ht_z, ht_z_sub⟩ := Filter.mem_pi'.mp hU_z
  have hflux_ball : ∀ α : Fin M, ∃ (Tα : ℝ≥0) (ηα : ℝ), 0 < ηα ∧
      { y : MonotoneCadlagHalfLine | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (p₀.flux α).toSkorokhod y.toSkorokhod
          Tα γ < ηα } ⊆ t_z α := by
    intro α
    have hα : t_z α ∈ 𝓝 (p₀.flux α) := ht_z α
    rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.nhds_eq_comap, mem_comap] at hα
    obtain ⟨S, hS_nhds, hS_sub⟩ := hα
    obtain ⟨Tα, ηα, hηα, hball⟩ := ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mp hS_nhds
    exact ⟨Tα, ηα, hηα, fun y hy ↦ hS_sub (hball hy)⟩
  choose Tz ηz hηz htz_ball using hflux_ball
  obtain ⟨Tx, ηx, hηx, hUx_ball⟩ := ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mp hU_x
  obtain ⟨S_u, hSu_fin, hSu_prop, hSu_sub⟩ := ContinuousMap.mem_nhds_iff.mp hU_u
  have hSu_bdd : ∃ Tu : ℝ≥0, ∀ p ∈ S_u, ∀ t ∈ p.1, t ≤ Tu := by
    let B : Set ℝ≥0 := ⋃ p ∈ S_u, p.1
    have hB_cpt : IsCompact B := hSu_fin.isCompact_biUnion fun p hp ↦ (hSu_prop p.1 p.2 hp).1
    rcases B.eq_empty_or_nonempty with hBe | _
    · exact ⟨0, fun p hp t ht ↦ False.elim (by
        have : t ∈ B := Set.mem_biUnion hp ht
        rw [hBe] at this; exact this)⟩
    · obtain ⟨Tu, hTu⟩ := hB_cpt.bddAbove
      exact ⟨Tu, fun p hp t ht ↦ hTu (Set.mem_biUnion hp ht)⟩
  obtain ⟨Tu, hTu⟩ := hSu_bdd
  let T : ℝ≥0 := max (Finset.univ.sup Tz) (max Tx Tu)
  let V : Set (PdmpAmbientPath M d m) :=
    { p | (∀ α : Fin M, ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
            ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (p₀.flux α).toSkorokhod
              (p.flux α).toSkorokhod (Tz α) γ < ηz α) ∧
          (∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
            ProbabilityTheory.SkorokhodSpace.skorokhodCostAt p₀.conc p.conc Tx γ < ηx) ∧
          (∀ K U, (K, U) ∈ S_u → Set.MapsTo p.slow K U) }
  refine ⟨T, V, ?_, ?_, ?_⟩
  · have hV1 : { p : PdmpAmbientPath M d m | ∀ α : Fin M,
        ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
          ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (p₀.flux α).toSkorokhod
            (p.flux α).toSkorokhod (Tz α) γ < ηz α } ∈ 𝓝 p₀ := by
      have heq : { p : PdmpAmbientPath M d m | ∀ α : Fin M,
          ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
            ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (p₀.flux α).toSkorokhod
              (p.flux α).toSkorokhod (Tz α) γ < ηz α } =
          ⋂ α : Fin M, (fun p : PdmpAmbientPath M d m ↦ (p.flux α).toSkorokhod) ⁻¹'
            { y | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
              ProbabilityTheory.SkorokhodSpace.skorokhodCostAt (p₀.flux α).toSkorokhod y
                (Tz α) γ < ηz α } := by
        ext p; simp
      rw [heq]
      refine Filter.iInter_mem.mpr fun α ↦ ?_
      have hcont : Continuous (fun p : PdmpAmbientPath M d m ↦ (p.flux α).toSkorokhod) :=
        MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.comp
          ((continuous_apply α).comp PdmpAmbientPath.continuous_flux)
      exact hcont.continuousAt.preimage_mem_nhds
        (ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mpr ⟨Tz α, ηz α, hηz α, Subset.rfl⟩)
    have hV2 : { p : PdmpAmbientPath M d m |
        ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
          ProbabilityTheory.SkorokhodSpace.skorokhodCostAt p₀.conc p.conc Tx γ < ηx } ∈ 𝓝 p₀ :=
      PdmpAmbientPath.continuous_conc.continuousAt.preimage_mem_nhds
        (ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mpr ⟨Tx, ηx, hηx, Subset.rfl⟩)
    have hV3 : { p : PdmpAmbientPath M d m |
        ∀ K U, (K, U) ∈ S_u → Set.MapsTo p.slow K U } ∈ 𝓝 p₀ :=
      PdmpAmbientPath.continuous_slow.continuousAt.preimage_mem_nhds
        (ContinuousMap.mem_nhds_iff.mpr ⟨S_u, hSu_fin, hSu_prop, Subset.rfl⟩)
    exact Filter.inter_mem hV1 (Filter.inter_mem hV2 hV3)
  · intro p ⟨h1, h2, h3⟩
    have hz_mem : p.flux ∈ U_z := ht_z_sub fun α _ ↦ htz_ball α (h1 α)
    have hx_mem : p.conc ∈ U_x := hUx_ball h2
    have hu_mem : p.slow ∈ U_u := hSu_sub h3
    exact hP_sub (by
      change p.toTuple ∈ P
      rw [PdmpAmbientPath.toTuple_def]
      exact hU_prod ⟨hz_mem, hU_xu_prod ⟨hx_mem, hu_mem⟩⟩)
  · intro p₁ ⟨h1, h2, h3⟩ p₂ hflux hconc hslow
    refine ⟨fun α ↦ ?_, ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := h1 α
      refine ⟨γ, ?_⟩
      have hTα : Tz α ≤ T := (Finset.le_sup (Finset.mem_univ α)).trans (le_max_left _ _)
      have hsup_eq : ProbabilityTheory.SkorokhodSpace.distSupAt (p₀.flux α).toSkorokhod
          (p₂.flux α).toSkorokhod γ (Tz α) =
          ProbabilityTheory.SkorokhodSpace.distSupAt (p₀.flux α).toSkorokhod
            (p₁.flux α).toSkorokhod γ (Tz α) := by
        rw [ProbabilityTheory.SkorokhodSpace.distSupAt_def,
          ProbabilityTheory.SkorokhodSpace.distSupAt_def]
        refine iSup_congr fun t ↦ ?_
        change dist (p₀.flux α (γ t.1)) (p₂.flux α t.1) =
          dist (p₀.flux α (γ t.1)) (p₁.flux α t.1)
        rw [hflux α t.1 (t.2.trans hTα)]
      rwa [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def, hsup_eq,
        ← ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def]
    · obtain ⟨γ, hγ⟩ := h2
      refine ⟨γ, ?_⟩
      have hTx : Tx ≤ T := (le_max_left Tx Tu).trans (le_max_right _ _)
      have hsup_eq : ProbabilityTheory.SkorokhodSpace.distSupAt p₀.conc p₂.conc γ Tx =
          ProbabilityTheory.SkorokhodSpace.distSupAt p₀.conc p₁.conc γ Tx := by
        rw [ProbabilityTheory.SkorokhodSpace.distSupAt_def,
          ProbabilityTheory.SkorokhodSpace.distSupAt_def]
        refine iSup_congr fun t ↦ ?_
        rw [hconc t.1 (t.2.trans hTx)]
      rwa [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def, hsup_eq,
        ← ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def]
    · intro K U hKU t ht
      have htT : t ≤ T :=
        (hTu (K, U) hKU t ht).trans ((le_max_right Tx Tu).trans (le_max_right _ _))
      rw [hslow t htT]
      exact h3 K U hKU ht

/-- **Localized closed-set LDP upper bound under converging initial conditions**: for any PDMP
system `sys` and converging deterministic initial conditions
$(\hat{x}_0^N, \hat{u}_0^N) \to (\hat{x}_0, \hat{u}_0)$, every closed set
`A : Set (PdmpAmbientPath M d m)` on which all reaction rates stay uniformly positive over every
compact horizon $[0, T]$ satisfies the large deviation upper bound with rate
`pdmpAmbientRate sys`. -/
theorem pdmpAmbientLaw_upper_bound_of_posRate_on {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {A : Set (PdmpAmbientPath M d m)} (hA : IsClosed A)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ A, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s)) :
    limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N A)) atTop ≤
      -((⨅ p ∈ A, pdmpAmbientRate sys p : ℝ≥0∞) : EReal) := by
  let P_N := pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq
  let sysSeq : ℕ → PdmpSystem M d m := fun N ↦
    sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)
  have htight := isExponentiallyTight_pdmpAmbientLaw sys hConcNonneg hConcLim hSlowLim
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  obtain ⟨K, hK, hKc⟩ := isExponentiallyTight_iff_forall_real.mp htight (-z)
  have hAK_cpt : IsCompact (A ∩ K) := hK.inter_left hA
  let R_lim : Set (PdmpAmbientPath M d m) :=
    Set.range (PdmpAmbientPath.ofTraj (sys := sys))
  let AK_lim : Set (PdmpTrajectory sys) :=
    PdmpAmbientPath.ofTraj ⁻¹' ((A ∩ K) ∩ R_lim)
  have hAK_lim_cpt : IsCompact AK_lim := by
    let _ : MetricSpace (PdmpTrajectory sys) :=
      TopologicalSpace.metrizableSpaceMetric (PdmpTrajectory sys)
    have hAKR_cpt : IsCompact ((A ∩ K) ∩ R_lim) :=
      hAK_cpt.inter_right (PdmpAmbientPath.isClosed_range_ofTraj sys)
    rw [isCompact_iff_isSeqCompact]
    intro ω hω
    have hmem : ∀ n, PdmpAmbientPath.ofTraj (ω n) ∈ (A ∩ K) ∩ R_lim := fun n ↦ hω n
    obtain ⟨p_lim, hp_mem, φ, hφ_mono, hp_lim⟩ := hAKR_cpt.isSeqCompact hmem
    obtain ⟨ω_lim, rfl⟩ := hp_mem.2
    refine ⟨ω_lim, hp_mem, φ, hφ_mono, ?_⟩
    exact PdmpAmbientPath.isInducing_ofTraj.tendsto_nhds_iff.mpr hp_lim
  have hub_AK_T : ∀ T : ℕ,
      limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K)))
        atTop ≤
        -((⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω : ℝ≥0∞) : EReal) := by
    intro T
    obtain ⟨ε, hε, hε_A⟩ := hpos ((T + 1 : ℕ) : ℝ≥0)
    let sys' := clampRateSystem sys hε
    have hpos' : ∀ α x u, ε ≤ sys'.rate α x u := fun _ _ _ ↦ le_max_left _ _
    let P'_N := pdmpAmbientLaw sys' initConcSeq hConcNonneg initSlowSeq
    let S_T' : ℕ → Set (PdmpAmbientPath M d m) := fun k ↦
      { p' | ∃ N ≥ k, ∃ q ∈ (A ∩ K) ∩ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)),
        ∀ α, ∀ s ≤ ((T + 1 : ℕ) : ℝ≥0), p'.flux α s = q.flux α s }
    let F_T' : ℕ → Set (PdmpAmbientPath M d m) := fun k ↦ closure (S_T' k)
    have hmeas_le : ∀ (k N : ℕ), max 1 k ≤ N → P_N N (A ∩ K) ≤ P'_N N (F_T' k) := fun k N hN ↦ by
      have hN1 : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_left 1 k).trans hN)
      have hNk : k ≤ N := (le_max_right 1 k).trans hN
      have hsys_eq : sys'.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N) =
          clampRateSystem (sysSeq N) hε := rfl
      dsimp only [P_N, P'_N]
      rw [pdmpAmbientLaw_def, pdmpAmbientLaw_def,
        Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable
          hAK_cpt.isClosed.measurableSet,
        Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable
          isClosed_closure.measurableSet,
        pdmpLaw_def, pdmpLaw_def,
        Measure.map_apply (measurable_pdmpSamplePath (sysSeq N) N)
          (PdmpAmbientPath.continuous_ofTraj.measurable hAK_cpt.isClosed.measurableSet),
        Measure.map_apply (measurable_pdmpSamplePath _ N)
          (PdmpAmbientPath.continuous_ofTraj.measurable isClosed_closure.measurableSet)]
      refine measure_mono_ae ?_
      filter_upwards [ae_isGoodPoissonOmega M] with ω_p hω_p hmem
      change PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω_p) ∈ A ∩ K at hmem
      have hlow : ∀ α (s : ℝ≥0), s ≤ ((T + 1 : ℕ) : ℝ≥0) →
          ε ≤ (sysSeq N).rate α ((pdmpSamplePath (sysSeq N) N ω_p).conc s)
            ((pdmpSamplePath (sysSeq N) N ω_p).slow s) := fun α s hs ↦ by
        simpa [sysSeq] using hε_A _ hmem.1 α s hs
      have hagr := pdmpSamplePath_clamp_agreeOn (sysSeq N) hN1 hω_p ((T + 1 : ℕ) : ℝ≥0) hε hlow
      change PdmpAmbientPath.ofTraj (pdmpSamplePath
        (sys'.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)) N ω_p) ∈ F_T' k
      rw [hsys_eq]
      refine subset_closure ⟨N, hNk, PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω_p),
        ⟨hmem, ⟨_, rfl⟩⟩, fun α s hs ↦ ?_⟩
      rw [PdmpAmbientPath.ofTraj_flux, PdmpAmbientPath.ofTraj_flux]
      exact (hagr s hs).1 α
    have hldp' := hasLDP_pdmpAmbientLaw_of_posRate sys' hConcNonneg hConcLim hSlowLim hε hpos'
    have hlimsup_k : ∀ k : ℕ,
        limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K)))
          atTop ≤
          -((⨅ p' ∈ F_T' k, pdmpAmbientRate sys' p' : ℝ≥0∞) : EReal) := fun k ↦ by
      have hub := hldp'.upper_bound (F_T' k) isClosed_closure
      have hle := limsup_le_limsup ((eventually_ge_atTop (max 1 k)).mono fun N hN ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le k N hN))
          (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))
      exact hle.trans hub
    have hcrit : ∀ c : ℝ≥0∞, c < ⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω →
        ∃ k : ℕ, c ≤ ⨅ p' ∈ F_T' k, pdmpAmbientRate sys' p' := by
      intro c hc
      have hctop : c ≠ ⊤ := hc.ne_top
      by_contra hbad
      push Not at hbad
      have hstep : ∀ k : ℕ, ∃ p' ∈ F_T' k, pdmpAmbientRate sys' p' ≤ c := fun k ↦ by
        have hlt := hbad k
        by_contra hnone
        push Not at hnone
        exact not_le_of_gt hlt (le_iInf₂ fun p' hp' ↦ (hnone p' hp').le)
      choose p' hp'_F hp'_rate using hstep
      let _ : MetricSpace (PdmpAmbientPath M d m) :=
        TopologicalSpace.metrizableSpaceMetric (PdmpAmbientPath M d m)
      have hex_u : ∀ k : ℕ, ∃ u' ∈ S_T' k, dist u' (p' k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
        obtain ⟨u', hu'_S, hu'_dist⟩ :=
          Metric.mem_closure_iff.mp (hp'_F k) (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨u', hu'_S, by rwa [dist_comm]⟩
      choose u' hu'_S hu'_dist using hex_u
      have hdecomp : ∀ k : ℕ, ∃ (N : ℕ) (q : PdmpAmbientPath M d m),
          k ≤ N ∧ q ∈ A ∩ K ∧ q ∈ Set.range (PdmpAmbientPath.ofTraj (sys := sysSeq N)) ∧
          ∀ α, ∀ s ≤ ((T + 1 : ℕ) : ℝ≥0), (u' k).flux α s = q.flux α s := fun k ↦ by
        obtain ⟨N, hkN, q, ⟨hqAK, hqR⟩, hagr⟩ := hu'_S k
        exact ⟨N, q, hkN, hqAK, hqR, hagr⟩
      choose Nseq qseq hNseq_ge hqseq_AK hqseq_R hagr using hdecomp
      have hsub_cpt : IsCompact { p : PdmpAmbientPath M d m | pdmpAmbientRate sys' p ≤ c } :=
        (isGoodRateFunction_pdmpAmbientRate sys').isCompact_sublevel c hctop
      obtain ⟨p'_lim, hp'_lim_mem, φ₁, hφ₁_mono, hp'_lim⟩ := hsub_cpt.isSeqCompact hp'_rate
      obtain ⟨q_lim, hq_lim_AK, φ₂, hφ₂_mono, hq_lim⟩ :=
        hAK_cpt.isSeqCompact (fun k ↦ hqseq_AK (φ₁ k))
      let φ : ℕ → ℕ := φ₁ ∘ φ₂
      have hp'_sub : Tendsto (fun k ↦ p' (φ k)) atTop (𝓝 p'_lim) :=
        hp'_lim.comp hφ₂_mono.tendsto_atTop
      have hu'_sub : Tendsto (fun k ↦ u' (φ k)) atTop (𝓝 p'_lim) := by
        rw [Metric.tendsto_nhds] at hp'_sub ⊢
        intro δ hδ
        obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (half_pos hδ)
        have h1 := hp'_sub (δ / 2) (half_pos hδ)
        have h2 : ∀ᶠ k in atTop, dist (u' (φ k)) (p' (φ k)) < δ / 2 := by
          refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
          have hkφ : K₀ ≤ φ k := hk.trans ((hφ₁_mono.comp hφ₂_mono).id_le k)
          have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkφ 1)
          exact (hu'_dist (φ k)).trans_le (hdiv.trans hK₀.le)
        filter_upwards [h1, h2] with k hk1 hk2
        exact (dist_triangle (u' (φ k)) (p' (φ k)) p'_lim).trans_lt (by linarith)
      have hp'_lt : pdmpAmbientRate sys' p'_lim < ⊤ :=
        hp'_lim_mem.trans_lt (lt_top_iff_ne_top.mpr hctop)
      obtain ⟨ω'_lim, hω'_eq⟩ := mem_range_ofTraj_of_pdmpAmbientRate_lt_top sys' hp'_lt
      have hNseq_top : Tendsto (Nseq ∘ φ) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦
          (hk.trans ((hφ₁_mono.comp hφ₂_mono).id_le k)).trans (hNseq_ge (φ k))⟩
      choose ωqseq hωqseq using hqseq_R
      have hq_lim' : Tendsto (fun k ↦ PdmpAmbientPath.ofTraj (ωqseq (φ k))) atTop (𝓝 q_lim) :=
        hq_lim.congr fun k ↦ (hωqseq (φ k)).symm
      have hq_lim_R : q_lim ∈ R_lim :=
        isClosed_range_ofTraj_of_tendsto_init sys hConcNonneg hConcLim hSlowLim hNseq_top hq_lim'
      obtain ⟨ω_lim, hω_eq⟩ := hq_lim_R
      have hω_AK : ω_lim ∈ AK_lim := by
        change PdmpAmbientPath.ofTraj ω_lim ∈ (A ∩ K) ∩ R_lim
        rw [hω_eq]
        exact ⟨hq_lim_AK, ⟨ω_lim, hω_eq⟩⟩
      have hflux_eq : ∀ α : Fin M, ∀ s ≤ (T : ℝ≥0), ω'_lim.flux α s = ω_lim.flux α s := by
        intro α s hs
        have hTlt : s < ((T + 1 : ℕ) : ℝ≥0) := hs.trans_lt (by exact_mod_cast Nat.lt_succ_self T)
        obtain ⟨seq, hseq_prop, hseq_lim⟩ :=
          exists_seq_common_continuousAt_ge_amb ω'_lim.flux ω_lim.flux α hTlt
        have hseq_eq : ∀ m : ℕ, ω'_lim.flux α (seq m) = ω_lim.flux α (seq m) := by
          intro m
          have hu_lim_sk : Tendsto (fun k ↦ ((u' (φ k)).flux α).toSkorokhod) atTop
              (𝓝 (ω'_lim.flux α).toSkorokhod) := by
            have h1 :=
              MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp
                ((continuous_apply α).continuousAt.tendsto.comp
                  (PdmpAmbientPath.continuous_flux.continuousAt.tendsto.comp hu'_sub))
            simpa only [Function.comp_def, ← hω'_eq, PdmpAmbientPath.ofTraj_flux] using h1
          have hq_lim_sk : Tendsto (fun k ↦ ((qseq (φ k)).flux α).toSkorokhod) atTop
              (𝓝 (ω_lim.flux α).toSkorokhod) := by
            have h1 :=
              MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp
                ((continuous_apply α).continuousAt.tendsto.comp
                  (PdmpAmbientPath.continuous_flux.continuousAt.tendsto.comp hq_lim))
            simpa only [Function.comp_def, ← hω_eq, PdmpAmbientPath.ofTraj_flux, φ] using h1
          have h1 : Tendsto (fun k ↦ (u' (φ k)).flux α (seq m)) atTop
              (𝓝 (ω'_lim.flux α (seq m))) :=
            tendsto_apply_of_tendsto_skorokhod hu_lim_sk (hseq_prop m).1
          have h2 : Tendsto (fun k ↦ (qseq (φ k)).flux α (seq m)) atTop
              (𝓝 (ω_lim.flux α (seq m))) :=
            tendsto_apply_of_tendsto_skorokhod hq_lim_sk (hseq_prop m).2.1
          have heq_k : ∀ k : ℕ, (u' (φ k)).flux α (seq m) = (qseq (φ k)).flux α (seq m) := fun k ↦
            hagr (φ k) α (seq m) (hseq_prop m).2.2.2.le
          exact tendsto_nhds_unique h1 (by simpa only [heq_k] using h2)
        have hrc' : Tendsto (fun m ↦ ω'_lim.flux α (seq m)) atTop (𝓝 (ω'_lim.flux α s)) :=
          (continuousWithinAt_Ioi_iff_Ici.mp
            ((ω'_lim.flux α).toSkorokhod.isRightContinuous s)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Eventually.of_forall fun m ↦ (hseq_prop m).2.2.1))
        have hrc : Tendsto (fun m ↦ ω_lim.flux α (seq m)) atTop (𝓝 (ω_lim.flux α s)) :=
          (continuousWithinAt_Ioi_iff_Ici.mp
            ((ω_lim.flux α).toSkorokhod.isRightContinuous s)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Eventually.of_forall fun m ↦ (hseq_prop m).2.2.1))
        exact tendsto_nhds_unique hrc' (by simpa only [hseq_eq] using hrc)
      obtain ⟨hconc_eq, hslow_eq⟩ :=
        pdmpTrajectory_agreeOn_of_flux_agreeOn_amb sys hε (T : ℝ≥0) ω_lim ω'_lim hflux_eq
      have hrate_agree : ∀ α, ∀ s ≤ (T : ℝ≥0),
          sys.rate α (ω_lim.conc s) (ω_lim.slow s) =
            sys'.rate α (ω'_lim.conc s) (ω'_lim.slow s) := by
        intro α s hs
        rw [hconc_eq s hs, hslow_eq s hs]
        change sys.rate α (ω_lim.conc s) (ω_lim.slow s) =
          max ε (sys.rate α (ω_lim.conc s) (ω_lim.slow s))
        have hmem_A : PdmpAmbientPath.ofTraj ω_lim ∈ A := by
          rw [hω_eq]; exact hq_lim_AK.1
        have hε_val := hε_A (PdmpAmbientPath.ofTraj ω_lim) hmem_A α s
          (hs.trans (by exact_mod_cast Nat.le_succ T))
        simp only [PdmpAmbientPath.ofTraj_conc, PdmpAmbientPath.ofTraj_slow] at hε_val
        exact (max_eq_right hε_val).symm
      have hup_eq := pdmpRateUpTo_eq_of_agreeOn (T : ℝ≥0) ω_lim ω'_lim
        (fun α s hs ↦ (hflux_eq α s hs).symm)
        (fun s hs ↦ (hconc_eq s hs).symm)
        (fun s hs ↦ (hslow_eq s hs).symm)
        hrate_agree
      have hle_c : ⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω ≤ c := by
        refine (biInf_le (pdmpRateUpTo sys (T : ℝ≥0)) hω_AK).trans ?_
        refine hup_eq.trans_le ((pdmpRateUpTo_le_pdmpRate sys' (T : ℝ≥0) ω'_lim).trans ?_)
        simpa [← hω'_eq] using hp'_lim_mem
      exact not_lt_of_ge hle_c hc
    let J : ℝ≥0∞ := ⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω
    let L : EReal := -(limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K))) atTop)
    have hprob : ∀ N : ℕ, P_N N Set.univ = 1 := fun N ↦ by
      dsimp only [P_N]
      rw [pdmpAmbientLaw_def,
        Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable MeasurableSet.univ,
        Set.preimage_univ, pdmpLaw_def,
        Measure.map_apply (measurable_pdmpSamplePath _ N) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    have hL_nonneg : (0 : EReal) ≤ L := by
      have hle0 : limsup (fun N : ℕ ↦
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K))) atTop ≤ 0 := by
        refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun N ↦ ?_)
        have hlog : ENNReal.log (P_N N (A ∩ K)) ≤ 0 := by
          rw [← ENNReal.log_one]
          exact ENNReal.log_monotone ((measure_mono (Set.subset_univ _)).trans_eq (hprob N))
        exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2) hlog
      exact EReal.le_neg.mp (by simpa using hle0)
    have hJ_le : J ≤ L.toENNReal := by
      by_contra! hlt
      obtain ⟨c, hLc, hcJ⟩ := exists_between hlt
      obtain ⟨k, hk⟩ := hcrit c hcJ
      have hc_le_L : (c : EReal) ≤ L := by
        have h := EReal.le_neg.mp (hlimsup_k k)
        exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hk).trans h
      rw [← EReal.coe_toENNReal hL_nonneg, EReal.coe_ennreal_le_coe_ennreal_iff] at hc_le_L
      exact not_lt_of_ge hc_le_L hLc
    rw [EReal.le_neg]
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hJ_le).trans_eq (EReal.coe_toENNReal hL_nonneg)
  have hmini : (⨆ T : ℕ, ⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω) =
      ⨅ ω ∈ AK_lim, pdmpRate sys ω := by
    rw [iSup_iInf_eq_iInf_iSup_of_isCompact hAK_lim_cpt
      (fun ω _ _ _ h ↦ pdmpRateUpTo_mono sys (Nat.cast_le.mpr h) ω)
      (fun T ↦ lowerSemicontinuous_pdmpRateUpTo sys (T : ℝ≥0))]
    exact iInf_congr fun ω ↦ iInf_congr fun _ ↦ (pdmpRate_eq_iSup_pdmpRateUpTo sys ω).symm
  have hub_AK_lim : limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K))) atTop ≤
      -((⨅ ω ∈ AK_lim, pdmpRate sys ω : ℝ≥0∞) : EReal) := by
    rw [← hmini, EReal.le_neg]
    set L : EReal := -(limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K))) atTop)
    have hT_neg : ∀ T : ℕ, ((⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω : ℝ≥0∞) : EReal) ≤ L :=
      fun T ↦ EReal.le_neg.mp (hub_AK_T T)
    have hL_nonneg : (0 : EReal) ≤ L := (EReal.coe_ennreal_nonneg _).trans (hT_neg 0)
    have hle_toENN : (⨆ T : ℕ, ⨅ ω ∈ AK_lim, pdmpRateUpTo sys (T : ℝ≥0) ω) ≤ L.toENNReal :=
      iSup_le fun T ↦ by
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hL_nonneg]
        exact hT_neg T
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_toENN).trans_eq
      (EReal.coe_toENNReal hL_nonneg)
  have hinf_le : (⨅ p ∈ A, pdmpAmbientRate sys p) ≤ ⨅ ω ∈ AK_lim, pdmpRate sys ω := by
    refine le_iInf₂ fun ω hω ↦ ?_
    have h1 := biInf_le (pdmpAmbientRate sys) hω.1.1
    simpa only [pdmpAmbientRate_ofTraj] using h1
  have hub_AK : limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N (A ∩ K))) atTop ≤ (z : EReal) :=
    hub_AK_lim.trans ((EReal.neg_le_neg_iff.mpr
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)).trans hz.le)
  have hub_Kc : limsup (fun N : ℕ ↦
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N Kᶜ)) atTop ≤ (z : EReal) := by
    have : -((-z : ℝ) : EReal) = (z : EReal) := by simp [← EReal.coe_neg]
    exact this ▸ hKc.le
  have hsub : A ⊆ (A ∩ K) ∪ Kᶜ := fun p hp ↦ by
    by_cases hpK : p ∈ K
    · exact Or.inl ⟨hp, hpK⟩
    · exact Or.inr hpK
  have hle_add : ∀ N : ℕ, P_N N A ≤ P_N N (A ∩ K) + P_N N Kᶜ :=
    fun N ↦ (measure_mono hsub).trans (measure_union_le (A ∩ K) Kᶜ)
  exact ((limsup_le_limsup (Eventually.of_forall fun N ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle_add N))
      (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))).trans_eq
    (TauCeti.Probability.limsup_mul_log_add
      (tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop) _ _)).trans
    (max_le hub_AK hub_Kc)

/-- **Localized open-set LDP lower bound under converging initial conditions**: for any PDMP
system `sys` and converging deterministic initial conditions
$(\hat{x}_0^N, \hat{u}_0^N) \to (\hat{x}_0, \hat{u}_0)$, every open set
`O : Set (PdmpAmbientPath M d m)` on which all reaction rates stay uniformly positive over every
compact horizon $[0, T]$ satisfies the large deviation lower bound with rate
`pdmpAmbientRate sys`. -/
theorem pdmpAmbientLaw_lower_bound_of_posRate_on {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {O : Set (PdmpAmbientPath M d m)} (hO : IsOpen O)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s)) :
    -((⨅ p ∈ O, pdmpAmbientRate sys p : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N O)) atTop := by
  let P_N := pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq
  let sysSeq : ℕ → PdmpSystem M d m := fun N ↦
    sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]
  intro p₀ hp₀
  rcases eq_top_or_lt_top (pdmpAmbientRate sys p₀) with htop | hlt
  · simp [htop]
  obtain ⟨ω₀, rfl⟩ := mem_range_ofTraj_of_pdmpAmbientRate_lt_top sys hlt
  obtain ⟨T₁, V₁, hV₁_nhds, hV₁_sub, hV₁_dep⟩ := exists_horizon_nhds_ambient hO hp₀
  let U : Set (PdmpAmbientPath M d m) := interior V₁
  have hU_open : IsOpen U := isOpen_interior
  have hp₀_U : PdmpAmbientPath.ofTraj ω₀ ∈ U := mem_interior_iff_mem_nhds.mpr hV₁_nhds
  obtain ⟨T₂', V₂, hV₂_nhds, hV₂_sub, hV₂_dep⟩ := exists_horizon_nhds_ambient hU_open hp₀_U
  let T₂ : ℝ≥0 := max T₁ T₂'
  obtain ⟨ε, hε, hε_O⟩ := hpos T₂
  let sys' := clampRateSystem sys hε
  have hpos' : ∀ α x u, ε ≤ sys'.rate α x u := fun _ _ _ ↦ le_max_left _ _
  let P'_N := pdmpAmbientLaw sys' initConcSeq hConcNonneg initSlowSeq
  have hmeas_le : ∀ N : ℕ, 0 < N → P'_N N U ≤ P_N N O := fun N hN ↦ by
    have hsys_eq : sys'.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N) =
        clampRateSystem (sysSeq N) hε := rfl
    dsimp only [P'_N, P_N]
    rw [pdmpAmbientLaw_def, pdmpAmbientLaw_def,
      Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable hU_open.measurableSet,
      Measure.map_apply PdmpAmbientPath.continuous_ofTraj.measurable hO.measurableSet,
      pdmpLaw_def, pdmpLaw_def,
      Measure.map_apply (measurable_pdmpSamplePath _ N)
        (PdmpAmbientPath.continuous_ofTraj.measurable hU_open.measurableSet),
      Measure.map_apply (measurable_pdmpSamplePath (sysSeq N) N)
        (PdmpAmbientPath.continuous_ofTraj.measurable hO.measurableSet)]
    refine measure_mono_ae ?_
    filter_upwards [ae_isGoodPoissonOmega M] with ω_p hω_p hmem'
    rw [Set.mem_preimage, Set.mem_preimage] at hmem' ⊢
    rw [hsys_eq] at hmem'
    let p₁ : PdmpAmbientPath M d m :=
      PdmpAmbientPath.ofTraj (pdmpSamplePath (clampRateSystem (sysSeq N) hε) N ω_p)
    let p₂ : PdmpAmbientPath M d m :=
      PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω_p)
    have hp₁_V₁ : p₁ ∈ V₁ := interior_subset hmem'
    have hp₁_O : p₁ ∈ O := hV₁_sub hp₁_V₁
    have hlow : ∀ α (s : ℝ≥0), s ≤ T₂ →
        ε ≤ (sysSeq N).rate α ((pdmpSamplePath (clampRateSystem (sysSeq N) hε) N ω_p).conc s)
          ((pdmpSamplePath (clampRateSystem (sysSeq N) hε) N ω_p).slow s) := fun α s hs ↦ by
      simpa [sysSeq, p₁] using hε_O p₁ hp₁_O α s hs
    have hagr := pdmpSamplePath_clamp_agreeOn_of_clamp (sysSeq N) hN hω_p T₂ hε hlow
    have hp₂_V₁ : p₂ ∈ V₁ := by
      refine hV₁_dep p₁ hp₁_V₁ p₂ (fun α s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · dsimp only [p₁, p₂]
        rw [PdmpAmbientPath.ofTraj_flux, PdmpAmbientPath.ofTraj_flux]
        exact ((hagr s (hs.trans (le_max_left T₁ T₂'))).1 α).symm
      · dsimp only [p₁, p₂]
        rw [PdmpAmbientPath.ofTraj_conc, PdmpAmbientPath.ofTraj_conc]
        exact (hagr s (hs.trans (le_max_left T₁ T₂'))).2.1.symm
      · dsimp only [p₁, p₂]
        rw [PdmpAmbientPath.ofTraj_slow, PdmpAmbientPath.ofTraj_slow]
        exact (hagr s (hs.trans (le_max_left T₁ T₂'))).2.2.symm
    exact hV₁_sub hp₂_V₁
  have hldp' := hasLDP_pdmpAmbientLaw_of_posRate sys' hConcNonneg hConcLim hSlowLim hε hpos'
  have hlb_U : -((⨅ p' ∈ U, pdmpAmbientRate sys' p' : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P'_N N U))
        atTop :=
    hldp'.lower_bound U hU_open
  have hliminf_le : liminf (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P'_N N U)) atTop ≤
      liminf (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (P_N N O)) atTop :=
    liminf_le_liminf ((eventually_ge_atTop 1).mono fun N hN ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le N hN))
        (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).2))
  let ω₀_ext : PdmpTrajectory sys' := meanFieldContinuation sys' (clampCastTraj sys hε ω₀) T₂
  let p₀_ext : PdmpAmbientPath M d m := PdmpAmbientPath.ofTraj ω₀_ext
  have hp₀_ext_mem : p₀_ext ∈ U := by
    refine hV₂_sub (hV₂_dep (PdmpAmbientPath.ofTraj ω₀) (mem_of_mem_nhds hV₂_nhds) p₀_ext
      (fun α s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_))
    · dsimp only [p₀_ext]
      rw [PdmpAmbientPath.ofTraj_flux, PdmpAmbientPath.ofTraj_flux]
      exact meanFieldContinuation_flux_eq_of_le sys' (clampCastTraj sys hε ω₀) T₂
        (hs.trans (le_max_right T₁ T₂'))
    · dsimp only [p₀_ext]
      rw [PdmpAmbientPath.ofTraj_conc, PdmpAmbientPath.ofTraj_conc]
      exact meanFieldContinuation_conc_eq_of_le sys' (clampCastTraj sys hε ω₀) T₂
        (hs.trans (le_max_right T₁ T₂'))
    · dsimp only [p₀_ext]
      rw [PdmpAmbientPath.ofTraj_slow, PdmpAmbientPath.ofTraj_slow]
      exact meanFieldContinuation_slow_eq_of_le sys' (clampCastTraj sys hε ω₀) T₂
        (hs.trans (le_max_right T₁ T₂'))
  have hrate_ext_le :
      pdmpAmbientRate sys' p₀_ext ≤ pdmpAmbientRate sys (PdmpAmbientPath.ofTraj ω₀) := by
    rw [pdmpAmbientRate_ofTraj, pdmpAmbientRate_ofTraj, pdmpRate_def]
    refine le_iInf₂ fun zdot hzdot ↦ ?_
    have hzdot' : ∀ α, HasLocallyIntegrableDeriv ((clampCastTraj sys hε ω₀).flux α) (zdot α) :=
      hzdot
    refine (pdmpRate_meanFieldContinuation_le sys' (clampCastTraj sys hε ω₀) T₂ zdot hzdot').trans
      (Finset.sum_le_sum fun α _ ↦ ?_)
    have hcongr : EqOn
        (fun r : ℝ ↦ reactionCostENN
          (sys'.rate α ((clampCastTraj sys hε ω₀).conc r.toNNReal)
            ((clampCastTraj sys hε ω₀).slow r.toNNReal)) (zdot α r))
        (fun r : ℝ ↦ reactionCostENN
          (sys.rate α (ω₀.conc r.toNNReal) (ω₀.slow r.toNNReal)) (zdot α r))
        (Set.Ioo (0 : ℝ) (T₂ : ℝ)) := fun r hr ↦ by
      have hr_le : r.toNNReal ≤ T₂ := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
      have hrate_lb := hε_O (PdmpAmbientPath.ofTraj ω₀) hp₀ α r.toNNReal hr_le
      simp only [PdmpAmbientPath.ofTraj_conc, PdmpAmbientPath.ofTraj_slow] at hrate_lb
      change reactionCostENN (max ε (sys.rate α (ω₀.conc r.toNNReal) (ω₀.slow r.toNNReal)))
        (zdot α r) = _
      rw [max_eq_right hrate_lb]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    exact lintegral_mono_set Set.Ioo_subset_Ioi_self
  have hinf_le : (⨅ p' ∈ U, pdmpAmbientRate sys' p') ≤
      pdmpAmbientRate sys (PdmpAmbientPath.ofTraj ω₀) :=
    (biInf_le (pdmpAmbientRate sys') hp₀_ext_mem).trans hrate_ext_le
  exact ((EReal.neg_le_neg_iff.mpr
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)).trans hlb_U).trans hliminf_le

end AmbientRateLocalization

/-! ### 2. Main LDP with Converging Deterministic Initial Conditions -/

section ConvergingInitMainLDP

/-- **`Lemma Main LDP` (with $N$-dependent converging deterministic initial conditions)**:
for any limiting PDMP system `sys`, sequences
$(\hat{x}_0^N, \hat{u}_0^N) \to (\hat{x}_0, \hat{u}_0)$ with $\hat{x}_0^N \ge 0$, and any
closed set $\mathcal{A}$ and open set $\mathcal{O}$ in `PdmpAmbientPath M d m` satisfying
Eq. (23) on compact horizons $[0, T]$, the path laws
`pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq` satisfy the closed-set upper bound and
open-set lower bound with good rate function `pdmpAmbientRate sys`. -/
theorem lemma_main_ldp_of_tendsto_init {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {A O : Set (PdmpAmbientPath M d m)} (hA : IsClosed A) (hO : IsOpen O)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ A ∪ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s)) :
    IsGoodRateFunction (pdmpAmbientRate sys) ∧
      (limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N A)) atTop ≤
        -((⨅ p ∈ A, pdmpAmbientRate sys p : ℝ≥0∞) : EReal)) ∧
      (-((⨅ p ∈ O, pdmpAmbientRate sys p : ℝ≥0∞) : EReal) ≤
        liminf (fun N : ℕ ↦
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N O)) atTop) := by
  have hposA : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ A, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s) := by
    intro T; obtain ⟨ε, hε, h⟩ := hpos T; exact ⟨ε, hε, fun p hp ↦ h p (Or.inl hp)⟩
  have hposO : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s) := by
    intro T; obtain ⟨ε, hε, h⟩ := hpos T; exact ⟨ε, hε, fun p hp ↦ h p (Or.inr hp)⟩
  refine ⟨isGoodRateFunction_pdmpAmbientRate sys, ?_, ?_⟩
  · exact pdmpAmbientLaw_upper_bound_of_posRate_on sys hConcNonneg hConcLim hSlowLim hA hposA
  · exact pdmpAmbientLaw_lower_bound_of_posRate_on sys hConcNonneg hConcLim hSlowLim hO hposO

/-- **`Theorem Main LDP` (`arXiv:2406.12493v1`, Section 1 lines 335–342 & Theorem 1.1, Eq. (23))**:
for any limiting PDMP system `sys`, $N$-dependent deterministic initial conditions
$\hat{x}_0^N \ge 0$ with $\hat{x}_0^N \to \hat{x}_0$ and $\hat{u}_0^N \to \hat{u}_0$, and any
closed set $\mathcal{A}$ and open set $\mathcal{O}$ in `PdmpAmbientPath M d m` such that for
every $T > 0$,
$\inf_{(z, x, u) \in \mathcal{A} \cup \mathcal{O}} \inf_{\alpha \in \mathscr{R}} \inf_{s \in [0, T]}
\lambda_\alpha(x(s), u(s)) > 0$, the ambient rate functional $\mathcal{J}$ (`pdmpAmbientRate sys`,
agreeing with `pdmpRate sys` on $\Upsilon$ and `⊤` outside) is a good rate function and satisfies:
- $\limsup_{N \to \infty} N^{-1} \log \mathbb{P}((z, x, u) \in \mathcal{A}) \le
  -\inf_{p \in \mathcal{A}} \mathcal{J}(p)$,
- $\liminf_{N \to \infty} N^{-1} \log \mathbb{P}((z, x, u) \in \mathcal{O}) \ge
  -\inf_{p \in \mathcal{O}} \mathcal{J}(p)$. -/
theorem theorem_main_ldp_of_tendsto_init {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {A O : Set (PdmpAmbientPath M d m)} (hA : IsClosed A) (hO : IsOpen O)
    (hpos : ∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ A ∪ O, ∀ α : Fin M, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s)) :
    IsGoodRateFunction (pdmpAmbientRate sys) ∧
      (limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N A)) atTop ≤
        -((⨅ p ∈ A, pdmpAmbientRate sys p : ℝ≥0∞) : EReal)) ∧
      (-((⨅ p ∈ O, pdmpAmbientRate sys p : ℝ≥0∞) : EReal) ≤
        liminf (fun N : ℕ ↦
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N O)) atTop) :=
  lemma_main_ldp_of_tendsto_init sys hConcNonneg hConcLim hSlowLim hA hO hpos

/-- Non-degenerate non-vacuity witness for `theorem_main_ldp_of_tendsto_init` with strictly
$N$-dependent converging initial conditions
$\hat{x}_0^N = 1 + (N + 1)^{-1} \to 1$ and $\hat{u}_0^N = (N + 1)^{-1} \to 0$. -/
theorem exists_nonvacuous_theorem_main_ldp_of_tendsto_init :
    ∃ (sys : PdmpSystem 2 2 2) (initConcSeq : ℕ → Fin 2 → ℝ) (initSlowSeq : ℕ → Fin 2 → ℝ)
      (A O : Set (PdmpAmbientPath 2 2 2)),
      (∀ N i, 0 ≤ initConcSeq N i) ∧
      Tendsto initConcSeq atTop (𝓝 sys.initConc) ∧
      Tendsto initSlowSeq atTop (𝓝 sys.initSlow) ∧
      initConcSeq 0 ≠ sys.initConc ∧
      initSlowSeq 0 ≠ sys.initSlow ∧
      A.Nonempty ∧ O.Nonempty ∧ A ≠ Set.univ ∧ O ≠ Set.univ ∧ IsClosed A ∧ IsOpen O ∧
      (∀ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
        ∀ p ∈ A ∪ O, ∀ α : Fin 2, ∀ s : ℝ≥0, s ≤ T → ε ≤ sys.rate α (p.conc s) (p.slow s)) := by
  let sys : PdmpSystem 2 2 2 :=
    { stoich := fun _ _ ↦ 1
      rate := fun _ _ _ ↦ 1
      drift := fun _ x _ ↦ x 0
      initConc := fun _ ↦ 1
      initSlow := fun _ ↦ 0
      rateBound := 1
      growthBound := 1
      lipschitzConst := 1
      rateBound_pos := zero_lt_one
      growthBound_pos := zero_lt_one
      lipschitzConst_nonneg := zero_le_one
      rate_nonneg := fun _ _ _ ↦ zero_le_one
      rate_le := fun _ _ _ ↦ le_rfl
      drift_growth := fun u x ↦ by
        have h1 : ‖(fun _ : Fin 2 ↦ x 0)‖ ≤ ‖x‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ ↦ norm_le_pi_norm x 0
        linarith [norm_nonneg u]
      drift_lipschitz := fun u₁ x₁ u₂ x₂ ↦ by
        have h1 : ‖(fun _ : Fin 2 ↦ x₁ 0) - (fun _ : Fin 2 ↦ x₂ 0)‖ ≤ ‖x₁ - x₂‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg (x₁ - x₂))).mpr fun _ ↦
            norm_le_pi_norm (x₁ - x₂) 0
        linarith [norm_nonneg (u₁ - u₂)]
      rate_lipschitz := fun _ _ _ _ _ ↦ by
        simp only [sub_self, abs_zero]
        exact mul_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))
      initConc_nonneg := fun _ ↦ zero_le_one }
  let initConcSeq : ℕ → Fin 2 → ℝ := fun N _ ↦ 1 + 1 / ((N : ℝ) + 1)
  let initSlowSeq : ℕ → Fin 2 → ℝ := fun N _ ↦ 1 / ((N : ℝ) + 1)
  have hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i := fun N _ ↦ by positivity
  have hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc) := by
    refine tendsto_pi_nhds.mpr fun _ ↦ ?_
    simpa [sys, initConcSeq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow) := by
    refine tendsto_pi_nhds.mpr fun _ ↦ ?_
    simpa [sys, initSlowSeq] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
  have hConcNe : initConcSeq 0 ≠ sys.initConc := by
    intro h
    have h0 := congrFun h 0
    simp only [initConcSeq, sys, Nat.cast_zero, zero_add, div_one] at h0
    norm_num at h0
  have hSlowNe : initSlowSeq 0 ≠ sys.initSlow := by
    intro h
    have h0 := congrFun h 0
    simp only [initSlowSeq, sys, Nat.cast_zero, zero_add, div_one] at h0
    norm_num at h0
  let p₀ : PdmpAmbientPath 2 2 2 :=
    { flux := 0
      conc := ProbabilityTheory.SkorokhodSpace.const sys.initConc
      slow := ⟨fun t _ ↦ (t : ℝ), continuous_pi fun _ ↦ NNReal.continuous_coe⟩ }
  let p₁ : PdmpAmbientPath 2 2 2 :=
    { flux := 0
      conc := ProbabilityTheory.SkorokhodSpace.const sys.initConc
      slow := ⟨fun t _ ↦ 2 * (t : ℝ),
        continuous_pi fun _ ↦ continuous_const.mul NNReal.continuous_coe⟩ }
  have hp₀_slow : p₀.slow 1 0 = 1 := by change ((1 : ℝ≥0) : ℝ) = 1; norm_num
  have hp₁_slow : p₁.slow 1 0 = 2 := by change 2 * ((1 : ℝ≥0) : ℝ) = 2; norm_num
  let evalSlow : PdmpAmbientPath 2 2 2 → ℝ := fun p ↦ p.slow 1 0
  have heval_cont : Continuous evalSlow :=
    ((continuous_apply 0).comp (continuous_eval_const 1)).comp PdmpAmbientPath.continuous_slow
  let A : Set (PdmpAmbientPath 2 2 2) := {p | evalSlow p ≤ (3 / 2 : ℝ)}
  let O : Set (PdmpAmbientPath 2 2 2) := {p | evalSlow p < (3 / 2 : ℝ)}
  refine ⟨sys, initConcSeq, initSlowSeq, A, O, hConcNonneg, hConcLim, hSlowLim, hConcNe, hSlowNe,
    ⟨p₀, ?_⟩, ⟨p₀, ?_⟩, ?_, ?_,
    isClosed_Iic.preimage heval_cont, isOpen_Iio.preimage heval_cont,
    fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ le_rfl⟩⟩
  · change evalSlow p₀ ≤ 3 / 2; simp only [evalSlow, hp₀_slow]; norm_num
  · change evalSlow p₀ < 3 / 2; simp only [evalSlow, hp₀_slow]; norm_num
  · intro hA
    have hmem : p₁ ∈ A := hA ▸ Set.mem_univ p₁
    change evalSlow p₁ ≤ 3 / 2 at hmem
    simp only [evalSlow, hp₁_slow] at hmem
    norm_num at hmem
  · intro hO
    have hmem : p₁ ∈ O := hO ▸ Set.mem_univ p₁
    change evalSlow p₁ < 3 / 2 at hmem
    simp only [evalSlow, hp₁_slow] at hmem
    norm_num at hmem

end ConvergingInitMainLDP

end Papers.arxiv_2406_12493
