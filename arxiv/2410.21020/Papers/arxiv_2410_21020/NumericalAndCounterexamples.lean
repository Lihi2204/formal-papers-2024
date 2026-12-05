module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21020.ChannelModel
public import Papers.arxiv_2410_21020.Thresholds
public import Papers.arxiv_2410_21020.WithoutDirectLink
public import Papers.arxiv_2410_21020.WithoutDirectLinkAsymptotics
public import Papers.arxiv_2410_21020.WithDirectLink
public import Papers.arxiv_2410_21020.WithDirectLinkAsymptotics

/-!
# Section IV Joint Non-Vacuity Witness and Source-Errata Counterexamples

Constructs a genuine product Nakagami-`m` probability space on `Measure.pi` instantiated with the
Section IV numerical parameters of Demirkol and Kucur (`arXiv:2410.21020v1`, Section IV, line 237),
proving joint non-vacuity of all standing assumptions and exact outage probability formulas, and
provides compiling genuine-carrier counterexamples for each mathematical error documented in
`README.md#formalization-notes`.

## Main declarations

* `sectionIV_joint_nonvacuity`, `sectionIV_noDL_rates_feasible`
* `counterexample_line131_erlang_shape`, `counterexample_line138_infeasible_a2`
* `counterexample_eq5_upsilon3_product_vs_sub`, `counterexample_line168_u2Asymp`
* `counterexample_line173_asymptotic_constants`, `counterexample_line194_chi1_nonzero`
* `counterexample_eq9_cdf_and_exp_factor`, `counterexample_line220_chi3_chi4`
* `counterexample_line222_dl_asymptotic_discrepancies`, `counterexample_eq11_chi2Asymp`
* `counterexample_diversity_order_U1DL`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section IV
  (`Numerical Results`, line 237) and source discrepancies in Sections II–IV (lines 131, 138,
  161–163, 166, 168, 173, 194, 200, 207, 220, 222, 227–232, 235, 263).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Papers.arxiv_2410_21020

/-! ### Product Nakagami-m Channel Construction -/

private def nakagamiPiMeasure (r c : Type*) [Fintype r] [Fintype c] (m Ωc : ℝ) :
    Measure (r × c → ℝ) :=
  Measure.pi fun _ : r × c ↦ TauCeti.Probability.nakagamiMeasure m Ωc

private def matrixOfRealPi {r c : Type*} (x : r × c → ℝ) : Matrix r c ℂ :=
  Matrix.of fun i j ↦ (x (i, j) : ℂ)

private lemma measurable_matrixOfRealPi {r c : Type*} :
    Measurable (matrixOfRealPi (r := r) (c := c)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Complex.measurable_ofReal.comp (measurable_pi_apply (i, j))

private lemma isNakagamiChannel_nakagamiPiMeasure {r c : Type*} [Fintype r] [Fintype c]
    {m Ωc : ℝ} (hm : 0 < m) (hΩc : 0 < Ωc) :
    IsNakagamiChannel (nakagamiPiMeasure r c m Ωc) m Ωc (matrixOfRealPi (r := r) (c := c)) := by
  classical
  let instP : ∀ _ : r × c, IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m Ωc) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩc
  rw [isNakagamiChannel_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact Complex.measurable_ofReal.comp (measurable_pi_apply (i, j))
  · exact @ProbabilityTheory.iIndepFun_pi (r × c) _ (fun _ ↦ ℝ) _
      (fun _ ↦ TauCeti.Probability.nakagamiMeasure m Ωc) instP
      (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ (y : ℝ) ↦ ‖(y : ℂ)‖)
      (fun _ ↦ (Complex.measurable_ofReal.norm).aemeasurable)
  · intro i j
    have hpi_eval : Measure.map (fun x : r × c → ℝ ↦ x (i, j)) (nakagamiPiMeasure r c m Ωc) =
        TauCeti.Probability.nakagamiMeasure m Ωc := by
      have h := @Measure.pi_map_eval (r × c) (fun _ ↦ ℝ) _ (fun _ ↦ inferInstance)
        (fun _ ↦ TauCeti.Probability.nakagamiMeasure m Ωc) _ _ (i, j)
      have huniv : (TauCeti.Probability.nakagamiMeasure m Ωc) Set.univ = 1 :=
        @measure_univ _ _ (TauCeti.Probability.nakagamiMeasure m Ωc) (instP (i, j))
      rw [huniv, Finset.prod_const_one, one_smul] at h
      exact h
    have hae : (fun y : ℝ ↦ ‖(y : ℂ)‖) =ᵐ[TauCeti.Probability.nakagamiMeasure m Ωc] id := by
      filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ωc] with y hy
      exact Complex.norm_of_nonneg hy.le
    refine ⟨((Complex.measurable_ofReal.norm).comp (measurable_pi_apply (i, j))).aemeasurable, ?_⟩
    have hcomp : (fun x : r × c → ℝ ↦ ‖matrixOfRealPi x i j‖) =
        (fun y : ℝ ↦ ‖(y : ℂ)‖) ∘ (fun x : r × c → ℝ ↦ x (i, j)) := rfl
    rw [hcomp, ← Measure.map_map (Complex.measurable_ofReal.norm) (measurable_pi_apply (i, j)),
      hpi_eval, Measure.map_congr hae, Measure.map_id]

private lemma isNakagamiChannel_comap_measurable {Ω Ω' r c : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite r] [Finite c]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {f : Ω → Ω'} (hf : Measurable f) (hf_map : P.map f = P')
    {m Ωc : ℝ} {h : Ω' → Matrix r c ℂ} (hh : IsNakagamiChannel P' m Ωc h) :
    IsNakagamiChannel P m Ωc (fun ω ↦ h (f ω)) := by
  have := Fintype.ofFinite r
  have := Fintype.ofFinite c
  rw [isNakagamiChannel_def] at hh ⊢
  rcases hh with ⟨hm_mat, hind, hlaw⟩
  refine ⟨fun i j ↦ (hm_mat i j).comp hf, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_pi_map] at hind ⊢
    · have hcomp : (fun ω (p : r × c) ↦ ‖h (f ω) p.1 p.2‖) =
          (fun ω' (p : r × c) ↦ ‖h ω' p.1 p.2‖) ∘ f := rfl
      have hmeas_vec : Measurable (fun ω' (p : r × c) ↦ ‖h ω' p.1 p.2‖) :=
        Measurable.of_eval fun p ↦ (hm_mat p.1 p.2).norm
      rw [hcomp, ← Measure.map_map hmeas_vec hf, hf_map]
      have hcoord : ∀ p : r × c,
          P.map (fun ω ↦ ‖h (f ω) p.1 p.2‖) = P'.map (fun ω' ↦ ‖h ω' p.1 p.2‖) := by
        intro p
        have hcp : (fun ω ↦ ‖h (f ω) p.1 p.2‖) = (fun ω' ↦ ‖h ω' p.1 p.2‖) ∘ f := rfl
        rw [hcp, ← Measure.map_map (hm_mat p.1 p.2).norm hf, hf_map]
      simp_rw [hcoord]
      exact hind
    · intro p; exact ((hm_mat p.1 p.2).norm.comp hf).aemeasurable
    · intro p; exact (hm_mat p.1 p.2).norm.aemeasurable
  · intro i j
    refine ⟨((hm_mat i j).norm.comp hf).aemeasurable, ?_⟩
    have hcp : (fun ω ↦ ‖h (f ω) i j‖) = (fun ω' ↦ ‖h ω' i j‖) ∘ f := rfl
    rw [hcp, ← Measure.map_map (hm_mat i j).norm hf, hf_map, (hlaw i j).map_eq]

/-! ### Section IV Joint Non-Vacuity Instantiation -/

/-- Joint non-vacuity witness on a genuine product Nakagami-`m` probability space instantiated
with the Section IV parameters of Demirkol and Kucur (`arXiv:2410.21020v1`, line 237):
`m = 1, N = 2, ε = 2, η = 0.7, a₁ = 0.8, a₂ = 0.2, d_{S1} = 1.5, d_{S2} = 1, d_{21} = 0.5,
ρ = 0.5, ϖ = 1, σ_{SI}² = 10⁻³, σ² = 1, P_{th} = 1, P_S = 1, R₁ = 1, R₂ = 2`. -/
theorem sectionIV_joint_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h2 : Ω → Matrix (Fin 2) (Fin 1) ℂ)
      (h1 : Ω → Matrix (Fin 2) (Fin 2) ℂ)
      (h0 : Ω → Matrix (Fin 1) (Fin 2) ℂ),
      let m : ℕ := 1
      let N : ℕ := 2
      let Ω2 : ℝ := pathLossGain 1 2
      let Ω1 : ℝ := pathLossGain (3 / 2) 2
      let Ω0 : ℝ := pathLossGain (1 / 2) 2
      let a1 : ℝ := 4 / 5
      let a2 : ℝ := 1 / 5
      let ρ : ℝ := 1 / 2
      let η : ℝ := 7 / 10
      let ϖ : ℝ := RelayMode.fd.varpi
      let σSI2 : ℝ := 1 / 1000
      let σ2 : ℝ := 1
      let P_S : ℝ := 1
      let P_th : ℝ := 1
      let γth1 : ℝ := sinrThreshold .fd 1
      let γth2 : ℝ := sinrThreshold .fd 2
      0 < Ω2 ∧ 0 < Ω1 ∧ 0 < Ω0 ∧
      a2 < a1 ∧ a1 + a2 = 1 ∧
      η * ρ * ϖ * σSI2 < 1 ∧
      (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1 ∧
      2 * phi1 η ρ ϖ σSI2 * γth2 < a2 ∧
      IsNakagamiChannel P (m : ℝ) Ω2 h2 ∧
      IsNakagamiChannel P (m : ℝ) Ω1 h1 ∧
      IsNakagamiChannel P (m : ℝ) Ω0 h0 ∧
      IndepFun h2 h1 P ∧
      IndepFun (fun ω ↦ (h2 ω, h1 ω)) h0 P ∧
      P.real {ω | ¬ (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
          γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)))} =
        outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 ∧
      0 < outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 ∧
      P.real {ω |
        (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
          sinr12 η ρ ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) (frobeniusNormSq (h0 ω)) <
            γth1) ∨
        sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) < γth1} =
        outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ∧
      0 < outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ∧
      P.real {ω |
        (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
          sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th
            (frobeniusNormSq (h2 ω)) (frobeniusNormSq (h1 ω)) (frobeniusNormSq (h0 ω)) < γth1) ∨
        (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) < γth1 ∧
          sinr11 a1 a2 σ2 P_S (frobeniusNormSq (h1 ω)) < γth1)} =
        outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ∧
      0 < outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  let Ω2 : ℝ := pathLossGain 1 2
  let Ω1 : ℝ := pathLossGain (3 / 2) 2
  let Ω0 : ℝ := pathLossGain (1 / 2) 2
  have hΩ2_eq : Ω2 = 1 := by dsimp [Ω2]; rw [pathLossGain_def]; norm_num
  have hΩ1_eq : Ω1 = 4 / 9 := by dsimp [Ω1]; rw [pathLossGain_def]; norm_num
  have hΩ0_eq : Ω0 = 4 := by dsimp [Ω0]; rw [pathLossGain_def]; norm_num
  have hΩ2 : 0 < Ω2 := by linarith
  have hΩ1 : 0 < Ω1 := by linarith
  have hΩ0 : 0 < Ω0 := by linarith
  let μ2 := nakagamiPiMeasure (Fin 2) (Fin 1) 1 Ω2
  let μ1 := nakagamiPiMeasure (Fin 2) (Fin 2) 1 Ω1
  let μ0 := nakagamiPiMeasure (Fin 1) (Fin 2) 1 Ω0
  have : IsProbabilityMeasure μ2 := @Measure.pi.instIsProbabilityMeasure _ _ _ _
    (fun _ ↦ TauCeti.Probability.nakagamiMeasure 1 Ω2)
    (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure zero_lt_one hΩ2)
  have : IsProbabilityMeasure μ1 := @Measure.pi.instIsProbabilityMeasure _ _ _ _
    (fun _ ↦ TauCeti.Probability.nakagamiMeasure 1 Ω1)
    (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure zero_lt_one hΩ1)
  have : IsProbabilityMeasure μ0 := @Measure.pi.instIsProbabilityMeasure _ _ _ _
    (fun _ ↦ TauCeti.Probability.nakagamiMeasure 1 Ω0)
    (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure zero_lt_one hΩ0)
  let P := (μ2.prod μ1).prod μ0
  have : IsProbabilityMeasure (μ2.prod μ1) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  let h2 := fun ω : ((Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)) × (Fin 1 × Fin 2 → ℝ) ↦
    matrixOfRealPi ω.1.1
  let h1 := fun ω : ((Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)) × (Fin 1 × Fin 2 → ℝ) ↦
    matrixOfRealPi ω.1.2
  let h0 := fun ω : ((Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)) × (Fin 1 × Fin 2 → ℝ) ↦
    matrixOfRealPi ω.2
  have hmap12 : P.map Prod.fst = μ2.prod μ1 := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap2 : P.map (fun ω ↦ ω.1.1) = μ2 := by
    have hcomp : (fun ω : ((Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)) × (Fin 1 × Fin 2 → ℝ) ↦
        ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, hmap12,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap1 : P.map (fun ω ↦ ω.1.2) = μ1 := by
    have hcomp : (fun ω : ((Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)) × (Fin 1 × Fin 2 → ℝ) ↦
        ω.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, hmap12,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hmap0 : P.map Prod.snd = μ0 := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hh2 : IsNakagamiChannel P 1 Ω2 h2 :=
    isNakagamiChannel_comap_measurable (measurable_fst.comp measurable_fst) hmap2
      (isNakagamiChannel_nakagamiPiMeasure zero_lt_one hΩ2)
  have hh1 : IsNakagamiChannel P 1 Ω1 h1 :=
    isNakagamiChannel_comap_measurable (measurable_snd.comp measurable_fst) hmap1
      (isNakagamiChannel_nakagamiPiMeasure zero_lt_one hΩ1)
  have hh0 : IsNakagamiChannel P 1 Ω0 h0 :=
    isNakagamiChannel_comap_measurable measurable_snd hmap0
      (isNakagamiChannel_nakagamiPiMeasure zero_lt_one hΩ0)
  have hh2' : IsNakagamiChannel P ((1 : ℕ) : ℝ) Ω2 h2 := by
    simpa only [Nat.cast_one] using hh2
  have hh1' : IsNakagamiChannel P ((1 : ℕ) : ℝ) Ω1 h1 := by
    simpa only [Nat.cast_one] using hh1
  have hh0' : IsNakagamiChannel P ((1 : ℕ) : ℝ) Ω0 h0 := by
    simpa only [Nat.cast_one] using hh0
  have hind21 : IndepFun h2 h1 P := by
    have hfst : IndepFun
        ((Prod.fst : (Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ) → Fin 2 × Fin 1 → ℝ) ∘
          (Prod.fst : ((Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)) × (Fin 1 × Fin 2 → ℝ) →
            (Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ)))
        ((Prod.snd : (Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 2 → ℝ) → Fin 2 × Fin 2 → ℝ) ∘
          Prod.fst) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp measurable_fst).aemeasurable
        (measurable_snd.comp measurable_fst).aemeasurable]
      change P.map Prod.fst = (P.map (fun ω ↦ ω.1.1)).prod (P.map (fun ω ↦ ω.1.2))
      rw [hmap12, hmap2, hmap1]
    exact hfst.comp measurable_matrixOfRealPi measurable_matrixOfRealPi
  have hind210 : IndepFun (fun ω ↦ (h2 ω, h1 ω)) h0 P := by
    have hfst_snd : IndepFun Prod.fst Prod.snd P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable]
      rw [hmap12, hmap0]
      exact Measure.map_id
    exact hfst_snd.comp (measurable_matrixOfRealPi.prodMap measurable_matrixOfRealPi)
      measurable_matrixOfRealPi
  have hind20 : IndepFun h2 h0 P :=
    hind210.comp measurable_fst measurable_id
  have hγ1 : sinrThreshold .fd 1 = 1 := by rw [sinrThreshold_fd]; norm_num
  have hγ2 : sinrThreshold .fd 2 = 3 := by rw [sinrThreshold_fd]; norm_num
  have hϖ : RelayMode.fd.varpi = 1 := RelayMode.varpi_fd
  have hphi : phi1 (7 / 10) (1 / 2) 1 (1 / 1000) = 7 / 19993 := by
    rw [phi1_def]; norm_num
  have hloop : (7 / 10 : ℝ) * (1 / 2) * 1 * (1 / 1000) < 1 := by norm_num
  have ha_cond :
      ((1 / 5 : ℝ) + 2 * phi1 (7 / 10) (1 / 2) 1 (1 / 1000)) * sinrThreshold .fd 1 < 4 / 5 := by
    rw [hphi, hγ1]; norm_num
  have ha2_cond : 2 * phi1 (7 / 10) (1 / 2) 1 (1 / 1000) * sinrThreshold .fd 2 < 1 / 5 := by
    rw [hphi, hγ2]; norm_num
  refine ⟨_, inferInstance, P, inferInstance, h2, h1, h0, ?_⟩
  dsimp only
  refine ⟨hΩ2, hΩ1, hΩ0, by norm_num, by norm_num, ?_, ?_, ?_,
    hh2', hh1', hh0', hind21, hind210, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hϖ]; exact hloop
  · rw [hϖ]; exact ha_cond
  · rw [hϖ]; exact ha2_cond
  · exact outageProbU2_eq_exact (Ω2 := Ω2) (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2)
      (η := 7 / 10) (ϖ := RelayMode.fd.varpi) (σSI2 := 1 / 1000) (σ2 := 1) (P_S := 1)
      (P_th := 1) (γth1 := sinrThreshold .fd 1) (γth2 := sinrThreshold .fd 2)
      le_rfl hΩ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hϖ]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hϖ]; exact hloop) (by rw [hγ1]; norm_num) (by rw [hγ2]; norm_num)
      (by rw [hϖ]; exact ha_cond) (by rw [hϖ]; exact ha2_cond) hh2'
  · exact outageProbU2Exact_pos (m := 1) (Ω2 := Ω2) (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2)
      (η := 7 / 10) (ϖ := RelayMode.fd.varpi) (σSI2 := 1 / 1000) (σ2 := 1) (P_S := 1)
      (P_th := 1) (γth1 := sinrThreshold .fd 1) (γth2 := sinrThreshold .fd 2)
      le_rfl hΩ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hϖ]; exact hloop) (by rw [hγ1]; norm_num) (by rw [hϖ]; exact ha_cond)
  · simpa only [or_comm] using outageProbU1NoDL_eq_exact (m := 1) (N := 2) (Ω2 := Ω2) (Ω0 := Ω0)
      (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := RelayMode.fd.varpi)
      (σSI2 := 1 / 1000) (σ2 := 1) (P_S := 1) (P_th := 1) (γth1 := sinrThreshold .fd 1)
      le_rfl (by omega) hΩ2 hΩ0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hϖ]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hϖ]; exact hloop) (by rw [hγ1]; norm_num)
      (by rw [hϖ]; exact ha_cond) hh2' hh0' hind20
  · exact outageProbU1NoDLExact_pos (m := 1) (N := 2) (Ω2 := Ω2) (Ω0 := Ω0)
      (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := RelayMode.fd.varpi)
      (σSI2 := 1 / 1000) (σ2 := 1) (P_S := 1) (P_th := 1) (γth1 := sinrThreshold .fd 1)
      le_rfl hΩ2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hϖ]; exact hloop) (by rw [hγ1]; norm_num)
      (by rw [hϖ]; exact ha_cond)
  · exact outageProbU1DL_eq_exact (m := 1) (N := 2) (Ω2 := Ω2) (Ω1 := Ω1) (Ω0 := Ω0)
      (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := RelayMode.fd.varpi)
      (σSI2 := 1 / 1000) (σ2 := 1) (P_S := 1) (P_th := 1) (γth1 := sinrThreshold .fd 1)
      le_rfl (by omega) hΩ2 hΩ1 hΩ0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hϖ]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hϖ]; exact hloop) (by rw [hγ1]; norm_num)
      (by rw [hϖ]; exact ha_cond) hh2' hh1' hh0' hind21 hind210
  · exact outageProbU1DLExact_pos (m := 1) (N := 2) (Ω2 := Ω2) (Ω1 := Ω1) (Ω0 := Ω0)
      (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := RelayMode.fd.varpi)
      (σSI2 := 1 / 1000) (σ2 := 1) (P_S := 1) (P_th := 1) (γth1 := sinrThreshold .fd 1)
      le_rfl (by omega) hΩ2 hΩ1 hΩ0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hϖ]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hγ1]; norm_num) (by rw [hϖ]; exact hloop)
      (by rw [hϖ]; exact ha_cond)

/-- Feasibility verification for the without-direct-link target rates `R₁ = 1/2, R₂ = 3`
(`arXiv:2410.21020v1`, Section IV, line 237). -/
theorem sectionIV_noDL_rates_feasible :
    let a1 : ℝ := 4 / 5
    let a2 : ℝ := 1 / 5
    let ρ : ℝ := 1 / 2
    let η : ℝ := 7 / 10
    let ϖ : ℝ := RelayMode.fd.varpi
    let σSI2 : ℝ := 1 / 1000
    let γth1 : ℝ := sinrThreshold .fd (1 / 2)
    let γth2 : ℝ := sinrThreshold .fd 3
    (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1 ∧
      2 * phi1 η ρ ϖ σSI2 * γth2 < a2 := by
  dsimp only
  have hϖ : RelayMode.fd.varpi = 1 := RelayMode.varpi_fd
  have hphi : phi1 (7 / 10) (1 / 2) 1 (1 / 1000) = 7 / 19993 := by
    rw [phi1_def]; norm_num
  have hγ1_lt : sinrThreshold .fd (1 / 2) < 1 := by
    rw [sinrThreshold_fd]
    have hrp : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
      calc
        (2 : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    linarith
  have hγ1_pos : 0 < sinrThreshold .fd (1 / 2) := by
    rw [sinrThreshold_fd]
    have hrp : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith
  have hγ2 : sinrThreshold .fd 3 = 7 := by rw [sinrThreshold_fd]; norm_num
  rw [hϖ, hphi, hγ2]
  constructor <;> nlinarith

/-! ### Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample for Erratum 1 (`Manuscript_ArXiv.tex`, line 131): the generic Erlang CDF
(`mN - 1` sum, setting `N = 1` for `X = 2`) and PDF (`(m/Ω₁)^{2mN} x^{2mN-1}/Γ(2mN) exp(-xm/Ω_X)`)
printed on line 131 disagree with the true Gamma CDFs/PDFs for `X ∈ {2, 1, 0}` at `m = 1, N = 2,
Ω₂ = 1, Ω₁ = 4/9, Ω₀ = 4` (and `2mN`-shape CDF with `Ω₁` disagrees with `2m`-shape CDF with `Ω₂`).
-/
theorem counterexample_line131_erlang_shape :
    let m : ℕ := 1
    let N : ℕ := 2
    let Ω2 : ℝ := 1
    let Ω1 : ℝ := 4 / 9
    let Ω0 : ℝ := 4
    gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) 1 ≠ gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) 1 ∧
      gammaCDF ((m * 1 : ℕ) : ℝ) (m / Ω2) 1 ≠ gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) 1 ∧
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω1) 1 ≠ gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) 1 ∧
      (m / Ω1) ^ (2 * m * 1) * (1 : ℝ) ^ (2 * m * 1 - 1) / Real.Gamma ((2 * m * 1 : ℕ) : ℝ) *
          Real.exp (-((m / Ω2) * 1)) ≠
        gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) 1 ∧
      (m / Ω1) ^ (2 * m * N) * (1 : ℝ) ^ (2 * m * N - 1) / Real.Gamma ((2 * m * N : ℕ) : ℝ) *
          Real.exp (-((m / Ω0) * 1)) ≠
        gammaPDFReal ((m * N : ℕ) : ℝ) (m / Ω0) 1 := by
  dsimp only
  have h1 : gammaCDF ((1 * 1 : ℕ) : ℝ) ((1 : ℕ) / (1 : ℝ)) 1 = 1 - Real.exp (-1) := by
    rw [gammaCDF_nat_eq (by omega) (by norm_num) zero_le_one]
    simp [Nat.factorial]
  have h2_b : gammaCDF ((1 * 2 : ℕ) : ℝ) ((1 : ℕ) / (4 / 9 : ℝ)) 1 =
      1 - Real.exp (-(9 / 4 : ℝ)) * (1 + 9 / 4) := by
    rw [gammaCDF_nat_eq (by omega) (by norm_num) zero_le_one]
    simp [Finset.sum_range_succ, Nat.factorial]
  have h4 : gammaCDF ((2 * 1 * 2 : ℕ) : ℝ) ((1 : ℕ) / (4 / 9 : ℝ)) 1 =
      1 - Real.exp (-(9 / 4 : ℝ)) * (1 + 9 / 4 + (9 / 4) ^ 2 / 2 + (9 / 4) ^ 3 / 6) := by
    rw [gammaCDF_nat_eq (by omega) (by norm_num) zero_le_one]
    simp [Finset.sum_range_succ, Nat.factorial]
  have h2 : gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / (1 : ℝ)) 1 =
      1 - Real.exp (-1) * (1 + 1) := by
    rw [gammaCDF_nat_eq (by omega) (by norm_num) zero_le_one]
    simp [Finset.sum_range_succ, Nat.factorial]
  have hgam2 : Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ) = 1 := by
    rw [show ((2 * 1 * 1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hgam4 : Real.Gamma ((2 * 1 * 2 : ℕ) : ℝ) = 6 := by
    rw [show ((2 * 1 * 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h4, h2]
    intro heq
    have hrearr : 2 * Real.exp (-1) =
        (1 + 9 / 4 + (9 / 4) ^ 2 / 2 + (9 / 4) ^ 3 / 6) * Real.exp (-(9 / 4 : ℝ)) := by
      linarith
    have hexp_eighth : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have hneg : 7 / 8 ≤ Real.exp (-(1 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 8 : ℝ))
        linarith
      rw [Real.exp_neg] at hneg
      have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at hneg
      linarith
    have hexp_54 : Real.exp (5 / 4 : ℝ) ≤ (8 / 7 : ℝ) ^ 10 := by
      have hpow : Real.exp (5 / 4 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 10 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_eighth 10
    have hexp_split : Real.exp (-1) = Real.exp (5 / 4 : ℝ) * Real.exp (-(9 / 4 : ℝ)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp_split] at hrearr
    have hpos : 0 < Real.exp (-(9 / 4 : ℝ)) := Real.exp_pos _
    have hcancel : 2 * Real.exp (5 / 4 : ℝ) = 1 + 9 / 4 + (9 / 4) ^ 2 / 2 + (9 / 4) ^ 3 / 6 :=
      mul_right_cancel₀ hpos.ne' (by linarith)
    linarith
  · rw [h1, h2]
    intro heq
    have hexp0 : Real.exp (-1) = 0 := by linarith
    exact (Real.exp_pos (-1)).ne' hexp0
  · rw [h2_b, h4]
    intro heq
    have hpos : 0 < Real.exp (-(9 / 4 : ℝ)) := Real.exp_pos _
    have hcancel := mul_left_cancel₀ hpos.ne' (by linarith :
      Real.exp (-(9 / 4 : ℝ)) * (1 + 9 / 4) =
        Real.exp (-(9 / 4 : ℝ)) * (1 + 9 / 4 + (9 / 4) ^ 2 / 2 + (9 / 4) ^ 3 / 6))
    norm_num at hcancel
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one,
      show ((2 * 1 : ℕ) : ℝ) = ((2 * 1 * 1 : ℕ) : ℝ) by rfl, hgam2]
    intro heq
    have hpos : 0 < Real.exp (-(((1 : ℕ) / (1 : ℝ)) * 1)) := Real.exp_pos _
    have hmul : ((1 : ℕ) / (4 / 9 : ℝ)) ^ (2 * 1 * 1) * (1 : ℝ) ^ (2 * 1 * 1 - 1) / 1 =
        ((1 : ℕ) / (1 : ℝ)) ^ ((2 * 1 * 1 : ℕ) : ℝ) / 1 *
          (1 : ℝ) ^ (((2 * 1 * 1 : ℕ) : ℝ) - 1) := by
      refine mul_right_cancel₀ hpos.ne' ?_
      simpa [mul_assoc, neg_mul] using heq
    norm_num at hmul
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one, hgam4,
      show ((1 * 2 : ℕ) : ℝ) = ((2 * 1 * 1 : ℕ) : ℝ) by norm_num, hgam2]
    intro heq
    have hpos : 0 < Real.exp (-(((1 : ℕ) / (4 : ℝ)) * 1)) := Real.exp_pos _
    have hmul : ((1 : ℕ) / (4 / 9 : ℝ)) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 1 * 2 - 1) / 6 =
        ((1 : ℕ) / (4 : ℝ)) ^ ((2 * 1 * 1 : ℕ) : ℝ) / 1 *
          (1 : ℝ) ^ (((2 * 1 * 1 : ℕ) : ℝ) - 1) := by
      refine mul_right_cancel₀ hpos.ne' ?_
      simpa [mul_assoc, neg_mul] using heq
    norm_num at hmul

/-- Counterexample for Erratum 2 (`Manuscript_ArXiv.tex`, line 138): without the omitted
feasibility condition `a₂ > 2 φ₁ γ_{th_2}`, valid standing parameters satisfy `(a₂ + 2 φ₁) γ_{th_1}
< a₁` yet force `τ₂ < 0` and `γ_{2,2}(x) ≤ γ_{th_2}` for every `x ≥ 0` in the linear-EH regime
`x ≤ β₁`. -/
theorem counterexample_line138_infeasible_a2 :
    let a1 : ℝ := 9 / 10
    let a2 : ℝ := 1 / 10
    let ρ : ℝ := 1 / 2
    let η : ℝ := 4 / 5
    let ϖ : ℝ := 1
    let σSI2 : ℝ := 1
    let σ2 : ℝ := 1
    let P_S : ℝ := 1
    let P_th : ℝ := 1
    let γth1 : ℝ := 1 / 5
    let γth2 : ℝ := 1
    a2 < a1 ∧ a1 + a2 = 1 ∧
      η * ρ * ϖ * σSI2 < 1 ∧
      (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1 ∧
      a2 ≤ 2 * phi1 η ρ ϖ σSI2 * γth2 ∧
      tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 < 0 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ beta1 η ρ ϖ σSI2 P_S P_th →
        sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th x ≤ γth2 := by
  dsimp only
  have hphi : phi1 (4 / 5) (1 / 2) 1 1 = 2 / 3 := by rw [phi1_def]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hphi]; norm_num
  · rw [hphi]; norm_num
  · rw [tau2_def, hphi]; norm_num
  · intro x hx0 hxb1
    rw [sinr22_def, harvestedPower_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hxb1 hnot]
    have hpr : max (0 : ℝ) (4 / 5 * (1 / 2) * 1 * x / (1 - 4 / 5 * (1 / 2) * 1 * 1)) =
        (2 / 3 : ℝ) * x := by
      have heq : 4 / 5 * (1 / 2) * 1 * x / (1 - 4 / 5 * (1 / 2) * 1 * 1) = (2 / 3 : ℝ) * x := by
        ring
      rw [heq, max_eq_right (by linarith)]
    rw [hpr]
    have hden : 0 < 1 * (1 - 1 / 2) * 1 * (2 / 3 * x) + 1 := by positivity
    rw [div_le_iff₀ hden]
    linarith

/-- Counterexample for Erratum 3 (`Manuscript_ArXiv.tex`, Eq. (5),
lines 161–163): Eq. (5) multiplies `Δ = F_{‖h₂‖_F²}(β₁) - F_{‖h₂‖_F²}(τ₃*)` by the double
incomplete-Gamma series `D` instead of subtracting `D` from `Δ` (`Υ₃ = Δ - D`). At
`m = N = Ω₂ = Ω₀ = 1`, `a₁ = 4/5`, `a₂ = 1/5`, `ρ = 1/2`, `η = 7/10`, `ϖ = σ_{SI}² = 0`,
`σ² = P_S = γ_{th_1} = 1`, `P_{th} = 4`, literal Eq. (5) satisfies `Δ * D = Δ * (Δ - Υ₃) ≠ Υ₃`.
-/
theorem counterexample_eq5_upsilon3_product_vs_sub :
    let t3 := tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1
    let b1 := beta1 (7 / 10) (1 / 2) 0 0 1 4
    let c := ((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1)
    let D := ((((1 : ℕ) : ℝ) / 1) ^ (2 * 1) / Real.Gamma ((2 * 1 : ℕ) : ℝ)) *
      ∑ n ∈ Finset.range (1 * 1), ∑' p : ℕ,
        let phi := (n : ℝ) - (p : ℝ) - 2 * ((1 : ℕ) : ℝ)
        ((-1 : ℝ) ^ p / ((n.factorial : ℝ) * (p.factorial : ℝ))) *
          c ^ n * (((1 : ℕ) : ℝ) / 1) ^ p * c ^ (-phi) *
          (Real.upperIncompleteGamma phi (c / b1) - Real.upperIncompleteGamma phi (c / t3))
    let delta := gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) b1 -
      gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) t3
    let u3 := upsilon3Integral 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1
    delta * D = delta * (delta - u3) ∧ delta * D ≠ u3 := by
  dsimp only
  have hphi : phi1 (7 / 10) (1 / 2) 0 0 = 0 := by rw [phi1_def]; norm_num
  have ht1 : tau1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1 = 20 / 3 := by
    rw [tau1_def, hphi]; norm_num
  have ht3 : tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1 = 20 / 3 := by
    rw [tau3Star_def, ht1]; norm_num
  have hb1 : beta1 (7 / 10) (1 / 2) 0 0 1 4 = 8 := by rw [beta1_def]; norm_num
  have ht3b1 : tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1 <
      beta1 (7 / 10) (1 / 2) 0 0 1 4 := by
    rw [ht3, hb1]; norm_num
  have hseries := upsilon3Integral_eq_series (m := 1) (N := 1) (Ω2 := 1) (Ω0 := 1)
    (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := 0) (σSI2 := 0)
    (σ2 := 1) (P_S := 1) (P_th := 4) (γth1 := 1) le_rfl le_rfl zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num) zero_lt_one
    (by rw [hphi]; norm_num) ht3b1
  rw [upsilon3Series_def] at hseries
  dsimp only at hseries
  simp only [ht3b1, ↓reduceIte] at hseries
  have hD_eq :
      gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (beta1 (7 / 10) (1 / 2) 0 0 1 4) -
          gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1)
            (tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1) -
        upsilon3Integral 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1 =
      (((1 : ℕ) / (1 : ℝ)) ^ (2 * 1) / Real.Gamma ((2 * 1 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (1 * 1), ∑' p : ℕ,
          let phi : ℝ := (n : ℝ) - (p : ℝ) - 2 * ((1 : ℕ) : ℝ)
          ((-1 : ℝ) ^ p / ((n.factorial : ℝ) * (p.factorial : ℝ))) *
            (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1)) ^ n *
            ((1 : ℕ) / (1 : ℝ)) ^ p *
            (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1)) ^ (-phi) *
            (Real.upperIncompleteGamma phi
                (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1) /
                  beta1 (7 / 10) (1 / 2) 0 0 1 4) -
              Real.upperIncompleteGamma phi
                (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1) /
                  tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1)) := by
    linarith
  have hprod_eq :
      (gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (beta1 (7 / 10) (1 / 2) 0 0 1 4) -
          gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1)
            (tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1)) *
        ((((1 : ℕ) / (1 : ℝ)) ^ (2 * 1) / Real.Gamma ((2 * 1 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.range (1 * 1), ∑' p : ℕ,
            let phi : ℝ := (n : ℝ) - (p : ℝ) - 2 * ((1 : ℕ) : ℝ)
            ((-1 : ℝ) ^ p / ((n.factorial : ℝ) * (p.factorial : ℝ))) *
              (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1)) ^ n *
              ((1 : ℕ) / (1 : ℝ)) ^ p *
              (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1)) ^ (-phi) *
              (Real.upperIncompleteGamma phi
                  (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1) /
                    beta1 (7 / 10) (1 / 2) 0 0 1 4) -
                Real.upperIncompleteGamma phi
                  (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 0 0 1 * 1 * 1) /
                    tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1))) =
      (gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (beta1 (7 / 10) (1 / 2) 0 0 1 4) -
          gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1)
            (tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1)) *
        (gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (beta1 (7 / 10) (1 / 2) 0 0 1 4) -
          gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1)
            (tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1) -
          upsilon3Integral 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1) := by
    rw [← hD_eq]
  refine ⟨hprod_eq, ?_⟩
  rw [hprod_eq, ht3, hb1]
  have hdiff_pos : 0 < gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) 8 -
      gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (20 / 3) := by
    rw [gammaCDF_def, gammaCDF_def]
    exact sub_pos.mpr (TauCeti.strictMonoOn_regularizedGamma (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  have hdiff_lt : gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) 8 -
      gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (20 / 3) < 1 / 10 := by
    have hlt1 : gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) 8 < 1 := gammaCDF_lt_one _ _ _
    have hgt : (9 / 10 : ℝ) < gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (20 / 3) := by
      rw [gammaCDF_nat_eq (by omega) (by norm_num) (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, pow_zero,
        pow_one, Nat.cast_one, div_one, one_mul]
      have hexp : Real.exp (-(20 / 3 : ℝ)) < 81 / 6421 := by
        have h1 : (100 : ℝ) ≤ Real.exp (20 / 3 : ℝ) := by
          have := Real.sum_le_exp_of_nonneg (x := (20 / 3 : ℝ)) (by norm_num) 5
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hle : Real.exp (-(20 / 3 : ℝ)) ≤ 1 / 100 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        linarith
      linarith
    linarith
  have hint_g2 : Integrable (gammaPDFReal ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1)) volume :=
    TauCeti.Probability.integrable_gammaPDFReal (by norm_num) (by norm_num)
  have hu3_lower :
      (5 / 19 : ℝ) * (gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) 8 -
          gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (20 / 3)) ≤
        upsilon3Integral 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1 := by
    rw [upsilon3Integral_def]
    dsimp only
    rw [ht3, hb1]
    simp only [show (20 / 3 : ℝ) < 8 by norm_num, ↓reduceIte]
    have hphi2 : phi2 (7 / 10) (1 / 2) 0 0 1 = 7 / 20 := by rw [phi2_def]; norm_num
    rw [hphi2]
    have hge :
        ∫ x in (20 / 3 : ℝ)..8, gammaPDFReal ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) x * (5 / 19 : ℝ) ≤
          ∫ x in (20 / 3 : ℝ)..8, gammaPDFReal ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) x *
            gammaCDF ((1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 / ((7 / 20 : ℝ) * 1 * x)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hint_g2.intervalIntegrable.mul_const _) ?_ fun x hx ↦ mul_le_mul_of_nonneg_left ?_
          (gammaPDFReal_nonneg (by norm_num) (by norm_num) x)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        refine hint_g2.integrableOn.mono'
          (hint_g2.aestronglyMeasurable.restrict.mul
            ((continuous_gammaCDF _ _).measurable.comp
              (measurable_const.div (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
        rw [Real.norm_of_nonneg (mul_nonneg
          (gammaPDFReal_nonneg (by norm_num) (by norm_num) x) (gammaCDF_nonneg _ _ _))]
        exact mul_le_of_le_one_right (gammaPDFReal_nonneg (by norm_num) (by norm_num) x)
          (gammaCDF_lt_one _ _ _).le
      · have harg_ge : (5 / 14 : ℝ) ≤ 1 / ((7 / 20 : ℝ) * 1 * x) := by
          have hxpos : 0 < (7 / 20 : ℝ) * 1 * x := by linarith [hx.1]
          rw [div_le_div_iff₀ (by norm_num) hxpos]
          linarith [hx.2]
        have hcdf_mono := gammaCDF_monotone ((1 * 1 : ℕ) : ℝ) (by norm_num : (0 : ℝ) ≤ (1 : ℕ) / 1)
          harg_ge
        have hcdf_519 : (5 / 19 : ℝ) ≤ gammaCDF ((1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (5 / 14 : ℝ) := by
          rw [gammaCDF_nat_eq (by omega) (by norm_num) (by norm_num)]
          simp only [Finset.range_one, Finset.sum_singleton, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          have hexp : Real.exp (-(5 / 14 : ℝ)) ≤ 14 / 19 := by
            have h1 : (19 / 14 : ℝ) ≤ Real.exp (5 / 14 : ℝ) := by
              have := Real.add_one_le_exp (5 / 14 : ℝ)
              linarith
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          linarith
        exact hcdf_519.trans hcdf_mono
    rw [intervalIntegral.integral_mul_const,
      integral_gammaPDFReal (by norm_num) (by norm_num) (by norm_num)] at hge
    linarith
  nlinarith

/-- Counterexample for Erratum 5 (`Manuscript_ArXiv.tex`, line 168): line 168 omits the `max 0`
guard and reverses the sign on `F_{‖h₂‖_F²}^∞(β₁) - F_{‖h₂‖_F²}^∞(τ₁*)`, writing
`((m/Ω₂)^{2m}/Γ(2m+1)) * ((P_S β₁*)^{2m} + (P_S τ₁*)^{2m} - (P_S β₁)^{2m}) P_S^{-2m}`
(alongside non-asymptotic `F(τ₁*)`). At `P_th = 1/10`, `β₁ < τ₁*`, so the source formula gives
scaling constant `19999/50` instead of the true `200` (`lim_{P_S → ∞} P_S^{2m} P_2(P_S) = 200`).
-/
theorem counterexample_line168_u2Asymp :
    let paperU2Asymp : ℝ → ℝ := fun P_S ↦
      ((((1 : ℕ) : ℝ) / 1) ^ (2 * 1) / Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1)) *
        ((P_S * beta1Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1) ^ (2 * 1) +
          (P_S * tau1Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S 1 1) ^ (2 * 1) -
          (P_S * beta1 (7 / 10) (1 / 2) 0 0 P_S (1 / 10)) ^ (2 * 1)) *
        P_S ^ (-(2 * ((1 : ℕ) : ℝ)))
    paperU2Asymp 1 ≠
        outageProbU2Asymp 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 (1 / 10) 1 1 ∧
      (∀ P_S : ℝ, 0 < P_S → P_S ^ (2 * ((1 : ℕ) : ℝ)) * paperU2Asymp P_S = 19999 / 50) ∧
      (19999 / 50 : ℝ) ≠ 200 ∧
      Tendsto (fun P_S : ℝ ↦
          P_S ^ (2 * ((1 : ℕ) : ℝ)) *
            outageProbU2Exact 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1)
        atTop (nhds 200) := by
  dsimp only
  simp only [Nat.cast_one]
  have hphi : phi1 (7 / 10) (1 / 2) 0 0 = 0 := by rw [phi1_def]; norm_num
  have hgam : Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1) = 2 := by
    rw [show (((2 * 1 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hp_paper : ∀ P_S : ℝ, 0 < P_S →
      P_S ^ (2 * (1 : ℝ)) *
        (((1 : ℝ) / 1) ^ (2 * 1) / Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1) *
          ((P_S * beta1Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1) ^ (2 * 1) +
            (P_S * tau1Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S 1 1) ^ (2 * 1) -
            (P_S * beta1 (7 / 10) (1 / 2) 0 0 P_S (1 / 10)) ^ (2 * 1)) *
          P_S ^ (-(2 * (1 : ℝ)))) = 19999 / 50 := by
    intro P_S hPS
    have hb1 : P_S * beta1 (7 / 10) (1 / 2) 0 0 P_S (1 / 10) = 1 / 5 := by
      rw [beta1_def]; field_simp [hPS.ne']; norm_num
    have ht1 : P_S * tau1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S 1 = 20 / 3 := by
      rw [tau1_def, hphi]; field_simp [hPS.ne']; norm_num
    have ht2 : P_S * tau2 (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S 1 = 20 := by
      rw [tau2_def, hphi]; field_simp [hPS.ne']; norm_num
    have hb2 : P_S * beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 = 20 / 3 := by
      rw [beta2_def]; field_simp [hPS.ne']; norm_num
    have hb3 : P_S * beta3 (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 = 20 := by
      rw [beta3_def]; field_simp [hPS.ne']; norm_num
    have ht1s : P_S * tau1Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S 1 1 = 20 := by
      rw [tau1Star_def, mul_max_of_nonneg _ _ hPS.le, mul_max_of_nonneg _ _ hPS.le, mul_zero,
        ht1, ht2]
      norm_num
    have hb1s :
        P_S * beta1Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1 = 20 := by
      rw [beta1Star_def, mul_max_of_nonneg _ _ hPS.le, mul_max_of_nonneg _ _ hPS.le, hb1, hb2, hb3]
      norm_num
    have hcancel : P_S ^ (2 * (1 : ℝ)) * P_S ^ (-(2 * (1 : ℝ))) = 1 := by
      rw [← Real.rpow_add hPS, add_neg_cancel, Real.rpow_zero]
    rw [hb1s, ht1s, hb1, hgam]
    calc
      P_S ^ (2 * (1 : ℝ)) * (((1 : ℝ) / 1) ^ (2 * 1) / 2 *
          (20 ^ (2 * 1) + 20 ^ (2 * 1) - (1 / 5) ^ (2 * 1)) * P_S ^ (-(2 * (1 : ℝ))))
          = (P_S ^ (2 * (1 : ℝ)) * P_S ^ (-(2 * (1 : ℝ)))) *
              (((1 : ℝ) / 1) ^ (2 * 1) / 2 *
                (20 ^ (2 * 1) + 20 ^ (2 * 1) - (1 / 5) ^ (2 * 1))) := by ring
      _ = 19999 / 50 := by rw [hcancel]; norm_num
  have hasymp_eq : ∀ P_S : ℝ, 0 < P_S →
      P_S ^ (2 * (1 : ℝ)) *
        outageProbU2Asymp 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1 = 200 := by
    intro P_S hPS
    have hconst := outageProbU2Asymp_mul_rpow_eq (m := 1) (Ω2 := 1) (a1 := 4 / 5) (a2 := 1 / 5)
      (ρ := 1 / 2) (η := 7 / 10) (ϖ := 0) (σSI2 := 0) (σ2 := 1) (P_th := 1 / 10)
      (γth1 := 1) (γth2 := 1) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hPS
    dsimp only at hconst
    simp only [Nat.cast_one] at hconst
    rw [hconst, hphi, hgam]
    norm_num
  refine ⟨?_, hp_paper, by norm_num, ?_⟩
  · have h1 := hp_paper 1 zero_lt_one
    have h2 := hasymp_eq 1 zero_lt_one
    have hpow : (1 : ℝ) ^ (2 * (1 : ℝ)) = 1 := Real.one_rpow _
    rw [hpow, one_mul] at h1 h2
    rw [h1, h2]
    norm_num
  · have hdiv := tendsto_outageProbU2Exact_div_asymp (m := 1) (Ω2 := 1) (a1 := 4 / 5) (a2 := 1 / 5)
      (ρ := 1 / 2) (η := 7 / 10) (ϖ := 0) (σSI2 := 0) (σ2 := 1) (P_th := 1 / 10) (γth1 := 1)
      (γth2 := 1) le_rfl zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by rw [hphi]; norm_num)
    have hmul : Tendsto (fun P_S : ℝ ↦
        (outageProbU2Exact 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1 /
          outageProbU2Asymp 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1) *
          200) atTop (nhds 200) := by
      simpa using hdiv.mul_const (200 : ℝ)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have ha_val := hasymp_eq P_S hPS
    have ha_ne :
        outageProbU2Asymp 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 P_S (1 / 10) 1 1 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha_val
      norm_num at ha_val
    rw [← ha_val, mul_comm (P_S ^ (2 * (1 : ℝ))) _, ← mul_assoc, div_mul_cancel₀ _ ha_ne,
      mul_comm]

/-- Counterexample for Erratum 6 (`Manuscript_ArXiv.tex`, line 173): the paper's asymptotic
formula `P_1^∞ = (A + B + D + F) P_S^{-2m} + C P_S^0` (for `ν = m(2 - N) ≠ 0`) evaluates `B` at
`τ₁` and `β₂` with reversed sign, adds `+ D P_S^{-2m}` instead of subtracting `- D P_S^{-2m}`,
evaluates `F` at `β₂` instead of `β₁`, and uses `F_{‖h₀‖_F²}^∞` inside the saturation floor `C`
rather than exact `F_{‖h₀‖_F²}` (`gammaCDF`), strictly disagreeing with `outageProbU1NoDLAsymp`
(`m = N = Ω₂ = Ω₀ = 1`, `a₁ = 4/5`, `a₂ = 1/5`, `ρ = 1/2`, `η = 7/10`, `ϖ = 1`, `σ_{SI}² = 1/10`,
`σ² = γ_{th_1} = 1`, `P_{th} = 4`, `P_S = 10`). -/
theorem counterexample_line173_asymptotic_constants :
    let t1 := tau1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 1
    let t2s := tau2Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1
    let t3s := tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 1
    let b2 := beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1
    let b3s := beta3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1
    let nu : ℝ := ((1 : ℕ) : ℝ) * (2 - ((1 : ℕ) : ℝ))
    let A := (((1 : ℕ) : ℝ) / 1) ^ (2 * 1) * (t2s * 10) ^ (2 * 1) /
      Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1)
    let B := (((1 : ℕ) : ℝ) / 1) ^ (2 * 1) * ((t1 * 10) ^ (2 * 1) - (b2 * 10) ^ (2 * 1)) /
      Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1)
    let C := (((1 : ℕ) : ℝ) / 1) ^ (1 * 1) * (1 * 1 / ((7 / 10 : ℝ) * 4)) ^ (1 * 1) /
      Real.Gamma (((1 * 1 : ℕ) : ℝ) + 1)
    let D := C * (((1 : ℕ) : ℝ) / 1) ^ (2 * 1) * (b3s * 10) ^ (2 * 1) /
      Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1)
    let F := 2 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) / 1) ^ (2 * 1) *
        (((1 : ℕ) : ℝ) * 1 / (phi2 (7 / 10) (1 / 2) 1 (1 / 10) 1 * 1)) ^ (1 * 1) /
        (Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1) * Real.Gamma (((1 * 1 : ℕ) : ℝ) + 1)) *
      (((b2 * 10) ^ nu - (t3s * 10) ^ nu) / nu)
    let paperAsymp := (A + B + D + F) * (10 : ℝ) ^ (-(2 * ((1 : ℕ) : ℝ))) + C * (10 : ℝ) ^ (0 : ℝ)
    C ≠ gammaCDF ((1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 * 1 / ((7 / 10 : ℝ) * 4)) ∧
      outageProbU1NoDLAsymp 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1 <
        paperAsymp ∧
      paperAsymp ≠
        outageProbU1NoDLAsymp 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1 := by
  dsimp only
  rw [outageProbU1NoDLAsymp_def]
  have hphi : phi1 (7 / 10) (1 / 2) 1 (1 / 10) = 7 / 193 := by rw [phi1_def]; norm_num
  have hphi2 : phi2 (7 / 10) (1 / 2) 1 (1 / 10) 1 = 70 / 193 := by rw [phi2_def]; norm_num
  have ht1 : tau1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 1 = 386 / 509 := by
    rw [tau1_def, hphi]; norm_num
  have hb1 : beta1 (7 / 10) (1 / 2) 1 (1 / 10) 10 4 = 193 / 250 := by
    rw [beta1_def]; norm_num
  have hb2 : beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1 = 19 / 25 := by
    rw [beta2_def]; norm_num
  have ht2s : tau2Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1 = 386 / 509 := by
    rw [tau2Star_def, ht1, hb1]; norm_num
  have ht3s : tau3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 1 = 386 / 509 := by
    rw [tau3Star_def, ht1]; norm_num
  have hb3s : beta3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1 = 193 / 250 := by
    rw [beta3Star_def, hb1, hb2]; norm_num
  have hnu : ((1 : ℕ) : ℝ) * (2 - ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have hu3 :
      upsilon3Asymp 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 1 (1 / 10) 1 10 4 1 =
        2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) / (1 : ℝ)) ^ (2 * 1) *
          ((1 : ℕ) * (1 : ℝ) / ((70 / 193 : ℝ) * 10 * 1)) ^ (1 * 1) /
          (Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1) * Real.Gamma (((1 * 1 : ℕ) : ℝ) + 1)) *
          ((193 / 250 - 386 / 509) / 1) := by
    rw [upsilon3Asymp_def]
    dsimp only
    rw [ht3s, hb1, hphi2, hnu, Real.rpow_one, Real.rpow_one]
    simp only [show (386 / 509 : ℝ) < 193 / 250 by norm_num, ↓reduceIte,
      show (1 : ℕ) ≠ 2 by omega]
  have hgam1 : Real.Gamma (((1 * 1 : ℕ) : ℝ) + 1) = 1 := by
    rw [show (((1 * 1 : ℕ) : ℝ) + 1) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hgam2 : Real.Gamma (((2 * 1 : ℕ) : ℝ) + 1) = 2 := by
    rw [show (((2 * 1 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hp_neg2 : (10 : ℝ) ^ (-(2 * ((1 : ℕ) : ℝ))) = 1 / 100 := by
    rw [show -(2 * ((1 : ℕ) : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hcdf :
      gammaCDF ((1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 * 1 / ((7 / 10 : ℝ) * 4)) =
        1 - Real.exp (-(5 / 14 : ℝ)) := by
    rw [gammaCDF_nat_eq (by omega) (by norm_num) (by norm_num)]
    simp [Nat.factorial]
    ring_nf
  have hexp : (9 / 14 : ℝ) < Real.exp (-(5 / 14 : ℝ)) := by
    have hlt := Real.add_one_lt_exp (show (-(5 / 14 : ℝ)) ≠ 0 by norm_num)
    linarith
  have hmax :
      max (0 : ℝ)
          (((1 : ℕ) / (1 : ℝ)) ^ (2 * 1) * (19 / 25 : ℝ) ^ (2 * 1) / 2 -
            ((1 : ℕ) / (1 : ℝ)) ^ (2 * 1) * (193 / 250 : ℝ) ^ (2 * 1) / 2) = 0 :=
    max_eq_left (by norm_num)
  rw [ht1, hb1, hb2, ht2s, ht3s, hb3s, hu3, hphi2, hgam1, hgam2, hnu,
    Real.rpow_one, Real.rpow_one, Real.rpow_zero, hp_neg2, hcdf]
  dsimp only
  rw [hmax]
  norm_num
  exact ⟨by linarith, by linarith, ne_of_gt (by linarith)⟩

/-- Counterexample for Erratum 7 (`Manuscript_ArXiv.tex`, lines 194 and 200): the paper claims
`β₁ < β₂*` always holds so `χ₁ = 0` unconditionally, and prints `β₂*` in Eq. (8)
(`\label{Equation17}`, line 200) instead of `β₃*`; for `a₁ = 4/5, a₂ = 1/5, ρ = 1/2, η = 7/10,
ϖ = 0, σ_{SI}² = 0, σ² = 1, P_S = 1, P_{th} = 4, γ_{th_1} = 1`, we have `β₂* = 20/3 < 8 = β₁`
and `0 < χ₁`. -/
theorem counterexample_line194_chi1_nonzero :
    beta2Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1 <
        beta1 (7 / 10) (1 / 2) 0 0 1 4 ∧
      0 < chi1Integral 1 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1 := by
  have hphi : phi1 (7 / 10) (1 / 2) 0 0 = 0 := by rw [phi1_def]; norm_num
  have ht1 : tau1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 1 = 20 / 3 := by
    rw [tau1_def, hphi]; norm_num
  have hb1 : beta1 (7 / 10) (1 / 2) 0 0 1 4 = 8 := by rw [beta1_def]; norm_num
  have hb2 : beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 1 4 1 = 20 / 3 := by
    rw [beta2_def]; norm_num
  refine ⟨?_, ?_⟩
  · rw [beta2Star_def, hb1, hb2]; norm_num
  · exact chi1Integral_pos_of_tau1_lt_beta1 le_rfl le_rfl zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl zero_lt_one
      zero_lt_one zero_lt_one (by norm_num) (by rw [hphi]; norm_num) (by rw [ht1, hb1]; norm_num)

/-- Counterexample for Erratum 8 (`Manuscript_ArXiv.tex`, Eq. (9),
line 207): Eq. (9) prints `F_{‖h₀‖_F²}(θ₁)` and `exp(2m / (a₂ P_S Ω₁))` instead of
`F_{‖h₁‖_F²}(θ₁)` and `exp(2 m σ² / (a₂ P_S Ω₁))`. -/
theorem counterexample_eq9_cdf_and_exp_factor :
    let m : ℕ := 1
    let N : ℕ := 1
    let Ω1 : ℝ := 1
    let Ω0 : ℝ := 2
    let a2 : ℝ := 1 / 5
    let σ2 : ℝ := 2
    let P_S : ℝ := 1
    let θ1 : ℝ := 1
    gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) θ1 ≠ gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) θ1 ∧
      Real.exp (2 * (m : ℝ) / (a2 * P_S * Ω1)) ≠
        Real.exp (2 * (m : ℝ) * σ2 / (a2 * P_S * Ω1)) := by
  dsimp only
  constructor
  · have h0 : gammaCDF ((1 * 1 : ℕ) : ℝ) ((1 : ℕ) / (2 : ℝ)) 1 = 1 - Real.exp (-(1 / 2 : ℝ)) := by
      rw [gammaCDF_nat_eq (by omega) (by norm_num) zero_le_one]
      simp [Nat.factorial]
    have h1 : gammaCDF ((2 * 1 * 1 : ℕ) : ℝ) ((1 : ℕ) / (1 : ℝ)) 1 =
        1 - Real.exp (-1) * (1 + 1) := by
      rw [gammaCDF_nat_eq (by omega) (by norm_num) zero_le_one]
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [h0, h1]
    intro heq
    have h2 : Real.exp (-(1 / 2 : ℝ)) = 2 * Real.exp (-1) := by linarith
    have hexp : Real.exp (-(1 / 2 : ℝ)) = Real.exp (1 / 2 : ℝ) * Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp] at h2
    have hcancel : Real.exp (1 / 2 : ℝ) = 2 := mul_right_cancel₀ (Real.exp_pos _).ne' h2
    have hsq : Real.exp 1 = 4 := by
      calc
        Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; ring_nf
        _ = 4 := by rw [hcancel]; norm_num
    have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hneg : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ))
        linarith
      rw [Real.exp_neg] at hneg
      rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
      linarith
    have hlt : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
      have hp : Real.exp 1 = Real.exp (1 / 4 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hp]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hq 4
    linarith
  · intro heq
    have hinj := Real.exp_injective heq
    norm_num at hinj

/-- Counterexample for Erratum 9 (`Manuscript_ArXiv.tex`, line 220): the paper's `χ₃` uses
subtraction (yielding a negative number when `F_{‖h₂‖_F²}(τ₂*) < F_{‖h₁‖_F²}(θ₁)`), and the
paper's `χ₄` uses `(F(β₃) - F(β₂)) F(θ₁)` (yielding a negative number when `β₃ < β₂`), whereas
both `χ₃` and `χ₄` are nonnegative probabilities (`m = N = Ω₂ = Ω₁ = 1`, `a₁ = 4/5`, `a₂ = 1/5`,
`ρ = 1/2`, `η = 7/10`, `ϖ = σ_{SI}² = 0`, `σ² = P_{th} = γ_{th_1} = 1`, `P_S = 10`,
`γ_{th_2} = 1/10`). -/
theorem counterexample_line220_chi3_chi4 :
    let t2s := tau2Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1
    let th1 := theta1 (4 / 5) (1 / 5) 1 10 1
    let b2 := beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1
    let b3 := beta3 (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 (1 / 10)
    gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) t2s -
        gammaCDF ((2 * 1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) th1 < 0 ∧
      0 ≤ chi3 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 ∧
      (gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) b3 -
          gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) b2) *
        gammaCDF ((2 * 1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) th1 < 0 ∧
      0 ≤ chi4 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 := by
  dsimp only
  have hphi : phi1 (7 / 10) (1 / 2) 0 0 = 0 := by rw [phi1_def]; norm_num
  have ht1 : tau1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 = 2 / 3 := by
    rw [tau1_def, hphi]; norm_num
  have hb1 : beta1 (7 / 10) (1 / 2) 0 0 10 1 = 1 / 5 := by rw [beta1_def]; norm_num
  have ht2s : tau2Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 = 1 / 5 := by
    rw [tau2Star_def, ht1, hb1]; norm_num
  have hth1 : theta1 (4 / 5) (1 / 5) 1 10 1 = 1 / 3 := by rw [theta1_def]; norm_num
  have hb2 : beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 = 2 / 3 := by
    rw [beta2_def]; norm_num
  have hb3 : beta3 (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 (1 / 10) = 1 / 5 := by
    rw [beta3_def]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht2s, hth1]
    have hlt : gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 / 5) <
        gammaCDF ((2 * 1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 / 3) := by
      rw [gammaCDF_def, gammaCDF_def]
      exact TauCeti.strictMonoOn_regularizedGamma (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    exact sub_neg.mpr hlt
  · rw [chi3_def]
    exact mul_nonneg (gammaCDF_nonneg _ _ _) (gammaCDF_nonneg _ _ _)
  · rw [hb2, hb3, hth1]
    have hcdf_lt : gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 / 5) <
        gammaCDF ((2 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (2 / 3) := by
      rw [gammaCDF_def, gammaCDF_def]
      exact TauCeti.strictMonoOn_regularizedGamma (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hth_pos : 0 < gammaCDF ((2 * 1 * 1 : ℕ) : ℝ) ((1 : ℕ) / 1) (1 / 3) := by
      rw [gammaCDF_def]
      exact TauCeti.regularizedGamma_pos (by norm_num) (by norm_num)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hcdf_lt) hth_pos
  · rw [chi4_def]
    exact mul_nonneg (le_max_left 0 _) (gammaCDF_nonneg _ _ _)

/-- Counterexample for Erratum 10 (`Manuscript_ArXiv.tex`, line 222): the paper's `P_1^∞` writes
`(F^∞(β₃) - F^∞(β₂)) F^∞(θ₁)` (negative whenever `β₃ < β₂`), uses `β₂*` instead of `β₃*` in
the `χ₂^∞` prefactor `1 - F_{‖h₂‖_F²}^∞`, omits `χ₁^∞`, and evaluates `F_{‖h₀‖_F²}^∞` at an
`O(1)` argument, causing `0 < C_exact < C_asymp_inf`
(`P_1(P_S) / P_1^∞(P_S) → C_exact / C_asymp_inf < 1`). -/
theorem counterexample_line222_dl_asymptotic_discrepancies :
    let m : ℕ := 1
    let N : ℕ := 1
    let Ω2 : ℝ := 1
    let Ω1 : ℝ := 1
    let Ω0 : ℝ := 1
    let a1 : ℝ := 4 / 5
    let a2 : ℝ := 1 / 5
    let ρ : ℝ := 1 / 2
    let η : ℝ := 7 / 10
    let ϖ : ℝ := 0
    let σSI2 : ℝ := 0
    let σ2 : ℝ := 1
    let P_th : ℝ := 4
    let γth1 : ℝ := 1
    let γth2 : ℝ := 1 / 10
    let P_S : ℝ := 10
    let f2Inf (x : ℝ) := (m / Ω2 * x) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)
    let f1Inf (y : ℝ) := (m / Ω1 * y) ^ (2 * m * N) / Real.Gamma ((2 * m * N + 1 : ℕ) : ℝ)
    let b1 := beta1 η ρ ϖ σSI2 P_S P_th
    let b2 := beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
    let b3 := beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2
    let th1 := theta1 a1 a2 σ2 P_S γth1
    let b2s := beta2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
    let b3s := beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
    let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
    let C_exact : ℝ := ∫ t in (0 : ℝ)..T1,
      ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) * t ^ (2 * m * N - 1) *
        gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
          (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))
    let C_asymp_inf : ℝ := ∫ t in (0 : ℝ)..T1,
      ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) * t ^ (2 * m * N - 1) *
        (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^
          (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ))
    (b3 < b2 ∧ b2 < b1) ∧
      (f2Inf b3 - f2Inf b2) * f1Inf th1 < 0 ∧
      max 0 (f2Inf b2 - f2Inf b1) * f1Inf th1 = 0 ∧
      (b2s < b3s ∧ 1 - f2Inf b2s ≠ 1 - f2Inf b3s) ∧
      0 < C_exact ∧ C_exact < C_asymp_inf ∧ C_exact / C_asymp_inf ≠ 1 ∧
      Tendsto (fun P ↦
          outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P P_th γth1 /
            outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P P_th γth1)
        atTop (nhds (C_exact / C_asymp_inf)) := by
  dsimp only
  have hgam3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hphi : phi1 (7 / 10) (1 / 2) 0 0 = 0 := by rw [phi1_def]; norm_num
  have hb1 : beta1 (7 / 10) (1 / 2) 0 0 10 4 = 4 / 5 := by rw [beta1_def]; norm_num
  have hb2 : beta2 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 4 1 = 2 / 3 := by
    rw [beta2_def]; norm_num
  have hb3 : beta3 (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 4 (1 / 10) = 1 / 5 := by
    rw [beta3_def]; norm_num
  have hth1 : theta1 (4 / 5) (1 / 5) 1 10 1 = 1 / 3 := by rw [theta1_def]; norm_num
  have hb2s : beta2Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 4 1 = 2 / 3 := by
    rw [beta2Star_def, hb2]; norm_num
  have hb3s : beta3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 4 1 = 4 / 5 := by
    rw [beta3Star_def, hb1, hb2]; norm_num
  have hlim := outageProbU1DL_scaling_limit_lt_asymp (m := 1) (N := 1) (Ω2 := 1) (Ω1 := 1)
    (Ω0 := 1) (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := 0) (σSI2 := 0)
    (σ2 := 1) (P_th := 4) (γth1 := 1) le_rfl le_rfl zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl zero_lt_one
    (by norm_num) zero_lt_one (by norm_num) (by rw [hphi]; norm_num)
  dsimp only at hlim
  rcases hlim with ⟨hCpos, hClt, hTend⟩
  have hne : _ / _ ≠ (1 : ℝ) := ne_of_lt ((div_lt_one (hCpos.trans hClt)).mpr hClt)
  rw [hb1, hb2, hb3, hth1, hb2s, hb3s,
    show ((2 * 1 + 1 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hgam3]
  refine ⟨by constructor <;> norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, hCpos, hClt, hne, hTend⟩

/-- Counterexample for Erratum 11 (`Manuscript_ArXiv.tex`, Eq. (11),
lines 227–232): Eq. (11) places the logarithmic branch at `κ = p - t - 1 = 1` instead of `κ = 0`
(hitting `κ = 0` division by zero at `(t, p) = (0, 1)` and falsely taking the logarithmic branch
at `(0, 2)` when `N ≥ 2`), omits the `(1 - F_{‖h₂‖_F²}^∞(β₃*))` factor, and uses wrong binomial
power factors. Both the literal Eq. (11) expression `paperEq11` and the `κ = 0`-branched variant
`paperEq11LogZero` strictly exceed `chi2Asymp` at `m = N = 1, P_S = 10`. -/
theorem counterexample_eq11_chi2Asymp :
    ((1 : ℤ) - (0 : ℤ) - 1 = 0) ∧ ((2 : ℤ) - (0 : ℤ) - 1 = 1) ∧
      let m : ℕ := 1
      let N : ℕ := 1
      let Ω2 : ℝ := 1
      let Ω1 : ℝ := 1
      let Ω0 : ℝ := 1
      let a1 : ℝ := 4 / 5
      let a2 : ℝ := 1 / 5
      let ρ : ℝ := 1 / 2
      let η : ℝ := 7 / 10
      let ϖ : ℝ := 0
      let σSI2 : ℝ := 0
      let σ2 : ℝ := 1
      let P_S : ℝ := 10
      let P_th : ℝ := 1
      let γth1 : ℝ := 1
      let eps1 : ℝ := 1 / σ2
      let eps2 : ℝ := 1 / (a2 * (P_S / 2) * theta1 a1 a2 σ2 P_S γth1 + σ2)
      let pre : ℝ :=
        (2 * (m * N : ℕ) : ℝ) * (2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) *
            (m * σ2 / (η * P_th * Ω0)) ^ (m * N) /
          (Real.Gamma ((2 * m * N + 1 : ℕ) : ℝ) * Real.Gamma ((m * N + 1 : ℕ) : ℝ))
      let paperEq11 : ℝ :=
        pre * ∑ t ∈ Finset.range (2 * m * N), ∑ p ∈ Finset.range (m * N + 1),
          let kap : ℝ := (p : ℝ) - (t : ℝ) - 1
          ((2 * m * N - 1).choose t : ℝ) * ((m * N).choose p : ℝ) *
            (-σ2) ^ (2 * m * N - 1 - t) * (a1 / a2) ^ (m * N) *
            ((γth1 * (a1 / a2) - 1) / σ2) ^ (m * N - p) *
            if kap = 1 then Real.log eps1 - Real.log eps2
            else (eps1 ^ kap - eps2 ^ kap) / kap
      let paperEq11LogZero : ℝ :=
        pre * ∑ t ∈ Finset.range (2 * m * N), ∑ p ∈ Finset.range (m * N + 1),
          let kap : ℝ := (p : ℝ) - (t : ℝ) - 1
          ((2 * m * N - 1).choose t : ℝ) * ((m * N).choose p : ℝ) *
            (-σ2) ^ (2 * m * N - 1 - t) * (a1 / a2) ^ (m * N) *
            ((γth1 * (a1 / a2) - 1) / σ2) ^ (m * N - p) *
            if kap = 0 then Real.log eps1 - Real.log eps2
            else (eps1 ^ kap - eps2 ^ kap) / kap
      let c := chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
      0 < c ∧ c < paperEq11LogZero ∧ c < paperEq11 ∧ paperEq11 ≠ c := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  dsimp only
  have hgam1 : Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ) = 1 := by
    rw [show ((1 * 1 + 1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hgam2 : Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ) = 1 := by
    rw [show ((2 * 1 * 1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hgam3 : Real.Gamma ((2 * 1 * 1 + 1 : ℕ) : ℝ) = 2 := by
    rw [show ((2 * 1 * 1 + 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hth1 : theta1 (4 / 5) (1 / 5) 1 10 1 = 1 / 3 := by rw [theta1_def]; norm_num
  have hb3s : beta3Star (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 = 2 / 3 := by
    rw [beta3Star_def, beta1_def, beta2_def]; norm_num
  have hc_int :
      chi2Asymp 1 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 =
        (1 - ((1 : ℕ) / 1 * (2 / 3)) ^ (2 * 1) / Real.Gamma ((2 * 1 + 1 : ℕ) : ℝ)) *
          ∫ y in (0 : ℝ)..(1 / 3),
            (((1 : ℕ) / (1 : ℝ)) ^ (2 * 1 * 1) / Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ)) *
              y ^ (2 * 1 * 1 - 1) *
              ((((1 : ℕ) / (1 : ℝ)) *
                (1 / ((7 / 10 : ℝ) * 1) * (1 - sinr11 (4 / 5) (1 / 5) 1 10 y))) ^ (1 * 1) /
                Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ)) := by
    rw [← chi2Asymp_integral_eq le_rfl le_rfl zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      zero_lt_one (by norm_num) zero_lt_one zero_lt_one (by norm_num), hb3s, hth1]
  have hcont : ContinuousOn (fun y : ℝ ↦
      (((1 : ℕ) / (1 : ℝ)) ^ (2 * 1 * 1) / Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ)) *
        y ^ (2 * 1 * 1 - 1) *
        ((((1 : ℕ) / (1 : ℝ)) *
          (1 / ((7 / 10 : ℝ) * 1) * (1 - sinr11 (4 / 5) (1 / 5) 1 10 y))) ^ (1 * 1) /
          Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ))) (Icc 0 (1 / 3)) := by
    intro y hy
    have hden : (1 / 5 : ℝ) * (10 / 2) * y + 1 ≠ 0 := by linarith [hy.1]
    have hcat : ContinuousAt (fun s : ℝ ↦
        (((1 : ℕ) / (1 : ℝ)) ^ (2 * 1 * 1) / Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ)) *
          s ^ (2 * 1 * 1 - 1) *
          ((((1 : ℕ) / (1 : ℝ)) *
            (1 / ((7 / 10 : ℝ) * 1) * (1 - sinr11 (4 / 5) (1 / 5) 1 10 s))) ^ (1 * 1) /
            Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ))) y := by
      simp only [sinr11_def]
      fun_prop (disch := assumption)
    exact hcat.continuousWithinAt
  have hc_pos : 0 < chi2Asymp 1 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 := by
    rw [hc_int]
    have hpre_pos :
        0 < 1 - ((1 : ℕ) / 1 * (2 / 3)) ^ (2 * 1) / Real.Gamma ((2 * 1 + 1 : ℕ) : ℝ) := by
      rw [show ((2 * 1 + 1 : ℕ) : ℝ) = ((2 * 1 * 1 + 1 : ℕ) : ℝ) by rfl, hgam3]
      norm_num
    refine mul_pos hpre_pos ?_
    refine intervalIntegral.integral_pos (by norm_num) hcont ?_ ?_
    · intro y hy
      have hsinr_le : sinr11 (4 / 5) (1 / 5) 1 10 y ≤ 1 := by
        rw [sinr11_def, div_le_one (by linarith [hy.1])]
        linarith [hy.2]
      have hg2 : 0 ≤ Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ) := Real.Gamma_nonneg_of_nonneg (by norm_num)
      have hg1 : 0 ≤ Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ) := Real.Gamma_nonneg_of_nonneg (by norm_num)
      have hy0 := hy.1
      positivity
    · refine ⟨1 / 6, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsinr_lt : sinr11 (4 / 5) (1 / 5) 1 10 (1 / 6) < 1 := by rw [sinr11_def]; norm_num
      have hg2 : 0 < Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ) := by rw [hgam2]; norm_num
      have hg1 : 0 < Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ) := by rw [hgam1]; norm_num
      have hdiff : 0 < 1 - sinr11 (4 / 5) (1 / 5) 1 10 (1 / 6) := sub_pos.mpr hsinr_lt
      positivity
  have hc_upper : chi2Asymp 1 1 1 1 1 (4 / 5) (1 / 5) (1 / 2) (7 / 10) 0 0 1 10 1 1 ≤ 10 / 81 := by
    rw [hc_int]
    have hpre_eq : (1 - ((1 : ℕ) / 1 * (2 / 3)) ^ (2 * 1) / Real.Gamma ((2 * 1 + 1 : ℕ) : ℝ)) =
        7 / 9 := by
      rw [show ((2 * 1 + 1 : ℕ) : ℝ) = ((2 * 1 * 1 + 1 : ℕ) : ℝ) by rfl, hgam3]; norm_num
    have hint_le : ∫ y in (0 : ℝ)..(1 / 3),
          (((1 : ℕ) / (1 : ℝ)) ^ (2 * 1 * 1) / Real.Gamma ((2 * 1 * 1 : ℕ) : ℝ)) *
            y ^ (2 * 1 * 1 - 1) *
            ((((1 : ℕ) / (1 : ℝ)) *
              (1 / ((7 / 10 : ℝ) * 1) * (1 - sinr11 (4 / 5) (1 / 5) 1 10 y))) ^ (1 * 1) /
              Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ)) ≤
        ∫ _y in (0 : ℝ)..(1 / 3), (10 / 21 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
        exact hcont.integrableOn_Icc
      · intro y hy
        have hsinr_nn : 0 ≤ sinr11 (4 / 5) (1 / 5) 1 10 y := by
          rw [sinr11_def]; exact div_nonneg (by linarith [hy.1]) (by linarith [hy.1])
        have hdiff_le : 1 - sinr11 (4 / 5) (1 / 5) 1 10 y ≤ 1 := by linarith
        rw [hgam2]
        norm_num
        nlinarith [hy.1, hy.2]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    rw [hpre_eq]
    linarith
  have hpaper_eq :
      ((2 * (1 * 1 : ℕ) : ℝ) * (2 * 1 / ((1 / 5 : ℝ) * 10 * 1)) ^ (2 * 1 * 1) *
          (1 * 1 / ((7 / 10 : ℝ) * 1 * 1)) ^ (1 * 1) /
        (Real.Gamma ((2 * 1 * 1 + 1 : ℕ) : ℝ) * Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ))) *
        ∑ t ∈ Finset.range (2 * 1 * 1), ∑ p ∈ Finset.range (1 * 1 + 1),
          ((2 * 1 * 1 - 1).choose t : ℝ) * ((1 * 1).choose p : ℝ) *
            (-(1 : ℝ)) ^ (2 * 1 * 1 - 1 - t) * ((4 / 5 : ℝ) / (1 / 5)) ^ (1 * 1) *
            ((1 * ((4 / 5 : ℝ) / (1 / 5)) - 1) / 1) ^ (1 * 1 - p) *
            (if (p : ℝ) - (t : ℝ) - 1 = 1 then
              Real.log (1 / 1) -
                Real.log (1 / (1 / 5 * (10 / 2) * theta1 (4 / 5) (1 / 5) 1 10 1 + 1))
            else
              ((1 / (1 : ℝ)) ^ ((p : ℝ) - (t : ℝ) - 1) -
                (1 / (1 / 5 * (10 / 2) * theta1 (4 / 5) (1 / 5) 1 10 1 + 1)) ^
                  ((p : ℝ) - (t : ℝ) - 1)) / ((p : ℝ) - (t : ℝ) - 1)) = 20 / 7 := by
    rw [hth1, hgam3, hgam1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hlogzero_lb : 20 / 21 ≤
      ((2 * (1 * 1 : ℕ) : ℝ) * (2 * 1 / ((1 / 5 : ℝ) * 10 * 1)) ^ (2 * 1 * 1) *
          (1 * 1 / ((7 / 10 : ℝ) * 1 * 1)) ^ (1 * 1) /
        (Real.Gamma ((2 * 1 * 1 + 1 : ℕ) : ℝ) * Real.Gamma ((1 * 1 + 1 : ℕ) : ℝ))) *
        ∑ t ∈ Finset.range (2 * 1 * 1), ∑ p ∈ Finset.range (1 * 1 + 1),
          ((2 * 1 * 1 - 1).choose t : ℝ) * ((1 * 1).choose p : ℝ) *
            (-(1 : ℝ)) ^ (2 * 1 * 1 - 1 - t) * ((4 / 5 : ℝ) / (1 / 5)) ^ (1 * 1) *
            ((1 * ((4 / 5 : ℝ) / (1 / 5)) - 1) / 1) ^ (1 * 1 - p) *
            (if (p : ℝ) - (t : ℝ) - 1 = 0 then
              Real.log (1 / 1) -
                Real.log (1 / (1 / 5 * (10 / 2) * theta1 (4 / 5) (1 / 5) 1 10 1 + 1))
            else
              ((1 / (1 : ℝ)) ^ ((p : ℝ) - (t : ℝ) - 1) -
                (1 / (1 / 5 * (10 / 2) * theta1 (4 / 5) (1 / 5) 1 10 1 + 1)) ^
                  ((p : ℝ) - (t : ℝ) - 1)) / ((p : ℝ) - (t : ℝ) - 1)) := by
    rw [hth1, hgam3, hgam1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    have hlog_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith
    have hlog_eq : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith [hlog_eq, hlog_le]
  simp only [Nat.cast_one]
  rw [hpaper_eq]
  exact ⟨hc_pos, lt_of_le_of_lt hc_upper (by linarith), lt_of_le_of_lt hc_upper (by norm_num),
    ne_of_gt (lt_of_le_of_lt hc_upper (by norm_num))⟩

/-- Counterexample for Erratum 12 (`Manuscript_ArXiv.tex`, lines 235 and 263): under the
Section IV parameters with `m = 1, N = 2`, the true diversity order of `U₁` with direct link is
`2mN = 4` (by `diversityOrder_outageProbU1DL`), strictly refuting the paper's claimed diversity
order `2m(N + 1) = 6`. -/
theorem counterexample_diversity_order_U1DL :
    let m : ℕ := 1
    let N : ℕ := 2
    let Ω2 : ℝ := 1
    let Ω1 : ℝ := 4 / 9
    let Ω0 : ℝ := 4
    let a1 : ℝ := 4 / 5
    let a2 : ℝ := 1 / 5
    let ρ : ℝ := 1 / 2
    let η : ℝ := 7 / 10
    let ϖ : ℝ := 1
    let σSI2 : ℝ := 1 / 1000
    let σ2 : ℝ := 1
    let P_th : ℝ := 1
    let γth1 : ℝ := 1
    Tendsto (fun P_S ↦
        -Real.log (outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) /
          Real.log P_S)
      atTop (nhds ((2 * (m * N : ℕ) : ℕ) : ℝ)) ∧
      ((2 * (m * N : ℕ) : ℕ) : ℝ) ≠ ((2 * m * (N + 1) : ℕ) : ℝ) := by
  dsimp only
  have hphi : phi1 (7 / 10) (1 / 2) 1 (1 / 1000) = 7 / 19993 := by
    rw [phi1_def]; norm_num
  refine ⟨?_, by norm_num⟩
  have hlim := diversityOrder_outageProbU1DL (m := 1) (N := 2) (Ω2 := 1) (Ω1 := 4 / 9) (Ω0 := 4)
    (a1 := 4 / 5) (a2 := 1 / 5) (ρ := 1 / 2) (η := 7 / 10) (ϖ := 1) (σSI2 := 1 / 1000)
    (σ2 := 1) (P_th := 1) (γth1 := 1)
    le_rfl (by omega) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_le_one (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by rw [hphi]; norm_num)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlim

end Papers.arxiv_2410_21020

end
