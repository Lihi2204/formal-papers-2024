module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EnsemblePartition
public import Papers.arxiv_2405_05056.EquilibriumExistence
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2405_05056.ConcentrationSets
import Papers.arxiv_2405_05056.EmpiricalMeasureLimits
import Papers.arxiv_2405_05056.LargeDeviationRestriction
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Large-`N` Convergence of Tracial Observables

This module formalizes Theorem `thm:convergence_of_tracial_observables` from Section 3.1–3.2 of
Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`): under `MultiTraceInteractionAssumptions`, any bounded-constituent tracial
observable dominated by a symmetric average with integrable coincidence marginals converges in
expectation to its equilibrium-measure evaluation, proved under standard Lean axioms.

## Main declarations

* `tendsto_tracialObservable_equilibriumMeasure`: main convergence theorem
  `⟨F_N⟩_{p_N} → f (⟨f_1, μ_E⟩, ..., ⟨f_n, μ_E⟩)` as `N → ∞`.
* `tendsto_tracialObservable_equilibriumMeasure_dite`: conditional (`dite` on `Z_N ≠ 0 ∧ Z_N ≠ ⊤`)
  corollary of `tendsto_tracialObservable_equilibriumMeasure`.

## Source correspondence

* Theorem `thm:convergence_of_tracial_observables` (`main.tex`,
  lines 503–519) and Section `subsec:proof_that_eq_measure_is_spec_density` (lines 746–780).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section MainConvergence

private theorem continuous_tracialObservable_of_assumptions {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {m : Fin n → ℕ} {constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ}
    (hconst_cont : ∀ i, Continuous (constituents i))
    (hf_cont : ∀ ν : ProbabilityMeasure ℝ,
      ContinuousAt f (fun i ↦ ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (ν : Measure ℝ))))
    (N : ℕ) :
    Continuous (tracialObservable f m constituents N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact continuous_of_discreteTopology
  · let _ : NeZero N := ⟨hN_pos.ne'⟩
    rw [continuous_iff_continuousAt]
    intro x₀
    have hΦ_cont : Continuous fun x : Fin N → ℝ ↦
        fun i : Fin n ↦ symmAvg (m i) N (constituents i) x :=
      continuous_pi fun i ↦ continuous_symmAvg (hconst_cont i)
    have hpt_eq : (fun i : Fin n ↦ symmAvg (m i) N (constituents i) x₀) =
        fun i ↦ ∫ y, constituents i y
          ∂(Measure.pi fun _ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure ℝ)) := by
      ext i; exact (integral_pi_empiricalMeasureOfFintype (m i) (constituents i) x₀).symm
    have hf_at : ContinuousAt f (fun i : Fin n ↦ symmAvg (m i) N (constituents i) x₀) := by
      rw [hpt_eq]; exact hf_cont (TauCeti.Probability.empiricalMeasureOfFintype x₀)
    exact (hf_at.comp hΦ_cont.continuousAt).congr
      (Eventually.of_forall fun x ↦ (tracialObservable_apply f m constituents N x).symm)

private theorem tendsto_evalConstituents {n : ℕ} {m : Fin n → ℕ}
    {constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ}
    (hconst_cont : ∀ i, Continuous (constituents i))
    (hconst_bdd : ∀ i, ∃ M, ∀ y, |constituents i y| ≤ M)
    {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (htend : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun r i ↦ ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (νs r : Measure ℝ))) l
      (𝓝 (fun i ↦ ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (ν : Measure ℝ)))) := by
  rw [tendsto_pi_nhds]
  intro i
  obtain ⟨M, hM⟩ := hconst_bdd i
  let bcf : BoundedContinuousFunction (Fin (m i) → ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (constituents i) (hconst_cont i) M
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)
  have hc_pi : Continuous (fun μ : ProbabilityMeasure ℝ ↦
      ProbabilityMeasure.pi (fun _ : Fin (m i) ↦ μ)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id)
  have hpi : Tendsto (fun r ↦ ProbabilityMeasure.pi (fun _ : Fin (m i) ↦ νs r)) l
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin (m i) ↦ ν))) :=
    hc_pi.continuousAt.tendsto.comp htend
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpi) bcf
  simpa [bcf, ProbabilityMeasure.toMeasure_pi] using hint

/-- Main convergence theorem for tracial observables (`thm:convergence_of_tracial_observables`):
under `MultiTraceInteractionAssumptions`, if `|F_N| ≤ symmAvg m_g N g` with coincidence-marginal
integrability of `g` against `exp (-h.u)`, each constituent `f_i` is continuous and bounded, and
`f` is continuous at `(⟨f_1, ν⟩, ..., ⟨f_n, ν⟩)` for every probability measure `ν`, then
`⟨F_N⟩_{p_N} → f(⟨f_1, μ_E⟩, ..., ⟨f_n, μ_E⟩)` as `N → ∞`. -/
theorem tendsto_tracialObservable_equilibriumMeasure {β : ℝ} {k n m_g : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {f : (Fin n → ℝ) → ℝ} {m : Fin n → ℕ}
    {constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ} {g : (Fin m_g → ℝ) → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : ∀ (r : ℕ) (τ : Fin m_g → Fin r),
      Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume)
    (hF_le : ∀ (N : ℕ) (x : Fin N → ℝ),
      |tracialObservable f m constituents N x| ≤ symmAvg m_g N g x)
    (hconst_cont : ∀ i, Continuous (constituents i))
    (hconst_bdd : ∀ i, ∃ M, ∀ y, |constituents i y| ≤ M)
    (hf_cont : ∀ ν : ProbabilityMeasure ℝ,
      ContinuousAt f (fun i ↦ ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (ν : Measure ℝ)))) :
    Tendsto (fun N : ℕ ↦
      ∫ x, tracialObservable f m constituents N x
        ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 (f (fun i ↦ ∫ y, constituents i y
        ∂(Measure.pi fun _ ↦ (equilibriumMeasure h : Measure ℝ))))) := by
  let E := (minEnergy β k U).toReal
  let μ_E := equilibriumMeasure h
  let evalC : ProbabilityMeasure ℝ → (Fin n → ℝ) := fun ν i ↦
    ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (ν : Measure ℝ))
  let L : ℝ := f (evalC μ_E)
  let F_obs : ∀ N : ℕ, (Fin N → ℝ) → ℝ := tracialObservable f m constituents
  let expVal : ℕ → ℝ := fun N ↦
    ∫ x, F_obs N x ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
      (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))
  have hF_cont : ∀ N, Continuous (F_obs N) :=
    continuous_tracialObservable_of_assumptions hconst_cont hf_cont
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hbad' : ∀ N : ℕ, ∃ n₁ ≥ N, ε ≤ |expVal n₁ - L| := fun N ↦ by
    obtain ⟨n₁, hn₁, hdist⟩ := hbad N
    exact ⟨n₁, hn₁, by simpa only [Real.dist_eq] using hdist⟩
  have hexists_ν : ∀ r : ℕ, ∃ ν_r : ProbabilityMeasure ℝ,
      multiTraceEnergy β k U ν_r ≤ ((E + ((r : ℝ) + 1)⁻¹ : ℝ) : EReal) ∧
        ε / 2 ≤ |f (evalC ν_r) - L| := fun r ↦ by
    let η : ℝ := ((r : ℝ) + 1)⁻¹
    have hη : 0 < η := by positivity
    have htail_F := tendsto_integral_compl_aSet_zero h hη hg_m hg_nn hg_int
      (fun N ↦ (hF_cont N).aestronglyMeasurable) hF_le
    have htail_L : Tendsto (fun N : ℕ ↦
        |L| * (eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)).real
          (aSet β k U E η N)ᶜ) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |L|)).mul
        (tendsto_eigenvalueMeasure_compl_aSet_zero h hη)
    have hev_good := (eventually_gt_atTop 0).and ((eventually_nonempty_aSet h hη).and
      (((htail_F.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))).and
        (htail_L.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))))
    obtain ⟨N_r, hNr⟩ := eventually_atTop.mp hev_good
    let step : ℕ → {N : ℕ // N_r ≤ N ∧ ε ≤ |expVal N - L|} :=
      Nat.rec ⟨Classical.choose (hbad' N_r), (Classical.choose_spec (hbad' N_r)).1,
          (Classical.choose_spec (hbad' N_r)).2⟩
        fun _ prev ↦ ⟨Classical.choose (hbad' (prev.1 + 1)),
          le_trans (Nat.le_succ _) (Classical.choose_spec (hbad' (prev.1 + 1))).1 |>.trans'
            (prev.2.1),
          (Classical.choose_spec (hbad' (prev.1 + 1))).2⟩
    let φ : ℕ → ℕ := fun j ↦ (step j).1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hbad' ((step j).1 + 1))).1
    have hφ_pos : ∀ j, NeZero (φ j) := fun j ↦ ⟨((hNr (φ j) (step j).2.1).1).ne'⟩
    have hexists_pt : ∀ j : ℕ, ∃ yj ∈ aSet β k U E η (φ j),
        ε / 2 ≤ |F_obs (φ j) yj - L| := fun j ↦ by
      let N := φ j
      rcases hNr N (step j).2.1 with ⟨_, hA_ne, hF_compl, hL_compl⟩
      have hF_compl' : |∫ x in (aSet β k U E η N)ᶜ, F_obs N x
          ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))| < ε / 4 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hF_compl
      let A := aSet β k U E η N
      have hA_meas : MeasurableSet A := measurableSet_aSet h.continuous_U.measurable E η N
      let pN : Measure (Fin N → ℝ) :=
        (eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))
      have hF_int := integrable_eigenvalueMeasure_of_le_symmAvg h hg_m hg_nn hg_int N
        (hF_cont N).aestronglyMeasurable (hF_le N)
      have hsplit : expVal N - L =
          (∫ x in A, (F_obs N x - L) ∂pN) + (∫ x in Aᶜ, F_obs N x ∂pN) - L * pN.real Aᶜ := by
        have h1 : expVal N = (∫ x in A, F_obs N x ∂pN) + ∫ x in Aᶜ, F_obs N x ∂pN :=
          (integral_add_compl hA_meas hF_int).symm
        have h2 : L = (∫ _ in A, L ∂pN) + L * pN.real Aᶜ := by
          have := (integral_add_compl hA_meas (integrable_const L) (μ := pN)).symm
          rw [integral_const, probReal_univ, one_smul, setIntegral_const, smul_eq_mul,
            setIntegral_const, smul_eq_mul, mul_comm (pN.real Aᶜ) L, mul_comm (pN.real A) L] at this
          rw [setIntegral_const, smul_eq_mul, mul_comm (pN.real A) L]
          exact this
        have h3 : ∫ x in A, (F_obs N x - L) ∂pN =
            (∫ x in A, F_obs N x ∂pN) - ∫ _ in A, L ∂pN :=
          integral_sub hF_int.integrableOn (integrable_const L).integrableOn
        linarith
      have hpA_le : pN.real A ≤ 1 := by
        simpa [Measure.real, probReal_univ] using ENNReal.toReal_mono (measure_ne_top pN _)
          (measure_mono (Set.subset_univ A))
      have hpA_nn : 0 ≤ pN.real A := ENNReal.toReal_nonneg
      have hL_abs : |L * pN.real Aᶜ| < ε / 4 := by
        rwa [abs_mul, abs_of_nonneg measureReal_nonneg]
      have hbad_j : ε ≤ |expVal N - L| := (step j).2.2
      by_cases hhi : L + ε ≤ expVal N
      · obtain ⟨ymax, hymax_mem, hymax⟩ :=
          (isCompact_aSet h E η N).exists_isMaxOn hA_ne (hF_cont N).continuousOn
        refine ⟨ymax, hymax_mem, ?_⟩
        have hint_ge : ε / 2 ≤ ∫ x in A, (F_obs N x - L) ∂pN := by
          linarith [abs_lt.mp hF_compl', abs_lt.mp hL_abs]
        have hint_le : ∫ x in A, (F_obs N x - L) ∂pN ≤ (F_obs N ymax - L) * pN.real A := by
          refine (setIntegral_mono_on (hF_int.sub (integrable_const L)).integrableOn
            (integrable_const _).integrableOn hA_meas fun x hx ↦ ?_).trans_eq
            (by rw [setIntegral_const, smul_eq_mul, mul_comm])
          exact sub_le_sub_right (hymax hx) L
        have hpos_max : 0 < F_obs N ymax - L := by
          by_contra hle; push Not at hle
          nlinarith
        exact (by nlinarith : ε / 2 ≤ F_obs N ymax - L).trans (le_abs_self _)
      · obtain ⟨ymin, hymin_mem, hymin⟩ :=
          (isCompact_aSet h E η N).exists_isMinOn hA_ne (hF_cont N).continuousOn
        refine ⟨ymin, hymin_mem, ?_⟩
        have hlo : expVal N ≤ L - ε := by
          rw [le_abs] at hbad_j
          rcases hbad_j with h1 | h2 <;> linarith
        have hint_ge : ε / 2 ≤ -(∫ x in A, (F_obs N x - L) ∂pN) := by
          linarith [abs_lt.mp hF_compl', abs_lt.mp hL_abs]
        have hint_le : -(∫ x in A, (F_obs N x - L) ∂pN) ≤ (L - F_obs N ymin) * pN.real A := by
          rw [← integral_neg]
          refine (setIntegral_mono_on (hF_int.sub (integrable_const L)).neg.integrableOn
            (integrable_const _).integrableOn hA_meas fun x hx ↦ ?_).trans_eq
            (by rw [setIntegral_const, smul_eq_mul, mul_comm])
          have hy : F_obs N ymin ≤ F_obs N x := hymin hx
          change -(F_obs N x - L) ≤ L - F_obs N ymin
          linarith
        have hpos_min : 0 < L - F_obs N ymin := by
          by_contra hle; push Not at hle
          nlinarith
        exact (by nlinarith : ε / 2 ≤ L - F_obs N ymin).trans
          (by rw [abs_sub_comm]; exact le_abs_self _)
    let y : ∀ j, Fin (φ j) → ℝ := fun j ↦ Classical.choose (hexists_pt j)
    have hy_mem : ∀ j, y j ∈ aSet β k U E η (φ j) :=
      fun j ↦ (Classical.choose_spec (hexists_pt j)).1
    have hy_far : ∀ j, ε / 2 ≤ |F_obs (φ j) (y j) - L| := fun j ↦
      (Classical.choose_spec (hexists_pt j)).2
    obtain ⟨ψ, ν_r, hψ, htend_emp, hE_νr⟩ :=
      exists_subseq_empiricalMeasure_aSet_tendsto h η hφ_mono hy_mem
    have htend_F : Tendsto (fun j ↦ F_obs (φ (ψ j)) (y (ψ j))) atTop (𝓝 (f (evalC ν_r))) := by
      have htend_c := (hf_cont ν_r).tendsto.comp
        (tendsto_evalConstituents hconst_cont hconst_bdd htend_emp)
      refine htend_c.congr fun j ↦ ?_
      let _ : NeZero (φ (ψ j)) := hφ_pos (ψ j)
      exact (tracialObservable_eq_integral f m constituents (y (ψ j))).symm
    have htend_abs : Tendsto (fun j ↦ |F_obs (φ (ψ j)) (y (ψ j)) - L|) atTop
        (𝓝 |f (evalC ν_r) - L|) := (htend_F.sub tendsto_const_nhds).abs
    refine ⟨ν_r, hE_νr, ge_of_tendsto htend_abs (Eventually.of_forall fun j ↦ ?_)⟩
    simpa only [F_obs] using hy_far (ψ j)
  let ν_seq : ℕ → ProbabilityMeasure ℝ := fun r ↦ Classical.choose (hexists_ν r)
  have hν_E : ∀ r : ℕ, multiTraceEnergy β k U (ν_seq r) ≤ ((E + ((r : ℝ) + 1)⁻¹ : ℝ) : EReal) :=
    fun r ↦ (Classical.choose_spec (hexists_ν r)).1
  have hν_far : ∀ r : ℕ, ε / 2 ≤ |f (evalC (ν_seq r)) - L| :=
    fun r ↦ (Classical.choose_spec (hexists_ν r)).2
  have hν_sub : ∀ r : ℕ, multiTraceEnergy β k U (ν_seq r) ≤ ((E + 1 : ℝ) : EReal) := fun r ↦
    (hν_E r).trans (EReal.coe_le_coe_iff.mpr
      (_root_.add_le_add_right
        (inv_le_one_of_one_le₀
          (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith : (1 : ℝ) ≤ (r : ℝ) + 1)) E))
  obtain ⟨ν_lim, _, χ, hχ, htend_χ⟩ :=
    (isCompact_sublevel_multiTraceEnergy h (E + 1)).tendsto_subseq hν_sub
  have hlim_E : multiTraceEnergy β k U ν_lim ≤ minEnergy β k U := by
    have h1 := le_liminf_multiTraceEnergy_of_tendsto h htend_χ
    have h2 : Tendsto (fun r : ℕ ↦ ((E + ((χ r : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop
        (𝓝 ((E + 0 : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.continuousAt.tendsto).comp (tendsto_const_nhds.add ?_)
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop).atTop_add tendsto_const_nhds)
    rw [add_zero, coe_toReal_minEnergy h] at h2
    exact h1.trans ((liminf_le_liminf (Eventually.of_forall fun r ↦ hν_E (χ r))).trans_eq
      h2.liminf_eq)
  have hν_eq : ν_lim = μ_E :=
    equilibriumMeasure_unique h (fun ρ ↦ hlim_E.trans (minEnergy_le β k U ρ))
  subst hν_eq
  have htend_fL : Tendsto (fun r ↦ |f (evalC (ν_seq (χ r))) - L|) atTop (𝓝 0) := by
    have h1 := (((hf_cont μ_E).tendsto.comp
      (tendsto_evalConstituents hconst_cont hconst_bdd htend_χ)).sub
        (tendsto_const_nhds (x := L))).abs
    simpa [evalC, L, sub_self, abs_zero] using h1
  have hle_zero : ε / 2 ≤ 0 := ge_of_tendsto htend_fL (Eventually.of_forall fun r ↦ hν_far (χ r))
  linarith

/-- Conditional-form (`dite` on `Z_N ≠ 0 ∧ Z_N ≠ ⊤`) corollary of
`tendsto_tracialObservable_equilibriumMeasure`. -/
theorem tendsto_tracialObservable_equilibriumMeasure_dite {β : ℝ} {k n m_g : ℕ}
    {U : (Fin k → ℝ) → ℝ} (h : MultiTraceInteractionAssumptions β k U) {f : (Fin n → ℝ) → ℝ}
    {m : Fin n → ℕ} {constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ} {g : (Fin m_g → ℝ) → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : ∀ (r : ℕ) (τ : Fin m_g → Fin r),
      Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume)
    (hF_le : ∀ (N : ℕ) (x : Fin N → ℝ),
      |tracialObservable f m constituents N x| ≤ symmAvg m_g N g x)
    (hconst_cont : ∀ i, Continuous (constituents i))
    (hconst_bdd : ∀ i, ∃ M, ∀ y, |constituents i y| ≤ M)
    (hf_cont : ∀ ν : ProbabilityMeasure ℝ,
      ContinuousAt f (fun i ↦ ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (ν : Measure ℝ)))) :
    Tendsto (fun N : ℕ ↦
      if hZ : eigenvaluePartition β k U N ≠ 0 ∧ eigenvaluePartition β k U N ≠ ⊤ then
        ∫ x, tracialObservable f m constituents N x
          ∂(eigenvalueMeasure β k U N hZ.1 hZ.2 : Measure (Fin N → ℝ))
      else 0)
      atTop
      (𝓝 (f (fun i ↦ ∫ y, constituents i y
        ∂(Measure.pi fun _ ↦ (equilibriumMeasure h : Measure ℝ))))) :=
  (tendsto_tracialObservable_equilibriumMeasure h hg_m hg_nn hg_int hF_le hconst_cont
    hconst_bdd hf_cont).congr fun N ↦ by
    rw [dite_eq_left ⟨eigenvaluePartition_ne_zero h N, eigenvaluePartition_ne_top h N⟩]

end MainConvergence

end Papers.arxiv_2405_05056
