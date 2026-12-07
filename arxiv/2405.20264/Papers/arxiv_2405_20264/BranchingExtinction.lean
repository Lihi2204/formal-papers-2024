module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.Defs
public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution
public import PaperLib.Probability.BranchingProcess.MultitypeLimit

/-!
# Canonical Substitution Extinction Probability (`arXiv:2405.20264v2`, Section 2.5)

This module proves the general multitype substitution process generating-function identity and
extinction probability formula `eq:prob-ext-gen2` (`main.tex:475`) under standard Lean axioms:

1. `canonicalSubstProcess_prod_pow_integral`: generating-function moment identity at generation `t`.
2. `canonicalSubstProcess_extinction_prob_eq`: extinction probability equals `∏ i, q_i^{α₀(i)}`.
3. `bpa_extinction_prob_eq`: explicit specialization to the multitype branching process
   approximation `bpaEventPMF`, `bpaOffspring`, and `bpaOffspringLaw`.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open PaperLib

public section

/-! ### 1. General Canonical Substitution Extinction Formula -/

section CanonicalExtinction

private lemma offspringPGFMap_map_apply {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (s : ι → ℝ) (i : ι) :
    ProbabilityTheory.offspringPGFMap (fun j ↦ (p j).map (offspring j)) s i =
      ∑ k : κ i, (p i k).toReal * ∏ j : ι, s j ^ offspring i k j := by
  classical
  rw [ProbabilityTheory.offspringPGFMap_apply, ProbabilityTheory.multivariatePGF_apply]
  let S : Finset (ι → ℕ) := Finset.univ.image (offspring i)
  have hzero : ∀ m : ι → ℕ, m ∉ S →
      (((p i).map (offspring i)) m).toReal * ∏ j : ι, s j ^ m j = 0 := by
    intro m hm
    have hne : ∀ k : κ i, m ≠ offspring i k := fun k heq ↦
      hm (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq.symm⟩)
    simp [PMF.map_apply, hne]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ m ∈ S, (((p i).map (offspring i)) m).toReal * ∏ j : ι, s j ^ m j =
      ∑ k : κ i,
        if m = offspring i k then (p i k).toReal * ∏ j : ι, s j ^ offspring i k j else 0 := by
    intro m _
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun k _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : m = offspring i k
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (offspring i k)]
  · simp
  · intro m _ hm; simp [hm]
  · intro hmem; exact absurd (Finset.mem_image_of_mem (offspring i) (Finset.mem_univ k)) hmem

/-- Multivariate generating function identity for the canonical multitype substitution process:
at generation `t`, `E[∏ i, s_i^{α_t(i)}] = ∏ i, (F^[t](s)_i)^{α₀(i)}`. -/
theorem canonicalSubstProcess_prod_pow_integral {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ)
    {s : ι → ℝ} (hs : s ∈ Set.Icc (0 : ι → ℝ) 1) (t : ℕ) :
    ∫ ω, (∏ i : ι, s i ^ (ProbabilityTheory.canonicalSubstProcess offspring α₀ t ω i))
      ∂(ProbabilityTheory.canonicalSubstMeasure p) =
      ∏ i : ι, ((ProbabilityTheory.offspringPGFMap
        (fun j ↦ (p j).map (offspring j)))^[t] s i) ^ (α₀ i) := by
  let : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  let μ := ProbabilityTheory.canonicalSubstMeasure p
  let ℱ := ProbabilityTheory.canonicalSubstFiltration κ
  let α := ProbabilityTheory.canonicalSubstProcess offspring α₀
  let F := ProbabilityTheory.offspringPGFMap (fun j ↦ (p j).map (offspring j))
  have hproc := ProbabilityTheory.isStochasticSubstitutionProcess_canonicalSubstProcess
    p offspring α₀
  induction t generalizing s with
  | zero =>
      simp only [Function.iterate_zero, id_eq, ProbabilityTheory.canonicalSubstProcess_zero,
        MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul]
  | succ t ih =>
      let g : (ι → ℕ) → ℝ := fun n ↦ ∏ i : ι, s i ^ n i
      have hg_meas : Measurable g :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (measurable_of_countable (fun m : ℕ ↦ s i ^ m)).comp (measurable_pi_apply i)
      have hg_bd : ∀ n : ι → ℕ, ‖g n‖ ≤ 1 := fun n ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hs.1 i) _)]
        exact Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hs.1 i) _)
          (fun i _ ↦ pow_le_one₀ (hs.1 i) (hs.2 i))
      have hf_int : MeasureTheory.Integrable (fun ω ↦ g (α (t + 1) ω)) μ :=
        MeasureTheory.Integrable.of_bound
          (hg_meas.comp ((hproc.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl)).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun ω ↦ hg_bd _)
      have htsum_eq (n : ι → ℕ) :
          ∑' y : ι → ℕ, (ProbabilityTheory.branchStepPMF p offspring n y).toReal * g y =
            ∏ i : ι, (F s i) ^ n i := by
        dsimp only [g, F]
        rw [ProbabilityTheory.tsum_branchStepPMF_prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← offspringPGFMap_map_apply]
      have hFs_mem : F s ∈ Set.Icc (0 : ι → ℝ) 1 :=
        ProbabilityTheory.mapsTo_offspringPGFMap_unitCube
          (fun j ↦ (p j).map (offspring j)) hs
      have hFs_meas : Measurable (fun ω ↦ ∏ i : ι, (F s i) ^ α t ω i) :=
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (measurable_of_countable (fun m : ℕ ↦ (F s i) ^ m)).comp (measurable_pi_apply i)).comp
          ((hproc.adapted t).mono (ℱ.le t) le_rfl)
      have hFs_int : MeasureTheory.Integrable (fun ω ↦ ∏ i : ι, (F s i) ^ α t ω i) μ :=
        MeasureTheory.Integrable.of_bound hFs_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hFs_mem.1 i) _)]
            exact Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hFs_mem.1 i) _)
              (fun i _ ↦ pow_le_one₀ (hFs_mem.1 i) (hFs_mem.2 i)))
      have hg_int : MeasureTheory.Integrable (fun ω ↦
          ∑' y : ι → ℕ, (ProbabilityTheory.branchStepPMF p offspring (α t ω) y).toReal * g y)
          μ := by
        simpa only [htsum_eq] using hFs_int
      have htower := ProbabilityTheory.setIntegral_comp_succ_eq hproc
        (B := Set.univ) MeasurableSet.univ g hf_int hg_int
      simp only [MeasureTheory.Measure.restrict_univ] at htower
      calc
        ∫ ω, g (α (t + 1) ω) ∂μ
            = ∫ ω, ∏ i : ι, (F s i) ^ α t ω i ∂μ := by
              rw [htower]
              exact MeasureTheory.integral_congr_ae
                (Filter.Eventually.of_forall fun ω ↦ htsum_eq (α t ω))
        _ = ∏ i : ι, (F^[t] (F s) i) ^ (α₀ i) := ih hFs_mem
        _ = ∏ i : ι, (F^[t + 1] s i) ^ (α₀ i) := by rw [Function.iterate_succ_apply]

private lemma canonicalSubstStep_zero {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (ω : ProbabilityTheory.CanonicalSubstSample ι κ) :
    ProbabilityTheory.canonicalSubstStep offspring t 0 ω = 0 := by
  ext j
  simp [ProbabilityTheory.canonicalSubstStep_apply]

/-- Extinction probability of the canonical multitype substitution process equals the product
of the minimal fixed point coordinates raised to the initial counts `α₀`. -/
theorem canonicalSubstProcess_extinction_prob_eq {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) :
    (ProbabilityTheory.canonicalSubstMeasure p).real
        {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess offspring α₀ t ω = 0} =
      ∏ i : ι,
        ProbabilityTheory.extinctionFixedPt (fun j ↦ (p j).map (offspring j)) i ^ (α₀ i) := by
  let μ := ProbabilityTheory.canonicalSubstMeasure p
  let ℱ := ProbabilityTheory.canonicalSubstFiltration κ
  let α := ProbabilityTheory.canonicalSubstProcess offspring α₀
  let F := ProbabilityTheory.offspringPGFMap (fun j ↦ (p j).map (offspring j))
  let q := ProbabilityTheory.extinctionFixedPt (fun j ↦ (p j).map (offspring j))
  let E : ℕ → Set (ProbabilityTheory.CanonicalSubstSample ι κ) := fun t ↦ {ω | α t ω = 0}
  have hproc := ProbabilityTheory.isStochasticSubstitutionProcess_canonicalSubstProcess
    p offspring α₀
  have hzero_stay : ∀ s ω, α s ω = 0 → ∀ k : ℕ, α (s + k) ω = 0 := by
    intro s ω hs k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
        dsimp only [α]
        rw [← Nat.add_assoc, ProbabilityTheory.canonicalSubstProcess_succ]
        change ProbabilityTheory.canonicalSubstStep offspring (s + k) (α (s + k) ω) ω = 0
        rw [ih, canonicalSubstStep_zero]
  have hmono : Monotone E := by
    intro s t hst ω hω
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    exact hzero_stay s ω hω k
  have hUnion : (⋃ t : ℕ, E t) = {ω | ∃ t : ℕ, α t ω = 0} := by ext ω; simp [E]
  have hmeas (t : ℕ) : MeasurableSet (E t) :=
    ProbabilityTheory.measurableSet_eq_const_of_measurable
      ((hproc.adapted t).mono (ℱ.le t) le_rfl) 0
  have hind (t : ℕ) (ω : ProbabilityTheory.CanonicalSubstSample ι κ) :
      Set.indicator (E t) (fun _ ↦ (1 : ℝ)) ω = ∏ i : ι, (0 : ℝ) ^ α t ω i := by
    by_cases hω : α t ω = 0
    · simp [E, hω]
    · have hne : ∃ i : ι, α t ω i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hω (funext hall)
      rcases hne with ⟨i, hi⟩
      rw [Set.indicator_of_notMem (by simpa [E] using hω),
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)]
  have hreal_eq (t : ℕ) : μ.real (E t) = ∏ i : ι, (F^[t] 0 i) ^ (α₀ i) := by
    rw [← MeasureTheory.integral_indicator_one (hmeas t)]
    have hcongr : ∫ ω, Set.indicator (E t) 1 ω ∂μ =
        ∫ ω, (∏ i : ι, (0 : ℝ) ^ α t ω i) ∂μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (hind t))
    rw [hcongr]
    exact canonicalSubstProcess_prod_pow_integral p offspring α₀
      ⟨le_rfl, fun _ ↦ zero_le_one⟩ t
  have htend_lhs :
      Filter.Tendsto (fun t ↦ μ.real (E t)) Filter.atTop (nhds (μ.real (⋃ t, E t))) :=
    (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top μ _)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop hmono)
  have htend_rhs :
      Filter.Tendsto (fun t ↦ ∏ i : ι, (F^[t] 0 i) ^ (α₀ i)) Filter.atTop
        (nhds (∏ i : ι, q i ^ (α₀ i))) := by
    have hq_lim := ProbabilityTheory.tendsto_iterate_zero_extinctionFixedPt
      (fun j ↦ (p j).map (offspring j))
    refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
    exact ((tendsto_pi_nhds.mp hq_lim) i).pow (α₀ i)
  have htend_lhs' :
      Filter.Tendsto (fun t ↦ ∏ i : ι, (F^[t] 0 i) ^ (α₀ i)) Filter.atTop
        (nhds (μ.real {ω | ∃ t : ℕ, α t ω = 0})) := by
    simpa only [hreal_eq, hUnion] using htend_lhs
  exact tendsto_nhds_unique htend_lhs' htend_rhs

/-- Explicit extinction probability formula `eq:prob-ext-gen2` (`main.tex:475`) for the MBPA
starting from initial infected counts `α₀`. -/
theorem bpa_extinction_prob_eq {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (α₀ : InfIdx σ ν → ℕ) :
    let _ : MeasurableSpace (OffspringEvent σ) := ⊤
    let q := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
        {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0} =
      ∏ pv : σ × ν,
        ((p.ε pv.1 pv.2 * q (Sum.inr pv) + p.d pv.1) / (p.ε pv.1 pv.2 + p.d pv.1)) ^
          α₀ (Sum.inl pv) * q (Sum.inr pv) ^ α₀ (Sum.inr pv) := by
  intro m q
  have hm : @MeasurableSingletonClass (OffspringEvent σ) m := ⟨fun _ ↦ trivial⟩
  have hlaw : (fun j : InfIdx σ ν ↦ (bpaEventPMF p j).map (bpaOffspring j)) =
      bpaOffspringLaw p := by
    funext j; exact (bpaOffspringLaw_def p j).symm
  have hext := canonicalSubstProcess_extinction_prob_eq (bpaEventPMF p) bpaOffspring α₀
  rw [hlaw] at hext
  rw [hext, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun pv _ ↦ ?_
  have hfix : bpaPGF p q = q := by
    rw [bpaPGF_def]; exact ProbabilityTheory.extinctionFixedPt_fixed (bpaOffspringLaw p)
  have hinl : q (Sum.inl pv) =
      (p.ε pv.1 pv.2 * q (Sum.inr pv) + p.d pv.1) / (p.ε pv.1 pv.2 + p.d pv.1) := by
    have h := congrFun hfix (Sum.inl (pv.1, pv.2))
    rw [bpaPGF_apply_inl] at h
    exact h.symm
  dsimp only [q] at hinl ⊢
  rw [hinl]

end CanonicalExtinction

end

end Papers.arxiv_2405_20264
