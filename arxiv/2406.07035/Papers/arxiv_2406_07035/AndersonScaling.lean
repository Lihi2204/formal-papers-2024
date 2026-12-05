module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07035.RandomSchrodinger
public import Papers.arxiv_2406_07035.SpectralApplications

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform Random-Center Scaling Limit and 1D Anderson Instantiations

Completes the Section 3.3 specialization of `arXiv:2406.07035v1`
(`random_center_for_random_operator.tex`, lines 334–362) under standard Lean axioms:

- **Uniform random-center scaling limit**: Riemann-sum convergence of the normalized discrete
  random center `x* / n` under `mu2 (T n) (ρ n)` (and specifically on `(andersonHoppingMatrix n,
  andersonSiteLaw n)`) to `(volume : Measure unitInterval)` on `Set.Icc (0 : ℝ) 1`
  (`tendsto_riemannSum_unitInterval`, `tendsto_integral_scaledCenter_mu2`,
  `tendsto_integral_scaledCenter_anderson`).
- **End-to-end 1D Anderson instantiations**: specialization of Theorem 3, Remark 2, Corollary
  4(1)–(2) (including the Wegner estimate `≤ 4`), and Corollary 5 to `(andersonHoppingMatrix n,
  andersonSiteLaw n)` for every `n ≥ 1` (`[NeZero n]`), with nontrivial off-diagonal
  nearest-neighbor coupling `-1 / 10` for all `n ≥ 2`.

Source discrepancies: None.
-/

public section

open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_07035

open Filter MeasureTheory ProbabilityTheory Matrix

private lemma sum_fin_val {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ k : Fin n, f k.1) = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]; rfl

private lemma sum_intervalIntegral_div (n : ℕ) (hn : n ≠ 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    (∑ k : Fin n, ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g t) = ∫ t in (0 : ℝ)..1, g t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpart : ∀ m ≤ n,
      (∑ k ∈ Finset.range m, ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g t) =
        ∫ t in (0 : ℝ)..((m : ℝ) / n), g t := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hsub1 : Set.uIcc (0 : ℝ) ((m : ℝ) / n) ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by positivity)]
        exact Set.Icc_subset_Icc_right (div_le_one_of_le₀
          (by exact_mod_cast Nat.le_of_succ_le hm) hn_pos.le)
      have hsub2 : Set.uIcc ((m : ℝ) / n) (((m : ℝ) + 1) / n) ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by linarith) hn_pos.le)]
        exact Set.Icc_subset_Icc (by positivity)
          (div_le_one_of_le₀ (by exact_mod_cast hm) hn_pos.le)
      simpa [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals
        (hg.mono hsub1).intervalIntegrable (hg.mono hsub2).intervalIntegrable
  rw [sum_fin_val n (fun k ↦ ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g t),
    hpart n le_rfl, div_self hn_pos.ne']

/-- Riemann-sum convergence of the normalized discrete uniform average on `Fin n` to
`∫ t in (0 : ℝ)..1, g t` for every `g` continuous on `[0, 1]`. -/
theorem tendsto_riemannSum_unitInterval {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ x : Fin n, g ((x : ℝ) / n))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hinv_lt : (n : ℝ)⁻¹ < δ := by
    have hle : (N + 1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ((one_div (N + 1 : ℝ)) ▸ inv_anti₀ (by positivity) hle).trans_lt hN
  rw [Real.dist_eq, ← sum_intervalIntegral_div n hn0 hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n,
      ‖(n : ℝ)⁻¹ * g ((k : ℝ) / n) - ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g t‖ ≤
        (ε / 2) * (n : ℝ)⁻¹ := fun k ↦ by
    have hle_ep : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hconst : (n : ℝ)⁻¹ * g ((k : ℝ) / n) =
        ∫ _ in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g ((k : ℝ) / n) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; field_simp; ring
    have hsub : Set.uIcc ((k : ℝ) / n) (((k : ℝ) + 1) / n) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hle_ep]
      exact Set.Icc_subset_Icc (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt k.2) hn_pos.le)
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hg.mono hsub).intervalIntegrable]
    have hbound : ∀ t ∈ Set.uIoc ((k : ℝ) / n) (((k : ℝ) + 1) / n),
        ‖g ((k : ℝ) / n) - g t‖ ≤ ε / 2 := fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n) :=
        Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hle_ep] at ht)
      have hdist : dist ((k : ℝ) / n) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_icc.1), neg_sub]
        have : t - (k : ℝ) / n ≤ (n : ℝ)⁻¹ := by
          calc t - (k : ℝ) / n ≤ ((k : ℝ) + 1) / n - (k : ℝ) / n := sub_le_sub_right ht_icc.2 _
            _ = (n : ℝ)⁻¹ := by field_simp; ring
        exact this.trans_lt hinv_lt
      exact (huc _ (hsub Set.left_mem_uIcc) _ (hsub (Set.uIoc_subset_uIcc ht)) hdist).le
    have hlen : |(((k : ℝ) + 1) / n) - (k : ℝ) / n| = (n : ℝ)⁻¹ := by
      rw [show (((k : ℝ) + 1) / n) - (k : ℝ) / n = (n : ℝ)⁻¹ by field_simp; ring,
        abs_of_pos (inv_pos.mpr hn_pos)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by rw [hlen])
  calc |∑ k : Fin n, ((n : ℝ)⁻¹ * g ((k : ℝ) / n) -
        ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g t)|
      ≤ ∑ k : Fin n, ‖(n : ℝ)⁻¹ * g ((k : ℝ) / n) -
          ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), g t‖ := by
        simpa only [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (ε / 2) * (n : ℝ)⁻¹ := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ < ε := half_lt_self hε

private lemma integrable_and_integral_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    Integrable f (∑ i ∈ s, Measure.dirac i) ∧
      ∫ x, f x ∂(∑ i ∈ s, Measure.dirac i) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hd : Integrable f (Measure.dirac j) := integrable_dirac eNorm_lt_top
    rw [Finset.sum_insert hj]
    refine ⟨hd.add_measure ih.1, ?_⟩
    rw [integral_add_measure hd ih.1, integral_dirac, ih.2, Finset.sum_insert hj]

/-- Exact finite-`n` expectation of a function of the normalized random center `x* / n` under
`mu2 T ρ`. -/
theorem integral_scaledCenter_mu2 {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (ρ : Fin n → Measure ℝ) [∀ y, IsProbabilityMeasure (ρ y)] (g : ℝ → ℝ) :
    ∫ ω, g (((ω.2.2.2 : ℕ) : ℝ) / n) ∂mu2 T ρ = (n : ℝ)⁻¹ * ∑ x : Fin n, g ((x : ℝ) / n) := by
  let hproj : Omega (Fin n) → Fin n := fun ω ↦ ω.2.2.2
  let h : Fin n → ℝ := fun x ↦ g ((x : ℝ) / n)
  have hp_meas : Measurable hproj := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hh_sm : StronglyMeasurable h := (Measurable.of_discrete).stronglyMeasurable
  rw [show (fun ω : Omega (Fin n) ↦ g (((ω.2.2.2 : ℕ) : ℝ) / n)) = fun ω ↦ h (hproj ω) from rfl,
    ← integral_map hp_meas.aemeasurable hh_sm.aestronglyMeasurable, map_center_mu2 T ρ,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
    smul_eq_mul, (integrable_and_integral_finset_sum_dirac Finset.univ h).2]

/-- Scaling limit of the normalized random center `x* / n` under `mu2 (T n) (ρ n)` to
`(volume : Measure unitInterval)` on `[0, 1]`. -/
theorem tendsto_integral_scaledCenter_mu2
    (T : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (ρ : ∀ n : ℕ, Fin n → Measure ℝ)
    [∀ n y, IsProbabilityMeasure (ρ n y)] {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, g (((ω.2.2.2 : ℕ) : ℝ) / n) ∂mu2 (T n) (ρ n))
      atTop (𝓝 (∫ lam : Set.Icc (0 : ℝ) 1, g (lam : ℝ) ∂(volume : Measure unitInterval))) := by
  have hint_eq : ∫ lam : Set.Icc (0 : ℝ) 1, g (lam : ℝ) ∂(volume : Measure unitInterval) =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hint_eq]
  simpa only [integral_scaledCenter_mu2] using tendsto_riemannSum_unitInterval hg

/-- Scaling limit of the normalized random center `x* / n` in the `n`-site 1D Anderson model to
`(volume : Measure unitInterval)` on `[0, 1]`. -/
theorem tendsto_integral_scaledCenter_anderson {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, g (((ω.2.2.2 : ℕ) : ℝ) / n) ∂mu2 (andersonHoppingMatrix n) (andersonSiteLaw n))
      atTop (𝓝 (∫ lam : Set.Icc (0 : ℝ) 1, g (lam : ℝ) ∂(volume : Measure unitInterval))) :=
  tendsto_integral_scaledCenter_mu2 andersonHoppingMatrix andersonSiteLaw hg

/-- Random-center Radon–Nikodym theorem (`Theorem 3`) instantiated on the `n`-site 1D Anderson
model `(andersonHoppingMatrix n, andersonSiteLaw n)` for every `n ≥ 1` (`[NeZero n]`). -/
theorem rnDeriv_anderson_mu1_mu2 (n : ℕ) [NeZero n] :
    (mu1 (andersonHoppingMatrix n) (andersonSiteLaw n)).rnDeriv
        (mu2 (andersonHoppingMatrix n) (andersonSiteLaw n)) =ᵐ[
          mu2 (andersonHoppingMatrix n) (andersonSiteLaw n)]
      rnWeight (andersonSiteLaw n) :=
  rnDeriv_mu1_mu2 (isSymm_andersonHoppingMatrix n) (absolutelyContinuous_andersonSiteLaw n)
    (ae_spectrum_andersonRandomMatrix_subset_Icc n) ae_strictMono_andersonRandomMatrix

/-- Uniform density domination (`Remark 2`) instantiated on `(andersonHoppingMatrix n,
andersonSiteLaw n)` with explicit density bound `4`: `mu1 A ≤ 4 * mu2 A` for all `A`. -/
theorem mu1_anderson_apply_le (n : ℕ) [NeZero n] (A : Set (Omega (Fin n))) :
    mu1 (andersonHoppingMatrix n) (andersonSiteLaw n) A ≤
      4 * mu2 (andersonHoppingMatrix n) (andersonSiteLaw n) A :=
  (mu1_apply_le_supDensityNorm_mul_mu2 (isSymm_andersonHoppingMatrix n)
    (absolutelyContinuous_andersonSiteLaw n) (ae_spectrum_andersonRandomMatrix_subset_Icc n)
    ae_strictMono_andersonRandomMatrix A).trans
    (by gcongr; exact supDensityNorm_andersonSiteLaw_le n)

/-- Density-of-states Radon–Nikodym identity (`Corollary 4(1)`) instantiated on
`(andersonHoppingMatrix n, andersonSiteLaw n)`. -/
theorem rnDeriv_anderson_dosMeasure (n : ℕ) [NeZero n] :
    (dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n)).rnDeriv
        (volume : Measure unitInterval)
      =ᵐ[(volume : Measure unitInterval)]
        dosDensity (andersonHoppingMatrix n) (andersonSiteLaw n) :=
  rnDeriv_dosMeasure (isSymm_andersonHoppingMatrix n) (absolutelyContinuous_andersonSiteLaw n)
    (ae_spectrum_andersonRandomMatrix_subset_Icc n) ae_strictMono_andersonRandomMatrix

/-- Wegner estimate (`Corollary 4(1)`) instantiated on
`(andersonHoppingMatrix n, andersonSiteLaw n)` with explicit bound `‖dν / dλ‖_{L^∞} ≤ 4`. -/
theorem wegner_estimate_anderson (n : ℕ) [NeZero n] :
    eLpNorm ((dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n)).rnDeriv
        (volume : Measure unitInterval))
      ⊤ (volume : Measure unitInterval) ≤ 4 :=
  (wegner_estimate (isSymm_andersonHoppingMatrix n) (absolutelyContinuous_andersonSiteLaw n)
    (ae_spectrum_andersonRandomMatrix_subset_Icc n)
    ae_strictMono_andersonRandomMatrix).trans (supDensityNorm_andersonSiteLaw_le n)

/-- Conditional eigenvector law (`Corollary 4(2)`) instantiated on
`(andersonHoppingMatrix n, andersonSiteLaw n)` for arbitrary measurable `U ⊆ UnitSphere (Fin n)`. -/
theorem condKernel_anderson_eigenpairLaw_apply_ae (n : ℕ) [NeZero n]
    {U : Set (UnitSphere (Fin n))} (hU : MeasurableSet U) :
    ∀ᵐ lam ∂dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n),
      ((eigenpairLaw (andersonHoppingMatrix n) (andersonSiteLaw n)).condKernel lam) U =
        ((Fintype.card (Fin n) : ℝ≥0∞) *
          (dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n)).rnDeriv
            (volume : Measure unitInterval) lam)⁻¹ *
          ∑ x : Fin n, ∫⁻ w, (2 : ℝ≥0∞)⁻¹ *
            (U.indicator 1 (Matrix.resolventUnitVec
                (zeroedMatrix (andersonHoppingMatrix n) (extendPotential w 0) x) x lam.1) +
              U.indicator 1 (-Matrix.resolventUnitVec
                (zeroedMatrix (andersonHoppingMatrix n) (extendPotential w 0) x) x lam.1)) *
            (andersonSiteLaw n x).rnDeriv volume
              ((((lam : ℝ) • 1 -
                zeroedMatrix (andersonHoppingMatrix n) (extendPotential w 0) x)⁻¹ x x)⁻¹)
            ∂deletedLaw (andersonSiteLaw n) x :=
  condKernel_eigenpairLaw_apply_ae (isSymm_andersonHoppingMatrix n)
    (absolutelyContinuous_andersonSiteLaw n) (ae_spectrum_andersonRandomMatrix_subset_Icc n)
    ae_strictMono_andersonRandomMatrix hU

/-- Single-branch conditional eigenvector law (`Corollary 4(2)`) instantiated on
`(andersonHoppingMatrix n, andersonSiteLaw n)` for sign-invariant measurable sets `-U = U`. -/
theorem condKernel_anderson_eigenpairLaw_apply_ae_of_symm (n : ℕ) [NeZero n]
    {U : Set (UnitSphere (Fin n))} (hU : MeasurableSet U) (hU_symm : ∀ φ, -φ ∈ U ↔ φ ∈ U) :
    ∀ᵐ lam ∂dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n),
      ((eigenpairLaw (andersonHoppingMatrix n) (andersonSiteLaw n)).condKernel lam) U =
        ((Fintype.card (Fin n) : ℝ≥0∞) *
          (dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n)).rnDeriv
            (volume : Measure unitInterval) lam)⁻¹ *
          ∑ x : Fin n, ∫⁻ w,
            U.indicator 1 (Matrix.resolventUnitVec
              (zeroedMatrix (andersonHoppingMatrix n) (extendPotential w 0) x) x lam.1) *
            (andersonSiteLaw n x).rnDeriv volume
              ((((lam : ℝ) • 1 -
                zeroedMatrix (andersonHoppingMatrix n) (extendPotential w 0) x)⁻¹ x x)⁻¹)
            ∂deletedLaw (andersonSiteLaw n) x :=
  condKernel_eigenpairLaw_apply_ae_of_symm (isSymm_andersonHoppingMatrix n)
    (absolutelyContinuous_andersonSiteLaw n) (ae_spectrum_andersonRandomMatrix_subset_Icc n)
    ae_strictMono_andersonRandomMatrix hU hU_symm

/-- Resolvent-to-eigenvector localization bound (`Corollary 5`) instantiated on
`(andersonHoppingMatrix n, andersonSiteLaw n)` with explicit density bound `4`. -/
theorem eigenvector_delocalization_anderson_le (n : ℕ) [NeZero n] (η : Fin n → Fin n → ℝ) :
    ∀ᵐ lam ∂dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n),
      ((eigenpairLaw (andersonHoppingMatrix n) (andersonSiteLaw n)).condKernel lam)
          (locSet η)ᶜ ≤
        ((dosMeasure (andersonHoppingMatrix n) (andersonSiteLaw n)).rnDeriv
            (volume : Measure unitInterval) lam)⁻¹ *
          4 * resolventTailSup (andersonHoppingMatrix n) (andersonSiteLaw n) η lam.1 := by
  filter_upwards [eigenvector_delocalization_le (isSymm_andersonHoppingMatrix n)
    (absolutelyContinuous_andersonSiteLaw n) (ae_spectrum_andersonRandomMatrix_subset_Icc n)
    ae_strictMono_andersonRandomMatrix η] with lam hlam
  exact hlam.trans (by gcongr; exact supDensityNorm_andersonSiteLaw_le n)

end Papers.arxiv_2406_07035
