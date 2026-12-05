module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Anti-concentration applied to roots of randomized derivatives of polynomials",
   arXiv:2404.12472, https://arxiv.org/abs/2404.12472, DOI: https://doi.org/10.1214/24-ejp1180.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12472.ConvergenceHelpers
public import Papers.arxiv_2404_12472.UsualAntiConcentration

/-!
# Almost Sure Convergence for Usual Randomized Derivatives

This module formalizes all almost-sure convergence theorems and the iterated root-modulus lemma for
the usual randomized derivative model from Galligo--Najnudel--Vu
(*Anti-concentration applied to roots of randomized derivatives of polynomials*,
`arXiv:2404.12472`):

1. **First randomized derivative (`usual_firstDeriv_tendsto_ae`,
   `usual_firstDeriv_tendsto_ae_of_hasIntervalHolder_hasPolyTail`)**:
   if `μ_n` converges almost surely to a deterministic `ProbabilityMeasure ℂ` `μ`, then `ν_n`
   converges almost surely to `μ` (`thm:a.e.converg1stderivative`).
2. **Iterated randomized derivatives up to `m(n) = o(n / log n)`
   (`usual_iterated_tendsto_ae`, `usual_iterated_tendsto_ae_of_lintegral`,
   `usual_iterated_diff_tendsto_zero_ae_of_lintegral`)**:
   if `μ_{n, 0} → μ` a.s., `m(n) / (n / log n) → 0`, and
   `n^{-B} sup_{j < m(n)} E[min_k |Z_k^{(n,j)}|]` is uniformly bounded for some `B ≥ 0`, then
   `μ_{n, m(n)} → μ` a.s. (`thm:a.e.converg_n_logn_derivative_prop3`).
3. **Sufficient initial-maximum condition (`usual_iterated_min_expectation_bound_of_max`,
   `usual_iterated_min_lintegral_bound_of_max`, `usualIterRoots_max_norm_le_of_pos`)**:
   by weighted Gauss--Lucas (`Polynomial.norm_le_sup'_of_isRoot_weightedLogDeriv`),
   `max_k |Z_k^{(n,j)}| ≤ max_k |Z_k^{(n,0)}|` almost surely, so polynomial growth of
   `E[max_k |Z_k^{(n,0)}|]` implies the hypothesis of Theorem 2 (`lem:prop4`).
4. **I.i.d. polynomial-tail initial roots (`usual_iterated_iid_tendsto_ae`)**:
   if `μ` has polynomially decaying tail (`HasPolyTail (μ : Measure ℂ) c`) and the initial roots
   `(Z_k^{(n,0)})_{k}` are i.i.d. with law `μ`, then `μ_{n, m(n)} → μ` a.s. for any
   `m(n) = o(n / log n)` (`thm:a.e.converg_n_logn_derivative_prop5`).

## Main declarations

* `Papers.arxiv_2404_12472.usual_firstDeriv_tendsto_ae_of_hasIntervalHolder_hasPolyTail`
* `Papers.arxiv_2404_12472.usual_firstDeriv_tendsto_ae`
* `Papers.arxiv_2404_12472.usual_iterated_tendsto_ae_of_lintegral`
* `Papers.arxiv_2404_12472.usual_iterated_tendsto_ae`
* `Papers.arxiv_2404_12472.usualIterRoots_max_norm_le_of_pos`
* `Papers.arxiv_2404_12472.usual_iterated_min_lintegral_bound_of_max`
* `Papers.arxiv_2404_12472.usual_iterated_min_expectation_bound_of_max`
* `Papers.arxiv_2404_12472.usual_iterated_iid_tendsto_ae`

## Source correspondence

Corresponds to Sections 1–2 of
`anti-concentration_randomized_derivative_4.tex`:
* `thm:a.e.converg1stderivative` (lines 78–81, proof lines 456–485):
  `usual_firstDeriv_tendsto_ae`, `usual_firstDeriv_tendsto_ae_of_hasIntervalHolder_hasPolyTail`.
* `thm:a.e.converg_n_logn_derivative_prop3` (lines 91–99, proof lines 486–556):
  `usual_iterated_tendsto_ae`, `usual_iterated_tendsto_ae_of_lintegral`.
* `lem:prop4` (lines 103–110, proof lines 558–586):
  `usual_iterated_min_expectation_bound_of_max`, `usual_iterated_min_lintegral_bound_of_max`.
* `thm:a.e.converg_n_logn_derivative_prop5` (lines 112–120, proof lines 588–611):
  `usual_iterated_iid_tendsto_ae`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Polynomial

namespace Papers.arxiv_2404_12472

/-! ### 1. First Randomized Derivative (`thm:a.e.converg1stderivative`) -/

section FirstDerivativeConvergence

/-- **First-order usual randomized derivative a.s. convergence under general Hölder/poly-tail
weights**: if `μ_n → μ` almost surely, then `ν_n → μ` almost surely. -/
theorem usual_firstDeriv_tendsto_ae_of_hasIntervalHolder_hasPolyTail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α c : ℝ}
    (hρ_nn : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ_h : HasIntervalHolder ρ α) (hρ_t : HasPolyTail ρ c)
    (Z : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z n k))
    (γ : (n : ℕ) → Fin n → Ω → ℝ) (hγ_meas : ∀ n k, Measurable (γ n k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z n k ω) (fun ω k ↦ γ n k ω) P)
    (hγ_ind : ∀ n, 2 ≤ n → iIndepFun (γ n) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ k, HasLaw (γ n k) ρ P)
    (μ : ProbabilityMeasure ℂ)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z (n + 1) k ω))
      atTop (𝓝 μ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      usualDerivMeasure (by omega : 2 ≤ n + 2) (fun k ↦ Z (n + 2) k ω)
        (fun k ↦ γ (n + 2) k ω)) atTop (𝓝 μ) := by
  obtain ⟨Φ, hΦ_smooth, hΦ_equiv⟩ :=
    MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure
  have hmin : ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      (Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n + 2) ↦ ‖Z (n + 2) k ω‖) ≤ M := by
    filter_upwards [hconv] with ω hω
    obtain ⟨M, _, hM⟩ :=
      exists_min_norm_le_of_tendsto_usualBaseMeasure (Z := fun n k ↦ Z n k ω) hω
    refine ⟨Nat.ceil M, ?_⟩
    filter_upwards [hM] with n hn
    exact hn.trans (Nat.le_ceil M)
  have hdiff_ae (q : ℕ) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        |∫ z, Φ q z ∂(usualDerivMeasure (by omega : 2 ≤ n + 2)
            (fun k ↦ Z (n + 2) k ω) (fun k ↦ γ (n + 2) k ω) : Measure ℂ) -
          ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z (n + 2) k ω) : Measure ℂ)|)
        atTop (𝓝 0) := by
    refine tendsto_zero_ae_of_bounded_minNorm (fun _ _ ↦ abs_nonneg _) hmin fun M ↦ ?_
    obtain ⟨C, K, hC, hK, hdet⟩ := usual_antiConcentration_deterministic hρ_nn hρ_h hρ_t
      (by norm_num : (0 : ℝ) < 2) ((hΦ_smooth q).of_le (by simp)) (Φ q).hasCompactSupport
    refine ⟨K, hK, ?_⟩
    have hterm (n : ℕ) :
        P {ω | (Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n + 2) ↦ ‖Z (n + 2) k ω‖) ≤
            (M : ℝ) ∧
          K * Real.log (n + 2 : ℕ) / (n + 2 : ℕ) ≤
            |∫ z, Φ q z ∂(usualDerivMeasure (by omega : 2 ≤ n + 2)
                (fun k ↦ Z (n + 2) k ω) (fun k ↦ γ (n + 2) k ω) : Measure ℂ) -
              ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z (n + 2) k ω) : Measure ℂ)|} ≤
          ENNReal.ofReal (C * (1 + M) * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      let Z' : Ω → Fin (n + 2) → ℂ := fun ω k ↦ Z (n + 2) k ω
      let γ' : Ω → Fin (n + 2) → ℝ := fun ω k ↦ γ (n + 2) k ω
      have hZ' : Measurable Z' := measurable_pi_iff.mpr (hZ_meas (n + 2))
      have hγ' : Measurable γ' := measurable_pi_iff.mpr (hγ_meas (n + 2))
      let B : Set ((Fin (n + 2) → ℂ) × (Fin (n + 2) → ℝ)) := {p |
        (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖p.1 k‖) ≤ (M : ℝ) ∧
        K * Real.log (n + 2 : ℕ) / (n + 2 : ℕ) ≤
          |∫ z, Φ q z ∂(usualDerivMeasure (by omega : 2 ≤ n + 2) p.1 p.2 : Measure ℂ) -
            ∫ z, Φ q z ∂(usualBaseMeasure p.1 : Measure ℂ)|}
      have hB_meas : MeasurableSet B := by
        have hm1 : Measurable fun p : (Fin (n + 2) → ℂ) × (Fin (n + 2) → ℝ) ↦
            Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖p.1 k‖ :=
          (Continuous.finset_inf'_apply Finset.univ_nonempty fun k _ ↦
            ((continuous_apply k).comp continuous_fst).norm).measurable
        have hg₁ : Measurable fun p : (Fin (n + 2) → ℂ) × (Fin (n + 2) → ℝ) ↦
            ∫ z, Φ q z ∂(usualDerivMeasure (by omega : 2 ≤ n + 2) p.1 p.2 : Measure ℂ) :=
          measurable_integral_usualDerivMeasure (by omega) (Φ q).continuous.measurable
        have hg₂ : Measurable fun p : (Fin (n + 2) → ℂ) × (Fin (n + 2) → ℝ) ↦
            ∫ z, Φ q z ∂(usualBaseMeasure p.1 : Measure ℂ) :=
          (measurable_integral_usualBaseMeasure (Φ q).continuous.measurable).comp measurable_fst
        exact (measurableSet_le hm1 measurable_const).inter
          (measurableSet_le measurable_const (hg₁.sub hg₂).norm)
      have hlaw_γ : HasLaw γ' (Measure.pi fun _ : Fin (n + 2) ↦ ρ) P :=
        (hγ_ind (n + 2) (by omega)).hasLaw_pi (hγ_law (n + 2) (by omega))
      have hprod_eq : P.map (fun ω ↦ (Z' ω, γ' ω)) =
          (P.map Z').prod (Measure.pi fun _ : Fin (n + 2) ↦ ρ) := by
        rw [(h_indep (n + 2) (by omega)).map_prod_eq_prod_map_map hZ'.aemeasurable hγ'.aemeasurable,
          hlaw_γ.map_eq]
      have _ : IsProbabilityMeasure (P.map Z') :=
        (Measure.isProbabilityMeasure_map_iff hZ'.aemeasurable).2 inferInstance
      have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 2) ↦ ρ) := inferInstance
      have hpre : {ω | (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z' ω k‖) ≤ (M : ℝ) ∧
            K * Real.log (n + 2 : ℕ) / (n + 2 : ℕ) ≤
              |∫ z, Φ q z ∂(usualDerivMeasure (by omega : 2 ≤ n + 2) (Z' ω) (γ' ω) : Measure ℂ) -
                ∫ z, Φ q z ∂(usualBaseMeasure (Z' ω) : Measure ℂ)|} =
          (fun ω ↦ (Z' ω, γ' ω)) ⁻¹' B := rfl
      rw [hpre, ← Measure.map_apply (hZ'.prodMk hγ') hB_meas, hprod_eq, Measure.prod_apply hB_meas]
      have hslice : ∀ z : Fin (n + 2) → ℂ, (Measure.pi fun _ : Fin (n + 2) ↦ ρ) (Prod.mk z ⁻¹' B) ≤
          ENNReal.ofReal (C * (1 + M) * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
        intro z
        by_cases hz : (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖) ≤ (M : ℝ)
        · have hsub : Prod.mk z ⁻¹' B ⊆ {γ : Fin (n + 2) → ℝ |
              K * Real.log (n + 2 : ℕ) / (n + 2 : ℕ) ≤
                |∫ z_1, Φ q z_1 ∂(usualDerivMeasure (by omega : 2 ≤ n + 2) z γ : Measure ℂ) -
                  ∫ z_1, Φ q z_1 ∂(usualBaseMeasure z : Measure ℂ)|} :=
            fun γ hγ ↦ hγ.2
          have hdet_bd := hdet (n + 2) (by omega) z
          have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖ :=
            Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
          have henn : (Measure.pi fun _ : Fin (n + 2) ↦ ρ) (Prod.mk z ⁻¹' B) ≤
              ENNReal.ofReal (C * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) *
                (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖)) :=
            (measure_mono hsub).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
              (by positivity)).mpr hdet_bd)
          refine henn.trans (ENNReal.ofReal_le_ofReal ?_)
          have hmul : C * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) *
              (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖) ≤
              C * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) * (1 + M) := by
            gcongr
          linarith [show C * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) * (1 + M) =
            C * (1 + M) * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) by ring]
        · have hempty : Prod.mk z ⁻¹' B = ∅ := by
            ext γ
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_empty_iff_false, iff_false]
            intro h
            exact hz h.1
          rw [hempty, measure_empty]
          exact bot_le
      calc ∫⁻ z, (Measure.pi fun _ : Fin (n + 2) ↦ ρ) (Prod.mk z ⁻¹' B) ∂(P.map Z')
          ≤ ∫⁻ _z, ENNReal.ofReal (C * (1 + M) * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) ∂(P.map Z') :=
            lintegral_mono hslice
        _ = ENNReal.ofReal (C * (1 + M) * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by simp
    have htsum := tsum_ennreal_ofReal_rpow_neg_two_ne_top (C := C * (1 + M)) (by positivity)
    exact ne_top_of_le_ne_top htsum (tsum_le_tsum hterm)
  filter_upwards [hconv, ae_all_iff.mpr hdiff_ae] with ω hω_conv hω_diff
  rw [hΦ_equiv]
  intro q
  have hconv2 : Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z (n + 2) k ω)) atTop (𝓝 μ) :=
    hω_conv.comp (tendsto_add_atTop_nat 1)
  have hq_base := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv2)
    (Φ q).toBoundedContinuousFunction
  have hq_diff0 : Tendsto (fun n : ℕ ↦
      ∫ z, Φ q z ∂(usualDerivMeasure (by omega : 2 ≤ n + 2)
          (fun k ↦ Z (n + 2) k ω) (fun k ↦ γ (n + 2) k ω) : Measure ℂ) -
        ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z (n + 2) k ω) : Measure ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hω_diff q)
  simpa using hq_base.add hq_diff0

/-- **First-order usual randomized derivative a.s. convergence for `Gamma(β / 2, 1)` weights**:
for `β > 0`, measurable `Z` and `γ` with `Z n` independent of `γ n` and `γ n` i.i.d.
`Gamma(β / 2, 1)` for each `n ≥ 2`, if `μ_n` converges almost surely to `μ`, then `ν_n` converges
almost surely to `μ`. -/
theorem usual_firstDeriv_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 < β)
    (Z : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z n k))
    (γ : (n : ℕ) → Fin n → Ω → ℝ) (hγ_meas : ∀ n k, Measurable (γ n k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z n k ω) (fun ω k ↦ γ n k ω) P)
    (hγ_ind : ∀ n, 2 ≤ n → iIndepFun (γ n) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ k, HasLaw (γ n k) (gammaMeasure (β / 2) 1) P)
    (μ : ProbabilityMeasure ℂ)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z (n + 1) k ω))
      atTop (𝓝 μ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      usualDerivMeasure (by omega : 2 ≤ n + 2) (fun k ↦ Z (n + 2) k ω)
        (fun k ↦ γ (n + 2) k ω)) atTop (𝓝 μ) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hβ2 one_pos
  exact usual_firstDeriv_tendsto_ae_of_hasIntervalHolder_hasPolyTail
    ((TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1).mono fun _ hx ↦ hx.le)
    (hasIntervalHolder_gammaMeasure hβ2 one_pos)
    (hasPolyTail_gammaMeasure hβ2 one_pos one_pos)
    Z hZ_meas γ hγ_meas h_indep hγ_ind hγ_law μ hconv

end FirstDerivativeConvergence

/-! ### 2. Iterated Usual Randomized Derivatives (`thm:a.e.converg_n_logn_derivative_prop3`) -/

section IteratedUsualConvergence

private lemma usualIterRoots_indepFun_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ}
    (Z₀ : Fin n → Ω → ℂ) (hZ_meas : ∀ k, Measurable (Z₀ k))
    (γ : (j : ℕ) → Fin (n - j) → Ω → ℝ) (hγ_meas : ∀ (j : Fin m) k, Measurable (γ j.1 k))
    (h_indep : IndepFun (fun ω k ↦ Z₀ k ω)
      (fun ω (jk : Σ j : Fin m, Fin (n - j.1)) ↦ γ jk.1.1 jk.2 ω) P)
    (hγ_ind : iIndepFun (fun (jk : Σ j : Fin m, Fin (n - j.1)) ω ↦ γ jk.1.1 jk.2 ω) P)
    (j : Fin m) :
    Measurable (fun ω k ↦ usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k) ∧
      IndepFun (fun ω k ↦ usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k)
        (fun ω k ↦ γ j.1 k ω) P ∧
      iIndepFun (fun k : Fin (n - j.1) ↦ γ j.1 k) P := by
  let ι := Σ j' : Fin m, Fin (n - j'.1)
  let S : Set ι := {jk : ι | jk.1.1 < j.1}
  let T : Set ι := {jk : ι | jk.1.1 = j.1}
  have hST : Disjoint S T := Set.disjoint_left.2 fun jk hS hT ↦ by
    simp only [S, T, Set.mem_ofPred_eq] at hS hT
    omega
  have hγ_all_meas : ∀ jk : ι, Measurable (fun ω ↦ γ jk.1.1 jk.2 ω) :=
    fun jk ↦ hγ_meas jk.1 jk.2
  have hZ_all_meas : Measurable (fun ω k ↦ Z₀ k ω) := measurable_pi_iff.mpr hZ_meas
  have hprod_ind := iIndepFun_indepFun_prod_set hZ_all_meas hγ_all_meas h_indep hγ_ind hST
  let prefixExtract :
      ((Fin n → ℂ) × (∀ jk : S, ℝ)) → ((Fin n → ℂ) × (∀ i : Fin j.1, Fin (n - i.1) → ℝ)) :=
    fun p ↦ (p.1, fun i k ↦ p.2 ⟨⟨⟨i.1, i.2.trans j.2⟩, k⟩, i.2⟩)
  have hpre_meas : Measurable prefixExtract := by
    refine Measurable.prodMk measurable_fst ?_
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦ ?_
    exact (measurable_pi_apply (⟨⟨⟨i.1, i.2.trans j.2⟩, k⟩, i.2⟩ : S)).comp measurable_snd
  let curMap : (∀ jk : T, ℝ) → Fin (n - j.1) → ℝ :=
    fun w k ↦ w ⟨⟨j, k⟩, rfl⟩
  have hcur_meas : Measurable curMap :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (⟨⟨j, k⟩, rfl⟩ : T)
  have hroot_eq :
      (fun ω ↦ fun k ↦ usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k) =
        (usualIterRootsPrefix j.1 ∘ prefixExtract) ∘
          (fun ω ↦ (fun k ↦ Z₀ k ω, fun jk : S ↦ γ jk.1.1.1 jk.1.2 ω)) := by
    funext ω
    simp only [Function.comp_apply, prefixExtract]
    exact usualIterRoots_eq_prefix (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1
  have hcur_eq : (fun ω k ↦ γ j.1 k ω) =
      curMap ∘ (fun ω (jk : T) ↦ γ jk.1.1.1 jk.1.2 ω) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hroot_eq]
    refine ((measurable_usualIterRootsPrefix j.1).comp hpre_meas).comp ?_
    exact hZ_all_meas.prodMk (measurable_pi_iff.2 fun jk ↦ hγ_all_meas jk.1)
  · rw [hroot_eq, hcur_eq]
    exact hprod_ind.comp ((measurable_usualIterRootsPrefix j.1).comp hpre_meas) hcur_meas
  · exact hγ_ind.precomp (g := fun k : Fin (n - j.1) ↦ (⟨j, k⟩ : ι))
      fun k₁ k₂ h ↦ by simpa using h

private lemma finset_sum_abs_sub_telescoping {m : ℕ} (F : ℕ → ℝ) :
    |F m - F 0| ≤ ∑ j : Fin m, |F (j.1 + 1) - F j.1| := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have htri : |F (k + 1) - F 0| ≤ |F k - F 0| + |F (k + 1) - F k| := by
      have hsplit : F (k + 1) - F 0 = (F k - F 0) + (F (k + 1) - F k) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    exact htri.trans (add_le_add ih le_rfl)

private lemma usual_iterated_badEvent_subset_iUnion
    {Ω : Type*} {m : ℕ → ℕ} {N : ℕ} (hm_lt : m N < N) (hm_pos : 0 < m N)
    {ε K : ℝ} (hK : 0 < K) (hrate_step : K * Real.log N / ((N : ℝ) - m N) ≤ ε / (m N : ℝ))
    (Z₀ : Fin N → Ω → ℂ) (γ : (j : ℕ) → Fin (N - j) → Ω → ℝ) (φ : ℂ → ℝ) :
    {ω | ε ≤ |∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ k ω)
          (fun j k ↦ γ j k ω) (m N) hm_lt : Measure ℂ) -
        ∫ z, φ z ∂(let _ : NeZero N := ⟨by omega⟩
          usualBaseMeasure (fun k ↦ Z₀ k ω) : Measure ℂ)|} ⊆
      ⋃ j : Fin (m N),
        {ω | K * Real.log (N - j.1 : ℕ) / (N - j.1 : ℕ) ≤
          |∫ z, φ z ∂(usualDerivMeasure (by have := j.isLt; omega : 2 ≤ N - j.1)
                (fun k ↦ usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k)
                (fun k ↦ γ j.1 k ω) : Measure ℂ) -
            ∫ z, φ z ∂(let _ : NeZero (N - j.1) := ⟨by have := j.isLt; omega⟩
              usualBaseMeasure (fun k ↦
                usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k) :
              Measure ℂ)|} := by
  let _ : NeZero N := ⟨by omega⟩
  have hNm_pos : (0 : ℝ) < (N : ℝ) - m N := by
    have : (m N : ℝ) < N := by exact_mod_cast hm_lt
    linarith
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  let F : ℕ → ℝ := fun j ↦
    if hj : j < N then
      ∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ k ω)
        (fun j' k' ↦ γ j' k' ω) j hj : Measure ℂ)
    else 0
  have hF0 : F 0 = ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z₀ k ω) : Measure ℂ) := by
    simp [F, show 0 < N by omega, usualIterMeasure_zero]
  have hFm : F (m N) = ∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ k ω)
      (fun j' k' ↦ γ j' k' ω) (m N) hm_lt : Measure ℂ) := by
    simp [F, hm_lt]
  have htele := finset_sum_abs_sub_telescoping (m := m N) F
  rw [hFm, hF0] at htele
  have hsum_ge : ε ≤ ∑ j : Fin (m N), |F (j.1 + 1) - F j.1| := hω.trans htele
  have hex_j : ∃ j : Fin (m N), ε / (m N : ℝ) ≤ |F (j.1 + 1) - F j.1| := by
    by_contra hno
    push Not at hno
    have hlt : ∑ j : Fin (m N), |F (j.1 + 1) - F j.1| < ∑ _j : Fin (m N), (ε / (m N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ hno j
    have hsum_eq : ∑ _j : Fin (m N), (ε / (m N : ℝ)) = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (m N : ℝ) ≠ 0 := by positivity
      field_simp [this]
    linarith
  obtain ⟨j, hj_bd⟩ := hex_j
  refine ⟨j, ?_⟩
  let _ : NeZero (N - j.1) := ⟨by have := j.isLt; omega⟩
  have hj1 : j.1 + 1 < N := by omega
  have hj0 : j.1 < N := by omega
  have hF_succ : F (j.1 + 1) =
      ∫ z, φ z ∂(usualDerivMeasure (by omega : 2 ≤ N - j.1)
        (fun k ↦ usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k)
        (fun k ↦ γ j.1 k ω) : Measure ℂ) := by
    simp only [F, hj1, ↓reduceDIte]; rfl
  have hF_cur : F j.1 =
      ∫ z, φ z ∂(usualBaseMeasure (fun k ↦
        usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k) : Measure ℂ) := by
    simp only [F, hj0, ↓reduceDIte]; rfl
  rw [hF_succ, hF_cur] at hj_bd
  have hstep_le : K * Real.log (N - j.1 : ℕ) / (N - j.1 : ℕ) ≤
      K * Real.log N / ((N : ℝ) - m N) := by
    have hNj_pos : (0 : ℝ) < (N - j.1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hNj_le : (N - j.1 : ℕ) ≤ N := by omega
    have hlog_le : Real.log (N - j.1 : ℕ) ≤ Real.log N :=
      Real.log_le_log hNj_pos (by exact_mod_cast hNj_le)
    have hden_ge : (N : ℝ) - m N ≤ (N - j.1 : ℕ) := by
      rw [Nat.cast_sub (by omega)]
      have : (j.1 : ℝ) ≤ m N := by exact_mod_cast j.isLt.le
      linarith
    have hnum_le : K * Real.log (N - j.1 : ℕ) ≤ K * Real.log N :=
      mul_le_mul_of_nonneg_left hlog_le hK.le
    have hnum_nn : 0 ≤ K * Real.log (N - j.1 : ℕ) := by
      have : (1 : ℝ) ≤ (N - j.1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N - j.1)
      exact mul_nonneg hK.le (Real.log_nonneg this)
    exact div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hNm_pos hden_ge |>.trans'
      (div_le_div_of_nonneg_right hnum_le hNj_pos.le)
  exact (hstep_le.trans hrate_step).trans hj_bd

private lemma usual_iterated_step_j_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure ℝ} {N mN : ℕ} (hmN : mN < N)
    {B C C_M K : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hC_M : 0 ≤ C_M)
    (hnine_N : (9 / 10 : ℝ) * N ≤ N - mN)
    (Z₀ : Fin N → Ω → ℂ) (hZ_meas : ∀ k, Measurable (Z₀ k))
    (γ : (j : ℕ) → Fin (N - j) → Ω → ℝ) (hγ_meas : ∀ (j : Fin mN) k, Measurable (γ j.1 k))
    (h_indep : IndepFun (fun ω k ↦ Z₀ k ω)
      (fun ω (jk : Σ j : Fin mN, Fin (N - j.1)) ↦ γ jk.1.1 jk.2 ω) P)
    (hγ_ind : iIndepFun (fun (jk : Σ j : Fin mN, Fin (N - j.1)) ω ↦ γ jk.1.1 jk.2 ω) P)
    (hγ_law : ∀ (j : Fin mN) k, HasLaw (γ j.1 k) ρ P)
    (hmom : ∀ j : Fin mN,
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := hmN; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (N - j.1) ↦
            ‖usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (C_M * (N : ℝ) ^ B))
    (φ : ℂ → ℝ)
    (hanti : ∀ (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → Ω → ℂ) (γ' : Fin n → Ω → ℝ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (∀ k, Measurable (Z k)) → (∀ k, Measurable (γ' k)) →
      IndepFun (fun ω k ↦ Z k ω) (fun ω k ↦ γ' k ω) P →
      iIndepFun γ' P → (∀ k, HasLaw (γ' k) ρ P) →
      P {ω | K * Real.log n / n ≤
          |∫ z, φ z ∂(usualDerivMeasure hn (fun k ↦ Z k ω) (fun k ↦ γ' k ω) : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(B + 3))) *
          (1 + ∫⁻ ω, ENNReal.ofReal
            (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P))
    (j : Fin mN) :
    P {ω | K * Real.log (N - j.1 : ℕ) / (N - j.1 : ℕ) ≤
        |∫ z, φ z ∂(usualDerivMeasure (by have := j.isLt; omega : 2 ≤ N - j.1)
              (fun k ↦ usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k)
              (fun k ↦ γ j.1 k ω) : Measure ℂ) -
          ∫ z, φ z ∂(let _ : NeZero (N - j.1) := ⟨by have := j.isLt; omega⟩
            usualBaseMeasure (fun k ↦
              usualIterRoots (fun k ↦ Z₀ k ω) (fun j' k' ↦ γ j' k' ω) j.1 k) :
            Measure ℂ)|} ≤
      ENNReal.ofReal (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3)) * (1 + C_M * (N : ℝ) ^ B)) := by
  obtain ⟨hroot_meas, hstep_ind, hstep_γ_ind⟩ :=
    usualIterRoots_indepFun_step Z₀ hZ_meas γ hγ_meas h_indep hγ_ind j
  have hanti_j := hanti (N - j.1) (by have := j.isLt; omega)
    (fun k ω ↦ usualIterRoots (fun k' ↦ Z₀ k' ω) (fun j' k' ↦ γ j' k' ω) j.1 k)
    (fun k ω ↦ γ j.1 k ω) (fun k ↦ (measurable_pi_apply k).comp hroot_meas)
    (hγ_meas j) hstep_ind hstep_γ_ind (hγ_law j)
  have hmom_j := hmom j
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by have := j.isLt; omega : 1 ≤ N)
  have h1_le_NB : (1 : ℝ) ≤ (N : ℝ) ^ B := Real.one_le_rpow hN_ge1 hB
  have hrhs_le : ENNReal.ofReal (C * (N - j.1 : ℕ) ^ (-(B + 3))) *
        (1 + ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := j.isLt; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (N - j.1) ↦
            ‖usualIterRoots (fun k' ↦ Z₀ k' ω) (fun j' k' ↦ γ j' k' ω) j.1 k‖) ∂P) ≤
      ENNReal.ofReal (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3)) * (1 + C_M * (N : ℝ) ^ B)) := by
    have hpow_le : (N - j.1 : ℕ) ^ (-(B + 3)) ≤ ((9 / 10 : ℝ) * N) ^ (-(B + 3)) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      calc (9 / 10 : ℝ) * N ≤ N - mN := hnine_N
        _ ≤ (N - j.1 : ℕ) := by
            rw [Nat.cast_sub (by omega)]
            have : (j.1 : ℝ) ≤ mN := by exact_mod_cast j.isLt.le
            linarith
    have hfirst : ENNReal.ofReal (C * (N - j.1 : ℕ) ^ (-(B + 3))) ≤
        ENNReal.ofReal (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le hC.le)
    have hsecond : 1 + ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := j.isLt; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (N - j.1) ↦
            ‖usualIterRoots (fun k' ↦ Z₀ k' ω) (fun j' k' ↦ γ j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (1 + C_M * (N : ℝ) ^ B) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_add zero_le_one (by positivity)]
      exact add_le_add le_rfl hmom_j
    refine (mul_le_mul' hfirst hsecond).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  exact hanti_j.trans hrhs_le

private lemma usual_iterated_term_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure ℝ} (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    {B C C_M K ε : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hC_M : 0 ≤ C_M) (hK : 0 < K) (hε : 0 < ε)
    {N₀ : ℕ}
    (hN₀ : ∀ n, N₀ ≤ n → 2 ≤ n ∧ (9 / 10 : ℝ) ≤ 1 - (m n : ℝ) / n ∧
      K * ((m n : ℝ) * Real.log n / ((n : ℝ) - m n)) ≤ ε)
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_meas : ∀ n (j : Fin (m n)) k, Measurable (γ n j.1 k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z₀ n k ω)
      (fun ω (jk : Σ j : Fin (m n), Fin (n - j.1)) ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Σ j : Fin (m n), Fin (n - j.1)) ω ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (m n)) k, HasLaw (γ n j.1 k) ρ P)
    (hmom : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (n - j.1) ↦
            ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (C_M * (n : ℝ) ^ B))
    (φ : ℂ → ℝ)
    (hanti : ∀ (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → Ω → ℂ) (γ' : Fin n → Ω → ℝ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (∀ k, Measurable (Z k)) → (∀ k, Measurable (γ' k)) →
      IndepFun (fun ω k ↦ Z k ω) (fun ω k ↦ γ' k ω) P →
      iIndepFun γ' P → (∀ k, HasLaw (γ' k) ρ P) →
      P {ω | K * Real.log n / n ≤
          |∫ z, φ z ∂(usualDerivMeasure hn (fun k ↦ Z k ω) (fun k ↦ γ' k ω) : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(B + 3))) *
          (1 + ∫⁻ ω, ENNReal.ofReal
            (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P))
    (n : ℕ) :
    P {ω | ε ≤ |∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω)
          (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω) : Measure ℂ)|} ≤
      ENNReal.ofReal
        ((C * (9 / 10 : ℝ) ^ (-(B + 3)) * (1 + C_M) + (N₀ : ℝ) ^ 2) *
          ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
  let C_step : ℝ := C * (9 / 10 : ℝ) ^ (-(B + 3)) * (1 + C_M)
  have hC_step_nn : 0 ≤ C_step := by positivity
  let N : ℕ := n + 2
  by_cases hN_lt : N < N₀
  · have h1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ 2 * (N : ℝ) ^ (-2 : ℝ) := by
      have hN0_pos : (0 : ℝ) < N := by positivity
      have hN_le : (N : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := by
        have h : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_lt.le
        nlinarith
      rw [Real.rpow_neg hN0_pos.le, Real.rpow_two, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hN_le
    refine (measure_mono (Set.subset_univ _)).trans (by
      rw [measure_univ, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hadd : (N₀ : ℝ) ^ 2 * (N : ℝ) ^ (-2 : ℝ) ≤
          (C_step + (N₀ : ℝ) ^ 2) * (N : ℝ) ^ (-2 : ℝ) := by
        gcongr; linarith
      exact h1.trans hadd)
  push Not at hN_lt
  obtain ⟨_, hnine, hrate⟩ := hN₀ N hN_lt
  by_cases hm0 : m N = 0
  · have hempty : {ω | ε ≤ |∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ N k ω)
          (fun j k ↦ γ N j k ω) (m N) (hm_lt N (by omega)) : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z₀ N k ω) : Measure ℂ)|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : usualIterMeasure (fun k ↦ Z₀ N k ω) (fun j k ↦ γ N j k ω)
          (m N) (hm_lt N (by omega)) =
          usualBaseMeasure (fun k ↦ Z₀ N k ω) := by
        simp only [hm0]; rfl
      rw [hzero, sub_self, abs_zero]
      exact hε
    rw [hempty, measure_empty]; exact bot_le
  have hm_pos : 0 < m N := Nat.pos_of_ne_zero hm0
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_lt_m : m N < N := hm_lt N (by omega)
  have hnine_N : (9 / 10 : ℝ) * N ≤ N - m N := by
    have hmul := mul_le_mul_of_nonneg_right hnine hN_pos.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hN_pos.ne'] at hmul
  have hrate_step : K * Real.log N / ((N : ℝ) - m N) ≤ ε / (m N : ℝ) := by
    have hm_posR : (0 : ℝ) < m N := Nat.cast_pos.mpr hm_pos
    rw [le_div_iff₀ hm_posR]
    calc K * Real.log N / ((N : ℝ) - m N) * (m N : ℝ)
        = K * ((m N : ℝ) * Real.log N / ((N : ℝ) - m N)) := by ring
      _ ≤ ε := hrate
  have hsub_union := usual_iterated_badEvent_subset_iUnion hN_lt_m hm_pos hK hrate_step
    (Z₀ N) (γ N) φ
  refine (measure_mono hsub_union).trans ((measure_iUnion_le _).trans ?_)
  have hterm_j (j : Fin (m N)) :=
    usual_iterated_step_j_bound hN_lt_m hB hC hC_M hnine_N
      (Z₀ N) (hZ_meas N) (γ N) (hγ_meas N) (h_indep N (by omega)) (hγ_ind N (by omega))
      (hγ_law N (by omega)) (hmom N (by omega)) φ
      (fun n hn Z γ' hZm hγm hind hγi hγl ↦ hanti n hn Z γ' hZm hγm hind hγi hγl) j
  calc ∑' j : Fin (m N), _ = ∑ j : Fin (m N), _ := tsum_fintype _
    _ ≤ ∑ _j : Fin (m N),
          ENNReal.ofReal (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3)) * (1 + C_M * (N : ℝ) ^ B)) :=
        Finset.sum_le_sum fun j _ ↦ hterm_j j
    _ = ENNReal.ofReal ((m N : ℝ) *
          (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3)) * (1 + C_M * (N : ℝ) ^ B))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast (m N), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((C_step + (N₀ : ℝ) ^ 2) * (N : ℝ) ^ (-2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm_le_N : (m N : ℝ) ≤ N := by exact_mod_cast hN_lt_m.le
        have h1_le_NB : 1 ≤ (N : ℝ) ^ B := Real.one_le_rpow hN_ge1 hB
        have h1C : 1 + C_M * (N : ℝ) ^ B ≤ (1 + C_M) * (N : ℝ) ^ B := by nlinarith
        have hsplit : ((9 / 10 : ℝ) * N) ^ (-(B + 3)) =
            (9 / 10 : ℝ) ^ (-(B + 3)) * (N : ℝ) ^ (-(B + 3)) :=
          Real.mul_rpow (by norm_num) hN_pos.le
        have hpow : (N : ℝ) * (N : ℝ) ^ (-(B + 3)) * (N : ℝ) ^ B = (N : ℝ) ^ (-2 : ℝ) := by
          calc (N : ℝ) * (N : ℝ) ^ (-(B + 3)) * (N : ℝ) ^ B
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(B + 3)) * (N : ℝ) ^ B := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 + -(B + 3)) * (N : ℝ) ^ B := by rw [Real.rpow_add hN_pos 1 _]
            _ = (N : ℝ) ^ (1 + -(B + 3) + B) := (Real.rpow_add hN_pos _ B).symm
            _ = (N : ℝ) ^ (-2 : ℝ) := by congr 1; ring
        calc (m N : ℝ) * (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3)) * (1 + C_M * (N : ℝ) ^ B))
            ≤ (N : ℝ) * (C * ((9 / 10 : ℝ) * N) ^ (-(B + 3)) *
                ((1 + C_M) * (N : ℝ) ^ B)) := by gcongr
          _ = C_step * ((N : ℝ) * (N : ℝ) ^ (-(B + 3)) * (N : ℝ) ^ B) := by
              rw [hsplit]; dsimp only [C_step]; ring
          _ = C_step * (N : ℝ) ^ (-2 : ℝ) := by rw [hpow]
          _ ≤ (C_step + (N₀ : ℝ) ^ 2) * (N : ℝ) ^ (-2 : ℝ) := by
              gcongr; linarith [sq_nonneg (N₀ : ℝ)]

/-- Quantitative telescoping difference convergence to `0` for `m(n) = o(n / log n)` iterated
usual randomized derivatives under an `ENNReal` (`lintegral`) moment growth bound. -/
theorem usual_iterated_diff_tendsto_zero_ae_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α c : ℝ}
    (hρ_nn : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ_h : HasIntervalHolder ρ α) (hρ_t : HasPolyTail ρ c)
    (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    (hm_rate : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 0))
    {B C_M : ℝ} (hB : 0 ≤ B) (hC_M : 0 ≤ C_M)
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_meas : ∀ n (j : Fin (m n)) k, Measurable (γ n j.1 k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z₀ n k ω)
      (fun ω (jk : Σ j : Fin (m n), Fin (n - j.1)) ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Σ j : Fin (m n), Fin (n - j.1)) ω ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (m n)) k, HasLaw (γ n j.1 k) ρ P)
    (hmom : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (n - j.1) ↦
            ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (C_M * (n : ℝ) ^ B))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      |∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω)
          (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω) : Measure ℂ)|)
      atTop (𝓝 0) := by
  obtain ⟨C, K, hC, hK, hanti⟩ :=
    usual_antiConcentration_of_hasIntervalHolder_hasPolyTail_lintegral
      hρ_nn hρ_h hρ_t (by positivity : 0 < B + 3) hφ hc
  have hm_div_n : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
      (by simpa using hm_rate.const_mul (Real.log 2)⁻¹)
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log 2 ≤ Real.log n :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hlog_pos : 0 < Real.log n := hlog2.trans_le hlog_le
    have hinv_le : (Real.log n)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2 hlog_le
    have h_eq : (m n : ℝ) / (n : ℝ) =
        (Real.log n)⁻¹ * ((m n : ℝ) / ((n : ℝ) / Real.log n)) := by
      rw [div_div_eq_mul_div]
      field_simp [hlog_pos.ne']
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
  have hone_sub : Tendsto (fun n : ℕ ↦ 1 - (m n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hm_div_n
  have hstep_rate :
      Tendsto (fun n : ℕ ↦ K * ((m n : ℝ) * Real.log n / ((n : ℝ) - m n))) atTop (𝓝 0) := by
    have hdiv_tend : Tendsto (fun n : ℕ ↦
        ((m n : ℝ) / ((n : ℝ) / Real.log n)) / (1 - (m n : ℝ) / (n : ℝ))) atTop (𝓝 (0 / 1)) :=
      hm_rate.div hone_sub one_ne_zero
    rw [zero_div] at hdiv_tend
    have hmul_tend := hdiv_tend.const_mul K
    rw [mul_zero] at hmul_tend
    refine hmul_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      hone_sub.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn2 hpos
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hsub_ne : 1 - (m n : ℝ) / (n : ℝ) ≠ 0 := hpos.ne'
    have hnm_ne : (n : ℝ) - m n ≠ 0 := by
      have hlt := hm_lt n hn2
      have : (m n : ℝ) < n := by exact_mod_cast hlt
      linarith
    have hlog_ne : Real.log n ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    field_simp [hn_ne, hsub_ne, hnm_ne, hlog_ne]
  have hbc (q : ℕ) :
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        |∫ z, φ z ∂(usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω)
            (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
          ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω) : Measure ℂ)| <
          1 / ((q : ℝ) + 1) := by
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hev_nine : ∀ᶠ n : ℕ in atTop, (9 / 10 : ℝ) ≤ 1 - (m n : ℝ) / (n : ℝ) :=
      hone_sub.eventually (le_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1))
    have hev_rate : ∀ᶠ n : ℕ in atTop,
        K * ((m n : ℝ) * Real.log n / ((n : ℝ) - m n)) ≤ ε :=
      hstep_rate.eventually (ge_mem_nhds hε)
    obtain ⟨N₀, hN₀⟩ := ((eventually_ge_atTop 2).and (hev_nine.and hev_rate)).exists_forall_of_atTop
    let C_step : ℝ := C * (9 / 10 : ℝ) ^ (-(B + 3)) * (1 + C_M)
    have hC_step_nn : 0 ≤ C_step := by positivity
    have hterm (n : ℕ) :=
      usual_iterated_term_bound m hm_lt hB hC hC_M hK hε hN₀ Z₀ hZ_meas γ hγ_meas
        h_indep hγ_ind hγ_law hmom φ
        (fun n hn Z γ' hZm hγm hind hγi hγl ↦ hanti n hn Z γ' hZm hγm hind hγi hγl) n
    have htsum := tsum_ennreal_ofReal_rpow_neg_two_ne_top (C := C_step + (N₀ : ℝ) ^ 2)
      (by positivity)
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top htsum (tsum_le_tsum hterm))] with ω hω
    filter_upwards [hω] with n hn
    simpa only [Set.mem_ofPred_eq, not_le] using hn
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hω q] with n hn
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact hn.trans hq

/-- **Iterated usual randomized derivatives a.s. convergence under general weights and `lintegral`
moment bound**: if `μ_{n, 0} → μ` a.s., `m(n) / (n / log n) → 0`, and
`∫⁻ ω, min_k ‖Z_k^{(n,j)}‖ ∂P ≤ C_M n^B` uniformly, then `μ_{n, m(n)} → μ` a.s. -/
theorem usual_iterated_tendsto_ae_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α c : ℝ}
    (hρ_nn : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ_h : HasIntervalHolder ρ α) (hρ_t : HasPolyTail ρ c)
    (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    (hm_rate : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 0))
    {B C_M : ℝ} (hB : 0 ≤ B) (hC_M : 0 ≤ C_M)
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_meas : ∀ n (j : Fin (m n)) k, Measurable (γ n j.1 k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z₀ n k ω)
      (fun ω (jk : Σ j : Fin (m n), Fin (n - j.1)) ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Σ j : Fin (m n), Fin (n - j.1)) ω ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (m n)) k, HasLaw (γ n j.1 k) ρ P)
    (hmom : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (n - j.1) ↦
            ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (C_M * (n : ℝ) ^ B))
    (μ : ProbabilityMeasure ℂ)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z₀ (n + 1) k ω))
      atTop (𝓝 μ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω) (fun j k ↦ γ (n + 2) j k ω)
        (m (n + 2)) (hm_lt (n + 2) (by omega))) atTop (𝓝 μ) := by
  obtain ⟨Φ, hΦ_smooth, hΦ_equiv⟩ :=
    MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure
  have hdiff_all : ∀ q : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      |∫ z, Φ q z ∂(usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω)
          (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
        ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω) : Measure ℂ)|)
      atTop (𝓝 0) :=
    fun q ↦ usual_iterated_diff_tendsto_zero_ae_of_lintegral hρ_nn hρ_h hρ_t m hm_lt hm_rate
      hB hC_M Z₀ hZ_meas γ hγ_meas h_indep hγ_ind hγ_law hmom ((hΦ_smooth q).of_le (by simp))
      (Φ q).hasCompactSupport
  filter_upwards [hconv, ae_all_iff.mpr hdiff_all] with ω hω_conv hω_diff
  rw [hΦ_equiv]
  intro q
  have hconv2 : Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω)) atTop (𝓝 μ) :=
    hω_conv.comp (tendsto_add_atTop_nat 1)
  have hq_base := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv2)
    (Φ q).toBoundedContinuousFunction
  have hq_diff0 : Tendsto (fun n : ℕ ↦
      ∫ z, Φ q z ∂(usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω)
          (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
        ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω) : Measure ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hω_diff q)
  simpa using hq_base.add hq_diff0

/-- **Iterated usual randomized derivatives a.s. convergence for `Gamma(β / 2, 1)` weights**:
for `β > 0`, `m(n) < n` with `m(n) / (n / log n) → 0`, measurable `Z₀` and `γ` with `Z₀ n`
independent of `(γ n j)_{j < m(n)}` and weights i.i.d. `Gamma(β / 2, 1)` for `n ≥ 2`, if
`min_k ‖Z_k^{(n, j)}‖` is integrable with `n^{-B} E[min_k ‖Z_k^{(n, j)}‖]` uniformly bounded over
`n ≥ 2` and `j < m(n)` for some `B ≥ 0`, and `μ_{n, 0} → μ` a.s., then `μ_{n, m(n)} → μ` almost
surely. -/
theorem usual_iterated_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 < β)
    (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    (hm_rate : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_meas : ∀ n (j : Fin (m n)) k, Measurable (γ n j.1 k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z₀ n k ω)
      (fun ω (jk : Σ j : Fin (m n), Fin (n - j.1)) ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Σ j : Fin (m n), Fin (n - j.1)) ω ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (m n)) k, HasLaw (γ n j.1 k) (gammaMeasure (β / 2) 1) P)
    (hint : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)), Integrable (fun ω ↦
      Finset.univ.inf' (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
        fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) P)
    (hbdd : BddAbove {y : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      y = (n : ℝ) ^ (-B) * ∫ ω, Finset.univ.inf'
        (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
        (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P})
    (μ : ProbabilityMeasure ℂ)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z₀ (n + 1) k ω))
      atTop (𝓝 μ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω) (fun j k ↦ γ (n + 2) j k ω)
        (m (n + 2)) (hm_lt (n + 2) (by omega))) atTop (𝓝 μ) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hβ2 one_pos
  obtain ⟨M₀, hM₀⟩ := hbdd
  let C_M : ℝ := max M₀ 0
  have hC_M : 0 ≤ C_M := le_max_right _ _
  have hmom : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (n - j.1) ↦
            ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (C_M * (n : ℝ) ^ B) := by
    intro n hn j
    let _ : Nonempty (Fin (n - j.1)) := ⟨⟨0, by have := hm_lt n hn; omega⟩⟩
    have hnn : 0 ≤ᵐ[P] fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n - j.1) ↦
        ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖ :=
      ae_of_all _ fun ω ↦ Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n hn j) hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn0 : (0 : ℝ) < n := by positivity
    have hle_M : (n : ℝ) ^ (-B) * ∫ ω, Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤ C_M :=
      (hM₀ ⟨n, hn, j, rfl⟩).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle_M (Real.rpow_pos_of_pos hn0 B).le
    rw [← mul_assoc, ← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero, one_mul, mul_comm] at hmul
    exact hmul
  exact usual_iterated_tendsto_ae_of_lintegral
    ((TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1).mono fun _ hx ↦ hx.le)
    (hasIntervalHolder_gammaMeasure hβ2 one_pos)
    (hasPolyTail_gammaMeasure hβ2 one_pos one_pos)
    m hm_lt hm_rate hB hC_M Z₀ hZ_meas γ hγ_meas h_indep hγ_ind hγ_law hmom μ hconv

end IteratedUsualConvergence

/-! ### 3. Sufficient Maximum-Modulus Condition (`lem:prop4`) and I.I.D. Theorem
(`thm:a.e.converg_n_logn_derivative_prop5`) -/

section LemmaProp4AndIID

/-- Pathwise monotonicity of `max_k ‖Z_k^{(n, j)}‖` along iterated usual randomized derivatives
under positive weights. -/
theorem usualIterRoots_max_norm_le_of_pos {n m : ℕ} (hm : m < n)
    (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin (n - j) → ℝ)
    (hγ : ∀ (j : Fin m) k, 0 < γ j.1 k) :
    ∀ (j : ℕ) (hj : j ≤ m),
      Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
          (fun k : Fin (n - j) ↦ ‖usualIterRoots Z₀ γ j k‖) ≤
        Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun k : Fin n ↦ ‖Z₀ k‖) := by
  intro j hj
  induction j with
  | zero =>
    simp only [Nat.sub_zero, usualIterRoots_zero]
    exact le_rfl
  | succ j ih =>
    have hj_m : j < m := hj
    have ihj := ih hj_m.le
    let _ : NeZero (n - j) := ⟨by omega⟩
    let _ : Nonempty (Fin (n - j)) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty (Fin (n - (j + 1))) := ⟨⟨0, by omega⟩⟩
    let Zj : Fin (n - j) → ℂ := usualIterRoots Z₀ γ j
    let q : ℂ[X] := usualRandDerivPoly Zj (γ j)
    have hsum_pos : 0 < ∑ k : Fin (n - j), γ j k :=
      Finset.sum_pos (fun k _ ↦ hγ ⟨j, hj_m⟩ k) Finset.univ_nonempty
    have hq_ne : q ≠ 0 := usualRandDerivPoly_ne_zero Zj hsum_pos.ne'
    have hq_deg : q.natDegree = n - (j + 1) := by
      have h1 := usualRandDerivPoly_natDegree Zj hsum_pos.ne'
      omega
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hmem_multi : usualIterRoots Z₀ γ (j + 1) k ∈
        Multiset.ofList (List.ofFn (Polynomial.polyRoots (n - (j + 1)) q)) := by
      rw [Multiset.mem_coe, List.mem_ofFn]
      exact ⟨k, rfl⟩
    rw [Polynomial.multiset_polyRoots_eq_roots hq_ne hq_deg, Polynomial.mem_roots hq_ne]
      at hmem_multi
    have hroot : (∑ i : Fin (n - j), Polynomial.C ((γ j i : ℝ) : ℂ) *
        ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (Zj l))).IsRoot
        (usualIterRoots Z₀ γ (j + 1) k) := by
      simpa only [q, usualRandDerivPoly_def] using hmem_multi
    have hbd := Polynomial.norm_le_sup'_of_isRoot_weightedLogDeriv Zj
      (fun i ↦ (hγ ⟨j, hj_m⟩ i).le) ⟨⟨0, by omega⟩, hγ ⟨j, hj_m⟩ ⟨0, by omega⟩⟩ hroot
    exact hbd.trans ihj

/-- Uniform `ENNReal` (`lintegral`) polynomial growth of `∫⁻ ω, min_k ‖Z_k^{(n, j)}‖ ∂P`
deduced from uniform `lintegral` polynomial growth of `max_k ‖Z_k^{(n, 0)}‖` under a.s. positive
weights. -/
theorem usual_iterated_min_lintegral_bound_of_max
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    {B C : ℝ}
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ)
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_pos : ∀ n : ℕ, 2 ≤ n → ∀ (j : Fin (m n)) k, ∀ᵐ ω ∂P, 0 < γ n j.1 k ω)
    (hmax : ∀ (n : ℕ) (hn : 2 ≤ n),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
          fun k : Fin n ↦ ‖Z₀ n k ω‖) ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ B)) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.inf'
          (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
          fun k : Fin (n - j.1) ↦
            ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ B) := by
  intro n hn j
  have hm_n := hm_lt n hn
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin (n - j.1)) := ⟨⟨0, by omega⟩⟩
  have hγ_ae : ∀ᵐ ω ∂P, ∀ (j' : Fin (m n)) (k : Fin (n - j'.1)), 0 < γ n j'.1 k ω := by
    rw [ae_all_iff]
    intro j'
    rw [ae_all_iff]
    intro k
    exact hγ_pos n hn j' k
  have hae_le :
      (fun ω ↦ ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n - j.1) ↦
        ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖)) ≤ᵐ[P]
      (fun ω ↦ ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        ‖Z₀ n k ω‖)) := by
    filter_upwards [hγ_ae] with ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) :=
      (Finset.inf'_le (fun k ↦ ‖usualIterRoots _ _ j.1 k‖) (Finset.mem_univ ⟨0, by omega⟩)).trans
        (Finset.le_sup' (fun k ↦ ‖usualIterRoots _ _ j.1 k‖) (Finset.mem_univ ⟨0, by omega⟩))
    have hle2 := usualIterRoots_max_norm_le_of_pos hm_n (fun k ↦ Z₀ n k ω)
      (fun j' k' ↦ γ n j' k' ω) hω j.1 j.isLt.le
    exact hle1.trans hle2
  exact (lintegral_mono_ae hae_le).trans (hmax n hn)

/-- **Iterated minimum-modulus expectation growth from initial maximum-modulus growth**:
for `β > 0`, `m(n) < n`, `B : ℝ`, measurable `Z₀`, and measurable `γ` with `Gamma(β / 2, 1)`
marginals for `n ≥ 2`, if `max_k ‖Z_k^{(n, 0)}‖` is integrable with
`n^{-B} E[max_k ‖Z_k^{(n, 0)}‖]` uniformly bounded over `n ≥ 2`, then `min_k ‖Z_k^{(n, j)}‖` is
integrable for every `n ≥ 2`, `j < m(n)`, and `n^{-B} E[min_k ‖Z_k^{(n, j)}‖]` is uniformly
bounded over `n ≥ 2` and `j < m(n)`. -/
theorem usual_iterated_min_expectation_bound_of_max
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β)
    (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    {B : ℝ}
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_meas : ∀ n (j : Fin (m n)) k, Measurable (γ n j.1 k))
    (hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (m n)) k, HasLaw (γ n j.1 k) (gammaMeasure (β / 2) 1) P)
    (hint_max : ∀ (n : ℕ) (hn : 2 ≤ n),
      Integrable (fun ω ↦ Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
        fun k : Fin n ↦ ‖Z₀ n k ω‖) P)
    (hbdd_max : BddAbove {y : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n),
      y = (n : ℝ) ^ (-B) * ∫ ω, Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
        (fun k : Fin n ↦ ‖Z₀ n k ω‖) ∂P}) :
    (∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)), Integrable (fun ω ↦
      Finset.univ.inf' (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
        fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) P) ∧
    BddAbove {y : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)),
      y = (n : ℝ) ^ (-B) * ∫ ω, Finset.univ.inf'
        (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
        (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P} := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have hγ_pos : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)) k, ∀ᵐ ω ∂P, 0 < γ n j.1 k ω := by
    intro n hn j k
    have hset : MeasurableSet {x : ℝ | ¬ 0 < x} :=
      (measurableSet_lt measurable_const measurable_id).compl
    have hcomp_eq : P {ω | ¬ 0 < γ n j.1 k ω} = gammaMeasure (β / 2) 1 {x | ¬ 0 < x} := by
      have hpre : {ω | ¬ 0 < γ n j.1 k ω} = γ n j.1 k ⁻¹' {x | ¬ 0 < x} := rfl
      rw [hpre, ← Measure.map_apply (hγ_meas n j k) hset, (hγ_law n hn j k).map_eq]
    rw [ae_iff, hcomp_eq]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1)
  have hint_min : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)), Integrable (fun ω ↦
      Finset.univ.inf' (⟨⟨0, by have := hm_lt n hn; omega⟩, Finset.mem_univ _⟩)
        fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) P := by
    intro n hn j
    have hm_n := hm_lt n hn
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty (Fin (n - j.1)) := ⟨⟨0, by omega⟩⟩
    have hγ_ae : ∀ᵐ ω ∂P, ∀ (j' : Fin (m n)) (k : Fin (n - j'.1)), 0 < γ n j'.1 k ω :=
      ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k ↦ hγ_pos n hn j' k
    have hmeas_roots : Measurable (fun ω k ↦
        usualIterRoots (fun k' ↦ Z₀ n k' ω) (fun j' k' ↦ γ n j' k' ω) j.1 k) := by
      have heq : (fun ω k ↦
            usualIterRoots (fun k' ↦ Z₀ n k' ω) (fun j' k' ↦ γ n j' k' ω) j.1 k) =
          usualIterRootsPrefix j.1 ∘
            (fun ω ↦ (fun k ↦ Z₀ n k ω, fun i : Fin j.1 ↦ fun k' ↦ γ n i.1 k' ω)) := by
        funext ω
        exact usualIterRoots_eq_prefix (fun k' ↦ Z₀ n k' ω) (fun j' k' ↦ γ n j' k' ω) j.1
      rw [heq]
      refine (measurable_usualIterRootsPrefix j.1).comp
        ((measurable_pi_iff.mpr (hZ_meas n)).prodMk (measurable_pi_iff.mpr fun i ↦ ?_))
      exact measurable_pi_iff.mpr fun k' ↦ hγ_meas n ⟨i.1, i.2.trans j.isLt⟩ k'
    have hmeas_min : Measurable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
        fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k' ↦ Z₀ n k' ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) := by
      have hcont : Continuous (fun (x : Fin (n - j.1) → ℂ) ↦
          Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖x k‖) :=
        Continuous.finset_inf'_apply Finset.univ_nonempty fun k _ ↦ (continuous_apply k).norm
      exact hcont.measurable.comp hmeas_roots
    refine (hint_max n hn).mono' hmeas_min.aestronglyMeasurable ?_
    filter_upwards [hγ_ae] with ω hω
    have hnn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n - j.1) ↦
        ‖usualIterRoots (fun k' ↦ Z₀ n k' ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖ :=
      Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hle1 : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) :=
      (Finset.inf'_le (fun k ↦ ‖usualIterRoots _ _ j.1 k‖) (Finset.mem_univ ⟨0, by omega⟩)).trans
        (Finset.le_sup' (fun k ↦ ‖usualIterRoots _ _ j.1 k‖) (Finset.mem_univ ⟨0, by omega⟩))
    exact hle1.trans (usualIterRoots_max_norm_le_of_pos hm_n (fun k ↦ Z₀ n k ω)
      (fun j' k' ↦ γ n j' k' ω) hω j.1 j.isLt.le)
  refine ⟨hint_min, ?_⟩
  obtain ⟨M₀, hM₀⟩ := hbdd_max
  refine ⟨M₀, ?_⟩
  rintro _ ⟨n, hn, j, rfl⟩
  have hm_n := hm_lt n hn
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin (n - j.1)) := ⟨⟨0, by omega⟩⟩
  have hγ_ae : ∀ᵐ ω ∂P, ∀ (j' : Fin (m n)) (k : Fin (n - j'.1)), 0 < γ n j'.1 k ω :=
    ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k ↦ hγ_pos n hn j' k
  have hae_le :
      (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n - j.1) ↦
        ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ≤ᵐ[P]
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ ‖Z₀ n k ω‖) := by
    filter_upwards [hγ_ae] with ω hω
    have hle1 : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) :=
      (Finset.inf'_le (fun k ↦ ‖usualIterRoots _ _ j.1 k‖) (Finset.mem_univ ⟨0, by omega⟩)).trans
        (Finset.le_sup' (fun k ↦ ‖usualIterRoots _ _ j.1 k‖) (Finset.mem_univ ⟨0, by omega⟩))
    exact hle1.trans (usualIterRoots_max_norm_le_of_pos hm_n (fun k ↦ Z₀ n k ω)
      (fun j' k' ↦ γ n j' k' ω) hω j.1 j.isLt.le)
  have hint_le : ∫ ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n - j.1) ↦
        ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ ‖Z₀ n k ω‖) ∂P :=
    integral_mono_ae (hint_min n hn j) (hint_max n hn) hae_le
  have hmul_le : (n : ℝ) ^ (-B) * ∫ ω, Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (n - j.1) ↦
          ‖usualIterRoots (fun k ↦ Z₀ n k ω) (fun j' k' ↦ γ n j' k' ω) j.1 k‖) ∂P ≤
      (n : ℝ) ^ (-B) * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin n ↦ ‖Z₀ n k ω‖) ∂P :=
    mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact hmul_le.trans (hM₀ ⟨n, hn, rfl⟩)

/-- **Almost sure convergence of iterated usual randomized derivatives for i.i.d. polynomial-tail
initial roots**: if `μ : ProbabilityMeasure ℂ` has polynomially decaying tail
(`HasPolyTail (μ : Measure ℂ) c`), `(Z_k^{(n, 0)})` are measurable and rowwise i.i.d. with law
`μ`, `γ` are measurable i.i.d. `Gamma(β / 2, 1)` weights independent of `Z₀`, and `m(n) < n` with
`m(n) / (n / log n) → 0`, then `μ_{n, m(n)} → μ` almost surely. -/
theorem usual_iterated_iid_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 < β)
    (μ : ProbabilityMeasure ℂ) {c : ℝ} (hμ_tail : HasPolyTail (μ : Measure ℂ) c)
    (m : ℕ → ℕ) (hm_lt : ∀ n, 2 ≤ n → m n < n)
    (hm_rate : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 0))
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ) (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (hZ_ind : ∀ n, 1 ≤ n → iIndepFun (Z₀ n) P)
    (hZ_law : ∀ n, 1 ≤ n → ∀ k, HasLaw (Z₀ n k) (μ : Measure ℂ) P)
    (γ : (n : ℕ) → (j : ℕ) → Fin (n - j) → Ω → ℝ)
    (hγ_meas : ∀ n (j : Fin (m n)) k, Measurable (γ n j.1 k))
    (h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z₀ n k ω)
      (fun ω (jk : Σ j : Fin (m n), Fin (n - j.1)) ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Σ j : Fin (m n), Fin (n - j.1)) ω ↦ γ n jk.1.1 jk.2 ω) P)
    (hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (m n)) k, HasLaw (γ n j.1 k) (gammaMeasure (β / 2) 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω) (fun j k ↦ γ (n + 2) j k ω)
        (m (n + 2)) (hm_lt (n + 2) (by omega))) atTop (𝓝 μ) := by
  have _ : IsProbabilityMeasure (μ : Measure ℂ) := μ.prop
  have hβ2 : 0 < β / 2 := half_pos hβ
  have _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hβ2 one_pos
  have hc : 0 < c := hμ_tail.c_pos
  let B : ℝ := 3 / c
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hbase_conv : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z₀ (n + 1) k ω)) atTop (𝓝 μ) :=
    tendsto_usualBaseMeasure_ae_of_iIndepFun μ (fun n k ω ↦ Z₀ (n + 1) k ω)
      (fun n k ↦ hZ_meas (n + 1) k) (fun n ↦ hZ_ind (n + 1) (by omega))
      (fun n k ↦ hZ_law (n + 1) (by omega) k)
  obtain ⟨C_T, hC_T, htail_sup⟩ :=
    measure_sup_norm_gt_le_of_hasPolyTail hμ_tail (le_rfl : 3 / c ≤ B) Z₀ hZ_meas
      (fun n k ↦ if hn : 1 ≤ n then hZ_law n hn k else by
        exfalso
        exact absurd k.isLt (by omega))
  let badSup : ℕ → Set Ω := fun n ↦
    {ω | ((n + 2 : ℕ) : ℝ) ^ B < Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin (n + 2) ↦ ‖Z₀ (n + 2) k ω‖}
  have hbad_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 2) ↦ ‖Z₀ (n + 2) k ω‖) ≤
        ((n + 2 : ℕ) : ℝ) ^ B := by
    have hterm (n : ℕ) : P (badSup n) ≤ ENNReal.ofReal (C_T * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      htail_sup (n + 2) (by omega)
    have htsum := tsum_ennreal_ofReal_rpow_neg_two_ne_top hC_T.le
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top htsum (tsum_le_tsum hterm))] with ω hω
    filter_upwards [hω] with n hn
    simpa only [badSup, Set.mem_ofPred_eq, not_lt] using hn
  let truncMap : (n : ℕ) → (Fin n → ℂ) → Fin n → ℂ := fun n z k ↦
    if hn : 2 ≤ n then
      if Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun j : Fin n ↦ ‖z j‖) ≤
          (n : ℝ) ^ B then
        z k
      else 0
    else 0
  have htrunc_meas : ∀ n : ℕ, Measurable (truncMap n) := fun n ↦ by
    refine measurable_pi_iff.2 fun k ↦ ?_
    dsimp only [truncMap]
    split_ifs with hn
    · have hsup_meas : Measurable (fun z : Fin n → ℂ ↦
          Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) fun j : Fin n ↦ ‖z j‖) :=
        (Continuous.finset_sup'_apply (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) fun j _ ↦
          (continuous_apply j).norm).measurable
      exact Measurable.ite (measurableSet_le hsup_meas measurable_const)
        (measurable_pi_apply k) measurable_const
    · exact measurable_const
  let Z₀tilde : (n : ℕ) → Fin n → Ω → ℂ := fun n k ω ↦ truncMap n (fun j ↦ Z₀ n j ω) k
  have hZtilde_meas : ∀ n k, Measurable (Z₀tilde n k) := fun n k ↦
    (measurable_pi_apply k).comp ((htrunc_meas n).comp (measurable_pi_iff.mpr (hZ_meas n)))
  have htilde_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ Z₀tilde n k ω)
      (fun ω (jk : Σ j : Fin (m n), Fin (n - j.1)) ↦ γ n jk.1.1 jk.2 ω) P := fun n hn ↦
    (h_indep n hn).comp (htrunc_meas n) measurable_id
  have hγ_pos : ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin (m n)) k, ∀ᵐ ω ∂P, 0 < γ n j.1 k ω := by
    intro n hn j k
    have hset : MeasurableSet {x : ℝ | ¬ 0 < x} :=
      (measurableSet_lt measurable_const measurable_id).compl
    have hcomp_eq : P {ω | ¬ 0 < γ n j.1 k ω} = gammaMeasure (β / 2) 1 {x | ¬ 0 < x} := by
      have hpre : {ω | ¬ 0 < γ n j.1 k ω} = γ n j.1 k ⁻¹' {x | ¬ 0 < x} := rfl
      rw [hpre, ← Measure.map_apply (hγ_meas n j k) hset, (hγ_law n hn j k).map_eq]
    rw [ae_iff, hcomp_eq]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1)
  have htilde_max : ∀ (n : ℕ) (hn : 2 ≤ n),
      ∫⁻ ω, ENNReal.ofReal (Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
          fun k : Fin n ↦ ‖Z₀tilde n k ω‖) ∂P ≤
        ENNReal.ofReal (1 * (n : ℝ) ^ B) := by
    intro n hn
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hpt : ∀ ω : Ω, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin n ↦ ‖Z₀tilde n k ω‖) ≤ ENNReal.ofReal (1 * (n : ℝ) ^ B) := fun ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_mul]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      dsimp only [Z₀tilde, truncMap]
      rw [dite_eq_left hn]
      split_ifs with hle
      · exact (Finset.le_sup' (fun j : Fin n ↦ ‖Z₀ n j ω‖) (Finset.mem_univ k)).trans hle
      · rw [norm_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) B
    calc ∫⁻ ω, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
            fun k : Fin n ↦ ‖Z₀tilde n k ω‖) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (1 * (n : ℝ) ^ B) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (1 * (n : ℝ) ^ B) := by simp
  have htilde_mom := usual_iterated_min_lintegral_bound_of_max m hm_lt Z₀tilde γ hγ_pos htilde_max
  obtain ⟨Φ, hΦ_smooth, hΦ_equiv⟩ :=
    MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure
  have hdiff_tilde : ∀ q : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      |∫ z, Φ q z ∂(usualIterMeasure (fun k ↦ Z₀tilde (n + 2) k ω)
          (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
        ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z₀tilde (n + 2) k ω) : Measure ℂ)|)
      atTop (𝓝 0) :=
    fun q ↦ usual_iterated_diff_tendsto_zero_ae_of_lintegral
      ((TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1).mono fun _ hx ↦ hx.le)
      (hasIntervalHolder_gammaMeasure hβ2 one_pos)
      (hasPolyTail_gammaMeasure hβ2 one_pos one_pos)
      m hm_lt hm_rate hB zero_le_one Z₀tilde hZtilde_meas γ hγ_meas htilde_indep hγ_ind hγ_law
      htilde_mom ((hΦ_smooth q).of_le (by simp)) (Φ q).hasCompactSupport
  filter_upwards [hbase_conv, hbad_ae, ae_all_iff.mpr hdiff_tilde] with ω hω_base hω_bd hω_diff
  rw [hΦ_equiv]
  intro q
  have hconv2 : Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω)) atTop (𝓝 μ) :=
    hω_base.comp (tendsto_add_atTop_nat 1)
  have hq_base := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv2)
    (Φ q).toBoundedContinuousFunction
  have hdiff_orig : Tendsto (fun n : ℕ ↦
      ∫ z, Φ q z ∂(usualIterMeasure (fun k ↦ Z₀ (n + 2) k ω)
          (fun j k ↦ γ (n + 2) j k ω) (m (n + 2)) (hm_lt (n + 2) (by omega)) : Measure ℂ) -
        ∫ z, Φ q z ∂(usualBaseMeasure (fun k ↦ Z₀ (n + 2) k ω) : Measure ℂ))
      atTop (𝓝 0) := by
    have hzero := tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [← Real.norm_eq_abs] using hω_diff q)
    refine hzero.congr' ?_
    filter_upwards [hω_bd] with n hn_bd
    have hZ_eq : (fun k : Fin (n + 2) ↦ Z₀tilde (n + 2) k ω) = fun k ↦ Z₀ (n + 2) k ω := by
      funext k
      dsimp only [Z₀tilde, truncMap]
      rw [dite_eq_left (by omega : 2 ≤ n + 2)]
      simp only [hn_bd, ↓reduceIte]
    simp only [hZ_eq]
  simpa using hq_base.add hdiff_orig

end LemmaProp4AndIID

end Papers.arxiv_2404_12472
