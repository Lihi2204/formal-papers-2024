module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11775.AsymptoticConvergence
public import Papers.arxiv_2404_11775.EntropyHTheorem
public import Papers.arxiv_2404_11775.ImplicitNumerics
public import Papers.arxiv_2404_11775.MaxwellianEvolution
public import Papers.arxiv_2404_11775.PirnerComparison

/-!
# End-to-End Coulomb M-LB Synthesis, Kinetic Backward Euler Step, and Section 7 Benchmarks

Remark 3.6 print-typo counterexample, Corollary 5.5 synthesis of physical admissibility, pairwise
and global conservation laws, H-theorem entropy dissipation, and Boltzmann-Coulomb relaxation-rate
matching on arbitrary time intervals `I : Set ℝ` with time-dependent collision frequencies
(together with Remark 3.8 minimum-temperature monotonicity and asymptotic convergence from
`Papers.arxiv_2404_11775.AsymptoticConvergence`), an explicit non-equilibrium two-species Coulomb
trajectory witness, derivation of the Backward Euler moment update from the kinetic Backward Euler
step, and concrete Section 7 plasma benchmarks (`arXiv:2404.11775v1`, Sections 3, 5, 6, 7).

## Main declarations

* `Papers.arxiv_2404_11775.counterexample_symmetricMixtureTemperature_print_typo`: Remark 3.6
  Eq. (14c) print-typo counterexample.
* `Papers.arxiv_2404_11775.coulomb_mlb_synthesis`,
  `Papers.arxiv_2404_11775.coulomb_mlb_binary_deriv_rates`, and
  `Papers.arxiv_2404_11775.exists_twoSpecies_coulomb_mlb_trajectory`: Corollary 5.5 synthesis,
  two-species binary differential relaxation-rate matching along smooth M-LB trajectories on
  `I : Set ℝ`, and non-equilibrium dynamic Coulomb trajectory witness.
* `Papers.arxiv_2404_11775.IsKineticBEStep` and
  `Papers.arxiv_2404_11775.kineticBEStep_implies_beMomentStep`: Section 6 derivation of the
  Backward Euler moment system from the kinetic Backward Euler step.
* `Papers.arxiv_2404_11775.section7_test1_equalMass` and
  `Papers.arxiv_2404_11775.section7_test2_massRatio2`: Section 7 Test 1 (`m_1 = m_2 = 1`) and
  Test 2 (`m_1 = 2, m_2 = 1`) 1D Coulomb plasma benchmarks on `[-4, 4]` with `N_v = 80`.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`): Remark 3.6 (line 478),
  Section 5 Corollary 5.5 (lines 1227–1237), Section 6 Eqs. (40)–(41), and Section 7
  Test 1 & Test 2 (lines 1545–1617). For Remark 3.8 monotonicity and asymptotic convergence, see
  `Papers.arxiv_2404_11775.AsymptoticConvergence`.

## Formalization Notes

* In `main.tex` (`arXiv:2404.11775v1`, Section 3, Remark 3.6,
  line 478), the displayed formula for the symmetric mixture temperature prints
  `(\rho_i\lambda_{i,j} + \rho_j\lambda_{i,j})` in place of
  `(\rho_i\lambda_{i,j} + \rho_j\lambda_{j,i})`; disproved by
  `counterexample_symmetricMixtureTemperature_print_typo`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open EuclideanSpace Filter InnerProductSpace Matrix MeasureTheory Real Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Remark 3.6 Symmetric Mixture Temperature Print Typo -/

section PreliminaryProperties

/-- Explicit counterexample showing that the Remark 3.6 printed formula (line 478) with
`(ρ_i λ_{i,j} + ρ_j λ_{i,j})` differs from `symmetricMixtureTemperature` on positive two-species
parameters when `λ_{0,1} ≠ λ_{1,0}` and `u_0 ≠ u_1`. -/
theorem counterexample_symmetricMixtureTemperature_print_typo :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let n : Fin 2 → ℝ := fun _ ↦ 1
    let lam : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 2
    let u : Fin 2 → Vel 1 := fun i ↦ if i = 0 then 0 else single (0 : Fin 1) 1
    let T : Fin 2 → ℝ := fun _ ↦ 1
    let printedFormula : ℝ :=
      (n 0 * lam 0 1 * T 0 + n 1 * lam 1 0 * T 1) / (n 0 * lam 0 1 + n 1 * lam 1 0) +
        ((m 0 * n 0 * (m 1 * n 1) * lam 0 1 * lam 1 0) /
          (((m 0 * n 0) * lam 0 1 + (m 1 * n 1) * lam 0 1) * (n 0 * lam 0 1 + n 1 * lam 1 0))) *
          ‖u 0 - u 1‖ ^ 2
    (∀ i, 0 < m i) ∧ (∀ i, 0 < n i) ∧ (∀ i j, 0 < lam i j) ∧ (∀ i, 0 < T i) ∧
      printedFormula ≠ symmetricMixtureTemperature 1 m n lam u T 0 1 := by
  intro m n lam u T printedFormula
  have hu : ‖u 0 - u 1‖ ^ 2 = 1 := by
    simp only [u, ↓reduceIte, one_ne_zero, zero_sub, norm_neg]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
  refine ⟨fun _ ↦ one_pos, fun _ ↦ one_pos, fun i j ↦ by fin_cases i <;> fin_cases j <;>
    norm_num [lam], fun _ ↦ one_pos, ?_⟩
  dsimp only [printedFormula]; rw [symmetricMixtureTemperature_def, hu]
  norm_num [m, n, lam, T]

end PreliminaryProperties

/-! ### 2. Corollary 5.5: Full M-LB Boltzmann-Coulomb Synthesis -/

section CoulombSynthesis
variable {d N : ℕ}

/-- Full Corollary 5.5 synthesis at time `t ∈ I` along a trajectory `f` solving the M-LB system on
`I : Set ℝ` with time-dependent Boltzmann-Coulomb collision frequencies
`lam s = proposedCollisionFreq (n s) kappa (coulombXi ... (n s) (T s))` and matched `(α s, β s,
γ s)` satisfying `massThresholdMu m i j ≤ kappa i j`:
(i) physical parameter admissibility `IsPhysicallyAdmissibleParams α β γ` and strict interior
couplings `α i j < 1`, `β i j < 1`, `0 < γ i j` with `0 < xi i j`, `0 < lam i j`;
(ii) pairwise conservation symmetry `IsModelSymmetric`, pairwise momentum/energy conservation
`IsPairwiseConservative`, global invariants (`u^∞`, `T^∞ > 0`), and vanishing `HasDerivWithinAt`
within `I` of species densities, total momentum, total kinetic energy, `u^∞`, and `T^∞`;
(iii) entropy dissipation `derivWithin (totalEntropy ...) I t ≤ 0` and H-theorem equilibrium iff;
(iv) exact pairwise relaxation-rate matching `IsRateMatchedPair` and equality of `mlbMomentumRate`
/ `mlbTemperatureRate` with `boltzCMomentumRate` / `boltzCTemperatureRate`. -/
theorem coulomb_mlb_synthesis (hd : 0 < d) (hN : 0 < N) {eps0 : ℝ}
    {logLambda : Fin N → Fin N → ℝ} {q m : Fin N → ℝ} {kappa : Fin N → Fin N → ℝ}
    {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ} {t : ℝ} (ht_mem : t ∈ I)
    (ht : UniqueDiffWithinAt ℝ I t)
    (heps0 : eps0 ≠ 0) (hlog_symm : ∀ i j, |logLambda i j| = |logLambda j i|)
    (hlog_ne : ∀ i j, logLambda i j ≠ 0) (hq : ∀ i, q i ≠ 0) (hm : ∀ i, 0 < m i)
    (hkappa : ∀ i j, massThresholdMu m i j ≤ kappa i j)
    (hf_smooth : IsSmoothTimeEvolution d N I f)
    (hsol : let n := fun s k ↦ numberDensity (f k s)
      let T := fun s k ↦ temperature d (m k) (f k s)
      let xi := fun s ↦ coulombXi eps0 logLambda q m (n s) (T s)
      let lam := fun s ↦ proposedCollisionFreq (n s) kappa (xi s)
      let α := fun s ↦ matchedAlpha m (n s) (xi s) (lam s)
      let β := fun s ↦ matchedBeta (n s) (xi s) (lam s)
      let γ := fun s ↦ matchedGamma m (n s) (xi s) (lam s) (α s)
      IsMLBSolution I m lam α β γ f) :
    let n := fun k ↦ numberDensity (f k t)
    let u := fun k ↦ bulkVelocity (m k) (f k t)
    let T := fun k ↦ temperature d (m k) (f k t)
    let xi := coulombXi eps0 logLambda q m n T
    let lam := proposedCollisionFreq n kappa xi
    let α := matchedAlpha m n xi lam
    let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    ((∀ i j, 0 < xi i j ∧ 0 < lam i j) ∧ IsPhysicallyAdmissibleParams α β γ ∧
      (∀ i j, α i j < 1 ∧ β i j < 1 ∧ 0 < γ i j)) ∧
    (IsModelSymmetric m n lam α β γ ∧
      IsPairwiseConservative d N m lam α β γ (fun i ↦ f i t) ∧
      (∀ i, HasDerivWithinAt (fun s ↦ numberDensity (f i s)) 0 I t) ∧
      HasDerivWithinAt (fun s ↦ ∑ i : Fin N, massDensity (m i) (f i s) • bulkVelocity (m i) (f i s))
        0 I t ∧
      HasDerivWithinAt (fun s ↦ ∑ i : Fin N, kineticEnergyDensity (m i) (f i s)) 0 I t ∧
      HasDerivWithinAt (fun s ↦ equilibriumVelocity m (fun i ↦ f i s)) 0 I t ∧
      HasDerivWithinAt (fun s ↦ equilibriumTemperature d m (fun i ↦ f i s)) 0 I t ∧
      0 < equilibriumTemperature d m (fun i ↦ f i t)) ∧
    (derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I t ≤ 0 ∧
      (derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I t = 0 ↔
        ∀ i, f i t = maxwellian (n i) (equilibriumVelocity m (fun k ↦ f k t))
          (equilibriumTemperature d m (fun k ↦ f k t) / m i))) ∧
    (∀ i j, IsRateMatchedPair d m n xi lam α β γ i j ∧
      mlbMomentumRate m n lam α u i j = boltzCMomentumRate xi m u i j ∧
      mlbTemperatureRate d m n lam α β γ u T i j = boltzCTemperatureRate d xi m u T i j) := by
  intro n u T xi lam α β γ
  let n_t : ℝ → Fin N → ℝ := fun s k ↦ numberDensity (f k s)
  let T_t : ℝ → Fin N → ℝ := fun s k ↦ temperature d (m k) (f k s)
  let xi_t : ℝ → Fin N → Fin N → ℝ := fun s ↦ coulombXi eps0 logLambda q m (n_t s) (T_t s)
  let lam_t : ℝ → Fin N → Fin N → ℝ := fun s ↦ proposedCollisionFreq (n_t s) kappa (xi_t s)
  let α_t : ℝ → Fin N → Fin N → ℝ := fun s ↦ matchedAlpha m (n_t s) (xi_t s) (lam_t s)
  let β_t : ℝ → Fin N → Fin N → ℝ := fun s ↦ matchedBeta (n_t s) (xi_t s) (lam_t s)
  let γ_t : ℝ → Fin N → Fin N → ℝ := fun s ↦ matchedGamma m (n_t s) (xi_t s) (lam_t s) (α_t s)
  have hmatch_all : ∀ s ∈ I, (∀ i j, 0 < xi_t s i j ∧ 0 < lam_t s i j) ∧
      IsPhysicallyAdmissibleParams (α_t s) (β_t s) (γ_t s) ∧
      (∀ i j, α_t s i j < 1 ∧ β_t s i j < 1 ∧ 0 < γ_t s i j) ∧
      IsModelSymmetric m (n_t s) (lam_t s) (α_t s) (β_t s) (γ_t s) ∧
      ∀ (d' : ℕ) (i j : Fin N),
        IsRateMatchedPair d' m (n_t s) (xi_t s) (lam_t s) (α_t s) (β_t s) (γ_t s) i j :=
    fun s hs ↦ coulombXi_proposedCollisionFreq_matching heps0 hlog_symm hlog_ne hq hm
      (fun i ↦ (hf_smooth.admissible i s hs).numberDensity_pos)
      (fun i ↦ (hf_smooth.admissible i s hs).temperature_pos hd (hm i)) hkappa
  rcases hmatch_all t ht_mem with ⟨hpos, hadm, hstrict, hsym, hmatch⟩
  have hθ : ∀ i j, ∀ s ∈ I, 0 < mixtureTheta (m i) (mixtureTemperature d (β_t s) (γ_t s)
      (fun k ↦ bulkVelocity (m k) (f k s)) (T_t s) i j) :=
    fun i j s hs ↦ mixtureTheta_pos_of_admissible hd hm (hmatch_all s hs).2.1
      (fun k ↦ hf_smooth.admissible k s hs) i j
  have hcons : IsPairwiseConservative d N m lam α β γ (fun i ↦ f i t) :=
    isPairwiseConservative_of_isModelSymmetric hd.ne' (fun i ↦ (hm i).ne') hsym
      (fun i ↦ hf_smooth.admissible i t ht_mem) (fun _ ↦ rfl) (fun i j ↦ hθ i j t ht_mem)
  have hent_le : derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I t ≤ 0 :=
    derivWithin_totalEntropy_le_zero hf_smooth hsol hd hm ht_mem ht
      (fun i j ↦ (hpos i j).2.le) hadm hsym
  have hent_iff : derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I t = 0 ↔
      ∀ i, f i t = maxwellian (n i) (equilibriumVelocity m (fun k ↦ f k t))
        (equilibriumTemperature d m (fun k ↦ f k t) / m i) :=
    derivWithin_totalEntropy_eq_zero_iff hf_smooth hsol hd hN hm ht_mem ht
      (fun i ↦ (hpos i i).2.le) (fun _ i ↦ (hpos i i).2)
      (fun i j _ ↦ ⟨(hpos i j).2, (hstrict i j).1, (hstrict i j).2.1⟩) hadm hsym
  refine ⟨⟨hpos, hadm, hstrict⟩, ⟨hsym, hcons,
    fun i ↦ hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i ht_mem,
    hasDerivWithinAt_totalMomentum hf_smooth hsol hθ hm ht_mem hsym,
    hasDerivWithinAt_totalKineticEnergy hf_smooth hsol hθ hd hm ht_mem hsym,
    hasDerivWithinAt_equilibriumVelocity hf_smooth hsol hθ hm ht_mem hsym,
    hasDerivWithinAt_equilibriumTemperature hf_smooth hsol hθ hd hm ht_mem hsym,
    equilibriumTemperature_time_pos hd hN hm hf_smooth ht_mem⟩,
    ⟨hent_le, hent_iff⟩, fun i j ↦ ?_⟩
  exact ⟨hmatch d i j, relaxationRates_eq_of_isRateMatchedPair (hmatch d i j) u T⟩

/-- Two-species binary ODE relaxation-rate equality under Corollary 5.5: for `N = 2` and distinct
species `i ≠ j`, along a smooth admissible Boltzmann-Coulomb M-LB trajectory on `I : Set ℝ`, the
actual time derivatives within `I` of `ρ_i u_i - ρ_j u_j` and `(d/2)(n_i T_i - n_j T_j)` equal
`boltzCMomentumRate` and `boltzCTemperatureRate`. -/
theorem coulomb_mlb_binary_deriv_rates (hd : 0 < d) {eps0 : ℝ} {logLambda : Fin 2 → Fin 2 → ℝ}
    {q m : Fin 2 → ℝ} {kappa : Fin 2 → Fin 2 → ℝ} {I : Set ℝ} {f : Fin 2 → ℝ → Vel d → ℝ}
    {t : ℝ} (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t)
    (heps0 : eps0 ≠ 0) (hlog_symm : ∀ a b, |logLambda a b| = |logLambda b a|)
    (hlog_ne : ∀ a b, logLambda a b ≠ 0) (hq : ∀ a, q a ≠ 0) (hm : ∀ a, 0 < m a)
    (hkappa : ∀ a b, massThresholdMu m a b ≤ kappa a b)
    (hf_smooth : IsSmoothTimeEvolution d 2 I f) {i j : Fin 2} (hij : i ≠ j)
    (hsol : let n := fun s r ↦ numberDensity (f r s)
      let T := fun s r ↦ temperature d (m r) (f r s)
      let xi := fun s ↦ coulombXi eps0 logLambda q m (n s) (T s)
      let lam := fun s ↦ proposedCollisionFreq (n s) kappa (xi s)
      let α := fun s ↦ matchedAlpha m (n s) (xi s) (lam s)
      let β := fun s ↦ matchedBeta (n s) (xi s) (lam s)
      let γ := fun s ↦ matchedGamma m (n s) (xi s) (lam s) (α s)
      IsMLBSolution I m lam α β γ f) :
    let n := fun r ↦ numberDensity (f r t)
    let u := fun r ↦ bulkVelocity (m r) (f r t)
    let T := fun r ↦ temperature d (m r) (f r t)
    let xi := coulombXi eps0 logLambda q m n T
    derivWithin (fun s ↦ massDensity (m i) (f i s) • bulkVelocity (m i) (f i s) -
      massDensity (m j) (f j s) • bulkVelocity (m j) (f j s)) I t =
      boltzCMomentumRate xi m u i j ∧
    derivWithin (fun s ↦ ((d : ℝ) / 2) * (numberDensity (f i s) * temperature d (m i) (f i s) -
      numberDensity (f j s) * temperature d (m j) (f j s))) I t =
      boltzCTemperatureRate d xi m u T i j := by
  intro n u T xi
  let n_t : ℝ → Fin 2 → ℝ := fun s r ↦ numberDensity (f r s)
  let T_t : ℝ → Fin 2 → ℝ := fun s r ↦ temperature d (m r) (f r s)
  let xi_t : ℝ → Fin 2 → Fin 2 → ℝ := fun s ↦ coulombXi eps0 logLambda q m (n_t s) (T_t s)
  let lam_t : ℝ → Fin 2 → Fin 2 → ℝ := fun s ↦ proposedCollisionFreq (n_t s) kappa (xi_t s)
  let α_t : ℝ → Fin 2 → Fin 2 → ℝ := fun s ↦ matchedAlpha m (n_t s) (xi_t s) (lam_t s)
  let β_t : ℝ → Fin 2 → Fin 2 → ℝ := fun s ↦ matchedBeta (n_t s) (xi_t s) (lam_t s)
  let γ_t : ℝ → Fin 2 → Fin 2 → ℝ := fun s ↦ matchedGamma m (n_t s) (xi_t s) (lam_t s) (α_t s)
  have hmatch_all : ∀ s ∈ I, (∀ a b, 0 < xi_t s a b ∧ 0 < lam_t s a b) ∧
      IsPhysicallyAdmissibleParams (α_t s) (β_t s) (γ_t s) ∧
      (∀ a b, α_t s a b < 1 ∧ β_t s a b < 1 ∧ 0 < γ_t s a b) ∧
      IsModelSymmetric m (n_t s) (lam_t s) (α_t s) (β_t s) (γ_t s) ∧
      ∀ (d' : ℕ) (a b : Fin 2),
        IsRateMatchedPair d' m (n_t s) (xi_t s) (lam_t s) (α_t s) (β_t s) (γ_t s) a b :=
    fun s hs ↦ coulombXi_proposedCollisionFreq_matching heps0 hlog_symm hlog_ne hq hm
      (fun r ↦ (hf_smooth.admissible r s hs).numberDensity_pos)
      (fun r ↦ (hf_smooth.admissible r s hs).temperature_pos hd (hm r)) hkappa
  have hθ : ∀ a b, ∀ s ∈ I, 0 < mixtureTheta (m a) (mixtureTemperature d (β_t s) (γ_t s)
      (fun r ↦ bulkVelocity (m r) (f r s)) (T_t s) a b) :=
    fun a b s hs ↦ mixtureTheta_pos_of_admissible hd hm (hmatch_all s hs).2.1
      (fun r ↦ hf_smooth.admissible r s hs) a b
  rcases hmatch_all t ht_mem with ⟨_, _, _, hsym, hmatch⟩
  obtain ⟨hmom_rate, htemp_rate⟩ := relaxationRates_eq_of_isRateMatchedPair (hmatch d i j) u T
  refine ⟨?_, ?_⟩
  · rw [derivWithin_speciesMomentumDiff_twoSpecies hm hf_smooth hsol hθ hij ht_mem ht
      (hsym.delta_symm i j)]
    exact hmom_rate
  · rw [derivWithin_speciesTemperatureDiff_twoSpecies hd hm hf_smooth hsol hθ hij ht_mem ht hsym]
    exact htemp_rate

private lemma speciesEntropy_maxwellian_one_dim (u : Vel 1) {σ : ℝ} (hσ : 0 < σ) :
    speciesEntropy (maxwellian 1 u σ) = -(1 / 2 : ℝ) * Real.log (2 * π * σ) - 3 / 2 := by
  rw [speciesEntropy_def]; let c₀ := -(1 / 2 : ℝ) * log (2 * π * σ) - 1
  have hint (v : Vel 1) : maxwellian 1 u σ v * log (maxwellian 1 u σ v) - maxwellian 1 u σ v =
      c₀ * maxwellian 1 u σ v - (2 * σ)⁻¹ * (‖v - u‖ ^ 2 * maxwellian 1 u σ v) := by
    rw [congrFun (maxwellian_def 1 u σ) v, Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp, Nat.cast_one, one_div, Real.log_inv, Real.log_rpow (by positivity)]
    dsimp only [c₀]; ring
  rw [funext hint, integral_sub ((integrable_maxwellian 1 u hσ).const_mul c₀)
    ((integrable_norm_sub_sq_mul_maxwellian 1 u hσ).const_mul (2 * σ)⁻¹), integral_const_mul,
    integral_const_mul, integral_maxwellian 1 u hσ, integral_norm_sub_sq_mul_maxwellian 1 u hσ,
    Nat.cast_one]
  dsimp only [c₀]; field_simp [hσ.ne']; ring

/-- Explicit non-equilibrium two-species Boltzmann-Coulomb M-LB trajectory on `I = Set.Ici (0 : ℝ)`
with `u_i = 0`, `T_0(s) = 1 - (1/2) exp (-2 ξ₀ s)`, `T_1(s) = 1 + (1/2) exp (-2 ξ₀ s)` where
`ξ₀ = 1 / (12 π^(3/2))`: jointly inhabits `IsSmoothTimeEvolution`, `IsMLBSolution`,
`coulomb_mlb_synthesis`, `coulomb_mlb_binary_deriv_rates`, `derivWithin_totalEntropy_eq_zero_iff`,
`minTemperature_monotoneOn`, and `coulomb_mlb_tendsto_equilibrium` with `T_0(0) ≠ T_1(0)`,
temperature-dependent `lam`, nonzero Boltzmann-Coulomb temperature relaxation rate, and strictly
negative entropy dissipation `derivWithin (totalEntropy ...) I 0 = -(2 / 3) * ξ₀ < 0`. -/
theorem exists_twoSpecies_coulomb_mlb_trajectory :
    let I : Set ℝ := Set.Ici (0 : ℝ)
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let logLambda : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let kappa : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let xi0 : ℝ := 1 / (12 * π ^ ((3 : ℝ) / 2))
    let T : Fin 2 → ℝ → ℝ := fun i s ↦
      if i = 0 then 1 - (1 / 2 : ℝ) * exp (-2 * xi0 * s) else 1 + (1 / 2 : ℝ) * exp (-2 * xi0 * s)
    let f : Fin 2 → ℝ → Vel 1 → ℝ := fun i s ↦ maxwellian 1 0 (T i s)
    let n := fun s k ↦ numberDensity (f k s)
    let Ts := fun s k ↦ temperature 1 (m k) (f k s)
    let xi := fun s ↦ coulombXi 1 logLambda q m (n s) (Ts s)
    let lam := fun s ↦ proposedCollisionFreq (n s) kappa (xi s)
    let α := fun s ↦ matchedAlpha m (n s) (xi s) (lam s)
    let β := fun s ↦ matchedBeta (n s) (xi s) (lam s)
    let γ := fun s ↦ matchedGamma m (n s) (xi s) (lam s) (α s)
    IsSmoothTimeEvolution 1 2 I f ∧
      IsMLBSolution I m lam α β γ f ∧
      IsPhysicallyAdmissibleParams (α 0) (β 0) (γ 0) ∧
      IsModelSymmetric m (n 0) (lam 0) (α 0) (β 0) (γ 0) ∧
      temperature 1 (m 0) (f 0 0) ≠ temperature 1 (m 1) (f 1 0) ∧
      lam 0 0 0 ≠ lam 0 1 1 ∧
      boltzCTemperatureRate 1 (xi 0) m (fun k ↦ bulkVelocity (m k) (f k 0)) (Ts 0) 0 1 = xi0 ∧
      xi0 ≠ 0 ∧
      derivWithin (fun s ↦ ((1 : ℝ) / 2) * (n s 0 * Ts s 0 - n s 1 * Ts s 1)) I 0 =
        boltzCTemperatureRate 1 (xi 0) m (fun k ↦ bulkVelocity (m k) (f k 0)) (Ts 0) 0 1 ∧
      derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 = -(2 / 3 : ℝ) * xi0 ∧
      derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 < 0 ∧
      (∀ i, Tendsto (fun t ↦ temperature 1 (m i) (f i t)) atTop
        (𝓝 (equilibriumTemperature 1 m (fun k ↦ f k 0)))) := by
  intro I m q logLambda kappa xi0 T f n Ts xi lam α β γ
  let U : Set ℝ := Set.Ioi (-1 : ℝ)
  have hIU : I ⊆ U := fun s hs ↦ by change (0 : ℝ) ≤ s at hs; change (-1 : ℝ) < s; linarith
  have hpi32 : (1 : ℝ) ≤ π ^ ((3 : ℝ) / 2) :=
    one_le_rpow (by linarith [Real.two_le_pi]) (by positivity)
  have hxi0_pos : 0 < xi0 := by dsimp only [xi0]; positivity
  have h2xi0_le : 2 * xi0 ≤ 1 / 6 := by
    dsimp only [xi0]
    rw [show 2 * (1 / (12 * π ^ ((3 : ℝ) / 2))) = 1 / (6 * π ^ ((3 : ℝ) / 2)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hT_pos : ∀ i, ∀ s ∈ U, 0 < T i s := fun i s hs ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change (-1 : ℝ) < s at hs
      have h1 : (1 / 2 : ℝ) < 1 + 2 * xi0 * s := by nlinarith [hxi0_pos, h2xi0_le]
      have h2 : 1 + 2 * xi0 * s ≤ exp (2 * xi0 * s) := by
        linarith [Real.add_one_le_exp (2 * xi0 * s)]
      have h3 : exp (-2 * xi0 * s) < 2 := by
        rw [show (-2 * xi0 * s : ℝ) = -(2 * xi0 * s) by ring, exp_neg,
          inv_lt_iff_one_lt_mul₀ (by linarith)]
        linarith
      dsimp only [T]; simp only [Fin.isValue, ↓reduceIte]; linarith
    · dsimp only [T]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; positivity
  let u : Fin 2 → ℝ → Vel 1 := fun _ _ ↦ 0
  let u' : Fin 2 → ℝ → Vel 1 := fun _ _ ↦ 0
  let T' : Fin 2 → ℝ → ℝ := fun i s ↦
    if i = 0 then xi0 * exp (-2 * xi0 * s) else -xi0 * exp (-2 * xi0 * s)
  have hu_deriv : ∀ i, ∀ s ∈ U, HasDerivAt (u i) (u' i s) s := fun _ s _ ↦ hasDerivAt_const s 0
  have hu'_cont : ∀ i, ContinuousOn (u' i) U := fun _ ↦ continuousOn_const
  have hT_deriv : ∀ i, ∀ s ∈ U, HasDerivAt (T i) (T' i s) s := fun i s _ ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ exp (-2 * xi0 * r))
        ((-2 * xi0) * exp (-2 * xi0 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 * xi0)).exp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ((hasDerivAt_const s (1 : ℝ)).sub (hexp.const_mul (1 / 2 : ℝ))).congr_deriv (by
        dsimp only [T']; simp; ring)
    · exact ((hasDerivAt_const s (1 : ℝ)).add (hexp.const_mul (1 / 2 : ℝ))).congr_deriv (by
        dsimp only [T']; simp; ring)
  have hT'_cont : ∀ i, ContinuousOn (T' i) U := fun i ↦ by
    refine Continuous.continuousOn ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf_smooth : IsSmoothTimeEvolution 1 2 I f :=
    isSmoothTimeEvolution_maxwellian (uniqueDiffOn_Ici 0) isOpen_Ioi hIU (fun _ ↦ one_pos)
      hT_pos hu_deriv hu'_cont hT_deriv hT'_cont
  have hmom (s : ℝ) (hs : s ∈ I) (i : Fin 2) :
      numberDensity (f i s) = 1 ∧ bulkVelocity (m i) (f i s) = 0 ∧
      temperature 1 (m i) (f i s) = T i s := by
    have hm' := moments_maxwellian (d := 1) one_pos one_ne_zero (hT_pos i s (hIU hs))
      one_ne_zero (0 : Vel 1)
    exact ⟨hm'.1, hm'.2.1, by simpa [m] using hm'.2.2.1⟩
  have hT_sum (s : ℝ) : T 0 s + T 1 s = 2 := by
    dsimp only [T]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hxi_off (s : ℝ) (hs : s ∈ I) {i j : Fin 2} (hij : i ≠ j) : xi s i j = xi0 := by
    have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [← Real.rpow_add two_pos]
      norm_num
    have hmul_2pi : (2 * π) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ ((3 : ℝ) / 2) :=
      Real.mul_rpow zero_le_two Real.pi_pos.le
    have hsum_ij : T i s + T j s = 2 := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact absurd rfl hij
      · exact hT_sum s
      · rw [add_comm]; exact hT_sum s
      · exact absurd rfl hij
    dsimp only [xi, n, Ts]
    rw [coulombXi_def, (hmom s hs i).1, (hmom s hs j).1, (hmom s hs i).2.2, (hmom s hs j).2.2]
    dsimp only [logLambda, q, m, xi0]
    rw [div_one, div_one, hsum_ij, hmul_2pi]
    have hpi_ne : π ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2_ne : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    calc (2 / (3 * ((2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ ((3 : ℝ) / 2)) * 1 ^ 2)) *
            (|(1 : ℝ)| * (1 * 1) ^ 2 * 1 * 1) / (1 * 1 * (2 : ℝ) ^ ((3 : ℝ) / 2))
        = 2 / (3 * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((3 : ℝ) / 2)) * π ^ ((3 : ℝ) / 2)) := by
          norm_num; ring
      _ = 2 / (3 * 8 * π ^ ((3 : ℝ) / 2)) := by rw [h2_32]
      _ = 1 / (12 * π ^ ((3 : ℝ) / 2)) := by field_simp [hpi_ne]; ring
  have hmatch_s (s : ℝ) (hs : s ∈ I) :=
    coulombXi_proposedCollisionFreq_matching (eps0 := 1) (logLambda := logLambda)
      (q := q) (m := m) (n := n s) (T := Ts s) (kappa := kappa)
      one_ne_zero (fun _ _ ↦ rfl) (fun _ _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
      (fun _ ↦ one_pos)
      (fun k ↦ (hf_smooth.admissible k s hs).numberDensity_pos)
      (fun k ↦ (hf_smooth.admissible k s hs).temperature_pos one_pos one_pos)
      (fun a b ↦ by rw [massThresholdMu_def]; norm_num [m, kappa])
  have hθm_pos_s : ∀ i j, ∀ s ∈ I, 0 < mixtureTheta (m i)
      (mixtureTemperature 1 (β s) (γ s) (fun k ↦ u k s) (fun k ↦ m k * T k s) i j) := by
    intro i j s hs
    have hp := mixtureTheta_pos_of_admissible (d := 1) one_pos (fun _ ↦ one_pos)
      (hmatch_s s hs).2.1 (fun k ↦ hf_smooth.admissible k s hs) i j
    simpa [u, m, (hmom s hs _).2.1, (hmom s hs _).2.2] using hp
  have hθm_ne' : ∀ i j, ∀ s ∈ I, mixtureTheta (m i)
      (mixtureTemperature 1 (β s) (γ s) (fun k ↦ u k s) (fun k ↦ m k * T k s) i j) ≠ 0 :=
    fun i j s hs ↦ (hθm_pos_s i j s hs).ne'
  have hu_ode : ∀ i, ∀ s ∈ I,
      u' i s = ∑ j : Fin 2, lam s i j • (mixtureBulkVelocity (α s) (fun k ↦ u k s) i j - u i s) :=
    fun i s _ ↦ by
      simp [u, u', mixtureBulkVelocity_def]
  have hT_ode : ∀ i, ∀ s ∈ I, T' i s / 2 = ∑ j : Fin 2, lam s i j * (mixtureTheta (m i)
      (mixtureTemperature 1 (β s) (γ s) (fun k ↦ u k s) (fun k ↦ m k * T k s) i j) - T i s) := by
    intro i s hs
    have hlam01 : lam s 0 1 = 2 * xi0 := by
      dsimp only [lam]; rw [proposedCollisionFreq_def, hxi_off s hs (by decide)]
      dsimp only [n, kappa]; rw [(hmom s hs 0).1]; ring
    have hlam10 : lam s 1 0 = 2 * xi0 := by
      dsimp only [lam]; rw [proposedCollisionFreq_def, hxi_off s hs (by decide)]
      dsimp only [n, kappa]; rw [(hmom s hs 1).1]; ring
    have hβ01 : β s 0 1 = 3 / 4 := by
      dsimp only [β, lam]
      rw [matchedBeta_proposedCollisionFreq (by dsimp [n]; rw [(hmom s hs 0).1]; exact one_ne_zero)
        (by rw [hxi_off s hs (by decide)]; exact hxi0_pos.ne') (by norm_num [kappa])]
      norm_num [kappa]
    have hβ10 : β s 1 0 = 3 / 4 := by
      dsimp only [β, lam]
      rw [matchedBeta_proposedCollisionFreq (by dsimp [n]; rw [(hmom s hs 1).1]; exact one_ne_zero)
        (by rw [hxi_off s hs (by decide)]; exact hxi0_pos.ne') (by norm_num [kappa])]
      norm_num [kappa]
    rw [Fin.sum_univ_two]
    dsimp only [u, m, T, T']
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [mixtureTemperature_self, mixtureTheta_def, mixtureTheta_def, hlam01,
        mixtureTemperature_def, hβ01]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, div_one, sub_self, mul_zero,
        zero_add, norm_zero, zero_pow two_ne_zero, add_zero]
      ring
    · rw [mixtureTemperature_self, mixtureTheta_def, mixtureTheta_def, hlam10,
        mixtureTemperature_def, hβ10]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, div_one, sub_self, mul_zero,
        add_zero, norm_zero, zero_pow two_ne_zero]
      ring
  have hsol : IsMLBSolution I m lam α β γ f :=
    isMLBSolution_maxwellian (uniqueDiffOn_Ici 0) one_ne_zero (fun _ ↦ one_ne_zero)
      (fun _ ↦ one_pos) (fun i s hs ↦ hT_pos i s (hIU hs)) (fun i s hs ↦ hu_deriv i s (hIU hs))
      (fun i s hs ↦ hT_deriv i s (hIU hs)) hθm_ne' hu_ode hT_ode
  have h0I : (0 : ℝ) ∈ I := mem_Ici.mpr le_rfl
  have hT_ne0 : temperature 1 (m 0) (f 0 0) ≠ temperature 1 (m 1) (f 1 0) := by
    rw [(hmom 0 h0I 0).2.2, (hmom 0 h0I 1).2.2]
    dsimp only [T]; norm_num
  have hlam_ne0 : lam 0 0 0 ≠ lam 0 1 1 := by
    have hxi00 : xi 0 0 0 = 2 / (3 * (2 * π) ^ ((3 : ℝ) / 2)) := by
      dsimp only [xi, n, Ts]
      rw [coulombXi_def, (hmom 0 h0I 0).1, (hmom 0 h0I 0).2.2]
      dsimp only [logLambda, q, m, T]
      norm_num
    have hxi11 : xi 0 1 1 = 2 / (3 * (2 * π) ^ ((3 : ℝ) / 2)) / (3 : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp only [xi, n, Ts]
      rw [coulombXi_def, (hmom 0 h0I 1).1, (hmom 0 h0I 1).2.2]
      dsimp only [logLambda, q, m, T]; norm_num
    dsimp only [lam, n]
    rw [proposedCollisionFreq_def, proposedCollisionFreq_def, (hmom 0 h0I 0).1,
      (hmom 0 h0I 1).1, hxi00, hxi11]
    dsimp only [kappa]
    intro heq
    have h1 : (3 : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
      have hc : (0 : ℝ) < 2 / (3 * (2 * π) ^ ((3 : ℝ) / 2)) := by positivity
      have hdiv : 2 * (2 / (3 * (2 * π) ^ ((3 : ℝ) / 2))) / 1 =
          2 * (2 / (3 * (2 * π) ^ ((3 : ℝ) / 2)) / (3 : ℝ) ^ ((3 : ℝ) / 2)) / 1 := heq
      have h3ne : (3 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hc.ne', h3ne] at hdiv
      linarith
    have h3gt : (1 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith
  have hrate0 :
      boltzCTemperatureRate 1 (xi 0) m (fun k ↦ bulkVelocity (m k) (f k 0)) (Ts 0) 0 1 = xi0 := by
    rw [boltzCTemperatureRate_def, hxi_off 0 h0I (by decide)]
    simp only [Ts, (hmom 0 h0I 0).2.1, (hmom 0 h0I 1).2.1, (hmom 0 h0I 0).2.2,
      (hmom 0 h0I 1).2.2, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    dsimp only [T]; norm_num
  have htot_eq : ∀ s ∈ I, totalEntropy (fun i ↦ f i s) =
      -(1 / 2 : ℝ) * log (2 * π * T 0 s) - 3 / 2 + (-(1 / 2 : ℝ) * log (2 * π * T 1 s) - 3 / 2) :=
    fun s hs ↦ by
      rw [totalEntropy_def, Fin.sum_univ_two]
      dsimp only [f]
      rw [speciesEntropy_maxwellian_one_dim 0 (hT_pos 0 s (hIU hs)),
        speciesEntropy_maxwellian_one_dim 0 (hT_pos 1 s (hIU hs))]
  have htot_deriv :
      HasDerivWithinAt (fun s ↦ totalEntropy (fun i ↦ f i s)) (-(2 / 3 : ℝ) * xi0) I 0 := by
    have h0U : (0 : ℝ) ∈ U := hIU h0I
    have hT0_eq : T 0 0 = 1 / 2 := by dsimp [T]; norm_num
    have hT1_eq : T 1 0 = 3 / 2 := by dsimp [T]; norm_num
    have hlog0 := ((hT_deriv 0 0 h0U).const_mul (2 * π)).log
      (mul_pos (by positivity) (hT_pos 0 0 h0U)).ne'
    have hlog1 := ((hT_deriv 1 0 h0U).const_mul (2 * π)).log
      (mul_pos (by positivity) (hT_pos 1 0 h0U)).ne'
    have hsum := (((hlog0.const_mul (-(1 / 2 : ℝ))).sub_const (3 / 2 : ℝ)).fun_add
      ((hlog1.const_mul (-(1 / 2 : ℝ))).sub_const (3 / 2 : ℝ))).hasDerivWithinAt (s := I)
    refine (hsum.congr_of_mem htot_eq h0I).congr_deriv ?_
    dsimp only [T']
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, exp_zero, mul_one, hT0_eq, hT1_eq]
    field_simp [Real.pi_ne_zero]; ring
  have hdw : derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I 0 = -(2 / 3 : ℝ) * xi0 :=
    htot_deriv.derivWithin (uniqueDiffOn_Ici 0 0 h0I)
  have hsyn := coulomb_mlb_synthesis (d := 1) (N := 2) one_pos two_pos h0I
    (uniqueDiffOn_Ici 0 0 h0I) one_ne_zero (fun _ _ ↦ rfl) (fun _ _ ↦ one_ne_zero)
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_pos)
    (fun a b ↦ by rw [massThresholdMu_def]; norm_num [m, kappa]) hf_smooth hsol
  have hbin := coulomb_mlb_binary_deriv_rates (d := 1) one_pos h0I (uniqueDiffOn_Ici 0 0 h0I)
    one_ne_zero (fun _ _ ↦ rfl) (fun _ _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun _ ↦ one_pos)
    (fun a b ↦ by rw [massThresholdMu_def]; norm_num [m, kappa]) hf_smooth
    (by decide : (0 : Fin 2) ≠ 1) hsol
  have htend := coulomb_mlb_tendsto_equilibrium (d := 1) (N := 2) (t₀ := 0) one_pos two_pos
    one_ne_zero (fun _ _ ↦ rfl) (fun _ _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun _ ↦ one_pos)
    (fun a b ↦ by rw [massThresholdMu_def]; norm_num [m, kappa]) hf_smooth hsol
  have hmono := minTemperature_monotoneOn (convex_Ici 0) hf_smooth hsol one_pos two_pos
    (fun _ ↦ one_pos) (fun s hs i j ↦ ((hmatch_s s hs).1 i j).2.le)
    (fun s hs ↦ (hmatch_s s hs).2.1)
  have _ := hmono
  refine ⟨hf_smooth, hsol, hsyn.1.2.1, hsyn.2.1.1, hT_ne0, hlam_ne0, hrate0, hxi0_pos.ne',
    by simpa only [Nat.cast_one] using hbin.2, hdw, by linarith, htend.2⟩

end CoulombSynthesis

/-! ### 3. Section 6: Kinetic Backward Euler Step to Moment Update Derivation -/

section KineticBackwardEuler
variable {d N : ℕ}

/-- Kinetic Backward Euler update Eq. (40) for the M-LB system:
`(f1 i v - f0 i v) / dt = ∑ j, lam1 i j * θ1 i j * L(f1 i, M1 i j)(v)`. -/
def IsKineticBEStep (d N : ℕ) (dt : ℝ) (m : Fin N → ℝ) (lam1 α β γ : Fin N → Fin N → ℝ)
    (f0 f1 : Fin N → Vel d → ℝ) : Prop :=
  let n1 := fun k ↦ numberDensity (f1 k)
  let u1 := fun k ↦ bulkVelocity (m k) (f1 k)
  let T1 := fun k ↦ temperature d (m k) (f1 k)
  ∀ i : Fin N, ∀ v : Vel d,
    (f1 i v - f0 i v) / dt = ∑ j : Fin N,
      lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j) *
        linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v

theorem isKineticBEStep_iff (d N : ℕ) (dt : ℝ) (m : Fin N → ℝ)
    (lam1 α β γ : Fin N → Fin N → ℝ) (f0 f1 : Fin N → Vel d → ℝ) :
    IsKineticBEStep d N dt m lam1 α β γ f0 f1 ↔
      let n1 := fun k ↦ numberDensity (f1 k)
      let u1 := fun k ↦ bulkVelocity (m k) (f1 k)
      let T1 := fun k ↦ temperature d (m k) (f1 k)
      ∀ i : Fin N, ∀ v : Vel d,
        (f1 i v - f0 i v) / dt = ∑ j : Fin N,
          lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j) *
            linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v := Iff.rfl

/-- Integrating the kinetic Backward Euler step Eq. (40) against `1` implies exact species
density preservation `numberDensity (f1 i) = numberDensity (f0 i)` (Eq. (41a)). -/
theorem kineticBEStep_conserves_density {dt : ℝ} (hdt : dt ≠ 0) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {lam1 α β γ : Fin N → Fin N → ℝ} {f0 f1 : Fin N → Vel d → ℝ}
    (hf0 : ∀ k, IsAdmissibleVelocityDensity d (f0 k))
    (hf1 : ∀ k, IsAdmissibleVelocityDensity d (f1 k))
    (hT1 : ∀ i j, 0 < mixtureTemperature d β γ
      (fun k ↦ bulkVelocity (m k) (f1 k)) (fun k ↦ temperature d (m k) (f1 k)) i j)
    (hstep : IsKineticBEStep d N dt m lam1 α β γ f0 f1) (i : Fin N) :
    numberDensity (f1 i) = numberDensity (f0 i) := by
  let n1 := fun k ↦ numberDensity (f1 k)
  let u1 := fun k ↦ bulkVelocity (m k) (f1 k)
  let T1 := fun k ↦ temperature d (m k) (f1 k)
  have hθ : ∀ j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j) := fun j ↦
    mixtureTheta_def (m i) _ ▸ div_pos (hT1 i j) (hm i)
  have hLHS : ∫ v, (f1 i v - f0 i v) / dt = (numberDensity (f1 i) - numberDensity (f0 i)) / dt := by
    simp_rw [div_eq_inv_mul, integral_const_mul, integral_sub (hf1 i).integrable (hf0 i).integrable,
      ← numberDensity_def]
  have hRHS : ∫ v, ∑ j : Fin N, lam1 i j * mixtureTheta (m i)
      (mixtureTemperature d β γ u1 T1 i j) *
      linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, mixtureMaxwellian_def,
          integral_linearFokkerPlanckOp_eq_zero (hf1 i) (hf1 i).numberDensity_pos (hθ j) _,
          mul_zero]
    · simp only [mixtureMaxwellian_def, linearFokkerPlanckOp_def]
      exact ((hf1 i).hasZeroBoundaryFlux_fpFlux (hf1 i).numberDensity_pos (hθ j)
        (mixtureBulkVelocity α u1 i j)).integrable_div.const_mul _
  have heq : (numberDensity (f1 i) - numberDensity (f0 i)) / dt = 0 := by
    rw [← hLHS, show (fun v ↦ (f1 i v - f0 i v) / dt) = _ from funext (hstep i), hRHS]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp heq).resolve_right hdt)

/-- Moment derivation of Eq. (41) from Eq. (40): integrating `IsKineticBEStep` against
`m_i (1, v, |v|^2)` under the rate-matching algebraic relations yields `numberDensity` conservation
and the full Backward Euler moment system `IsBEMomentStep`. -/
theorem kineticBEStep_implies_beMomentStep (hd : 0 < d) {dt : ℝ} (hdt : dt ≠ 0) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {lam1 α β γ : Fin N → Fin N → ℝ} {f0 f1 : Fin N → Vel d → ℝ}
    (hf0 : ∀ k, IsAdmissibleVelocityDensity d (f0 k))
    (hf1 : ∀ k, IsAdmissibleVelocityDensity d (f1 k))
    (hT1 : ∀ i j, 0 < mixtureTemperature d β γ
      (fun k ↦ bulkVelocity (m k) (f1 k)) (fun k ↦ temperature d (m k) (f1 k)) i j)
    (hδ_rel : let n1 := fun k ↦ numberDensity (f1 k)
      ∀ i j, deltaParam m n1 lam1 α i j = n1 i * lam1 i j * (1 - β i j) * (m i + m j))
    (hγ_rel : let n1 := fun k ↦ numberDensity (f1 k)
      ∀ i j, n1 i * lam1 i j * γ i j = n1 i * lam1 i j * (1 - β i j) * m j)
    (hstep : IsKineticBEStep d N dt m lam1 α β γ f0 f1) :
    let n1 := fun k ↦ numberDensity (f1 k)
    let u0 := fun k ↦ bulkVelocity (m k) (f0 k)
    let u1 := fun k ↦ bulkVelocity (m k) (f1 k)
    let T0 := fun k ↦ temperature d (m k) (f0 k)
    let T1 := fun k ↦ temperature d (m k) (f1 k)
    (∀ i, n1 i = numberDensity (f0 i)) ∧
      IsBEMomentStep d N dt m n1 lam1 u0 u1 T0 T1 α β := by
  intro n1 u0 u1 T0 T1
  have hn_eq : ∀ i, n1 i = numberDensity (f0 i) := fun i ↦
    kineticBEStep_conserves_density hdt hm hf0 hf1 hT1 hstep i
  have hθ : ∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j) := fun i j ↦
    mixtureTheta_def (m i) _ ▸ div_pos (hT1 i j) (hm i)
  have hT1_ne : ∀ i j, mixtureTemperature d β γ u1 T1 i j ≠ 0 := fun i j ↦ (hT1 i j).ne'
  have hu_int (k : Fin N) : ∫ v, (m k * f1 k v) • v = (m k * n1 k) • u1 k := by
    dsimp only [n1, u1]
    rw [bulkVelocity_def, massDensity_def, smul_smul, mul_inv_cancel₀
      (mul_pos (hm k) (hf1 k).numberDensity_pos).ne', one_smul]
  have hu_int0 (k : Fin N) : ∫ v, (m k * f0 k v) • v = (m k * n1 k) • u0 k := by
    dsimp only [u0]
    rw [bulkVelocity_def, massDensity_def, hn_eq k, smul_smul, mul_inv_cancel₀
      (mul_pos (hm k) (hf0 k).numberDensity_pos).ne', one_smul]
  have hmom : ∀ i : Fin N, beMomentumLHS dt m n1 u0 u1 i = beMomentumRHS m n1 lam1 u1 α i := by
    intro i
    have hLHS : ∫ v, (m i * ((f1 i v - f0 i v) / dt)) • v = beMomentumLHS dt m n1 u0 u1 i := by
      have hi1 : Integrable (fun v ↦ (m i * f1 i v) • v) :=
        ((hf1 i).integrable_smul_id.smul (m i)).congr (Filter.Eventually.of_forall fun _ ↦ by
          simp [Pi.smul_apply, mul_smul])
      have hi0 : Integrable (fun v ↦ (m i * f0 i v) • v) :=
        ((hf0 i).integrable_smul_id.smul (m i)).congr (Filter.Eventually.of_forall fun _ ↦ by
          simp [Pi.smul_apply, mul_smul])
      rw [show (fun v ↦ (m i * ((f1 i v - f0 i v) / dt)) • v) = fun v ↦
          dt⁻¹ • ((m i * f1 i v) • v - (m i * f0 i v) • v) from funext fun _ ↦ by
            rw [sub_div, mul_sub, sub_smul, smul_sub, smul_smul, smul_smul]
            congr 2 <;> ring,
        integral_smul, integral_sub hi1 hi0, hu_int i, hu_int0 i, beMomentumLHS_def, ← smul_sub,
        smul_comm]
    have hRHS : ∫ v, (m i * ∑ j : Fin N, lam1 i j * mixtureTheta (m i)
        (mixtureTemperature d β γ u1 T1 i j) *
        linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v) • v =
        beMomentumRHS m n1 lam1 u1 α i := by
      simp_rw [Finset.mul_sum, Finset.sum_smul]
      rw [integral_finsetSum _ fun j _ ↦ ?_]
      · rw [beMomentumRHS_eq_sum_deltaParam]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hid := integral_linearFokkerPlanckOp_smul_id (hf1 i) (hf1 i).numberDensity_pos
          (hθ i j) (hm i).ne' (mixtureBulkVelocity α u1 i j)
        rw [show (fun v ↦ (m i * (lam1 i j * mixtureTheta (m i)
            (mixtureTemperature d β γ u1 T1 i j) * linearFokkerPlanckOp
            (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v)) • v) = fun v ↦
            (lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j)) •
              ((m i * linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j)
                (f1 i) v) • v) from funext fun _ ↦ by rw [smul_smul]; congr 1; ring,
          integral_smul, mixtureMaxwellian_def, hid, smul_smul, massDensity_def, mixtureTheta_def]
        have hc : (lam1 i j * (mixtureTemperature d β γ u1 T1 i j / m i)) *
            (-(m i * numberDensity (f1 i) / (mixtureTemperature d β γ u1 T1 i j / m i))) =
            -(m i * numberDensity (f1 i) * lam1 i j) := by
          field_simp [(hm i).ne', hT1_ne i j]
        rw [hc, show mixtureBulkVelocity α u1 i j = α i j • u1 i + (1 - α i j) • u1 j from rfl,
          show bulkVelocity (m i) (f1 i) - (α i j • u1 i + (1 - α i j) • u1 j) =
            -(1 - α i j) • (u1 j - u1 i) by change u1 i - _ = _; module,
          smul_smul, neg_mul_neg, deltaParam_def]
      · simp_rw [show (fun v ↦ (m i * (lam1 i j * mixtureTheta (m i)
            (mixtureTemperature d β γ u1 T1 i j) * linearFokkerPlanckOp
            (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v)) • v) = fun v ↦
            (m i * (lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j))) •
              (linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v • v) from
            funext fun _ ↦ by rw [smul_smul]; congr 1; ring]
        rw [mixtureMaxwellian_def]; dsimp only [n1]
        exact ((hf1 i).integrable_linearFokkerPlanckOp_smul_id (hf1 i).numberDensity_pos
          (hθ i j) (mixtureBulkVelocity α u1 i j)).smul
          (m i * (lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j)))
    rw [← hLHS, show (fun v ↦ (m i * ((f1 i v - f0 i v) / dt)) • v) = _ from
      funext fun v ↦ by rw [hstep i v], hRHS]
  have hene : ∀ i : Fin N,
      beEnergyLHS d N dt m n1 u0 u1 T0 T1 i = beEnergyRHS d N m n1 lam1 u1 T1 β i := by
    intro i
    have hE1 := kineticEnergyDensity_eq (hm i).ne' hd.ne' (hf1 i).integrable
      (hf1 i).integrable_smul_id (hf1 i).integrable_norm_sq (hf1 i).numberDensity_pos.ne'
    have hE0 := kineticEnergyDensity_eq (hm i).ne' hd.ne' (hf0 i).integrable
      (hf0 i).integrable_smul_id (hf0 i).integrable_norm_sq (hf0 i).numberDensity_pos.ne'
    have h2E1 : ∫ v, m i * ‖v‖ ^ 2 * f1 i v =
        m i * n1 i * ‖u1 i‖ ^ 2 + (d : ℝ) * n1 i * T1 i := by
      rw [kineticEnergyDensity_def, massDensity_def] at hE1; linarith
    have h2E0 : ∫ v, m i * ‖v‖ ^ 2 * f0 i v =
        m i * n1 i * ‖u0 i‖ ^ 2 + (d : ℝ) * n1 i * T0 i := by
      rw [kineticEnergyDensity_def, massDensity_def, ← hn_eq i] at hE0; linarith
    have hi1 : Integrable (fun v ↦ m i * ‖v‖ ^ 2 * f1 i v) :=
      ((hf1 i).integrable_norm_sq.const_mul (m i)).congr (Filter.Eventually.of_forall fun _ ↦ by
        ring)
    have hi0 : Integrable (fun v ↦ m i * ‖v‖ ^ 2 * f0 i v) :=
      ((hf0 i).integrable_norm_sq.const_mul (m i)).congr (Filter.Eventually.of_forall fun _ ↦ by
        ring)
    have hLHS : ∫ v, m i * ‖v‖ ^ 2 * ((f1 i v - f0 i v) / dt) =
        beEnergyLHS d N dt m n1 u0 u1 T0 T1 i := by
      rw [show (fun v ↦ m i * ‖v‖ ^ 2 * ((f1 i v - f0 i v) / dt)) = fun v ↦
          dt⁻¹ * (m i * ‖v‖ ^ 2 * f1 i v - m i * ‖v‖ ^ 2 * f0 i v) from funext fun _ ↦ by ring,
        integral_const_mul, integral_sub hi1 hi0, h2E1, h2E0, beEnergyLHS_def]
      field_simp [hdt]; ring
    have hRHS : ∫ v, m i * ‖v‖ ^ 2 * ∑ j : Fin N, lam1 i j * mixtureTheta (m i)
        (mixtureTemperature d β γ u1 T1 i j) *
        linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v =
        beEnergyRHS d N m n1 lam1 u1 T1 β i := by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ ↦ ?_]
      · rw [beEnergyRHS_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hid2 := integral_norm_sq_mul_linearFokkerPlanckOp (hf1 i) hd.ne'
          (hf1 i).numberDensity_pos (hθ i j) (hm i).ne' (mixtureBulkVelocity α u1 i j)
        rw [show (fun v ↦ m i * ‖v‖ ^ 2 * (lam1 i j * mixtureTheta (m i)
            (mixtureTemperature d β γ u1 T1 i j) * linearFokkerPlanckOp
            (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v)) = fun v ↦
            (2 * lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j)) *
              ((m i * (‖v‖ ^ 2 / 2)) * linearFokkerPlanckOp
                (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v) from funext fun _ ↦ by ring,
          integral_const_mul, mixtureMaxwellian_def, hid2, massDensity_def, mixtureTheta_def,
          show mixtureBulkVelocity α u1 i j = α i j • u1 i + (1 - α i j) • u1 j from rfl,
          show u1 i - (α i j • u1 i + (1 - α i j) • u1 j) = -(1 - α i j) • (u1 j - u1 i) by
            module,
          real_inner_smul_right]
        have hδ := hδ_rel i j; have hγ := hγ_rel i j
        dsimp only at hδ hγ; rw [deltaParam_def] at hδ
        have hnorm : ‖u1 i - u1 j‖ ^ 2 = ‖u1 i‖ ^ 2 - 2 * ⟪u1 i, u1 j⟫ + ‖u1 j‖ ^ 2 := by
          rw [norm_sub_sq_real]
        have halg : 2 * lam1 i j * (mixtureTemperature d β γ u1 T1 i j / m i) *
            (-(m i * n1 i * (-(1 - α i j) * ⟪u1 i, u1 j - u1 i⟫)) /
              (mixtureTemperature d β γ u1 T1 i j / m i) -
              (d : ℝ) * (m i * n1 i) * (T1 i / m i - mixtureTemperature d β γ u1 T1 i j / m i) /
                (mixtureTemperature d β γ u1 T1 i j / m i)) =
            2 * (d : ℝ) * (n1 i * lam1 i j * (1 - β i j) * (T1 j - T1 i)) +
            2 * (n1 i * lam1 i j * (1 - β i j) *
              (m j * (‖u1 j‖ ^ 2 - ⟪u1 i, u1 j⟫) - m i * (‖u1 i‖ ^ 2 - ⟪u1 i, u1 j⟫))) := by
          have hTij : mixtureTemperature d β γ u1 T1 i j =
              β i j * T1 i + (1 - β i j) * T1 j + (1 / (d : ℝ)) * γ i j * ‖u1 i - u1 j‖ ^ 2 :=
            mixtureTemperature_def ..
          calc _ = 2 * (d : ℝ) * n1 i * lam1 i j * (1 - β i j) * (T1 j - T1 i) +
              2 * (m i * n1 i * lam1 i j * (1 - α i j) * ⟪u1 i, u1 j - u1 i⟫ +
                n1 i * lam1 i j * γ i j * ‖u1 i - u1 j‖ ^ 2) := by
                have hstep1 : 2 * lam1 i j * (mixtureTemperature d β γ u1 T1 i j / m i) *
                    (-(m i * n1 i * (-(1 - α i j) * ⟪u1 i, u1 j - u1 i⟫)) /
                      (mixtureTemperature d β γ u1 T1 i j / m i) -
                      (d : ℝ) * (m i * n1 i) *
                        (T1 i / m i - mixtureTemperature d β γ u1 T1 i j / m i) /
                        (mixtureTemperature d β γ u1 T1 i j / m i)) =
                    2 * lam1 i j * (-(m i * n1 i * (-(1 - α i j) * ⟪u1 i, u1 j - u1 i⟫)) -
                      (d : ℝ) * (m i * n1 i) *
                        (T1 i / m i - mixtureTemperature d β γ u1 T1 i j / m i)) := by
                  field_simp [(hm i).ne', hT1_ne i j]
                rw [hstep1, hTij]
                field_simp [Nat.cast_ne_zero.mpr hd.ne', (hm i).ne']
                ring
            _ = _ := by
                rw [hδ, hγ, inner_sub_right, real_inner_self_eq_norm_sq, hnorm]; ring
        exact halg
      · simp_rw [show (fun v ↦ m i * ‖v‖ ^ 2 * (lam1 i j * mixtureTheta (m i)
            (mixtureTemperature d β γ u1 T1 i j) * linearFokkerPlanckOp
            (mixtureMaxwellian n1 m u1 T1 α β γ i j) (f1 i) v)) = fun v ↦
            (m i * (lam1 i j * mixtureTheta (m i) (mixtureTemperature d β γ u1 T1 i j))) *
              (‖v‖ ^ 2 * linearFokkerPlanckOp (mixtureMaxwellian n1 m u1 T1 α β γ i j)
                (f1 i) v) from funext fun _ ↦ by ring]
        rw [mixtureMaxwellian_def]
        exact ((hf1 i).integrable_norm_sq_linearFokkerPlanckOp (hf1 i).numberDensity_pos
          (hθ i j) (mixtureBulkVelocity α u1 i j)).const_mul _
    rw [← hLHS, show (fun v ↦ m i * ‖v‖ ^ 2 * ((f1 i v - f0 i v) / dt)) = _ from
      funext fun v ↦ by rw [hstep i v], hRHS]
  exact ⟨hn_eq, (isBEMomentStep_iff ..).mpr ⟨hmom, hene⟩⟩

end KineticBackwardEuler

/-! ### 4. Section 7 Plasma Relaxation Benchmarks (Test 1 and Test 2) -/

section NumericalExamples

private lemma norm_single_zero_eq {x : ℝ} : ‖single (0 : Fin 1) x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp

private lemma section7_initial_moments (m : Fin 2 → ℝ) (hm0 : m 0 ≠ 0) (hm1 : m 1 ≠ 0) :
    let u0_val : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0.5 else -0.25
    let θ0_val : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0.25 else 0.125
    let f0 : Fin 2 → Vel 1 → ℝ := fun i ↦
      maxwellian 1 (single (0 : Fin 1) (u0_val i)) (θ0_val i)
    (∀ i, IsAdmissibleVelocityDensity 1 (f0 i)) ∧
    (∀ i, numberDensity (f0 i) = 1) ∧
    (∀ i, bulkVelocity (m i) (f0 i) = single (0 : Fin 1) (u0_val i)) ∧
    (∀ i, temperature 1 (m i) (f0 i) = m i * θ0_val i) := by
  intro u0_val θ0_val f0
  have hθ : ∀ i, 0 < θ0_val i := fun i ↦ by fin_cases i <;> norm_num [θ0_val]
  have hm : ∀ i, m i ≠ 0 := fun i ↦ by fin_cases i; exacts [hm0, hm1]
  have hmom (i : Fin 2) :=
    moments_maxwellian (d := 1) one_pos (hm i) (hθ i) one_ne_zero (single (0 : Fin 1) (u0_val i))
  exact ⟨fun i ↦ isAdmissibleVelocityDensity_maxwellian one_pos (hθ i) _,
    fun i ↦ (hmom i).1, fun i ↦ (hmom i).2.1, fun i ↦ (hmom i).2.2.1⟩

/-- Section 7 Test 1 (`m_1 = m_2 = 1`, `κ_{i,j} = 2`, `[-4, 4]`, `N_v = 80`, `Δt = 0.2`):
admissible initial Maxwellian densities with exact equilibrium moments `u^∞ = 1/8 = 0.125` and
`T^∞ = 21/64 = 0.328125`, satisfied threshold `μ_{i,j} = 1 ≤ κ_{i,j}`, physical admissibility,
symmetry, rate matching, and invertible mass-conserving `80 × 80` implicit update matrix. -/
theorem section7_test1_equalMass :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let logLambda : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let kappa : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let u0_val : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0.5 else -0.25
    let θ0_val : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0.25 else 0.125
    let f0 : Fin 2 → Vel 1 → ℝ := fun i ↦
      maxwellian 1 (single (0 : Fin 1) (u0_val i)) (θ0_val i)
    let n := fun i ↦ numberDensity (f0 i)
    let u := fun i ↦ bulkVelocity (m i) (f0 i)
    let T := fun i ↦ temperature 1 (m i) (f0 i)
    let xi := coulombXi 1 logLambda q m n T
    let lam := proposedCollisionFreq n kappa xi
    let α := matchedAlpha m n xi lam
    let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    let coeff : Fin 2 → Fin 2 → ℝ := fun i j ↦
      lam i j * mixtureTheta (m i) (mixtureTemperature 1 β γ u T i j)
    let Mvals : Fin 2 → Fin 80 → ℝ := fun j k ↦
      discreteMaxwellian1D (n 0) ((mixtureBulkVelocity α u 0 j) 0)
        (mixtureTheta (m 0) (mixtureTemperature 1 β γ u T 0 j)) 4 80 k
    (∀ i, IsAdmissibleVelocityDensity 1 (f0 i)) ∧
    equilibriumVelocity m f0 = single (0 : Fin 1) (1 / 8 : ℝ) ∧
    equilibriumTemperature 1 m f0 = 21 / 64 ∧
    (∀ i j, massThresholdMu m i j = 1 ∧ massThresholdMu m i j ≤ kappa i j) ∧
    (∀ i j, α i j = 1 / 2 ∧ β i j = 3 / 4 ∧ γ i j = 1 / 4) ∧
    IsPhysicallyAdmissibleParams α β γ ∧ IsModelSymmetric m n lam α β γ ∧
    (∀ i j, IsRateMatchedPair 1 m n xi lam α β γ i j) ∧
    cellSize 4 80 = 1 / 10 ∧
    (IsUnit (implicitUpdateMatrix 0.2 (cellSize 4 80) coeff
      (fun _ j ↦ collisionMatrixG (Mvals j)) 0) ∧
     ∀ fPrev fNext : Fin 80 → ℝ,
       implicitUpdateMatrix 0.2 (cellSize 4 80) coeff
         (fun _ j ↦ collisionMatrixG (Mvals j)) 0 *ᵥ fNext = fPrev →
       ∑ k : Fin 80, fNext k = ∑ k : Fin 80, fPrev k) := by
  intro m q logLambda kappa u0_val θ0_val f0 n u T xi lam α β γ coeff Mvals
  obtain ⟨hf_adm, hn_eq, hu_eq, hT_eq⟩ := section7_initial_moments m one_ne_zero one_ne_zero
  change ∀ i, IsAdmissibleVelocityDensity 1 (f0 i) at hf_adm
  change ∀ i, numberDensity (f0 i) = 1 at hn_eq
  change ∀ i, bulkVelocity (m i) (f0 i) = single (0 : Fin 1) (u0_val i) at hu_eq
  change ∀ i, temperature 1 (m i) (f0 i) = m i * θ0_val i at hT_eq
  have hT_val : ∀ i, T i = θ0_val i := fun i ↦ by dsimp only [T]; rw [hT_eq i, one_mul]
  have huinf : equilibriumVelocity m f0 = single (0 : Fin 1) (1 / 8 : ℝ) := by
    rw [equilibriumVelocity_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [massDensity_def, hn_eq, hu_eq, m, one_mul, one_smul]
    ext k; fin_cases k; norm_num [u0_val, EuclideanSpace.single]
  have hTinf : equilibriumTemperature 1 m f0 = 21 / 64 := by
    rw [equilibriumTemperature_def, huinf, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [massDensity_def, hn_eq, hu_eq, hT_eq, m, one_mul, Nat.cast_one,
      norm_single_zero_eq]
    norm_num [u0_val, θ0_val]
  have hm_pos : ∀ i, 0 < m i := fun _ ↦ one_pos
  have hn_pos : ∀ i, 0 < n i := fun i ↦ by dsimp only [n]; rw [hn_eq i]; exact one_pos
  have hT_pos : ∀ i, 0 < T i := fun i ↦ by rw [hT_val i]; fin_cases i <;> norm_num [θ0_val]
  have hμ : ∀ i j, massThresholdMu m i j = 1 ∧ massThresholdMu m i j ≤ kappa i j := fun i j ↦ by
    rw [massThresholdMu_def]; constructor <;> norm_num [m, kappa]
  rcases coulombXi_proposedCollisionFreq_matching one_ne_zero (fun _ _ ↦ rfl)
      (fun _ _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) hm_pos hn_pos hT_pos
      (fun i j ↦ (hμ i j).2) with ⟨hpos, hadm, _, hsym, hmatch⟩
  have hξ_ne : ∀ i j, xi i j ≠ 0 := fun i j ↦ (hpos i j).1.ne'
  have hαβγ : ∀ i j, α i j = 1 / 2 ∧ β i j = 3 / 4 ∧ γ i j = 1 / 4 := fun i j ↦ by
    have hα : α i j = 1 / 2 := by
      dsimp only [α, lam]
      rw [matchedAlpha_proposedCollisionFreq (hn_pos i).ne' (hξ_ne i j) (by norm_num [kappa]),
        (hμ i j).1]; norm_num [kappa]
    have hβ : β i j = 3 / 4 := by
      dsimp only [β, lam]
      rw [matchedBeta_proposedCollisionFreq (hn_pos i).ne' (hξ_ne i j) (by norm_num [kappa])]
      norm_num [kappa]
    have hγ : γ i j = 1 / 4 := by
      dsimp only [γ, α, lam]
      rw [matchedGamma_proposedCollisionFreq (hm_pos i).ne' (hn_pos i).ne' (hξ_ne i j)
        (by norm_num [kappa])]
      norm_num [m, kappa]
    exact ⟨hα, hβ, hγ⟩
  have hcoeff : ∀ i j, 0 ≤ coeff i j := fun i j ↦
    mixtureCoeff_nonneg hm_pos hT_pos (fun r s ↦ (hpos r s).2.le) hadm i j
  have hM : ∀ j k, 0 < Mvals j k := fun j k ↦ discreteMaxwellian1D_pos (hn_pos 0)
    (mixtureTheta_pos_of_admissible one_pos hm_pos hadm hf_adm 0 j) _ 4 k
  have hdv : cellSize 4 80 = 1 / 10 := by rw [cellSize_def]; norm_num
  have hA_unit : IsUnit (implicitUpdateMatrix 0.2 (cellSize 4 80) coeff
      (fun _ j ↦ collisionMatrixG (Mvals j)) 0) :=
    implicitUpdateMatrix_isUnit (by norm_num) (by rw [hdv]; norm_num) (hcoeff 0) hM (fun _ ↦ rfl)
  exact ⟨hf_adm, huinf, hTinf, hμ, hαβγ, hadm, hsym, hmatch 1, hdv, hA_unit,
    fun fPrev fNext hsol ↦ implicitUpdateMatrix_conserves_mass (fun _ ↦ rfl) hsol⟩

/-- Section 7 Test 2 (`m_1 = 2, m_2 = 1`, `κ_{i,j} = 2 max μ = 3`, `[-4, 4]`, `N_v = 80`,
`Δt = 0.2`): admissible initial Maxwellian densities `M_{1, 0.5, 0.25}` and `M_{1, -0.25, 0.125}`
have exact equilibrium velocity `u^∞ = 1/4 = 0.25` and equilibrium temperature `T^∞ = 1/2` (while
matching Figure 2b's plotted initial temperatures `T_1(0) = 0.25`, `T_2(0) = 0.125` gives
`θ_1 = 0.125` and `T^∞ = 3/8 = 0.375`), together with threshold bounds `μ_{i,j} ≤ 3/2 ≤ 3`,
physical admissibility, symmetry, rate matching, and invertible mass-conserving `80 × 80` matrix. -/
theorem section7_test2_massRatio2 :
    let m : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 2 else 1
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let logLambda : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let kappa : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3
    let u0_val : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0.5 else -0.25
    let θ0_val : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0.25 else 0.125
    let f0 : Fin 2 → Vel 1 → ℝ := fun i ↦
      maxwellian 1 (single (0 : Fin 1) (u0_val i)) (θ0_val i)
    let f0_fig2b : Fin 2 → Vel 1 → ℝ := fun i ↦
      maxwellian 1 (single (0 : Fin 1) (u0_val i)) (0.125 : ℝ)
    let n := fun i ↦ numberDensity (f0 i)
    let u := fun i ↦ bulkVelocity (m i) (f0 i)
    let T := fun i ↦ temperature 1 (m i) (f0 i)
    let xi := coulombXi 1 logLambda q m n T
    let lam := proposedCollisionFreq n kappa xi
    let α := matchedAlpha m n xi lam
    let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    let coeff : Fin 2 → Fin 2 → ℝ := fun i j ↦
      lam i j * mixtureTheta (m i) (mixtureTemperature 1 β γ u T i j)
    let Mvals : Fin 2 → Fin 80 → ℝ := fun j k ↦
      discreteMaxwellian1D (n 0) ((mixtureBulkVelocity α u 0 j) 0)
        (mixtureTheta (m 0) (mixtureTemperature 1 β γ u T 0 j)) 4 80 k
    (∀ i, IsAdmissibleVelocityDensity 1 (f0 i)) ∧
    equilibriumVelocity m f0 = single (0 : Fin 1) (1 / 4 : ℝ) ∧
    equilibriumTemperature 1 m f0 = 1 / 2 ∧
    equilibriumTemperature 1 m f0_fig2b = 3 / 8 ∧
    massThresholdMu m 1 0 = 3 / 2 ∧
    (∀ i j, massThresholdMu m i j ≤ 3 / 2 ∧ massThresholdMu m i j ≤ kappa i j) ∧
    IsPhysicallyAdmissibleParams α β γ ∧ IsModelSymmetric m n lam α β γ ∧
    (∀ i j, IsRateMatchedPair 1 m n xi lam α β γ i j) ∧
    (IsUnit (implicitUpdateMatrix 0.2 (cellSize 4 80) coeff
      (fun _ j ↦ collisionMatrixG (Mvals j)) 0) ∧
     ∀ fPrev fNext : Fin 80 → ℝ,
       implicitUpdateMatrix 0.2 (cellSize 4 80) coeff
         (fun _ j ↦ collisionMatrixG (Mvals j)) 0 *ᵥ fNext = fPrev →
       ∑ k : Fin 80, fNext k = ∑ k : Fin 80, fPrev k) := by
  intro m q logLambda kappa u0_val θ0_val f0 f0_fig2b n u T xi lam α β γ coeff Mvals
  obtain ⟨hf_adm, hn_eq, hu_eq, hT_eq⟩ :=
    section7_initial_moments m (by norm_num [m]) (by norm_num [m])
  change ∀ i, IsAdmissibleVelocityDensity 1 (f0 i) at hf_adm
  change ∀ i, numberDensity (f0 i) = 1 at hn_eq
  change ∀ i, bulkVelocity (m i) (f0 i) = single (0 : Fin 1) (u0_val i) at hu_eq
  change ∀ i, temperature 1 (m i) (f0 i) = m i * θ0_val i at hT_eq
  have hT_val : ∀ i, T i = m i * θ0_val i := fun i ↦ hT_eq i
  have huinf : equilibriumVelocity m f0 = single (0 : Fin 1) (1 / 4 : ℝ) := by
    rw [equilibriumVelocity_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [massDensity_def, hn_eq, hu_eq]
    ext k; fin_cases k; norm_num [m, u0_val, EuclideanSpace.single]
  have hTinf : equilibriumTemperature 1 m f0 = 1 / 2 := by
    rw [equilibriumTemperature_def, huinf, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [massDensity_def, hn_eq, hu_eq, hT_eq, Nat.cast_one, norm_single_zero_eq]
    norm_num [m, u0_val, θ0_val]
  have hTinf_fig2b : equilibriumTemperature 1 m f0_fig2b = 3 / 8 := by
    have hmom_b (i : Fin 2) := moments_maxwellian (d := 1) (m := m i) one_pos
      (by fin_cases i <;> norm_num [m]) (by norm_num : (0 : ℝ) < 0.125) one_ne_zero
      (single (0 : Fin 1) (u0_val i))
    have hn_b : ∀ i, numberDensity (f0_fig2b i) = 1 := fun i ↦ (hmom_b i).1
    have hu_b : ∀ i, bulkVelocity (m i) (f0_fig2b i) = single (0 : Fin 1) (u0_val i) :=
      fun i ↦ (hmom_b i).2.1
    have hT_b : ∀ i, temperature 1 (m i) (f0_fig2b i) = m i * (0.125 : ℝ) :=
      fun i ↦ (hmom_b i).2.2.1
    have huinf_b : equilibriumVelocity m f0_fig2b = single (0 : Fin 1) (1 / 4 : ℝ) := by
      rw [equilibriumVelocity_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [massDensity_def, hn_b, hu_b]
      ext k; fin_cases k; norm_num [m, u0_val, EuclideanSpace.single]
    rw [equilibriumTemperature_def, huinf_b, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp_rw [massDensity_def, hn_b, hu_b, hT_b, Nat.cast_one, norm_single_zero_eq]
    norm_num [m, u0_val]
  have hm_pos : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hn_pos : ∀ i, 0 < n i := fun i ↦ by dsimp only [n]; rw [hn_eq i]; exact one_pos
  have hT_pos : ∀ i, 0 < T i := fun i ↦ by
    rw [hT_val i]; fin_cases i <;> norm_num [m, θ0_val]
  have hμ21 : massThresholdMu m 1 0 = 3 / 2 := by rw [massThresholdMu_def]; norm_num [m]
  have hμ : ∀ i j, massThresholdMu m i j ≤ 3 / 2 ∧ massThresholdMu m i j ≤ kappa i j :=
    fun i j ↦ by
      rw [massThresholdMu_def]
      fin_cases i <;> fin_cases j <;> constructor <;> norm_num [m, kappa]
  rcases coulombXi_proposedCollisionFreq_matching one_ne_zero (fun _ _ ↦ rfl)
      (fun _ _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) hm_pos hn_pos hT_pos
      (fun i j ↦ (hμ i j).2) with ⟨hpos, hadm, _, hsym, hmatch⟩
  have hcoeff : ∀ i j, 0 ≤ coeff i j := fun i j ↦
    mixtureCoeff_nonneg hm_pos hT_pos (fun r s ↦ (hpos r s).2.le) hadm i j
  have hM : ∀ j k, 0 < Mvals j k := fun j k ↦ discreteMaxwellian1D_pos (hn_pos 0)
    (mixtureTheta_pos_of_admissible one_pos hm_pos hadm hf_adm 0 j) _ 4 k
  have hA_unit : IsUnit (implicitUpdateMatrix 0.2 (cellSize 4 80) coeff
      (fun _ j ↦ collisionMatrixG (Mvals j)) 0) :=
    implicitUpdateMatrix_isUnit (by norm_num) (by rw [cellSize_def]; norm_num) (hcoeff 0) hM
      (fun _ ↦ rfl)
  exact ⟨hf_adm, huinf, hTinf, hTinf_fig2b, hμ21, hμ, hadm, hsym, hmatch 1, hA_unit,
    fun fPrev fNext hsol ↦ implicitUpdateMatrix_conserves_mass (fun _ ↦ rfl) hsol⟩

end NumericalExamples
end Papers.arxiv_2404_11775
