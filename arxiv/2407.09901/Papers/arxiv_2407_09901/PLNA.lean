module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2407_09901.Defs
public import Papers.arxiv_2407_09901.EliminationLyapunov
public import Papers.arxiv_2407_09901.LinearPeriodicSDE
public import TauCeti.Probability.Distributions.MultivariateLogNormal.Basic
public import TauCeti.Probability.Distributions.MultivariateLogNormal.PDF

import PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability
import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Periodic Log-Normal Approximation (PLNA)

This module formalizes Section 4 (`Periodic log-normal approximation (PLNA)`) of
`arXiv:2407.09901` under standard Lean axioms, building on `Defs`, `EliminationLyapunov`,
`PeriodicCovariance`, and `LinearPeriodicSDE`:

1. **Log-Itô formula (`(4.1)`)**: `plna_log_ito_formula` derives the localized multi-Brownian Itô
   process equation for `t ω ↦ Real.log (X t ω i) - ΨStar ε (t : ℝ) i` on the positive orthant.
2. **Spectral diagonalization (`(4.3)`) and PLNA covariances (`(4.4)`, `(4.6)`)**:
   `plnaGramianAt`, `plnaGramianAtPeriod`, `PLNASpectralData`, `exists_plnaSpectralData`,
   `plnaRotMonodromy`, `plnaInitCov`, `plnaCov`, and `plnaSpectralLowerBound`.
3. **Theorem 4.1 (, Algorithm 3, `(4.6)`--`(4.10)`)**:
   `thm4_1_initCov_solves_lyapunov`, `thm4_1_cov_periodic`, `thm4_1_quad_lower_bound` (using the
   exact product history vector `elimHistoryVec`), `thm4_1_logNormal_sps`, and the unconditional
   product-space witness `thm4_1_exists_logNormal_sps` with
   `TauCeti.Probability.multivariateLogNormalMeasure` laws and positive Lebesgue densities
   `TauCeti.Probability.multivariateLogNormalPDF` on `posOrthant n`.
4. **Theorem 4.2 (, Algorithm 4)**: `plnaAuxCov`, `plnaAuxLowerBound`,
   `thm4_2_aux_domination`, and `thm4_2_quad_lower_bound`.
5. **Proposition 4.1**: `prop4_1_autonomous` reduces autonomous `(f₀, g₀)` systems
   to the constant equilibrium `Ψ*`, constant `(D*, Λ*)`, differential continuous Lyapunov
   equation, and stationary `infiniteControllabilityGramian` under `D*.IsHurwitzStable`.
6. **Corollary 4.1**: `cor4_1_of_thm4_1`, `cor4_1_of_thm4_2`, `cor4_1`, and
   `cor4_1_logNormal_hasPDF` establish strict positive definiteness `Σ^d_ε(t).PosDef` (`t ≥ 0`) and
   positive multivariate log-normal density under any of the four repaired rank conditions.

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Eq. `(4.1)`: `plna_log_ito_formula`.
  - Eqs. `(4.2)`--`(4.6)`: `plnaGramianAt`, `plnaGramianAtPeriod`, `PLNASpectralData`,
    `exists_plnaSpectralData`, `plnaRotMonodromy`, `plnaInitCov`, `plnaCov`,
    `plnaSpectralLowerBound`.
  - Theorem 4.1 (, Algorithm 3, Eqs. `(4.6)`--`(4.10)`):
    `thm4_1_initCov_solves_lyapunov`, `thm4_1_cov_periodic`, `thm4_1_quad_lower_bound`,
    `thm4_1_logNormal_sps`, `thm4_1_exists_logNormal_sps`.
  - Theorem 4.2 (, Algorithm 4): `plnaAuxCov`, `plnaAuxLowerBound`,
    `thm4_2_aux_domination`, `thm4_2_quad_lower_bound`.
  - Proposition 4.1: `prop4_1_autonomous`.
  - Corollary 4.1: `cor4_1_of_thm4_1`, `cor4_1_of_thm4_2`, `cor4_1`,
    `cor4_1_logNormal_hasPDF`.

## Formalization Notes

- Theorems 4.1 and 4.2 write `\sum_{i=0}^{j-1}` instead of `\prod_{i=0}^{j-1}` in the history
  vectors `\mathbf{H}_{[3]\mu_k, j}` and `\mathbf{H}_{[4]\overline{\mu}_k, j}`;
  `thm4_1_quad_lower_bound` and `thm4_2_quad_lower_bound` formalize the exact matrix product via
  `elimHistoryVec`.
- Condition `(2)` of Corollary 4.1 writes `\overline{\delta}_{k_3} = n` instead of
  `\delta_{k_3} = n`; `cor4_1_of_thm4_1` and `cor4_1` formalize the repaired condition
  `∃ k₃ : Fin sd.ω, sd.δ k₃ = n`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2407_09901

/-! ### 1. Log-Itô Formula `(4.1)` on the Positive Orthant -/

section LogItoFormula

variable {n N : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
  {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}

private lemma isMultiLocalItoProcess_logOrbit
    (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε_lt : ENNReal.ofReal ε < ε₀)
    (hcont_ode : Continuous fun t : ℝ ↦ logMeanODEField f g ε t (ΨStar ε t)) (i : Fin n) :
    IsMultiLocalItoProcess (κ := Fin N)
      (fun t _ ↦ ΨStar ε (t : ℝ) i) (fun _ ↦ ΨStar ε 0 i)
      (fun t _ ↦ logMeanODEField f g ε (t : ℝ) (ΨStar ε (t : ℝ)) i) (fun _ _ _ ↦ 0) := by
  let P := multiWienerMeasure (Fin N)
  let ψ : ℝ → ℝ := fun t ↦ ΨStar ε t i
  let ψ' : ℝ → ℝ := fun t ↦ logMeanODEField f g ε t (ΨStar ε t) i
  have hsol := hA.log_orbit_sol ε hε₀ hε_lt
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ψ (ψ' t) (Set.Ici 0) t := fun t ht ↦ by
    let π : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    exact π.hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDerivWithinAt t ht)
  have hψ_contOn : ContinuousOn ψ (Set.Ici 0) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hψ_cont : Continuous fun t : ℝ≥0 ↦ ψ (t : ℝ) :=
    hψ_contOn.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hψ'_cont : Continuous ψ' := (continuous_apply i).comp hcont_ode
  have hψ'_int : ∀ T : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ ψ' (s : ℝ)) (Set.Ioc 0 T) nnvolume :=
    fun T ↦ ((hψ'_cont.comp NNReal.continuous_coe).continuousOn (s := Set.Icc 0 T))
      |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine ⟨StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hψ_cont), .of_forall fun _ ↦ hψ_cont,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hψ'_cont.comp NNReal.continuous_coe),
    .of_forall fun _ T ↦ hψ'_int T,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  have hzero_int : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiWienerLocalItoIntegral (fun (_ : Fin N) _ _ ↦ (0 : ℝ)) t ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun j : Fin N ↦
      (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin N) j).localItoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord j))] with ω hω t
    exact Finset.sum_eq_zero fun j _ ↦ hω j t
  filter_upwards [hzero_int] with ω hω t
  rw [hω t, add_zero]
  have hint_eq :
      ∫ s in Set.Ioc 0 t, ψ' (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), ψ' r := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
      ext s; simp [Set.mem_Ioc]
    have hmap : ∫ s in Set.Ioc (0 : ℝ≥0) t, ψ' (s : ℝ) ∂nnvolume =
        ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), ψ' u ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
      rw [← hpre, setIntegral_map measurableSet_Ioc hψ'_cont.aestronglyMeasurable
        NNReal.continuous_coe.measurable.aemeasurable]
    rw [hmap, map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      (Set.inter_eq_left (s := Set.Ioc (0 : ℝ) (t : ℝ)) (t := Set.Ici 0)).mpr
        fun _ hr ↦ hr.1.le,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
  have hftc : ∫ r in (0 : ℝ)..(t : ℝ), ψ' r = ψ (t : ℝ) - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
      (hψ_contOn.mono fun r hr ↦ hr.1)
      (fun r hr ↦ (hderiv r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
      (hψ'_cont.intervalIntegrable 0 (t : ℝ))
  rw [hint_eq, hftc]
  dsimp only [ψ]
  ring

/-- **Log-Itô formula `(4.1)`**: under `PLNAAssumption`, if `X` solves `(1.2)` in `posOrthant n`
almost surely with measurable coefficients `(f, g)` and continuous drift along `ΨStar ε`, then
`Real.log (X t ω i) - ΨStar ε (t : ℝ) i` is a localized multi-Brownian Itô process with drift
`logKolmogorovDrift f g ε (t : ℝ) (X t ω) i - logKolmogorovDrift f g ε (t : ℝ) (vecExp (ΨStar ε
(t : ℝ))) i` and diffusions `j ↦ Real.sqrt ε * g (t : ℝ) (X t ω) i j`. -/
theorem plna_log_ito_formula
    (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε_lt : ENNReal.ofReal ε < ε₀)
    {x₀ : Fin n → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ)}
    (hX : IsWienerSDESol f (kolmogorovNoiseMatrix g) ε x₀ X)
    (hX_pos : ∀ᵐ ω ∂multiWienerMeasure (Fin N), ∀ t : ℝ≥0, X t ω ∈ posOrthant n)
    (hf_meas : ∀ i : Fin n, Measurable fun p : ℝ × (Fin n → ℝ) ↦ f p.1 p.2 i)
    (hg_meas : ∀ (i : Fin n) (j : Fin N), Measurable fun p : ℝ × (Fin n → ℝ) ↦ g p.1 p.2 i j)
    (hcont_ode : Continuous fun t : ℝ ↦ logMeanODEField f g ε t (ΨStar ε t)) :
    ∀ i : Fin n, IsMultiLocalItoProcess
      (fun t ω ↦ Real.log (X t ω i) - ΨStar ε (t : ℝ) i)
      (fun _ ↦ Real.log (x₀ i) - ΨStar ε 0 i)
      (fun t ω ↦ logKolmogorovDrift f g ε (t : ℝ) (X t ω) i -
        logKolmogorovDrift f g ε (t : ℝ) (vecExp (ΨStar ε (t : ℝ))) i)
      (fun j t ω ↦ Real.sqrt ε * g (t : ℝ) (X t ω) i j) := by
  intro i
  let P := multiWienerMeasure (Fin N)
  let ℱ := multiWienerFiltration (Fin N)
  have hXi : IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun _ ↦ x₀ i)
      (fun t ω ↦ f (t : ℝ) (X t ω) i)
      (fun j t ω ↦ Real.sqrt ε * kolmogorovNoiseMatrix g (t : ℝ) (X t ω) i j) :=
    (isWienerSDESol_iff.mp hX) i
  have hXi_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω i ∈ Set.Ioi (0 : ℝ) :=
    hX_pos.mono fun ω hω t ↦ (mem_posOrthant_iff.mp (hω t)) i
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Set.Ioi (0 : ℝ)) :=
    (Real.contDiffOn_log (n := 2)).mono fun _ (hx : 0 < _) ↦ hx.ne'
  have hlogX := hXi.comp_contDiffOn isOpen_Ioi hlog_cd Real.measurable_log hXi_pos
  have hsub := hlogX.sub (isMultiLocalItoProcess_logOrbit hA hε₀ hε_lt hcont_ode i)
  let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin N)) := ℱ.predictable
  have hX_m : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin N) ↦ X p.1 p.2) :=
    measurable_pi_iff.mpr fun k ↦ ((isWienerSDESol_iff.mp hX) k).isStronglyPredictable_X.measurable
  have hpair_m : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin N) ↦ ((p.1 : ℝ), X p.1 p.2)) :=
    (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).prodMk hX_m
  have hf_pred : IsStronglyPredictable ℱ (fun t ω ↦ f (t : ℝ) (X t ω) i) :=
    ((hf_meas i).comp hpair_m).stronglyMeasurable
  have hg_pred (j : Fin N) : IsStronglyPredictable ℱ (fun t ω ↦ g (t : ℝ) (X t ω) i j) :=
    ((hg_meas i j).comp hpair_m).stronglyMeasurable
  have hF_pred :
      IsStronglyPredictable ℱ (fun t ω ↦ logKolmogorovDrift f g ε (t : ℝ) (X t ω) i) := by
    have h1 : IsStronglyPredictable ℱ (fun t ω ↦ f (t : ℝ) (X t ω) i / X t ω i) :=
      (hf_pred.measurable.div
        ((isWienerSDESol_iff.mp hX) i).isStronglyPredictable_X.measurable).stronglyMeasurable
    have h2 : IsStronglyPredictable ℱ
        (fun t ω ↦ (ε / 2) * ∑ j : Fin N, (g (t : ℝ) (X t ω) i j) ^ 2) := by
      refine IsStronglyPredictable.const_mul ?_ (ε / 2)
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun (t : ℝ≥0) ω ↦ ∑ j : Fin N, (g (t : ℝ) (X t ω) i j) ^ 2) =
          ∑ j : Fin N, Function.uncurry (fun (t : ℝ≥0) ω ↦ (g (t : ℝ) (X t ω) i j) ^ 2) by
        ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ (hg_pred j).pow 2
    have hsubF : IsStronglyPredictable ℱ
        (fun t ω ↦ f (t : ℝ) (X t ω) i / X t ω i -
          (ε / 2) * ∑ j : Fin N, (g (t : ℝ) (X t ω) i j) ^ 2) := h1.sub h2
    simpa only [logKolmogorovDrift_def] using hsubF
  have hFstar_pred : IsStronglyPredictable ℱ
      (fun t (_ : MultiWienerSpace (Fin N)) ↦
        logKolmogorovDrift f g ε (t : ℝ) (vecExp (ΨStar ε (t : ℝ))) i) := by
    have hcont : Continuous fun t : ℝ ↦
        logKolmogorovDrift f g ε t (vecExp (ΨStar ε t)) i := by
      have hfn : (fun t : ℝ ↦ logKolmogorovDrift f g ε t (vecExp (ΨStar ε t)) i) =
          fun t : ℝ ↦ logMeanODEField f g ε t (ΨStar ε t) i := by
        ext t; rw [logMeanODEField_eq_logKolmogorovDrift]
      rw [hfn]
      exact (continuous_apply i).comp hcont_ode
    exact StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hcont.comp NNReal.continuous_coe)
  have hd_log : ∀ x : ℝ, 0 < x →
      deriv Real.log x = x⁻¹ ∧ deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := fun x hx ↦ by
    have hd1 : deriv Real.log = Inv.inv := funext Real.deriv_log
    have hd2 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    exact ⟨by rw [hd1], by rw [hd1]; exact hd2.deriv⟩
  refine hsub.congr_ae hsub.isStronglyPredictable_X (hF_pred.sub hFstar_pred)
    (fun j ↦ (hg_pred j).const_mul (Real.sqrt ε))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun T ↦ hXi_pos.mono fun ω hω ↦ .of_forall fun s ↦ ?_)
    (fun j T ↦ hXi_pos.mono fun ω hω ↦ .of_forall fun s ↦ ?_)
  · dsimp only [Pi.sub_apply]
    obtain ⟨hd1, hd2⟩ := hd_log (X s ω i) (hω s)
    have hxi_ne : X s ω i ≠ 0 := (hω s).ne'
    have heq2 : logKolmogorovDrift f g ε (s : ℝ) (vecExp (ΨStar ε (s : ℝ))) i =
        logMeanODEField f g ε (s : ℝ) (ΨStar ε (s : ℝ)) i := by
      rw [logMeanODEField_eq_logKolmogorovDrift]
    rw [hd1, hd2, heq2, logKolmogorovDrift_apply]
    have hsum_sq :
        ∑ k : Fin N, (Real.sqrt ε * kolmogorovNoiseMatrix g (s : ℝ) (X s ω) i k) ^ 2 =
          ε * (X s ω i) ^ 2 * ∑ k : Fin N, (g (s : ℝ) (X s ω) i k) ^ 2 := by
      simp_rw [kolmogorovNoiseMatrix_apply, mul_pow, Real.sq_sqrt hε₀, ← mul_assoc]
      rw [← Finset.mul_sum]
    rw [hsum_sq]
    field_simp [hxi_ne]
    ring
  · obtain ⟨hd1, _⟩ := hd_log (X s ω i) (hω s)
    have hxi_ne : X s ω i ≠ 0 := (hω s).ne'
    rw [hd1, kolmogorovNoiseMatrix_apply, sub_zero]
    field_simp [hxi_ne]

end LogItoFormula

/-! ### 2. Spectral Diagonalization `(4.3)` and PLNA Covariances `(4.4)`, `(4.6)` -/

section SpectralAndCovariances

variable {n N : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
  {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}

/-- Integrated PLNA diffusion Gramian `\Upsilon(t) = \Phi_{D^\star}(t) G(t) \Phi_{D^\star}(t)^\top`
at time `t`. -/
def plnaGramianAt (_hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar) (ε t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let DStar := plnaLogJacobian f g ε (ΨStar ε)
  let ΛStar := plnaLogNoiseMatrix g (ΨStar ε)
  fundamentalMatrix DStar t * diffusionGramian DStar ΛStar t * (fundamentalMatrix DStar t)ᵀ

theorem plnaGramianAt_def (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar) (ε t : ℝ) :
    plnaGramianAt hA ε t =
      fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) t *
        diffusionGramian (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε)) t *
        (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) t)ᵀ := by rfl

@[simp, grind =]
theorem plnaGramianAt_apply (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar) (ε t : ℝ) (i j : Fin n) :
    plnaGramianAt hA ε t i j =
      (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) t *
        diffusionGramian (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε)) t *
        (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) t)ᵀ) i j := by rfl

/-- PLNA diffusion Gramian `\Upsilon(\theta)` at one period `θ`. -/
def plnaGramianAtPeriod (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  plnaGramianAt hA ε θ

theorem plnaGramianAtPeriod_def (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar) (ε : ℝ) :
    plnaGramianAtPeriod hA ε = plnaGramianAt hA ε θ := by rfl

@[simp, grind =]
theorem plnaGramianAtPeriod_apply (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar) (ε : ℝ) (i j : Fin n) :
    plnaGramianAtPeriod hA ε i j = plnaGramianAt hA ε θ i j := by rfl

theorem posSemidef_plnaGramianAt (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε t : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀) (ht : 0 ≤ t) :
    (plnaGramianAt hA ε t).PosSemidef := by
  rw [plnaGramianAt_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_diffusionGramian (hA.continuous_logJacobian ε hε_pos hε₁ hε_lt)
    (hA.continuous_logNoise ε hε_pos hε₁ hε_lt) ht).mul_mul_conjTranspose_same _

theorem posSemidef_plnaGramianAtPeriod (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀) :
    (plnaGramianAtPeriod hA ε).PosSemidef :=
  posSemidef_plnaGramianAt hA hε_pos hε₁ hε_lt hA.period_pos.le

/-- Spectral diagonalization `(4.3)` and Algorithm 3 elimination chain data for `\Upsilon(\theta)`
and `A_{[3]} = \mathcal{H}_\epsilon \Phi_{D^\star}(\theta) \mathcal{H}_\epsilon^\top`. -/
structure PLNASpectralData (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀) where
  /-- Orthogonal diagonalizing matrix `\mathcal{H}_\epsilon`. -/
  ℋ : Matrix (Fin n) (Fin n) ℝ
  /-- Spectral rank `\omega = \mathrm{rank}(\Upsilon(\theta)) \le n`. -/
  ω : ℕ
  /-- Dimension bound `\omega \le n`. -/
  hω : ω ≤ n
  /-- Strictly increasing active eigenvalue indices `\mu_k \in \mathrm{Fin}\,n`. -/
  μ : Fin ω → Fin n
  /-- Positive eigenvalues `\lambda_k^\oplus > 0` of `\Upsilon(\theta)`. -/
  lam : Fin ω → ℝ
  /-- Right orthogonality `\mathcal{H}_\epsilon \mathcal{H}_\epsilon^\top = I_n`. -/
  orth_right : ℋ * ℋᵀ = 1
  /-- Left orthogonality `\mathcal{H}_\epsilon^\top \mathcal{H}_\epsilon = I_n`. -/
  orth_left : ℋᵀ * ℋ = 1
  /-- Strict monotonicity `\mu_i < \mu_j` for `i < j`. -/
  strictMono_μ : StrictMono μ
  /-- Positivity of active eigenvalues `\lambda_k^\oplus > 0`. -/
  lam_pos : ∀ k : Fin ω, 0 < lam k
  /-- Spectral decomposition `(4.3)`: `\mathcal{H}_\epsilon \Upsilon(\theta)
  \mathcal{H}_\epsilon^\top = \sum_{k=1}^{\omega} \lambda_k^\oplus \amalg_{n, \mu_k}`. -/
  spec_eq : ℋ * plnaGramianAtPeriod hA ε * ℋᵀ = ∑ k : Fin ω, lam k • diagUnit n (μ k)
  /-- Stopping ranks `\delta_k` for each channel `k : Fin \omega`. -/
  δ : Fin ω → ℕ
  /-- Pivot row sequences `\varsigma_k` for each channel `k : Fin \omega`. -/
  ς : Fin ω → ℕ → Fin n
  /-- Admissible elimination pivot chain `(δ k, ς k)` on `A_{[3]}` starting at `μ k`. -/
  pivotChain : ∀ k : Fin ω,
    IsElimPivotChain (ℋ * fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ * ℋᵀ)
      (μ k) (δ k) (ς k)

/-- Existence of spectral diagonalization and canonical elimination data `(4.3)` under
`PLNAAssumption`. -/
theorem exists_plnaSpectralData (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀) :
    Nonempty (PLNASpectralData hA hε_pos hε₁ hε_lt) := by
  obtain ⟨ℋ, ω, hω, μ, lam, hR, hL, hmono, hlam, hspec⟩ :=
    exists_orthogonal_diagUnit_diffusionGramian
      (hA.continuous_logJacobian ε hε_pos hε₁ hε_lt)
      (hA.continuous_logNoise ε hε_pos hε₁ hε_lt) hA.period_pos.le
  let A3 := ℋ * fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ * ℋᵀ
  exact ⟨⟨ℋ, ω, hω, μ, lam, hR, hL, hmono, hlam, hspec,
    fun k ↦ canonicalElimEta A3 (μ k), fun k ↦ canonicalElimNu A3 (μ k),
    fun k ↦ canonicalElim_isElimPivotChain A3 (μ k)⟩⟩

/-- Rotated monodromy matrix `A_{[3]} = \mathcal{H}_\epsilon \Phi_{D^\star}(\theta)
\mathcal{H}_\epsilon^\top`. -/
def plnaRotMonodromy {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) : Matrix (Fin n) (Fin n) ℝ :=
  sd.ℋ * fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ * sd.ℋᵀ

theorem plnaRotMonodromy_def {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    plnaRotMonodromy sd =
      sd.ℋ * fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ * sd.ℋᵀ := by rfl

@[simp, grind =]
theorem plnaRotMonodromy_apply {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (i j : Fin n) :
    plnaRotMonodromy sd i j =
      (sd.ℋ * fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ * sd.ℋᵀ) i j := by rfl

theorem PLNASpectralData.pivotChain_rot {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (k : Fin sd.ω) :
    IsElimPivotChain (plnaRotMonodromy sd) (sd.μ k) (sd.δ k) (sd.ς k) := by
  rw [plnaRotMonodromy_def]
  exact sd.pivotChain k

private lemma isUnit_of_orth {H : Matrix (Fin n) (Fin n) ℝ}
    (hR : H * Hᵀ = 1) (hL : Hᵀ * H = 1) : IsUnit H ∧ H⁻¹ = Hᵀ := by
  have hu : IsUnit H := ⟨⟨H, Hᵀ, hR, hL⟩, rfl⟩
  exact ⟨hu, Matrix.inv_eq_right_inv hR⟩

theorem plnaRotMonodromy_contracting {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    IsContractingInvertible (plnaRotMonodromy sd) := by
  obtain ⟨hu, hinv⟩ := isUnit_of_orth sd.orth_right sd.orth_left
  rw [plnaRotMonodromy_def, ← hinv]
  exact (hA.monodromy_contracting ε hε_pos hε₁ hε_lt).conj hu

/-- Initial PLNA covariance `\Sigma^d_\epsilon(0)` defined by `(4.6)`. -/
def plnaInitCov {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) : Matrix (Fin n) (Fin n) ℝ :=
  ε • (sd.ℋᵀ *
    (∑ k : Fin sd.ω, sd.lam k •
      elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k) (sd.pivotChain_rot k)) * sd.ℋ)

theorem plnaInitCov_def {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    plnaInitCov sd =
      ε • (sd.ℋᵀ *
        (∑ k : Fin sd.ω, sd.lam k •
          elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k)
            (sd.pivotChain_rot k)) * sd.ℋ) := by rfl

@[simp, grind =]
theorem plnaInitCov_apply {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (i j : Fin n) :
    plnaInitCov sd i j =
      (ε • (sd.ℋᵀ *
        (∑ k : Fin sd.ω, sd.lam k •
          elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k)
            (sd.pivotChain_rot k)) * sd.ℋ)) i j := by rfl

/-- Time-dependent PLNA periodic covariance `\Sigma^d_\epsilon(t)`. -/
def plnaCov {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  periodicCovariance (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε))
    (plnaInitCov sd) ε t

theorem plnaCov_def {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (t : ℝ) :
    plnaCov sd t =
      periodicCovariance (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε))
        (plnaInitCov sd) ε t := by rfl

@[simp, grind =]
theorem plnaCov_apply {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (t : ℝ) (i j : Fin n) :
    plnaCov sd t i j =
      periodicCovariance (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε))
        (plnaInitCov sd) ε t i j := by rfl

theorem plnaCov_zero {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    plnaCov sd 0 = plnaInitCov sd := by
  rw [plnaCov_def sd, periodicCovariance_zero]

theorem plnaCov_eq_add_eps_gramian {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) (t : ℝ) :
    plnaCov sd t =
      fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) t * plnaInitCov sd *
          (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) t)ᵀ +
        ε • plnaGramianAt hA ε t := by
  rw [plnaCov_def sd, periodicCovariance_def, plnaGramianAt_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Positive spectral lower-bound constant `\varrho_\epsilon` from Theorem 4.1 (`ε` fallback when
`sd.ω = 0`). -/
def plnaSpectralLowerBound {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) : ℝ :=
  if hω : 0 < sd.ω then
    elimWeightedLowerBound hω (plnaRotMonodromy_contracting sd) sd.μ (fun k ↦ ε * sd.lam k)
      sd.pivotChain_rot
  else ε

theorem plnaSpectralLowerBound_def {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    plnaSpectralLowerBound sd =
      if hω : 0 < sd.ω then
        elimWeightedLowerBound hω (plnaRotMonodromy_contracting sd) sd.μ (fun k ↦ ε * sd.lam k)
          sd.pivotChain_rot
      else ε := by rfl

theorem plnaSpectralLowerBound_pos {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    0 < plnaSpectralLowerBound sd := by
  rw [plnaSpectralLowerBound_def]
  split_ifs with hω
  · exact elimWeightedLowerBound_pos hω (plnaRotMonodromy_contracting sd) sd.μ
      (fun k ↦ mul_pos hε_pos (sd.lam_pos k)) sd.pivotChain_rot
  · exact hε_pos

end SpectralAndCovariances

/-! ### 3. Theorem 4.1 (, Algorithm 3, `(4.6)`--`(4.10)`) -/

section Theorem4_1

variable {n N : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
  {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}

private lemma discreteLyapunovOp_finsetSum {m ι : Type*} [Fintype m] (s : Finset ι)
    (B : ι → Matrix m m ℝ) (A : Matrix m m ℝ) (C : ι → Matrix m m ℝ) :
    discreteLyapunovOp (∑ k ∈ s, B k) A (∑ k ∈ s, C k) =
      ∑ k ∈ s, discreteLyapunovOp (B k) A (C k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteLyapunovOp_def]
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha, discreteLyapunovOp_add, ih]

private lemma plnaInitCov_eq_conj_weighted {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    plnaInitCov sd =
      sd.ℋᵀ *
        (∑ k : Fin sd.ω, (ε * sd.lam k) •
          elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k) (sd.pivotChain_rot k)) *
        sd.ℋ := by
  rw [plnaInitCov_def, ← Matrix.smul_mul, ← Matrix.mul_smul, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]

/-- **Theorem 4.1 (, Lyapunov characterization)**: `plnaInitCov sd` is the unique
solution to the periodic discrete Lyapunov equation `(4.4)`, and is symmetric and positive
semidefinite. -/
theorem thm4_1_initCov_solves_lyapunov {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    let DStar := plnaLogJacobian f g ε (ΨStar ε)
    discreteLyapunovOp (plnaInitCov sd) (fundamentalMatrix DStar θ)
        (ε • plnaGramianAtPeriod hA ε) = 0 ∧
      (∀ S : Matrix (Fin n) (Fin n) ℝ,
        discreteLyapunovOp S (fundamentalMatrix DStar θ) (ε • plnaGramianAtPeriod hA ε) = 0 →
          S = plnaInitCov sd) ∧
      (plnaInitCov sd).IsSymm ∧ (plnaInitCov sd).PosSemidef := by
  dsimp only
  let DStar := plnaLogJacobian f g ε (ΨStar ε)
  let Φθ := fundamentalMatrix DStar θ
  let A3 := plnaRotMonodromy sd
  have hΦ_contr := hA.monodromy_contracting ε hε_pos hε₁ hε_lt
  have hHt_unit : IsUnit sd.ℋᵀ := ⟨⟨sd.ℋᵀ, sd.ℋ, sd.orth_left, sd.orth_right⟩, rfl⟩
  have hHt_inv : sd.ℋᵀ⁻¹ = sd.ℋ := Matrix.inv_eq_right_inv sd.orth_left
  have hS_sum_lyap :
      discreteLyapunovOp
        (∑ k : Fin sd.ω, sd.lam k •
          elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k) (sd.pivotChain_rot k))
        A3 (∑ k : Fin sd.ω, sd.lam k • diagUnit n (sd.μ k)) = 0 := by
    rw [discreteLyapunovOp_finsetSum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [discreteLyapunovOp_smul,
        discreteLyapunovOp_elimSolMatrix_eq_zero (plnaRotMonodromy_contracting sd) (sd.μ k)
          (sd.pivotChain_rot k), smul_zero]
  have hconj :
      sd.ℋᵀ * discreteLyapunovOp
        (∑ k : Fin sd.ω, sd.lam k •
          elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k) (sd.pivotChain_rot k))
        A3 (∑ k : Fin sd.ω, sd.lam k • diagUnit n (sd.μ k)) * sd.ℋ =
      discreteLyapunovOp
        (sd.ℋᵀ *
          (∑ k : Fin sd.ω, sd.lam k •
            elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k)
              (sd.pivotChain_rot k)) * sd.ℋ)
        Φθ (plnaGramianAtPeriod hA ε) := by
    have h1 := discreteLyapunovOp_conj (M := sd.ℋᵀ)
      (B := ∑ k : Fin sd.ω, sd.lam k •
        elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k) (sd.pivotChain_rot k))
      (A := A3) (C := ∑ k : Fin sd.ω, sd.lam k • diagUnit n (sd.μ k)) hHt_unit
    rw [Matrix.transpose_transpose, hHt_inv] at h1
    have hA_back : sd.ℋᵀ * A3 * sd.ℋ = Φθ := by
      dsimp only [A3]
      rw [plnaRotMonodromy_def]
      calc sd.ℋᵀ * (sd.ℋ * Φθ * sd.ℋᵀ) * sd.ℋ
          = (sd.ℋᵀ * sd.ℋ) * Φθ * (sd.ℋᵀ * sd.ℋ) := by simp only [Matrix.mul_assoc]
        _ = Φθ := by rw [sd.orth_left, Matrix.one_mul, Matrix.mul_one]
    have hC_back : sd.ℋᵀ * (∑ k : Fin sd.ω, sd.lam k • diagUnit n (sd.μ k)) * sd.ℋ =
        plnaGramianAtPeriod hA ε := by
      rw [← sd.spec_eq]
      calc sd.ℋᵀ * (sd.ℋ * plnaGramianAtPeriod hA ε * sd.ℋᵀ) * sd.ℋ
          = (sd.ℋᵀ * sd.ℋ) * plnaGramianAtPeriod hA ε * (sd.ℋᵀ * sd.ℋ) := by
            simp only [Matrix.mul_assoc]
        _ = plnaGramianAtPeriod hA ε := by rw [sd.orth_left, Matrix.one_mul, Matrix.mul_one]
    rwa [hA_back, hC_back] at h1
  have hlyap : discreteLyapunovOp (plnaInitCov sd) Φθ (ε • plnaGramianAtPeriod hA ε) = 0 := by
    rw [plnaInitCov_def, discreteLyapunovOp_smul, ← hconj, hS_sum_lyap, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero]
  have huniq : ∀ S : Matrix (Fin n) (Fin n) ℝ,
      discreteLyapunovOp S Φθ (ε • plnaGramianAtPeriod hA ε) = 0 → S = plnaInitCov sd := by
    intro S hS
    have hsol := lemma2_1_barraud_general
      (Matrix.IsSchurStable.forall_spectrum_mul_ne_one hΦ_contr.isSchurStable)
      (ε • plnaGramianAtPeriod hA ε)
    exact hsol.unique hS hlyap
  have hpsd : (plnaInitCov sd).PosSemidef := by
    have hsum_psd : (∑ k : Fin sd.ω, sd.lam k •
        elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k)
          (sd.pivotChain_rot k)).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun k _ ↦
        (elimSolMatrix_posSemidef (plnaRotMonodromy_contracting sd) (sd.μ k)
          (sd.pivotChain_rot k)).smul (sd.lam_pos k).le
    have hconj_psd : (sd.ℋᵀ * (∑ k : Fin sd.ω, sd.lam k •
        elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k)
          (sd.pivotChain_rot k)) * sd.ℋ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        hsum_psd.mul_mul_conjTranspose_same sd.ℋᵀ
    rw [plnaInitCov_def]
    exact hconj_psd.smul hε_pos.le
  exact ⟨hlyap, huniq, (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian).eq, hpsd⟩

/-- **Theorem 4.1 (, covariance periodicity and symmetry/PSD)**: `plnaCov sd` is
`θ`-periodic, symmetric for all `t`, and positive semidefinite for `t ≥ 0`. -/
theorem thm4_1_cov_periodic {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    (∀ t : ℝ, plnaCov sd (t + θ) = plnaCov sd t) ∧
      (∀ t : ℝ, (plnaCov sd t).IsSymm) ∧
      (∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosSemidef) := by
  have hC := hA.continuous_logJacobian ε hε_pos hε₁ hε_lt
  have hΓ := hA.continuous_logNoise ε hε_pos hε₁ hε_lt
  have hCper := hA.periodic_logJacobian hε_pos.le hε_lt
  have hΓper := hA.periodic_logNoise hε_pos.le hε_lt
  obtain ⟨hlyap, _, hsymm, hpsd⟩ := thm4_1_initCov_solves_lyapunov sd
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [plnaCov_def, plnaCov_def]
    exact periodicCovariance_add_period hC hΓ hCper hΓper hlyap t
  · rw [plnaCov_def]
    exact isSymm_periodicCovariance hC hΓ hsymm ε t
  · rw [plnaCov_def]
    exact posSemidef_periodicCovariance hC hΓ hpsd hε_pos.le ht

/-- **Theorem 4.1 (, quadratic lower bound `(4.7)`)**: using the exact matrix product
`elimHistoryVec` (`\prod_{i=0}^{j-1}`), `X ⬝ᵥ (plnaInitCov sd *ᵥ X)` is bounded below by
`plnaSpectralLowerBound sd` times the sum of squared history diagonal entries. -/
theorem thm4_1_quad_lower_bound {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    0 < plnaSpectralLowerBound sd ∧
      ∀ X : Fin n → ℝ,
        let Y := sd.ℋ *ᵥ X
        plnaSpectralLowerBound sd * ∑ k : Fin sd.ω, ((Y (sd.μ k)) ^ 2 +
          ∑ r ∈ (Finset.Ico 1 (sd.δ k)).attach,
            (elimHistoryVec (plnaRotMonodromy sd) (sd.μ k) (sd.ς k) Y (r.1 + 1)
              ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (sd.pivotChain k).le_n⟩) ^ 2) ≤
          X ⬝ᵥ (plnaInitCov sd *ᵥ X) := by
  refine ⟨plnaSpectralLowerBound_pos sd, fun X ↦ ?_⟩
  by_cases hω : 0 < sd.ω
  · have hw := weightedElimSum_quad_and_posDef hω (plnaRotMonodromy_contracting sd) sd.μ
      (fun k ↦ mul_pos hε_pos (sd.lam_pos k)) sd.pivotChain_rot
      (S_aux := 0) Matrix.PosSemidef.zero sd.orth_right sd.orth_left
    have hlb : plnaSpectralLowerBound sd =
        elimWeightedLowerBound hω (plnaRotMonodromy_contracting sd) sd.μ
          (fun k ↦ ε * sd.lam k) sd.pivotChain_rot := by
      simp [plnaSpectralLowerBound_def, hω]
    have hcov : plnaInitCov sd =
        sd.ℋᵀ * (∑ k : Fin sd.ω, (ε * sd.lam k) •
          elimSolMatrix (plnaRotMonodromy_contracting sd) (sd.μ k) (sd.pivotChain_rot k) + 0) *
          sd.ℋ := by
      rw [add_zero]; exact plnaInitCov_eq_conj_weighted sd
    rw [hlb, hcov]
    exact hw.2.1 X
  · have hω0 : sd.ω = 0 := Nat.eq_zero_of_not_pos hω
    have : IsEmpty (Fin sd.ω) := hω0 ▸ Fin.isEmpty
    have hsum0 : ∑ k : Fin sd.ω, ((sd.ℋ *ᵥ X) (sd.μ k) ^ 2 +
        ∑ r ∈ (Finset.Ico 1 (sd.δ k)).attach,
          (elimHistoryVec (plnaRotMonodromy sd) (sd.μ k) (sd.ς k) (sd.ℋ *ᵥ X) (r.1 + 1)
            ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2
              (sd.pivotChain k).le_n⟩) ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (IsEmpty.false k).elim
    dsimp only
    rw [hsum0, mul_zero]
    simpa only [star_trivial] using
      (thm4_1_initCov_solves_lyapunov sd).2.2.2.dotProduct_mulVec_nonneg X

/-- **Theorem 4.1 (, log-normal approximate SPSD on any filtered space)**: given any
filtered independent pre-Brownian motion `(ℱ, W, P)` and initial Gaussian state `Y₀ ~ N(0,
\Sigma^d_\epsilon(0))`, the exponentiated linearized solution
`Xtilde t ω = exp(\Psi^\star_\epsilon(t) + Y_\epsilon(t, \omega))` has law
`multivariateLogNormalMeasure (\Psi^\star_\epsilon(t)) (\Sigma^d_\epsilon(t))`, is `θ`-periodic
in distribution, stays in `posOrthant n`, and when `\Sigma^d_\epsilon(t)` is positive definite
admits a Lebesgue density equal a.e. to `multivariateLogNormalPDF`, strictly positive on
`posOrthant n`. -/
theorem thm4_1_logNormal_sps {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j : Fin N, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {Y₀ : Ω → Fin n → ℝ} (hY₀ : Measurable[ℱ 0] Y₀)
    (hY₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Y₀ ω)) (multivariateGaussian 0 (plnaInitCov sd)) P) :
    let DStar := plnaLogJacobian f g ε (ΨStar ε)
    let ΛStar := plnaLogNoiseMatrix g (ΨStar ε)
    let Xtilde : ℝ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      WithLp.toLp 2 (vecExp (ΨStar ε t + linearPeriodicSDESol hW DStar ΛStar Y₀ ε t ω))
    (∀ t : ℝ, 0 ≤ t →
      HasLaw (Xtilde t)
        (multivariateLogNormalMeasure (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t)) P) ∧
      IsPeriodicInDist P Xtilde θ ∧
      (∀ (t : ℝ) (ω : Ω), (Xtilde t ω).ofLp ∈ posOrthant n) ∧
      (∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosDef →
        HasPDF (Xtilde t) P ∧ pdf (Xtilde t) P =ᵐ[volume]
          multivariateLogNormalPDF (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), 0 < multivariateLogNormalPDF
          (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t) x ↔ x.ofLp ∈ posOrthant n) := by
  dsimp only
  let DStar := plnaLogJacobian f g ε (ΨStar ε)
  let ΛStar := plnaLogNoiseMatrix g (ΨStar ε)
  let Xtilde : ℝ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    WithLp.toLp 2 (vecExp (ΨStar ε t + linearPeriodicSDESol hW DStar ΛStar Y₀ ε t ω))
  have hC := hA.continuous_logJacobian ε hε_pos hε₁ hε_lt
  have hΓ := hA.continuous_logNoise ε hε_pos hε₁ hε_lt
  have hS₀_psd := (thm4_1_initCov_solves_lyapunov sd).2.2.2
  have hlaw : ∀ t : ℝ, 0 ≤ t →
      HasLaw (Xtilde t)
        (multivariateLogNormalMeasure (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t)) P := by
    intro t ht
    have hlin := hasLaw_const_add_linearPeriodicSDESol hW hc hC hΓ hY₀ hS₀_psd hY₀_law
      (ΨStar ε t) hε_pos.le ht
    have hmean :
        (WithLp.toLp 2 (ΨStar ε t + fundamentalMatrix DStar t *ᵥ
          (0 : EuclideanSpace ℝ (Fin n)).ofLp) : EuclideanSpace ℝ (Fin n)) =
          WithLp.toLp 2 (ΨStar ε t) := by
      simp
    rw [hmean, ← plnaCov_def sd t] at hlin
    exact (hasLaw_exp_multivariateGaussian hlin).congr
      (.of_forall fun ω ↦ by ext i; simp [Xtilde, DStar, ΛStar, vecExp_apply])
  have hper : IsPeriodicInDist P Xtilde θ := by
    rw [isPeriodicInDist_iff]
    intro t ht
    have h1 := (hlaw (t + θ) (add_nonneg ht hA.period_pos.le)).map_eq
    have h2 := (hlaw t ht).map_eq
    have hΨ := (hA.log_orbit_sol ε hε_pos.le hε_lt).periodic t
    have hcov := (thm4_1_cov_periodic sd).1 t
    rw [h1, h2, hΨ, hcov]
  refine ⟨hlaw, hper, fun t ω ↦ vecExp_mem_posOrthant _, fun t ht hpos ↦ ?_⟩
  have hlt := hlaw t ht
  exact ⟨hasPDF_of_hasLaw_multivariateLogNormalMeasure hpos hlt,
    pdf_eq_multivariateLogNormalPDF_of_hasLaw_multivariateLogNormalMeasure hpos hlt,
    fun x ↦ (multivariateLogNormalPDF_pos_iff
      (WithLp.toLp 2 (ΨStar ε t)) hpos.det_pos x).trans (by simp [mem_posOrthant_iff])⟩

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω' β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'} (hg : MeasurePreserving g μ ν)
    {f : ι → Ω' → β} (hf_ind : iIndepFun f ν) (hf_meas : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf_ind ⊢
  intro S E hE
  have hinter : (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' E i) = g ⁻¹' (⋂ i ∈ S, f i ⁻¹' E i) := by
    ext ω; simp
  have hmeas : MeasurableSet (⋂ i ∈ S, f i ⁻¹' E i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf_meas i (hE i hi)
  rw [hinter, hg.measure_preimage hmeas.nullMeasurableSet, hf_ind S hE]
  exact Finset.prod_congr rfl fun i hi ↦
    (hg.measure_preimage (hf_meas i (hE i hi)).nullMeasurableSet).symm

private lemma indep_comap_snd_sup_fst {Ω₁ Ω₂ : Type*}
    {A B : MeasurableSpace Ω₂} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hA : A ≤ m₂) (hB : B ≤ m₂) (hind : Indep A B ν) :
    Indep (A.comap Prod.snd) (m₁.comap Prod.fst ⊔ B.comap Prod.snd) (μ.prod ν) := by
  let S₁ : Set (Set (Ω₁ × Ω₂)) := {E | ∃ F : Set Ω₂, MeasurableSet[A] F ∧ E = Set.univ ×ˢ F}
  let S₂ : Set (Set (Ω₁ × Ω₂)) :=
    {E | ∃ (C : Set Ω₁) (F : Set Ω₂), MeasurableSet C ∧ MeasurableSet[B] F ∧ E = C ×ˢ F}
  have hpi₁ : IsPiSystem S₁ := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ _
    exact ⟨F₁ ∩ F₂, hF₁.inter hF₂, by ext p; simp⟩
  have hpi₂ : IsPiSystem S₂ := by
    rintro _ ⟨C₁, F₁, hC₁, hF₁, rfl⟩ _ ⟨C₂, F₂, hC₂, hF₂, rfl⟩ _
    exact ⟨C₁ ∩ C₂, F₁ ∩ F₂, hC₁.inter hC₂, hF₁.inter hF₂, by ext p; simp; tauto⟩
  have hgen₁ : A.comap Prod.snd = MeasurableSpace.generateFrom S₁ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨F, hF, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨F, hF, by ext p; simp⟩
    · rintro _ ⟨F, hF, rfl⟩
      exact ⟨F, hF, by ext p; simp⟩
  have hgen₂ : m₁.comap Prod.fst ⊔ B.comap Prod.snd = MeasurableSpace.generateFrom S₂ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨C, hC, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨C, Set.univ, hC, MeasurableSet.univ, by ext p; simp⟩
    · rintro _ ⟨F, hF, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, F, MeasurableSet.univ, hF, by ext p; simp⟩
    · rintro _ ⟨C, F, hC, hF, rfl⟩
      rw [show C ×ˢ F = (Prod.fst ⁻¹' C) ∩ (Prod.snd ⁻¹' F) by ext p; simp]
      exact MeasurableSet.inter
        (le_sup_left (a := m₁.comap Prod.fst) (b := B.comap Prod.snd) _ ⟨C, hC, rfl⟩)
        (le_sup_right (a := m₁.comap Prod.fst) (b := B.comap Prod.snd) _ ⟨F, hF, rfl⟩)
  refine IndepSets.indep ((MeasurableSpace.comap_mono hA).trans measurable_snd.comap_le)
    (sup_le measurable_fst.comap_le ((MeasurableSpace.comap_mono hB).trans measurable_snd.comap_le))
    hpi₁ hpi₂ hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨E, hE, rfl⟩ ⟨C, F, hC, hF, rfl⟩
  have hinter : (Set.univ ×ˢ E) ∩ (C ×ˢ F) = C ×ˢ (E ∩ F) := by ext p; simp; tauto
  rw [hinter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, (Indep_iff _ _ _).mp hind E F hE hF]
  ring

private def plnaProdFiltration (n N : ℕ) :
    Filtration ℝ≥0
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N))) where
  seq s :=
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap Prod.fst ⊔
      (multiWienerFiltration (Fin N) s).comap Prod.snd
  mono' _ _ hst :=
    sup_le_sup_left (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin N)).mono hst)) _
  le' s :=
    sup_le measurable_fst.comap_le
      ((MeasurableSpace.comap_mono ((multiWienerFiltration (Fin N)).le s)).trans
        measurable_snd.comap_le)

private lemma plnaProdFiltration_apply (n N : ℕ) (s : ℝ≥0) :
    plnaProdFiltration n N s =
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap Prod.fst ⊔
        (multiWienerFiltration (Fin N) s).comap Prod.snd := rfl

private lemma isFilteredIndepPreBrownian_plnaProd (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    IsFilteredIndepPreBrownian (plnaProdFiltration n N)
      (fun j t (p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) ↦
        multiWienerCoord j t p.2)
      ((multivariateGaussian 0 S₀).prod (multiWienerMeasure (Fin N))) := by
  let P : Measure (EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) :=
    (multivariateGaussian 0 S₀).prod (multiWienerMeasure (Fin N))
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hpre : ∀ j : Fin N,
      IsPreBrownianReal (fun t p ↦ multiWienerCoord j t p.2) P := fun j ↦
    ⟨fun I ↦ ((isFilteredPreBrownianReal_multiWienerCoord (κ := Fin N) j).hasLaw I).comp
      measurePreserving_snd.hasLaw⟩
  have had : ∀ j : Fin N,
      Adapted (plnaProdFiltration n N) (fun t p ↦ multiWienerCoord j t p.2) := fun j s ↦
    ((adapted_multiWienerCoord (κ := Fin N) j s).comp (comap_measurable Prod.snd)).mono
      le_sup_right le_rfl
  refine ⟨hP_prob, hpre, had, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · refine iIndepFun_comp_measurePreserving measurePreserving_snd
      (iIndepFun_sub_multiWienerCoord (κ := Fin N) (s := s) (t := t)) fun j ↦ ?_
    exact ((adapted_multiWienerCoord j t).mono ((multiWienerFiltration (Fin N)).le t) le_rfl).sub
      ((adapted_multiWienerCoord j s).mono ((multiWienerFiltration (Fin N)).le s) le_rfl)
  · have hA_le : MeasurableSpace.comap
        (fun ω j ↦ multiWienerCoord j t ω - multiWienerCoord j s ω) inferInstance ≤
        (inferInstance : MeasurableSpace (MultiWienerSpace (Fin N))) := by
      refine (measurable_pi_iff.mpr fun j ↦ ?_).comap_le
      exact ((adapted_multiWienerCoord j t).mono ((multiWienerFiltration (Fin N)).le t) le_rfl).sub
        ((adapted_multiWienerCoord j s).mono ((multiWienerFiltration (Fin N)).le s) le_rfl)
    have hA_sub : MeasurableSpace.comap
        (fun ω j ↦ multiWienerCoord j t ω - multiWienerCoord j s ω) inferInstance ≤
        ⨆ j : Fin N, MeasurableSpace.comap
          (multiWienerCoord j t - multiWienerCoord j s) inferInstance := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      exact iSup_mono fun j ↦ by rw [MeasurableSpace.comap_comp]; exact le_rfl
    have hindA := indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) hA_sub
    have hcomap : MeasurableSpace.comap
        (fun (p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) (j : Fin N) ↦
          multiWienerCoord j t p.2 - multiWienerCoord j s p.2) inferInstance =
        (MeasurableSpace.comap
          (fun ω j ↦ multiWienerCoord j t ω - multiWienerCoord j s ω) inferInstance).comap
            Prod.snd := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hcomap, plnaProdFiltration_apply]
    exact indep_comap_snd_sup_fst (μ := multivariateGaussian 0 S₀)
      (ν := multiWienerMeasure (Fin N)) hA_le ((multiWienerFiltration (Fin N)).le s) hindA

/-- **Theorem 4.1 (, unconditional product-space witness)**: on the concrete product
space `(EuclideanSpace ℝ (Fin n)) × MultiWienerSpace (Fin N)` with measure
`(multivariateGaussian 0 (plnaInitCov sd)).prod (multiWienerMeasure (Fin N))`, there exist a
filtration `ℱ`, an `ℱ`-filtered independent pre-Brownian motion `W`, and an `ℱ 0`-measurable
initial Gaussian vector `Y₀ ~ N(0, plnaInitCov sd)` whose log-normal PLNA approximation `Xtilde`
has law `multivariateLogNormalMeasure (\Psi^\star_\epsilon(t)) (\Sigma^d_\epsilon(t))`, is
`θ`-periodic in distribution, stays in `posOrthant n`, and whenever `(plnaCov sd t).PosDef` admits
the positive Lebesgue density `multivariateLogNormalPDF`. -/
theorem thm4_1_exists_logNormal_sps {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    let Ω := EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)
    let P : Measure Ω :=
      (multivariateGaussian 0 (plnaInitCov sd)).prod (multiWienerMeasure (Fin N))
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Fin N → ℝ≥0 → Ω → ℝ) (Y₀ : Ω → Fin n → ℝ)
      (hW : IsFilteredIndepPreBrownian ℱ W P)
      (hc : ∀ j : Fin N, ∀ᵐ ω ∂P, Continuous (W j · ω)),
      Measurable[ℱ 0] Y₀ ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (Y₀ ω)) (multivariateGaussian 0 (plnaInitCov sd)) P ∧
      let Xtilde : ℝ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
        WithLp.toLp 2 (vecExp (ΨStar ε t + linearPeriodicSDESol hW
          (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε)) Y₀ ε t ω))
      (∀ t : ℝ, 0 ≤ t →
        HasLaw (Xtilde t)
          (multivariateLogNormalMeasure (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t)) P) ∧
        IsPeriodicInDist P Xtilde θ ∧
        (∀ (t : ℝ) (ω : Ω), (Xtilde t ω).ofLp ∈ posOrthant n) ∧
        (∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosDef →
          HasPDF (Xtilde t) P ∧ pdf (Xtilde t) P =ᵐ[volume]
            multivariateLogNormalPDF (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t) ∧
          ∀ x : EuclideanSpace ℝ (Fin n), 0 < multivariateLogNormalPDF
            (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t) x ↔ x.ofLp ∈ posOrthant n) := by
  dsimp only
  let ℱ := plnaProdFiltration n N
  let W : Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) → ℝ :=
    fun j t p ↦ multiWienerCoord j t p.2
  let Y₀ : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) → Fin n → ℝ := fun p ↦ p.1.ofLp
  let hW := isFilteredIndepPreBrownian_plnaProd n N (plnaInitCov sd)
  have hc : ∀ j : Fin N,
      ∀ᵐ p ∂((multivariateGaussian 0 (plnaInitCov sd)).prod (multiWienerMeasure (Fin N))),
        Continuous (W j · p) :=
    fun j ↦ .of_forall fun p ↦ continuous_multiWienerCoord j p.2
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := by fun_prop
  have hY₀_meas : Measurable[ℱ 0] Y₀ :=
    (hofLp.measurable.comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
  have hY₀_law : HasLaw (fun p ↦ WithLp.toLp 2 (Y₀ p)) (multivariateGaussian 0 (plnaInitCov sd))
      ((multivariateGaussian 0 (plnaInitCov sd)).prod (multiWienerMeasure (Fin N))) :=
    measurePreserving_fst.hasLaw
  exact ⟨ℱ, W, Y₀, hW, hc, hY₀_meas, hY₀_law, thm4_1_logNormal_sps sd hW hc hY₀_meas hY₀_law⟩

end Theorem4_1

/-! ### 4. Theorem 4.2 (, Algorithm 4) -/

section Theorem4_2

variable {n N ωBar : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
  {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}

/-- Auxiliary residual Stein covariance `\Sigma_{\mathrm{aux}}` in Theorem 4.2 (`(3.45)`). -/
def plnaAuxCov (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    (ε lamBar : ℝ) (μBar : Fin ωBar → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let Φθ := fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ
  let Qrem := plnaGramianAtPeriod hA ε - lamBar • ∑ k : Fin ωBar, diagUnit n (μBar k)
  ε • Matrix.steinSeries Φθᵀ Qrem

theorem plnaAuxCov_def (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    (ε lamBar : ℝ) (μBar : Fin ωBar → Fin n) :
    plnaAuxCov hA ε lamBar μBar =
      ε • Matrix.steinSeries (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)ᵀ
        (plnaGramianAtPeriod hA ε - lamBar • ∑ k : Fin ωBar, diagUnit n (μBar k)) := by rfl

/-- Positive lower-bound constant `\overline{\varrho}_\epsilon` in Theorem 4.2 (`ε * lamBar`
fallback when `ωBar = 0`). -/
def plnaAuxLowerBound (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀)
    (lamBar : ℝ) (μBar : Fin ωBar → Fin n) {δBar : Fin ωBar → ℕ}
    {ςBar : Fin ωBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ωBar,
      IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
        (μBar k) (δBar k) (ςBar k)) : ℝ :=
  if hω : 0 < ωBar then
    elimWeightedLowerBound hω (hA.monodromy_contracting ε hε_pos hε₁ hε_lt) μBar
      (fun _ ↦ ε * lamBar) hvalBar
  else ε * lamBar

theorem plnaAuxLowerBound_def (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀)
    (lamBar : ℝ) (μBar : Fin ωBar → Fin n) {δBar : Fin ωBar → ℕ}
    {ςBar : Fin ωBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ωBar,
      IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
        (μBar k) (δBar k) (ςBar k)) :
    plnaAuxLowerBound hA hε_pos hε₁ hε_lt lamBar μBar hvalBar =
      if hω : 0 < ωBar then
        elimWeightedLowerBound hω (hA.monodromy_contracting ε hε_pos hε₁ hε_lt) μBar
          (fun _ ↦ ε * lamBar) hvalBar
      else ε * lamBar := by rfl

theorem plnaAuxLowerBound_pos (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε_pos : 0 < ε) (hε₁ : ε < ε₁) (hε_lt : ENNReal.ofReal ε < ε₀)
    {lamBar : ℝ} (hlamBar : 0 < lamBar) (μBar : Fin ωBar → Fin n) {δBar : Fin ωBar → ℕ}
    {ςBar : Fin ωBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ωBar,
      IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
        (μBar k) (δBar k) (ςBar k)) :
    0 < plnaAuxLowerBound hA hε_pos hε₁ hε_lt lamBar μBar hvalBar := by
  rw [plnaAuxLowerBound_def]
  split_ifs with hω
  · exact elimWeightedLowerBound_pos hω (hA.monodromy_contracting ε hε_pos hε₁ hε_lt) μBar
      (fun _ ↦ mul_pos hε_pos hlamBar) hvalBar
  · exact mul_pos hε_pos hlamBar

/-- **Theorem 4.2 (, PSD domination)**: under the Loewner lower bound
`\Upsilon(\theta) - \lambda_{\vartriangle}^\oplus \sum_k \amalg_{n, \overline{\mu}_k} \succeq 0`,
`plnaInitCov sd` splits as `\sum_k (\epsilon \lambda_{\vartriangle}^\oplus) \widehat{\Sigma}_k +
plnaAuxCov` with `(plnaAuxCov ...).PosSemidef`. -/
theorem thm4_2_aux_domination {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    {lamBar : ℝ} (_hlamBar : 0 < lamBar) (μBar : Fin ωBar → Fin n)
    (hdom : (plnaGramianAtPeriod hA ε - lamBar • ∑ k : Fin ωBar, diagUnit n (μBar k)).PosSemidef)
    {δBar : Fin ωBar → ℕ} {ςBar : Fin ωBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ωBar,
      IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
        (μBar k) (δBar k) (ςBar k)) :
    let hΦ := hA.monodromy_contracting ε hε_pos hε₁ hε_lt
    plnaInitCov sd =
      (∑ k : Fin ωBar, (ε * lamBar) • elimSolMatrix hΦ (μBar k) (hvalBar k)) +
        plnaAuxCov hA ε lamBar μBar ∧
      (plnaAuxCov hA ε lamBar μBar).PosSemidef := by
  dsimp only
  let Φθ := fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ
  let hΦ := hA.monodromy_contracting ε hε_pos hε₁ hε_lt
  let Qrem := plnaGramianAtPeriod hA ε - lamBar • ∑ k : Fin ωBar, diagUnit n (μBar k)
  have hΦt_schur : Φθᵀ.IsSchurStable := hΦ.isSchurStable.transpose
  have haux_psd : (plnaAuxCov hA ε lamBar μBar).PosSemidef := by
    rw [plnaAuxCov_def]
    exact (hΦt_schur.posSemidef_steinSeries hdom).smul hε_pos.le
  have haux_lyap : discreteLyapunovOp (plnaAuxCov hA ε lamBar μBar) Φθ (ε • Qrem) = 0 := by
    rw [plnaAuxCov_def, discreteLyapunovOp_smul]
    rw [(discreteLyapunovOp_eq_zero_iff _ _ _).mpr (hΦt_schur.steinLinearMap_steinSeries Qrem),
      smul_zero]
  have hsum_lyap :
      discreteLyapunovOp
        (∑ k : Fin ωBar, (ε * lamBar) • elimSolMatrix hΦ (μBar k) (hvalBar k)) Φθ
        (∑ k : Fin ωBar, (ε * lamBar) • diagUnit n (μBar k)) = 0 := by
    rw [discreteLyapunovOp_finsetSum Finset.univ]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [discreteLyapunovOp_smul, discreteLyapunovOp_elimSolMatrix_eq_zero hΦ (μBar k) (hvalBar k),
        smul_zero]
  have hcomb_lyap :
      discreteLyapunovOp
        ((∑ k : Fin ωBar, (ε * lamBar) • elimSolMatrix hΦ (μBar k) (hvalBar k)) +
          plnaAuxCov hA ε lamBar μBar)
        Φθ (ε • plnaGramianAtPeriod hA ε) = 0 := by
    have hC_eq : (∑ k : Fin ωBar, (ε * lamBar) • diagUnit n (μBar k)) + ε • Qrem =
        ε • plnaGramianAtPeriod hA ε := by
      dsimp only [Qrem]
      rw [← Finset.smul_sum, smul_sub, ← smul_smul, add_sub_cancel]
    rw [← hC_eq, discreteLyapunovOp_add, hsum_lyap, haux_lyap, add_zero]
  exact ⟨((thm4_1_initCov_solves_lyapunov sd).2.1 _ hcomb_lyap).symm, haux_psd⟩

/-- **Theorem 4.2 (, quadratic lower bound)**: using the exact matrix product
`elimHistoryVec` (`\prod_{i=0}^{j-1}`), `X ⬝ᵥ (plnaInitCov sd *ᵥ X)` is bounded below by
`plnaAuxLowerBound` times the sum of squared history diagonal entries along `(μBar, δBar, ςBar)`. -/
theorem thm4_2_quad_lower_bound {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    {lamBar : ℝ} (hlamBar : 0 < lamBar) (μBar : Fin ωBar → Fin n)
    (hdom : (plnaGramianAtPeriod hA ε - lamBar • ∑ k : Fin ωBar, diagUnit n (μBar k)).PosSemidef)
    {δBar : Fin ωBar → ℕ} {ςBar : Fin ωBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ωBar,
      IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
        (μBar k) (δBar k) (ςBar k)) :
    let Φθ := fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ
    let ρBar := plnaAuxLowerBound hA hε_pos hε₁ hε_lt lamBar μBar hvalBar
    0 < ρBar ∧
      ∀ X : Fin n → ℝ,
        ρBar * ∑ k : Fin ωBar, ((X (μBar k)) ^ 2 +
          ∑ r ∈ (Finset.Ico 1 (δBar k)).attach,
            (elimHistoryVec Φθ (μBar k) (ςBar k) X (r.1 + 1)
              ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hvalBar k).le_n⟩) ^ 2) ≤
          X ⬝ᵥ (plnaInitCov sd *ᵥ X) := by
  dsimp only
  refine ⟨plnaAuxLowerBound_pos hA hε_pos hε₁ hε_lt hlamBar μBar hvalBar, fun X ↦ ?_⟩
  obtain ⟨hsplit, haux⟩ := thm4_2_aux_domination sd hlamBar μBar hdom hvalBar
  by_cases hω : 0 < ωBar
  · have hw := weightedElimSum_quad_and_posDef hω (hA.monodromy_contracting ε hε_pos hε₁ hε_lt)
      μBar (fun _ ↦ mul_pos hε_pos hlamBar) hvalBar haux (G := (1 : Matrix (Fin n) (Fin n) ℝ))
      (by simp) (by simp)
    have hlb : plnaAuxLowerBound hA hε_pos hε₁ hε_lt lamBar μBar hvalBar =
        elimWeightedLowerBound hω (hA.monodromy_contracting ε hε_pos hε₁ hε_lt) μBar
          (fun _ ↦ ε * lamBar) hvalBar := by
      simp [plnaAuxLowerBound_def, hω]
    have hcov : (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((∑ k : Fin ωBar, (ε * lamBar) •
          elimSolMatrix (hA.monodromy_contracting ε hε_pos hε₁ hε_lt) (μBar k) (hvalBar k)) +
          plnaAuxCov hA ε lamBar μBar) * 1 = plnaInitCov sd := by
      simp [← hsplit]
    rw [hlb, ← hcov]
    simpa only [Matrix.one_mulVec] using hw.2.1 X
  · have hω0 : ωBar = 0 := Nat.eq_zero_of_not_pos hω
    have : IsEmpty (Fin ωBar) := hω0 ▸ Fin.isEmpty
    have hsum0 : ∑ k : Fin ωBar, (X (μBar k) ^ 2 +
        ∑ r ∈ (Finset.Ico 1 (δBar k)).attach,
          (elimHistoryVec (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
            (μBar k) (ςBar k) X (r.1 + 1)
            ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hvalBar k).le_n⟩) ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (IsEmpty.false k).elim
    rw [hsum0, mul_zero]
    simpa only [star_trivial] using
      (thm4_1_initCov_solves_lyapunov sd).2.2.2.dotProduct_mulVec_nonneg X

end Theorem4_2

/-! ### 5. Proposition 4.1 (, Autonomous Reduction) -/

section Proposition4_1

/-- **Proposition 4.1**: when `(f, g)` are independent of `t` (`f t = f₀`,
`g t = g₀`), `ΨStar ε` degenerates to the unique constant equilibrium `Ψ*` of `(2.4)`,
`DStar t ≡ D*`, `ΛStar t ≡ Λ*`, `\Sigma^d_\epsilon(t)` solves
`\Im_c(\Sigma^d_\epsilon(t), D^*, \epsilon \Lambda^* (\Lambda^*)^\top - d\Sigma^d_\epsilon(t)/dt)
= 0`, and `\Sigma^d_\epsilon(t)` collapses to the stationary covariance
`\epsilon \int_0^\infty e^{D^* s} \Lambda^* (\Lambda^*)^\top e^{(D^*)^\top s} ds`. -/
theorem prop4_1_autonomous {n N : ℕ}
    (f₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (g₀ : (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}
    {hA : PLNAAssumption (fun _ ↦ f₀) (fun _ ↦ g₀) θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt) :
    let Ψ_eq := ΨStar ε 0
    let F₀ := logMeanODEField (fun _ ↦ f₀) (fun _ ↦ g₀) ε 0
    let D_eq := plnaLogJacobian (fun _ ↦ f₀) (fun _ ↦ g₀) ε (ΨStar ε) 0
    let Λ_eq := g₀ (vecExp Ψ_eq)
    ((∀ t : ℝ, ΨStar ε t = Ψ_eq) ∧ F₀ Ψ_eq = 0 ∧
        ∀ ψ_eq : Fin n → ℝ, F₀ ψ_eq = 0 → ψ_eq = Ψ_eq) ∧
      ((∀ t : ℝ, plnaLogJacobian (fun _ ↦ f₀) (fun _ ↦ g₀) ε (ΨStar ε) t = D_eq) ∧
        (∀ t : ℝ, plnaLogNoiseMatrix (fun _ ↦ g₀) (ΨStar ε) t = Λ_eq)) ∧
      (∀ t : ℝ, continuousLyapunovOp (plnaCov sd t) D_eq
        (ε • (Λ_eq * Λ_eqᵀ) - deriv (plnaCov sd) t) = 0) ∧
      (plnaInitCov sd = ε • Matrix.infiniteControllabilityGramian D_eq Λ_eq ∧
        (∀ t : ℝ, plnaCov sd t = ε • Matrix.infiniteControllabilityGramian D_eq Λ_eq) ∧
        (∀ t : ℝ, deriv (plnaCov sd) t = 0) ∧
        (∀ t : ℝ, continuousLyapunovOp (plnaCov sd t) D_eq (ε • (Λ_eq * Λ_eqᵀ)) = 0)) := by
  dsimp only
  let Ψ_eq := ΨStar ε 0
  let F₀ := logMeanODEField (fun _ ↦ f₀) (fun _ ↦ g₀) ε 0
  let D_eq := plnaLogJacobian (fun _ ↦ f₀) (fun _ ↦ g₀) ε (ΨStar ε) 0
  let Λ_eq := g₀ (vecExp Ψ_eq)
  have hF_indep : logMeanODEField (fun _ ↦ f₀) (fun _ ↦ g₀) ε = fun _ ↦ F₀ := by
    ext t ψ i; simp [F₀, logMeanODEField_apply]
  have hsol := hA.log_orbit_sol ε hε_pos.le hε_lt
  have huniq := hA.log_orbit_unique ε hε_pos.le hε_lt
  rw [hF_indep] at hsol huniq
  obtain ⟨hconst, hzero, huniq_eq⟩ := autonomous_periodic_orbit_eq_const hA.period_pos hsol
    fun Y hY t ht ↦ huniq Y hY t ht
  have hD_const : plnaLogJacobian (fun _ ↦ f₀) (fun _ ↦ g₀) ε (ΨStar ε) = fun _ ↦ D_eq := by
    ext t i j
    dsimp only [D_eq]
    rw [plnaLogJacobian_apply, plnaLogJacobian_apply, hconst t,
      show logMeanODEField (fun _ ↦ f₀) (fun _ ↦ g₀) ε t =
        logMeanODEField (fun _ ↦ f₀) (fun _ ↦ g₀) ε 0 by ext ψ k; simp [logMeanODEField_apply]]
  have hΛ_const : plnaLogNoiseMatrix (fun _ ↦ g₀) (ΨStar ε) = fun _ ↦ Λ_eq := by
    ext t i j
    simp only [plnaLogNoiseMatrix_apply, hconst t]
    rfl
  have hcov_fn :
      plnaCov sd = periodicCovariance (fun _ ↦ D_eq) (fun _ ↦ Λ_eq) (plnaInitCov sd) ε := by
    ext t i j; rw [plnaCov_apply, hD_const, hΛ_const]
  have hprop : ∀ t : ℝ, continuousLyapunovOp (plnaCov sd t) D_eq
      (ε • (Λ_eq * Λ_eqᵀ) - deriv (plnaCov sd) t) = 0 := fun t ↦ by
    rw [hcov_fn]
    exact prop3_1_continuousLyapunov_const D_eq continuous_const (plnaInitCov sd) ε t
  have hD_hurw : D_eq.IsHurwitzStable := by
    refine isHurwitzStable_of_fundamentalMatrix_const_isSchurStable hA.period_pos ?_
    rw [← hD_const]
    exact (hA.monodromy_contracting ε hε_pos hε₁ hε_lt).isSchurStable
  refine ⟨⟨hconst, hzero, fun ψ_eq hψ ↦ huniq_eq ψ_eq trivial hψ⟩,
    ⟨fun t ↦ congrFun hD_const t, fun t ↦ congrFun hΛ_const t⟩, hprop, ?_⟩
  have hlyap : discreteLyapunovOp (plnaInitCov sd) (fundamentalMatrix (fun _ ↦ D_eq) θ)
      (ε • (fundamentalMatrix (fun _ ↦ D_eq) θ *
        diffusionGramian (fun _ ↦ D_eq) (fun _ ↦ Λ_eq) θ *
        (fundamentalMatrix (fun _ ↦ D_eq) θ)ᵀ)) = 0 := by
    have h0 := (thm4_1_initCov_solves_lyapunov sd).1
    simpa only [plnaGramianAtPeriod_def, plnaGramianAt_def, hD_const, hΛ_const] using h0
  have hrem := rem3_3_stationary_const hD_hurw Λ_eq hA.period_pos ε hlyap
  simpa only [hcov_fn] using hrem

end Proposition4_1

/-! ### 6. Corollary 4.1 (, Positive Definiteness & Positive Log-Normal Density) -/

section Corollary4_1

variable {n N ωBar : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
  {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}

private lemma posDef_fin_zero {M : Matrix (Fin 0) (Fin 0) ℝ} : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i; exact Fin.elim0 i)
    fun x hx ↦ absurd (Subsingleton.elim x 0) hx

private lemma surjective_of_strictMono_card_eq {ω m : ℕ} (hωm : ω = m)
    {μ : Fin ω → Fin m} (hmono : StrictMono μ) : Function.Surjective μ := by
  subst hωm
  exact Finite.injective_iff_surjective.mp hmono.injective

/-- **Corollary 4.1 (, Cases `(1)` and `(2)`)**: if `sd.ω = n` or some channel attains
full stopping rank `sd.δ k₃ = n` (repaired from `\overline{\delta}_{k_3} = n`), then
`(plnaInitCov sd).PosDef` and `(plnaCov sd t).PosDef` for all `t ≥ 0`. -/
theorem cor4_1_of_thm4_1 {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    (hcond : sd.ω = n ∨ ∃ k₃ : Fin sd.ω, sd.δ k₃ = n) :
    (plnaInitCov sd).PosDef ∧ ∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosDef := by
  have hS₀ : (plnaInitCov sd).PosDef := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact posDef_fin_zero
    · have hω_pos : 0 < sd.ω := by
        rcases hcond with h1 | ⟨k₃, _⟩
        · omega
        · exact k₃.pos
      have hw := weightedElimSum_quad_and_posDef hω_pos (plnaRotMonodromy_contracting sd) sd.μ
        (fun k ↦ mul_pos hε_pos (sd.lam_pos k)) sd.pivotChain_rot (S_aux := 0)
        Matrix.PosSemidef.zero sd.orth_right sd.orth_left
      have hdisj : Function.Surjective sd.μ ∨ ∃ k : Fin sd.ω, sd.δ k = n := by
        rcases hcond with h1 | h2
        · exact Or.inl (surjective_of_strictMono_card_eq h1 sd.strictMono_μ)
        · exact Or.inr h2
      have hpd := hw.2.2 hdisj
      rwa [add_zero, ← plnaInitCov_eq_conj_weighted sd] at hpd
  refine ⟨hS₀, fun t ht ↦ ?_⟩
  rw [plnaCov_def]
  exact periodicCovariance_posDef_of_posDef_zero
    (hA.continuous_logJacobian ε hε_pos hε₁ hε_lt)
    (hA.continuous_logNoise ε hε_pos hε₁ hε_lt) hS₀ hε_pos.le ht

/-- **Corollary 4.1 (, Cases `(3)` and `(4)`)**: under the Theorem 4.2 Loewner lower
bound, if `ωBar = n` or some auxiliary channel attains full stopping rank `δBar k₄ = n`, then
`(plnaInitCov sd).PosDef` and `(plnaCov sd t).PosDef` for all `t ≥ 0`. -/
theorem cor4_1_of_thm4_2 {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    {lamBar : ℝ} (hlamBar : 0 < lamBar) {μBar : Fin ωBar → Fin n} (hmono : StrictMono μBar)
    (hdom : (plnaGramianAtPeriod hA ε - lamBar • ∑ k : Fin ωBar, diagUnit n (μBar k)).PosSemidef)
    {δBar : Fin ωBar → ℕ} {ςBar : Fin ωBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ωBar,
      IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
        (μBar k) (δBar k) (ςBar k))
    (hcond : ωBar = n ∨ ∃ k₄ : Fin ωBar, δBar k₄ = n) :
    (plnaInitCov sd).PosDef ∧ ∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosDef := by
  have hS₀ : (plnaInitCov sd).PosDef := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact posDef_fin_zero
    · have hω_pos : 0 < ωBar := by
        rcases hcond with h3 | ⟨k₄, _⟩
        · omega
        · exact k₄.pos
      obtain ⟨hsplit, haux⟩ := thm4_2_aux_domination sd hlamBar μBar hdom hvalBar
      have hw := weightedElimSum_quad_and_posDef hω_pos
        (hA.monodromy_contracting ε hε_pos hε₁ hε_lt) μBar (fun _ ↦ mul_pos hε_pos hlamBar)
        hvalBar haux (G := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) (by simp)
      have hdisj : Function.Surjective μBar ∨ ∃ k : Fin ωBar, δBar k = n := by
        rcases hcond with h3 | h4
        · exact Or.inl (surjective_of_strictMono_card_eq h3 hmono)
        · exact Or.inr h4
      have hpd := hw.2.2 hdisj
      simpa [← hsplit] using hpd
  refine ⟨hS₀, fun t ht ↦ ?_⟩
  rw [plnaCov_def]
  exact periodicCovariance_posDef_of_posDef_zero
    (hA.continuous_logJacobian ε hε_pos hε₁ hε_lt)
    (hA.continuous_logNoise ε hε_pos hε₁ hε_lt) hS₀ hε_pos.le ht

/-- **Corollary 4.1**: any of the four repaired conditions `(1)`--`(4)` implies
`(plnaInitCov sd).PosDef` and `(plnaCov sd t).PosDef` for all `t ≥ 0`. -/
theorem cor4_1 {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    (hcond :
      sd.ω = n ∨
      (∃ k₃ : Fin sd.ω, sd.δ k₃ = n) ∨
      (∃ (ωB : ℕ) (lamB : ℝ) (μB : Fin ωB → Fin n),
        0 < lamB ∧ StrictMono μB ∧
        (plnaGramianAtPeriod hA ε - lamB • ∑ k : Fin ωB, diagUnit n (μB k)).PosSemidef ∧
        ∃ (δB : Fin ωB → ℕ) (ςB : Fin ωB → ℕ → Fin n)
          (_hval : ∀ k : Fin ωB,
            IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
              (μB k) (δB k) (ςB k)),
          ωB = n ∨ ∃ k₄ : Fin ωB, δB k₄ = n)) :
    (plnaInitCov sd).PosDef ∧ ∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosDef := by
  rcases hcond with h1 | h2 | ⟨ωB, lamB, μB, hlamB, hmono, hdom, δB, ςB, hval, h34⟩
  · exact cor4_1_of_thm4_1 sd (Or.inl h1)
  · exact cor4_1_of_thm4_1 sd (Or.inr h2)
  · exact cor4_1_of_thm4_2 sd hlamB hmono hdom hval h34

/-- **Corollary 4.1 positive log-normal density consequence**: under any of `(1)`--`(4)` in
`cor4_1`, the product-space PLNA log-normal SPSD `Xtilde` from `thm4_1_exists_logNormal_sps` has a
Lebesgue density at every `t ≥ 0` equal a.e. to `multivariateLogNormalPDF`, strictly positive on
`posOrthant n`. -/
theorem cor4_1_logNormal_hasPDF {hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar}
    {ε : ℝ} {hε_pos : 0 < ε} {hε₁ : ε < ε₁} {hε_lt : ENNReal.ofReal ε < ε₀}
    (sd : PLNASpectralData hA hε_pos hε₁ hε_lt)
    (hcond :
      sd.ω = n ∨
      (∃ k₃ : Fin sd.ω, sd.δ k₃ = n) ∨
      (∃ (ωB : ℕ) (lamB : ℝ) (μB : Fin ωB → Fin n),
        0 < lamB ∧ StrictMono μB ∧
        (plnaGramianAtPeriod hA ε - lamB • ∑ k : Fin ωB, diagUnit n (μB k)).PosSemidef ∧
        ∃ (δB : Fin ωB → ℕ) (ςB : Fin ωB → ℕ → Fin n)
          (_hval : ∀ k : Fin ωB,
            IsElimPivotChain (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)
              (μB k) (δB k) (ςB k)),
          ωB = n ∨ ∃ k₄ : Fin ωB, δB k₄ = n)) :
    let Ω := EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)
    let P : Measure Ω :=
      (multivariateGaussian 0 (plnaInitCov sd)).prod (multiWienerMeasure (Fin N))
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Fin N → ℝ≥0 → Ω → ℝ) (Y₀ : Ω → Fin n → ℝ)
      (hW : IsFilteredIndepPreBrownian ℱ W P),
      let Xtilde : ℝ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
        WithLp.toLp 2 (vecExp (ΨStar ε t + linearPeriodicSDESol hW
          (plnaLogJacobian f g ε (ΨStar ε)) (plnaLogNoiseMatrix g (ΨStar ε)) Y₀ ε t ω))
      IsPeriodicInDist P Xtilde θ ∧
      (∀ (t : ℝ) (ω : Ω), (Xtilde t ω).ofLp ∈ posOrthant n) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasLaw (Xtilde t)
          (multivariateLogNormalMeasure (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t)) P ∧
        HasPDF (Xtilde t) P ∧ pdf (Xtilde t) P =ᵐ[volume]
          multivariateLogNormalPDF (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), 0 < multivariateLogNormalPDF
          (WithLp.toLp 2 (ΨStar ε t)) (plnaCov sd t) x ↔ x.ofLp ∈ posOrthant n) := by
  dsimp only
  have hpos := (cor4_1 sd hcond).2
  obtain ⟨ℱ, W, Y₀, hW, _, _, _, hlaw, hper, horth, hpdf⟩ := thm4_1_exists_logNormal_sps sd
  refine ⟨ℱ, W, Y₀, hW, hper, horth, fun t ht ↦ ?_⟩
  obtain ⟨hp1, hp2, hp3⟩ := hpdf t ht (hpos t ht)
  exact ⟨hlaw t ht, hp1, hp2, hp3⟩

end Corollary4_1

end Papers.arxiv_2407_09901
