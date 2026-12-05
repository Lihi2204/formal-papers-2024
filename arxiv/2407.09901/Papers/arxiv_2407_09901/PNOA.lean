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

import PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Section 3: Periodic Normal Approximation (PNOA)

This module formalizes Section 3 (`Periodic normal approximation (PNOA)`,
`SPSD_approximation_II.tex` lines 302--864) of `arXiv:2407.09901` under standard Lean axioms:

1. **Deviation SDE `(3.2)`**: `isMultiLocalItoProcess_of_periodicODESolOn`, `pnoa_deviation_sde`.
2. **Product Gaussian-Wiener Witness**: `pnoaProdMeasure`, `pnoaProdFiltration`, `pnoaProdInit`,
   `pnoaProdWiener`, `isFilteredIndepPreBrownian_pnoaProdWiener`,
   `ae_continuous_pnoaProdWiener`, `measurable_pnoaProdInit`, `hasLaw_pnoaProdInit`.
3. **Spectral Diagonalization `(3.1)` & Covariances `(3.4)`**: `pnoaGramianAtPeriod`,
   `PNOASpectralData`, `exists_pnoaSpectralData`, `pnoaRotMonodromy`,
   `isContractingInvertible_pnoaRotMonodromy`, `pnoaInitCov`, `pnoaCanonicalInitCov`, `pnoaCov`,
   `pnoaCanonicalCov`, `pnoaSpectralLowerBound`.
4. **Theorem 3.1**: `thm3_1_initCov_solves_lyapunov`, `thm3_1_cov_periodic`,
   `thm3_1_quad_lower_bound`, `thm3_1_linearized_sps`, `thm3_1_exists_linearized_sps`.
5. **Remark 3.2**: `rem3_2_initCov_eq_steinSeries`, `rem3_2_cov_quad_ge`,
   `rem3_2_posDef_iff_ker_zero`.
6. **Proposition 3.1 & Remark 3.3**: `prop3_1_autonomous`,
   `rem3_3_stationary`.
7. **Theorem 3.2**: `pnoaAuxCov`, `pnoaModSpectralLowerBound`,
   `thm3_2_auxCov_solves_lyapunov`, `thm3_2_mod_quad_lower_bound`.
8. **Corollary 3.1 & Remark 3.4**:
   `cor3_1_posDef_of_conditions`, `rem3_4_periodic_linear_diffusion`.

## Source correspondence

- `SPSD_approximation_II.tex`:
  Eqs. `(3.1)`--`(3.5)` (`L304`--`L340`), Theorem 3.1 (, `L327`--`L673`),
  Remark 3.2 (, `L674`--`L694`), Proposition 3.1 (, `L700`--`L754`),
  Remark 3.3 (, `L755`--`L763`), Theorem 3.2 (, `L768`--`L830`),
  Corollary 3.1 (, `L832`--`L856`), Remark 3.4 (, `L857`--`L864`).

## Formalization Notes

- Remark 3.4 (, `L863`) writes `X_{\epsilon,i}(t) \neq 0` in the linear-diffusion
  criterion; along `\Gamma^\star(t) = G_c(t, X^\star(t))`, the exact condition ensuring
  `\Gamma^\star(t)\Gamma^\star(t)^\top \succ 0` is `X^\star_i(t) \neq 0`
  (`rem3_4_periodic_linear_diffusion`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2407_09901

/-! ### 1. Deviation SDE `(3.2)` -/

section DeviationSDE

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

/-- A deterministic periodic ODE trajectory `XStar` defines a localized multi-Brownian Itô
process on `MultiWienerSpace (Fin N)` with drift `f (t, XStar t)` and zero diffusion. -/
theorem isMultiLocalItoProcess_of_periodicODESolOn (hsol : IsPeriodicODESolOn f U θ XStar)
    (hf : Continuous fun t : ℝ ↦ f t (XStar t)) (i : Fin n) :
    IsMultiLocalItoProcess (fun t (_ : MultiWienerSpace (Fin N)) ↦ XStar (t : ℝ) i)
      (fun _ ↦ XStar 0 i) (fun t (_ : MultiWienerSpace (Fin N)) ↦ f (t : ℝ) (XStar (t : ℝ)) i)
      (fun _ _ _ ↦ 0) := by
  let P := multiWienerMeasure (Fin N)
  have hX_contOn : ContinuousOn XStar (Set.Ici 0) :=
    fun t ht ↦ (hsol.hasDerivWithinAt t ht).continuousWithinAt
  have hX_nn : Continuous fun t : ℝ≥0 ↦ XStar (t : ℝ) i :=
    (continuous_apply i).comp (hX_contOn.comp_continuous NNReal.continuous_coe fun t ↦ t.2)
  have hf_i : Continuous fun t : ℝ ↦ f t (XStar t) i := (continuous_apply i).comp hf
  have hf_nn : Continuous fun t : ℝ≥0 ↦ f (t : ℝ) (XStar (t : ℝ)) i :=
    hf_i.comp NNReal.continuous_coe
  refine ⟨StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hX_nn),
    .of_forall fun _ ↦ hX_nn,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hf_nn),
    .of_forall fun _ T ↦ hf_nn.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  have hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiWienerLocalItoIntegral (fun (_ : Fin N) _ _ ↦ (0 : ℝ)) t ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun k : Fin N ↦
      (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord k))] with ω hω t
    exact Finset.sum_eq_zero fun k _ ↦ hω k t
  have hint : ∀ t : ℝ≥0,
      ∫ s in Set.Ioc (0 : ℝ≥0) t, f (s : ℝ) (XStar (s : ℝ)) i ∂nnvolume =
        XStar (t : ℝ) i - XStar 0 i := fun t ↦ by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
      ext s; simp [Set.mem_Ioc]
    have hmap : ∫ s in Set.Ioc (0 : ℝ≥0) t, f (s : ℝ) (XStar (s : ℝ)) i ∂nnvolume =
        ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), f u (XStar u) i ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
      rw [← hpre, setIntegral_map measurableSet_Ioc hf_i.aestronglyMeasurable
        NNReal.continuous_coe.measurable.aemeasurable]
    have hinter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Ioc 0 (t : ℝ) :=
      Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
    rw [hmap, TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (NNReal.coe_nonneg t)
      (((continuous_apply i).comp_continuousOn hX_contOn).mono Set.Icc_subset_Ici_self)
      (fun u hu ↦ (hasDerivAt_pi.mp
        ((hsol.hasDerivWithinAt u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1))) i)
      (hf_i.intervalIntegrable 0 (t : ℝ))
  filter_upwards [hzero] with ω hω t
  rw [hint t, hω t]; ring

/-- **Deviation SDE `(3.2)`**: under Assumption 2.1, `X(t) - X^\star(t)` solves the deviation Itô
equation around `X^\star`. -/
theorem pnoa_deviation_sde (hA : PNOAAssumptionOn U f Gc θ XStar) {ε : ℝ} {x₀ : Fin n → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ)} (hX : IsWienerSDESol f Gc ε x₀ X)
    (hf : Continuous fun t : ℝ ↦ f t (XStar t)) (i : Fin n) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω i - XStar (t : ℝ) i) (fun _ ↦ x₀ i - XStar 0 i)
      (fun t ω ↦ f (t : ℝ) (X t ω) i - f (t : ℝ) (XStar (t : ℝ)) i)
      (fun j t ω ↦ Real.sqrt ε * Gc (t : ℝ) (X t ω) i j) := by
  simpa only [Pi.sub_def, sub_zero] using
    (isWienerSDESol_iff.mp hX i).sub (isMultiLocalItoProcess_of_periodicODESolOn hA.orbit_sol hf i)

end DeviationSDE

/-! ### 2. Product Gaussian-Wiener Probability Space Witness -/

section ProductGaussianWienerSpace

/-- Product Gaussian-Wiener probability measure on
`EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)`. -/
def pnoaProdMeasure (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) :=
  (multivariateGaussian 0 S₀).prod (multiWienerMeasure (Fin N))

theorem pnoaProdMeasure_def (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    pnoaProdMeasure n N S₀ = (multivariateGaussian 0 S₀).prod (multiWienerMeasure (Fin N)) := by
  rfl

instance isProbabilityMeasure_pnoaProdMeasure (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (pnoaProdMeasure n N S₀) := by
  rw [pnoaProdMeasure_def]; infer_instance

/-- Joint filtration on `EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)`. -/
def pnoaProdFiltration (n N : ℕ) :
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

theorem pnoaProdFiltration_apply (n N : ℕ) (s : ℝ≥0) :
    pnoaProdFiltration n N s =
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap Prod.fst ⊔
        (multiWienerFiltration (Fin N) s).comap Prod.snd := by rfl

/-- Initial Gaussian state coordinate `Z₀(p) = p.1.ofLp` on the product space. -/
def pnoaProdInit {n N : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) : Fin n → ℝ := p.1.ofLp

theorem pnoaProdInit_def {n N : ℕ} :
    (pnoaProdInit : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) → Fin n → ℝ) =
      fun p ↦ p.1.ofLp := by rfl

@[simp, grind =]
theorem pnoaProdInit_apply {n N : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) (i : Fin n) :
    pnoaProdInit p i = p.1.ofLp i := by rfl

/-- Coordinate Wiener processes `W_j(t, p) = multiWienerCoord j t p.2` on the product space. -/
def pnoaProdWiener {n N : ℕ} (j : Fin N) (t : ℝ≥0)
    (p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) : ℝ := multiWienerCoord j t p.2

theorem pnoaProdWiener_def {n N : ℕ} (j : Fin N) (t : ℝ≥0) :
    (pnoaProdWiener (n := n) j t) = fun p ↦ multiWienerCoord j t p.2 := by rfl

@[simp, grind =]
theorem pnoaProdWiener_apply {n N : ℕ} (j : Fin N) (t : ℝ≥0)
    (p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)) :
    pnoaProdWiener j t p = multiWienerCoord j t p.2 := by rfl

private lemma indep_comap_snd_sup_comap_fst {α β : Type*} {m₁ m₂ : MeasurableSpace β}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm₁ : m₁ ≤ mβ) (hm₂ : m₂ ≤ mβ)
    (hind : Indep m₁ m₂ ν) :
    Indep (m₁.comap Prod.snd) (mα.comap Prod.fst ⊔ m₂.comap Prod.snd) (μ.prod ν) := by
  let S₁ : Set (Set (α × β)) := {E | ∃ A : Set β, @MeasurableSet β m₁ A ∧ E = Set.univ ×ˢ A}
  let S₂ : Set (Set (α × β)) :=
    {E | ∃ B₁ : Set α, ∃ B₂ : Set β, MeasurableSet B₁ ∧ @MeasurableSet β m₂ B₂ ∧ E = B₁ ×ˢ B₂}
  have hpi₁ : IsPiSystem S₁ := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
    exact ⟨A ∩ B, hA.inter hB, by ext ⟨x, y⟩; simp⟩
  have hpi₂ : IsPiSystem S₂ := by
    rintro _ ⟨A₁, A₂, hA₁, hA₂, rfl⟩ _ ⟨B₁, B₂, hB₁, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ B₁, A₂ ∩ B₂, hA₁.inter hB₁, hA₂.inter hB₂, by ext ⟨x, y⟩; simp; tauto⟩
  have hgen₁ : m₁.comap Prod.snd = MeasurableSpace.generateFrom S₁ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rintro E ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨A, hA, rfl⟩; exact ⟨A, hA, by ext ⟨x, y⟩; simp⟩
  have hgen₂ : mα.comap Prod.fst ⊔ m₂.comap Prod.snd = MeasurableSpace.generateFrom S₂ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨B₁, hB₁, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨B₁, Set.univ, hB₁, MeasurableSet.univ, by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨B₂, hB₂, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B₂, MeasurableSet.univ, hB₂, by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨B₁, B₂, hB₁, hB₂, rfl⟩
      rw [show B₁ ×ˢ B₂ = Prod.fst ⁻¹' B₁ ∩ Prod.snd ⁻¹' B₂ by ext ⟨x, y⟩; simp]
      have h1 : MeasurableSet[mα.comap Prod.fst ⊔ m₂.comap Prod.snd] (Prod.fst ⁻¹' B₁) :=
        le_sup_left (a := mα.comap Prod.fst) (b := m₂.comap Prod.snd) _ ⟨B₁, hB₁, rfl⟩
      have h2 : MeasurableSet[mα.comap Prod.fst ⊔ m₂.comap Prod.snd] (Prod.snd ⁻¹' B₂) :=
        le_sup_right (a := mα.comap Prod.fst) (b := m₂.comap Prod.snd) _ ⟨B₂, hB₂, rfl⟩
      exact h1.inter h2
  refine IndepSets.indep ((MeasurableSpace.comap_mono hm₁).trans measurable_snd.comap_le)
    (sup_le measurable_fst.comap_le
      ((MeasurableSpace.comap_mono hm₂).trans measurable_snd.comap_le))
    hpi₁ hpi₂ hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B₁, B₂, hB₁, hB₂, rfl⟩
  rw [show (Set.univ ×ˢ A) ∩ (B₁ ×ˢ B₂) = B₁ ×ˢ (A ∩ B₂) by ext ⟨x, y⟩; simp; tauto,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    (Indep_iff _ _ _).mp hind A B₂ hA hB₂]
  ring

/-- The coordinate Wiener processes on `EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N)` form
an `IsFilteredIndepPreBrownian` family relative to `pnoaProdFiltration` and `pnoaProdMeasure`. -/
theorem isFilteredIndepPreBrownian_pnoaProdWiener (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    IsFilteredIndepPreBrownian (pnoaProdFiltration n N) (pnoaProdWiener (n := n) (N := N))
      (pnoaProdMeasure n N S₀) := by
  let P := pnoaProdMeasure n N S₀
  have hmp : MeasurePreserving Prod.snd P (multiWienerMeasure (Fin N)) := by
    simpa [P, pnoaProdMeasure_def] using measurePreserving_snd
  have hm_coord : ∀ j (u : ℝ≥0), Measurable (multiWienerCoord (κ := Fin N) j u) :=
    fun j u ↦ (adapted_multiWienerCoord j u).mono ((multiWienerFiltration (Fin N)).le u) le_rfl
  refine ⟨isProbabilityMeasure_pnoaProdMeasure n N S₀, fun j ↦ ?_, fun j t ↦ ?_, fun s t hst ↦ ?_⟩
  · refine IsPreBrownianReal.mk' fun I ↦ ?_
    have hlaw :=
      (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin N) j).toIsPreBrownianReal.hasLaw I
    have hres_meas : Measurable
        (fun ω : MultiWienerSpace (Fin N) ↦ I.restrict fun x ↦ multiWienerCoord j x ω) :=
      measurable_pi_iff.mpr fun x ↦ hm_coord j x.1
    refine ⟨(hres_meas.comp measurable_snd).aemeasurable, ?_⟩
    have hcomp_eq : (fun p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) ↦
          I.restrict fun x ↦ pnoaProdWiener j x p) =
        (fun ω : MultiWienerSpace (Fin N) ↦
          I.restrict fun x ↦ multiWienerCoord j x ω) ∘ Prod.snd := by
      ext p x; simp [pnoaProdWiener_apply]
    rw [hcomp_eq, ← Measure.map_map hres_meas measurable_snd, hmp.map_eq, hlaw.map_eq]
  · simp only [pnoaProdWiener_def]
    exact ((adapted_multiWienerCoord j t).comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl
  · constructor
    · rw [iIndepFun_iff]
      intro S f' hf'
      have hf'_ex : ∀ j ∈ S, ∃ A : Set ℝ, MeasurableSet A ∧
          f' j = (fun p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) ↦
            multiWienerCoord j t p.2 - multiWienerCoord j s p.2) ⁻¹' A := fun j hj ↦ by
        obtain ⟨A, hA, hEq⟩ := hf' j hj
        exact ⟨A, hA, by simpa only [pnoaProdWiener_apply] using hEq.symm⟩
      choose A hA hEq using hf'_ex
      let g' (j : Fin N) : Set (MultiWienerSpace (Fin N)) :=
        if hj : j ∈ S then
          (fun ω : MultiWienerSpace (Fin N) ↦
            multiWienerCoord j t ω - multiWienerCoord j s ω) ⁻¹' A j hj
        else Set.univ
      have hg'_meas : ∀ j ∈ S, MeasurableSet[MeasurableSpace.comap
          (fun ω ↦ multiWienerCoord j t ω - multiWienerCoord j s ω) inferInstance] (g' j) :=
        fun j hj ↦ by simp only [g', hj, ↓reduceDIte]; exact ⟨A j hj, hA j hj, rfl⟩
      have hind := (iIndepFun_iff _ _ _).mp
        (iIndepFun_sub_multiWienerCoord (κ := Fin N) (s := s) (t := t)) S hg'_meas
      have hg'_m : ∀ j ∈ S, MeasurableSet (g' j) := fun j hj ↦ by
        simp only [g', hj, ↓reduceDIte]
        exact ((hm_coord j t).sub (hm_coord j s)) (hA j hj)
      have hinter_pre : (⋂ j ∈ S, f' j) = Prod.snd ⁻¹' (⋂ j ∈ S, g' j) := by
        ext p; simp only [Set.mem_iInter, Set.mem_preimage]
        refine forall₂_congr fun j hj ↦ ?_
        rw [hEq j hj]; simp [g', hj]
      have hT_meas : MeasurableSet (⋂ j ∈ S, g' j) :=
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ hg'_m j hj
      rw [hinter_pre, hmp.measure_preimage hT_meas.nullMeasurableSet, hind]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_eq : f' j = Prod.snd ⁻¹' g' j := by rw [hEq j hj]; simp [g', hj]; rfl
      rw [hj_eq, hmp.measure_preimage (hg'_m j hj).nullMeasurableSet]
    · have hm₁_le : MeasurableSpace.comap
          (fun ω : MultiWienerSpace (Fin N) ↦
            fun j : Fin N ↦ multiWienerCoord j t ω - multiWienerCoord j s ω)
            (MeasurableSpace.pi : MeasurableSpace (Fin N → ℝ)) ≤
          (inferInstance : MeasurableSpace (MultiWienerSpace (Fin N))) :=
        (measurable_pi_iff.mpr fun j ↦ (hm_coord j t).sub (hm_coord j s)).comap_le
      have hm₁_sub : MeasurableSpace.comap
          (fun ω : MultiWienerSpace (Fin N) ↦
            fun j : Fin N ↦ multiWienerCoord j t ω - multiWienerCoord j s ω)
            (MeasurableSpace.pi : MeasurableSpace (Fin N → ℝ)) ≤
          ⨆ j : Fin N, MeasurableSpace.comap
            (multiWienerCoord j t - multiWienerCoord j s) inferInstance := by
        rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        exact iSup_mono fun j ↦ by rw [MeasurableSpace.comap_comp]; exact le_rfl
      have hind_base := indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst)
        hm₁_sub
      have hind_prod := indep_comap_snd_sup_comap_fst (μ := multivariateGaussian 0 S₀)
        (ν := multiWienerMeasure (Fin N)) hm₁_le ((multiWienerFiltration (Fin N)).le s) hind_base
      have hfn_eq : (fun p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) ↦
            fun j : Fin N ↦ pnoaProdWiener (n := n) j t p - pnoaProdWiener (n := n) j s p) =
          (fun ω (j : Fin N) ↦ multiWienerCoord j t ω - multiWienerCoord j s ω) ∘ Prod.snd := by
        ext p j; simp [pnoaProdWiener_apply]
      rw [hfn_eq, ← MeasurableSpace.comap_comp, pnoaProdFiltration_apply]
      exact hind_prod

/-- Every coordinate Wiener path on the product Gaussian-Wiener space is continuous everywhere. -/
theorem ae_continuous_pnoaProdWiener (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ j : Fin N, ∀ᵐ p ∂pnoaProdMeasure n N S₀,
      Continuous (fun t ↦ pnoaProdWiener (n := n) j t p) :=
  fun j ↦ .of_forall fun p ↦ by
    simpa only [pnoaProdWiener_apply] using continuous_multiWienerCoord j p.2

/-- The initial state `pnoaProdInit` is measurable with respect to `(pnoaProdFiltration n N) 0`. -/
theorem measurable_pnoaProdInit (n N : ℕ) :
    Measurable[pnoaProdFiltration n N 0] (pnoaProdInit (n := n) (N := N)) := by
  rw [pnoaProdInit_def, pnoaProdFiltration_apply]
  exact ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (comap_measurable Prod.fst)).mono le_sup_left le_rfl

/-- Under `pnoaProdMeasure n N S₀`, the initial state has law `multivariateGaussian 0 S₀`. -/
theorem hasLaw_pnoaProdInit (n N : ℕ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    HasLaw (fun p ↦ WithLp.toLp 2 (pnoaProdInit (n := n) (N := N) p))
      (multivariateGaussian 0 S₀) (pnoaProdMeasure n N S₀) := by
  have hfst_eq : (fun p : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N) ↦
      WithLp.toLp 2 (pnoaProdInit p)) = Prod.fst := by ext p i; simp [pnoaProdInit_apply]
  rw [hfst_eq]
  exact ⟨measurable_fst.aemeasurable, by simp [pnoaProdMeasure_def]⟩

end ProductGaussianWienerSpace

/-! ### 3. Spectral Diagonalization `(3.1)` & PNOA Covariances `(3.4)` -/

section SpectralAndCovariances

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

/-- Integrated period-end covariance Gramian `\Phi_{C^\star}(\theta) G(\theta)
\Phi_{C^\star}(\theta)^\top` from `(3.1)`. -/
def pnoaGramianAtPeriod (_hA : PNOAAssumptionOn U f Gc θ XStar) : Matrix (Fin n) (Fin n) ℝ :=
  fundamentalMatrix (pnoaDriftJacobian f XStar) θ *
    diffusionGramian (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar) θ *
    (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)ᵀ

theorem pnoaGramianAtPeriod_def (hA : PNOAAssumptionOn U f Gc θ XStar) :
    pnoaGramianAtPeriod hA =
      fundamentalMatrix (pnoaDriftJacobian f XStar) θ *
        diffusionGramian (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar) θ *
        (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)ᵀ := by rfl

@[simp, grind =]
theorem pnoaGramianAtPeriod_apply (hA : PNOAAssumptionOn U f Gc θ XStar) (i j : Fin n) :
    pnoaGramianAtPeriod hA i j =
      (fundamentalMatrix (pnoaDriftJacobian f XStar) θ *
        diffusionGramian (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar) θ *
        (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)ᵀ) i j := by rfl

/-- Positive semidefiniteness of `pnoaGramianAtPeriod hA`. -/
theorem posSemidef_pnoaGramianAtPeriod (hA : PNOAAssumptionOn U f Gc θ XStar) :
    (pnoaGramianAtPeriod hA).PosSemidef := by
  rw [pnoaGramianAtPeriod_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_diffusionGramian hA.continuous_jacobian hA.continuous_noise hA.period_pos.le
      ).mul_mul_conjTranspose_same (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)

/-- Orthogonal spectral decomposition `(3.1)` of `pnoaGramianAtPeriod hA`. -/
structure PNOASpectralData (hA : PNOAAssumptionOn U f Gc θ XStar) where
  /-- Orthogonal matrix `\mathcal{G}_0` diagonalizing `pnoaGramianAtPeriod hA`. -/
  𝒢₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Rank `\xi` of `pnoaGramianAtPeriod hA`. -/
  ξ : ℕ
  /-- Upper bound `\xi \le n`. -/
  hξ : ξ ≤ n
  /-- Strictly increasing active coordinate indices `\phi_1 < \dots < \phi_\xi`. -/
  φ : Fin ξ → Fin n
  /-- Strictly positive eigenvalues `\lambda_k^+ > 0`. -/
  lam : Fin ξ → ℝ
  /-- Right orthogonality `\mathcal{G}_0 \mathcal{G}_0^\top = I_n`. -/
  orth_right : 𝒢₀ * 𝒢₀ᵀ = 1
  /-- Left orthogonality `\mathcal{G}_0^\top \mathcal{G}_0 = I_n`. -/
  orth_left : 𝒢₀ᵀ * 𝒢₀ = 1
  /-- Strict monotonicity of the active coordinate indices `\phi_k`. -/
  φ_strictMono : StrictMono φ
  /-- Positivity of every active eigenvalue `\lambda_k^+ > 0`. -/
  lam_pos : ∀ k : Fin ξ, 0 < lam k
  /-- Orthogonal spectral diagonalization `(3.1)`. -/
  diag_eq : 𝒢₀ * pnoaGramianAtPeriod hA * 𝒢₀ᵀ = ∑ k : Fin ξ, lam k • diagUnit n (φ k)

theorem PNOASpectralData.isUnit_G0 {hA : PNOAAssumptionOn U f Gc θ XStar}
    (sd : PNOASpectralData hA) : IsUnit sd.𝒢₀ :=
  ⟨⟨sd.𝒢₀, sd.𝒢₀ᵀ, sd.orth_right, sd.orth_left⟩, rfl⟩

theorem PNOASpectralData.G0_inv {hA : PNOAAssumptionOn U f Gc θ XStar}
    (sd : PNOASpectralData hA) : sd.𝒢₀⁻¹ = sd.𝒢₀ᵀ :=
  Matrix.inv_eq_right_inv sd.orth_right

/-- Existence of spectral diagonalization data `(3.1)` for any `PNOAAssumptionOn`. -/
theorem exists_pnoaSpectralData (hA : PNOAAssumptionOn U f Gc θ XStar) :
    Nonempty (PNOASpectralData hA) := by
  obtain ⟨𝒢₀, ξ, hξ, φ, lam, hr, hl, hmono, hpos, hdiag⟩ :=
    exists_orthogonal_diagUnit_diffusionGramian hA.continuous_jacobian hA.continuous_noise
      hA.period_pos.le
  exact ⟨⟨𝒢₀, ξ, hξ, φ, lam, hr, hl, hmono, hpos, hdiag⟩⟩

/-- Rotated monodromy matrix `A_{[1]} = \mathcal{G}_0 \Phi_{C^\star}(\theta) \mathcal{G}_0^\top`. -/
def pnoaRotMonodromy {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA) :
    Matrix (Fin n) (Fin n) ℝ :=
  sd.𝒢₀ * fundamentalMatrix (pnoaDriftJacobian f XStar) θ * sd.𝒢₀ᵀ

theorem pnoaRotMonodromy_def {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA) :
    pnoaRotMonodromy sd =
      sd.𝒢₀ * fundamentalMatrix (pnoaDriftJacobian f XStar) θ * sd.𝒢₀ᵀ := by rfl

@[simp, grind =]
theorem pnoaRotMonodromy_apply {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    (i j : Fin n) :
    pnoaRotMonodromy sd i j =
      (sd.𝒢₀ * fundamentalMatrix (pnoaDriftJacobian f XStar) θ * sd.𝒢₀ᵀ) i j := by rfl

/-- `pnoaRotMonodromy sd` lies in `\overline{\mathbf{CM}}(n)`. -/
theorem isContractingInvertible_pnoaRotMonodromy {hA : PNOAAssumptionOn U f Gc θ XStar}
    (sd : PNOASpectralData hA) : IsContractingInvertible (pnoaRotMonodromy sd) := by
  rw [pnoaRotMonodromy_def, ← sd.G0_inv]
  exact hA.monodromy_contracting.conj sd.isUnit_G0

/-- Explicit PNOA initial covariance `\Sigma_\epsilon^c(0)` from `(3.4)` for any admissible pivot
chains `(η, ν, hval)`. -/
def pnoaInitCov {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ε • (sd.𝒢₀ᵀ *
    (∑ k : Fin sd.ξ,
      sd.lam k • elimSolMatrix (isContractingInvertible_pnoaRotMonodromy sd) (sd.φ k) (hval k)) *
    sd.𝒢₀)

theorem pnoaInitCov_def {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) :
    pnoaInitCov sd hval ε =
      ε • (sd.𝒢₀ᵀ *
        (∑ k : Fin sd.ξ,
          sd.lam k •
            elimSolMatrix (isContractingInvertible_pnoaRotMonodromy sd) (sd.φ k) (hval k)) *
        sd.𝒢₀) := by rfl

@[simp, grind =]
theorem pnoaInitCov_apply {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) (i j : Fin n) :
    pnoaInitCov sd hval ε i j =
      (ε • (sd.𝒢₀ᵀ *
        (∑ k : Fin sd.ξ,
          sd.lam k •
            elimSolMatrix (isContractingInvertible_pnoaRotMonodromy sd) (sd.φ k) (hval k)) *
        sd.𝒢₀)) i j := by rfl

/-- Canonical PNOA initial covariance specialized to `canonicalElimEta`/`canonicalElimNu`. -/
def pnoaCanonicalInitCov {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pnoaInitCov sd (fun k ↦ canonicalElim_isElimPivotChain (pnoaRotMonodromy sd) (sd.φ k)) ε

theorem pnoaCanonicalInitCov_def {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    (ε : ℝ) :
    pnoaCanonicalInitCov sd ε =
      pnoaInitCov sd
        (fun k ↦ canonicalElim_isElimPivotChain (pnoaRotMonodromy sd) (sd.φ k)) ε := by rfl

/-- Time-dependent PNOA periodic covariance matrix `\Sigma_\epsilon^c(t)`. -/
def pnoaCov {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  periodicCovariance (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar)
    (pnoaInitCov sd hval ε) ε t

theorem pnoaCov_def {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε t : ℝ) :
    pnoaCov sd hval ε t =
      periodicCovariance (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar)
        (pnoaInitCov sd hval ε) ε t := by rfl

@[simp, grind =]
theorem pnoaCov_apply {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε t : ℝ) (i j : Fin n) :
    pnoaCov sd hval ε t i j =
      periodicCovariance (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar)
        (pnoaInitCov sd hval ε) ε t i j := by rfl

/-- Canonical time-dependent PNOA periodic covariance matrix. -/
def pnoaCanonicalCov {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    (ε t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pnoaCov sd (fun k ↦ canonicalElim_isElimPivotChain (pnoaRotMonodromy sd) (sd.φ k)) ε t

theorem pnoaCanonicalCov_def {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    (ε t : ℝ) :
    pnoaCanonicalCov sd ε t =
      pnoaCov sd (fun k ↦ canonicalElim_isElimPivotChain (pnoaRotMonodromy sd) (sd.φ k))
        ε t := by rfl

/-- Spectral lower-bound constant `\rho_\epsilon > 0` from `(3.33)`, equal to `\epsilon` when
`\xi = 0`. -/
def pnoaSpectralLowerBound {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) : ℝ :=
  if hξ : 0 < sd.ξ then
    ε * elimWeightedLowerBound hξ (isContractingInvertible_pnoaRotMonodromy sd) sd.φ sd.lam hval
  else ε

theorem pnoaSpectralLowerBound_def {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) :
    pnoaSpectralLowerBound sd hval ε =
      if hξ : 0 < sd.ξ then
        ε * elimWeightedLowerBound hξ (isContractingInvertible_pnoaRotMonodromy sd)
          sd.φ sd.lam hval
      else ε := by rfl

theorem pnoaSpectralLowerBound_pos {hA : PNOAAssumptionOn U f Gc θ XStar} (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε : ℝ} (hε : 0 < ε) :
    0 < pnoaSpectralLowerBound sd hval ε := by
  rw [pnoaSpectralLowerBound_def]
  split_ifs with hξ
  · exact mul_pos hε
      (elimWeightedLowerBound_pos hξ (isContractingInvertible_pnoaRotMonodromy sd)
        sd.φ sd.lam_pos hval)
  · exact hε

end SpectralAndCovariances

private lemma discreteLyapunovOp_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (B C : ι → Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ k ∈ s, discreteLyapunovOp (B k) A (C k) = 0) :
    discreteLyapunovOp (∑ k ∈ s, B k) A (∑ k ∈ s, C k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteLyapunovOp_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, discreteLyapunovOp_add,
      h a (Finset.mem_insert_self a s),
      ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk)), zero_add]

/-! ### 4. Theorem 3.1 (, Algorithm 1, `(3.4)`--`(3.10)`, `(3.21)`--`(3.34)`) -/

section Theorem3_1

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

/-- **Theorem 3.1 (Lyapunov equation `(3.9)` and positive semidefiniteness `(ii-1)`/`(ii-2)`)**:
`pnoaInitCov sd hval ε` is the unique solution of `(3.9)`, is symmetric, and is positive
semidefinite for `0 ≤ ε`. -/
theorem thm3_1_initCov_solves_lyapunov (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) :
    discreteLyapunovOp (pnoaInitCov sd hval ε) (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
        (ε • pnoaGramianAtPeriod hA) = 0 ∧
      (∀ S : Matrix (Fin n) (Fin n) ℝ,
        discreteLyapunovOp S (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
          (ε • pnoaGramianAtPeriod hA) = 0 → S = pnoaInitCov sd hval ε) ∧
      (pnoaInitCov sd hval ε).IsSymm ∧
      (∀ k : Fin sd.ξ,
        (elimSolMatrix (isContractingInvertible_pnoaRotMonodromy sd)
          (sd.φ k) (hval k)).PosSemidef) ∧
      (0 ≤ ε → (pnoaInitCov sd hval ε).PosSemidef) := by
  let Φθ := fundamentalMatrix (pnoaDriftJacobian f XStar) θ
  let A1 := pnoaRotMonodromy sd
  let Sk := fun k : Fin sd.ξ ↦
    elimSolMatrix (isContractingInvertible_pnoaRotMonodromy sd) (sd.φ k) (hval k)
  let Ssum := ∑ k : Fin sd.ξ, sd.lam k • Sk k
  have hsum_eps :
      discreteLyapunovOp (ε • Ssum) A1 (ε • (sd.𝒢₀ * pnoaGramianAtPeriod hA * sd.𝒢₀ᵀ)) = 0 := by
    have hsum : discreteLyapunovOp Ssum A1 (∑ k : Fin sd.ξ, sd.lam k • diagUnit n (sd.φ k)) = 0 :=
      discreteLyapunovOp_sum Finset.univ _ _ A1 fun k _ ↦ by
        rw [discreteLyapunovOp_smul, discreteLyapunovOp_elimSolMatrix_eq_zero, smul_zero]
    rw [← sd.diag_eq] at hsum
    rw [discreteLyapunovOp_smul, hsum, smul_zero]
  have hGt_unit : IsUnit sd.𝒢₀ᵀ := ⟨⟨sd.𝒢₀ᵀ, sd.𝒢₀, sd.orth_left, sd.orth_right⟩, rfl⟩
  have hGt_inv : (sd.𝒢₀ᵀ)⁻¹ = sd.𝒢₀ := Matrix.inv_eq_right_inv sd.orth_left
  have hconj := discreteLyapunovOp_conj (M := sd.𝒢₀ᵀ) hGt_unit
    (B := ε • Ssum) (A := A1) (C := ε • (sd.𝒢₀ * pnoaGramianAtPeriod hA * sd.𝒢₀ᵀ))
  rw [hsum_eps, Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_transpose, hGt_inv] at hconj
  have hA1_conj : sd.𝒢₀ᵀ * A1 * sd.𝒢₀ = Φθ := by
    simp only [A1, pnoaRotMonodromy_def, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc sd.𝒢₀ᵀ sd.𝒢₀, sd.orth_left, Matrix.one_mul, Matrix.mul_one]
  have hM_conj : sd.𝒢₀ᵀ * (ε • (sd.𝒢₀ * pnoaGramianAtPeriod hA * sd.𝒢₀ᵀ)) * sd.𝒢₀ =
      ε • pnoaGramianAtPeriod hA := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc sd.𝒢₀ᵀ sd.𝒢₀, sd.orth_left, Matrix.one_mul, Matrix.mul_one]
  have hS_conj : sd.𝒢₀ᵀ * (ε • Ssum) * sd.𝒢₀ = pnoaInitCov sd hval ε := by
    rw [Matrix.mul_smul, Matrix.smul_mul, pnoaInitCov_def]
  rw [hA1_conj, hM_conj, hS_conj] at hconj
  have hlyap : discreteLyapunovOp (pnoaInitCov sd hval ε) Φθ (ε • pnoaGramianAtPeriod hA) = 0 :=
    hconj.symm
  have huniq : ∀ S : Matrix (Fin n) (Fin n) ℝ,
      discreteLyapunovOp S Φθ (ε • pnoaGramianAtPeriod hA) = 0 → S = pnoaInitCov sd hval ε :=
    fun S hS ↦
      (lemma2_1_barraud_general hA.monodromy_contracting.isSchurStable.forall_spectrum_mul_ne_one
        (ε • pnoaGramianAtPeriod hA)).unique hS hlyap
  have hSk_psd : ∀ k : Fin sd.ξ, (Sk k).PosSemidef := fun k ↦
    elimSolMatrix_posSemidef (isContractingInvertible_pnoaRotMonodromy sd) (sd.φ k) (hval k)
  have hSsum_psd : Ssum.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ (hSk_psd k).smul (sd.lam_pos k).le
  have hbase_psd : (sd.𝒢₀ᵀ * Ssum * sd.𝒢₀).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hSsum_psd.mul_mul_conjTranspose_same sd.𝒢₀ᵀ
  have hsymm : (pnoaInitCov sd hval ε).IsSymm := by
    rw [pnoaInitCov_def, Matrix.IsSymm, Matrix.transpose_smul,
      (Matrix.isHermitian_iff_isSymm.mp hbase_psd.isHermitian).eq]
  exact ⟨hlyap, huniq, hsymm, hSk_psd, fun hε ↦ hbase_psd.smul hε⟩

/-- **Theorem 3.1 (Periodicity and semidefiniteness of `\Sigma_\epsilon^c(t)`, `(3.8)(ii)`)**:
for `0 ≤ ε`, `pnoaCov sd hval ε` is `θ`-periodic, symmetric, and positive semidefinite for `t ≥ 0`.
-/
theorem thm3_1_cov_periodic (hA : PNOAAssumptionOn U f Gc θ XStar) (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ t : ℝ, pnoaCov sd hval ε (t + θ) = pnoaCov sd hval ε t) ∧
      (∀ t : ℝ, (pnoaCov sd hval ε t).IsSymm) ∧
      (∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosSemidef) := by
  have ⟨hlyap, _, hsymm₀, _, hpsd₀⟩ := thm3_1_initCov_solves_lyapunov hA sd hval ε
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · exact periodicCovariance_add_period hA.continuous_jacobian hA.continuous_noise
      hA.periodic_jacobian hA.periodic_noise hlyap t
  · exact isSymm_periodicCovariance hA.continuous_jacobian hA.continuous_noise hsymm₀ ε t
  · exact posSemidef_periodicCovariance hA.continuous_jacobian hA.continuous_noise (hpsd₀ hε) hε ht

/-- **Theorem 3.1 (Spectral quadratic lower bound `(3.5)`)**: for `ε > 0`, `0 < \rho_\epsilon` and
`\mathbf{X}^\top \Sigma_\epsilon^c(0) \mathbf{X} \ge \rho_\epsilon \sum_{k=1}^\xi
(Z_{\phi_k}^2 + \sum_{j=2}^{\eta_k} (\mathbf{H}_{[1]\phi_k, j}^{(j)})^2)`. -/
theorem thm3_1_quad_lower_bound (hA : PNOAAssumptionOn U f Gc θ XStar) (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) :
    0 < pnoaSpectralLowerBound sd hval ε ∧
      pnoaSpectralLowerBound sd hval ε *
          ∑ k : Fin sd.ξ,
            (((sd.𝒢₀ *ᵥ x) (sd.φ k)) ^ 2 +
              ∑ r ∈ (Finset.Ico 1 (η k)).attach,
                (elimHistoryVec (pnoaRotMonodromy sd) (sd.φ k) (ν k) (sd.𝒢₀ *ᵥ x) (r.1 + 1)
                  ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2) ≤
        x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) := by
  refine ⟨pnoaSpectralLowerBound_pos sd hval hε, ?_⟩
  rw [pnoaSpectralLowerBound_def]
  split_ifs with hξ
  · have ⟨_, hquad, _⟩ := weightedElimSum_quad_and_posDef hξ
      (isContractingInvertible_pnoaRotMonodromy sd) sd.φ sd.lam_pos hval Matrix.PosSemidef.zero
      sd.orth_right sd.orth_left
    have hqx := hquad x
    dsimp only at hqx
    rw [add_zero] at hqx
    rw [pnoaInitCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hqx hε.le
  · have hξ0 : sd.ξ = 0 := Nat.eq_zero_of_not_pos hξ
    let : IsEmpty (Fin sd.ξ) := hξ0 ▸ Fin.isEmpty
    have hcov0 : pnoaInitCov sd hval ε = 0 := by
      rw [pnoaInitCov_def, Fintype.sum_empty, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    rw [Fintype.sum_empty, hcov0, mul_zero, Matrix.zero_mulVec, dotProduct_zero]

/-- **Theorem 3.1 (Linearized periodic Gaussian approximation `(3.3)` and `(3.6)`--`(3.10)`)**:
for any filtered independent pre-Brownian space `(ℱ, W, P)` and `ℱ 0`-measurable initial state `Z₀`
with law `\mathbb{N}_n(\mu_0, \Sigma_\epsilon^c(0))` and periodic mean
`\Phi_{C^\star}(\theta)\mu_0 = \mu_0`, we have `\mu_0 = 0`, `Z_\epsilon(t)` and
`X^\star(t) + Z_\epsilon(t)` are `θ`-periodic in distribution with Gaussian law
`\mathbb{N}_n(X^\star(t), \Sigma_\epsilon^c(t))`, and admit the multivariate Gaussian PDF when
`\Sigma_\epsilon^c(t) \succ \mathbb{O}`. -/
theorem thm3_1_linearized_sps (hA : PNOAAssumptionOn U f Gc θ XStar) (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j : Fin N, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {μ₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 ≤ ε)
    (hZ₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω))
      (multivariateGaussian μ₀ (pnoaInitCov sd hval ε)) P)
    (hper_mean : fundamentalMatrix (pnoaDriftJacobian f XStar) θ *ᵥ μ₀.ofLp = μ₀.ofLp) :
    let CStar := pnoaDriftJacobian f XStar
    let ΓStar := pnoaNoiseMatrix Gc XStar
    let Zε := linearPeriodicSDESol hW CStar ΓStar Z₀ ε
    (μ₀ = 0 ∧ ∀ t : ℝ, fundamentalMatrix CStar t *ᵥ μ₀.ofLp = 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasLaw (fun ω ↦ WithLp.toLp 2 (Zε t ω))
          (multivariateGaussian 0 (pnoaCov sd hval ε t)) P) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasLaw (fun ω ↦ WithLp.toLp 2 (XStar t + Zε t ω))
          (multivariateGaussian (WithLp.toLp 2 (XStar t)) (pnoaCov sd hval ε t)) P) ∧
      IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2 (Zε t ω)) θ ∧
      IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2 (XStar t + Zε t ω)) θ ∧
      (∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef →
        HasPDF (fun ω ↦ WithLp.toLp 2 (XStar t + Zε t ω)) P ∧
          pdf (fun ω ↦ WithLp.toLp 2 (XStar t + Zε t ω)) P =ᵐ[volume]
            multivariateGaussianPDF (WithLp.toLp 2 (XStar t)) (pnoaCov sd hval ε t)) := by
  dsimp only
  have ⟨hμ0_ofLp, hμ0_flow⟩ :=
    periodic_mean_eq_zero_of_isContractingInvertible hA.monodromy_contracting hper_mean
  have hμ0 : μ₀ = 0 := by ext i; exact congrFun hμ0_ofLp i
  subst hμ0
  have ⟨hlyap, _, _, _, hpsd₀⟩ := thm3_1_initCov_solves_lyapunov hA sd hval ε
  have hlaw_Z : ∀ t : ℝ, 0 ≤ t →
      HasLaw (fun ω ↦ WithLp.toLp 2
          (linearPeriodicSDESol hW (pnoaDriftJacobian f XStar)
            (pnoaNoiseMatrix Gc XStar) Z₀ ε t ω))
        (multivariateGaussian 0 (pnoaCov sd hval ε t)) P := fun t ht ↦ by
    rw [pnoaCov_def]
    simpa only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero] using
      hasLaw_linearPeriodicSDESol hW hc hA.continuous_jacobian hA.continuous_noise hZ₀ (hpsd₀ hε)
        hZ₀_law hε ht
  have hlaw_X : ∀ t : ℝ, 0 ≤ t →
      HasLaw (fun ω ↦ WithLp.toLp 2
          (XStar t + linearPeriodicSDESol hW (pnoaDriftJacobian f XStar)
            (pnoaNoiseMatrix Gc XStar) Z₀ ε t ω))
        (multivariateGaussian (WithLp.toLp 2 (XStar t)) (pnoaCov sd hval ε t)) P := fun t ht ↦ by
    rw [pnoaCov_def]
    simpa only [WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero] using
      hasLaw_const_add_linearPeriodicSDESol hW hc hA.continuous_jacobian hA.continuous_noise hZ₀
        (hpsd₀ hε) hZ₀_law (XStar t) hε ht
  have hper_Z : IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2
      (linearPeriodicSDESol hW (pnoaDriftJacobian f XStar)
        (pnoaNoiseMatrix Gc XStar) Z₀ ε t ω)) θ := by
    rw [isPeriodicInDist_iff]
    exact fun t ht ↦ hasLaw_linearPeriodicSDESol_add_period hW hc hA.continuous_jacobian
      hA.continuous_noise hA.periodic_jacobian hA.periodic_noise hZ₀ (hpsd₀ hε) hZ₀_law hε
      hA.period_pos.le ht hlyap
  have hper_X : IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2
      (XStar t + linearPeriodicSDESol hW (pnoaDriftJacobian f XStar)
        (pnoaNoiseMatrix Gc XStar) Z₀ ε t ω)) θ := by
    rw [isPeriodicInDist_iff]; intro t ht
    rw [(hlaw_X (t + θ) (add_nonneg ht hA.period_pos.le)).map_eq, (hlaw_X t ht).map_eq,
      hA.orbit_sol.periodic t, (thm3_1_cov_periodic hA sd hval hε).1 t]
  refine ⟨⟨rfl, hμ0_flow⟩, hlaw_Z, hlaw_X, hper_Z, hper_X, fun t ht hpos ↦ ?_⟩
  exact ⟨hasPDF_of_hasLaw_multivariateGaussian hpos (hlaw_X t ht),
    pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hpos (hlaw_X t ht)⟩

/-- **Theorem 3.1 (Unconditional existence of the linearized SPS on the product Gaussian-Wiener
space)**: for every `ε ≥ 0`, there exists `(Ω, ℱ, P)`, `W`, and `Z₀` satisfying Theorem 3.1. -/
theorem thm3_1_exists_linearized_sps (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (Z₀ : Ω → Fin n → ℝ)
      (hW : IsFilteredIndepPreBrownian ℱ W P),
      (∀ j : Fin N, ∀ᵐ ω ∂P, Continuous (W j · ω)) ∧
      Measurable[ℱ 0] Z₀ ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω))
        (multivariateGaussian 0 (pnoaInitCov sd hval ε)) P ∧
      let Xε := fun t ω ↦ XStar t + linearPeriodicSDESol hW (pnoaDriftJacobian f XStar)
        (pnoaNoiseMatrix Gc XStar) Z₀ ε t ω
      (∀ t : ℝ, 0 ≤ t →
        HasLaw (fun ω ↦ WithLp.toLp 2 (Xε t ω))
          (multivariateGaussian (WithLp.toLp 2 (XStar t)) (pnoaCov sd hval ε t)) P) ∧
      IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2 (Xε t ω)) θ ∧
      (∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef →
        HasPDF (fun ω ↦ WithLp.toLp 2 (Xε t ω)) P ∧
          pdf (fun ω ↦ WithLp.toLp 2 (Xε t ω)) P =ᵐ[volume]
            multivariateGaussianPDF (WithLp.toLp 2 (XStar t)) (pnoaCov sd hval ε t)) := by
  let S₀ := pnoaInitCov sd hval ε
  refine ⟨EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin N), inferInstance,
    pnoaProdFiltration n N, pnoaProdWiener, pnoaProdMeasure n N S₀, pnoaProdInit,
    isFilteredIndepPreBrownian_pnoaProdWiener n N S₀, ae_continuous_pnoaProdWiener n N S₀,
    measurable_pnoaProdInit n N, hasLaw_pnoaProdInit n N S₀, ?_⟩
  have hthm := thm3_1_linearized_sps hA sd hval
    (isFilteredIndepPreBrownian_pnoaProdWiener n N S₀) (ae_continuous_pnoaProdWiener n N S₀)
    (measurable_pnoaProdInit n N) hε (hasLaw_pnoaProdInit n N S₀) (by simp)
  exact ⟨hthm.2.2.1, hthm.2.2.2.2.1, hthm.2.2.2.2.2⟩

end Theorem3_1

/-! ### 5. Remark 3.2 (, `(3.35)`) -/

section Remark3_2

open scoped Matrix.Norms.L2Operator

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

private def conjMatCLM {m : ℕ} (L R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun X := L * X * R
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := (continuous_const.mul continuous_id).mul continuous_const

/-- **Remark 3.2 (Stein series representation `(3.35)`)**: `\Sigma_\epsilon^c(0)` equals the
convergent Stein series `\epsilon \sum_{i=1}^\infty \Phi_{C^\star}^i(\theta) G(\theta)
(\Phi_{C^\star}^i(\theta))^\top` and its integral series `(3.35)`. -/
theorem rem3_2_initCov_eq_steinSeries (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) :
    let CStar := pnoaDriftJacobian f XStar
    let ΓStar := pnoaNoiseMatrix Gc XStar
    let Φθ := fundamentalMatrix CStar θ
    pnoaInitCov sd hval ε = ε • Matrix.steinSeries Φθᵀ (pnoaGramianAtPeriod hA) ∧
      HasSum (fun i : ℕ ↦ ε • (Φθ ^ (i + 1) * diffusionGramian CStar ΓStar θ * (Φθᵀ ^ (i + 1))))
        (pnoaInitCov sd hval ε) ∧
      pnoaInitCov sd hval ε =
        ε • ∑' i : ℕ, Φθ ^ (i + 1) * diffusionGramian CStar ΓStar θ * (Φθᵀ ^ (i + 1)) ∧
      pnoaInitCov sd hval ε =
        ε • ∑' i : ℕ, ∫ t in (0 : ℝ)..θ,
          (Φθ ^ (i + 1) * fundamentalMatrixInv CStar t * ΓStar t) *
            (Φθ ^ (i + 1) * fundamentalMatrixInv CStar t * ΓStar t)ᵀ := by
  dsimp only
  let CStar := pnoaDriftJacobian f XStar
  let ΓStar := pnoaNoiseMatrix Gc XStar
  let Φθ := fundamentalMatrix CStar θ
  let Gθ := diffusionGramian CStar ΓStar θ
  have hstein : Matrix.steinLinearMap Φθᵀ (pnoaInitCov sd hval ε) = ε • pnoaGramianAtPeriod hA :=
    (discreteLyapunovOp_eq_zero_iff _ _ _).mp (thm3_1_initCov_solves_lyapunov hA sd hval ε).1
  have hschurT : Φθᵀ.IsSchurStable := hA.monodromy_contracting.isSchurStable.transpose
  have hS_eq : pnoaInitCov sd hval ε = Matrix.steinSeries Φθᵀ (ε • pnoaGramianAtPeriod hA) :=
    hschurT.eq_steinSeries_of_steinLinearMap_eq hstein
  have hsmul : Matrix.steinSeries Φθᵀ (ε • pnoaGramianAtPeriod hA) =
      ε • Matrix.steinSeries Φθᵀ (pnoaGramianAtPeriod hA) := by
    rw [Matrix.steinSeries_def, Matrix.steinSeries_def]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, tsum_const_smul'' ε]
  have hmain : pnoaInitCov sd hval ε = ε • Matrix.steinSeries Φθᵀ (pnoaGramianAtPeriod hA) :=
    hS_eq.trans hsmul
  have hterm : ∀ i : ℕ, (Φθᵀᵀ ^ i) * pnoaGramianAtPeriod hA * (Φθᵀ ^ i) =
      Φθ ^ (i + 1) * Gθ * (Φθᵀ ^ (i + 1)) := fun i ↦ by
    rw [Matrix.transpose_transpose, pnoaGramianAtPeriod_def]
    calc (Φθ ^ i) * (Φθ * Gθ * Φθᵀ) * (Φθᵀ ^ i)
        = (Φθ ^ i * Φθ) * Gθ * (Φθᵀ * Φθᵀ ^ i) := by simp only [Matrix.mul_assoc]
      _ = Φθ ^ (i + 1) * Gθ * (Φθᵀ ^ (i + 1)) := by rw [← pow_succ, ← pow_succ']
  have hhasSum_base : HasSum (fun i : ℕ ↦ Φθ ^ (i + 1) * Gθ * (Φθᵀ ^ (i + 1)))
      (Matrix.steinSeries Φθᵀ (pnoaGramianAtPeriod hA)) := by
    simpa only [hterm] using hschurT.hasSum_steinSeries (pnoaGramianAtPeriod hA)
  have hint_eq : ∀ i : ℕ, Φθ ^ (i + 1) * Gθ * (Φθᵀ ^ (i + 1)) =
      ∫ t in (0 : ℝ)..θ, (Φθ ^ (i + 1) * fundamentalMatrixInv CStar t * ΓStar t) *
        (Φθ ^ (i + 1) * fundamentalMatrixInv CStar t * ΓStar t)ᵀ := fun i ↦ by
    let L := conjMatCLM (Φθ ^ (i + 1)) (Φθᵀ ^ (i + 1))
    have hc := L.intervalIntegral_comp_comm
      ((continuous_diffusionIntegrand hA.continuous_jacobian hA.continuous_noise
        ).intervalIntegrable (μ := volume) 0 θ)
    change L Gθ = _
    dsimp only [Gθ]
    rw [diffusionGramian_def, ← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change Φθ ^ (i + 1) * ((fundamentalMatrixInv CStar t * ΓStar t) *
      (fundamentalMatrixInv CStar t * ΓStar t)ᵀ) * (Φθᵀ ^ (i + 1)) = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.transpose_pow]
    simp only [Matrix.mul_assoc]
  refine ⟨hmain, by rw [hmain]; exact hhasSum_base.const_smul ε, ?_, ?_⟩
  · rw [hmain, hhasSum_base.tsum_eq]
  · rw [hmain, ← hhasSum_base.tsum_eq]
    congr 1
    exact congrArg tsum (funext hint_eq)

/-- **Remark 3.2 (`L690`)**: `\mathbf{X}^\top \Sigma_\epsilon^c(t) \mathbf{X} \ge
(\Phi_{C^\star}^\top(t)\mathbf{X})^\top \Sigma_\epsilon^c(0)
(\Phi_{C^\star}^\top(t)\mathbf{X})` for `ε ≥ 0` and `t ≥ 0`. -/
theorem rem3_2_cov_quad_ge (hA : PNOAAssumptionOn U f Gc θ XStar) (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (x : Fin n → ℝ) :
    ((fundamentalMatrix (pnoaDriftJacobian f XStar) t)ᵀ *ᵥ x) ⬝ᵥ
        (pnoaInitCov sd hval ε *ᵥ ((fundamentalMatrix (pnoaDriftJacobian f XStar) t)ᵀ *ᵥ x)) ≤
      x ⬝ᵥ (pnoaCov sd hval ε t *ᵥ x) := by
  let Φt := fundamentalMatrix (pnoaDriftJacobian f XStar) t
  let Gt := diffusionGramian (pnoaDriftJacobian f XStar) (pnoaNoiseMatrix Gc XStar) t
  have hGt_nn : 0 ≤ (Φtᵀ *ᵥ x) ⬝ᵥ (Gt *ᵥ (Φtᵀ *ᵥ x)) := by
    simpa only [star_trivial] using
      (posSemidef_diffusionGramian hA.continuous_jacobian hA.continuous_noise ht
        ).dotProduct_mulVec_nonneg (Φtᵀ *ᵥ x)
  have hexp : x ⬝ᵥ (pnoaCov sd hval ε t *ᵥ x) =
      (Φtᵀ *ᵥ x) ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ (Φtᵀ *ᵥ x)) +
        ε * ((Φtᵀ *ᵥ x) ⬝ᵥ (Gt *ᵥ (Φtᵀ *ᵥ x))) := by
    rw [pnoaCov_def, periodicCovariance_def]
    change x ⬝ᵥ ((Φt * (pnoaInitCov sd hval ε + ε • Gt) * Φtᵀ) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  linarith [mul_nonneg hε hGt_nn]

/-- **Remark 3.2 (`L688`)**: for `ε ≥ 0`, `\Sigma_\epsilon^c(0) \succ \mathbb{O}` iff its
quadratic-form nullspace is trivial (`\mathbf{Z} = \mathcal{G}_0\mathbf{X} = 0`, or
`\mathbf{X} = 0`). -/
theorem rem3_2_posDef_iff_ker_zero (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((pnoaInitCov sd hval ε).PosDef ↔
        ∀ x : Fin n → ℝ, x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) = 0 → sd.𝒢₀ *ᵥ x = 0) ∧
      ((pnoaInitCov sd hval ε).PosDef ↔
        ∀ x : Fin n → ℝ, x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) = 0 → x = 0) := by
  have hpsd := (thm3_1_initCov_solves_lyapunov hA sd hval ε).2.2.2.2 hε
  have hsymm := (thm3_1_initCov_solves_lyapunov hA sd hval ε).2.2.1
  have hiff_x : (pnoaInitCov sd hval ε).PosDef ↔
      ∀ x : Fin n → ℝ, x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) = 0 → x = 0 := by
    refine ⟨fun hpd x hx ↦ by_contra fun hx0 ↦ lt_irrefl 0 ?_, fun hker ↦ ?_⟩
    · simpa [hx] using hpd.dotProduct_mulVec_pos hx0
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans hsymm) fun x hx ↦ ?_
      rw [star_trivial]
      have hnn : 0 ≤ x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) := by
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
      exact lt_of_le_of_ne hnn fun heq ↦ hx (hker x heq.symm)
  have hiff_z : (∀ x : Fin n → ℝ, x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) = 0 → sd.𝒢₀ *ᵥ x = 0) ↔
      ∀ x : Fin n → ℝ, x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) = 0 → x = 0 := by
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ by rw [h x hx, Matrix.mulVec_zero]⟩
    calc x = (sd.𝒢₀ᵀ * sd.𝒢₀) *ᵥ x := by rw [sd.orth_left, Matrix.one_mulVec]
      _ = sd.𝒢₀ᵀ *ᵥ (sd.𝒢₀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h x hx, Matrix.mulVec_zero]
  exact ⟨hiff_x.trans hiff_z.symm, hiff_x⟩

end Remark3_2

/-! ### 6. Proposition 3.1 (, `(3.36)`--`(3.40)`) & Remark 3.3 -/

section AutonomousSpecialization

open scoped Matrix.Norms.L2Operator

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

/-- **Proposition 3.1 (, `(3.36)`--`(3.40)`)**: when `f(t, x) = f₀(x)` is
autonomous, `XStar` is a constant equilibrium `XStar t = XStar 0`, `C^\star(t) ≡ C^*`, and
`\Sigma_\epsilon^c(t)` solves both `(3.38)` and `(3.36)`. -/
theorem prop3_1_autonomous {f₀ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    (hA : PNOAAssumptionOn U (fun _ ↦ f₀) Gc θ XStar) (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε t : ℝ) :
    let C₀ := spatialJacobian f₀ (XStar 0)
    let ΓStar := pnoaNoiseMatrix Gc XStar
    (∀ s : ℝ, XStar s = XStar 0) ∧ f₀ (XStar 0) = 0 ∧
      (∀ x_eq ∈ U, f₀ x_eq = 0 → x_eq = XStar 0) ∧
      (pnoaDriftJacobian (fun _ ↦ f₀) XStar = fun _ ↦ C₀) ∧
      HasDerivAt (pnoaCov sd hval ε)
        (C₀ * pnoaCov sd hval ε t + pnoaCov sd hval ε t * C₀ᵀ + ε • (ΓStar t * (ΓStar t)ᵀ)) t ∧
      discreteLyapunovOp (pnoaCov sd hval ε t) (NormedSpace.exp (θ • C₀))
        (ε • ∫ s in (0 : ℝ)..θ,
          (NormedSpace.exp ((θ - s) • C₀) * ΓStar (t + s)) *
            (NormedSpace.exp ((θ - s) • C₀) * ΓStar (t + s))ᵀ) = 0 ∧
      continuousLyapunovOp (pnoaCov sd hval ε t) C₀
        (ε • (ΓStar t * (ΓStar t)ᵀ) - deriv (pnoaCov sd hval ε) t) = 0 := by
  dsimp only
  have ⟨hX_const, hf0_eq, huniq⟩ :=
    autonomous_periodic_orbit_eq_const hA.period_pos hA.orbit_sol hA.orbit_unique
  let C₀ := spatialJacobian f₀ (XStar 0)
  have hC_const : pnoaDriftJacobian (fun _ ↦ f₀) XStar = fun _ ↦ C₀ := by
    ext s i j; simp only [pnoaDriftJacobian_apply, hX_const s, C₀]
  have hcov_eq : pnoaCov sd hval ε =
      periodicCovariance (fun _ ↦ C₀) (pnoaNoiseMatrix Gc XStar) (pnoaInitCov sd hval ε) ε := by
    ext s i j; rw [pnoaCov_def, hC_const]
  have hlyap := (thm3_1_initCov_solves_lyapunov hA sd hval ε).1
  rw [pnoaGramianAtPeriod_def, hC_const] at hlyap
  have hderiv := hasDerivAt_periodicCovariance_const C₀ hA.continuous_noise
    (pnoaInitCov sd hval ε) ε t
  have hdisc := periodicCovariance_discreteLyapunov_const C₀ hA.continuous_noise hA.periodic_noise
    hlyap t
  have hcont_lyap := prop3_1_continuousLyapunov_const C₀ hA.continuous_noise
    (pnoaInitCov sd hval ε) ε t
  rw [← hcov_eq] at hderiv hdisc hcont_lyap
  exact ⟨hX_const, hf0_eq, huniq, hC_const, hderiv, hdisc, hcont_lyap⟩

/-- **Remark 3.3**: when both `f` and `G_c` are time-independent, `C^*` is
Hurwitz stable (from `hA.monodromy_contracting`) and `\Sigma_\epsilon^c(t)` reduces to the
stationary covariance
`\epsilon \int_0^\infty e^{C^* s} \Gamma^* (\Gamma^*)^\top e^{(C^*)^\top s}\,ds`. -/
theorem rem3_3_stationary {f₀ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Gc₀ : (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    (hA : PNOAAssumptionOn U (fun _ ↦ f₀) (fun _ ↦ Gc₀) θ XStar) (sd : PNOASpectralData hA)
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) :
    let C₀ := spatialJacobian f₀ (XStar 0)
    let Γ₀ := Gc₀ (XStar 0)
    pnoaInitCov sd hval ε = ε • Matrix.infiniteControllabilityGramian C₀ Γ₀ ∧
      (∀ t : ℝ, pnoaCov sd hval ε t = ε • Matrix.infiniteControllabilityGramian C₀ Γ₀) ∧
      (∀ t : ℝ, deriv (pnoaCov sd hval ε) t = 0) ∧
      (∀ t : ℝ, continuousLyapunovOp (pnoaCov sd hval ε t) C₀ (ε • (Γ₀ * Γ₀ᵀ)) = 0) := by
  dsimp only
  have hX_const := (autonomous_periodic_orbit_eq_const hA.period_pos hA.orbit_sol hA.orbit_unique).1
  let C₀ := spatialJacobian f₀ (XStar 0)
  let Γ₀ := Gc₀ (XStar 0)
  have hC_const : pnoaDriftJacobian (fun _ ↦ f₀) XStar = fun _ ↦ C₀ := by
    ext s i j; simp only [pnoaDriftJacobian_apply, hX_const s, C₀]
  have hΓ_const : pnoaNoiseMatrix (fun _ ↦ Gc₀) XStar = fun _ ↦ Γ₀ := by
    ext s i j; simp only [pnoaNoiseMatrix_apply, hX_const s, Γ₀]
  have hC₀ : C₀.IsHurwitzStable := by
    refine isHurwitzStable_of_fundamentalMatrix_const_isSchurStable hA.period_pos ?_
    rw [← hC_const]
    exact hA.monodromy_contracting.isSchurStable
  have hcov_eq : pnoaCov sd hval ε =
      periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) (pnoaInitCov sd hval ε) ε := by
    ext s i j; rw [pnoaCov_def, hC_const, hΓ_const]
  have hlyap := (thm3_1_initCov_solves_lyapunov hA sd hval ε).1
  rw [pnoaGramianAtPeriod_def, hC_const, hΓ_const] at hlyap
  have hstat := rem3_3_stationary_const hC₀ Γ₀ hA.period_pos ε hlyap
  rw [← hcov_eq] at hstat
  exact hstat

end AutonomousSpecialization

/-! ### 7. Theorem 3.2 (, Algorithm 2, `(3.41)`--`(3.46)`) -/

section Theorem3_2

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

/-- Auxiliary residual covariance matrix `\Sigma_{\mathrm{aux}}` from `(3.45)`. -/
def pnoaAuxCov (_hA : PNOAAssumptionOn U f Gc θ XStar) {ξBar : ℕ} (lamΔ : ℝ)
    (φBar : Fin ξBar → Fin n) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ε • Matrix.steinSeries (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)ᵀ
    (pnoaGramianAtPeriod _hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k))

theorem pnoaAuxCov_def (hA : PNOAAssumptionOn U f Gc θ XStar) {ξBar : ℕ} (lamΔ : ℝ)
    (φBar : Fin ξBar → Fin n) (ε : ℝ) :
    pnoaAuxCov hA lamΔ φBar ε =
      ε • Matrix.steinSeries (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)ᵀ
        (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k)) := by rfl

@[simp, grind =]
theorem pnoaAuxCov_apply (hA : PNOAAssumptionOn U f Gc θ XStar) {ξBar : ℕ} (lamΔ : ℝ)
    (φBar : Fin ξBar → Fin n) (ε : ℝ) (i j : Fin n) :
    pnoaAuxCov hA lamΔ φBar ε i j =
      (ε • Matrix.steinSeries (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)ᵀ
        (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k))) i j := by rfl

/-- Modified spectral lower-bound constant `\overline{\rho}_\epsilon > 0` from `(3.44)`, equal to
`\epsilon \lambda_\vartriangle^+` when `\overline{\xi} = 0`. -/
def pnoaModSpectralLowerBound (hA : PNOAAssumptionOn U f Gc θ XStar) {ξBar : ℕ}
    (φBar : Fin ξBar → Fin n) {ηBar : Fin ξBar → ℕ} {νBar : Fin ξBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ξBar,
      IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
        (φBar k) (ηBar k) (νBar k))
    (lamΔ ε : ℝ) : ℝ :=
  if hξBar : 0 < ξBar then
    (ε * lamΔ) * elimWeightedLowerBound hξBar hA.monodromy_contracting φBar (fun _ ↦ 1) hvalBar
  else ε * lamΔ

theorem pnoaModSpectralLowerBound_def (hA : PNOAAssumptionOn U f Gc θ XStar) {ξBar : ℕ}
    (φBar : Fin ξBar → Fin n) {ηBar : Fin ξBar → ℕ} {νBar : Fin ξBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ξBar,
      IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
        (φBar k) (ηBar k) (νBar k))
    (lamΔ ε : ℝ) :
    pnoaModSpectralLowerBound hA φBar hvalBar lamΔ ε =
      if hξBar : 0 < ξBar then
        (ε * lamΔ) * elimWeightedLowerBound hξBar hA.monodromy_contracting φBar (fun _ ↦ 1) hvalBar
      else ε * lamΔ := by rfl

theorem pnoaModSpectralLowerBound_pos (hA : PNOAAssumptionOn U f Gc θ XStar) {ξBar : ℕ}
    (φBar : Fin ξBar → Fin n) {ηBar : Fin ξBar → ℕ} {νBar : Fin ξBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ξBar,
      IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
        (φBar k) (ηBar k) (νBar k))
    {lamΔ ε : ℝ} (hlamΔ : 0 < lamΔ) (hε : 0 < ε) :
    0 < pnoaModSpectralLowerBound hA φBar hvalBar lamΔ ε := by
  rw [pnoaModSpectralLowerBound_def]
  split_ifs with hξBar
  · exact mul_pos (mul_pos hε hlamΔ)
      (elimWeightedLowerBound_pos hξBar hA.monodromy_contracting φBar (fun _ ↦ zero_lt_one) hvalBar)
  · exact mul_pos hε hlamΔ

/-- **Theorem 3.2 (Auxiliary equation `(3.45)` and decomposition `(3.46)`)**: under `(3.41)`,
`\Sigma_{\mathrm{aux}}` solves `(3.45)`, is positive semidefinite for `ε ≥ 0`, and splits
`\Sigma_\epsilon^c(0)`. -/
theorem thm3_2_auxCov_solves_lyapunov (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ξBar : ℕ} {lamΔ : ℝ} {φBar : Fin ξBar → Fin n}
    (h341 : (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k)).PosSemidef)
    {ηBar : Fin ξBar → ℕ} {νBar : Fin ξBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ξBar,
      IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
        (φBar k) (ηBar k) (νBar k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    let Φθ := fundamentalMatrix (pnoaDriftJacobian f XStar) θ
    discreteLyapunovOp (pnoaAuxCov hA lamΔ φBar ε) Φθ
        (ε • (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k))) = 0 ∧
      (pnoaAuxCov hA lamΔ φBar ε).PosSemidef ∧
      pnoaInitCov sd hval ε =
        (ε * lamΔ) • ∑ k : Fin ξBar,
            elimSolMatrix hA.monodromy_contracting (φBar k) (hvalBar k) +
          pnoaAuxCov hA lamΔ φBar ε := by
  dsimp only
  let Φθ := fundamentalMatrix (pnoaDriftJacobian f XStar) θ
  let Q := pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k)
  have hschurT : Φθᵀ.IsSchurStable := hA.monodromy_contracting.isSchurStable.transpose
  have hlyap_base : discreteLyapunovOp (Matrix.steinSeries Φθᵀ Q) Φθ Q = 0 :=
    (discreteLyapunovOp_eq_zero_iff _ Φθ Q).mpr (hschurT.steinLinearMap_steinSeries Q)
  have hlyap_aux : discreteLyapunovOp (pnoaAuxCov hA lamΔ φBar ε) Φθ (ε • Q) = 0 := by
    rw [pnoaAuxCov_def, discreteLyapunovOp_smul, hlyap_base, smul_zero]
  have hpsd_aux : (pnoaAuxCov hA lamΔ φBar ε).PosSemidef := by
    rw [pnoaAuxCov_def]; exact (hschurT.posSemidef_steinSeries h341).smul hε
  have hsum_lyap :
      discreteLyapunovOp
        ((ε * lamΔ) • ∑ k : Fin ξBar,
            elimSolMatrix hA.monodromy_contracting (φBar k) (hvalBar k) +
          pnoaAuxCov hA lamΔ φBar ε)
        Φθ (ε • pnoaGramianAtPeriod hA) = 0 := by
    have hhat : discreteLyapunovOp
        (∑ k : Fin ξBar, elimSolMatrix hA.monodromy_contracting (φBar k) (hvalBar k))
        Φθ (∑ k : Fin ξBar, diagUnit n (φBar k)) = 0 :=
      discreteLyapunovOp_sum Finset.univ _ _ Φθ fun k _ ↦
        discreteLyapunovOp_elimSolMatrix_eq_zero hA.monodromy_contracting (φBar k) (hvalBar k)
    have hadd := discreteLyapunovOp_add
      ((ε * lamΔ) • ∑ k : Fin ξBar, elimSolMatrix hA.monodromy_contracting (φBar k) (hvalBar k))
      (pnoaAuxCov hA lamΔ φBar ε) Φθ ((ε * lamΔ) • ∑ k : Fin ξBar, diagUnit n (φBar k)) (ε • Q)
    rw [discreteLyapunovOp_smul, hhat, smul_zero, hlyap_aux, zero_add] at hadd
    rwa [show (ε * lamΔ) • ∑ k : Fin ξBar, diagUnit n (φBar k) + ε • Q =
        ε • pnoaGramianAtPeriod hA by
      dsimp only [Q]; rw [smul_sub, ← mul_smul, add_sub_cancel]] at hadd
  exact ⟨hlyap_aux, hpsd_aux, ((thm3_1_initCov_solves_lyapunov hA sd hval ε).2.1 _ hsum_lyap).symm⟩

/-- **Theorem 3.2 (, Algorithm 2, `(3.42)`)**: under Assumption 2.1 and `(3.41)`,
`\mathbf{X}^\top \Sigma_\epsilon^c(0) \mathbf{X} \ge \overline{\rho}_\epsilon
\sum_{k=1}^{\overline{\xi}} (X_{\overline{\phi}_k}^2 + \sum_{j=2}^{\overline{\eta}_k}
(\mathbf{H}_{[2]\overline{\phi}_k, j}^{(j)})^2)` with `\overline{\rho}_\epsilon > 0`. -/
theorem thm3_2_mod_quad_lower_bound (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ξBar : ℕ} {lamΔ : ℝ} {φBar : Fin ξBar → Fin n}
    (h341 : (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k)).PosSemidef)
    (hlamΔ : 0 < lamΔ) (_hφBar : StrictMono φBar)
    {ηBar : Fin ξBar → ℕ} {νBar : Fin ξBar → ℕ → Fin n}
    (hvalBar : ∀ k : Fin ξBar,
      IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
        (φBar k) (ηBar k) (νBar k))
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) :
    0 < pnoaModSpectralLowerBound hA φBar hvalBar lamΔ ε ∧
      pnoaModSpectralLowerBound hA φBar hvalBar lamΔ ε *
          ∑ k : Fin ξBar,
            ((x (φBar k)) ^ 2 +
              ∑ r ∈ (Finset.Ico 1 (ηBar k)).attach,
                (elimHistoryVec (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
                  (φBar k) (νBar k) x (r.1 + 1)
                  ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hvalBar k).le_n⟩) ^ 2) ≤
        x ⬝ᵥ (pnoaInitCov sd hval ε *ᵥ x) := by
  have ⟨_, haux_psd, hdecomp⟩ :=
    thm3_2_auxCov_solves_lyapunov hA sd hval h341 hvalBar hε.le
  refine ⟨pnoaModSpectralLowerBound_pos hA φBar hvalBar hlamΔ hε, ?_⟩
  rw [pnoaModSpectralLowerBound_def]
  split_ifs with hξBar
  · have ⟨_, hquad, _⟩ := weightedElimSum_quad_and_posDef hξBar hA.monodromy_contracting
      φBar (fun _ ↦ mul_pos hε hlamΔ) hvalBar haux_psd (G := 1) (by simp) (by simp)
    have hqx := hquad x
    dsimp only at hqx
    simp only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hqx
    have hS_eq :
        (∑ k : Fin ξBar, (ε * lamΔ) • elimSolMatrix hA.monodromy_contracting (φBar k) (hvalBar k) +
            pnoaAuxCov hA lamΔ φBar ε) = pnoaInitCov sd hval ε := by
      rw [hdecomp, Finset.smul_sum]
    have hrho_eq :
        elimWeightedLowerBound hξBar hA.monodromy_contracting φBar (fun _ ↦ ε * lamΔ) hvalBar =
          (ε * lamΔ) *
            elimWeightedLowerBound hξBar hA.monodromy_contracting φBar (fun _ ↦ 1) hvalBar := by
      simp only [elimWeightedLowerBound_def]
      have hne : (Finset.univ : Finset (Fin ξBar)).Nonempty := ⟨⟨0, hξBar⟩, Finset.mem_univ _⟩
      let f1 : Fin ξBar → ℝ := fun k ↦
        elimMinEig hA.monodromy_contracting (φBar k) (hvalBar k) * 1 *
          (elimPivotProd (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
            (φBar k) (νBar k) (ηBar k)) ^ 2
      have heq_f : (fun k : Fin ξBar ↦
          elimMinEig hA.monodromy_contracting (φBar k) (hvalBar k) * (ε * lamΔ) *
            (elimPivotProd (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
              (φBar k) (νBar k) (ηBar k)) ^ 2) =
          fun k : Fin ξBar ↦ (ε * lamΔ) * f1 k := funext fun k ↦ by dsimp only [f1]; ring
      rw [heq_f]
      have hpos := mul_pos hε hlamΔ
      exact le_antisymm
        ((div_le_iff₀' hpos).mp (Finset.le_inf' hne f1 fun k _ ↦
          (div_le_iff₀' hpos).mpr (Finset.inf'_le (fun j ↦ (ε * lamΔ) * f1 j) (Finset.mem_univ k))))
        (Finset.le_inf' hne (fun j ↦ (ε * lamΔ) * f1 j) fun k _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le f1 (Finset.mem_univ k)) hpos.le)
    rwa [hS_eq, hrho_eq] at hqx
  · have hξ0 : ξBar = 0 := Nat.eq_zero_of_not_pos hξBar
    subst hξ0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    simpa only [star_trivial] using
      ((thm3_1_initCov_solves_lyapunov hA sd hval ε).2.2.2.2 hε.le).dotProduct_mulVec_nonneg x

end Theorem3_2

/-! ### 8. Corollary 3.1 & Remark 3.4 (, `(3.47)`) -/

section Corollary3_1AndRemark3_4

variable {n N : ℕ} {U : Set (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ} {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)}

private lemma posDef_of_fin_zero {M : Matrix (Fin 0) (Fin 0) ℝ} : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans (by ext i; exact i.elim0))
    fun x hx ↦ absurd (Subsingleton.elim x 0) hx

/-- **Corollary 3.1**: under Assumption 2.1 and `ε > 0`, if any of `(i)` `\xi = n`,
`(ii)` `\eta_{k_1} = n`, `(iii)` `\overline{\xi} = n`, or `(iv)` `\overline{\eta}_{k_2} = n` holds
(with `(3.41)` in `(iii)`/`(iv)`), then `\Sigma_\epsilon^c(0) \succ \mathbb{O}` and
`\Sigma_\epsilon^c(t) \succ \mathbb{O}` for all `t ≥ 0`. -/
theorem cor3_1_posDef_of_conditions (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    {ε : ℝ} (hε : 0 < ε)
    (hcond :
      sd.ξ = n ∨
      (∃ k₁ : Fin sd.ξ, η k₁ = n) ∨
      (∃ (ξBar : ℕ) (lamΔ : ℝ) (φBar : Fin ξBar → Fin n),
        0 < lamΔ ∧ StrictMono φBar ∧
        (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k)).PosSemidef ∧
        ∃ (ηBar : Fin ξBar → ℕ) (νBar : Fin ξBar → ℕ → Fin n)
          (_hvalBar : ∀ k : Fin ξBar,
            IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
              (φBar k) (ηBar k) (νBar k)),
          ξBar = n ∨ ∃ k₂ : Fin ξBar, ηBar k₂ = n)) :
    (pnoaInitCov sd hval ε).PosDef ∧ ∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef := by
  have hinit : (pnoaInitCov sd hval ε).PosDef := by
    by_cases hn : n = 0
    · subst hn; exact posDef_of_fin_zero
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have h12 : ∀ hξ : 0 < sd.ξ, Function.Surjective sd.φ ∨ (∃ k₁, η k₁ = n) →
          (pnoaInitCov sd hval ε).PosDef := fun hξ h ↦ by
        have hpd := (weightedElimSum_quad_and_posDef hξ
          (isContractingInvertible_pnoaRotMonodromy sd) sd.φ sd.lam_pos hval
          Matrix.PosSemidef.zero sd.orth_right sd.orth_left).2.2 h
        rw [add_zero] at hpd
        exact hpd.smul hε
      have h34 : ∀ {ξBar : ℕ} {lamΔ : ℝ} {φBar : Fin ξBar → Fin n}
          {ηBar : Fin ξBar → ℕ} {νBar : Fin ξBar → ℕ → Fin n},
          0 < lamΔ →
          (pnoaGramianAtPeriod hA - lamΔ • ∑ k : Fin ξBar, diagUnit n (φBar k)).PosSemidef →
          (∀ k : Fin ξBar,
            IsElimPivotChain (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)
              (φBar k) (ηBar k) (νBar k)) →
          0 < ξBar → Function.Surjective φBar ∨ (∃ k₂, ηBar k₂ = n) →
          (pnoaInitCov sd hval ε).PosDef :=
        fun {ξBar lamΔ φBar ηBar νBar} hlamΔ h341 hvalBar hξBar h ↦ by
          have ⟨_, haux_psd, hdecomp⟩ :=
            thm3_2_auxCov_solves_lyapunov hA sd hval h341 hvalBar hε.le
          have hpd := (weightedElimSum_quad_and_posDef hξBar hA.monodromy_contracting φBar
            (fun _ ↦ mul_pos hε hlamΔ) hvalBar haux_psd (G := 1) (by simp) (by simp)).2.2 h
          have hS_eq : 1ᵀ * (∑ k : Fin ξBar, (ε * lamΔ) •
                elimSolMatrix hA.monodromy_contracting (φBar k) (hvalBar k) +
              pnoaAuxCov hA lamΔ φBar ε) * 1 = pnoaInitCov sd hval ε := by
            simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hdecomp,
              Finset.smul_sum]
          rwa [hS_eq] at hpd
      rcases hcond with h1 | ⟨k₁, hk1⟩ |
          ⟨ξBar, lamΔ, φBar, hlamΔ, hφBar, h341, ηBar, νBar, hvalBar, h3 | ⟨k₂, hk2⟩⟩
      · exact h12 (by rw [h1]; exact hn_pos)
          (Or.inl ((Fintype.bijective_iff_injective_and_card sd.φ).mpr
            ⟨sd.φ_strictMono.injective, by simp [h1]⟩).2)
      · exact h12 (Fin.pos k₁) (Or.inr ⟨k₁, hk1⟩)
      · exact h34 hlamΔ h341 hvalBar (by rw [h3]; exact hn_pos)
          (Or.inl ((Fintype.bijective_iff_injective_and_card φBar).mpr
            ⟨hφBar.injective, by simp [h3]⟩).2)
      · exact h34 hlamΔ h341 hvalBar (Fin.pos k₂) (Or.inr ⟨k₂, hk2⟩)
  exact ⟨hinit, fun t ht ↦ periodicCovariance_posDef_of_posDef_zero
    hA.continuous_jacobian hA.continuous_noise hinit hε.le ht⟩

/-- **Remark 3.4 (, periodic linear diffusion `(3.47)`)**: if `G_c(t, x) G_c(t, x)^\top
= \mathrm{diag}(\sigma_1^2(t) x_1^2, \dots, \sigma_n^2(t) x_n^2)` with `\sigma_i(t) > 0` and
`X^\star_i(t) \neq 0` for all `t, i`, then `\Gamma^\star(t)\Gamma^\star(t)^\top \succ \mathbb{O}`,
`pnoaGramianAtPeriod hA \succ \mathbb{O}`, `\xi = n`, and `\Sigma_\epsilon^c(t) \succ \mathbb{O}`
for all `t ≥ 0` and `ε > 0`. -/
theorem rem3_4_periodic_linear_diffusion (hA : PNOAAssumptionOn U f Gc θ XStar)
    (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin n}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (σ : Fin n → ℝ → ℝ) (hσ_pos : ∀ (i : Fin n) (t : ℝ), 0 < σ i t)
    (hGc_diag : ∀ (t : ℝ) (x : Fin n → ℝ),
      Gc t x * (Gc t x)ᵀ = Matrix.diagonal fun i ↦ (σ i t) ^ 2 * (x i) ^ 2)
    (hX_ne : ∀ (t : ℝ) (i : Fin n), XStar t i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (∀ t : ℝ, (pnoaNoiseMatrix Gc XStar t * (pnoaNoiseMatrix Gc XStar t)ᵀ).PosDef) ∧
      (pnoaGramianAtPeriod hA).PosDef ∧ sd.ξ = n ∧ (pnoaInitCov sd hval ε).PosDef ∧
      ∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef := by
  let CStar := pnoaDriftJacobian f XStar
  let ΓStar := pnoaNoiseMatrix Gc XStar
  have hΓ_pd : ∀ t : ℝ, (ΓStar t * (ΓStar t)ᵀ).PosDef := fun t ↦ by
    dsimp only [ΓStar]
    rw [pnoaNoiseMatrix_def, hGc_diag t (XStar t), Matrix.posDef_diagonal_iff]
    exact fun i ↦ mul_pos (sq_pos_of_pos (hσ_pos i t)) (sq_pos_of_ne_zero (hX_ne t i))
  have hGθ_pd : (diffusionGramian CStar ΓStar θ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
        (isSymm_diffusionGramian hA.continuous_jacobian hA.continuous_noise θ)) fun v hv ↦ ?_
    rw [star_trivial, dotProduct_diffusionGramian_mulVec hA.continuous_jacobian
      hA.continuous_noise v θ]
    let g : ℝ → ℝ := fun s ↦ v ⬝ᵥ (((fundamentalMatrixInv CStar s * ΓStar s) *
      (fundamentalMatrixInv CStar s * ΓStar s)ᵀ) *ᵥ v)
    have hg_cont : Continuous g := Continuous.dotProduct continuous_const
      ((continuous_diffusionIntegrand hA.continuous_jacobian hA.continuous_noise).matrix_mulVec
        continuous_const)
    have hg_pos : ∀ s : ℝ, 0 < g s := fun s ↦ by
      have heq : g s = ((fundamentalMatrixInv CStar s)ᵀ *ᵥ v) ⬝ᵥ
          ((ΓStar s * (ΓStar s)ᵀ) *ᵥ ((fundamentalMatrixInv CStar s)ᵀ *ᵥ v)) := by
        dsimp only [g]
        rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
          Matrix.mul_assoc (fundamentalMatrixInv CStar s), ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hw_ne : (fundamentalMatrixInv CStar s)ᵀ *ᵥ v ≠ 0 := fun hw0 ↦ hv <| by
        have h1 : (fundamentalMatrix CStar s)ᵀ *ᵥ ((fundamentalMatrixInv CStar s)ᵀ *ᵥ v) = 0 := by
          rw [hw0, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          fundamentalMatrixInv_mul_fundamentalMatrix hA.continuous_jacobian s,
          Matrix.transpose_one, Matrix.one_mulVec] at h1
      rw [heq]
      simpa only [star_trivial] using (hΓ_pd s).dotProduct_mulVec_pos hw_ne
    exact intervalIntegral.integral_pos hA.period_pos hg_cont.continuousOn
      (fun s _ ↦ (hg_pos s).le) ⟨0, ⟨le_refl 0, hA.period_pos.le⟩, hg_pos 0⟩
  have hM_pd : (pnoaGramianAtPeriod hA).PosDef := by
    rw [pnoaGramianAtPeriod_def]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff
        (isUnit_fundamentalMatrix hA.continuous_jacobian θ)
        (x := diffusionGramian CStar ΓStar θ)).mpr hGθ_pd
  have hD_pd : (∑ k : Fin sd.ξ, sd.lam k • diagUnit n (sd.φ k)).PosDef := by
    rw [← sd.diag_eq]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff sd.isUnit_G0
        (x := pnoaGramianAtPeriod hA)).mpr hM_pd
  have hsurj : Function.Surjective sd.φ := fun i ↦ by
    by_contra hnot
    let ei : Fin n → ℝ := Pi.single i 1
    have hei_ne : ei ≠ 0 := fun h0 ↦ by simpa [ei] using congrFun h0 i
    have hpos := hD_pd.dotProduct_mulVec_pos hei_ne
    have hzero : ei ⬝ᵥ ((∑ k : Fin sd.ξ, sd.lam k • diagUnit n (sd.φ k)) *ᵥ ei) = 0 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : sd.φ k ≠ i := fun hk ↦ hnot ⟨k, hk⟩
      have hcol : diagUnit n (sd.φ k) *ᵥ ei = 0 := by
        ext r; simp [ei, Matrix.mulVec, dotProduct, Pi.single_apply, hne.symm]
      rw [Matrix.smul_mulVec, hcol, smul_zero, dotProduct_zero]
    rw [star_trivial, hzero] at hpos
    exact lt_irrefl 0 hpos
  have hξ_eq : sd.ξ = n := by
    simpa using Fintype.card_of_bijective ⟨sd.φ_strictMono.injective, hsurj⟩
  have ⟨hinit_pd, hcov_pd⟩ := cor3_1_posDef_of_conditions hA sd hval hε (Or.inl hξ_eq)
  exact ⟨hΓ_pd, hM_pd, hξ_eq, hinit_pd, hcov_pd⟩

end Corollary3_1AndRemark3_4

end Papers.arxiv_2407_09901
