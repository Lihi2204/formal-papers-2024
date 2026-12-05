module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvise Sommariva, Marco Vianello, "Unisolvence of unsymmetric random Kansa collocation by
Gaussians and other analytic RBF vanishing at infinity", arXiv:2405.18550 (v1),
https://arxiv.org/abs/2405.18550v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_18550.Setup

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.NumericalAnalysis.ScatteredData.RadialLaplacian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Probability.Independence.InfinitePi

/-!
# Unsymmetric Random Kansa Collocation: Almost-Sure Invertibility (Theorem 1)

This module formalizes Theorem 1 of `arXiv:2405.18550v1` (`main.tex`,
lines 143–216), establishing almost-sure invertibility of random unsymmetric Kansa collocation
matrices `K_n` and almost-sure unique solvability of the discretized Poisson–Dirichlet collocation
system, together with a canonical i.i.d. sequence realization via `Measure.infinitePi` and
`Papers.arxiv_2405_18550.densityMeasure`:

1. **Density measures (`Papers.arxiv_2405_18550.densityMeasure`)**: probability measures on a
measurable set `Ω`
   induced by a nonnegative integrable density `σ`, absolute continuity with respect to the
   reference measure, probability normalization, and zero mass off `Ω`.
2. **Almost-sure invertibility
(`Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_of_absolutelyContinuous`,
   `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae`)**: inductive proof on the number `n` of
   interior
   collocation points using `Papers.arxiv_2405_18550.det_kansaMatrix_zero` at `n = 0` and, in the
   step
   `n → n + 1`, real-analyticity of `x ↦ det (borderKansaMatrix φ ε p Q x)` on the connected
   complement `(Set.range p ∪ Set.range Q)ᶜ`, nonvanishing of its limit at infinity, Mityagin's
   zero-set theorem (`AnalyticOnNhd.measure_setOf_eq_zero`), and independence via product measures.
3. **Almost-sure unisolvence (`Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae`)**:
almost surely every
   Poisson–Dirichlet forcing and boundary pair `(f, g)` admits a unique
   `Papers.arxiv_2405_18550.kansaTrial`
   solution.
4. **Canonical infinite-product realization (`Papers.arxiv_2405_18550.iIndepFun_eval_infinitePi`,
   `Papers.arxiv_2405_18550.infinitePi_densityMeasure_ae_mem`,
   `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae`)**: concrete
   i.i.d. witness
   on `ℕ → EuclideanSpace ℝ (Fin d)` under `Measure.infinitePi (fun _ ↦ densityMeasure volume Ω σ)`.

## Main declarations

* `Papers.arxiv_2405_18550.densityMeasure`, `Papers.arxiv_2405_18550.densityMeasure_def`,
  `Papers.arxiv_2405_18550.densityMeasure_absolutelyContinuous`,
  `Papers.arxiv_2405_18550.isProbabilityMeasure_densityMeasure`,
  `Papers.arxiv_2405_18550.densityMeasure_compl_eq_zero`
* `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_of_absolutelyContinuous`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_of_absolutelyContinuous`
* `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae`
* `Papers.arxiv_2405_18550.iIndepFun_eval_infinitePi`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_ae_mem`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae`

## Source correspondence

`main.tex` (`arXiv:2405.18550v1`):
* Section 2 (Theorem 1, lines 143–216):
  `Papers.arxiv_2405_18550.densityMeasure`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_of_absolutelyContinuous`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_ae_mem`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Laplacian ENNReal

namespace Papers.arxiv_2405_18550

/-! ### 1. Probability Measures Induced by `L¹₊(Ω)` Densities -/

section DensityMeasure

/-- The measure supported on `Ω` with density `ENNReal.ofReal ∘ σ` relative to `μ`. -/
noncomputable def densityMeasure {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (σ : E → ℝ) : Measure E :=
  (μ.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))

/-- Definitional formula for `Papers.arxiv_2405_18550.densityMeasure`. -/
theorem densityMeasure_def {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (σ : E → ℝ) :
    densityMeasure μ Ω σ = (μ.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x)) := rfl

/-- `densityMeasure μ Ω σ` is absolutely continuous with respect to the reference measure `μ`. -/
theorem densityMeasure_absolutelyContinuous {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (σ : E → ℝ) :
    densityMeasure μ Ω σ ≪ μ := by
  rw [densityMeasure_def]
  exact (withDensity_absolutelyContinuous (μ.restrict Ω) _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- A nonnegative, integrable density on a measurable set `Ω` with unit integral induces a
probability measure `densityMeasure μ Ω σ`. -/
theorem isProbabilityMeasure_densityMeasure {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω) {σ : E → ℝ}
    (hσ_meas : AEMeasurable σ (μ.restrict Ω)) (hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω μ) (hσ_prob : ∫ x in Ω, σ x ∂μ = 1) :
    IsProbabilityMeasure (densityMeasure μ Ω σ) := by
  refine ⟨?_⟩
  have h_nn : 0 ≤ᵐ[μ.restrict Ω] σ := ae_restrict_of_forall_mem hΩ hσ_nn
  have h_int_eq : ∫ x in Ω, σ x ∂μ = (∫⁻ x in Ω, ENNReal.ofReal (σ x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae h_nn hσ_meas.aestronglyMeasurable
  have h_lt_top : ∫⁻ x in Ω, ENNReal.ofReal (σ x) ∂μ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal h_nn).mp hσ_int.hasFiniteIntegral
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ENNReal.ofReal_toReal h_lt_top.ne, ← h_int_eq, hσ_prob, ENNReal.ofReal_one]

/-- When `Ω` is measurable, `densityMeasure μ Ω σ` assigns measure zero to `Ωᶜ`. -/
theorem densityMeasure_compl_eq_zero {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {Ω : Set E} (hΩ : MeasurableSet Ω) (σ : E → ℝ) :
    densityMeasure μ Ω σ Ωᶜ = 0 := by
  rw [densityMeasure_def, withDensity_apply _ hΩ.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply hΩ.compl, compl_inter_self, measure_empty]

end DensityMeasure

/-! ### 2. Inductive Almost-Sure Nonsingularity of Kansa Matrices -/

section Theorem1

private lemma volume_borderKansaMatrix_det_eq_zero_eq_zero
    {d m n : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ_an : AnalyticOnNhd ℝ φ (Ioi 0))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    {L : ℝ} (hL_ne : L ≠ 0)
    (hL_zero : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (Q : Fin m → EuclideanSpace ℝ (Fin d))
    (hp : (kansaMatrix φ ε p Q).det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) | (borderKansaMatrix φ ε p Q x).det = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let U : Set E := (range p ∪ range Q)ᶜ
  let F : E → ℝ := fun x ↦ (borderKansaMatrix φ ε p Q x).det
  have hfin : (range p ∪ range Q).Finite := (finite_range p).union (finite_range Q)
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    lia
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim_pos
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_cast.mpr (by lia)
  have hconn : IsConnected U := TauCeti.isConnected_compl_of_finite_of_one_lt_rank hrank hfin
  have hFan : AnalyticOnNhd ℝ F U := analyticOnNhd_det_borderKansaMatrix hφ_an hε p Q
  let c₀ : ℝ := ε ^ 2 * ((Module.finrank ℝ E : ℝ) / 2) * L
  have htend : Tendsto F (cocompact E) (𝓝 (c₀ * (kansaMatrix φ ε p Q).det)) :=
    tendsto_det_borderKansaMatrix_cocompact hφ_c2 hφ_lim hL_zero hL_inf hε p Q
  have hlim_ne : c₀ * (kansaMatrix φ ε p Q).det ≠ 0 := by
    have hdimR : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim_pos.ne'
    have hc₀ : c₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε.ne') (div_ne_zero hdimR two_ne_zero)) hL_ne
    exact mul_ne_zero hc₀ hp
  have hU_mem : U ∈ cocompact E := hfin.isCompact.compl_mem_cocompact
  have hF_mem : {x : E | F x ≠ 0} ∈ cocompact E :=
    htend (isOpen_compl_singleton.mem_nhds hlim_ne)
  have hnebot : (cocompact E).NeBot := Filter.cocompact_neBot_iff.mpr inferInstance
  obtain ⟨x₀, hx₀U, hx₀_ne⟩ := hnebot.nonempty_of_mem (inter_mem hU_mem hF_mem)
  have hzero_U : (volume : Measure E) {x ∈ U | F x = 0} = 0 :=
    hFan.measure_setOf_eq_zero hconn.isPreconnected ⟨x₀, hx₀U, hx₀_ne⟩
  have hzero_bad : (volume : Measure E) (range p ∪ range Q) = 0 :=
    hfin.measure_zero volume
  have hsub : {x : E | F x = 0} ⊆ (range p ∪ range Q) ∪ {x ∈ U | F x = 0} := by
    intro x hx
    by_cases hxS : x ∈ range p ∪ range Q
    · exact Or.inl hxS
    · exact Or.inr ⟨hxS, hx⟩
  exact measure_mono_null hsub (measure_union_null hzero_bad hzero_U)

private lemma fin_snoc_eq_apply {α : Type*} {n : ℕ} (P : ℕ → α) :
    Fin.snoc (fun i : Fin n ↦ P i) (P n) = fun i : Fin (n + 1) ↦ P i := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, Fin.val_castSucc]

private lemma indepFun_prefix_next {Ω₀ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace E]
    {μ₀ : Measure Ω₀} {P : ℕ → Ω₀ → E}
    (hP_meas : ∀ i, Measurable (P i)) (hP_indep : ProbabilityTheory.iIndepFun P μ₀) (n : ℕ) :
    ProbabilityTheory.IndepFun (fun ω (i : Fin n) ↦ P i ω) (P n) μ₀ := by
  have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hind := hP_indep.indepFun_finset (Finset.range n) {n} hdisj hP_meas
  let π₁ : ((i : (Finset.range n)) → E) → (Fin n → E) :=
    fun g i ↦ g ⟨i.1, Finset.mem_range.mpr i.2⟩
  let π₂ : ((j : ({n} : Finset ℕ)) → E) → E :=
    fun g ↦ g ⟨n, Finset.mem_singleton_self n⟩
  have hπ₁ : Measurable π₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hπ₂ : Measurable π₂ := measurable_pi_apply _
  exact hind.comp hπ₁ hπ₂

/-- **Theorem 1 (general absolutely continuous law form)**: if `φ` satisfies `(i)`–`(iii)` on
`ℝ^d` (`d ≥ 2`), `Q` is an injective tuple of boundary collocation points, and `{P_i}` is an
independent sequence of random points whose laws are absolutely continuous with respect to Lebesgue
measure, then for every `n : ℕ` the Kansa collocation matrix `K_n` is almost surely nonsingular. -/
theorem kansaMatrix_nonsingular_ae_of_absolutelyContinuous
    {d m : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ_an : AnalyticOnNhd ℝ φ (Ioi 0))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    {L : ℝ} (hL_ne : L ≠ 0)
    (hL_zero : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    (hiii : ∀ (k : ℕ) (R : Fin k → EuclideanSpace ℝ (Fin d)),
      Function.Injective R → (rbfInterpMatrix φ ε R).det ≠ 0)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    (hP_ac : ∀ i, μ₀.map (P i) ≪ volume) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, (kansaMatrix φ ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 := by
  have hφ0 : derivWithin φ (Ici 0) 0 = 0 := hφ_c2.derivWithin_eq_zero_of_tendsto_add_div hL_zero
  have : IsProbabilityMeasure μ₀ := hP_indep.isProbabilityMeasure
  intro n
  induction n with
  | zero =>
    refine ae_of_all μ₀ fun ω ↦ ?_
    rw [det_kansaMatrix_zero]
    exact hiii m Q hQ
  | succ n ih =>
    let E := EuclideanSpace ℝ (Fin d)
    let X : Ω₀ → (Fin n → E) := fun ω i ↦ P i ω
    let Y : Ω₀ → E := P n
    have hX_meas : Measurable X := Measurable.of_eval fun i ↦ hP_meas i
    have hY_meas : Measurable Y := hP_meas n
    have hind : ProbabilityTheory.IndepFun X Y μ₀ := indepFun_prefix_next hP_meas hP_indep n
    have hprod : μ₀.map (fun ω ↦ (X ω, Y ω)) = (μ₀.map X).prod (μ₀.map Y) :=
      hind.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable
    let S : Set ((Fin n → E) × E) := {q | (borderKansaMatrix φ ε q.1 Q q.2).det = 0}
    have hS_cont :
        Continuous (fun q : (Fin n → E) × E ↦ (borderKansaMatrix φ ε q.1 Q q.2).det) :=
      continuous_det_borderKansaMatrix_prod hφ_c2 hφ0 hε Q
    have hS_meas : MeasurableSet S := (isClosed_singleton.preimage hS_cont).measurableSet
    have hK_cont : Continuous (fun p : Fin n → E ↦ (kansaMatrix φ ε p Q).det) :=
      continuous_det_kansaMatrix hφ_c2 hφ0 hε Q
    have hK_meas : MeasurableSet {p : Fin n → E | (kansaMatrix φ ε p Q).det ≠ 0} :=
      (isOpen_compl_singleton.preimage hK_cont).measurableSet
    have hae_mapX : ∀ᵐ p ∂(μ₀.map X), (kansaMatrix φ ε p Q).det ≠ 0 :=
      (ae_map_iff hX_meas.aemeasurable hK_meas).mpr ih
    have hslice_zero : ∀ᵐ p ∂(μ₀.map X), (μ₀.map Y) (Prod.mk p ⁻¹' S) = 0 := by
      filter_upwards [hae_mapX] with p hp
      have hvol : (volume : Measure E) (Prod.mk p ⁻¹' S) = 0 :=
        volume_borderKansaMatrix_det_eq_zero_eq_zero hd hε hφ_c2 hφ_an hφ_lim hL_ne hL_zero
          hL_inf Q hp
      exact hP_ac n hvol
    have hS_null : μ₀ ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) = 0 := by
      rw [← Measure.map_apply (hX_meas.prodMk hY_meas) hS_meas, hprod, Measure.prod_apply hS_meas]
      rw [lintegral_congr_ae hslice_zero, lintegral_zero]
    rw [ae_iff]
    convert hS_null using 2
    ext ω
    simp only [mem_ofPred_eq, not_not, mem_preimage, S]
    rw [← fin_snoc_eq_apply (fun i ↦ P i ω), det_kansaMatrix_snoc_eq_det_borderKansaMatrix]

/-- **Almost-sure unique solvability of Kansa collocation (absolutely continuous law form)**:
under the hypotheses of
`Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_of_absolutelyContinuous`, for every
`n : ℕ`, almost surely every forcing and boundary pair `(f, g)` admits a unique `kansaTrial`
solution. -/
theorem kansaCollocation_existsUnique_ae_of_absolutelyContinuous
    {d m : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ_an : AnalyticOnNhd ℝ φ (Ioi 0))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    {L : ℝ} (hL_ne : L ≠ 0)
    (hL_zero : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    (hiii : ∀ (k : ℕ) (R : Fin k → EuclideanSpace ℝ (Fin d)),
      Function.Injective R → (rbfInterpMatrix φ ε R).det ≠ 0)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    (hP_ac : ∀ i, μ₀.map (P i) ≪ volume) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i : Fin n,
            Δ (kansaTrial φ ε (fun i : Fin n ↦ P i ω) Q cd.1 cd.2) (P i ω) = f (P i ω)) ∧
          ∀ h, kansaTrial φ ε (fun i : Fin n ↦ P i ω) Q cd.1 cd.2 (Q h) = g (Q h) := by
  have hφ0 : derivWithin φ (Ici 0) 0 = 0 := hφ_c2.derivWithin_eq_zero_of_tendsto_add_div hL_zero
  intro n
  filter_upwards [kansaMatrix_nonsingular_ae_of_absolutelyContinuous hd hε hφ_c2 hφ_an hφ_lim
    hL_ne hL_zero hL_inf hiii Q hQ μ₀ P hP_meas hP_indep hP_ac n] with ω hdet f g
  exact kansaCollocation_existsUnique_of_det_ne_zero hφ_c2 hφ0 hε hdet f g

/-! ### 3. Theorem 1 for Probability Densities and Almost-Sure Unisolvence -/

/-- **Theorem 1 (`arXiv:2405.18550v1`, Section 2)**: if `φ` satisfies `(i)`–`(iii)` on `ℝ^d`
(`d ≥ 2`), `Q` is an injective tuple of boundary collocation points, and `{P_i}` is an i.i.d.
sequence of random points with law `densityMeasure volume Ω σ`, then for every `n : ℕ` the Kansa
collocation matrix `K_n` is almost surely nonsingular. -/
theorem kansaMatrix_nonsingular_ae
    {d m : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ_an : AnalyticOnNhd ℝ φ (Ioi 0))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    {L : ℝ} (hL_ne : L ≠ 0)
    (hL_zero : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    (hiii : ∀ (k : ℕ) (R : Fin k → EuclideanSpace ℝ (Fin d)),
      Function.Injective R → (rbfInterpMatrix φ ε R).det ≠ 0)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, (kansaMatrix φ ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  kansaMatrix_nonsingular_ae_of_absolutelyContinuous hd hε hφ_c2 hφ_an hφ_lim hL_ne hL_zero
    hL_inf hiii Q hQ μ₀ P hP_meas hP_indep
    fun i ↦ (hP_law i).symm ▸ densityMeasure_absolutelyContinuous volume Ω σ

/-- **Almost-sure unique solvability of Kansa collocation**: under the hypotheses of Theorem 1
(`Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae`), for every `n : ℕ`, almost surely every
forcing and
boundary pair `(f, g)` admits a unique `kansaTrial` solution. -/
theorem kansaCollocation_existsUnique_ae
    {d m : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ_an : AnalyticOnNhd ℝ φ (Ioi 0))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    {L : ℝ} (hL_ne : L ≠ 0)
    (hL_zero : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    (hiii : ∀ (k : ℕ) (R : Fin k → EuclideanSpace ℝ (Fin d)),
      Function.Injective R → (rbfInterpMatrix φ ε R).det ≠ 0)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i : Fin n,
            Δ (kansaTrial φ ε (fun i : Fin n ↦ P i ω) Q cd.1 cd.2) (P i ω) = f (P i ω)) ∧
          ∀ h, kansaTrial φ ε (fun i : Fin n ↦ P i ω) Q cd.1 cd.2 (Q h) = g (Q h) :=
  kansaCollocation_existsUnique_ae_of_absolutelyContinuous hd hε hφ_c2 hφ_an hφ_lim hL_ne hL_zero
    hL_inf hiii Q hQ μ₀ P hP_meas hP_indep
    fun i ↦ (hP_law i).symm ▸ densityMeasure_absolutelyContinuous volume Ω σ

end Theorem1

/-! ### 4. Canonical `Measure.infinitePi` Realization -/

section InfinitePiWitness

/-- Under the countably infinite product measure `Measure.infinitePi (fun _ ↦ μ)` of any
probability measure `μ`, the coordinate evaluations `ω ↦ ω i` are mutually independent. -/
theorem iIndepFun_eval_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → α) ↦ ω i)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)

/-- Almost every trajectory sampled from `Measure.infinitePi (fun _ ↦ densityMeasure volume Ω σ)`
lies entirely inside `Ω`. -/
theorem infinitePi_densityMeasure_ae_mem {E : Type*} [MeasureSpace E]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {σ : E → ℝ}
    (hσ_meas : AEMeasurable σ (volume.restrict Ω)) (hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω volume) (hσ_prob : ∫ x in Ω, σ x ∂volume = 1) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ), ∀ i : ℕ, ω i ∈ Ω := by
  have : IsProbabilityMeasure (densityMeasure volume Ω σ) :=
    isProbabilityMeasure_densityMeasure hΩ hσ_meas hσ_nn hσ_int hσ_prob
  refine ae_all_iff.mpr fun i ↦ ?_
  have hzero : densityMeasure volume Ω σ Ωᶜ = 0 := densityMeasure_compl_eq_zero volume hΩ σ
  have hlaw : (Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ)).map
      (fun ω : ℕ → E ↦ ω i) = densityMeasure volume Ω σ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ densityMeasure volume Ω σ) i
  have hmeas : MeasurableSet {x : E | x ∈ Ω} := hΩ
  refine (ae_map_iff (measurable_pi_apply i).aemeasurable hmeas).mp ?_
  rw [hlaw, ae_iff]
  exact hzero

/-- **Canonical product-space witness for Theorem 1**: on `(ℕ → EuclideanSpace ℝ (Fin d))` equipped
with `Measure.infinitePi (fun _ ↦ densityMeasure volume Ω σ)`, the Kansa collocation matrix `K_n`
is almost surely nonsingular for every `n : ℕ`. -/
theorem infinitePi_densityMeasure_kansaMatrix_nonsingular_ae
    {d m : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ_an : AnalyticOnNhd ℝ φ (Ioi 0))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    {L : ℝ} (hL_ne : L ≠ 0)
    (hL_zero : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    (hiii : ∀ (k : ℕ) (R : Fin k → EuclideanSpace ℝ (Fin d)),
      Function.Injective R → (rbfInterpMatrix φ ε R).det ≠ 0)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_meas : AEMeasurable σ (volume.restrict Ω)) (hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω volume) (hσ_prob : ∫ x in Ω, σ x ∂volume = 1) :
    ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ),
      (kansaMatrix φ ε (fun i : Fin n ↦ ω i) Q).det ≠ 0 := by
  have : IsProbabilityMeasure (densityMeasure volume Ω σ) :=
    isProbabilityMeasure_densityMeasure hΩ hσ_meas hσ_nn hσ_int hσ_prob
  exact kansaMatrix_nonsingular_ae hd hε hφ_c2 hφ_an hφ_lim hL_ne hL_zero hL_inf hiii Q hQ
    (Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ))
    (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i)
    (fun i ↦ measurable_pi_apply i)
    (iIndepFun_eval_infinitePi (densityMeasure volume Ω σ))
    (fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ densityMeasure volume Ω σ) i)

end InfinitePiWitness

end Papers.arxiv_2405_18550
