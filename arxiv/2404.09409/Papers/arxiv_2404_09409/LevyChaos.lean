module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.LevyFreeEnergy
public import Papers.arxiv_2404_09409.LevyHypercontractive

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import PaperLib.Probability.GenericChaining.DualSudakov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Disorder Chaos for the Lévy Spin Glass

This module completes the proof of disorder chaos for the Lévy spin glass (`\label{chaosLevy}`)
in Chen, Kim, and Sen (`arXiv:2404.09409`, Sections 1.3 and 5) under standard Lean axioms,
building on `LevyFreeEnergy` and `LevyHypercontractive`:
1. **Rademacher gauge-invariance exponential overlap moment bound**:
   `integral_exp_levyOverlapSq_le`, bounding the decoupled ($t = \infty$) exponential overlap
   moment $\mathbb{E}\langle \exp(\lambda_0 N R(\sigma,\tau)^2)\rangle_\infty \le
   (1 - 2\lambda_0)^{-1/2}$ via Hadamard spin-flip gauge invariance and the
   Hubbard–Stratonovich identity.
2. **Disorder chaos for the Lévy spin glass (`\label{chaosLevy}`)**:
   `chaosLevy`, proving that for $1 < \alpha < 2$, $0 \le \beta < \infty$, and
   $0 < \varepsilon < 2/\alpha - 1$, there exist $c, K > 0$ such that for all $t \ge 0$ and
   $N \ge 1$,
   $$\mathbb{E}\langle R(\sigma,\tau)^2\rangle_t \le
     \frac{K}{N^{(2/\alpha - 1 - \varepsilon)\min(1, ct)}}.$$
3. **Intended-domain non-vacuity witness**:
   `exists_nontrivial_levyChaos_witness`, exhibiting an explicit symmetric heavy-tailed disorder
   distribution of index $\alpha = 3/2$ and monotone Gaussian quantile coupling satisfying all
   hypotheses of `chaosLevy`.

## Main declarations

- `integral_exp_levyOverlapSq_le`
- `chaosLevy`
- `exists_nontrivial_levyChaos_witness`

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- Section 1.3 (`\label{sec: levy model}`, `\label{chaosLevy}`): `chaosLevy`.
- Section 5 (`\label{sec: proof of levy model}`): `integral_exp_levyOverlapSq_le`,
  `chaosLevy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_09409

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hint : Integrable g ν) : Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure (hmp.map_eq.symm ▸ hint.aestronglyMeasurable) hmp.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

private lemma integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

/-! ### 2. Rademacher Gauge-Invariance Overlap Moment Bound -/

section GaugeInvariance

private lemma levyHamiltonian_gauge_flip (N : ℕ) (a : ℝ) (ρ : ℝ → ℝ)
    (b : Fin N → Bool) (J : (Fin N × Fin N) → ℝ) (σ : Fin N → Bool) :
    levyHamiltonian N a ρ J (hadamardSpin b σ) =
      (a⁻¹ * ∑ e : Fin N × Fin N,
        (isingSpin (b e.1) * isingSpin (b e.2) * ρ (J e)) *
          isingSpin (σ e.1) * isingSpin (σ e.2)) := by
  simp only [levyHamiltonian_def, isingSpin_hadamardSpin]
  congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma gibbs_real_singleton_gauge_flip (N : ℕ) (a : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta)
    (b : Fin N → Bool) (J : (Fin N × Fin N) → ℝ) (σ : Fin N → Bool) :
    (mixedGibbsMeasure (ENNReal.ofReal beta)
        (levyHamiltonian N a id (fun e ↦ isingSpin (b e.1) * isingSpin (b e.2) * J e))).real
        {σ} =
      (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a id J)).real
        {hadamardSpin b σ} := by
  have hH_fl : ∀ τ : Fin N → Bool,
      levyHamiltonian N a id (fun e ↦ isingSpin (b e.1) * isingSpin (b e.2) * J e) τ =
        levyHamiltonian N a id J (hadamardSpin b τ) := fun τ ↦
    (levyHamiltonian_gauge_flip N a id b J τ).symm
  have hZ_fl : mixedPartition beta
      (levyHamiltonian N a id (fun e ↦ isingSpin (b e.1) * isingSpin (b e.2) * J e)) =
      mixedPartition beta (levyHamiltonian N a id J) := by
    simp only [mixedPartition_def, mixedBoltzmannWeight_def, hH_fl]
    exact (Equiv.ofBijective (hadamardSpin b) (hadamardSpin_bijective b)).sum_comp
      (fun τ ↦ Real.exp (beta * levyHamiltonian N a id J τ))
  rw [mixedGibbsMeasure_real_singleton_ofReal hbeta,
    mixedGibbsMeasure_real_singleton_ofReal hbeta, mixedBoltzmannWeight_def,
    mixedBoltzmannWeight_def, hH_fl, hZ_fl]

private lemma measurable_levyGibbs_singleton (N : ℕ) (a : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (σ : Fin N → Bool) :
    Measurable (fun X : (Fin N × Fin N) → ℝ ↦
      (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ X)).real {σ}) := by
  simp_rw [mixedGibbsMeasure_real_singleton_ofReal hbeta, mixedBoltzmannWeight_def,
    mixedPartition_def, mixedBoltzmannWeight_def]
  have hw : ∀ τ, Measurable (fun X : (Fin N × Fin N) → ℝ ↦
      Real.exp (beta * levyHamiltonian N a ρ X τ)) := fun τ ↦
    Real.measurable_exp.comp (measurable_const.mul (measurable_levyHamiltonian N a hρ τ))
  exact (hw σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hw τ)

/-- Rademacher gauge-invariance bound on the decoupled ($t = \infty$) exponential overlap moment
(`output.tex`, eq. `\label{chaosLevy}` proof): for `N ≥ 1`, `0 ≤ beta`, `0 ≤ lam₀ < 1 / 2`,
and symmetric `μX` with `HasLaw ρ μX (gaussianReal 0 1)`,
$\mathbb{E}\langle\exp(\lambda_0 N R(\sigma,\tau)^2)\rangle_\infty \le (1 - 2\lambda_0)^{-1/2}$. -/
theorem integral_exp_levyOverlapSq_le {N : ℕ} (hN : 1 ≤ N) (a : ℝ) {beta : ℝ}
    (hbeta : 0 ≤ beta) {lam₀ : ℝ} (hlam₀_nn : 0 ≤ lam₀) (hlam₀_lt : lam₀ < 1 / 2)
    {μX : Measure ℝ} (hSymm : μX.map Neg.neg = μX) {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_law : HasLaw ρ μX (gaussianReal 0 1)) :
    ∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
      (∫ p : (Fin N → Bool) × (Fin N → Bool),
        Real.exp (lam₀ * (N : ℝ) * spinOverlap p.1 p.2 ^ 2)
        ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.1)).prod
          (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.2))))
      ∂(γ[Fin N × Fin N].prod γ[Fin N × Fin N]) ≤
    (Real.sqrt (1 - 2 * lam₀))⁻¹ := by
  let _ : IsProbabilityMeasure μX := hρ_law.isProbabilityMeasure_iff.mp inferInstance
  let μE : Measure ((Fin N × Fin N) → ℝ) := Measure.pi (fun _ : Fin N × Fin N ↦ μX)
  let G := fun X σ ↦
    (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a id X)).real {σ}
  let Ψb : (Fin N → Bool) → ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) → ℝ := fun b q ↦
    ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
      G q.1 σ * G q.2 τ * Real.exp (lam₀ * (N : ℝ) * spinOverlap (hadamardSpin b σ) τ ^ 2)
  let Φ : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) → ℝ := fun q ↦
    ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
      G q.1 σ * G q.2 τ * Real.exp (lam₀ * (N : ℝ) * spinOverlap σ τ ^ 2)
  have hΦ_eq : ∀ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
      (∫ p : (Fin N → Bool) × (Fin N → Bool),
        Real.exp (lam₀ * (N : ℝ) * spinOverlap p.1 p.2 ^ 2)
        ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.1)).prod
          (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.2)))) =
      Φ (fun e ↦ ρ (q.1 e), fun e ↦ ρ (q.2 e)) := fun q ↦ by
    rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_mixedGibbsMeasure]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [← mul_assoc]; rfl
  have hm_sing := measurable_levyGibbs_singleton N a hbeta measurable_id
  have hΦ_meas : Measurable Φ := Finset.measurable_sum Finset.univ fun σ _ ↦
    Finset.measurable_sum Finset.univ fun τ _ ↦
      (((hm_sing σ).comp measurable_fst).mul ((hm_sing τ).comp measurable_snd)).mul measurable_const
  have hmp_X : MeasurePreserving (fun (q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ↦
      (fun e ↦ ρ (q.1 e), fun e ↦ ρ (q.2 e))) (γ[Fin N × Fin N].prod γ[Fin N × Fin N])
      (μE.prod μE) := by
    have hmp1 : MeasurePreserving (fun J : (Fin N × Fin N) → ℝ ↦ fun e ↦ ρ (J e))
        γ[Fin N × Fin N] μE :=
      ⟨measurable_pi_iff.mpr fun e ↦ hρ_meas.comp (measurable_pi_apply e), by
        rw [Measure.pi_map_pi (fun _ ↦ hρ_meas.aemeasurable)]; congr 1; ext1 _; exact hρ_law.map_eq⟩
    exact hmp1.prod hmp1
  simp_rw [hΦ_eq]; rw [integral_comp_mp hmp_X hΦ_meas.aestronglyMeasurable]
  let νB : Measure (Fin N → Bool) := bernoulliHomMeasure (Fin N) ⟨1 / 2, by norm_num, by norm_num⟩
  let flip : (Fin N → Bool) → ((Fin N × Fin N) → ℝ) → ((Fin N × Fin N) → ℝ) :=
    fun b X e ↦ isingSpin (b e.1) * isingSpin (b e.2) * X e
  have hmp_flip : ∀ b : Fin N → Bool, MeasurePreserving (flip b) μE μE := fun b ↦
    ⟨measurable_pi_iff.mpr fun e ↦ measurable_const.mul (measurable_pi_apply e), by
      have hmap_eq : (μE.map (fun (x : (Fin N × Fin N) → ℝ) e ↦
          isingSpin (b e.1) * isingSpin (b e.2) * x e)) =
          Measure.pi (fun e ↦ μX.map fun z ↦ isingSpin (b e.1) * isingSpin (b e.2) * z) :=
        Measure.pi_map_pi (fun e ↦ (measurable_const.mul measurable_id).aemeasurable)
      change μE.map (fun (x : (Fin N × Fin N) → ℝ) e ↦
          isingSpin (b e.1) * isingSpin (b e.2) * x e) = μE
      rw [hmap_eq]; congr 1; ext1 e
      cases b e.1 <;> cases b e.2 <;> simp [Measure.map_id', hSymm]⟩
  have hΦ_flip : ∀ b : Fin N → Bool,
      (∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), Φ q ∂(μE.prod μE)) =
        ∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), Ψb b q ∂(μE.prod μE) := fun b ↦ by
    rw [← integral_comp_mp ((hmp_flip b).prod (MeasurePreserving.id μE))
      hΦ_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hsing_fl : ∀ σ, G (flip b q.1) σ = G q.1 (hadamardSpin b σ) := fun σ ↦
      gibbs_real_singleton_gauge_flip N a hbeta b q.1 σ
    let e_flip := Equiv.ofBijective (hadamardSpin b) (hadamardSpin_bijective b)
    change (∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        G (flip b q.1) σ * G q.2 τ * Real.exp (lam₀ * (N : ℝ) * spinOverlap σ τ ^ 2)) = _
    simp_rw [hsing_fl]
    refine Eq.trans ?_ (e_flip.sum_comp (fun σ ↦ ∑ τ : Fin N → Bool,
      G q.1 σ * G q.2 τ * Real.exp (lam₀ * (N : ℝ) * spinOverlap (hadamardSpin b σ) τ ^ 2)))
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
      simp only [e_flip, Equiv.ofBijective_apply, hadamardSpin_hadamardSpin]
  have hhs_bd : ∀ σ τ : Fin N → Bool,
      (∫ b : Fin N → Bool, Real.exp (lam₀ * (N : ℝ) * spinOverlap (hadamardSpin b σ) τ ^ 2) ∂νB) ≤
        (Real.sqrt (1 - 2 * lam₀))⁻¹ := fun σ τ ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hexp_rew : ∀ b : Fin N → Bool,
        Real.exp (lam₀ * (N : ℝ) * spinOverlap (hadamardSpin b σ) τ ^ 2) =
          Real.exp ((1 / 2 : ℝ) * (∑ _m : Unit, (2 * lam₀ / N) *
              (∑ i : Fin N, (isingSpin (σ i) * isingSpin (τ i)) * isingSpin (b i)) ^ 2) +
            ∑ i : Fin N, (0 : ℝ) * isingSpin (b i)) := fun b ↦ by
      congr 1; simp only [Fintype.sum_unique, zero_mul, Finset.sum_const_zero, add_zero,
        spinOverlap_def, isingSpin_hadamardSpin]
      rw [mul_pow, ← show (∑ i : Fin N, isingSpin (b i) * isingSpin (σ i) * isingSpin (τ i)) ^ 2 =
        (∑ i : Fin N, (isingSpin (σ i) * isingSpin (τ i)) * isingSpin (b i)) ^ 2 from
        congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ ↦ by ring)]
      field_simp [hN_pos.ne']
    simp_rw [hexp_rew]
    rw [ProbabilityTheory.hubbard_stratonovich_partition (V := Fin N) (M := Unit)
      (c := fun _ ↦ 2 * lam₀ / N) (fun _ ↦ by positivity)
      (fun _ i ↦ isingSpin (σ i) * isingSpin (τ i)) (fun _ ↦ 0)]
    have hmp_u : MeasurePreserving (fun z : Unit → ℝ ↦ z ()) γ[Unit] (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()
    have hint_g : Integrable (fun x : ℝ ↦ Real.exp (lam₀ * x ^ 2)) (gaussianReal 0 1) :=
      ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_zero_one hlam₀_lt
    have hprod_le : ∀ z : Unit → ℝ,
        (∏ i : Fin N, Real.cosh ((0 : ℝ) + ∑ _m : Unit,
            Real.sqrt (2 * lam₀ / N) * z () * (isingSpin (σ i) * isingSpin (τ i)))) ≤
          Real.exp (lam₀ * (z ()) ^ 2) := fun z ↦ by
      have hfac : ∀ i : Fin N,
          Real.cosh ((0 : ℝ) + ∑ _m : Unit,
              Real.sqrt (2 * lam₀ / N) * z () * (isingSpin (σ i) * isingSpin (τ i))) ≤
            Real.exp ((lam₀ / N) * (z ()) ^ 2) := fun i ↦ by
        simp only [zero_add, Fintype.sum_unique]
        have hcosh_eq : Real.cosh (Real.sqrt (2 * lam₀ / N) * z () *
            (isingSpin (σ i) * isingSpin (τ i))) =
            Real.cosh (Real.sqrt (2 * lam₀ / N) * z ()) := by
          cases σ i <;> cases τ i <;> simp [isingSpin_true, isingSpin_false]
        rw [hcosh_eq]
        refine (Real.cosh_le_exp_half_sq _).trans_eq ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hN_pos.ne']
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun i _ ↦ hfac i).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nsmul, nsmul_eq_mul]
      congr 1; field_simp [hN_pos.ne']
    have hint_prod : Integrable (fun z : Unit → ℝ ↦
        ∏ i : Fin N, Real.cosh ((0 : ℝ) + ∑ _m : Unit,
          Real.sqrt (2 * lam₀ / N) * z () * (isingSpin (σ i) * isingSpin (τ i)))) γ[Unit] :=
      (integrable_comp_mp (g := fun x : ℝ ↦ Real.exp (lam₀ * x ^ 2)) hmp_u hint_g).mono'
        ((Finset.measurable_prod Finset.univ fun i _ ↦ Real.continuous_cosh.measurable.comp
          (measurable_const.add (Finset.measurable_sum Finset.univ fun _ _ ↦
            ((measurable_pi_apply ()).const_mul _).mul_const _))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.cosh_pos _).le)]
          exact hprod_le z)
    calc _ ≤ ∫ z : Unit → ℝ, Real.exp (lam₀ * (z ()) ^ 2) ∂γ[Unit] :=
          integral_mono hint_prod
            (integrable_comp_mp (g := fun x : ℝ ↦ Real.exp (lam₀ * x ^ 2)) hmp_u hint_g) hprod_le
      _ = ∫ x : ℝ, Real.exp (lam₀ * x ^ 2) ∂gaussianReal 0 1 :=
          integral_comp_mp (g := fun x : ℝ ↦ Real.exp (lam₀ * x ^ 2)) hmp_u
            hint_g.aestronglyMeasurable
      _ = (Real.sqrt (1 - 2 * lam₀))⁻¹ :=
          ProbabilityTheory.integral_exp_mul_sq_gaussianReal_zero_one hlam₀_lt
  have havg : (∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), Φ q ∂(μE.prod μE)) =
      ∫ b : Fin N → Bool,
        (∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), Ψb b q ∂(μE.prod μE)) ∂νB :=
    calc _ = ∫ _b : Fin N → Bool,
          (∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), Φ q ∂(μE.prod μE)) ∂νB := by
          rw [integral_const, probReal_univ, one_smul]
      _ = _ := integral_congr_ae (ae_of_all _ hΦ_flip)
  have hsum_gibbs_one : ∀ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
      (∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool, G q.1 σ * G q.2 τ) = 1 := fun q ↦ by
    have h1 : ∀ J : (Fin N × Fin N) → ℝ, (∑ σ : Fin N → Bool, G J σ) = 1 := fun J ↦ by
      dsimp only [G]; simp_rw [mixedGibbsMeasure_real_singleton_ofReal hbeta]
      rw [← Finset.sum_div, ← mixedPartition_def]; exact div_self (mixedPartition_pos _ _).ne'
    simp_rw [← Finset.mul_sum, h1 q.2, mul_one, h1 q.1]
  have hFub : ∀ b : Fin N → Bool, Integrable (Ψb b) (μE.prod μE) := fun b ↦
    integrable_bdd (Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ
      fun τ _ ↦ (((hm_sing σ).comp measurable_fst).mul
        ((hm_sing τ).comp measurable_snd)).mul measurable_const) fun q ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦
        mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (Real.exp_pos _).le)]
      calc Ψb b q ≤ ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
              G q.1 σ * G q.2 τ * Real.exp (lam₀ * (N : ℝ)) :=
            Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                have := mul_le_mul_of_nonneg_left (spinOverlap_sq_le_one (hadamardSpin b σ) τ)
                  (mul_nonneg hlam₀_nn (Nat.cast_nonneg N))
                linarith)) (mul_nonneg measureReal_nonneg measureReal_nonneg)
        _ = Real.exp (lam₀ * (N : ℝ)) := by simp_rw [← Finset.sum_mul, hsum_gibbs_one q, one_mul]
  rw [havg, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]
  rw [show (∑ x : Fin N → Bool, νB.real {x} *
        ∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), Ψb x q ∂(μE.prod μE)) =
      ∑ x : Fin N → Bool,
        ∫ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ), νB.real {x} * Ψb x q ∂(μE.prod μE)
      from Finset.sum_congr rfl fun b _ ↦ (integral_const_mul _ _).symm,
    ← integral_finsetSum Finset.univ fun b _ ↦ (hFub b).const_mul _]
  refine (integral_mono (integrable_finsetSum Finset.univ fun b _ ↦ (hFub b).const_mul _)
    (integrable_const ((Real.sqrt (1 - 2 * lam₀))⁻¹)) fun q ↦ ?_).trans (by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hsum_swap :
      (∑ b : Fin N → Bool, νB.real {b} * Ψb b q) = ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        G q.1 σ * G q.2 τ *
          (∫ b : Fin N → Bool, Real.exp (lam₀ * (N : ℝ) * spinOverlap (hadamardSpin b σ) τ ^ 2)
            ∂νB) := by
    dsimp only [Ψb]; simp_rw [Finset.mul_sum, mul_left_comm (νB.real {_})]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, ← Finset.mul_sum]
  rw [hsum_swap]
  calc _ ≤ ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
          G q.1 σ * G q.2 τ * (Real.sqrt (1 - 2 * lam₀))⁻¹ :=
        Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦
          mul_le_mul_of_nonneg_left (hhs_bd σ τ) (mul_nonneg measureReal_nonneg measureReal_nonneg)
    _ = (Real.sqrt (1 - 2 * lam₀))⁻¹ := by simp_rw [← Finset.sum_mul, hsum_gibbs_one q, one_mul]

end GaugeInvariance

/-! ### 3. Disorder Chaos for the Lévy Spin Glass (`\label{chaosLevy}`) and Non-Vacuity Witness -/

section ChaosTheorem

private lemma levyInfCoupledFreeEnergy_sub_zero_le {N : ℕ} (hN : 1 ≤ N) (a : ℝ) {beta : ℝ}
    (hbeta : 0 ≤ beta) {lam₀ : ℝ} (hlam₀_nn : 0 ≤ lam₀) (hlam₀_lt : lam₀ < 1 / 2)
    {μX : Measure ℝ} (hSymm : μX.map Neg.neg = μX) {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_law : HasLaw ρ μX (gaussianReal 0 1))
    (hint : Integrable (fun z ↦ |ρ z|) (gaussianReal 0 1)) :
    levyInfCoupledFreeEnergy N a beta lam₀ ρ - levyInfCoupledFreeEnergy N a beta 0 ρ ≤
      (N : ℝ)⁻¹ * ((Real.sqrt (1 - 2 * lam₀))⁻¹ - 1) := by
  let γ2E := γ[Fin N × Fin N].prod γ[Fin N × Fin N]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hZ0_int := integrable_log_levyCoupledPartition_of_mp N a beta 0 hρ_meas hint
    measurePreserving_fst measurePreserving_snd
  have hZlam_int := integrable_log_levyCoupledPartition_of_mp N a beta lam₀ hρ_meas hint
    measurePreserving_fst measurePreserving_snd
  let Ψ : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool), Real.exp (lam₀ * (N : ℝ) * spinOverlap p.1 p.2 ^ 2)
      ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.1)).prod
        (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.2)))
  have hΨ_eq : ∀ q : ((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ),
      Ψ q = levyCoupledPartition N a beta lam₀ ρ q.1 q.2 /
        levyCoupledPartition N a beta 0 ρ q.1 q.2 := fun q ↦ by
    dsimp only [Ψ]; rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_mixedGibbsMeasure, mixedGibbsMeasure_real_singleton_ofReal hbeta]
    rw [levyCoupledPartition_zero_eq_mul, levyCoupledPartition_def, Fintype.sum_prod_type]
    have hP1 := mixedPartition_pos beta (levyHamiltonian N a ρ q.1)
    have hP2 := mixedPartition_pos beta (levyHamiltonian N a ρ q.2)
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [levyCoupledWeight_def, mixedBoltzmannWeight_def]
    rw [show beta * levyHamiltonian N a ρ q.1 σ + beta * levyHamiltonian N a ρ q.2 τ +
          lam₀ * (N : ℝ) * spinOverlap σ τ ^ 2 =
        (beta * levyHamiltonian N a ρ q.1 σ + beta * levyHamiltonian N a ρ q.2 τ) +
          lam₀ * (N : ℝ) * spinOverlap σ τ ^ 2 by ring, Real.exp_add, Real.exp_add]
    field_simp [hP1.ne', hP2.ne']
  have hΨ_pos : ∀ q, 0 < Ψ q := fun q ↦ hΨ_eq q ▸
    div_pos (levyCoupledPartition_pos N a beta lam₀ ρ q.1 q.2)
      (levyCoupledPartition_pos N a beta 0 ρ q.1 q.2)
  have hm_sing := measurable_levyGibbs_singleton N a hbeta hρ_meas
  have hΨ_int : Integrable Ψ γ2E :=
    integrable_bdd (M := Real.exp (lam₀ * (N : ℝ))) (by
      rw [show Ψ = fun q ↦ ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
            (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.1)).real {σ} *
            (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.2)).real {τ} *
            Real.exp (lam₀ * (N : ℝ) * spinOverlap σ τ ^ 2) by
          ext q; dsimp only [Ψ]; rw [integral_prod _ Integrable.of_finite]
          simp_rw [integral_mixedGibbsMeasure]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ ↦ by ring]
      exact Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ
        fun τ _ ↦ (((hm_sing σ).comp measurable_fst).mul
          ((hm_sing τ).comp measurable_snd)).mul measurable_const) fun q ↦ by
      rw [abs_of_pos (hΨ_pos q)]
      calc Ψ q ≤ ∫ _p : (Fin N → Bool) × (Fin N → Bool), Real.exp (lam₀ * (N : ℝ))
              ∂((mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.1)).prod
                (mixedGibbsMeasure (ENNReal.ofReal beta) (levyHamiltonian N a ρ q.2))) :=
            integral_mono Integrable.of_finite Integrable.of_finite fun p ↦
              Real.exp_le_exp.mpr (by
                have := mul_le_mul_of_nonneg_left (spinOverlap_sq_le_one p.1 p.2)
                  (mul_nonneg hlam₀_nn hN_pos.le)
                linarith)
        _ = Real.exp (lam₀ * (N : ℝ)) := by simp
  rw [levyInfCoupledFreeEnergy_def, levyInfCoupledFreeEnergy_def, ← mul_sub,
    ← integral_sub hZlam_int hZ0_int]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
  calc (∫ q, (Real.log (levyCoupledPartition N a beta lam₀ ρ q.1 q.2) -
          Real.log (levyCoupledPartition N a beta 0 ρ q.1 q.2)) ∂γ2E)
      ≤ ∫ q, (Ψ q - 1) ∂γ2E :=
        integral_mono (hZlam_int.sub hZ0_int) (hΨ_int.sub (integrable_const 1)) fun q ↦ by
          rw [← Real.log_div (levyCoupledPartition_pos N a beta lam₀ ρ q.1 q.2).ne'
            (levyCoupledPartition_pos N a beta 0 ρ q.1 q.2).ne', ← hΨ_eq q]
          exact Real.log_le_sub_one_of_pos (hΨ_pos q)
    _ = (∫ q, Ψ q ∂γ2E) - 1 := by rw [integral_sub hΨ_int (integrable_const 1)]; simp
    _ ≤ (Real.sqrt (1 - 2 * lam₀))⁻¹ - 1 := sub_le_sub_right
        (integral_exp_levyOverlapSq_le hN a hbeta hlam₀_nn hlam₀_lt hSymm hρ_meas hρ_law) 1

/-- **Disorder chaos for the Lévy spin glass** (`output.tex`, Theorem `\label{chaosLevy}`):
for `1 < α < 2`, a symmetric heavy-tailed disorder law `μX` of index `α`, monotone `ρ` pushing
`gaussianReal 0 1` to `μX`, `0 ≤ beta`, and `0 < ε < 2 / α - 1`, there exist `c > 0` and
`K > 0` independent of `t` and `N` such that for all `t ≥ 0` and `N ≥ 1`,
$$\mathbb{E}\langle R(\sigma,\tau)^2\rangle_t \le
  \frac{K}{N^{(2/\alpha - 1 - \varepsilon)\min(1, ct)}}.$$ -/
theorem chaosLevy {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {μX : Measure ℝ} {L : ℝ → ℝ}
    (hTail : HasHeavyTailLaw μX α L) {ρ : ℝ → ℝ} (hρ_mono : Monotone ρ)
    (hρ_law : HasLaw ρ μX (gaussianReal 0 1)) {beta : ℝ} (hbeta : 0 ≤ beta) {ε : ℝ}
    (hε₀ : 0 < ε) (_hε₁ : ε < 2 / α - 1) :
    ∃ c > 0, ∃ K > 0, ∀ (t : ℝ), 0 ≤ t → ∀ (N : ℕ), 1 ≤ N →
      levyContPerturbedOverlapSq N (levyScale μX N) beta t ρ ≤
        K / (N : ℝ) ^ ((2 / α - 1 - ε) * min 1 (c * t)) := by
  let γ1 : Measure ℝ := gaussianReal 0 1
  have hρ_meas : Measurable ρ := hρ_mono.measurable
  let t₀ : ℝ := -Real.log (α - 1) + 1
  have ht₀_gt : -Real.log (α - 1) < t₀ := by dsimp [t₀]; linarith
  have hlog_neg : Real.log (α - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  let lam₀ : ℝ := 1 / 4
  have hlam₀_pos : 0 < lam₀ := by norm_num
  have hlam₀_lt : lam₀ < 1 / 2 := by norm_num
  let r₀ : ℝ := α / (1 + Real.exp (-t₀))
  have hr₀_gt_one : 1 < r₀ := by
    dsimp [r₀]
    have hexp_lt : Real.exp (-t₀) < α - 1 := by
      rw [← Real.exp_log (show 0 < α - 1 by linarith)]
      exact Real.exp_lt_exp.mpr (by dsimp [t₀]; linarith)
    rw [one_lt_div (by positivity)]; linarith
  let pExp : ℝ := (1 + r₀) / 2
  have hp₁ : 1 < pExp := by dsimp [pExp]; linarith
  have hp₂ : pExp < r₀ := by dsimp [pExp]; linarith
  have hρ_int1 : Integrable (fun z : ℝ ↦ |ρ z|) γ1 := by
    simpa only [Real.rpow_one] using
      integrable_abs_rpow_comp_of_hasLaw_heavyTail hTail hρ_law one_pos hα₁
  obtain ⟨C₁, _hC₁_pos, hC₁⟩ := exists_div_levyScale_sq_le hTail hα₁.le (half_pos hε₀)
  let K₀ : ℝ := (2 * beta ^ 2) * (1 - Real.exp (-t₀))⁻¹ *
    (∫ x, |x| ^ (pExp / (pExp - 1)) ∂γ1) ^ (2 * (pExp - 1) / pExp) *
    (∫ x, |ρ x| ^ (pExp * (1 + Real.exp (-t₀))) ∂γ1) ^ (2 / ((1 + Real.exp (-t₀)) * pExp))
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  let C_inf : ℝ := (Real.sqrt (1 - 2 * lam₀))⁻¹ - 1
  have hC_inf_nn : 0 ≤ C_inf := sub_nonneg.mpr (by
    dsimp [lam₀]
    rw [show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
      one_le_inv₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_le_one.mpr (by norm_num))
  let K : ℝ := max 1 (lam₀⁻¹ * (C_inf + K₀ * C₁))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  refine ⟨t₀⁻¹, inv_pos.mpr ht₀_pos, K, zero_lt_one.trans_le hK_ge1, fun t ht N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hscale_le : (N : ℝ) / (levyScale μX N) ^ 2 ≤ C₁ * (N : ℝ) ^ (1 - 2 / α + ε) := by
    have h := hC₁ N hN; rwa [show 1 - 2 / α + 2 * (ε / 2) = 1 - 2 / α + ε by ring] at h
  have h_invN_le : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (1 - 2 / α + ε) := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by have : 2 / α ≤ 2 := (div_le_iff₀ (zero_lt_one.trans hα₁)).mpr (by linarith); linarith)
  have ht₀_ov : levyContPerturbedOverlapSq N (levyScale μX N) beta t₀ ρ ≤
      K * (N : ℝ) ^ (1 - 2 / α + ε) := by
    have hdiff := levyCoupledFreeEnergy_diff_zero_le N (levyScale μX N) hbeta hlam₀_pos.le
      hρ_meas hρ_int1 ht₀_pos.le
    rw [levyCoupledFreeEnergy_zero_eq_inf N (levyScale μX N) beta hρ_meas hρ_int1 ht₀_pos.le]
      at hdiff
    have hlem2 := levyCoupledFreeEnergy_sub_inf_le hN hα₁ hα₂ hTail hρ_mono hρ_law hbeta
      hlam₀_pos ht₀_gt hp₁ hp₂
    have hinf := levyInfCoupledFreeEnergy_sub_zero_le hN (levyScale μX N) hbeta hlam₀_pos.le
      hlam₀_lt hTail.2.1 hρ_meas hρ_law hρ_int1
    have hcomb : lam₀ * levyContPerturbedOverlapSq N (levyScale μX N) beta t₀ ρ ≤
        C_inf * (N : ℝ)⁻¹ + K₀ * ((N : ℝ) / (levyScale μX N) ^ 2) :=
      calc _ ≤ (levyCoupledFreeEnergy N (levyScale μX N) beta t₀ lam₀ ρ -
              levyInfCoupledFreeEnergy N (levyScale μX N) beta lam₀ ρ) +
            (levyInfCoupledFreeEnergy N (levyScale μX N) beta lam₀ ρ -
              levyInfCoupledFreeEnergy N (levyScale μX N) beta 0 ρ) := hdiff.trans_eq (by ring)
        _ ≤ K₀ * ((N : ℝ) / (levyScale μX N) ^ 2) + (N : ℝ)⁻¹ * C_inf :=
            add_le_add (hlem2.trans_eq (by dsimp only [K₀]; ring)) hinf
        _ = _ := by ring
    calc levyContPerturbedOverlapSq N (levyScale μX N) beta t₀ ρ
        ≤ lam₀⁻¹ * (C_inf * (N : ℝ)⁻¹ + K₀ * ((N : ℝ) / (levyScale μX N) ^ 2)) :=
          (le_inv_mul_iff₀ hlam₀_pos).mpr hcomb
      _ ≤ lam₀⁻¹ * ((C_inf + K₀ * C₁) * (N : ℝ) ^ (1 - 2 / α + ε)) :=
          mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left h_invN_le hC_inf_nn)
            (mul_le_mul_of_nonneg_left hscale_le hK₀_nn)).trans_eq (by ring))
            (inv_nonneg.mpr hlam₀_pos.le)
      _ ≤ K * (N : ℝ) ^ (1 - 2 / α + ε) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
  rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
  by_cases hct : 1 ≤ t₀⁻¹ * t
  · rw [min_eq_left hct, mul_one, show -(2 / α - 1 - ε) = 1 - 2 / α + ε by ring]
    exact (levyContPerturbedOverlapSq_mono N (levyScale μX N) beta hρ_meas ht₀_pos.le
      ((one_le_inv_mul₀ ht₀_pos).mp hct)).trans ht₀_ov
  · push Not at hct
    rw [min_eq_right hct.le, show -((2 / α - 1 - ε) * (t₀⁻¹ * t)) = (1 - 2 / α + ε) * (t / t₀) by
      ring]
    have ht_le : t ≤ t₀ := (inv_mul_lt_one₀ ht₀_pos).mp hct |>.le
    have hpow_le := Real.rpow_le_rpow (levyContPerturbedOverlapSq_nonneg _ _ _ _ _) ht₀_ov
      (div_nonneg ht ht₀_pos.le)
    have hK_pow : K ^ (t / t₀) ≤ K := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hK_ge1 ((div_le_one ht₀_pos).mpr ht_le)
    refine (levyContPerturbedOverlapSq_le_rpow N (levyScale μX N) beta hρ_meas
      ht ht_le ht₀_pos).trans (hpow_le.trans ?_)
    rw [Real.mul_rpow (zero_lt_one.trans_le hK_ge1).le (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hN_pos.le]
    exact mul_le_mul_of_nonneg_right hK_pow (Real.rpow_nonneg hN_pos.le _)

/-- Concrete non-vacuity witness for `chaosLevy`: the symmetric heavy-tailed distribution obtained
as `Rademacher × Exp(3/2)` mapped by `(s, e) ↦ s * (exp e - 1)` (tail exponent `α = 3/2` and
slowly varying factor `L(x) = (x / (1 + x)) ^ (3/2)`), coupled from `gaussianReal 0 1` via its
monotone quantile function, satisfies every hypothesis of `chaosLevy` at `beta = 1`, `ε = 1 / 6`. -/
theorem exists_nontrivial_levyChaos_witness :
    ∃ (α : ℝ) (μX : Measure ℝ) (L : ℝ → ℝ) (ρ : ℝ → ℝ) (beta ε : ℝ),
      1 < α ∧ α < 2 ∧ HasHeavyTailLaw μX α L ∧ Monotone ρ ∧
        HasLaw ρ μX (gaussianReal 0 1) ∧ 0 ≤ beta ∧ 0 < ε ∧ ε < 2 / α - 1 := by
  let α : ℝ := 3 / 2
  have hα_pos : 0 < α := by norm_num
  let r : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let e : Measure ℝ := expMeasure α
  have he_prob : IsProbabilityMeasure e := isProbabilityMeasure_expMeasure hα_pos
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * (Real.exp (max 0 p.2) - 1)
  have hf_meas : Measurable f :=
    measurable_fst.mul ((Real.measurable_exp.comp (measurable_const.max measurable_snd)).sub
      measurable_const)
  let μX : Measure ℝ := (r.prod e).map f
  have hμX_prob : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hSymm : μX.map Neg.neg = μX := by
    have hmap_comp : μX.map Neg.neg = ((r.prod e).map (Prod.map Neg.neg id)).map f := by
      rw [Measure.map_map measurable_neg hf_meas,
        Measure.map_map hf_meas (measurable_neg.prodMap measurable_id)]
      congr 1; ext p; simp [f]
    have hmap_prod : (r.prod e).map (Prod.map Neg.neg id) = r.prod e := by
      rw [← Measure.map_prod_map r e measurable_neg measurable_id,
        TauCeti.Probability.rademacherMeasure_map_neg, Measure.map_id]
    rw [hmap_comp, hmap_prod]
  let L : ℝ → ℝ := fun x ↦ if 0 < x then (x / (1 + x)) ^ α else 1
  have hL_lim : Tendsto L atTop (𝓝 1) := by
    have hrat : Tendsto (fun x : ℝ ↦ x / (1 + x)) atTop (𝓝 1) := by
      have hlim0 : Tendsto (fun x : ℝ ↦ (x⁻¹ + 1)⁻¹) atTop (𝓝 ((0 + 1 : ℝ)⁻¹)) :=
        (tendsto_inv_atTop_zero.add tendsto_const_nhds).inv₀ (by norm_num)
      rw [zero_add, inv_one] at hlim0
      refine hlim0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      field_simp [hx.ne']
    have hlim : Tendsto (fun x : ℝ ↦ (x / (1 + x)) ^ α) atTop (𝓝 1) := by
      simpa [Real.one_rpow] using hrat.rpow_const (Or.inr hα_pos.le)
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by simp [L, hx])
  have htail : ∀ x > 0, μX.real {z : ℝ | x < |z|} = L x / x ^ α := fun x hx ↦ by
    have hf_pre : f ⁻¹' {z : ℝ | x < |z|} =ᵐ[r.prod e] {p : ℝ × ℝ | Real.log (1 + x) < p.2} := by
      have hae_1 : ∀ᵐ p : ℝ × ℝ ∂(r.prod e), p.1 = 1 ∨ p.1 = -1 :=
        measurePreserving_fst.quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
            (Measure.map_id (μ := r)))
      have hae_2 : ∀ᵐ p : ℝ × ℝ ∂(r.prod e), 0 < p.2 :=
        measurePreserving_snd.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure α)
      filter_upwards [hae_1, hae_2] with p hp1 hp2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, abs_mul]
      have h1 : |p.1| = 1 := by rcases hp1 with h | h <;> simp [h]
      rw [h1, one_mul, max_eq_right hp2.le,
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hp2.le))]
      constructor <;> intro h
      · rw [Real.log_lt_iff_lt_exp (by linarith)]; linarith
      · have := (Real.log_lt_iff_lt_exp (by linarith)).mp h; linarith
    have hmeas_set : μX.real {z : ℝ | x < |z|} = (r.prod e).real (f ⁻¹' {z : ℝ | x < |z|}) := by
      rw [Measure.real_def, Measure.map_apply hf_meas (measurableSet_lt measurable_const
        continuous_abs.measurable), Measure.real_def]
    rw [hmeas_set, measureReal_congr hf_pre,
      show {p : ℝ × ℝ | Real.log (1 + x) < p.2} = Set.univ ×ˢ Set.Ioi (Real.log (1 + x)) by
        ext p; simp,
      Measure.real_def, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def]
    dsimp only [e]
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hα_pos,
      ite_eq_left (Real.log_nonneg (by linarith)),
      show -(α * Real.log (1 + x)) = Real.log ((1 + x) ^ (-α)) by
        rw [Real.log_rpow (by linarith)]; ring,
      Real.exp_log (Real.rpow_pos_of_pos (by linarith) _), Real.rpow_neg (by linarith)]
    simp only [L, hx, ↓reduceIte, Real.div_rpow hx.le (by linarith : 0 ≤ 1 + x)]
    field_simp [(Real.rpow_pos_of_pos hx α).ne',
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + x) α).ne']
  let ρ : ℝ → ℝ := fun y ↦ μX.quantile (cdf (gaussianReal 0 1) y)
  have hρ_mono : Monotone ρ := fun y₁ y₂ hy ↦ Measure.monotoneOn_quantile μX
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero y₁,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero y₁⟩
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero y₂,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero y₂⟩
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hy)
  exact ⟨α, μX, L, ρ, 1, 1 / 6, by norm_num, by norm_num,
    ⟨hμX_prob, hSymm, IsSlowlyVarying.of_tendsto_nhds one_pos hL_lim, fun x hx ↦ by
      simp only [L, hx, ↓reduceIte]; exact Real.rpow_pos_of_pos (div_pos hx (by linarith)) α,
      htail⟩, hρ_mono,
    ⟨hρ_mono.measurable.aemeasurable,
      ProbabilityTheory.map_quantile_cdf_gaussianReal μX one_ne_zero⟩,
    by norm_num, by norm_num, by norm_num⟩

end ChaosTheorem

end Papers.arxiv_2404_09409


