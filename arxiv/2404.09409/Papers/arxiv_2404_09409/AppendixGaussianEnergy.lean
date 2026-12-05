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

public import Papers.arxiv_2404_09409.AppendixLowerBoundsSemigroup
public import Papers.arxiv_2404_09409.Defs

import PaperLib.Probability.Malliavin.HermiteIBP
import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Chen–Panchenko Gaussian Gibbs Energy Variance Inequality

This module establishes the Gaussian Gibbs energy variance inequalities needed in Appendix A
(`\label{prop: continuous perturbation: lower bound 2}`) of Chen, Kim, and Sen
(`arXiv:2404.09409`, 2025-04-08, `output.tex:1643`):

1. **Independent derivative-variance bound**: `indep_gaussian_energy_var_le`, showing via
   coordinatewise Gaussian integration by parts on the Gibbs internal energy that for any finite
   hypergraph `E` and inverse temperature `b > 0`,
   $$2 \sum_{a \in E} \mathbb{E}\bigl(1 - \langle s_a \rangle^2\bigr) \le \frac{2 |E|}{b}.$$
2. **Chen–Panchenko energy variance inequality**: `chenPanchenko_gaussian_energy_var_le`,
   showing via second-order Gaussian integration by parts and Cauchy–Schwarz that for any finite
   hypergraph `E` and `b > 0`,
   $$\mathbb{E}\langle |H_J(\sigma^1) - H_J(\sigma^2)|^2 \rangle \le
     \frac{2\sqrt{2}\, |E|^{3/2}}{b}.$$

## Main declarations

- `indep_gaussian_energy_var_le`
- `chenPanchenko_gaussian_energy_var_le`

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08), Appendix A:
- Theorem 4 of Chen–Panchenko (2014) as used in `\label{prop: continuous perturbation:
  lower bound 2}` (`output.tex:1643`): `chenPanchenko_gaussian_energy_var_le` and
  `indep_gaussian_energy_var_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

section ElementaryTools

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hint : Integrable g ν) : Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure (hmp.map_eq.symm ▸ hint.aestronglyMeasurable) hmp.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)

private lemma integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} {g : β → E} (hmp : MeasurePreserving f μ ν)
    (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

private lemma integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma integral_coord_mul_eq_integral_update_deriv_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (e : ι)
    (hdiff : ∀ x : ι → ℝ, Differentiable ℝ (fun z : ℝ ↦ F (Function.update x e z)))
    (hint_xf : Integrable (fun x : ι → ℝ ↦ x e * F x) γ[ι])
    (hint_df : Integrable (fun x : ι → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e))
      γ[ι]) :
    ∫ x : ι → ℝ, x e * F x ∂γ[ι] =
      ∫ x : ι → ℝ, deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e) ∂γ[ι] := by
  have hmp := TauCeti.measurePreserving_update_prod_pi
    (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) e
  have hpx := integrable_comp_mp (g := fun x : ι → ℝ ↦ x e * F x) hmp hint_xf
  have hpd := integrable_comp_mp
    (g := fun x : ι → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e)) hmp hint_df
  have hL : (∫ x : ι → ℝ, x e * F x ∂γ[ι]) =
      ∫ x : ι → ℝ, ∫ z : ℝ, z * F (Function.update x e z) ∂gaussianReal 0 1 ∂γ[ι] := by
    rw [← integral_comp_mp (g := fun x : ι → ℝ ↦ x e * F x) hmp hint_xf.aestronglyMeasurable]
    have hpx' : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * F (Function.update q.1 e q.2))
        (γ[ι].prod (gaussianReal 0 1)) := by simpa only [Function.update_self] using hpx
    simpa only [Function.update_self] using integral_prod _ hpx'
  have hR : (∫ x : ι → ℝ, deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e) ∂γ[ι]) =
      ∫ x : ι → ℝ, ∫ z : ℝ, deriv (fun z' : ℝ ↦ F (Function.update x e z')) z
        ∂gaussianReal 0 1 ∂γ[ι] := by
    rw [← integral_comp_mp
      (g := fun x : ι → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e))
      hmp hint_df.aestronglyMeasurable]
    have hpd' : Integrable (fun q : (ι → ℝ) × ℝ ↦
        deriv (fun z' ↦ F (Function.update q.1 e z')) q.2) (γ[ι].prod (gaussianReal 0 1)) := by
      simpa only [Function.update_self, Function.update_idem] using hpd
    simpa only [Function.update_self, Function.update_idem] using integral_prod _ hpd'
  rw [hL, hR]; refine integral_congr_ae ?_
  filter_upwards [hpx.prod_right_ae, hpd.prod_right_ae] with x hx1 hx2
  simp only [Function.update_self, Function.update_idem] at hx1 hx2
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun z ↦ F (Function.update x e z)) (hdiff x) hx1 hx2

private lemma integrable_of_abs_le_const_mul_exp_sum {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ x : ι → ℝ, |f x| ≤ C * Real.exp (∑ e : ι, |x e|)) :
    Integrable f γ[ι] := by
  have hexp := ProbabilityTheory.integrable_exp_mul_sum_abs_pi_gaussianReal (ι := ι) 1
  have hdom : Integrable (fun x : ι → ℝ ↦ C * Real.exp (∑ e : ι, |x e|)) γ[ι] := by
    simpa only [one_mul] using hexp.const_mul C
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hb x

private lemma pow_le_factorial_mul_exp {k : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu k
  have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hk).mp h |>.trans_eq (mul_comm _ _)

private lemma integrable_coord_pow_pi {ι : Type*} [Fintype ι] (k : ℕ)
    {f : (ι → ℝ) → ℝ} (hm : Measurable f) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ x : ι → ℝ, |f x| ≤ A + B * (∑ e : ι, |x e|) ^ k) :
    Integrable f γ[ι] := by
  refine integrable_of_abs_le_const_mul_exp_sum hm (C := A + (k.factorial : ℝ) * B) fun x ↦ ?_
  have hU : 0 ≤ ∑ e : ι, |x e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : (1 : ℝ) ≤ Real.exp (∑ e : ι, |x e|) := Real.one_le_exp hU
  have hk : (∑ e : ι, |x e|) ^ k ≤ (k.factorial : ℝ) * Real.exp (∑ e : ι, |x e|) :=
    pow_le_factorial_mul_exp (k := k) hU
  calc |f x| ≤ A + B * (∑ e : ι, |x e|) ^ k := hb x
    _ ≤ A * Real.exp (∑ e : ι, |x e|) +
          B * ((k.factorial : ℝ) * Real.exp (∑ e : ι, |x e|)) := by nlinarith
    _ = (A + (k.factorial : ℝ) * B) * Real.exp (∑ e : ι, |x e|) := by ring

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, g x ^ 2 ∂μ
  let C : ℝ := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 < t → 2 * C ≤ t ^ 2 * A + t⁻¹ ^ 2 * B := fun t ht ↦ by
    have hnn : 0 ≤ ∫ x, (t * f x - t⁻¹ * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have hexp : (fun x ↦ (t * f x - t⁻¹ * g x) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 - 2 * (f x * g x)) + t⁻¹ ^ 2 * g x ^ 2 := funext fun x ↦ by
      calc (t * f x - t⁻¹ * g x) ^ 2
          = t ^ 2 * f x ^ 2 - 2 * (t * t⁻¹) * (f x * g x) + t⁻¹ ^ 2 * g x ^ 2 := by ring
        _ = (t ^ 2 * f x ^ 2 - 2 * (f x * g x)) + t⁻¹ ^ 2 * g x ^ 2 := by rw [h1]; ring
    have hint1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul 2)
    have hint2 : Integrable (fun x ↦ t⁻¹ ^ 2 * g x ^ 2) μ := hg2.const_mul (t⁻¹ ^ 2)
    rw [hexp, integral_add hint1 hint2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ t ^ 2 * A - 2 * C + t⁻¹ ^ 2 * B at hnn
    linarith
  rcases le_or_gt C 0 with hC0 | hCpos
  · exact hC0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have heps : ∀ ε : ℝ, 0 < ε → C ≤ Real.sqrt (A + ε) * Real.sqrt (B + ε) := fun ε hε ↦ by
      have hAε : 0 < A + ε := by linarith
      have hBε : 0 < B + ε := by linarith
      set rA : ℝ := Real.sqrt (A + ε)
      set rB : ℝ := Real.sqrt (B + ε)
      have hrA : 0 < rA := Real.sqrt_pos.mpr hAε
      have hrB : 0 < rB := Real.sqrt_pos.mpr hBε
      set t : ℝ := Real.sqrt (rB / rA)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hrB hrA)
      have hq := hquad t ht
      have hq' : 2 * C ≤ t ^ 2 * (A + ε) + t⁻¹ ^ 2 * (B + ε) := by
        nlinarith [sq_nonneg t, sq_nonneg t⁻¹]
      have ht2 : t ^ 2 = rB / rA := Real.sq_sqrt (div_pos hrB hrA).le
      have hti2 : t⁻¹ ^ 2 = rA / rB := by rw [inv_pow, ht2, inv_div]
      rw [ht2, hti2, show A + ε = rA * rA from (Real.mul_self_sqrt hAε.le).symm,
        show B + ε = rB * rB from (Real.mul_self_sqrt hBε.le).symm] at hq'
      have hdivA : (rB / rA) * (rA * rA) = rA * rB := by field_simp [hrA.ne']
      have hdivB : (rA / rB) * (rB * rB) = rA * rB := by field_simp [hrB.ne']
      rw [hdivA, hdivB] at hq'
      linarith
    have htend : Tendsto (fun n : ℕ ↦
        Real.sqrt (A + ((n : ℝ) + 1)⁻¹) * Real.sqrt (B + ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 (Real.sqrt A * Real.sqrt B)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (A + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (Real.sqrt A)) :=
        (Real.continuous_sqrt.tendsto A).comp (by simpa using tendsto_const_nhds.add h0)
      have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (B + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (Real.sqrt B)) :=
        (Real.continuous_sqrt.tendsto B).comp (by simpa using tendsto_const_nhds.add h0)
      exact h1.mul h2
    exact ge_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦ heps (((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hf2' : Integrable (fun x ↦ |f x| ^ 2) μ := by simpa only [sq_abs] using hf2
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) μ := integrable_const _
  have hmul : Integrable (fun x ↦ |f x| * 1) μ := by simpa using hf1.abs
  have hcs := integral_mul_le_sqrt_mul_sqrt hf2' h1 hmul
  simpa [sq_abs] using hcs

private lemma integral_eval_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (e : ι) :
    ∫ x : ι → ℝ, x e ^ 2 ∂γ[ι] = 1 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) e
  have h := integral_comp_mp (g := fun z : ℝ ↦ z ^ 2) hmp
    (measurable_id.pow_const 2).aestronglyMeasurable
  change (∫ x : ι → ℝ, x e ^ 2 ∂γ[ι]) = ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 at h
  rw [h, TauCeti.Probability.integral_sq_gaussianReal]; simp

private lemma integral_eval_pow_four_pi_gaussianReal {ι : Type*} [Fintype ι] (e : ι) :
    ∫ x : ι → ℝ, x e ^ 4 ∂γ[ι] = 3 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) e
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal (0 : ℝ) 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
  have h := integral_comp_mp (g := fun z : ℝ ↦ z ^ 4) hmp
    (measurable_id.pow_const 4).aestronglyMeasurable
  change (∫ x : ι → ℝ, x e ^ 4 ∂γ[ι]) = ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 at h
  rw [h, h4]

private lemma integral_eval_mul_ne_pi_gaussianReal {ι : Type*} [Fintype ι]
    {a c : ι} (hac : a ≠ c) (φ₁ φ₂ : ℝ → ℝ) (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) :
    ∫ x : ι → ℝ, φ₁ (x a) * φ₂ (x c) ∂γ[ι] =
      (∫ z : ℝ, φ₁ z ∂gaussianReal 0 1) * (∫ z : ℝ, φ₂ z ∂gaussianReal 0 1) := by
  classical
  have hmp_u := TauCeti.measurePreserving_update_prod_pi
    (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) a
  have hmp_c := measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) c
  have hm_prod : Measurable (fun x : ι → ℝ ↦ φ₁ (x a) * φ₂ (x c)) :=
    (hm₁.comp (measurable_pi_apply a)).mul (hm₂.comp (measurable_pi_apply c))
  have hcomp : ∫ x : ι → ℝ, φ₁ (x a) * φ₂ (x c) ∂γ[ι] =
      ∫ q : (ι → ℝ) × ℝ, φ₂ (q.1 c) * φ₁ q.2 ∂(γ[ι].prod (gaussianReal 0 1)) := by
    rw [← integral_comp_mp (g := fun x : ι → ℝ ↦ φ₁ (x a) * φ₂ (x c)) hmp_u
      hm_prod.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp only [Function.update_self, Function.update_of_ne hac.symm, mul_comm]
  rw [hcomp, integral_prod_mul (μ := γ[ι]) (ν := gaussianReal 0 1)
      (f := fun x : ι → ℝ ↦ φ₂ (x c)) (g := fun z : ℝ ↦ φ₁ z),
    integral_comp_mp hmp_c hm₂.aestronglyMeasurable, mul_comm]

end ElementaryTools

section ChenPanchenkoEnergyVariance

private noncomputable def linHam {N : ℕ} (E : Finset (Finset (Fin N))) (J : E → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  mixedSpinHamiltonian E (fun _ x ↦ x) J σ

private lemma linHam_eq_eta {N : ℕ} (E : Finset (Finset (Fin N))) (J : E → ℝ) :
    linHam E J = mixedSpinHamiltonian E (fun _ x ↦ x) J := rfl

private lemma linHam_def {N : ℕ} (E : Finset (Finset (Fin N))) (J : E → ℝ)
    (σ : Fin N → Bool) :
    linHam E J σ = ∑ e : E, J e * isingSpinProd e.1 σ := rfl

private lemma abs_linHam_le {N : ℕ} (E : Finset (Finset (Fin N))) (J : E → ℝ)
    (σ : Fin N → Bool) :
    |linHam E J σ| ≤ ∑ e : E, |J e| := by
  rw [linHam_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, abs_isingSpinProd, mul_one]

private lemma measurable_linHam {N : ℕ} (E : Finset (Finset (Fin N))) (σ : Fin N → Bool) :
    Measurable (fun J : E → ℝ ↦ linHam E J σ) :=
  measurable_mixedSpinHamiltonian E (fun _ ↦ measurable_id) σ

private lemma measurable_linGibbsWeight {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) (σ : Fin N → Bool) :
    Measurable (fun J : E → ℝ ↦
      (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E J)).real {σ}) := by
  simp_rw [linHam_eq_eta, mixedGibbsMeasure_real_singleton_ofReal hb,
    mixedBoltzmannWeight_def, mixedPartition_def, mixedBoltzmannWeight_def]
  have hw : ∀ τ : Fin N → Bool,
      Measurable (fun J : E → ℝ ↦ Real.exp (b * mixedSpinHamiltonian E (fun _ x ↦ x) J τ)) :=
    fun τ ↦ Real.measurable_exp.comp
      (measurable_const.mul (measurable_mixedSpinHamiltonian E (fun _ ↦ measurable_id) τ))
  exact (hw σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hw τ)

private lemma hasDerivAt_linHam_update {N : ℕ} (E : Finset (Finset (Fin N))) (J : E → ℝ)
    (a : E) (z0 : ℝ) (σ : Fin N → Bool) :
    HasDerivAt (fun z : ℝ ↦ linHam E (Function.update J a z) σ) (isingSpinProd a.1 σ) z0 := by
  have hsplit : (fun z : ℝ ↦ linHam E (Function.update J a z) σ) =
      fun z : ℝ ↦ z * isingSpinProd a.1 σ +
        ∑ e ∈ Finset.univ.erase a, J e * isingSpinProd e.1 σ := by
    ext z
    rw [linHam_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hsplit]
  exact (((hasDerivAt_id z0).mul_const (isingSpinProd a.1 σ)).add_const
    (∑ e ∈ Finset.univ.erase a, J e * isingSpinProd e.1 σ)).congr_deriv (one_mul _)

private lemma continuous_gibbsExpect_lin {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) (f : (Fin N → Bool) → ℝ) :
    Continuous (gibbsExpect E (fun _ x ↦ x) b f) :=
  (contDiff_gibbsExpect E (n := 1) (fun _ ↦ contDiff_id) hb f).continuous

private lemma hasDerivAt_gibbsExpect_update {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) (f : (Fin N → Bool) → ℝ) (a : E) (J : E → ℝ) (z0 : ℝ) :
    HasDerivAt (fun z : ℝ ↦ gibbsExpect E (fun _ x ↦ x) b f (Function.update J a z))
      (b * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ f σ * isingSpinProd a.1 σ)
          (Function.update J a z0) -
        gibbsExpect E (fun _ x ↦ x) b f (Function.update J a z0) *
          gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ)
            (Function.update J a z0)))
      z0 := by
  have hfn : (fun z : ℝ ↦ gibbsExpect E (fun _ x ↦ x) b f (Function.update J a z)) =
      (fun z : ℝ ↦ ∑ σ : Fin N → Bool,
        mixedBoltzmannWeight b (linHam E (Function.update J a z)) σ * f σ) /
      (fun z : ℝ ↦ mixedPartition b (linHam E (Function.update J a z))) :=
    funext fun z ↦ gibbsExpect_eq_div E (fun _ x ↦ x) hb f (Function.update J a z)
  have hw : ∀ σ : Fin N → Bool,
      HasDerivAt (fun z : ℝ ↦ mixedBoltzmannWeight b (linHam E (Function.update J a z)) σ)
        (mixedBoltzmannWeight b (linHam E (Function.update J a z0)) σ *
          (b * isingSpinProd a.1 σ)) z0 := fun σ ↦ by
    simpa [mixedBoltzmannWeight_def] using
      ((hasDerivAt_linHam_update E J a z0 σ).const_mul b).exp
  have hnum := HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ (hw σ).mul_const (f σ)
  have hden : HasDerivAt
      (fun z : ℝ ↦ mixedPartition b (linHam E (Function.update J a z)))
      (∑ σ : Fin N → Bool,
        mixedBoltzmannWeight b (linHam E (Function.update J a z0)) σ *
          (b * isingSpinProd a.1 σ)) z0 := by
    simp_rw [mixedPartition_def]
    exact HasDerivAt.fun_sum fun σ _ ↦ hw σ
  have hZ0 : mixedPartition b (linHam E (Function.update J a z0)) ≠ 0 :=
    (mixedPartition_pos b _).ne'
  rw [hfn]
  refine (hnum.div hden hZ0).congr_deriv ?_
  set J0 := Function.update J a z0
  set Z := mixedPartition b (linHam E J0)
  set num1 := ∑ σ : Fin N → Bool,
    mixedBoltzmannWeight b (linHam E J0) σ * (f σ * isingSpinProd a.1 σ)
  set num0 := ∑ σ : Fin N → Bool, mixedBoltzmannWeight b (linHam E J0) σ * f σ
  set nums := ∑ σ : Fin N → Bool, mixedBoltzmannWeight b (linHam E J0) σ * isingSpinProd a.1 σ
  have h1 : (∑ σ : Fin N → Bool,
      (mixedBoltzmannWeight b (linHam E J0) σ * (b * isingSpinProd a.1 σ)) * f σ) =
      b * num1 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have h2 : (∑ σ : Fin N → Bool,
      mixedBoltzmannWeight b (linHam E J0) σ * (b * isingSpinProd a.1 σ)) =
      b * nums := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [h1, h2, gibbsExpect_eq_div E (fun _ x ↦ x) hb _ J0,
    gibbsExpect_eq_div E (fun _ x ↦ x) hb f J0,
    gibbsExpect_eq_div E (fun _ x ↦ x) hb _ J0]
  change (b * num1 * Z - num0 * (b * nums)) / Z ^ 2 =
    b * (num1 / Z - (num0 / Z) * (nums / Z))
  field_simp [hZ0]

private noncomputable def linGibbsEnergy {N : ℕ} (E : Finset (Finset (Fin N))) (b : ℝ)
    (J : E → ℝ) : ℝ :=
  gibbsExpect E (fun _ x ↦ x) b (linHam E J) J

private lemma linGibbsEnergy_eq_sum {N : ℕ} (E : Finset (Finset (Fin N))) (b : ℝ)
    (J : E → ℝ) :
    linGibbsEnergy E b J =
      ∑ e : E, J e * gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) J := by
  simp only [linGibbsEnergy, gibbsExpect_def, linHam_def]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [integral_const_mul]

private lemma abs_linGibbsEnergy_le {N : ℕ} (E : Finset (Finset (Fin N))) (b : ℝ) (J : E → ℝ) :
    |linGibbsEnergy E b J| ≤ ∑ e : E, |J e| := by
  rw [linGibbsEnergy_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ (abs_isingSpinProd e.1 σ).le) J)
    (abs_nonneg _)).trans_eq (mul_one _)

private lemma linGibbsEnergy_sq_le {N : ℕ} (E : Finset (Finset (Fin N))) (b : ℝ) (J : E → ℝ) :
    linGibbsEnergy E b J ^ 2 ≤ (∑ e : E, J e ^ 2) * (E.card : ℝ) := by
  rw [linGibbsEnergy_eq_sum]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J
    (fun e ↦ gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) J)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ∑ e : E, gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) J ^ 2
      ≤ ∑ _e : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_gibbsExpect_le E (fun _ x ↦ x) b
          (fun σ ↦ (abs_isingSpinProd e.1 σ).le) J)
    _ = (E.card : ℝ) := by simp

private lemma measurable_linGibbsEnergy {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) :
    Measurable (linGibbsEnergy E b) := by
  simp_rw [funext (linGibbsEnergy_eq_sum E b)]
  exact Finset.measurable_sum Finset.univ fun e _ ↦
    (measurable_pi_apply e).mul (continuous_gibbsExpect_lin E hb _).measurable

private lemma hasDerivAt_linGibbsEnergy_update {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) (a : E) (J : E → ℝ) (z0 : ℝ) :
    HasDerivAt (fun z : ℝ ↦ linGibbsEnergy E b (Function.update J a z))
      (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) (Function.update J a z0) +
        b * (gibbsExpect E (fun _ x ↦ x) b
            (fun σ ↦ linHam E (Function.update J a z0) σ * isingSpinProd a.1 σ)
            (Function.update J a z0) -
          linGibbsEnergy E b (Function.update J a z0) *
            gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ)
              (Function.update J a z0)))
      z0 := by
  have hfn : (fun z : ℝ ↦ linGibbsEnergy E b (Function.update J a z)) =
      (fun z : ℝ ↦ ∑ σ : Fin N → Bool,
        mixedBoltzmannWeight b (linHam E (Function.update J a z)) σ *
          linHam E (Function.update J a z) σ) /
      (fun z : ℝ ↦ mixedPartition b (linHam E (Function.update J a z))) :=
    funext fun z ↦ gibbsExpect_eq_div E (fun _ x ↦ x) hb _ (Function.update J a z)
  have hw : ∀ σ : Fin N → Bool,
      HasDerivAt (fun z : ℝ ↦ mixedBoltzmannWeight b (linHam E (Function.update J a z)) σ)
        (mixedBoltzmannWeight b (linHam E (Function.update J a z0)) σ *
          (b * isingSpinProd a.1 σ)) z0 := fun σ ↦ by
    simpa [mixedBoltzmannWeight_def] using
      ((hasDerivAt_linHam_update E J a z0 σ).const_mul b).exp
  have hterm : ∀ σ : Fin N → Bool,
      HasDerivAt (fun z : ℝ ↦
          mixedBoltzmannWeight b (linHam E (Function.update J a z)) σ *
            linHam E (Function.update J a z) σ)
        ((mixedBoltzmannWeight b (linHam E (Function.update J a z0)) σ *
            (b * isingSpinProd a.1 σ)) * linHam E (Function.update J a z0) σ +
          mixedBoltzmannWeight b (linHam E (Function.update J a z0)) σ *
            isingSpinProd a.1 σ) z0 := fun σ ↦
    (hw σ).mul (hasDerivAt_linHam_update E J a z0 σ)
  have hnum := HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ hterm σ
  have hden : HasDerivAt
      (fun z : ℝ ↦ mixedPartition b (linHam E (Function.update J a z)))
      (∑ σ : Fin N → Bool,
        mixedBoltzmannWeight b (linHam E (Function.update J a z0)) σ *
          (b * isingSpinProd a.1 σ)) z0 := by
    simp_rw [mixedPartition_def]; exact HasDerivAt.fun_sum fun σ _ ↦ hw σ
  have hZ0 : mixedPartition b (linHam E (Function.update J a z0)) ≠ 0 :=
    (mixedPartition_pos b _).ne'
  rw [hfn]
  refine (hnum.div hden hZ0).congr_deriv ?_
  set J0 := Function.update J a z0
  set Z := mixedPartition b (linHam E J0)
  set nums := ∑ σ : Fin N → Bool, mixedBoltzmannWeight b (linHam E J0) σ * isingSpinProd a.1 σ
  set numHs := ∑ σ : Fin N → Bool,
    mixedBoltzmannWeight b (linHam E J0) σ * (linHam E J0 σ * isingSpinProd a.1 σ)
  set numH := ∑ σ : Fin N → Bool, mixedBoltzmannWeight b (linHam E J0) σ * linHam E J0 σ
  have hnum_eq : (∑ σ : Fin N → Bool,
      ((mixedBoltzmannWeight b (linHam E J0) σ * (b * isingSpinProd a.1 σ)) * linHam E J0 σ +
        mixedBoltzmannWeight b (linHam E J0) σ * isingSpinProd a.1 σ)) =
      b * numHs + nums := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hden_eq : (∑ σ : Fin N → Bool,
      mixedBoltzmannWeight b (linHam E J0) σ * (b * isingSpinProd a.1 σ)) = b * nums := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hnum_eq, hden_eq, gibbsExpect_eq_div E (fun _ x ↦ x) hb _ J0,
    gibbsExpect_eq_div E (fun _ x ↦ x) hb _ J0]
  dsimp only [linGibbsEnergy]
  rw [gibbsExpect_eq_div E (fun _ x ↦ x) hb _ J0]
  change ((b * numHs + nums) * Z - numH * (b * nums)) / Z ^ 2 =
    nums / Z + b * (numHs / Z - (numH / Z) * (nums / Z))
  field_simp [hZ0]; ring

private lemma poly_le_one_add_cube {u : ℝ} (hu : 0 ≤ u) :
    u ≤ 1 + u ^ 3 ∧ u ^ 2 ≤ 1 + u ^ 3 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · constructor <;> nlinarith [pow_nonneg hu 3]
  · constructor <;> nlinarith [sq_nonneg u]

private lemma integral_linGibbsEnergy_eq {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) :
    ∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E] =
      b * ∑ a : E, ∫ J : E → ℝ,
        (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ^ 2) ∂γ[E] := by
  have hedge_ibp : ∀ a : E,
      ∫ J : E → ℝ,
          J a * gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ∂γ[E] =
        b * ∫ J : E → ℝ,
          (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ^ 2) ∂γ[E] := by
    intro a
    let F : (E → ℝ) → ℝ := fun J ↦
      gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J
    have hdiff : ∀ J : E → ℝ, Differentiable ℝ (fun z : ℝ ↦ F (Function.update J a z)) :=
      fun J z0 ↦
        (hasDerivAt_gibbsExpect_update E hb (fun σ ↦ isingSpinProd a.1 σ) a J z0).differentiableAt
    have hderiv_eq : ∀ J : E → ℝ,
        deriv (fun z : ℝ ↦ F (Function.update J a z)) (J a) = b * (1 - F J ^ 2) := fun J ↦ by
      have hd := hasDerivAt_gibbsExpect_update E hb (fun σ ↦ isingSpinProd a.1 σ) a J (J a)
      rw [hd.deriv, Function.update_eq_self]
      have h1 : gibbsExpect E (fun _ x ↦ x) b
          (fun σ ↦ isingSpinProd a.1 σ * isingSpinProd a.1 σ) J = 1 := by
        have hs : (fun σ : Fin N → Bool ↦ isingSpinProd a.1 σ * isingSpinProd a.1 σ) =
            fun _ ↦ 1 := funext fun σ ↦ by rw [← sq, isingSpinProd_sq]
        simp [gibbsExpect_def, hs]
      rw [h1, sq]
    have hF_m : Measurable F := (continuous_gibbsExpect_lin E hb _).measurable
    have hint_xf : Integrable (fun J : E → ℝ ↦ J a * F J) γ[E] :=
      integrable_coord_pow_pi 3 ((measurable_pi_apply a).mul hF_m) 1 1 zero_le_one zero_le_one
        fun J ↦ by
          have hF1 : |F J| ≤ 1 :=
            abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ (abs_isingSpinProd a.1 σ).le) J
          have hUa : |J a| ≤ ∑ e : E, |J e| :=
            Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ a)
          have hU0 : 0 ≤ ∑ e : E, |J e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          rw [abs_mul]
          calc |J a| * |F J| ≤ |J a| * 1 := mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)
            _ ≤ 1 + 1 * (∑ e : E, |J e|) ^ 3 := by
                rw [mul_one, one_mul]; exact hUa.trans (poly_le_one_add_cube hU0).1
    have hint_df : Integrable
        (fun J : E → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update J a z)) (J a)) γ[E] := by
      simp_rw [hderiv_eq]
      exact integrable_bdd (measurable_const.mul (measurable_const.sub (hF_m.pow_const 2)))
        (M := 2 * b) fun J ↦ by
          rw [abs_mul, abs_of_nonneg hb]
          have hF1 : |F J| ≤ 1 :=
            abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ (abs_isingSpinProd a.1 σ).le) J
          have hFsq : F J ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hF1
          have hsub : |1 - F J ^ 2| ≤ 2 := by
            rw [abs_of_nonneg (by linarith [sq_nonneg (F J)])]; linarith [sq_nonneg (F J)]
          exact (mul_le_mul_of_nonneg_left hsub hb).trans_eq (mul_comm b 2)
    have hibp := integral_coord_mul_eq_integral_update_deriv_pi F a hdiff hint_xf hint_df
    simp_rw [hderiv_eq, integral_const_mul] at hibp
    exact hibp
  have hint_a : ∀ a : E,
      Integrable (fun J : E → ℝ ↦
        J a * gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J) γ[E] := fun a ↦
    integrable_coord_pow_pi 3
      ((measurable_pi_apply a).mul (continuous_gibbsExpect_lin E hb _).measurable)
      1 1 zero_le_one zero_le_one fun J ↦ by
        have hF1 := abs_gibbsExpect_le E (fun _ x ↦ x) b
          (fun σ ↦ (abs_isingSpinProd a.1 σ).le) J
        have hUa : |J a| ≤ ∑ e : E, |J e| :=
          Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ a)
        rw [abs_mul]
        calc |J a| * _ ≤ |J a| * 1 := mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)
          _ ≤ 1 + 1 * (∑ e : E, |J e|) ^ 3 := by
              rw [mul_one, one_mul]
              exact hUa.trans (poly_le_one_add_cube (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1
  simp_rw [funext (linGibbsEnergy_eq_sum E b)]
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ hedge_ibp a

private lemma integral_linGibbsEnergy_nonneg {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) :
    0 ≤ ∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E] := by
  rw [integral_linGibbsEnergy_eq E hb]
  refine mul_nonneg hb (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun J ↦ ?_)
  change (0 : ℝ) ≤ _
  have h1 := abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ (abs_isingSpinProd a.1 σ).le) J
  have hsq : gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  linarith

private lemma integrable_linGibbsEnergy {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) :
    Integrable (linGibbsEnergy E b) γ[E] :=
  integrable_coord_pow_pi 3 (measurable_linGibbsEnergy E hb) 1 1 zero_le_one zero_le_one fun J ↦
    (abs_linGibbsEnergy_le E b J).trans (by simpa [one_mul] using (poly_le_one_add_cube
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1)

private lemma integrable_linGibbsEnergy_sq {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) :
    Integrable (fun J : E → ℝ ↦ linGibbsEnergy E b J ^ 2) γ[E] :=
  integrable_coord_pow_pi 3 ((measurable_linGibbsEnergy E hb).pow_const 2)
    1 1 zero_le_one zero_le_one fun J ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |linGibbsEnergy E b J| ^ 2 ≤ (∑ e : E, |J e|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_linGibbsEnergy_le E b J) 2
      exact h1.trans (by simpa [one_mul] using (poly_le_one_add_cube
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2)

private lemma integral_linGibbsEnergy_sq_le {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) :
    ∫ J : E → ℝ, linGibbsEnergy E b J ^ 2 ∂γ[E] ≤ (E.card : ℝ) ^ 2 := by
  have hint_E2 : Integrable (fun J : E → ℝ ↦ linGibbsEnergy E b J ^ 2) γ[E] :=
    integrable_linGibbsEnergy_sq E hb
  have hint_sq_e : ∀ e : E, Integrable (fun J : E → ℝ ↦ J e ^ 2) γ[E] := fun e ↦
    integrable_coord_pow_pi 3 ((measurable_pi_apply e).pow_const 2)
      1 1 zero_le_one zero_le_one fun J ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |J e| ^ 2 ≤ (∑ a : E, |J a|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Finset.single_le_sum (f := fun a : E ↦ |J a|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)) 2
        exact h1.trans (by simpa [one_mul] using (poly_le_one_add_cube
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2)
  calc ∫ J : E → ℝ, linGibbsEnergy E b J ^ 2 ∂γ[E]
      ≤ ∫ J : E → ℝ, (∑ e : E, J e ^ 2) * (E.card : ℝ) ∂γ[E] :=
        integral_mono hint_E2 ((integrable_finsetSum Finset.univ fun e _ ↦ hint_sq_e e).mul_const _)
          (linGibbsEnergy_sq_le E b)
    _ = (∑ e : E, ∫ J : E → ℝ, J e ^ 2 ∂γ[E]) * (E.card : ℝ) := by
        rw [integral_mul_const, integral_finsetSum Finset.univ fun e _ ↦ hint_sq_e e]
    _ = (E.card : ℝ) ^ 2 := by
        simp_rw [integral_eval_sq_pi_gaussianReal, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, mul_one, sq]

/-- **Independent Gaussian derivative-variance energy bound**: for any finite hypergraph `E` and
inverse temperature `b > 0`, twice the sum of expected Gibbs spin-product variances satisfies
$$2 \sum_{a \in E} \mathbb{E}\bigl(1 - \langle s_a \rangle^2\bigr) \le \frac{2 |E|}{b}.$$ -/
theorem indep_gaussian_energy_var_le {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 < b) :
    2 * ∑ a : E, ∫ J : E → ℝ,
        (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ^ 2) ∂gaussianPi E ≤
      2 * (E.card : ℝ) / b := by
  rw [gaussianPi_def]
  have hint_E : Integrable (linGibbsEnergy E b) γ[E] := integrable_linGibbsEnergy E hb.le
  have hint_E2 : Integrable (fun J : E → ℝ ↦ linGibbsEnergy E b J ^ 2) γ[E] :=
    integrable_linGibbsEnergy_sq E hb.le
  have hE_le : ∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E] ≤ (E.card : ℝ) := by
    calc ∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]
        ≤ ∫ J : E → ℝ, |linGibbsEnergy E b J| ∂γ[E] :=
          integral_mono hint_E hint_E.abs (fun J ↦ le_abs_self _)
      _ ≤ Real.sqrt (∫ J : E → ℝ, linGibbsEnergy E b J ^ 2 ∂γ[E]) :=
          integral_abs_le_sqrt_integral_sq hint_E hint_E2
      _ ≤ Real.sqrt ((E.card : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (integral_linGibbsEnergy_sq_le E hb.le)
      _ = (E.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  rw [show 2 * ∑ a : E, ∫ J : E → ℝ,
      (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ^ 2) ∂γ[E] =
      (2 / b) * (b * ∑ a : E, ∫ J : E → ℝ,
        (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J ^ 2) ∂γ[E]) by
      field_simp [hb.ne'], ← integral_linGibbsEnergy_eq E hb.le]
  calc (2 / b) * ∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]
      ≤ (2 / b) * (E.card : ℝ) := mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = 2 * (E.card : ℝ) / b := by ring

private lemma gibbsEnergySqDiff_eq {N : ℕ} (E : Finset (Finset (Fin N))) (b : ℝ) (J : E → ℝ) :
    (∫ p : (Fin N → Bool) × (Fin N → Bool), (linHam E J p.1 - linHam E J p.2) ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E J)).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E J)))) =
      2 * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
        linGibbsEnergy E b J ^ 2) := by
  let G := mixedGibbsMeasure (ENNReal.ofReal b) (linHam E J)
  have hexp : (fun p : (Fin N → Bool) × (Fin N → Bool) ↦ (linHam E J p.1 - linHam E J p.2) ^ 2) =
      fun p ↦ linHam E J p.1 ^ 2 - 2 * (linHam E J p.1 * linHam E J p.2) +
        linHam E J p.2 ^ 2 := by ext p; ring
  have h1 : ∫ p : (Fin N → Bool) × (Fin N → Bool), linHam E J p.1 ^ 2 ∂(G.prod G) =
      gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J := by
    change ∫ p : (Fin N → Bool) × (Fin N → Bool), linHam E J p.1 ^ 2 ∂(G.prod G) =
      ∫ σ : Fin N → Bool, linHam E J σ ^ 2 ∂G
    exact integral_comp_mp (g := fun σ : Fin N → Bool ↦ linHam E J σ ^ 2)
      (measurePreserving_fst (μ := G) (ν := G)) Measurable.of_discrete.aestronglyMeasurable
  have h2 : ∫ p : (Fin N → Bool) × (Fin N → Bool), linHam E J p.2 ^ 2 ∂(G.prod G) =
      gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J := by
    change ∫ p : (Fin N → Bool) × (Fin N → Bool), linHam E J p.2 ^ 2 ∂(G.prod G) =
      ∫ σ : Fin N → Bool, linHam E J σ ^ 2 ∂G
    exact integral_comp_mp (g := fun σ : Fin N → Bool ↦ linHam E J σ ^ 2)
      (measurePreserving_snd (μ := G) (ν := G)) Measurable.of_discrete.aestronglyMeasurable
  have h12 : ∫ p : (Fin N → Bool) × (Fin N → Bool),
      linHam E J p.1 * linHam E J p.2 ∂(G.prod G) = linGibbsEnergy E b J ^ 2 := by
    rw [integral_prod_mul (μ := G) (ν := G) (linHam E J) (linHam E J), sq]; rfl
  rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, h1, h2, h12]
  ring

/-- **Chen–Panchenko Gaussian Gibbs energy variance inequality** (Theorem 4 of Chen–Panchenko
2014 for linear Gaussian spin-glass Hamiltonians `H_J(σ) = ∑_{e ∈ E} J_e σ_e`): for every
finite hypergraph `E` and `b > 0`,
$$\mathbb{E}\langle |H_J(\sigma^1) - H_J(\sigma^2)|^2 \rangle \le
  \frac{2\sqrt{2}\, |E|^{3/2}}{b}.$$ -/
theorem chenPanchenko_gaussian_energy_var_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {b : ℝ} (hb : 0 < b) :
    ∫ J : E → ℝ,
        (∫ p : (Fin N → Bool) × (Fin N → Bool),
          (mixedSpinHamiltonian E (fun _ x ↦ x) J p.1 -
            mixedSpinHamiltonian E (fun _ x ↦ x) J p.2) ^ 2
          ∂((mixedGibbsMeasure (ENNReal.ofReal b)
              (mixedSpinHamiltonian E (fun _ x ↦ x) J)).prod
            (mixedGibbsMeasure (ENNReal.ofReal b)
              (mixedSpinHamiltonian E (fun _ x ↦ x) J))))
        ∂gaussianPi E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
  rw [gaussianPi_def]
  simp_rw [← linHam_eq_eta]
  have hgibbs_var_int : ∀ a : E,
      Integrable (fun J : E → ℝ ↦
        J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
          b * (gibbsExpect E (fun _ x ↦ x) b
              (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
            linGibbsEnergy E b J *
              gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J))) γ[E] := by
    intro a
    have hm : Measurable (fun J : E → ℝ ↦
        J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
          b * (gibbsExpect E (fun _ x ↦ x) b
              (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
            linGibbsEnergy E b J *
              gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J))) := by
      have hm_s := (continuous_gibbsExpect_lin E hb.le (fun σ ↦ isingSpinProd a.1 σ)).measurable
      have hm_Hs : Measurable (fun J : E → ℝ ↦
          gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J) := by
        simp_rw [gibbsExpect_def, integral_mixedGibbsMeasure]
        exact Finset.measurable_sum Finset.univ fun σ _ ↦
          (measurable_linGibbsWeight E hb.le σ).mul ((measurable_linHam E σ).mul measurable_const)
      exact (measurable_pi_apply a).mul
        (hm_s.add (measurable_const.mul (hm_Hs.sub ((measurable_linGibbsEnergy E hb.le).mul hm_s))))
    refine integrable_coord_pow_pi 3 hm (1 + 2 * b) (1 + 2 * b) (by positivity) (by positivity)
      fun J ↦ ?_
    have hU0 : 0 ≤ ∑ e : E, |J e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hUa : |J a| ≤ ∑ e : E, |J e| :=
      Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
    have hs1 : |gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J| ≤ 1 :=
      abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ (abs_isingSpinProd a.1 σ).le) J
    have hHs : |gibbsExpect E (fun _ x ↦ x) b
        (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J| ≤ ∑ e : E, |J e| :=
      abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ by
        rw [abs_mul, abs_isingSpinProd, mul_one]; exact abs_linHam_le E J σ) J
    have hE_bd := abs_linGibbsEnergy_le E b J
    have hinner : |gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
        b * (gibbsExpect E (fun _ x ↦ x) b
            (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
          linGibbsEnergy E b J *
            gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J)| ≤
        1 + 2 * b * ∑ e : E, |J e| := by
      have hprod : |linGibbsEnergy E b J *
          gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J| ≤ ∑ e : E, |J e| := by
        rw [abs_mul]
        exact (mul_le_mul hE_bd hs1 (abs_nonneg _) hU0).trans_eq (mul_one _)
      have hdiff : |gibbsExpect E (fun _ x ↦ x) b
            (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
          linGibbsEnergy E b J *
            gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J| ≤
          2 * ∑ e : E, |J e| := (abs_sub _ _).trans (by linarith)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hb]; nlinarith
    have hpoly := poly_le_one_add_cube hU0
    rw [abs_mul]
    calc |J a| * _ ≤ (∑ e : E, |J e|) * (1 + 2 * b * ∑ e : E, |J e|) :=
          mul_le_mul hUa hinner (abs_nonneg _) hU0
      _ = (∑ e : E, |J e|) + 2 * b * (∑ e : E, |J e|) ^ 2 := by ring
      _ ≤ (1 + (∑ e : E, |J e|) ^ 3) + 2 * b * (1 + (∑ e : E, |J e|) ^ 3) := by
          gcongr; exacts [hpoly.1, hpoly.2]
      _ = (1 + 2 * b) + (1 + 2 * b) * (∑ e : E, |J e|) ^ 3 := by ring
  have hint_E : Integrable (linGibbsEnergy E b) γ[E] := integrable_linGibbsEnergy E hb.le
  have hint_E2 : Integrable (fun J : E → ℝ ↦ linGibbsEnergy E b J ^ 2) γ[E] :=
    integrable_linGibbsEnergy_sq E hb.le
  have hibp2_a : ∀ a : E,
      ∫ J : E → ℝ, J a ^ 2 * linGibbsEnergy E b J ∂γ[E] =
        (∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]) +
          ∫ J : E → ℝ,
            J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
              b * (gibbsExpect E (fun _ x ↦ x) b
                  (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
                linGibbsEnergy E b J *
                  gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J)) ∂γ[E] := by
    intro a
    let F : (E → ℝ) → ℝ := fun J ↦ J a * linGibbsEnergy E b J
    have hdiff : ∀ J : E → ℝ, Differentiable ℝ (fun z : ℝ ↦ F (Function.update J a z)) :=
      fun J z0 ↦ by
        have hz : HasDerivAt (fun z : ℝ ↦ Function.update J a z a) 1 z0 := by
          simp_rw [Function.update_self]; exact hasDerivAt_id z0
        exact (hz.mul (hasDerivAt_linGibbsEnergy_update E hb.le a J z0)).differentiableAt
    have hderiv_eq : ∀ J : E → ℝ,
        deriv (fun z : ℝ ↦ F (Function.update J a z)) (J a) =
          linGibbsEnergy E b J +
            J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
              b * (gibbsExpect E (fun _ x ↦ x) b
                  (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
                linGibbsEnergy E b J *
                  gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J)) := fun J ↦ by
      have hz : HasDerivAt (fun z : ℝ ↦ Function.update J a z a) 1 (J a) := by
        simp_rw [Function.update_self]; exact hasDerivAt_id (J a)
      have hd : HasDerivAt (fun z : ℝ ↦ F (Function.update J a z))
          (1 * linGibbsEnergy E b (Function.update J a (J a)) +
            Function.update J a (J a) a *
              (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ)
                  (Function.update J a (J a)) +
                b * (gibbsExpect E (fun _ x ↦ x) b
                    (fun σ ↦ linHam E (Function.update J a (J a)) σ * isingSpinProd a.1 σ)
                    (Function.update J a (J a)) -
                  linGibbsEnergy E b (Function.update J a (J a)) *
                    gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ)
                      (Function.update J a (J a)))))
          (J a) := hz.mul (hasDerivAt_linGibbsEnergy_update E hb.le a J (J a))
      rw [hd.deriv, Function.update_eq_self, one_mul]
    have hint_xf : Integrable (fun J : E → ℝ ↦ J a * F J) γ[E] :=
      integrable_coord_pow_pi 3
        ((measurable_pi_apply a).mul ((measurable_pi_apply a).mul
          (measurable_linGibbsEnergy E hb.le)))
        1 1 zero_le_one zero_le_one fun J ↦ by
          have hUa : |J a| ≤ ∑ e : E, |J e| :=
            Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ a)
          dsimp only [F]; rw [abs_mul, abs_mul]
          calc |J a| * (|J a| * |linGibbsEnergy E b J|)
              ≤ (∑ e : E, |J e|) * ((∑ e : E, |J e|) * (∑ e : E, |J e|)) :=
                mul_le_mul hUa (mul_le_mul hUa (abs_linGibbsEnergy_le E b J)
                  (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            _ ≤ 1 + 1 * (∑ e : E, |J e|) ^ 3 := by
                rw [one_mul]; linarith [show (∑ e : E, |J e|) * ((∑ e : E, |J e|) *
                  (∑ e : E, |J e|)) = (∑ e : E, |J e|) ^ 3 by ring]
    have hint_df : Integrable
        (fun J : E → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update J a z)) (J a)) γ[E] := by
      simp_rw [hderiv_eq]; exact hint_E.add (hgibbs_var_int a)
    have hibp := integral_coord_mul_eq_integral_update_deriv_pi F a hdiff hint_xf hint_df
    simp_rw [hderiv_eq] at hibp
    rw [integral_add hint_E (hgibbs_var_int a)] at hibp
    simpa only [F, ← mul_assoc, ← sq] using hibp
  have hsum_j2 : (∑ a : E, ∫ J : E → ℝ, J a ^ 2 * linGibbsEnergy E b J ∂γ[E]) =
      ∫ J : E → ℝ, (∑ a : E, J a ^ 2) * linGibbsEnergy E b J ∂γ[E] := by
    have hint_j2 : ∀ a : E, Integrable (fun J : E → ℝ ↦ J a ^ 2 * linGibbsEnergy E b J) γ[E] :=
      fun a ↦ integrable_coord_pow_pi 3
        (((measurable_pi_apply a).pow_const 2).mul (measurable_linGibbsEnergy E hb.le))
        1 1 zero_le_one zero_le_one fun J ↦ by
          have hUa : |J a| ≤ ∑ e : E, |J e| :=
            Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ a)
          rw [abs_mul, abs_pow]
          calc |J a| ^ 2 * |linGibbsEnergy E b J|
              ≤ (∑ e : E, |J e|) ^ 2 * (∑ e : E, |J e|) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hUa 2) (abs_linGibbsEnergy_le E b J)
                  (abs_nonneg _) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 2)
            _ ≤ 1 + 1 * (∑ e : E, |J e|) ^ 3 := by
                rw [one_mul]; linarith [show (∑ e : E, |J e|) ^ 2 * (∑ e : E, |J e|) =
                  (∑ e : E, |J e|) ^ 3 by ring]
    rw [← integral_finsetSum Finset.univ fun a _ ↦ hint_j2 a]
    exact integral_congr_ae (ae_of_all _ fun J ↦ by simp only [Finset.sum_mul])
  have hsum_rhs :
      (∑ a : E,
        ((∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]) +
          ∫ J : E → ℝ,
            J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
              b * (gibbsExpect E (fun _ x ↦ x) b
                  (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
                linGibbsEnergy E b J *
                  gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J)) ∂γ[E])) =
      ((E.card : ℝ) + 1) * (∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]) +
        b * ∫ J : E → ℝ, (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
          linGibbsEnergy E b J ^ 2) ∂γ[E] := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, ← integral_finsetSum Finset.univ fun a _ ↦ hgibbs_var_int a]
    have hsum_pt : ∀ J : E → ℝ,
        (∑ a : E, J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
          b * (gibbsExpect E (fun _ x ↦ x) b
              (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
            linGibbsEnergy E b J *
              gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J))) =
        linGibbsEnergy E b J + b * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
          linGibbsEnergy E b J ^ 2) := fun J ↦ by
      have hHs : (∑ a : E, J a * gibbsExpect E (fun _ x ↦ x) b
          (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J) =
          gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J := by
        simp only [gibbsExpect_def, ← integral_const_mul,
          ← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
        dsimp only
        rw [sq, linHam_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      let s1 : E → ℝ := fun a ↦
        J a * gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J
      let s2 : E → ℝ := fun a ↦
        J a * gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J
      have hterm_eq : ∀ a : E,
          J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
            b * (gibbsExpect E (fun _ x ↦ x) b
                (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
              linGibbsEnergy E b J *
                gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J)) =
            s1 a + b * (s2 a - linGibbsEnergy E b J * s1 a) := fun a ↦ by
        dsimp only [s1, s2]; ring
      calc ∑ a : E, J a * (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J +
            b * (gibbsExpect E (fun _ x ↦ x) b
                (fun σ ↦ linHam E J σ * isingSpinProd a.1 σ) J -
              linGibbsEnergy E b J *
                gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd a.1 σ) J))
          = ∑ a : E, (s1 a + b * (s2 a - linGibbsEnergy E b J * s1 a)) :=
              Finset.sum_congr rfl fun a _ ↦ hterm_eq a
        _ = (∑ a : E, s1 a) + b * ((∑ a : E, s2 a) - linGibbsEnergy E b J * (∑ a : E, s1 a)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                ← Finset.mul_sum]
        _ = linGibbsEnergy E b J + b * (gibbsExpect E (fun _ x ↦ x) b
              (fun σ ↦ linHam E J σ ^ 2) J - linGibbsEnergy E b J ^ 2) := by
            have hs1_eq : (∑ a : E, s1 a) = linGibbsEnergy E b J :=
              (linGibbsEnergy_eq_sum E b J).symm
            have hs2_eq : (∑ a : E, s2 a) =
                gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J := hHs
            rw [hs1_eq, hs2_eq, sq]
    simp_rw [hsum_pt]
    have hint_var : Integrable (fun J : E → ℝ ↦
        gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
          linGibbsEnergy E b J ^ 2) γ[E] := by
      have hm_h2 : Measurable (fun J : E → ℝ ↦
          gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J) := by
        simp_rw [gibbsExpect_def, integral_mixedGibbsMeasure]
        exact Finset.measurable_sum Finset.univ fun σ _ ↦
          (measurable_linGibbsWeight E hb.le σ).mul ((measurable_linHam E σ).pow_const 2)
      refine integrable_coord_pow_pi 3
        (hm_h2.sub ((measurable_linGibbsEnergy E hb.le).pow_const 2)) 2 2
        (by norm_num) (by norm_num) fun J ↦ ?_
      have h1 : |gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J| ≤
          (∑ e : E, |J e|) ^ 2 :=
        abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_linHam_le E J σ) 2) J
      have h2 : |linGibbsEnergy E b J ^ 2| ≤ (∑ e : E, |J e|) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_linGibbsEnergy_le E b J) 2
      have hpoly := (poly_le_one_add_cube
        (Finset.sum_nonneg fun e (_ : e ∈ (Finset.univ : Finset E)) ↦ abs_nonneg (J e))).2
      exact (abs_sub _ _).trans (by linarith)
    rw [integral_add hint_E (hint_var.const_mul b), integral_const_mul]; ring
  have hibp_tot :
      ∫ J : E → ℝ, (∑ a : E, J a ^ 2) * linGibbsEnergy E b J ∂γ[E] =
        ((E.card : ℝ) + 1) * (∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]) +
          b * ∫ J : E → ℝ, (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
            linGibbsEnergy E b J ^ 2) ∂γ[E] := by
    rw [← hsum_j2, ← hsum_rhs]; exact Finset.sum_congr rfl fun a _ ↦ hibp2_a a
  have hint_prod_j2 : Integrable (fun J : E → ℝ ↦ (∑ a : E, J a ^ 2) * linGibbsEnergy E b J) γ[E] :=
    integrable_coord_pow_pi 3
      ((Finset.measurable_sum Finset.univ fun a _ ↦ (measurable_pi_apply a).pow_const 2).mul
        (measurable_linGibbsEnergy E hb.le))
      1 1 zero_le_one zero_le_one fun J ↦ by
        have hsum_sq : |∑ a : E, J a ^ 2| ≤ (∑ a : E, |J a|) ^ 2 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            show (∑ a : E, J a ^ 2) = ∑ a : E, |J a| ^ 2 from
              Finset.sum_congr rfl fun a _ ↦ (sq_abs (J a)).symm]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        rw [abs_mul]
        calc |∑ a : E, J a ^ 2| * |linGibbsEnergy E b J|
            ≤ (∑ a : E, |J a|) ^ 2 * (∑ a : E, |J a|) :=
              mul_le_mul hsum_sq (abs_linGibbsEnergy_le E b J) (abs_nonneg _)
                (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 2)
          _ ≤ 1 + 1 * (∑ a : E, |J a|) ^ 3 := by
              rw [one_mul]; linarith [show (∑ a : E, |J a|) ^ 2 * (∑ a : E, |J a|) =
                (∑ a : E, |J a|) ^ 3 by ring]
  have hint_diff_j2 : Integrable
      (fun J : E → ℝ ↦ (∑ a : E, (J a ^ 2 - 1)) * linGibbsEnergy E b J) γ[E] := by
    have heq : (fun J : E → ℝ ↦ (∑ a : E, (J a ^ 2 - 1)) * linGibbsEnergy E b J) =
        fun J ↦ (∑ a : E, J a ^ 2) * linGibbsEnergy E b J -
          (E.card : ℝ) * linGibbsEnergy E b J := by
      ext J; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one]; ring
    rw [heq]; exact hint_prod_j2.sub (hint_E.const_mul _)
  have hint_ac : ∀ a c : E, Integrable (fun J : E → ℝ ↦ (J a ^ 2 - 1) * (J c ^ 2 - 1)) γ[E] :=
    fun a c ↦ integrable_coord_pow_pi 4
      ((((measurable_pi_apply a).pow_const 2).sub measurable_const).mul
        (((measurable_pi_apply c).pow_const 2).sub measurable_const))
      4 4 (by norm_num) (by norm_num) fun J ↦ by
        have hU0 : 0 ≤ ∑ e : E, |J e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hbd : ∀ x : E, |J x ^ 2 - 1| ≤ (∑ e : E, |J e|) ^ 2 + 1 := fun x ↦ by
          have hUx : |J x| ≤ ∑ e : E, |J e| :=
            Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ x)
          have hsq : |J x ^ 2| ≤ (∑ e : E, |J e|) ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hUx 2
          exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
        have hU2 : (∑ e : E, |J e|) ^ 2 ≤ 1 + (∑ e : E, |J e|) ^ 4 := by
          rcases le_or_gt (∑ e : E, |J e|) 1 with h1 | h1
          · nlinarith [pow_nonneg hU0 4]
          · have hsq1 : 1 < (∑ e : E, |J e|) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (∑ e : E, |J e|)]
        rw [abs_mul]
        calc |J a ^ 2 - 1| * |J c ^ 2 - 1|
            ≤ ((∑ e : E, |J e|) ^ 2 + 1) * ((∑ e : E, |J e|) ^ 2 + 1) :=
              mul_le_mul (hbd a) (hbd c) (abs_nonneg _) (by positivity)
          _ = (∑ e : E, |J e|) ^ 4 + 2 * (∑ e : E, |J e|) ^ 2 + 1 := by ring
          _ ≤ 4 + 4 * (∑ e : E, |J e|) ^ 4 := by linarith [pow_nonneg hU0 4]
  have hsq_exp : (fun J : E → ℝ ↦ (∑ a : E, (J a ^ 2 - 1)) ^ 2) =
      fun J ↦ ∑ a : E, ∑ c : E, (J a ^ 2 - 1) * (J c ^ 2 - 1) :=
    funext fun J ↦ by rw [pow_two, Finset.sum_mul_sum]
  have hint_diff_sq : Integrable (fun J : E → ℝ ↦ (∑ a : E, (J a ^ 2 - 1)) ^ 2) γ[E] := by
    rw [hsq_exp]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦ hint_ac a c
  have hdiff_sq_eq : ∫ J : E → ℝ, (∑ a : E, (J a ^ 2 - 1)) ^ 2 ∂γ[E] = 2 * (E.card : ℝ) := by
    rw [hsq_exp, integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ hint_ac a c]
    have hdiag : ∀ a : E, ∫ J : E → ℝ, (J a ^ 2 - 1) * (J a ^ 2 - 1) ∂γ[E] = 2 := fun a ↦ by
      have h4 : Integrable (fun J : E → ℝ ↦ J a ^ 4) γ[E] :=
        integrable_coord_pow_pi 4 ((measurable_pi_apply a).pow_const 4) 1 1 zero_le_one zero_le_one
          fun J ↦ by
            have hUa := Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ a)
            rw [abs_pow]
            calc |J a| ^ 4 ≤ (∑ e : E, |J e|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hUa 4
              _ ≤ 1 + 1 * (∑ e : E, |J e|) ^ 4 := by linarith
      have h2 : Integrable (fun J : E → ℝ ↦ 2 * J a ^ 2) γ[E] :=
        (integrable_coord_pow_pi 3 ((measurable_pi_apply a).pow_const 2) 1 1 zero_le_one zero_le_one
          fun J ↦ by
            have hUa := Finset.single_le_sum (f := fun e : E ↦ |J e|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ a)
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hUa 2).trans (by
              simpa [one_mul] using (poly_le_one_add_cube
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2)).const_mul 2
      rw [show (fun J : E → ℝ ↦ (J a ^ 2 - 1) * (J a ^ 2 - 1)) =
          fun J ↦ (J a ^ 4 - 2 * J a ^ 2) + 1 by ext J; ring,
        integral_add (f := fun J : E → ℝ ↦ J a ^ 4 - 2 * J a ^ 2) (g := fun _ : E → ℝ ↦ (1 : ℝ))
          (h4.sub h2) (integrable_const 1),
        integral_sub (f := fun J : E → ℝ ↦ J a ^ 4) (g := fun J : E → ℝ ↦ 2 * J a ^ 2) h4 h2,
        integral_const_mul, integral_eval_pow_four_pi_gaussianReal,
        integral_eval_sq_pi_gaussianReal, integral_const, probReal_univ, one_smul]
      norm_num
    have hoff : ∀ a c : E, a ≠ c →
        ∫ J : E → ℝ, (J a ^ 2 - 1) * (J c ^ 2 - 1) ∂γ[E] = 0 := fun a c hac ↦ by
      rw [integral_eval_mul_ne_pi_gaussianReal hac (fun z ↦ z ^ 2 - 1) (fun z ↦ z ^ 2 - 1)
        ((measurable_id.pow_const 2).sub measurable_const)
        ((measurable_id.pow_const 2).sub measurable_const)]
      have hmp_u := measurePreserving_eval (fun _ : Unit ↦ (gaussianReal 0 1 : Measure ℝ)) ()
      have hsq_u : Integrable (fun x : Unit → ℝ ↦ x () ^ 2) γ[Unit] :=
        integrable_coord_pow_pi 3 ((measurable_pi_apply ()).pow_const 2)
          1 1 zero_le_one zero_le_one fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, Fintype.sum_unique, one_mul]
            exact (poly_le_one_add_cube (abs_nonneg (x ()))).2
      have hsq_g : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
        rw [← hmp_u.map_eq]
        exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
          hmp_u.aemeasurable).mpr hsq_u
      have hzero : ∫ z : ℝ, (z ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
        rw [integral_sub hsq_g (integrable_const 1), TauCeti.Probability.integral_sq_gaussianReal,
          integral_const, probReal_univ, one_smul]
        simp
      rw [hzero, mul_zero]
    have hinner : ∀ a : E,
        (∑ c : E, ∫ J : E → ℝ, (J a ^ 2 - 1) * (J c ^ 2 - 1) ∂γ[E]) = 2 := fun a ↦ by
      rw [Finset.sum_eq_single a (fun c _ hca ↦ hoff a c hca.symm)
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      exact hdiag a
    calc ∑ a : E, ∫ J : E → ℝ, ∑ c : E, (J a ^ 2 - 1) * (J c ^ 2 - 1) ∂γ[E]
        = ∑ a : E, ∑ c : E, ∫ J : E → ℝ, (J a ^ 2 - 1) * (J c ^ 2 - 1) ∂γ[E] :=
          Finset.sum_congr rfl fun a _ ↦ integral_finsetSum Finset.univ fun c _ ↦ hint_ac a c
      _ = ∑ _a : E, (2 : ℝ) := Finset.sum_congr rfl fun a _ ↦ hinner a
      _ = 2 * (E.card : ℝ) := by simp [mul_comm]
  have hcs := integral_mul_le_sqrt_mul_sqrt hint_diff_sq hint_E2 hint_diff_j2
  have hE2_le := integral_linGibbsEnergy_sq_le E hb.le
  have hrhs_le : Real.sqrt (∫ J : E → ℝ, (∑ a : E, (J a ^ 2 - 1)) ^ 2 ∂γ[E]) *
      Real.sqrt (∫ J : E → ℝ, linGibbsEnergy E b J ^ 2 ∂γ[E]) ≤
      Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hdiff_sq_eq]
    have h2 :
        Real.sqrt (2 * (E.card : ℝ)) * Real.sqrt (∫ J : E → ℝ, linGibbsEnergy E b J ^ 2 ∂γ[E]) ≤
        Real.sqrt (2 * (E.card : ℝ)) * Real.sqrt ((E.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE2_le) (Real.sqrt_nonneg _)
    refine h2.trans_eq ?_
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (Nat.cast_nonneg _)]
    by_cases hE : E.card = 0
    · simp [hE]
    · have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
      have hrpow : Real.sqrt (E.card : ℝ) * (E.card : ℝ) = (E.card : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hEpos,
          Real.rpow_one]
      rw [mul_assoc, hrpow]
  have hdiff_split : (∫ J : E → ℝ, (∑ a : E, (J a ^ 2 - 1)) * linGibbsEnergy E b J ∂γ[E]) =
      (∫ J : E → ℝ, (∑ a : E, J a ^ 2) * linGibbsEnergy E b J ∂γ[E]) -
        (E.card : ℝ) * (∫ J : E → ℝ, linGibbsEnergy E b J ∂γ[E]) := by
    have heq : (fun J : E → ℝ ↦ (∑ a : E, (J a ^ 2 - 1)) * linGibbsEnergy E b J) =
        fun J ↦ (∑ a : E, J a ^ 2) * linGibbsEnergy E b J -
          (E.card : ℝ) * linGibbsEnergy E b J := by
      ext J; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one]; ring
    rw [heq, integral_sub hint_prod_j2 (hint_E.const_mul _), integral_const_mul]
  have hvar_le : b * ∫ J : E → ℝ, (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
        linGibbsEnergy E b J ^ 2) ∂γ[E] ≤
      Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) := by
    have hnn := integral_linGibbsEnergy_nonneg E hb.le
    linarith [hdiff_split, hibp_tot, hcs, hrhs_le]
  have hvar_eq : (∫ J : E → ℝ,
      (∫ p : (Fin N → Bool) × (Fin N → Bool), (linHam E J p.1 - linHam E J p.2) ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E J)).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E J)))) ∂γ[E]) =
      2 * ∫ J : E → ℝ, (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
        linGibbsEnergy E b J ^ 2) ∂γ[E] := by
    simp_rw [gibbsEnergySqDiff_eq, integral_const_mul]
  rw [hvar_eq]
  have hdiv := (le_div_iff₀' hb).mpr hvar_le
  calc 2 * ∫ J : E → ℝ, (gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ linHam E J σ ^ 2) J -
          linGibbsEnergy E b J ^ 2) ∂γ[E]
      ≤ 2 * (Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) :=
        mul_le_mul_of_nonneg_left hdiv zero_le_two
    _ = 2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by ring

end ChenPanchenkoEnergyVariance

end Papers.arxiv_2404_09409
