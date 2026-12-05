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

public import Papers.arxiv_2404_09409.AppendixGaussianSymmVariance
public import Papers.arxiv_2404_09409.Defs
public import Papers.arxiv_2404_09409.HermiteSemigroup

import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Appendix A Proposition A.3: Gaussian Continuous Perturbation Lower Bound

This module formalizes Proposition A.3 (`\label{prop: continuous perturbation: lower bound 2}`)
of Chen, Kim, and Sen (`arXiv:2404.09409`, 2025-04-08, Appendix A, `output.tex:1553-1558,
1632-1657`) directly under standard Lean axioms, building on `AppendixGaussianSymmVariance`:

1. **Parametric differentiation & symmetric OU overlap bound**:
   `hasDerivAt_integral_symmOverlapIntegrand` and `abs_integral_symmOverlapDeriv_le`,
   differentiating `t ↦ E⟨R(σ, τ)²⟩_t` in the symmetric representation
   `(J¹(t), J²(t))` and bounding the derivative via `symmPerturb_gaussian_energy_var_le` and
   Cauchy–Schwarz.
2. **Monotonicity integration & Proposition A.3**:
   `contPerturbedOverlapSq_gaussian_ge`, `contPerturbedOverlapSq_gaussian_gt_half`, and
   `propA3_contPerturbedOverlapSq_gaussian`, proving for `ρ_p(x) = x` (`2 ≤ p ≤ Δ`), `b ≥ 0`,
   and `t ≥ 0` that
   $$\mathbb{E}\langle R(\sigma,\tau)^2 \rangle_t \ge
     \mathbb{E}\langle R(\sigma,\tau)^2 \rangle_0 - 6\sqrt{t}\sqrt{\beta}\,|E|^{3/4},$$
   and whenever `N ≥ 1`, `β ≥ 0`, and
   `0 ≤ t ≤ 12⁻² β⁻¹ |E|^{-3/2} (E⟨R(σ¹,σ²)²⟩)²`, strictly
   $$\mathbb{E}\langle R(\sigma,\tau)^2 \rangle_t >
     \frac{1}{2}\mathbb{E}\langle R(\sigma^1,\sigma^2)^2 \rangle.$$
3. **Intended-domain non-vacuity witness**:
   `exists_nontrivial_propA3_witness`, exhibiting an explicit positive-temperature hypergraph
   instance with `b > 0`, `|E| > 0`, `t > 0` satisfying all hypotheses of Proposition A.3.

## Main declarations

- `contPerturbedOverlapSq_gaussian_ge`
- `contPerturbedOverlapSq_gaussian_gt_half`
- `propA3_contPerturbedOverlapSq_gaussian`
- `exists_nontrivial_propA3_witness`

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08), Appendix A:
- `\label{prop: continuous perturbation: lower bound 2}` (`output.tex:1553-1558, 1632-1657`):
  `contPerturbedOverlapSq_gaussian_ge`, `contPerturbedOverlapSq_gaussian_gt_half`, and
  `propA3_contPerturbedOverlapSq_gaussian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

section Helpers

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

private lemma pow_le_factorial_mul_exp {k : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu k
  have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hk).mp h |>.trans_eq (mul_comm _ _)

private lemma integrable_coord_pow_pi {ι : Type*} [Fintype ι] (k : ℕ)
    {f : (ι → ℝ) → ℝ} (hm : Measurable f) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ x : ι → ℝ, |f x| ≤ A + B * (∑ e : ι, |x e|) ^ k) :
    Integrable f γ[ι] := by
  have hexp := ProbabilityTheory.integrable_exp_mul_sum_abs_pi_gaussianReal (ι := ι) 1
  have hdom : Integrable (fun x : ι → ℝ ↦
      (A + (k.factorial : ℝ) * B) * Real.exp (∑ e : ι, |x e|)) γ[ι] := by
    simpa only [one_mul] using hexp.const_mul (A + (k.factorial : ℝ) * B)
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hU : 0 ≤ ∑ e : ι, |x e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : (1 : ℝ) ≤ Real.exp (∑ e : ι, |x e|) := Real.one_le_exp hU
  have hk : (∑ e : ι, |x e|) ^ k ≤ (k.factorial : ℝ) * Real.exp (∑ e : ι, |x e|) :=
    pow_le_factorial_mul_exp (k := k) hU
  calc |f x| ≤ A + B * (∑ e : ι, |x e|) ^ k := hb x
    _ ≤ A * Real.exp (∑ e : ι, |x e|) +
          B * ((k.factorial : ℝ) * Real.exp (∑ e : ι, |x e|)) := by nlinarith
    _ = (A + (k.factorial : ℝ) * B) * Real.exp (∑ e : ι, |x e|) := by ring

private lemma poly_le_one_add_cube {u : ℝ} (hu : 0 ≤ u) :
    u ≤ 1 + u ^ 3 ∧ u ^ 2 ≤ 1 + u ^ 3 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · constructor <;> nlinarith [pow_nonneg hu 3]
  · constructor <;> nlinarith [sq_nonneg u]

private lemma integrable_sum_abs_pi {ι : Type*} [Fintype ι] :
    Integrable (fun x : ι → ℝ ↦ ∑ e : ι, |x e|) γ[ι] :=
  integrable_coord_pow_pi 3
    (Finset.measurable_sum Finset.univ fun e _ ↦
      continuous_abs.measurable.comp (measurable_pi_apply e))
    1 1 zero_le_one zero_le_one fun x ↦ by
      have hU0 : 0 ≤ ∑ e : ι, |x e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [abs_of_nonneg hU0, one_mul]
      exact (poly_le_one_add_cube hU0).1

private lemma integrable_sum_abs_sq_pi {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun x : ι → ℝ ↦ c * (∑ e : ι, |x e|) ^ 2) γ[ι] :=
  integrable_coord_pow_pi 3
    (measurable_const.mul
      ((Finset.measurable_sum Finset.univ fun e _ ↦
        continuous_abs.measurable.comp (measurable_pi_apply e)).pow_const 2))
    |c| |c| (abs_nonneg c) (abs_nonneg c) fun x ↦ by
      have hU0 : 0 ≤ ∑ e : ι, |x e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (∑ e : ι, |x e|))]
      exact mul_le_mul_of_nonneg_left (poly_le_one_add_cube hU0).2 (abs_nonneg c) |>.trans_eq
        (by ring)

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
      have hq' : 2 * C ≤ t ^ 2 * (A + ε) + t⁻¹ ^ 2 * (B + ε) := by
        have hq := hquad t ht; nlinarith [sq_nonneg t, sq_nonneg t⁻¹]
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

private lemma measure_prod_real_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] (q : α × β) :
    (μ.prod ν).real {q} = μ.real {q.1} * ν.real {q.2} := by
  rw [Measure.real_def,
    show ({q} : Set (α × β)) = {q.1} ×ˢ {q.2} from Set.singleton_prod_singleton.symm,
    Measure.prod_prod, ENNReal.toReal_mul]
  rfl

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

private lemma measurable_symmPerturb {ι : Type*} (t : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ symmPerturb t p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  simp only [symmPerturb_apply]
  exact (measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply e).comp measurable_snd))

private lemma measurePreserving_fst_snd_gamma3 {ι : Type*} [Fintype ι] :
    MeasurePreserving
      (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ (q.1, q.2.1))
      ((gaussianPi ι).prod ((gaussianPi ι).prod (gaussianPi ι))) (γ[ι].prod γ[ι]) := by
  have heq : (gaussianPi ι).prod ((gaussianPi ι).prod (gaussianPi ι)) =
      γ[ι].prod (γ[ι].prod γ[ι]) := by simp [gaussianPi_def]
  rw [heq]
  exact ⟨measurable_fst.prodMk (measurable_fst.comp measurable_snd), by
    rw [show (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ (q.1, q.2.1)) =
        Prod.map id Prod.fst from rfl,
      ← Measure.map_prod_map γ[ι] (γ[ι].prod γ[ι]) measurable_id measurable_fst,
      Measure.map_id, measurePreserving_fst.map_eq]⟩

end Helpers

section PropA3GaussianLowerBound

private noncomputable def symmOverlapIntegrand {N : ℕ} (E : Finset (Finset (Fin N)))
    (b t : ℝ) (q : (E → ℝ) × ((E → ℝ) × (E → ℝ))) : ℝ :=
  ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
    ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.1))).prod
      (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.2))))

private noncomputable def symmOverlapDeriv {N : ℕ} (E : Finset (Finset (Fin N)))
    (b t : ℝ) (q : (E → ℝ) × ((E → ℝ) × (E → ℝ))) : ℝ :=
  let G1 := mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.1))
  let G2 := mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.2))
  let c1 : ℝ := -(1 / 2) * Real.exp (-t / 2)
  let c2 : ℝ := (1 / 2) * Real.exp (-t) * (Real.sqrt (1 - Real.exp (-t)))⁻¹
  b * ∫ r : ((Fin N → Bool) × (Fin N → Bool)) × ((Fin N → Bool) × (Fin N → Bool)),
    spinOverlap r.1.1 r.1.2 ^ 2 *
      (c1 * (linHam E q.1 r.1.1 - linHam E q.1 r.2.1) +
       c2 * (linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1) +
       c1 * (linHam E q.1 r.1.2 - linHam E q.1 r.2.2) +
       c2 * (linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2))
    ∂((G1.prod G2).prod (G1.prod G2))

private lemma contPerturbedOverlapSq_eq_integral_symmOverlap {N : ℕ}
    (E : Finset (Finset (Fin N))) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) t =
      ∫ q, symmOverlapIntegrand E b t q
        ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))) := by
  let ψ : (E → ℝ) × (E → ℝ) → ℝ := fun r ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
      ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E r.1)).prod
        (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E r.2)))
  have hψ_eq : ψ = fun r ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E (fun _ x ↦ x) r.1) i j *
        twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E (fun _ x ↦ x) r.2) i j :=
    funext fun r ↦ integral_spinOverlap_sq_eq_sum_twoSpinCorr _ _ _ _
  have hψ_meas : Measurable ψ := by
    rw [hψ_eq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_twoSpinCorr E (fun _ ↦ measurable_id) (ENNReal.ofReal b) i j).comp
          measurable_fst).mul
          ((measurable_twoSpinCorr E (fun _ ↦ measurable_id) (ENNReal.ofReal b) i j).comp
            measurable_snd))
  let Φ₂ : (E → ℝ) × (E → ℝ) → (E → ℝ) × (E → ℝ) := fun p ↦ (p.1, contPerturb t p.1 p.2)
  have hΦ₂ : Measurable Φ₂ := measurable_fst.prodMk (measurable_contPerturb t)
  have hlaw : HasLaw
      (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ (symmPerturb t q.1 q.2.1, symmPerturb t q.1 q.2.2))
      ((γ[E].prod γ[E]).map Φ₂) (γ[E].prod (γ[E].prod γ[E])) :=
    hasLaw_pair_symmPerturb ht
  have hmp_comp := hlaw.integral_comp hψ_meas.aestronglyMeasurable
  rw [integral_map hΦ₂.aemeasurable hψ_meas.aestronglyMeasurable] at hmp_comp
  rw [contPerturbedOverlapSq_def, gaussianPi_def]
  exact hmp_comp.symm

private lemma measurable_symmOverlapIntegrand {N : ℕ} (E : Finset (Finset (Fin N)))
    (b t : ℝ) :
    Measurable (symmOverlapIntegrand E b t) := by
  have heq : symmOverlapIntegrand E b t = fun q ↦
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        twoSpinCorr (ENNReal.ofReal b)
          (mixedSpinHamiltonian E (fun _ x ↦ x) (symmPerturb t q.1 q.2.1)) i j *
          twoSpinCorr (ENNReal.ofReal b)
            (mixedSpinHamiltonian E (fun _ x ↦ x) (symmPerturb t q.1 q.2.2)) i j := by
    ext q; exact integral_spinOverlap_sq_eq_sum_twoSpinCorr _ _ _ _
  rw [heq]
  have hs1 : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ symmPerturb t q.1 q.2.1) :=
    (measurable_symmPerturb t).comp (measurePreserving_fst_snd_gamma3 (ι := E)).measurable
  have hs2 : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ symmPerturb t q.1 q.2.2) :=
    (measurable_symmPerturb t).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_twoSpinCorr E (fun _ ↦ measurable_id) (ENNReal.ofReal b) i j).comp hs1).mul
        ((measurable_twoSpinCorr E (fun _ ↦ measurable_id) (ENNReal.ofReal b) i j).comp hs2))

private lemma symmOverlapIntegrand_eq_div {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) (t : ℝ) (q : (E → ℝ) × ((E → ℝ) × (E → ℝ))) :
    symmOverlapIntegrand E b t q =
      (∑ p : (Fin N → Bool) × (Fin N → Bool),
        mixedBoltzmannWeight b (linHam E (symmPerturb t q.1 q.2.1)) p.1 *
          mixedBoltzmannWeight b (linHam E (symmPerturb t q.1 q.2.2)) p.2 *
          spinOverlap p.1 p.2 ^ 2) /
      (mixedPartition b (linHam E (symmPerturb t q.1 q.2.1)) *
        mixedPartition b (linHam E (symmPerturb t q.1 q.2.2))) := by
  rw [symmOverlapIntegrand, integral_fintype Integrable.of_finite]
  simp_rw [measure_prod_real_singleton, mixedGibbsMeasure_real_singleton_ofReal hb, smul_eq_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma abs_symmOverlapIntegrand_le_one {N : ℕ} (E : Finset (Finset (Fin N)))
    (b t : ℝ) (q : (E → ℝ) × ((E → ℝ) × (E → ℝ))) :
    |symmOverlapIntegrand E b t q| ≤ 1 := by
  rw [symmOverlapIntegrand, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  calc ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.1))).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.2))))
      ≤ ∫ _p : (Fin N → Bool) × (Fin N → Bool), (1 : ℝ)
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.1))).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.2)))) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
          (ae_of_all _ fun p ↦ spinOverlap_sq_le_one p.1 p.2)
    _ = 1 := by simp

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_integral_symmOverlapIntegrand {N : ℕ} (E : Finset (Finset (Fin N)))
    {b : ℝ} (hb : 0 ≤ b) :
    Continuous (fun t : ℝ ↦ ∫ q, symmOverlapIntegrand E b t q
      ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E)))) := by
  refine continuous_of_dominated
    (fun t ↦ (measurable_symmOverlapIntegrand E b t).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs]; exact abs_symmOverlapIntegrand_le_one E b t q)
    (integrable_const 1) (ae_of_all _ fun q ↦ ?_)
  simp_rw [funext fun t ↦ symmOverlapIntegrand_eq_div E hb t q]
  have hlin_cont : ∀ (J J' : E → ℝ) (σ : Fin N → Bool),
      Continuous (fun t : ℝ ↦ linHam E (symmPerturb t J J') σ) := fun J J' σ ↦ by
    simp_rw [linHam_def, symmPerturb_apply]
    refine continuous_sum_finset Finset.univ fun e _ ↦ Continuous.mul ?_ continuous_const
    exact (Continuous.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))
      continuous_const).add (Continuous.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (Real.continuous_exp.comp continuous_id.neg))) continuous_const)
  have hw_cont : ∀ (J J' : E → ℝ) (σ : Fin N → Bool),
      Continuous (fun t : ℝ ↦ mixedBoltzmannWeight b (linHam E (symmPerturb t J J')) σ) :=
    fun J J' σ ↦ Real.continuous_exp.comp (continuous_const.mul (hlin_cont J J' σ))
  have hZ_cont : ∀ (J J' : E → ℝ),
      Continuous (fun t : ℝ ↦ mixedPartition b (linHam E (symmPerturb t J J'))) := fun J J' ↦
    continuous_sum_finset Finset.univ fun σ _ ↦ hw_cont J J' σ
  refine Continuous.div ?_ ((hZ_cont q.1 q.2.1).mul (hZ_cont q.1 q.2.2)) fun t ↦
    mul_ne_zero (mixedPartition_pos _ _).ne' (mixedPartition_pos _ _).ne'
  exact continuous_sum_finset Finset.univ fun p _ ↦
    ((hw_cont q.1 q.2.1 p.1).mul (hw_cont q.1 q.2.2 p.2)).mul continuous_const

private lemma integral_cov_eq_integral_prod_sub {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (F H : α → ℝ) :
    ∫ x, F x * H x ∂μ - (∫ x, F x ∂μ) * (∫ x, H x ∂μ) =
      ∫ p : α × α, F p.1 * (H p.1 - H p.2) ∂(μ.prod μ) := by
  have heq : (fun p : α × α ↦ F p.1 * (H p.1 - H p.2)) =
      fun p ↦ F p.1 * H p.1 - F p.1 * H p.2 := by ext p; ring
  rw [heq, integral_sub (f := fun p : α × α ↦ F p.1 * H p.1)
      (g := fun p : α × α ↦ F p.1 * H p.2) Integrable.of_finite Integrable.of_finite,
    integral_comp_mp (g := fun x : α ↦ F x * H x) (measurePreserving_fst (μ := μ) (ν := μ))
      (Integrable.of_finite : Integrable (fun x : α ↦ F x * H x) μ).aestronglyMeasurable,
    integral_prod_mul (μ := μ) (ν := μ) F H]

private lemma hasDerivAt_symmOverlapIntegrand {N : ℕ} (E : Finset (Finset (Fin N))) {b : ℝ}
    (hb : 0 ≤ b) (q : (E → ℝ) × ((E → ℝ) × (E → ℝ))) {t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (fun t : ℝ ↦ symmOverlapIntegrand E b t q) (symmOverlapDeriv E b t0 q) t0 := by
  have h1_pos : 0 < 1 - Real.exp (-t0) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -t0 < 0)]
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2) * Real.exp (-t0 / 2)) t0 := by
    have h := ((hasDerivAt_neg t0).div_const 2).exp
    exact h.congr_deriv (by ring)
  have hexp2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-t)))
      ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) t0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-t0)) t0 := by
      have h := ((hasDerivAt_neg t0).exp).const_sub 1
      exact h.congr_deriv (by ring)
    exact (hinner.sqrt h1_pos.ne').congr_deriv (by ring)
  set c1 : ℝ := -(1 / 2) * Real.exp (-t0 / 2)
  set c2 : ℝ := (1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹
  have hH_deriv : ∀ (J' : E → ℝ) (σ : Fin N → Bool),
      HasDerivAt (fun t : ℝ ↦ linHam E (symmPerturb t q.1 J') σ)
        (c1 * linHam E q.1 σ + c2 * linHam E J' σ) t0 := fun J' σ ↦ by
    simp_rw [linHam_def, symmPerturb_apply]
    have hsum := HasDerivAt.fun_sum fun e (_ : e ∈ (Finset.univ : Finset E)) ↦
      ((hexp1.mul_const (q.1 e)).add (hexp2.mul_const (J' e))).mul_const (isingSpinProd e.1 σ)
    refine hsum.congr_deriv ?_
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  let w1 : ℝ → (Fin N → Bool) → ℝ :=
    fun t σ ↦ mixedBoltzmannWeight b (linHam E (symmPerturb t q.1 q.2.1)) σ
  let w2 : ℝ → (Fin N → Bool) → ℝ :=
    fun t τ ↦ mixedBoltzmannWeight b (linHam E (symmPerturb t q.1 q.2.2)) τ
  let dH1 : (Fin N → Bool) → ℝ := fun σ ↦ c1 * linHam E q.1 σ + c2 * linHam E q.2.1 σ
  let dH2 : (Fin N → Bool) → ℝ := fun τ ↦ c1 * linHam E q.1 τ + c2 * linHam E q.2.2 τ
  have hw1 : ∀ σ, HasDerivAt (fun t ↦ w1 t σ) (w1 t0 σ * (b * dH1 σ)) t0 := fun σ ↦ by
    simpa [w1, mixedBoltzmannWeight_def] using ((hH_deriv q.2.1 σ).const_mul b).exp
  have hw2 : ∀ τ, HasDerivAt (fun t ↦ w2 t τ) (w2 t0 τ * (b * dH2 τ)) t0 := fun τ ↦ by
    simpa [w2, mixedBoltzmannWeight_def] using ((hH_deriv q.2.2 τ).const_mul b).exp
  have hnum_term : ∀ p : (Fin N → Bool) × (Fin N → Bool),
      HasDerivAt (fun t ↦ w1 t p.1 * w2 t p.2 * spinOverlap p.1 p.2 ^ 2)
        ((w1 t0 p.1 * w2 t0 p.2) * (b * (dH1 p.1 + dH2 p.2)) * spinOverlap p.1 p.2 ^ 2) t0 :=
    fun p ↦ (((hw1 p.1).mul (hw2 p.2)).mul_const _).congr_deriv (by ring)
  have hnum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦ hnum_term p
  have hZ1 : HasDerivAt (fun t ↦ mixedPartition b (linHam E (symmPerturb t q.1 q.2.1)))
      (∑ σ : Fin N → Bool, w1 t0 σ * (b * dH1 σ)) t0 := by
    simp_rw [mixedPartition_def]; exact HasDerivAt.fun_sum fun σ _ ↦ hw1 σ
  have hZ2 : HasDerivAt (fun t ↦ mixedPartition b (linHam E (symmPerturb t q.1 q.2.2)))
      (∑ τ : Fin N → Bool, w2 t0 τ * (b * dH2 τ)) t0 := by
    simp_rw [mixedPartition_def]; exact HasDerivAt.fun_sum fun τ _ ↦ hw2 τ
  have hden := hZ1.mul hZ2
  have hZ1_ne : mixedPartition b (linHam E (symmPerturb t0 q.1 q.2.1)) ≠ 0 :=
    (mixedPartition_pos _ _).ne'
  have hZ2_ne : mixedPartition b (linHam E (symmPerturb t0 q.1 q.2.2)) ≠ 0 :=
    (mixedPartition_pos _ _).ne'
  have hfn : (fun t : ℝ ↦ symmOverlapIntegrand E b t q) =
      (fun t ↦
        ∑ p : (Fin N → Bool) × (Fin N → Bool), w1 t p.1 * w2 t p.2 * spinOverlap p.1 p.2 ^ 2) /
      (fun t ↦ mixedPartition b (linHam E (symmPerturb t q.1 q.2.1)) *
        mixedPartition b (linHam E (symmPerturb t q.1 q.2.2))) :=
    funext fun t ↦ symmOverlapIntegrand_eq_div E hb t q
  rw [hfn]
  refine (hnum.div hden (mul_ne_zero hZ1_ne hZ2_ne)).congr_deriv ?_
  set G1 := mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t0 q.1 q.2.1))
  set G2 := mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t0 q.1 q.2.2))
  set Z1 : ℝ := mixedPartition b (linHam E (symmPerturb t0 q.1 q.2.1))
  set Z2 : ℝ := mixedPartition b (linHam E (symmPerturb t0 q.1 q.2.2))
  have hG12_mass : ∀ σ τ, (G1.prod G2).real {(σ, τ)} = (w1 t0 σ * w2 t0 τ) / (Z1 * Z2) :=
    fun σ τ ↦ by
      rw [measure_prod_real_singleton, mixedGibbsMeasure_real_singleton_ofReal hb,
        mixedGibbsMeasure_real_singleton_ofReal hb]
      dsimp only [w1, w2, Z1, Z2]; ring
  have hG1_mass : ∀ σ, G1.real {σ} = w1 t0 σ / Z1 := fun σ ↦
    mixedGibbsMeasure_real_singleton_ofReal hb _ σ
  have hG2_mass : ∀ τ, G2.real {τ} = w2 t0 τ / Z2 := fun τ ↦
    mixedGibbsMeasure_real_singleton_ofReal hb _ τ
  have hcov : symmOverlapDeriv E b t0 q =
      b * (∫ p : (Fin N → Bool) × (Fin N → Bool),
          spinOverlap p.1 p.2 ^ 2 * (dH1 p.1 + dH2 p.2) ∂(G1.prod G2) -
        (∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2 ∂(G1.prod G2)) *
          (∫ p : (Fin N → Bool) × (Fin N → Bool), (dH1 p.1 + dH2 p.2) ∂(G1.prod G2))) := by
    rw [integral_cov_eq_integral_prod_sub (G1.prod G2)
      (fun p ↦ spinOverlap p.1 p.2 ^ 2) (fun p ↦ dH1 p.1 + dH2 p.2)]
    dsimp only [symmOverlapDeriv]
    congr 1; refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only [dH1, dH2, c1, c2]; ring
  rw [hcov]
  have hE1 : ∫ p : (Fin N → Bool) × (Fin N → Bool),
      spinOverlap p.1 p.2 ^ 2 * (dH1 p.1 + dH2 p.2) ∂(G1.prod G2) =
      (∑ p : (Fin N → Bool) × (Fin N → Bool),
        w1 t0 p.1 * w2 t0 p.2 * (dH1 p.1 + dH2 p.2) * spinOverlap p.1 p.2 ^ 2) / (Z1 * Z2) := by
    rw [integral_fintype Integrable.of_finite, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul, hG12_mass]; ring
  have hE2 : ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2 ∂(G1.prod G2) =
      (∑ p : (Fin N → Bool) × (Fin N → Bool), w1 t0 p.1 * w2 t0 p.2 * spinOverlap p.1 p.2 ^ 2) /
        (Z1 * Z2) := by
    rw [integral_fintype Integrable.of_finite, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul, hG12_mass]; ring
  have hE3 : ∫ p : (Fin N → Bool) × (Fin N → Bool), (dH1 p.1 + dH2 p.2) ∂(G1.prod G2) =
      (∑ σ : Fin N → Bool, w1 t0 σ * dH1 σ) / Z1 +
        (∑ τ : Fin N → Bool, w2 t0 τ * dH2 τ) / Z2 := by
    rw [integral_add (f := fun p : (Fin N → Bool) × (Fin N → Bool) ↦ dH1 p.1)
        (g := fun p : (Fin N → Bool) × (Fin N → Bool) ↦ dH2 p.2)
        Integrable.of_finite Integrable.of_finite,
      integral_comp_mp (measurePreserving_fst (μ := G1) (ν := G2))
        Measurable.of_discrete.aestronglyMeasurable,
      integral_comp_mp (measurePreserving_snd (μ := G1) (ν := G2))
        Measurable.of_discrete.aestronglyMeasurable,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
      Finset.sum_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
    · rw [smul_eq_mul, hG1_mass]; ring
    · rw [smul_eq_mul, hG2_mass]; ring
  rw [hE1, hE2, hE3]
  set N0 := ∑ p : (Fin N → Bool) × (Fin N → Bool),
    w1 t0 p.1 * w2 t0 p.2 * spinOverlap p.1 p.2 ^ 2
  set N1 := ∑ p : (Fin N → Bool) × (Fin N → Bool),
    w1 t0 p.1 * w2 t0 p.2 * (dH1 p.1 + dH2 p.2) * spinOverlap p.1 p.2 ^ 2
  set S1 := ∑ σ : Fin N → Bool, w1 t0 σ * dH1 σ
  set S2 := ∑ τ : Fin N → Bool, w2 t0 τ * dH2 τ
  have hnum'_eq : (∑ p : (Fin N → Bool) × (Fin N → Bool),
      w1 t0 p.1 * w2 t0 p.2 * (b * (dH1 p.1 + dH2 p.2)) * spinOverlap p.1 p.2 ^ 2) = b * N1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hS1_eq : (∑ σ : Fin N → Bool, w1 t0 σ * (b * dH1 σ)) = b * S1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hS2_eq : (∑ τ : Fin N → Bool, w2 t0 τ * (b * dH2 τ)) = b * S2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hnum'_eq, hS1_eq, hS2_eq]
  change (b * N1 * (Z1 * Z2) - N0 * (b * S1 * Z2 + Z1 * (b * S2))) / (Z1 * Z2) ^ 2 =
    b * (N1 / (Z1 * Z2) - N0 / (Z1 * Z2) * (S1 / Z1 + S2 / Z2))
  field_simp [hZ1_ne, hZ2_ne]

private lemma hasDerivAt_integral_symmOverlapIntegrand {N : ℕ}
    (E : Finset (Finset (Fin N))) {b t0 : ℝ} (hb : 0 ≤ b) (ht0 : 0 < t0) :
    Integrable (symmOverlapDeriv E b t0)
        ((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))) ∧
      HasDerivAt (fun t : ℝ ↦ ∫ q, symmOverlapIntegrand E b t q
          ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))))
        (∫ q, symmOverlapDeriv E b t0 q
          ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E)))) t0 := by
  let γ3E := (gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))
  have hs_nhds : Metric.ball t0 (t0 / 2) ∈ 𝓝 t0 := Metric.ball_mem_nhds t0 (half_pos ht0)
  have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable (symmOverlapIntegrand E b t) γ3E :=
    Eventually.of_forall fun t ↦ (measurable_symmOverlapIntegrand E b t).aestronglyMeasurable
  have hF_int : Integrable (symmOverlapIntegrand E b t0) γ3E :=
    integrable_bdd (measurable_symmOverlapIntegrand E b t0) (M := 1)
      (abs_symmOverlapIntegrand_le_one E b t0)
  have hF'_meas : AEStronglyMeasurable (symmOverlapDeriv E b t0) γ3E := by
    have hm : Measurable (symmOverlapDeriv E b t0) := by
      have heq : symmOverlapDeriv E b t0 = fun q ↦
          b * ∑ r : ((Fin N → Bool) × (Fin N → Bool)) × ((Fin N → Bool) × (Fin N → Bool)),
            (mixedGibbsMeasure (ENNReal.ofReal b)
              (linHam E (symmPerturb t0 q.1 q.2.1))).real {r.1.1} *
            (mixedGibbsMeasure (ENNReal.ofReal b)
              (linHam E (symmPerturb t0 q.1 q.2.2))).real {r.1.2} *
            ((mixedGibbsMeasure (ENNReal.ofReal b)
              (linHam E (symmPerturb t0 q.1 q.2.1))).real {r.2.1} *
            (mixedGibbsMeasure (ENNReal.ofReal b)
              (linHam E (symmPerturb t0 q.1 q.2.2))).real {r.2.2}) *
            (spinOverlap r.1.1 r.1.2 ^ 2 *
              ((-(1 / 2) * Real.exp (-t0 / 2)) * (linHam E q.1 r.1.1 - linHam E q.1 r.2.1) +
               ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) *
                 (linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1) +
               (-(1 / 2) * Real.exp (-t0 / 2)) * (linHam E q.1 r.1.2 - linHam E q.1 r.2.2) +
               ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) *
                 (linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2))) := by
        funext q
        dsimp only [symmOverlapDeriv]
        rw [integral_fintype Integrable.of_finite]
        refine congrArg (b * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
        rw [smul_eq_mul, measure_prod_real_singleton, measure_prod_real_singleton,
          measure_prod_real_singleton]
      rw [heq]
      have hs1 : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ symmPerturb t0 q.1 q.2.1) :=
        (measurable_symmPerturb t0).comp (measurePreserving_fst_snd_gamma3 (ι := E)).measurable
      have hs2 : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ symmPerturb t0 q.1 q.2.2) :=
        (measurable_symmPerturb t0).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      have hG1 : ∀ σ, Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t0 q.1 q.2.1))).real {σ}) :=
        fun σ ↦ (measurable_linGibbsWeight E hb σ).comp hs1
      have hG2 : ∀ τ, Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t0 q.1 q.2.2))).real {τ}) :=
        fun τ ↦ (measurable_linGibbsWeight E hb τ).comp hs2
      have hq1 : ∀ σ, Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ linHam E q.1 σ) :=
        fun σ ↦ (measurable_linHam E σ).comp measurable_fst
      have hq21 : ∀ σ, Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ linHam E q.2.1 σ) :=
        fun σ ↦ (measurable_linHam E σ).comp (measurable_fst.comp measurable_snd)
      have hq22 : ∀ σ, Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ linHam E q.2.2 σ) :=
        fun σ ↦ (measurable_linHam E σ).comp (measurable_snd.comp measurable_snd)
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
      have hw : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
          (mixedGibbsMeasure (ENNReal.ofReal b)
            (linHam E (symmPerturb t0 q.1 q.2.1))).real {r.1.1} *
          (mixedGibbsMeasure (ENNReal.ofReal b)
            (linHam E (symmPerturb t0 q.1 q.2.2))).real {r.1.2} *
          ((mixedGibbsMeasure (ENNReal.ofReal b)
            (linHam E (symmPerturb t0 q.1 q.2.1))).real {r.2.1} *
          (mixedGibbsMeasure (ENNReal.ofReal b)
            (linHam E (symmPerturb t0 q.1 q.2.2))).real {r.2.2})) :=
        (((hG1 r.1.1).mul (hG2 r.1.2)).mul ((hG1 r.2.1).mul (hG2 r.2.2)))
      have hd : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
          spinOverlap r.1.1 r.1.2 ^ 2 *
            ((-(1 / 2) * Real.exp (-t0 / 2)) * (linHam E q.1 r.1.1 - linHam E q.1 r.2.1) +
             ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) *
               (linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1) +
             (-(1 / 2) * Real.exp (-t0 / 2)) * (linHam E q.1 r.1.2 - linHam E q.1 r.2.2) +
             ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) *
               (linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2))) :=
        measurable_const.mul
          ((((measurable_const.mul ((hq1 r.1.1).sub (hq1 r.2.1))).add
            (measurable_const.mul ((hq21 r.1.1).sub (hq21 r.2.1)))).add
            (measurable_const.mul ((hq1 r.1.2).sub (hq1 r.2.2)))).add
            (measurable_const.mul ((hq22 r.1.2).sub (hq22 r.2.2))))
      exact hw.mul hd
    exact hm.aestronglyMeasurable
  let K : ℝ := (Real.sqrt (1 - Real.exp (-(t0 / 2))))⁻¹
  let bound : (E → ℝ) × ((E → ℝ) × (E → ℝ)) → ℝ := fun q ↦
    b * (2 * ∑ e : E, |q.1 e| + K * (∑ e : E, |q.2.1 e| + ∑ e : E, |q.2.2 e|))
  have hbound_int : Integrable bound γ3E := by
    have hmp1 := measurePreserving_fst (μ := gaussianPi E) (ν := (gaussianPi E).prod (gaussianPi E))
    have hmp21 :
        MeasurePreserving (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ q.2.1) γ3E (gaussianPi E) :=
      measurePreserving_fst.comp (measurePreserving_snd (μ := gaussianPi E)
        (ν := (gaussianPi E).prod (gaussianPi E)))
    have hmp22 :
        MeasurePreserving (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ q.2.2) γ3E (gaussianPi E) :=
      measurePreserving_snd.comp (measurePreserving_snd (μ := gaussianPi E)
        (ν := (gaussianPi E).prod (gaussianPi E)))
    have hs : Integrable (fun J : E → ℝ ↦ ∑ e : E, |J e|) (gaussianPi E) := by
      rw [gaussianPi_def]; exact integrable_sum_abs_pi
    exact (((integrable_comp_mp hmp1 hs).const_mul 2).add
      (((integrable_comp_mp hmp21 hs).add (integrable_comp_mp hmp22 hs)).const_mul K)).const_mul b
  have hbound : ∀ᵐ q ∂γ3E, ∀ t ∈ Metric.ball t0 (t0 / 2), ‖symmOverlapDeriv E b t q‖ ≤ bound q :=
    ae_of_all _ fun q t ht_ball ↦ by
      rw [Real.norm_eq_abs]
      have ht_half : t0 / 2 < t := by
        have := abs_lt.mp (Metric.mem_ball.mp ht_ball); linarith
      have ht_pos : 0 < t := lt_trans (half_pos ht0) ht_half
      have h1t0 : 0 < 1 - Real.exp (-(t0 / 2)) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith [half_pos ht0] : -(t0 / 2) < 0)]
      have h1t : 1 - Real.exp (-(t0 / 2)) ≤ 1 - Real.exp (-t) := by
        linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ -(t0 / 2))]
      have hsqrt_le : Real.sqrt (1 - Real.exp (-(t0 / 2))) ≤ Real.sqrt (1 - Real.exp (-t)) :=
        Real.sqrt_le_sqrt h1t
      have hK_ge : (Real.sqrt (1 - Real.exp (-t)))⁻¹ ≤ K :=
        inv_anti₀ (Real.sqrt_pos.mpr h1t0) hsqrt_le
      have hc1_bd : |-(1 / 2) * Real.exp (-t / 2)| ≤ 1 / 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hc2_bd : |(1 / 2) * Real.exp (-t) * (Real.sqrt (1 - Real.exp (-t)))⁻¹| ≤ 1 / 2 * K := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1 : (1 / 2 : ℝ) * Real.exp (-t) ≤ 1 / 2 := by linarith
        exact mul_le_mul h1 hK_ge (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by norm_num)
      dsimp only [symmOverlapDeriv]
      rw [abs_mul, abs_of_nonneg hb]
      refine mul_le_mul_of_nonneg_left ?_ hb
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ r : ((Fin N → Bool) × (Fin N → Bool)) × ((Fin N → Bool) × (Fin N → Bool)),
            |spinOverlap r.1.1 r.1.2 ^ 2 * _| ∂_
          ≤ ∫ _r : ((Fin N → Bool) × (Fin N → Bool)) × ((Fin N → Bool) × (Fin N → Bool)),
              (2 * ∑ e : E, |q.1 e| + K * (∑ e : E, |q.2.1 e| + ∑ e : E, |q.2.2 e|)) ∂_ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun r ↦ ?_)
            dsimp only
            rw [abs_mul]
            have hR1 : |spinOverlap r.1.1 r.1.2 ^ 2| ≤ 1 := by
              rw [abs_of_nonneg (sq_nonneg _)]; exact spinOverlap_sq_le_one _ _
            have hΔ1 : |linHam E q.1 r.1.1 - linHam E q.1 r.2.1| ≤ 2 * ∑ e : E, |q.1 e| :=
              (abs_sub _ _).trans (by
                linarith [abs_linHam_le E q.1 r.1.1, abs_linHam_le E q.1 r.2.1])
            have hΔ2 : |linHam E q.1 r.1.2 - linHam E q.1 r.2.2| ≤ 2 * ∑ e : E, |q.1 e| :=
              (abs_sub _ _).trans (by
                linarith [abs_linHam_le E q.1 r.1.2, abs_linHam_le E q.1 r.2.2])
            have hΔ3 : |linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1| ≤ 2 * ∑ e : E, |q.2.1 e| :=
              (abs_sub _ _).trans (by
                linarith [abs_linHam_le E q.2.1 r.1.1, abs_linHam_le E q.2.1 r.2.1])
            have hΔ4 : |linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2| ≤ 2 * ∑ e : E, |q.2.2 e| :=
              (abs_sub _ _).trans (by
                linarith [abs_linHam_le E q.2.2 r.1.2, abs_linHam_le E q.2.2 r.2.2])
            have ht1 : |(-(1 / 2) * Real.exp (-t / 2)) *
                (linHam E q.1 r.1.1 - linHam E q.1 r.2.1)| ≤ ∑ e : E, |q.1 e| := by
              rw [abs_mul]
              exact (mul_le_mul hc1_bd hΔ1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
            have ht3 : |(-(1 / 2) * Real.exp (-t / 2)) *
                (linHam E q.1 r.1.2 - linHam E q.1 r.2.2)| ≤ ∑ e : E, |q.1 e| := by
              rw [abs_mul]
              exact (mul_le_mul hc1_bd hΔ2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
            have ht2 : |((1 / 2) * Real.exp (-t) * (Real.sqrt (1 - Real.exp (-t)))⁻¹) *
                (linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1)| ≤ K * ∑ e : E, |q.2.1 e| := by
              rw [abs_mul]
              exact (mul_le_mul hc2_bd hΔ3 (abs_nonneg _)
                (by have : 0 ≤ K := inv_nonneg.mpr (Real.sqrt_nonneg _); positivity)).trans_eq
                (by ring)
            have ht4 : |((1 / 2) * Real.exp (-t) * (Real.sqrt (1 - Real.exp (-t)))⁻¹) *
                (linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2)| ≤ K * ∑ e : E, |q.2.2 e| := by
              rw [abs_mul]
              exact (mul_le_mul hc2_bd hΔ4 (abs_nonneg _)
                (by have : 0 ≤ K := inv_nonneg.mpr (Real.sqrt_nonneg _); positivity)).trans_eq
                (by ring)
            have hsum_bd : |(-(1 / 2) * Real.exp (-t / 2)) *
                  (linHam E q.1 r.1.1 - linHam E q.1 r.2.1) +
                ((1 / 2) * Real.exp (-t) * (Real.sqrt (1 - Real.exp (-t)))⁻¹) *
                  (linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1) +
                (-(1 / 2) * Real.exp (-t / 2)) * (linHam E q.1 r.1.2 - linHam E q.1 r.2.2) +
                ((1 / 2) * Real.exp (-t) * (Real.sqrt (1 - Real.exp (-t)))⁻¹) *
                  (linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2)| ≤
                2 * ∑ e : E, |q.1 e| + K * (∑ e : E, |q.2.1 e| + ∑ e : E, |q.2.2 e|) :=
              ((abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add
                  ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)).trans_eq (by ring)
            exact (mul_le_mul hR1 hsum_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = 2 * ∑ e : E, |q.1 e| + K * (∑ e : E, |q.2.1 e| + ∑ e : E, |q.2.2 e|) := by
            rw [integral_const, probReal_univ, one_smul]
  have hderiv : ∀ᵐ q ∂γ3E, ∀ t ∈ Metric.ball t0 (t0 / 2),
      HasDerivAt (fun u : ℝ ↦ symmOverlapIntegrand E b u q) (symmOverlapDeriv E b t q) t :=
    ae_of_all _ fun q t ht_ball ↦ by
      have ht_half : t0 / 2 < t := by
        have := abs_lt.mp (Metric.mem_ball.mp ht_ball); linarith
      exact hasDerivAt_symmOverlapIntegrand E hb q (lt_trans (half_pos ht0) ht_half)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    hbound hbound_int hderiv

private lemma integral_double_prod_fst {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (f : α → α → ℝ) :
    ∫ r : (α × α) × (α × α), f r.1.1 r.2.1 ∂((μ₁.prod μ₂).prod (μ₁.prod μ₂)) =
      ∫ p : α × α, f p.1 p.2 ∂(μ₁.prod μ₁) := by
  rw [integral_prod (f := fun r : (α × α) × (α × α) ↦ f r.1.1 r.2.1) Integrable.of_finite]
  have h1 : ∀ a : α × α,
      (∫ c : α × α, f a.1 c.1 ∂(μ₁.prod μ₂)) = ∫ y : α, f a.1 y ∂μ₁ := fun a ↦
    integral_comp_mp (g := f a.1) (measurePreserving_fst (μ := μ₁) (ν := μ₂))
      (Integrable.of_finite : Integrable (f a.1) μ₁).aestronglyMeasurable
  simp_rw [h1]
  rw [integral_comp_mp (g := fun x : α ↦ ∫ y : α, f x y ∂μ₁)
      (measurePreserving_fst (μ := μ₁) (ν := μ₂))
      (Integrable.of_finite : Integrable (fun x : α ↦ ∫ y : α, f x y ∂μ₁) μ₁).aestronglyMeasurable,
    ← integral_prod (f := fun p : α × α ↦ f p.1 p.2) Integrable.of_finite]

private lemma integral_double_prod_snd {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (f : α → α → ℝ) :
    ∫ r : (α × α) × (α × α), f r.1.2 r.2.2 ∂((μ₁.prod μ₂).prod (μ₁.prod μ₂)) =
      ∫ p : α × α, f p.1 p.2 ∂(μ₂.prod μ₂) := by
  rw [integral_prod (f := fun r : (α × α) × (α × α) ↦ f r.1.2 r.2.2) Integrable.of_finite]
  have h1 : ∀ a : α × α,
      (∫ c : α × α, f a.2 c.2 ∂(μ₁.prod μ₂)) = ∫ y : α, f a.2 y ∂μ₂ := fun a ↦
    integral_comp_mp (g := f a.2) (measurePreserving_snd (μ := μ₁) (ν := μ₂))
      (Integrable.of_finite : Integrable (f a.2) μ₂).aestronglyMeasurable
  simp_rw [h1]
  rw [integral_comp_mp (g := fun x : α ↦ ∫ y : α, f x y ∂μ₂)
      (measurePreserving_snd (μ := μ₁) (ν := μ₂))
      (Integrable.of_finite : Integrable (fun x : α ↦ ∫ y : α, f x y ∂μ₂) μ₂).aestronglyMeasurable,
    ← integral_prod (f := fun p : α × α ↦ f p.1 p.2) Integrable.of_finite]

private lemma integral_abs_energy_diff_le_sqrt {N : ℕ} (E : Finset (Finset (Fin N)))
    {G : (E → ℝ) × ((E → ℝ) × (E → ℝ)) → Measure (Fin N → Bool)}
    (hG_prob : ∀ q, IsProbabilityMeasure (G q))
    (hG_meas : ∀ σ, Measurable (fun q ↦ (G q).real {σ}))
    (W : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → E → ℝ) (hW_meas : Measurable W)
    (hW_int : Integrable (fun q ↦ (∑ e : E, |W q e|) ^ 2)
      ((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))))
    {B : ℝ} (_hB : 0 ≤ B)
    (hvar : ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E (W q) p.1 - linHam E (W q) p.2) ^ 2 ∂((G q).prod (G q)))
        ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))) ≤ B) :
    ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        |linHam E (W q) p.1 - linHam E (W q) p.2| ∂((G q).prod (G q)))
        ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))) ≤
      Real.sqrt B := by
  let γ3E := (gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))
  let V : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool),
      (linHam E (W q) p.1 - linHam E (W q) p.2) ^ 2 ∂((G q).prod (G q))
  let L1 : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool),
      |linHam E (W q) p.1 - linHam E (W q) p.2| ∂((G q).prod (G q))
  have hV_nn : ∀ q, 0 ≤ V q := fun q ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL1_nn : ∀ q, 0 ≤ L1 q := fun q ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hq_le : ∀ q, L1 q ≤ Real.sqrt (V q) := fun q ↦ by
    have _ : IsProbabilityMeasure (G q) := hG_prob q
    exact integral_abs_le_sqrt_integral_sq Integrable.of_finite Integrable.of_finite
  have hV_meas : Measurable V := by
    simp_rw [V, integral_fintype Integrable.of_finite, measure_prod_real_singleton, smul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun p _ ↦
      ((hG_meas p.1).mul (hG_meas p.2)).mul
        ((((measurable_linHam E p.1).comp hW_meas).sub
          ((measurable_linHam E p.2).comp hW_meas)).pow_const 2)
  have hL1_meas : Measurable L1 := by
    simp_rw [L1, integral_fintype Integrable.of_finite, measure_prod_real_singleton, smul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun p _ ↦
      ((hG_meas p.1).mul (hG_meas p.2)).mul
        (continuous_abs.measurable.comp
          (((measurable_linHam E p.1).comp hW_meas).sub
            ((measurable_linHam E p.2).comp hW_meas)))
  have hV_int : Integrable V γ3E := by
    refine (hW_int.const_mul 4).mono' hV_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hV_nn q)]
    have _ : IsProbabilityMeasure (G q) := hG_prob q
    calc V q ≤ ∫ _p : (Fin N → Bool) × (Fin N → Bool), 4 * (∑ e : E, |W q e|) ^ 2
          ∂((G q).prod (G q)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
            (ae_of_all _ fun p ↦ by
              dsimp only
              have hΔ : |linHam E (W q) p.1 - linHam E (W q) p.2| ≤ 2 * ∑ e : E, |W q e| :=
                (abs_sub _ _).trans (by
                  linarith [abs_linHam_le E (W q) p.1, abs_linHam_le E (W q) p.2])
              rw [← sq_abs (linHam E (W q) p.1 - linHam E (W q) p.2)]
              nlinarith [pow_le_pow_left₀ (abs_nonneg _) hΔ 2])
      _ = 4 * (∑ e : E, |W q e|) ^ 2 := by simp
  have hsqrt_int : Integrable (fun q ↦ Real.sqrt (V q)) γ3E := by
    refine ((integrable_const (1 : ℝ)).add hV_int).mono'
      (Real.continuous_sqrt.measurable.comp hV_meas).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (V q) ≤ 1 + V q
    rcases le_or_gt (V q) 1 with h1 | h1
    · exact ((Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one).trans (by linarith [hV_nn q])
    · exact (Real.sqrt_le_iff.mpr ⟨hV_nn q, by nlinarith⟩).trans (by linarith)
  have hsqrt_sq_int : Integrable (fun q ↦ Real.sqrt (V q) ^ 2) γ3E := by
    simpa only [Real.sq_sqrt (hV_nn _)] using hV_int
  have hL1_int : Integrable L1 γ3E :=
    hsqrt_int.mono' hL1_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL1_nn q)]; exact hq_le q)
  calc ∫ q, L1 q ∂γ3E
      ≤ ∫ q, Real.sqrt (V q) ∂γ3E := integral_mono hL1_int hsqrt_int hq_le
    _ = ∫ q, |Real.sqrt (V q)| ∂γ3E :=
        integral_congr_ae (ae_of_all _ fun q ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
    _ ≤ Real.sqrt (∫ q, Real.sqrt (V q) ^ 2 ∂γ3E) :=
        integral_abs_le_sqrt_integral_sq hsqrt_int hsqrt_sq_int
    _ = Real.sqrt (∫ q, V q ∂γ3E) := by
        congr 1; exact integral_congr_ae (ae_of_all _ fun q ↦ Real.sq_sqrt (hV_nn q))
    _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hvar

private lemma abs_integral_symmOverlapDeriv_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {b t0 : ℝ} (hb : 0 < b) (ht0 : 0 < t0) :
    |∫ q, symmOverlapDeriv E b t0 q ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E)))| ≤
      2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) *
        (Real.exp (-t0 / 2) + Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) := by
  let γ3E := (gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))
  let G1 := fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
    mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t0 q.1 q.2.1))
  let G2 := fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
    mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t0 q.1 q.2.2))
  let c1 : ℝ := (1 / 2) * Real.exp (-t0 / 2)
  let c2 : ℝ := (1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  let I1 : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool),
      |linHam E q.1 p.1 - linHam E q.1 p.2| ∂((G1 q).prod (G1 q))
  let I2 : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool),
      |linHam E q.2.1 p.1 - linHam E q.2.1 p.2| ∂((G1 q).prod (G1 q))
  let I3 : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool),
      |linHam E q.1 p.1 - linHam E q.1 p.2| ∂((G2 q).prod (G2 q))
  let I4 : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → ℝ := fun q ↦
    ∫ p : (Fin N → Bool) × (Fin N → Bool),
      |linHam E q.2.2 p.1 - linHam E q.2.2 p.2| ∂((G2 q).prod (G2 q))
  have hs1 : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ symmPerturb t0 q.1 q.2.1) :=
    (measurable_symmPerturb t0).comp (measurePreserving_fst_snd_gamma3 (ι := E)).measurable
  have hs2 : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ symmPerturb t0 q.1 q.2.2) :=
    (measurable_symmPerturb t0).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hG1_m : ∀ σ, Measurable (fun q ↦ (G1 q).real {σ}) :=
    fun σ ↦ (measurable_linGibbsWeight E hb.le σ).comp hs1
  have hG2_m : ∀ σ, Measurable (fun q ↦ (G2 q).real {σ}) :=
    fun σ ↦ (measurable_linGibbsWeight E hb.le σ).comp hs2
  have hW_int : ∀ W : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → E → ℝ,
      MeasurePreserving W γ3E (gaussianPi E) →
      Integrable (fun q ↦ (∑ e : E, |W q e|) ^ 2) γ3E := fun W hmp ↦ by
    have hs : Integrable (fun J : E → ℝ ↦ (∑ e : E, |J e|) ^ 2) (gaussianPi E) := by
      rw [gaussianPi_def]
      simpa only [one_mul] using integrable_sum_abs_sq_pi (ι := E) 1
    exact integrable_comp_mp hmp hs
  have hmp1 : MeasurePreserving (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ q.1) γ3E (gaussianPi E) :=
    measurePreserving_fst
  have hmp21 : MeasurePreserving (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ q.2.1)
      γ3E (gaussianPi E) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hmp22 : MeasurePreserving (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦ q.2.2)
      γ3E (gaussianPi E) :=
    measurePreserving_snd.comp measurePreserving_snd
  have hvar := symmPerturb_gaussian_energy_var_le E hb ht0.le
  simp_rw [← linHam_eq_eta] at hvar
  set B : ℝ := 2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b
  have hB : 0 ≤ B := by positivity
  have hI1 : ∫ q, I1 q ∂γ3E ≤ Real.sqrt B :=
    integral_abs_energy_diff_le_sqrt E (fun _ ↦ inferInstance) hG1_m (fun q ↦ q.1)
      measurable_fst (hW_int _ hmp1) hB hvar.1
  have hI2 : ∫ q, I2 q ∂γ3E ≤ Real.sqrt B :=
    integral_abs_energy_diff_le_sqrt E (fun _ ↦ inferInstance) hG1_m (fun q ↦ q.2.1)
      (measurable_fst.comp measurable_snd) (hW_int _ hmp21) hB hvar.2.1
  have hI3 : ∫ q, I3 q ∂γ3E ≤ Real.sqrt B :=
    integral_abs_energy_diff_le_sqrt E (fun _ ↦ inferInstance) hG2_m (fun q ↦ q.1)
      measurable_fst (hW_int _ hmp1) hB hvar.2.2.1
  have hI4 : ∫ q, I4 q ∂γ3E ≤ Real.sqrt B :=
    integral_abs_energy_diff_le_sqrt E (fun _ ↦ inferInstance) hG2_m (fun q ↦ q.2.2)
      (measurable_snd.comp measurable_snd) (hW_int _ hmp22) hB hvar.2.2.2
  have hI_int : ∀ (G : (E → ℝ) × ((E → ℝ) × (E → ℝ)) → Measure (Fin N → Bool)),
      (∀ q, IsProbabilityMeasure (G q)) →
      (∀ σ, Measurable (fun q ↦ (G q).real {σ})) →
      ∀ W : ((E → ℝ) × ((E → ℝ) × (E → ℝ))) → E → ℝ, Measurable W →
      MeasurePreserving W γ3E (gaussianPi E) →
      Integrable (fun q ↦ ∫ p : (Fin N → Bool) × (Fin N → Bool),
        |linHam E (W q) p.1 - linHam E (W q) p.2| ∂((G q).prod (G q))) γ3E :=
    fun G hGp hGm W hWm hmp ↦ by
      have hm : Measurable (fun q ↦ ∫ p : (Fin N → Bool) × (Fin N → Bool),
          |linHam E (W q) p.1 - linHam E (W q) p.2| ∂((G q).prod (G q))) := by
        have heq : (fun q ↦ ∫ p : (Fin N → Bool) × (Fin N → Bool),
              |linHam E (W q) p.1 - linHam E (W q) p.2| ∂((G q).prod (G q))) =
            fun q ↦ ∑ p : (Fin N → Bool) × (Fin N → Bool),
              (G q).real {p.1} * (G q).real {p.2} *
                |linHam E (W q) p.1 - linHam E (W q) p.2| := by
          funext q
          have _ : IsProbabilityMeasure (G q) := hGp q
          rw [integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [measure_prod_real_singleton, smul_eq_mul]
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun p _ ↦ ((hGm p.1).mul (hGm p.2)).mul
          (continuous_abs.measurable.comp
            (((measurable_linHam E p.1).comp hWm).sub ((measurable_linHam E p.2).comp hWm)))
      have hdom : Integrable (fun q ↦ 2 * ∑ e : E, |W q e|) γ3E := by
        have hs : Integrable (fun J : E → ℝ ↦ ∑ e : E, |J e|) (gaussianPi E) := by
          rw [gaussianPi_def]; exact integrable_sum_abs_pi
        exact (integrable_comp_mp hmp hs).const_mul 2
      exact hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        have _ : IsProbabilityMeasure (G q) := hGp q
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        calc ∫ p : (Fin N → Bool) × (Fin N → Bool),
              |linHam E (W q) p.1 - linHam E (W q) p.2| ∂((G q).prod (G q))
            ≤ ∫ _p : (Fin N → Bool) × (Fin N → Bool), 2 * ∑ e : E, |W q e| ∂((G q).prod (G q)) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun p ↦ (abs_sub _ _).trans (by
                  linarith [abs_linHam_le E (W q) p.1, abs_linHam_le E (W q) p.2]))
          _ = 2 * ∑ e : E, |W q e| := by rw [integral_const, probReal_univ, one_smul])
  have hInt1 : Integrable I1 γ3E := hI_int G1 (fun _ ↦ inferInstance) hG1_m _ measurable_fst hmp1
  have hInt2 : Integrable I2 γ3E :=
    hI_int G1 (fun _ ↦ inferInstance) hG1_m _ (measurable_fst.comp measurable_snd) hmp21
  have hInt3 : Integrable I3 γ3E := hI_int G2 (fun _ ↦ inferInstance) hG2_m _ measurable_fst hmp1
  have hInt4 : Integrable I4 γ3E :=
    hI_int G2 (fun _ ↦ inferInstance) hG2_m _ (measurable_snd.comp measurable_snd) hmp22
  have hpt : ∀ q : (E → ℝ) × ((E → ℝ) × (E → ℝ)),
      |symmOverlapDeriv E b t0 q| ≤ b * (c1 * I1 q + c2 * I2 q + c1 * I3 q + c2 * I4 q) := by
    intro q
    dsimp only [symmOverlapDeriv]
    rw [abs_mul, abs_of_nonneg hb.le]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    refine (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (g := fun r : ((Fin N → Bool) × (Fin N → Bool)) × ((Fin N → Bool) × (Fin N → Bool)) ↦
          c1 * |linHam E q.1 r.1.1 - linHam E q.1 r.2.1| +
            c2 * |linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1| +
            c1 * |linHam E q.1 r.1.2 - linHam E q.1 r.2.2| +
            c2 * |linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2|)
        Integrable.of_finite (ae_of_all _ fun r ↦ ?_)).trans_eq ?_)
    · dsimp only
      rw [abs_mul]
      have hR1 : |spinOverlap r.1.1 r.1.2 ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]; exact spinOverlap_sq_le_one _ _
      have hsum_bd : |(-(1 / 2) * Real.exp (-t0 / 2)) *
            (linHam E q.1 r.1.1 - linHam E q.1 r.2.1) +
          ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) *
            (linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1) +
          (-(1 / 2) * Real.exp (-t0 / 2)) * (linHam E q.1 r.1.2 - linHam E q.1 r.2.2) +
          ((1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) *
            (linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2)| ≤
          c1 * |linHam E q.1 r.1.1 - linHam E q.1 r.2.1| +
            c2 * |linHam E q.2.1 r.1.1 - linHam E q.2.1 r.2.1| +
            c1 * |linHam E q.1 r.1.2 - linHam E q.1 r.2.2| +
            c2 * |linHam E q.2.2 r.1.2 - linHam E q.2.2 r.2.2| := by
        have hc1_abs : |-(1 / 2) * Real.exp (-t0 / 2)| = c1 := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
        have hc2_abs : |(1 / 2) * Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹| = c2 := by
          rw [abs_of_nonneg hc2_nn]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, hc1_abs]) (by rw [abs_mul, hc2_abs])))
          (by rw [abs_mul, hc1_abs]))) (by rw [abs_mul, hc2_abs]))
      exact (mul_le_mul hR1 hsum_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_double_prod_fst (G1 q) (G2 q) (fun a c ↦ |linHam E q.1 a - linHam E q.1 c|),
        integral_double_prod_fst (G1 q) (G2 q) (fun a c ↦ |linHam E q.2.1 a - linHam E q.2.1 c|),
        integral_double_prod_snd (G1 q) (G2 q) (fun a c ↦ |linHam E q.1 a - linHam E q.1 c|),
        integral_double_prod_snd (G1 q) (G2 q) (fun a c ↦ |linHam E q.2.2 a - linHam E q.2.2 c|)]
  have hint_deriv := (hasDerivAt_integral_symmOverlapIntegrand E hb.le ht0).1
  have hcomb_int : Integrable (fun q ↦ b * (c1 * I1 q + c2 * I2 q + c1 * I3 q + c2 * I4 q)) γ3E :=
    ((((hInt1.const_mul c1).add (hInt2.const_mul c2)).add (hInt3.const_mul c1)).add
      (hInt4.const_mul c2)).const_mul b
  have hsqrt_B : Real.sqrt B = 2 ^ (3 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt b := by
    have h2 : 2 * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one]
    have h2' : Real.sqrt ((2 : ℝ) ^ (3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hE' : Real.sqrt ((E.card : ℝ) ^ (3 / 2 : ℝ)) = (E.card : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    dsimp only [B]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), h2, h2', hE']
  have hsum_int : ∫ q, b * (c1 * I1 q + c2 * I2 q + c1 * I3 q + c2 * I4 q) ∂γ3E =
      b * (c1 * ∫ q, I1 q ∂γ3E + c2 * ∫ q, I2 q ∂γ3E +
        c1 * ∫ q, I3 q ∂γ3E + c2 * ∫ q, I4 q ∂γ3E) := by
    have h12 : Integrable (fun q ↦ c1 * I1 q + c2 * I2 q) γ3E :=
      (hInt1.const_mul c1).add (hInt2.const_mul c2)
    have h123 : Integrable (fun q ↦ c1 * I1 q + c2 * I2 q + c1 * I3 q) γ3E :=
      h12.add (hInt3.const_mul c1)
    rw [integral_const_mul, integral_add h123 (hInt4.const_mul c2),
      integral_add h12 (hInt3.const_mul c1), integral_add (hInt1.const_mul c1) (hInt2.const_mul c2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hb_sqrt : b * Real.sqrt B = 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    rw [hsqrt_B]
    calc b * (2 ^ (3 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt b)
        = (b / Real.sqrt b) * (2 ^ (3 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = Real.sqrt b * (2 ^ (3 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ)) := by
          congr 1; rw [div_eq_iff hsb_pos.ne', Real.mul_self_sqrt hb.le]
      _ = 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hc_sum : 2 * c1 + 2 * c2 =
      Real.exp (-t0 / 2) + Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹ := by
    dsimp only [c1, c2]; ring
  calc |∫ q, symmOverlapDeriv E b t0 q ∂γ3E|
      ≤ ∫ q, |symmOverlapDeriv E b t0 q| ∂γ3E := abs_integral_le_integral_abs
    _ ≤ ∫ q, b * (c1 * I1 q + c2 * I2 q + c1 * I3 q + c2 * I4 q) ∂γ3E :=
        integral_mono hint_deriv.abs hcomb_int hpt
    _ = b * (c1 * ∫ q, I1 q ∂γ3E + c2 * ∫ q, I2 q ∂γ3E +
          c1 * ∫ q, I3 q ∂γ3E + c2 * ∫ q, I4 q ∂γ3E) := hsum_int
    _ ≤ b * (c1 * Real.sqrt B + c2 * Real.sqrt B + c1 * Real.sqrt B + c2 * Real.sqrt B) := by
        gcongr
    _ = (b * Real.sqrt B) * (2 * c1 + 2 * c2) := by ring
    _ = 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) *
          (Real.exp (-t0 / 2) + Real.exp (-t0) * (Real.sqrt (1 - Real.exp (-t0)))⁻¹) := by
        rw [hb_sqrt, hc_sum]

private lemma integral_symmOverlapIntegrand_sub_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    let γ3E := (gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))
    (∫ q, symmOverlapIntegrand E b 0 q ∂γ3E) - (∫ q, symmOverlapIntegrand E b t q ∂γ3E) ≤
      2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) *
        (2 * (1 - Real.exp (-t / 2)) + 2 * Real.sqrt (1 - Real.exp (-t))) := by
  intro γ3E
  let f : ℝ → ℝ := fun u ↦ ∫ q, symmOverlapIntegrand E b u q ∂γ3E
  let A : ℝ → ℝ := fun u ↦ -2 * Real.exp (-u / 2) + 2 * Real.sqrt (1 - Real.exp (-u))
  let C : ℝ := 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ)
  let g : ℝ → ℝ := fun u ↦ f u + C * A u
  have hf_cont : Continuous f := continuous_integral_symmOverlapIntegrand E hb.le
  have hA_cont : Continuous A :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (Real.continuous_exp.comp continuous_id.neg))))
  have hg_cont : Continuous g := hf_cont.add (continuous_const.mul hA_cont)
  have hge_eps : ∀ ε : ℝ, 0 < ε → ε < t → g ε ≤ g t := fun ε hε hεt ↦ by
    have hg_deriv : ∀ u ∈ Set.Ioo ε t, HasDerivAt g
        ((∫ q, symmOverlapDeriv E b u q ∂γ3E) + C * (Real.exp (-u / 2) +
          Real.exp (-u) * (Real.sqrt (1 - Real.exp (-u)))⁻¹)) u := fun u hu ↦ by
      have hu_pos : 0 < u := lt_trans hε hu.1
      have h1_pos : 0 < 1 - Real.exp (-u) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -u < 0)]
      have hf_d : HasDerivAt f (∫ q, symmOverlapDeriv E b u q ∂γ3E) u :=
        (hasDerivAt_integral_symmOverlapIntegrand E hb.le hu_pos).2
      have hA1 : HasDerivAt (fun x : ℝ ↦ -2 * Real.exp (-x / 2)) (Real.exp (-u / 2)) u :=
        ((((hasDerivAt_neg u).div_const 2).exp).const_mul (-2)).congr_deriv (by ring)
      have hA2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt (1 - Real.exp (-x)))
          (Real.exp (-u) * (Real.sqrt (1 - Real.exp (-u)))⁻¹) u :=
        ((((((hasDerivAt_neg u).exp).const_sub 1).congr_deriv (by ring)).sqrt
          h1_pos.ne').const_mul 2).congr_deriv (by ring)
      exact hf_d.add ((hA1.add hA2).const_mul C)
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc ε t)) := by
      rw [interior_Icc]
      exact fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt
    have hg_nonneg : ∀ u ∈ interior (Set.Icc ε t), 0 ≤ deriv g u := by
      rw [interior_Icc]
      intro u hu
      have hu_pos : 0 < u := lt_trans hε hu.1
      rw [(hg_deriv u hu).deriv]
      have hbd := (abs_le.mp (abs_integral_symmOverlapDeriv_le E hb hu_pos)).1
      linarith
    exact monotoneOn_of_deriv_nonneg (convex_Icc ε t) hg_cont.continuousOn hg_diff hg_nonneg
      (Set.left_mem_Icc.mpr hεt.le) (Set.right_mem_Icc.mpr hεt.le) hεt.le
  have hge_seq : ∀ n : ℕ, g (t / ((n : ℝ) + 2)) ≤ g t := fun n ↦ by
    have hden1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε : 0 < t / ((n : ℝ) + 2) := div_pos ht (by linarith)
    have hεt : t / ((n : ℝ) + 2) < t := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    exact hge_eps _ hε hεt
  have htend0 : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hg0 : g 0 ≤ g t :=
    le_of_tendsto ((hg_cont.tendsto 0).comp htend0) (Eventually.of_forall hge_seq)
  have hA0 : A 0 = -2 := by simp [A]
  change f 0 + C * A 0 ≤ f t + C * A t at hg0
  rw [hA0] at hg0
  have hdiff : f 0 - f t ≤ C * (A t + 2) := by linarith
  refine hdiff.trans_eq ?_
  dsimp only [A, C]
  ring

private lemma one_sub_exp_neg_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ Real.sqrt x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : x ≤ Real.sqrt x := calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
      _ ≤ 1 * Real.sqrt x := mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_sqrt hx1).trans_eq Real.sqrt_one) (Real.sqrt_nonneg x)
      _ = Real.sqrt x := one_mul _
    linarith
  · have h1 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
    have h2 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1.le
    linarith

private lemma two_mul_one_sub_exp_add_le {t : ℝ} (ht : 0 ≤ t) :
    2 * (1 - Real.exp (-t / 2)) + 2 * Real.sqrt (1 - Real.exp (-t)) ≤
      (Real.sqrt 2 + 2) * Real.sqrt t := by
  have h1 : 1 - Real.exp (-t / 2) ≤ Real.sqrt (t / 2) := by
    rw [show -t / 2 = -(t / 2) by ring]
    exact one_sub_exp_neg_le_sqrt (by linarith)
  have h2 : 2 * Real.sqrt (t / 2) = Real.sqrt 2 * Real.sqrt t := by
    rw [Real.sqrt_div ht]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    linarith [show Real.sqrt t * 2 = Real.sqrt t * (Real.sqrt 2 * Real.sqrt 2) by rw [hs2]]
  have h3 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h4 : Real.sqrt (1 - Real.exp (-t)) ≤ Real.sqrt t := Real.sqrt_le_sqrt h3
  linarith

private lemma two_rpow_three_quarters_mul_lt_six :
    (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.sqrt 2 + 2) < 6 := by
  have h24 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hlt1 : (2 : ℝ) ^ (3 / 4 : ℝ) < 17 / 10 := by
    refine (pow_lt_pow_iff_left₀ (Real.rpow_nonneg zero_le_two _) (by norm_num)
      (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [h24]; norm_num
  have hlt2 : Real.sqrt 2 < 3 / 2 := by
    refine (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num)
      (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.rpow_nonneg zero_le_two (3 / 4 : ℝ)]

private lemma contPerturbedOverlapSq_zero_beta {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (t : ℝ) :
    contPerturbedOverlapSq E ρ (ENNReal.ofReal 0) t =
      unperturbedOverlapSq E ρ (ENNReal.ofReal 0) := by
  have hcorr : ∀ H : (Fin N → Bool) → ℝ, ∀ i j : Fin N,
      twoSpinCorr (ENNReal.ofReal 0) H i j = twoSpinCorr (ENNReal.ofReal 0) (fun _ ↦ 0) i j := by
    intro H i j
    simp only [twoSpinCorr_def, integral_mixedGibbsMeasure,
      mixedGibbsMeasure_real_singleton_ofReal le_rfl, mixedPartition_def,
      mixedBoltzmannWeight_def, zero_mul]
  rw [contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ,
    unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [hcorr]
  rw [integral_const, integral_const, probReal_univ, probReal_univ, one_smul, one_smul, ← sq]

private lemma contPerturbedOverlapSq_empty {N : ℕ} {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (t : ℝ) :
    contPerturbedOverlapSq (∅ : Finset (Finset (Fin N))) ρ β t =
      unperturbedOverlapSq (∅ : Finset (Finset (Fin N))) ρ β := by
  have hH : ∀ J : (∅ : Finset (Finset (Fin N))) → ℝ,
      mixedSpinHamiltonian (∅ : Finset (Finset (Fin N))) ρ J = fun _ ↦ 0 := by
    intro J; ext σ; simp [mixedSpinHamiltonian_def]
  rw [contPerturbedOverlapSq_eq_sum_twoSpinCorr _ hρ,
    unperturbedOverlapSq_eq_sum_twoSpinCorr _ hρ]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [hH]
  rw [integral_const, integral_const, probReal_univ, probReal_univ, one_smul, one_smul, ← sq]

private lemma unperturbedOverlapSq_ge_inv {N : ℕ} (hN : 1 ≤ N)
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p))
    (β : ℝ≥0∞) :
    (N : ℝ)⁻¹ ≤ unperturbedOverlapSq E ρ β := by
  rw [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ β]
  have hdiag : (N : ℝ) ≤ ∑ i : Fin N, ∑ j : Fin N,
      ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E := by
    calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
      _ = ∑ i : Fin N, ∫ J : E → ℝ,
            twoSpinCorr β (mixedSpinHamiltonian E ρ J) i i ^ 2 ∂gaussianPi E := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [twoSpinCorr_self]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E :=
          Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (f := fun j ↦ ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2
              ∂gaussianPi E)
            (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (N : ℝ)⁻¹ = ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) := by field_simp [hNpos.ne']
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E :=
        mul_le_mul_of_nonneg_left hdiag (by positivity)

private lemma contPerturbedOverlapSq_gaussian_sub_le_sharp {N : ℕ} (E : Finset (Finset (Fin N)))
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) 0 -
        contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) t ≤
      (2 ^ (3 / 4 : ℝ) * (Real.sqrt 2 + 2)) *
        Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by
  rw [contPerturbedOverlapSq_eq_integral_symmOverlap E b le_rfl,
    contPerturbedOverlapSq_eq_integral_symmOverlap E b ht.le]
  have h1 := integral_symmOverlapIntegrand_sub_le E hb ht
  have h2 := two_mul_one_sub_exp_add_le ht.le
  have hC : 0 ≤ 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by positivity
  calc (∫ q, symmOverlapIntegrand E b 0 q
          ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E)))) -
        (∫ q, symmOverlapIntegrand E b t q
          ∂((gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))))
      ≤ 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) *
          (2 * (1 - Real.exp (-t / 2)) + 2 * Real.sqrt (1 - Real.exp (-t))) := h1
    _ ≤ 2 ^ (3 / 4 : ℝ) * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) *
          ((Real.sqrt 2 + 2) * Real.sqrt t) := mul_le_mul_of_nonneg_left h2 hC
    _ = (2 ^ (3 / 4 : ℝ) * (Real.sqrt 2 + 2)) *
          Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by ring

/-- **Proposition A.3 (first inequality, `arXiv:2404.09409`)**: for Gaussian disorder `ρ(x) = x`,
inverse temperature `b ≥ 0`, and continuous perturbation time `t ≥ 0`,
`E⟨R(σ, τ)²⟩_t ≥ E⟨R(σ, τ)²⟩_0 - 6 √t √b |E|^{3/4}`. -/
theorem contPerturbedOverlapSq_gaussian_ge {N : ℕ} (E : Finset (Finset (Fin N)))
    {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) 0 -
        6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) ≤
      contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) t := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [contPerturbedOverlapSq_zero_beta E (ρ := fun _ x ↦ x) (fun _ ↦ measurable_id) t,
      contPerturbedOverlapSq_zero_beta E (ρ := fun _ x ↦ x) (fun _ ↦ measurable_id) 0,
      Real.sqrt_zero]
    ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hsharp := contPerturbedOverlapSq_gaussian_sub_le_sharp E hb_pos ht_pos
      have hc : (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.sqrt 2 + 2) ≤ 6 :=
        two_rpow_three_quarters_mul_lt_six.le
      have hfac : (2 ^ (3 / 4 : ℝ) * (Real.sqrt 2 + 2)) *
            Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) ≤
          6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by
        gcongr
      linarith

/-- **Proposition A.3 (second inequality, `arXiv:2404.09409`)**: for Gaussian disorder `ρ(x) = x`,
`N ≥ 1`, `b ≥ 0`, and `0 ≤ t ≤ 12⁻² b⁻¹ |E|^{-3/2} (E⟨R(σ¹, σ²)²⟩)²`, strictly
`2⁻¹ E⟨R(σ¹, σ²)²⟩ < E⟨R(σ, τ)²⟩_t`. -/
theorem contPerturbedOverlapSq_gaussian_gt_half {N : ℕ} (hN : 1 ≤ N)
    (E : Finset (Finset (Fin N))) {b t : ℝ} (hb : 0 ≤ b) (ht0 : 0 ≤ t)
    (ht_le : t ≤ (12 : ℝ)⁻¹ ^ 2 * b⁻¹ * (E.card : ℝ) ^ (-3 / 2 : ℝ) *
      unperturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) ^ 2) :
    (2 : ℝ)⁻¹ * unperturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) <
      contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) t := by
  set R0 : ℝ := unperturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b)
  have hR0_pos : 0 < R0 := lt_of_lt_of_le
    (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (unperturbedOverlapSq_ge_inv hN E (fun _ ↦ measurable_id) (ENNReal.ofReal b))
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [contPerturbedOverlapSq_zero_beta E (ρ := fun _ x ↦ x) (fun _ ↦ measurable_id) t]
    change (2 : ℝ)⁻¹ * R0 < R0; linarith
  · by_cases hE0 : E.card = 0
    · have hE_emp : E = ∅ := Finset.card_eq_zero.mp hE0
      have heq : contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) t = R0 := by
        dsimp only [R0]; rw [hE_emp]
        exact contPerturbedOverlapSq_empty (ρ := fun _ x ↦ x) (fun _ ↦ measurable_id) _ _
      rw [heq]; linarith
    · have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE0)
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · rw [contPerturbedOverlapSq_zero E (ρ := fun _ x ↦ x) (fun _ ↦ measurable_id)]
        change (2 : ℝ)⁻¹ * R0 < R0; linarith
      · have hrhs_sq : (12 : ℝ)⁻¹ ^ 2 * b⁻¹ * (E.card : ℝ) ^ (-3 / 2 : ℝ) * R0 ^ 2 =
            ((12 : ℝ)⁻¹ * (Real.sqrt b)⁻¹ * (E.card : ℝ) ^ (-3 / 4 : ℝ) * R0) ^ 2 := by
          have hb_inv : b⁻¹ = (Real.sqrt b)⁻¹ ^ 2 := by
            rw [inv_pow, Real.sq_sqrt hb]
          have hE_rpow : (E.card : ℝ) ^ (-3 / 2 : ℝ) = ((E.card : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hE_pos.le]; congr 1; norm_num
          rw [hb_inv, hE_rpow]; ring
        have hsqrt_t : Real.sqrt t ≤
            (12 : ℝ)⁻¹ * (Real.sqrt b)⁻¹ * (E.card : ℝ) ^ (-3 / 4 : ℝ) * R0 := by
          rw [hrhs_sq] at ht_le
          exact (Real.sqrt_le_sqrt ht_le).trans_eq (Real.sqrt_sq (by positivity))
        have hmul_pos : 0 < Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by positivity
        have hstrict : (2 ^ (3 / 4 : ℝ) * (Real.sqrt 2 + 2)) *
              Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) <
            6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by
          have h1 := mul_lt_mul_of_pos_right two_rpow_three_quarters_mul_lt_six hmul_pos
          linarith
        have hsix_le : 6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) ≤
            (2 : ℝ)⁻¹ * R0 := by
          have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
          have hE_cancel : (E.card : ℝ) ^ (-3 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) = 1 := by
            rw [← Real.rpow_add hE_pos, show (-3 / 4 : ℝ) + (3 / 4 : ℝ) = 0 by norm_num,
              Real.rpow_zero]
          calc 6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ)
              ≤ 6 * ((12 : ℝ)⁻¹ * (Real.sqrt b)⁻¹ * (E.card : ℝ) ^ (-3 / 4 : ℝ) * R0) *
                  Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) := by gcongr
            _ = (6 * (12 : ℝ)⁻¹) * ((Real.sqrt b)⁻¹ * Real.sqrt b) *
                  ((E.card : ℝ) ^ (-3 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ)) * R0 := by ring
            _ = (2 : ℝ)⁻¹ * R0 := by
                rw [inv_mul_cancel₀ hsb, hE_cancel]; ring
        have hsharp := contPerturbedOverlapSq_gaussian_sub_le_sharp E hb_pos ht_pos
        rw [contPerturbedOverlapSq_zero E (ρ := fun _ x ↦ x) (fun _ ↦ measurable_id)] at hsharp
        change R0 - contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) t ≤ _ at hsharp
        linarith

private lemma mixedSpinHamiltonian_eq_lin {N Δ : ℕ} (E : Finset (Finset (Fin N)))
    (hE : ∀ e ∈ E, 2 ≤ e.card ∧ e.card ≤ Δ)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p ∈ Finset.Icc 2 Δ, ∀ x, ρ p x = x) (J : E → ℝ) :
    mixedSpinHamiltonian E ρ J = mixedSpinHamiltonian E (fun _ x ↦ x) J := by
  ext σ; simp only [mixedSpinHamiltonian_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he := hE e.1 e.2
  rw [hρ e.1.card (Finset.mem_Icc.mpr he) (J e)]

/-- **Proposition A.3 (`\label{prop: continuous perturbation: lower bound 2}`,
`arXiv:2404.09409`)**:
for any hypergraph `E` with hyperedge cardinalities in `[2, Δ]` (`N ≥ 1`), linear Gaussian couplings
`ρ_p(x) = x` for all `2 ≤ p ≤ Δ`, and inverse temperature `b ≥ 0`:
1. `E⟨R(σ, τ)²⟩_t ≥ E⟨R(σ, τ)²⟩_0 - 6 √t √b |E|^{3/4}` for all `t ≥ 0`;
2. `E⟨R(σ, τ)²⟩_t > 2⁻¹ E⟨R(σ¹, σ²)²⟩` whenever
   `0 ≤ t ≤ 12⁻² b⁻¹ |E|^{-3/2} (E⟨R(σ¹, σ²)²⟩)²`. -/
theorem propA3_contPerturbedOverlapSq_gaussian {N Δ : ℕ} (hN : 1 ≤ N)
    (E : Finset (Finset (Fin N))) (hE : ∀ e ∈ E, 2 ≤ e.card ∧ e.card ≤ Δ)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p ∈ Finset.Icc 2 Δ, ∀ x, ρ p x = x)
    {b : ℝ} (hb : 0 ≤ b) :
    (∀ {t : ℝ}, 0 ≤ t →
      contPerturbedOverlapSq E ρ (ENNReal.ofReal b) 0 -
          6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) ≤
        contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      t ≤ (12 : ℝ)⁻¹ ^ 2 * b⁻¹ * (E.card : ℝ) ^ (-3 / 2 : ℝ) *
        unperturbedOverlapSq E ρ (ENNReal.ofReal b) ^ 2 →
      (2 : ℝ)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) <
        contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t) := by
  have hcont : ∀ u : ℝ,
      contPerturbedOverlapSq E ρ (ENNReal.ofReal b) u =
        contPerturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) u := fun u ↦ by
    simp_rw [contPerturbedOverlapSq_def, mixedSpinHamiltonian_eq_lin E hE hρ]
  have hunp :
      unperturbedOverlapSq E ρ (ENNReal.ofReal b) =
        unperturbedOverlapSq E (fun _ x ↦ x) (ENNReal.ofReal b) := by
    simp_rw [unperturbedOverlapSq_def, mixedSpinHamiltonian_eq_lin E hE hρ]
  refine ⟨fun {t} ht ↦ ?_, fun {t} ht0 ht_le ↦ ?_⟩
  · rw [hcont 0, hcont t]
    exact contPerturbedOverlapSq_gaussian_ge E hb ht
  · rw [hunp, hcont t]
    rw [hunp] at ht_le
    exact contPerturbedOverlapSq_gaussian_gt_half hN E hb ht0 ht_le

/-- **Intended-domain non-vacuity witness for Proposition A.3**: on the 2-spin edge
`E = {{0, 1}}` with `Δ = 2`, `ρ _ x := x`, `b = 1 > 0`, and positive threshold time
`t = 12⁻² b⁻¹ |E|^{-3/2} (E⟨R(σ¹, σ²)²⟩)² > 0`, all hypotheses of
`propA3_contPerturbedOverlapSq_gaussian` hold jointly and yield both lower bounds. -/
theorem exists_nontrivial_propA3_witness :
    ∃ (N Δ : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (b t : ℝ),
      1 ≤ N ∧ (∀ e ∈ E, 2 ≤ e.card ∧ e.card ≤ Δ) ∧
      (∀ p ∈ Finset.Icc 2 Δ, ∀ x, ρ p x = x) ∧
      0 < b ∧ 0 < E.card ∧ 0 < t ∧
      t ≤ (12 : ℝ)⁻¹ ^ 2 * b⁻¹ * (E.card : ℝ) ^ (-3 / 2 : ℝ) *
        unperturbedOverlapSq E ρ (ENNReal.ofReal b) ^ 2 ∧
      (contPerturbedOverlapSq E ρ (ENNReal.ofReal b) 0 -
          6 * Real.sqrt t * Real.sqrt b * (E.card : ℝ) ^ (3 / 4 : ℝ) ≤
        contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t) ∧
      ((2 : ℝ)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) <
        contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t) := by
  let E : Finset (Finset (Fin 2)) := {Finset.univ}
  let ρ : ℕ → ℝ → ℝ := fun _ x ↦ x
  let b : ℝ := 1
  let R0 : ℝ := unperturbedOverlapSq E ρ (ENNReal.ofReal b)
  let t : ℝ := (12 : ℝ)⁻¹ ^ 2 * b⁻¹ * (E.card : ℝ) ^ (-3 / 2 : ℝ) * R0 ^ 2
  have hN : 1 ≤ (2 : ℕ) := by norm_num
  have hE : ∀ e ∈ E, 2 ≤ e.card ∧ e.card ≤ 2 := fun e he ↦ by
    rcases Finset.mem_singleton.mp he with rfl
    simp
  have hρ : ∀ p ∈ Finset.Icc 2 2, ∀ x, ρ p x = x := fun _ _ _ ↦ rfl
  have hE_pos : 0 < E.card := by simp [E]
  have hR0_pos : 0 < R0 := lt_of_lt_of_le (by norm_num)
    (unperturbedOverlapSq_ge_inv hN E (fun _ ↦ measurable_id) (ENNReal.ofReal b))
  have ht_pos : 0 < t := by
    have hE_one : (E.card : ℝ) = 1 := by simp [E]
    dsimp only [t]; rw [hE_one, Real.one_rpow]; positivity
  have hprop := propA3_contPerturbedOverlapSq_gaussian hN E hE hρ zero_le_one
  have hbound : t ≤ (12 : ℝ)⁻¹ ^ 2 * b⁻¹ * (E.card : ℝ) ^ (-3 / 2 : ℝ) *
      unperturbedOverlapSq E ρ (ENNReal.ofReal b) ^ 2 := le_rfl
  exact ⟨2, 2, E, ρ, b, t, hN, hE, hρ, zero_lt_one, hE_pos, ht_pos, hbound,
    hprop.1 ht_pos.le, hprop.2 ht_pos.le hbound⟩

end PropA3GaussianLowerBound

end Papers.arxiv_2404_09409
