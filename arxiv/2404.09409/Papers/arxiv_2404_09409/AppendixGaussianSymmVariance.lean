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

public import Papers.arxiv_2404_09409.AppendixGaussianEnergy
public import Papers.arxiv_2404_09409.Defs
public import Papers.arxiv_2404_09409.HermiteSemigroup

import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Symmetric Ornstein–Uhlenbeck Gaussian Gibbs Energy Variance Bounds

This module extends `AppendixGaussianEnergy` to the symmetric Ornstein–Uhlenbeck disorder
interpolation `(J¹(t), J²(t))` used in the proof of Proposition A.3
(`\label{prop: continuous perturbation: lower bound 2}`) of Chen, Kim, and Sen
(`arXiv:2404.09409`, 2025-04-08, Appendix A, `output.tex:1632-1643`):

- `symmPerturb_gaussian_energy_var_le`: decomposes `(J, J₁)` via orthogonal rotation into
  `(J¹(t), Y(t))` and combines `chenPanchenko_gaussian_energy_var_le` with
  `indep_gaussian_energy_var_le` to bound
  `E⟨|H_W(σ¹) - H_W(σ²)|²⟩_{G_{Jⁱ(t)}} ≤ 2√2 |E|^{3/2} / b` for `W ∈ {J, J₁, J₂}`.

## Main declarations

- `symmPerturb_gaussian_energy_var_le`

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08), Appendix A:
- Orthogonal rotation energy variance bounds in the proof of
  `\label{prop: continuous perturbation: lower bound 2}` (`output.tex:1632-1643`):
  `symmPerturb_gaussian_energy_var_le`.

## Formalization notes

None.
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

private lemma integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (e : ι) :
    ∫ x : ι → ℝ, x e ∂γ[ι] = 0 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) e
  exact (integral_comp_mp (g := id) hmp measurable_id.aestronglyMeasurable).trans
    (by simp [integral_id_gaussianReal])

private lemma integral_eval_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (e : ι) :
    ∫ x : ι → ℝ, x e ^ 2 ∂γ[ι] = 1 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) e
  have h := integral_comp_mp (g := fun z : ℝ ↦ z ^ 2) hmp
    (measurable_id.pow_const 2).aestronglyMeasurable
  change (∫ x : ι → ℝ, x e ^ 2 ∂γ[ι]) = ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 at h
  rw [h, TauCeti.Probability.integral_sq_gaussianReal]; simp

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

private lemma linHam_linear_comb {N : ℕ} (E : Finset (Finset (Fin N))) (c₁ c₂ : ℝ)
    (J₁ J₂ : E → ℝ) (σ : Fin N → Bool) :
    linHam E (fun e ↦ c₁ * J₁ e + c₂ * J₂ e) σ =
      c₁ * linHam E J₁ σ + c₂ * linHam E J₂ σ := by
  simp only [linHam_def, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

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

end Helpers

section SymmPerturbVariance

private def symmOrth {ι : Type*} (t : ℝ) (J J₁ : ι → ℝ) (e : ι) : ℝ :=
  Real.sqrt (1 - Real.exp (-t)) * J e - Real.exp (-t / 2) * J₁ e

private lemma symmOrth_apply {ι : Type*} (t : ℝ) (J J₁ : ι → ℝ) (e : ι) :
    symmOrth t J J₁ e = Real.sqrt (1 - Real.exp (-t)) * J e - Real.exp (-t / 2) * J₁ e := rfl

private lemma measurable_symmPerturb {ι : Type*} (t : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ symmPerturb t p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  simp only [symmPerturb_apply]
  exact (measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply e).comp measurable_snd))

private lemma measurable_symmOrth {ι : Type*} (t : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ symmOrth t p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  simp only [symmOrth_apply]
  exact (measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).sub
    (measurable_const.mul ((measurable_pi_apply e).comp measurable_snd))

private lemma symmPerturb_inv_fst {ι : Type*} {t : ℝ} (ht : 0 ≤ t) (J J₁ : ι → ℝ) (e : ι) :
    J e = Real.exp (-t / 2) * symmPerturb t J J₁ e +
      Real.sqrt (1 - Real.exp (-t)) * symmOrth t J J₁ e := by
  have h1 : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  have hexp : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : Real.sqrt (1 - Real.exp (-t)) ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt h1
  simp only [symmPerturb_apply, symmOrth_apply]
  linear_combination -(J e) * hexp - (J e) * hsq

private lemma symmPerturb_inv_snd {ι : Type*} {t : ℝ} (ht : 0 ≤ t) (J J₁ : ι → ℝ) (e : ι) :
    J₁ e = Real.sqrt (1 - Real.exp (-t)) * symmPerturb t J J₁ e -
      Real.exp (-t / 2) * symmOrth t J J₁ e := by
  have h1 : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  have hexp : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : Real.sqrt (1 - Real.exp (-t)) ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt h1
  simp only [symmPerturb_apply, symmOrth_apply]
  linear_combination -(J₁ e) * hexp - (J₁ e) * hsq

private lemma charFunDual_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StrongDual ℝ (ι → ℝ)) :
    charFunDual γ[ι] M =
      Complex.exp (-((∑ e : ι, M (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunDual_pi]
  have hfac : ∀ e : ι,
      charFunDual (gaussianReal 0 1) (M.comp (.single ℝ (fun _ : ι ↦ ℝ) e)) =
        Complex.exp (-((M (Pi.single e 1) : ℂ) ^ 2) / 2) := fun e ↦ by
    rw [charFunDual_apply]
    have hlin : ∀ x : ℝ, (M.comp (.single ℝ (fun _ : ι ↦ ℝ) e)) x = M (Pi.single e 1) * x :=
      fun x ↦ by
        have hx : x = x • (1 : ℝ) := by simp
        conv_lhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
        rfl
    have hcexp : (fun x : ℝ ↦
          Complex.exp (↑((M.comp (.single ℝ (fun _ : ι ↦ ℝ) e)) x) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (↑(M (Pi.single e 1)) * ↑x * Complex.I) := by
      ext x; rw [hlin]; push_cast; ring_nf
    rw [hcexp, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    rw [← neg_div]
  simp_rw [hfac, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  push_cast; rfl

private lemma measurePreserving_symmPerturb_symmOrth {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : 0 ≤ t) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) ↦ (symmPerturb t p.1 p.2, symmOrth t p.1 p.2))
      (γ[ι].prod γ[ι]) (γ[ι].prod γ[ι]) := by
  classical
  let Φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) :=
    fun p ↦ (symmPerturb t p.1 p.2, symmOrth t p.1 p.2)
  have hΦ : Measurable Φ := (measurable_symmPerturb t).prodMk (measurable_symmOrth t)
  refine ⟨hΦ, Measure.ext_of_charFunDual ?_⟩
  ext L
  rw [charFunDual_apply, integral_map hΦ.aemeasurable (by fun_prop), charFunDual_apply]
  let L₁ : StrongDual ℝ (ι → ℝ) := L.comp (.inl ℝ (ι → ℝ) (ι → ℝ))
  let L₂ : StrongDual ℝ (ι → ℝ) := L.comp (.inr ℝ (ι → ℝ) (ι → ℝ))
  set α : ℝ := Real.exp (-t / 2)
  set β : ℝ := Real.sqrt (1 - Real.exp (-t))
  have hL_split : ∀ u v : ι → ℝ, L (u, v) = L₁ u + L₂ v := fun u v ↦ by
    have huv : ((u, v) : (ι → ℝ) × (ι → ℝ)) =
        ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ) u +
          ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ) v := by ext <;> simp
    rw [huv, map_add]; rfl
  have hLΦ : ∀ p : (ι → ℝ) × (ι → ℝ),
      L (Φ p) = (α • L₁ + β • L₂) p.1 + (β • L₁ - α • L₂) p.2 := fun p ↦ by
    dsimp only [Φ]
    have hs1 : symmPerturb t p.1 p.2 = α • p.1 + β • p.2 := by ext e; simp [symmPerturb_apply, α, β]
    have hs2 : symmOrth t p.1 p.2 = β • p.1 - α • p.2 := by
      ext e; simp [symmOrth_apply, α, β, sub_eq_add_neg]
    rw [hL_split, hs1, hs2, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hlhs : (fun p : (ι → ℝ) × (ι → ℝ) ↦ Complex.exp (↑(L (Φ p)) * Complex.I)) =
      fun p ↦ Complex.exp (↑((α • L₁ + β • L₂) p.1) * Complex.I) *
        Complex.exp (↑((β • L₁ - α • L₂) p.2) * Complex.I) := by
    ext p; rw [hLΦ, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrhs : (fun p : (ι → ℝ) × (ι → ℝ) ↦ Complex.exp (↑(L p) * Complex.I)) =
      fun p ↦ Complex.exp (↑(L₁ p.1) * Complex.I) * Complex.exp (↑(L₂ p.2) * Complex.I) := by
    ext p; rw [hL_split p.1 p.2, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hlhs, hrhs,
    integral_prod_mul (μ := γ[ι]) (ν := γ[ι])
      (f := fun x : ι → ℝ ↦ Complex.exp (↑((α • L₁ + β • L₂) x) * Complex.I))
      (g := fun y : ι → ℝ ↦ Complex.exp (↑((β • L₁ - α • L₂) y) * Complex.I)),
    integral_prod_mul (μ := γ[ι]) (ν := γ[ι])
      (f := fun x : ι → ℝ ↦ Complex.exp (↑(L₁ x) * Complex.I))
      (g := fun y : ι → ℝ ↦ Complex.exp (↑(L₂ y) * Complex.I))]
  simp only [← charFunDual_apply, charFunDual_pi_gaussianReal, ← Complex.exp_add]
  congr 1
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h1 : 0 ≤ 1 - Real.exp (-t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    have hexp : α ^ 2 = Real.exp (-t) := by
      dsimp only [α]; rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [β]; rw [Real.sq_sqrt h1, hexp]; ring
  have hsum_eq :
      (∑ e : ι, (α • L₁ + β • L₂) (Pi.single e 1) ^ 2) +
          ∑ e : ι, (β • L₁ - α • L₂) (Pi.single e 1) ^ 2 =
        (∑ e : ι, L₁ (Pi.single e 1) ^ 2) + ∑ e : ι, L₂ (Pi.single e 1) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    set c₁ : ℝ := L₁ (Pi.single e 1)
    set c₂ : ℝ := L₂ (Pi.single e 1)
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * hαβ
  rw [show (-((∑ e : ι, (α • L₁ + β • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 +
        -((∑ e : ι, (β • L₁ - α • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2) =
      -(((∑ e : ι, (α • L₁ + β • L₂) (Pi.single e 1) ^ 2) +
          ∑ e : ι, (β • L₁ - α • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 by push_cast; ring,
    show (-((∑ e : ι, L₁ (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 +
        -((∑ e : ι, L₂ (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2) =
      -(((∑ e : ι, L₁ (Pi.single e 1) ^ 2) +
          ∑ e : ι, L₂ (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 by push_cast; ring,
    hsum_eq]

private lemma measurable_linHam_energySqDiff_linComb {N : ℕ} (E : Finset (Finset (Fin N)))
    {b : ℝ} (hb : 0 ≤ b) (c₁ c₂ : ℝ) :
    Measurable (fun p : (E → ℝ) × (E → ℝ) ↦
      ∫ q : (Fin N → Bool) × (Fin N → Bool),
        (linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
          linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2) ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E p.1)).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E p.1)))) := by
  simp_rw [integral_fintype Integrable.of_finite, measure_prod_real_singleton, smul_eq_mul]
  refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
  have hw1 : Measurable (fun p : (E → ℝ) × (E → ℝ) ↦
      (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E p.1)).real {q.1}) :=
    (measurable_linGibbsWeight E hb q.1).comp measurable_fst
  have hw2 : Measurable (fun p : (E → ℝ) × (E → ℝ) ↦
      (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E p.1)).real {q.2}) :=
    (measurable_linGibbsWeight E hb q.2).comp measurable_fst
  have hdiff_m : Measurable (fun p : (E → ℝ) × (E → ℝ) ↦
      (linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
        linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2) ^ 2) := by
    have heq : (fun p : (E → ℝ) × (E → ℝ) ↦
        (linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
          linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2) ^ 2) =
        fun p ↦ ((c₁ * linHam E p.1 q.1 + c₂ * linHam E p.2 q.1) -
          (c₁ * linHam E p.1 q.2 + c₂ * linHam E p.2 q.2)) ^ 2 := by
      ext p; simp only [linHam_linear_comb]
    rw [heq]
    exact (((measurable_const.mul ((measurable_linHam E q.1).comp measurable_fst)).add
      (measurable_const.mul ((measurable_linHam E q.1).comp measurable_snd))).sub
      ((measurable_const.mul ((measurable_linHam E q.2).comp measurable_fst)).add
      (measurable_const.mul ((measurable_linHam E q.2).comp measurable_snd)))).pow_const 2
  exact (hw1.mul hw2).mul hdiff_m

private lemma card_le_sqrt_two_mul_rpow {N : ℕ} (E : Finset (Finset (Fin N))) :
    (E.card : ℝ) ≤ Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hE : E.card = 0
  · simp [hE]
  · have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    have hE1 : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hE
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrtE : (1 : ℝ) ≤ Real.sqrt (E.card : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hE1
    have hrpow : (E.card : ℝ) ^ (3 / 2 : ℝ) = (E.card : ℝ) * Real.sqrt (E.card : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hEpos,
        Real.rpow_one]
    rw [hrpow]
    calc (E.card : ℝ) = 1 * ((E.card : ℝ) * 1) := by ring
      _ ≤ Real.sqrt 2 * ((E.card : ℝ) * Real.sqrt (E.card : ℝ)) :=
          mul_le_mul hsqrt2 (mul_le_mul_of_nonneg_left hsqrtE hEpos.le)
            (by positivity) (by positivity)

private lemma integral_energy_sq_diff_linComb {N : ℕ} (E : Finset (Finset (Fin N)))
    {b : ℝ} (hb : 0 < b) (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    ∫ p : (E → ℝ) × (E → ℝ),
        (∫ q : (Fin N → Bool) × (Fin N → Bool),
          (linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
            linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2) ^ 2
          ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E p.1)).prod
            (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E p.1))))
        ∂(γ[E].prod γ[E]) ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
  let G (U : E → ℝ) : Measure (Fin N → Bool) := mixedGibbsMeasure (ENNReal.ofReal b) (linHam E U)
  let Δ (W : E → ℝ) (q : (Fin N → Bool) × (Fin N → Bool)) : ℝ := linHam E W q.1 - linHam E W q.2
  have hinner_m : ∀ (U : E → ℝ) (q : (Fin N → Bool) × (Fin N → Bool)),
      Measurable (fun V : E → ℝ ↦ (c₁ * Δ U q + c₂ * Δ V q) ^ 2) := fun U q ↦ by
    have hV : Measurable (fun V : E → ℝ ↦ Δ V q) :=
      (measurable_linHam E q.1).sub (measurable_linHam E q.2)
    exact (measurable_const.add (measurable_const.mul hV)).pow_const 2
  have hinner_int : ∀ (U : E → ℝ) (q : (Fin N → Bool) × (Fin N → Bool)),
      Integrable (fun V : E → ℝ ↦ (c₁ * Δ U q + c₂ * Δ V q) ^ 2) γ[E] := fun U q ↦
    integrable_coord_pow_pi 3 (hinner_m U q)
      (2 * (c₁ * Δ U q) ^ 2 + 8 * c₂ ^ 2) (8 * c₂ ^ 2) (by positivity) (by positivity)
      fun V ↦ by
        have hU0 : 0 ≤ ∑ e : E, |V e| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hΔV : |Δ V q| ≤ 2 * ∑ e : E, |V e| := (abs_sub _ _).trans (by
          linarith [abs_linHam_le E V q.1, abs_linHam_le E V q.2])
        have hbd : |c₁ * Δ U q + c₂ * Δ V q| ≤ |c₁ * Δ U q| + 2 * |c₂| * ∑ e : E, |V e| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul c₂]
          have hmul : |c₂| * |Δ V q| ≤ 2 * |c₂| * ∑ e : E, |V e| :=
            (mul_le_mul_of_nonneg_left hΔV (abs_nonneg c₂)).trans_eq (by ring)
          exact add_le_add le_rfl hmul
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hsq : (|c₁ * Δ U q| + 2 * |c₂| * ∑ e : E, |V e|) ^ 2 ≤
            2 * (c₁ * Δ U q) ^ 2 + 8 * c₂ ^ 2 * (∑ e : E, |V e|) ^ 2 := by
          have h1 : 0 ≤ (|c₁ * Δ U q| - 2 * |c₂| * ∑ e : E, |V e|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (c₁ * Δ U q), sq_abs c₂]
        have hpoly := (poly_le_one_add_cube hU0).2
        calc |c₁ * Δ U q + c₂ * Δ V q| ^ 2
            ≤ (|c₁ * Δ U q| + 2 * |c₂| * ∑ e : E, |V e|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hbd 2
          _ ≤ 2 * (c₁ * Δ U q) ^ 2 + 8 * c₂ ^ 2 * (1 + (∑ e : E, |V e|) ^ 3) := by
              nlinarith [sq_nonneg c₂]
          _ = (2 * (c₁ * Δ U q) ^ 2 + 8 * c₂ ^ 2) + (8 * c₂ ^ 2) * (∑ e : E, |V e|) ^ 3 := by ring
  have hint_prod : Integrable (fun p : (E → ℝ) × (E → ℝ) ↦
      ∫ q : (Fin N → Bool) × (Fin N → Bool),
        (linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
          linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2) ^ 2 ∂((G p.1).prod (G p.1)))
      (γ[E].prod γ[E]) := by
    have hm := measurable_linHam_energySqDiff_linComb E hb.le c₁ c₂
    have hdom_u : Integrable (fun U : E → ℝ ↦ 8 * c₁ ^ 2 * (∑ e : E, |U e|) ^ 2) γ[E] :=
      integrable_sum_abs_sq_pi (8 * c₁ ^ 2)
    have hdom_v : Integrable (fun V : E → ℝ ↦ 8 * c₂ ^ 2 * (∑ e : E, |V e|) ^ 2) γ[E] :=
      integrable_sum_abs_sq_pi (8 * c₂ ^ 2)
    have hdom : Integrable (fun p : (E → ℝ) × (E → ℝ) ↦
        8 * c₁ ^ 2 * (∑ e : E, |p.1 e|) ^ 2 + 8 * c₂ ^ 2 * (∑ e : E, |p.2 e|) ^ 2)
        (γ[E].prod γ[E]) :=
      (integrable_comp_mp (g := fun U : E → ℝ ↦ 8 * c₁ ^ 2 * (∑ e : E, |U e|) ^ 2)
        (measurePreserving_fst (μ := γ[E]) (ν := γ[E])) hdom_u).add
        (integrable_comp_mp (g := fun V : E → ℝ ↦ 8 * c₂ ^ 2 * (∑ e : E, |V e|) ^ 2)
          (measurePreserving_snd (μ := γ[E]) (ν := γ[E])) hdom_v)
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    calc ∫ q : (Fin N → Bool) × (Fin N → Bool),
          (linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
            linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2) ^ 2 ∂((G p.1).prod (G p.1))
        ≤ ∫ _q : (Fin N → Bool) × (Fin N → Bool),
            (8 * c₁ ^ 2 * (∑ e : E, |p.1 e|) ^ 2 + 8 * c₂ ^ 2 * (∑ e : E, |p.2 e|) ^ 2)
            ∂((G p.1).prod (G p.1)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun q ↦ ?_)
          dsimp only
          have hlin : linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.1 -
              linHam E (fun e ↦ c₁ * p.1 e + c₂ * p.2 e) q.2 = c₁ * Δ p.1 q + c₂ * Δ p.2 q := by
            dsimp only [Δ]; rw [linHam_linear_comb, linHam_linear_comb]; ring
          rw [hlin]
          have hΔ1 : |Δ p.1 q| ≤ 2 * ∑ e : E, |p.1 e| := (abs_sub _ _).trans (by
            linarith [abs_linHam_le E p.1 q.1, abs_linHam_le E p.1 q.2])
          have hΔ2 : |Δ p.2 q| ≤ 2 * ∑ e : E, |p.2 e| := (abs_sub _ _).trans (by
            linarith [abs_linHam_le E p.2 q.1, abs_linHam_le E p.2 q.2])
          have hsq1 : (c₁ * Δ p.1 q) ^ 2 ≤ 4 * c₁ ^ 2 * (∑ e : E, |p.1 e|) ^ 2 := by
            rw [mul_pow, ← sq_abs (Δ p.1 q)]
            nlinarith [pow_le_pow_left₀ (abs_nonneg _) hΔ1 2, sq_nonneg c₁]
          have hsq2 : (c₂ * Δ p.2 q) ^ 2 ≤ 4 * c₂ ^ 2 * (∑ e : E, |p.2 e|) ^ 2 := by
            rw [mul_pow, ← sq_abs (Δ p.2 q)]
            nlinarith [pow_le_pow_left₀ (abs_nonneg _) hΔ2 2, sq_nonneg c₂]
          have h2ab : (c₁ * Δ p.1 q + c₂ * Δ p.2 q) ^ 2 ≤
              2 * (c₁ * Δ p.1 q) ^ 2 + 2 * (c₂ * Δ p.2 q) ^ 2 := by
            nlinarith [sq_nonneg (c₁ * Δ p.1 q - c₂ * Δ p.2 q)]
          linarith
      _ = 8 * c₁ ^ 2 * (∑ e : E, |p.1 e|) ^ 2 + 8 * c₂ ^ 2 * (∑ e : E, |p.2 e|) ^ 2 := by
          rw [integral_const, probReal_univ, one_smul]
  have hinner_v : ∀ (U : E → ℝ) (q : (Fin N → Bool) × (Fin N → Bool)),
      (∫ V : E → ℝ, (c₁ * Δ U q + c₂ * Δ V q) ^ 2 ∂γ[E]) =
        c₁ ^ 2 * Δ U q ^ 2 +
          c₂ ^ 2 * ∑ e : E, (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2 := by
    intro U q
    let d : E → ℝ := fun e ↦ isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2
    have hΔV_eq : ∀ V : E → ℝ, Δ V q = ∑ e : E, V e * d e := fun V ↦ by
      dsimp only [Δ, d, linHam_def]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    have hint_V : ∀ e : E, Integrable (fun V : E → ℝ ↦ V e * d e) γ[E] := fun e ↦
      integrable_coord_pow_pi 3 ((measurable_pi_apply e).mul measurable_const)
        2 2 (by norm_num) (by norm_num) fun V ↦ by
          have hV0 : 0 ≤ ∑ a : E, |V a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg (V a)
          have hde : |d e| ≤ 2 := (abs_sub _ _).trans (by
            rw [abs_isingSpinProd, abs_isingSpinProd]; norm_num)
          have hUe := Finset.single_le_sum (f := fun a : E ↦ |V a|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ e)
          rw [abs_mul]
          calc |V e| * |d e| ≤ (∑ a : E, |V a|) * 2 :=
                mul_le_mul hUe hde (abs_nonneg _) hV0
            _ ≤ 2 + 2 * (∑ a : E, |V a|) ^ 3 := by
                linarith [(poly_le_one_add_cube hV0).1]
    have hint_VV : ∀ a c : E, Integrable (fun V : E → ℝ ↦ (V a * d a) * (V c * d c)) γ[E] :=
      fun a c ↦ integrable_coord_pow_pi 3
        (((measurable_pi_apply a).mul measurable_const).mul
          ((measurable_pi_apply c).mul measurable_const))
        4 4 (by norm_num) (by norm_num) fun V ↦ by
          have hd : ∀ x : E, |d x| ≤ 2 := fun x ↦ (abs_sub _ _).trans (by
            rw [abs_isingSpinProd, abs_isingSpinProd]; norm_num)
          have hU0 : 0 ≤ ∑ e : E, |V e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg (V e)
          have hUa := Finset.single_le_sum (f := fun e : E ↦ |V e|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ a)
          have hUc := Finset.single_le_sum (f := fun e : E ↦ |V e|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ c)
          rw [abs_mul, abs_mul, abs_mul]
          calc (|V a| * |d a|) * (|V c| * |d c|)
              ≤ ((∑ e : E, |V e|) * 2) * ((∑ e : E, |V e|) * 2) :=
                mul_le_mul (mul_le_mul hUa (hd a) (abs_nonneg _) hU0)
                  (mul_le_mul hUc (hd c) (abs_nonneg _) hU0) (by positivity) (by positivity)
            _ = 4 * (∑ e : E, |V e|) ^ 2 := by ring
            _ ≤ 4 + 4 * (∑ e : E, |V e|) ^ 3 := by linarith [(poly_le_one_add_cube hU0).2]
    have hint_lin : Integrable (fun V : E → ℝ ↦ 2 * c₁ * c₂ * Δ U q * Δ V q) γ[E] := by
      have heq : (fun V : E → ℝ ↦ 2 * c₁ * c₂ * Δ U q * Δ V q) =
          fun V ↦ (2 * c₁ * c₂ * Δ U q) * ∑ e : E, V e * d e := by
        ext V; rw [hΔV_eq V]
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun e _ ↦ hint_V e).const_mul (2 * c₁ * c₂ * Δ U q)
    have hint_sq : Integrable (fun V : E → ℝ ↦ c₂ ^ 2 * Δ V q ^ 2) γ[E] := by
      have heq : (fun V : E → ℝ ↦ c₂ ^ 2 * Δ V q ^ 2) =
          fun V ↦ c₂ ^ 2 * ∑ a : E, ∑ c : E, (V a * d a) * (V c * d c) := by
        ext V; rw [hΔV_eq V, pow_two (∑ e : E, V e * d e), Finset.sum_mul_sum]
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ hint_VV a c).const_mul (c₂ ^ 2)
    have hexp : (fun V : E → ℝ ↦ (c₁ * Δ U q + c₂ * Δ V q) ^ 2) =
        fun V ↦ (c₁ ^ 2 * Δ U q ^ 2 + 2 * c₁ * c₂ * Δ U q * Δ V q) + c₂ ^ 2 * Δ V q ^ 2 := by
      ext V; ring
    have hcross : ∫ V : E → ℝ, 2 * c₁ * c₂ * Δ U q * Δ V q ∂γ[E] = 0 := by
      have heq : (fun V : E → ℝ ↦ 2 * c₁ * c₂ * Δ U q * Δ V q) =
          fun V ↦ (2 * c₁ * c₂ * Δ U q) * ∑ e : E, V e * d e := by
        ext V; rw [hΔV_eq V]
      rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hint_V e]
      simp_rw [integral_mul_const, integral_eval_pi_gaussianReal, zero_mul, Finset.sum_const_zero,
        mul_zero]
    have hquad_v : ∫ V : E → ℝ, Δ V q ^ 2 ∂γ[E] = ∑ e : E, d e ^ 2 := by
      rw [show (fun V : E → ℝ ↦ Δ V q ^ 2) = fun V ↦ ∑ a : E, ∑ c : E, (V a * d a) * (V c * d c)
        from funext fun V ↦ by rw [hΔV_eq, pow_two, Finset.sum_mul_sum]]
      rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ hint_VV a c]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun c _ ↦ hint_VV a c,
        Finset.sum_eq_single a (fun c _ hca ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      · have heq : (fun V : E → ℝ ↦ (V a * d a) * (V a * d a)) =
            fun V ↦ V a ^ 2 * d a ^ 2 := by ext V; ring
        rw [heq, integral_mul_const, integral_eval_sq_pi_gaussianReal, one_mul]
      · have heq : (fun V : E → ℝ ↦ (V a * d a) * (V c * d c)) =
            fun V ↦ (d a * d c) * ((fun z : ℝ ↦ z) (V a) * (fun z : ℝ ↦ z) (V c)) := by
          ext V; ring
        rw [heq, integral_const_mul, integral_eval_mul_ne_pi_gaussianReal hca.symm (fun z ↦ z)
          (fun z ↦ z) measurable_id measurable_id, integral_id_gaussianReal, mul_zero, mul_zero]
    rw [hexp,
      integral_add (f := fun V : E → ℝ ↦ c₁ ^ 2 * Δ U q ^ 2 + 2 * c₁ * c₂ * Δ U q * Δ V q)
        (g := fun V : E → ℝ ↦ c₂ ^ 2 * Δ V q ^ 2)
        ((integrable_const (c₁ ^ 2 * Δ U q ^ 2)).add hint_lin) hint_sq,
      integral_add (f := fun _ : E → ℝ ↦ c₁ ^ 2 * Δ U q ^ 2)
        (g := fun V : E → ℝ ↦ 2 * c₁ * c₂ * Δ U q * Δ V q)
        (integrable_const (c₁ ^ 2 * Δ U q ^ 2)) hint_lin,
      integral_const, probReal_univ, one_smul, hcross,
      integral_const_mul (μ := γ[E]) (c₂ ^ 2) (fun V ↦ Δ V q ^ 2), hquad_v]
    ring
  have hswap_u : ∀ U : E → ℝ,
      (∫ V : E → ℝ, ∫ q : (Fin N → Bool) × (Fin N → Bool),
          (linHam E (fun e ↦ c₁ * U e + c₂ * V e) q.1 -
            linHam E (fun e ↦ c₁ * U e + c₂ * V e) q.2) ^ 2 ∂((G U).prod (G U)) ∂γ[E]) =
        c₁ ^ 2 * (∫ q : (Fin N → Bool) × (Fin N → Bool), Δ U q ^ 2 ∂((G U).prod (G U))) +
          c₂ ^ 2 * (2 * ∑ e : E,
            (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2)) := by
    intro U
    have hrew : ∀ V : E → ℝ,
        (∫ q : (Fin N → Bool) × (Fin N → Bool),
          (linHam E (fun e ↦ c₁ * U e + c₂ * V e) q.1 -
            linHam E (fun e ↦ c₁ * U e + c₂ * V e) q.2) ^ 2 ∂((G U).prod (G U))) =
          ∑ q : (Fin N → Bool) × (Fin N → Bool),
            ((G U).prod (G U)).real {q} * (c₁ * Δ U q + c₂ * Δ V q) ^ 2 := fun V ↦ by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hlin : linHam E (fun e ↦ c₁ * U e + c₂ * V e) q.1 -
          linHam E (fun e ↦ c₁ * U e + c₂ * V e) q.2 = c₁ * Δ U q + c₂ * Δ V q := by
        dsimp only [Δ]; rw [linHam_linear_comb, linHam_linear_comb]; ring
      rw [hlin, smul_eq_mul]
    simp_rw [hrew]
    rw [integral_finsetSum Finset.univ fun q _ ↦ (hinner_int U q).const_mul _]
    simp_rw [integral_const_mul, hinner_v]
    have hpart1 : (∑ q : (Fin N → Bool) × (Fin N → Bool),
        ((G U).prod (G U)).real {q} * (c₁ ^ 2 * Δ U q ^ 2)) =
        c₁ ^ 2 * (∫ q : (Fin N → Bool) × (Fin N → Bool), Δ U q ^ 2 ∂((G U).prod (G U))) := by
      rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by simp only [smul_eq_mul]; ring
    have hpart2 : (∑ q : (Fin N → Bool) × (Fin N → Bool),
        ((G U).prod (G U)).real {q} *
          (c₂ ^ 2 * ∑ e : E, (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2)) =
        c₂ ^ 2 * (2 * ∑ e : E,
          (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2)) := by
      have hsum_e : (∑ e : E, ∫ q : (Fin N → Bool) × (Fin N → Bool),
          (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2 ∂((G U).prod (G U))) =
          2 * ∑ e : E, (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hexp : (fun q : (Fin N → Bool) × (Fin N → Bool) ↦
            (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2) =
            fun q ↦ 2 - 2 * (isingSpinProd e.1 q.1 * isingSpinProd e.1 q.2) := by
          ext q
          have hs1 : isingSpinProd e.1 q.1 ^ 2 = 1 := isingSpinProd_sq e.1 q.1
          have hs2 : isingSpinProd e.1 q.2 ^ 2 = 1 := isingSpinProd_sq e.1 q.2
          linear_combination hs1 + hs2
        rw [hexp,
          integral_sub (f := fun _ ↦ (2 : ℝ))
            (g := fun q : (Fin N → Bool) × (Fin N → Bool) ↦
              2 * (isingSpinProd e.1 q.1 * isingSpinProd e.1 q.2))
            (integrable_const 2) Integrable.of_finite,
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_prod_mul (μ := G U) (ν := G U) (fun σ ↦ isingSpinProd e.1 σ)
            (fun τ ↦ isingSpinProd e.1 τ), ← sq]
        change 2 - 2 * gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2 = _
        ring
      calc (∑ q : (Fin N → Bool) × (Fin N → Bool),
            ((G U).prod (G U)).real {q} *
              (c₂ ^ 2 * ∑ e : E, (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2))
          = ∑ q : (Fin N → Bool) × (Fin N → Bool),
              ∑ e : E, c₂ ^ 2 * (((G U).prod (G U)).real {q} *
                (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ by ring
        _ = ∑ e : E, ∑ q : (Fin N → Bool) × (Fin N → Bool),
              c₂ ^ 2 * (((G U).prod (G U)).real {q} *
                (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2) := Finset.sum_comm
        _ = c₂ ^ 2 * ∑ e : E, ∫ q : (Fin N → Bool) × (Fin N → Bool),
              (isingSpinProd e.1 q.1 - isingSpinProd e.1 q.2) ^ 2 ∂((G U).prod (G U)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by simp only [smul_eq_mul]
        _ = c₂ ^ 2 * (2 * ∑ e : E,
              (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2)) := by
            rw [hsum_e]
    simp_rw [mul_add, Finset.sum_add_distrib, hpart1, hpart2]
  rw [integral_prod _ hint_prod]
  simp_rw [hswap_u]
  have hint_t1 : Integrable (fun U : E → ℝ ↦
      c₁ ^ 2 * ∫ q : (Fin N → Bool) × (Fin N → Bool), Δ U q ^ 2 ∂((G U).prod (G U))) γ[E] := by
    have hm1 : Measurable (fun U : E → ℝ ↦
        ∫ q : (Fin N → Bool) × (Fin N → Bool), Δ U q ^ 2 ∂((G U).prod (G U))) := by
      simp_rw [integral_fintype Integrable.of_finite, measure_prod_real_singleton, G, smul_eq_mul]
      exact Finset.measurable_sum Finset.univ fun q _ ↦
        ((measurable_linGibbsWeight E hb.le q.1).mul (measurable_linGibbsWeight E hb.le q.2)).mul
          (((measurable_linHam E q.1).sub (measurable_linHam E q.2)).pow_const 2)
    exact (integrable_coord_pow_pi 3 hm1 4 4 (by norm_num) (by norm_num) fun U ↦ by
      have hU0 : 0 ≤ ∑ e : E, |U e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg (U e)
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      calc ∫ q : (Fin N → Bool) × (Fin N → Bool), Δ U q ^ 2 ∂((G U).prod (G U))
          ≤ ∫ _q : (Fin N → Bool) × (Fin N → Bool), 4 * (∑ e : E, |U e|) ^ 2 ∂((G U).prod (G U)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
              (ae_of_all _ fun q ↦ by
                dsimp only
                have hΔ : |Δ U q| ≤ 2 * ∑ e : E, |U e| := (abs_sub _ _).trans (by
                  linarith [abs_linHam_le E U q.1, abs_linHam_le E U q.2])
                rw [← sq_abs (Δ U q)]
                nlinarith [pow_le_pow_left₀ (abs_nonneg _) hΔ 2])
        _ = 4 * (∑ e : E, |U e|) ^ 2 := by simp
        _ ≤ 4 + 4 * (∑ e : E, |U e|) ^ 3 := by
            linarith [(poly_le_one_add_cube hU0).2]).const_mul _
  have hbdd_e : ∀ e : E, ∀ U : E → ℝ,
      |1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2| ≤ 1 := fun e U ↦ by
    have h1 := abs_gibbsExpect_le E (fun _ x ↦ x) b (fun σ ↦ (abs_isingSpinProd e.1 σ).le) U
    have hsq : gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (gibbsExpect E (fun _ x ↦ x) b
      (fun σ ↦ isingSpinProd e.1 σ) U)]
  have hm_e : ∀ e : E, Measurable (fun U : E → ℝ ↦
      1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2) := fun e ↦
    measurable_const.sub ((contDiff_gibbsExpect E (n := 1) (fun _ ↦ contDiff_id) hb.le
      _).continuous.measurable.pow_const 2)
  have hint_t2 : Integrable (fun U : E → ℝ ↦
      c₂ ^ 2 * (2 * ∑ e : E,
        (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2))) γ[E] :=
    (integrable_bdd (Finset.measurable_sum Finset.univ fun e _ ↦ hm_e e)
      (M := (E.card : ℝ)) fun U ↦ (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc ∑ e : E, |1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2|
            ≤ ∑ _e : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hbdd_e e U
          _ = (E.card : ℝ) := by simp)).const_mul _ |>.const_mul _
  rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul, integral_const_mul]
  have hsum_int : (∫ U : E → ℝ, ∑ e : E,
      (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2) ∂γ[E]) =
      ∑ e : E, ∫ U : E → ℝ,
        (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2) ∂γ[E] :=
    integral_finsetSum Finset.univ fun e _ ↦ integrable_bdd (hm_e e) (M := 1) (hbdd_e e)
  rw [hsum_int]
  have h1 := chenPanchenko_gaussian_energy_var_le E hb
  rw [gaussianPi_def] at h1
  have h2 := indep_gaussian_energy_var_le E hb
  rw [gaussianPi_def] at h2
  have h2' := h2.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (card_le_sqrt_two_mul_rpow E)
      zero_le_two) hb.le)
  have h1' : c₁ ^ 2 * (∫ U : E → ℝ, ∫ q : (Fin N → Bool) × (Fin N → Bool),
      Δ U q ^ 2 ∂((G U).prod (G U)) ∂γ[E]) ≤
      c₁ ^ 2 * (2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg c₁)
  have h2'' : c₂ ^ 2 * (2 * ∑ e : E, ∫ U : E → ℝ,
      (1 - gibbsExpect E (fun _ x ↦ x) b (fun σ ↦ isingSpinProd e.1 σ) U ^ 2) ∂γ[E]) ≤
      c₂ ^ 2 * (2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) :=
    mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h2') (sq_nonneg c₂)
  linarith [show (c₁ ^ 2 + c₂ ^ 2) * (2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) =
    2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b by rw [hc, one_mul]]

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

private lemma measurePreserving_swap_gamma3 {ι : Type*} [Fintype ι] :
    MeasurePreserving
      (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ (q.1, (q.2.2, q.2.1)))
      ((gaussianPi ι).prod ((gaussianPi ι).prod (gaussianPi ι)))
      ((gaussianPi ι).prod ((gaussianPi ι).prod (gaussianPi ι))) := by
  have heq : (gaussianPi ι).prod ((gaussianPi ι).prod (gaussianPi ι)) =
      γ[ι].prod (γ[ι].prod γ[ι]) := by simp [gaussianPi_def]
  rw [heq]
  exact (MeasurePreserving.id γ[ι]).prod (Measure.measurePreserving_swap (μ := γ[ι]) (ν := γ[ι]))

private lemma symmPerturb_linComb_energy_var_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {b t c₁ c₂ : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    let γ3E := (gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))
    let G1 := fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
      mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.1))
    ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E (fun e ↦ c₁ * symmPerturb t q.1 q.2.1 e + c₂ * symmOrth t q.1 q.2.1 e) p.1 -
          linHam E (fun e ↦ c₁ * symmPerturb t q.1 q.2.1 e + c₂ * symmOrth t q.1 q.2.1 e) p.2) ^ 2
        ∂((G1 q).prod (G1 q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
  intro γ3E G1
  have hmp_rot : MeasurePreserving
      (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
        (symmPerturb t q.1 q.2.1, symmOrth t q.1 q.2.1)) γ3E (γ[E].prod γ[E]) :=
    (measurePreserving_symmPerturb_symmOrth (ι := E) ht).comp
      (measurePreserving_fst_snd_gamma3 (ι := E))
  have hcomp := integral_comp_mp hmp_rot
    (measurable_linHam_energySqDiff_linComb E hb.le c₁ c₂).aestronglyMeasurable
  exact hcomp.trans_le (integral_energy_sq_diff_linComb E hb c₁ c₂ hc)

/-- **Symmetric Ornstein–Uhlenbeck Gaussian Gibbs energy variance bounds**: under
`(J, J₁, J₂) ~ γ[E]³` with `J¹(t) = e^{-t/2} J + √(1 - e^{-t}) J₁` and
`J²(t) = e^{-t/2} J + √(1 - e^{-t}) J₂`, for all `0 ≤ t` and `0 < b`, both `H_J` and `H_{J₁}`
satisfy the Chen–Panchenko energy variance bound under `G_{J¹(t)}`, and symmetrically `H_J` and
`H_{J₂}` satisfy the same bound under `G_{J²(t)}`. -/
theorem symmPerturb_gaussian_energy_var_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    let γ3E := (gaussianPi E).prod ((gaussianPi E).prod (gaussianPi E))
    let G1 := fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
      mixedGibbsMeasure (ENNReal.ofReal b)
        (mixedSpinHamiltonian E (fun _ x ↦ x) (symmPerturb t q.1 q.2.1))
    let G2 := fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
      mixedGibbsMeasure (ENNReal.ofReal b)
        (mixedSpinHamiltonian E (fun _ x ↦ x) (symmPerturb t q.1 q.2.2))
    (∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (mixedSpinHamiltonian E (fun _ x ↦ x) q.1 p.1 -
          mixedSpinHamiltonian E (fun _ x ↦ x) q.1 p.2) ^ 2 ∂((G1 q).prod (G1 q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) ∧
    (∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (mixedSpinHamiltonian E (fun _ x ↦ x) q.2.1 p.1 -
          mixedSpinHamiltonian E (fun _ x ↦ x) q.2.1 p.2) ^ 2 ∂((G1 q).prod (G1 q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) ∧
    (∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (mixedSpinHamiltonian E (fun _ x ↦ x) q.1 p.1 -
          mixedSpinHamiltonian E (fun _ x ↦ x) q.1 p.2) ^ 2 ∂((G2 q).prod (G2 q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) ∧
    (∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (mixedSpinHamiltonian E (fun _ x ↦ x) q.2.2 p.1 -
          mixedSpinHamiltonian E (fun _ x ↦ x) q.2.2 p.2) ^ 2 ∂((G2 q).prod (G2 q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b) := by
  intro γ3E G1 G2
  let G1' : (E → ℝ) × ((E → ℝ) × (E → ℝ)) → Measure (Fin N → Bool) := fun q ↦
    mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.1))
  let G2' : (E → ℝ) × ((E → ℝ) × (E → ℝ)) → Measure (Fin N → Bool) := fun q ↦
    mixedGibbsMeasure (ENNReal.ofReal b) (linHam E (symmPerturb t q.1 q.2.2))
  have h1 : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  set α : ℝ := Real.exp (-t / 2)
  set β : ℝ := Real.sqrt (1 - Real.exp (-t))
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have hexp : α ^ 2 = Real.exp (-t) := by
      dsimp only [α]; rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [β]; rw [Real.sq_sqrt h1, hexp]; ring
  have hβα : β ^ 2 + (-α) ^ 2 = 1 := by rw [neg_sq]; linarith
  have hrot_meas : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
      (symmPerturb t q.1 q.2.1, symmOrth t q.1 q.2.1)) :=
    ((measurable_symmPerturb t).prodMk (measurable_symmOrth t)).comp
      (measurePreserving_fst_snd_gamma3 (ι := E)).measurable
  have hA : ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E q.1 p.1 - linHam E q.1 p.2) ^ 2 ∂((G1' q).prod (G1' q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
    have hinv : ∀ q : (E → ℝ) × ((E → ℝ) × (E → ℝ)),
        (fun e : E ↦ α * symmPerturb t q.1 q.2.1 e + β * symmOrth t q.1 q.2.1 e) = q.1 :=
      fun q ↦ funext fun e ↦ (symmPerturb_inv_fst ht q.1 q.2.1 e).symm
    simpa only [hinv] using symmPerturb_linComb_energy_var_le E hb ht hαβ
  have hB : ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E q.2.1 p.1 - linHam E q.2.1 p.2) ^ 2 ∂((G1' q).prod (G1' q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
    have hinv : ∀ q : (E → ℝ) × ((E → ℝ) × (E → ℝ)),
        (fun e : E ↦ β * symmPerturb t q.1 q.2.1 e + (-α) * symmOrth t q.1 q.2.1 e) = q.2.1 :=
      fun q ↦ funext fun e ↦ by rw [symmPerturb_inv_snd ht q.1 q.2.1 e]; ring
    simpa only [hinv] using symmPerturb_linComb_energy_var_le E hb ht hβα
  have hmA : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
      ∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E q.1 p.1 - linHam E q.1 p.2) ^ 2 ∂((G1' q).prod (G1' q))) := by
    have heq : (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
        ∫ p : (Fin N → Bool) × (Fin N → Bool),
          (linHam E q.1 p.1 - linHam E q.1 p.2) ^ 2 ∂((G1' q).prod (G1' q))) =
        fun q ↦ (fun r : (E → ℝ) × (E → ℝ) ↦
          ∫ p : (Fin N → Bool) × (Fin N → Bool),
            (linHam E (fun e ↦ α * r.1 e + β * r.2 e) p.1 -
              linHam E (fun e ↦ α * r.1 e + β * r.2 e) p.2) ^ 2
            ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E r.1)).prod
              (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E r.1))))
          (symmPerturb t q.1 q.2.1, symmOrth t q.1 q.2.1) := by
      ext q; dsimp only [G1']
      rw [show (fun e : E ↦ α * symmPerturb t q.1 q.2.1 e + β * symmOrth t q.1 q.2.1 e) = q.1
        from funext fun e ↦ (symmPerturb_inv_fst ht q.1 q.2.1 e).symm]
    rw [heq]; exact (measurable_linHam_energySqDiff_linComb E hb.le α β).comp hrot_meas
  have hmB : Measurable (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
      ∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E q.2.1 p.1 - linHam E q.2.1 p.2) ^ 2 ∂((G1' q).prod (G1' q))) := by
    have heq : (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
        ∫ p : (Fin N → Bool) × (Fin N → Bool),
          (linHam E q.2.1 p.1 - linHam E q.2.1 p.2) ^ 2 ∂((G1' q).prod (G1' q))) =
        fun q ↦ (fun r : (E → ℝ) × (E → ℝ) ↦
          ∫ p : (Fin N → Bool) × (Fin N → Bool),
            (linHam E (fun e ↦ β * r.1 e + (-α) * r.2 e) p.1 -
              linHam E (fun e ↦ β * r.1 e + (-α) * r.2 e) p.2) ^ 2
            ∂((mixedGibbsMeasure (ENNReal.ofReal b) (linHam E r.1)).prod
              (mixedGibbsMeasure (ENNReal.ofReal b) (linHam E r.1))))
          (symmPerturb t q.1 q.2.1, symmOrth t q.1 q.2.1) := by
      ext q; dsimp only [G1']
      rw [show (fun e : E ↦ β * symmPerturb t q.1 q.2.1 e + (-α) * symmOrth t q.1 q.2.1 e) =
          q.2.1 from funext fun e ↦ by rw [symmPerturb_inv_snd ht q.1 q.2.1 e]; ring]
    rw [heq]; exact (measurable_linHam_energySqDiff_linComb E hb.le β (-α)).comp hrot_meas
  have hC : ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E q.1 p.1 - linHam E q.1 p.2) ^ 2 ∂((G2' q).prod (G2' q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
    rw [show (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
        ∫ p : (Fin N → Bool) × (Fin N → Bool),
          (linHam E q.1 p.1 - linHam E q.1 p.2) ^ 2 ∂((G2' q).prod (G2' q))) =
        fun q ↦ (fun r : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
          ∫ p : (Fin N → Bool) × (Fin N → Bool),
            (linHam E r.1 p.1 - linHam E r.1 p.2) ^ 2 ∂((G1' r).prod (G1' r)))
          (q.1, (q.2.2, q.2.1)) from rfl,
      integral_comp_mp (measurePreserving_swap_gamma3 (ι := E)) hmA.aestronglyMeasurable]
    exact hA
  have hD : ∫ q, (∫ p : (Fin N → Bool) × (Fin N → Bool),
        (linHam E q.2.2 p.1 - linHam E q.2.2 p.2) ^ 2 ∂((G2' q).prod (G2' q))) ∂γ3E ≤
      2 * Real.sqrt 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / b := by
    rw [show (fun q : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
        ∫ p : (Fin N → Bool) × (Fin N → Bool),
          (linHam E q.2.2 p.1 - linHam E q.2.2 p.2) ^ 2 ∂((G2' q).prod (G2' q))) =
        fun q ↦ (fun r : (E → ℝ) × ((E → ℝ) × (E → ℝ)) ↦
          ∫ p : (Fin N → Bool) × (Fin N → Bool),
            (linHam E r.2.1 p.1 - linHam E r.2.1 p.2) ^ 2 ∂((G1' r).prod (G1' r)))
          (q.1, (q.2.2, q.2.1)) from rfl,
      integral_comp_mp (measurePreserving_swap_gamma3 (ι := E)) hmB.aestronglyMeasurable]
    exact hB
  exact ⟨hA, hB, hC, hD⟩

end SymmPerturbVariance

end Papers.arxiv_2404_09409
